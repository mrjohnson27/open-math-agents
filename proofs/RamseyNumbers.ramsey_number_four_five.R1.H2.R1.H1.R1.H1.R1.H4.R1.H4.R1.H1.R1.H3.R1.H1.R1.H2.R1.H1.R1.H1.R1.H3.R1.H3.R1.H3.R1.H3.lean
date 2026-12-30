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
private def cube_s : List (Nat × Bool) := [(57, true), (29, false), (30, true), (32, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, true), (58, true), (137, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0xb063000070630006e24b0003e24b, 0x150630000d0630002306300013063, 0x31063000290630001906300025063, 0x1c01b18b1004d18b1002d18b1002b18b, 0x1401728b1400f28b0c01b28b1c02d18b, 0x1802b38b1800f38b1c02d28b1c02b28b, 0x3d4710002d47101402b48b1400f48b, 0x516710004d67100049671000494710, 0x418710003587100059671000556710, 0x55871000518710004d871000498710, 0x51a710004da7100049a71000598710, 0x49c7100041c710003dc7100059a710, 0x49e7100059c7100055c710004dc710, 0x560710004e0710004a07100059e710, 0x56671000526710005e4710005a4710, 0x2d4810005aa71000568710005e6710, 0x5168100051481000494810003d4810, 0x51881000498810005d681000596810, 0x51a8100049a810005d881000598810, 0x41c810003dc810005da8100059a810, 0x5dc8100059c8100051c8100049c810, 0x5e0810005a0810005208100051e810, 0x5e681000526810005e4810005a4810, 0x494910002d4910005aa81000568810, 0x596910005169100049691000514910, 0x49a910005989100051891000498910, 0x51c9100049c9100059a9100051a910, 0x526910005e4910005a49100049e910, 0x516a10005aa91000568910005e6910, 0x5a4a100049ea10005d6a1000596a10, 0x520b1000568a1000526a10005e4a10, 0x49ac1000568b10005e6b10005a4b10, 0x5dac100059ac100055ac100051ac10, 0x5e4c10005a4c10005a0c1000520c10, 0x5aac1000568c10005e6c1000526c10, 0x5a4d100055ed100051ed100049ed10, 0x51ee100049ee10005aad1000526d10, 0x5a4e10005e0e10004a0e100055ee10, 0x5aae10005e6e1000526e10005e4e10, 0x3d4618002d461800569310005ed210, 0x59461800514618004d461800454618, 0x4d66180049661800456618005d4618, 0x518618004586180059661800516618, 0x4da6180045a618005d861800598618, 0x45c618003dc6180059a6180051a618, 0x5dc6180059c6180051c618004dc618, 0x4606180059e6180051e6180045e618, 0x56661800526618005e4618005a4618, 0x5ec618005ea618005aa618005e6618, 0x49481800454818003d4818002d4818, 0x456818005d48180059481800514818, 0x518818004588180059681800516818, 0x51a8180045a818005d881800598818, 0x45c818003dc818005da8180059a818, 0x5dc8180059c8180051c8180049c818, 0x5e4818005a4818004608180045e818, 0x568818005e68180056681800526818, 0x2d4918005ec818005ea818005aa818, 0x4d49180049491800454918003d4918, 0x456918005d49180059491800514918, 0x5d69180059691800516918004d6918, 0x598918005189180049891800458918, 0x59a9180051a9180045a918005d8918, 0x51c918004dc9180045c918003dc918, 0x59e9180045e918005dc9180059c918, 0x526918005e4918005a491800460918, 0x5aa91800568918005e691800566918, 0x496a1800456a18005ec918005ea918, 0x5d6a1800596a1800516a18004d6a18, 0x5e6a180051ea180049ea180045ea18, 0x526b18005a0b1800460b18005eca18, 0x59ac180051ac18004dac180045ac18, 0x5a0c1800520c1800460c18005dac18, 0x45ed18005ecc18005e6c18005e4c18, 0x51ee180049ee180045ee18005e6d18, 0x520e18004e0e1800460e180059ee18, 0x5ed218005ece18005e6e18005a0e18, 0x454520005ed518005eb31800569318, 0x458520004965200045652000494520, 0x5da5200049a5200045a52000498520, 0x45e520005dc5200049c5200045c520, 0x5e4520005a4520004605200049e520, 0x5aa52000568520005e652000566520, 0x4d47200049472000454720005ea520, 0x4d6720004967200045672000554720, 0x558720004987200045872000516720, 0x49c7200045c7200049a7200045a720, 0x5a4720004607200049e7200045e720, 0x5e67200056672000526720005e4720, 0x454920005ea720005aa72000568720, 0x45692000514920004d492000494920, 0x35892000516920004d692000496920, 0x45a920005189200049892000458920, 0x45c9200055a920004da9200049a920, 0x45e9200051c920004dc9200049c920, 0x5e4920005a4920004609200049e920, 0x568920005e69200056692000526920, 0x496a2000456a20005ea920005aa920, 0x55ea200049ea20005d6a2000556a20, 0x460b20005e6a20005e4a20005a4a20, 0x49ac200045ac20005e4b20005a4b20, 0x5e4c20004a0c2000460c20004dac20, 0x5e4d200049ed200045ed20005e6c20, 0x4a0e2000460e200049ee200045ee20, 0x5ed22000566e20005e4e20005e0e20, 0x49462800454628005eb32000569320, 0x516628004966280045662800514628, 0x45a628005186280049862800458628, 0x45c628003dc6280051a6280049a628, 0x45e6280055c6280051c6280049c628, 0x5a4628004606280051e6280049e628, 0x5e66280056662800526628005e4628, 0x5ec628005ea628005aa62800568628, 0x514828004d48280049482800454828, 0x516828004968280045682800594828, 0x5d8828005188280049882800458828, 0x45c8280051a8280049a8280045a828, 0x45e828005dc8280059c8280051c828, 0x5e4828005a4828004608280051e828, 0x568828005e68280056682800526828, 0x456a28005ec828005ea828005aa828, 0x49ea280045ea2800516a2800496a28, 0x526a28005e4a28005a4a280051ea28, 0x526b28005a4b2800460b2800568a28, 0x49ac280045ac28005eab2800568b28, 0x520c2800460c28005dac280051ac28, 0x568c2800526c28005e4c28005a4c28, 0x51ed280049ed280045ed28005eac28, 0x568d2800526d28005e4d28005a4d28, 0x49ee280045ee28005ead28005aad28, 0x520e28004a0e2800460e280051ee28, 0x5eae2800568e28005e4e28005a4e28, 0x5eb0280056902800568f2800526f28, 0x5ed528005eb32800569328005ed228, 0x5147300049473000454730002d4730, 0x496730004567300059473000554730, 0x4587300059673000516730004d6730, 0x45a73000518730004d873000498730, 0x45c730003dc7300051a7300049a730, 0x49e7300045e7300051c7300049c730, 0x5e4730005a4730004607300055e730, 0x568730005e67300056673000526730, 0x456a30005ec730005ea730005aa730, 0x49ea300045ea3000516a3000496a30, 0x5a4a30005dea300059ea300051ea30, 0x568a30005e6a3000526a30005e4a30, 0x526b30005a4b3000460b30005aaa30, 0x520c3000460c300051ac300045ac30, 0x568c30005e6c3000526c30005e4c30, 0x59ed300051ed300045ed30005aac30, 0x5e6d3000526d30005e4d30005a4d30, 0x51ee300045ee30005ecd3000568d30, 0x5e4e30005a4e3000520e3000460e30, 0x5aae3000568e30005e6e3000526e30, 0x5ed230005aaf30005a4f30005ece30, 0x456a38005ed530005eb33000569330, 0x45ea3800516a38004d6a3800496a38, 0x568a380055ea380051ea380049ea38, 0x4e0b38004a0b3800460b38005aaa38, 0x526b38005a4b38005a0b3800520b38, 0x49ac380045ac3800568b3800566b38, 0x4a0c3800460c380059ac380051ac38, 0x45ed38005aac3800566c3800520c38, 0x49ee380045ee380051ed380049ed38, 0x566e38005a4e38004a0e3800460e38, 0x5eb33800569338005ed238005aae38, 0x516a4000496a4000456a40005ed538, 0x49ea400045ea40005d6a4000596a40, 0x526a40005e4a40005dea400051ea40, 0x4a0b4000460b4000568a40005e6a40, 0x45ac4000526b40005a0b4000520b40, 0x5dac400059ac400051ac400049ac40, 0x45ed40005e6c40005e4c4000460c40, 0x45ee40005e4d40005ded400051ed40, 0x4a0e4000460e400051ee400049ee40, 0x5e6e4000526e40005e4e4000520e40, 0x5eb34000569340005ed240005e4f40, 0x516a4800496a4800456a48005ed540, 0x51ea480049ea480045ea48005d6a48, 0x526a48005e4a48005a4a48005dea48, 0x460b48005aaa4800568a48005e6a48, 0x566b4800526b48005a4b4800520b48, 0x51ac480049ac480045ac4800568b48, 0x4a0c4800460c48005dac480055ac48, 0x5a4c48005e0c4800560c4800520c48, 0x5aac4800568c4800526c48005e4c48, 0x5a4d480051ed480049ed480045ed48, 0x568d48005e6d4800526d48005e4d48, 0x51ee480049ee480045ee48005ead48, 0x520e48004a0e4800460e480059ee48, 0x5e6e4800526e48005e4e48005a4e48, 0x526f48005eae48005aae4800568e48, 0x5ed548005eb34800569348005ed248, 0x5e6b5000526b50005e4b50005a4b50, 0x5ecb50005eab50005aab5000568b50, 0x5e6f5000526f50005e4f50005a4f50, 0x5ed250005ecf50005aaf5000568f50, 0x5e5058005a5058005ed55000569350, 0x5ab05800569058005e705800527058, 0x5eb35800569358005ed258005eb058, 0x526d60005e4d60005a4d60005ed558, 0x5aad6000568d60005e6d6000566d60, 0x5e5060005a5060005ecd60005ead60, 0x569060005e70600056706000527060, 0x569360005ed260005ed060005ab060, 0x5e4f68005a4f68005ed560005eb360, 0x568f68005e6f6800566f6800526f68, 0x5ed268005ecf68005eaf68005aaf68, 0x5a4f70005ed568005eb36800569368, 0x5e6f7000566f7000526f70005e4f70, 0x5a5070005ecf70005eaf7000568f70, 0x569070005e707000527070005e5070, 0x5ed270005ed070005eb070005ab070, 0x5ed278005ed570005eb37000569370, 0x5ed280005ed578005eb37800569378, 0xb1062010a9062010990620100569380, 0xb1462010a946201099462010b906201, 0xb1882010a988201099882010b946201, 0xb5083010b4c83010b4e22010b988201, 0xa1ca301099ca301091ca3010bd08301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xb50a3010b4ca3010ac8a3010a48a301, 0xac8e3010a48e30109c8e3010bd0a301, 0x9a0c4010bd0e3010b50e3010b4ce301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb4d04010bd0c4010b50c4010b4cc401, 0x9a4e5010924e5010bd104010b510401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb4ce5010ac8e5010a48e50109c8e501, 0xa49250109c925010bd0e5010b50e501, 0xbd125010b5125010b4d25010ac92501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0xbd106010b5106010b4d06010ac90601, 0xb4d26010ac926010a49260109c92601, 0x9a50701092507010bd126010b512601, 0xba507010b2507010aa507010a250701, 0xb4d07010ac907010a49070109c90701, 0xa49270109c927010bd107010b510701, 0xbd127010b5127010b4d27010ac92701, 0xb4d28010ac928010a49280109c92801, 0x6a88311062883110bd128010b512801, 0x6ac8311062c83110828831107288311, 0x7b083110730831107ac8311072c8311, 0x6a8a3110628a311083c831107348311, 0x6aca311062ca3110828a3110728a311, 0x7b0a3110730a31107aca311072ca311, 0x73563110ab94311083ca3110734a311, 0xab9a3110abd63110ab963110ab56311, 0x828c4110728c41106a8c4110628c411, 0x7acc411072cc41106acc411062cc411, 0x734c4110b30c41107b0c4110730c411, 0x7354411083cc4110bb8c4110834c411, 0xbb944110b3944110bb544110b354411, 0x9b14511073145110bbd64110b396411, 0xb354511073545110bb145110b314511, 0x73165110bb9451109b945110bb54511, 0xbb565110735651109b1651107b16511, 0x9b14611073146110bb9a5110bb96511, 0xbb54611073546110bb146110ab14611, 0x73166110bb946110ab9461109b94611, 0xab986110bb966110ab9661107356611, 0x9b14419073144190bbd86110bb98611, 0x8354419073544190bb144190b314419, 0xb41441909c144190ab944190ab54419, 0xa31641909b1641907b1641907316419, 0xa356419073564190b3164190ab16419, 0xa3964190bb564190b3564190ab56419, 0xa3984190abd64190a3d64190ab96419, 0xbbd84190b3d84190a3d84190ab98419, 0x628e5190a41e4190a41a4190a39a419, 0x62ce5190828e5190728e51906a8e519, 0x730e51907ace519072ce51906ace519, 0x83ce5190834e5190734e51907b0e519, 0x8354519073545190931451907314519, 0xab9451909b9451909b5451909354519, 0x931651907b165190731651909414519, 0xb396519093965190935651907356519, 0x93d85190939851909bd6519093d6519, 0x73147190941e5190941a5190939a519, 0x7b16719073167190835471907354719, 0x73567190bb167190a31671909316719, 0x93967190bb567190a35671909356719, 0x93d871909398719093d67190ab96719, 0xbb9a7190ab9a7190bbd87190a3d8719, 0x941e7190bc1a7190a41a7190941a719, 0x729062106a90621062906210a41e719, 0x72d062106ad0621062d062108290621, 0x735062107b106210731062107ad0621, 0xb31462107314621083d062108350621, 0xb35462108354621073546210bb14621, 0xb4146210bb946210b3946210bb54621, 0xa31662107b16621073166210bc14621, 0xa356621073566210bb166210b316621, 0xbb966210b3966210a3966210b356621, 0xb3d86210bb986210abd66210a3d6621, 0x73148210a41a6210bb9a6210b39a621, 0x73548210bb148210b3148210ab14821, 0xb3948210ab948210b35482108354821, 0x7b16821073168210b4148210ac14821, 0xa356821073568210b3168210ab16821, 0xa3988210bb968210ab968210b356821, 0xa3d88210bb988210b3988210ab98821, 0xa41a8210b39a8210b3d88210abd8821, 0x6a92729062927290ac1e8210b41a821, 0x6ad2729062d27290829272907292729, 0x7b127290731272907ad2729072d2729, 0x7314729083d27290835272907352729, 0xb39472909b947290835472907354729, 0xbb1672907b16729073167290bb94729, 0xb3987290a3987290bb9672907356729, 0xbb9a7290bbd87290b3d87290bb98729, 0x73549290ab1492909b1492907314929, 0xab9492909b949290b35492908354929, 0x931692907b169290731692909414929, 0x9b56929093569290735692909b16929, 0xab9692909b96929093969290ab56929, 0xab9892909b9892909398929093d6929, 0x941e9290b41a9290abd892909bd8929, 0x729283106a92831062928310a41e929, 0x72d283106ad2831062d283108292831, 0x735283107b128310731283107ad2831, 0x9b1483107314831083d283108352831, 0x73168310ab94831083548310ab14831, 0x73568310ab168310931683107b16831, 0xab9883109bd68310939683109b56831, 0xb3149310731493109c1e8310ab9a831, 0xb39493108354931073549310bb14931, 0xbc149310b4149310ac149310bb94931, 0xb3169310931693107b1693107316931, 0x93d693109356931073569310bb16931, 0xbb989310b398931093989310bbd6931, 0xb41a9310b39a9310bbd8931093d8931, 0x6a92839062928390b41e9310941e931, 0x6ad2839062d28390829283907292839, 0x7b128390731283907ad2839072d2839, 0x83d283908352839073528390b312839, 0x73548390bb148390b31483907314839, 0x73168390bb948390ab9483908354839, 0x9356839073568390931683907b16839, 0x9398839093d6839093968390a356839, 0x941a8390bb9a839093d88390a398839, 0x73149390bc1a8390ac1a8390a41a839, 0xbb9493908354939073549390b314939, 0xbb1693907b16939073169390bc14939, 0xb3989390bbd69390bb9693907356939, 0x735494109b14941073149410bb98939, 0x7b16941073169410ac1494108354941, 0xb35694109356941073569410ab16941, 0xabd894109b989410abd694109bd6941, 0x5a1020004a1020a41e9410941a941, 0x5b9020004b9020006a10200062102, 0x649020004c1020006b90200063902, 0x621820005a1820004a18200042182, 0x5b1820004b182000431820006a182, 0x5b9820004b9820006b18200063182, 0x649820004c1820006b98200063982, 0x6ba0200063a020005ba020004ba02, 0x4bb0200064a020005c2020004c202, 0x5c3820004c3820006bb020005bb02, 0x5210a0004a10a0004210a00064b82, 0x4290a0006a10a0006210a0005a10a, 0x6290a0005a90a0005290a0004a90a, 0x5c10a0005410a0004c10a0006a90a, 0x4218a0006d10a0006510a0006490a, 0x6218a0005a18a0005218a0004a18a, 0x5c18a0005418a0004c18a0006a18a, 0x5420a0004c20a0006d18a0006498a, 0x6d20a0006520a00064a0a0005c20a, 0x64a8a0005c28a0005428a0004c28a, 0x5c38a0005438a0004c38a0006d28a, 0x4c2120006d38a0006538a00064b8a, 0x6d212000652120005c21200054212, 0x6d2920006529200064a9200054292, 0x64b920005c392000543920004c392, 0x6d21a0005421a0006d39200065392, 0x5439a0004c39a0005431a0004c31a, 0x6d39a0006539a00064b9a0005c39a, 0x64ba20005c3a2000543a20004c3a2, 0x5bb2a0004bb2a0006d3a2000653a2, 0x5432a0004c32a0006bb2a00063b2a, 0x6d32a0006532a00064b2a0005c32a, 0x64baa0005c3aa000543aa0004c3aa, 0x543b20004c3b20006d3aa000653aa, 0x6d3b2000653b200064bb20005c3b2, 0x540000003c000000240000000c, 0xb40000009c000000840000006c, 0xf4000000ec000000d4000000c4, 0x10140000100400000ffc00000ff4, 0x1054000010440000102c0000101c, 0x108c00001084000010740000105c, 0x111400001104000010b4000010a4, 0x116c000011540000114400001124, 0x119c00001194000011840000117c, 0x11ec000011cc000011bc000011ac, 0x12240000121c00001214000011f4, 0x126c000012640000124c00001234, 0x128c000012840000127c00001274, 0x12b4000012ac0000129c00001294, 0x132c000012d4000012cc000012c4, 0x13540000134c000013440000133c, 0x13740000136c000013640000135c, 0x139c0000138c000013840000137c, 0x105000000f5000000ee000001cd, 0x38d000002ad0000015d0000023d, 0x44d000001d5000003fd0000031d]
private def sub_c_0_0 : List Nat := [0x29b97c00657c9d93f2db65530d84b094872685d0c38b300591b53660dc8ddcd65c3c5975d9302cbc000f114d430e09cd9c3382ebb2e800caee11d1180cb800327e4e13a0f5b565b0018440365a0018b80580b00187c04e59, 0x2aef731800774e551de6100195f2865b530d85b29612c8521c5b93300860a6a17cbc2781de616cee4b311c3382e69d7070cbc00327e570dc5fdb066200195cd2148cbee4ca6b67cc0301c2e61000d9daf8c2cc0001afb63, 0xcd01c0c13b176478331800ca0e6dcd070cd00032be4f2fe1bb33667000da1b00c4ccc003286640e0609de3ab469994003a972e6f732000ca195b2be4d26c279afe5f6e285d0c3801c616dd8b8a3081c0a5b9acc2e55c2a96, 0x6d39951bb6a5304d9b8a1871f9a51db7c7439a82cba376e38c2f2c36bee28d2e6b000d85b48becd400327e5771e0e4b03686c8313348006ccd7860e650019414c65e26cdc50ba18cb62781de5f6beda51b9c3cc799733b9a, 0xc0d81400652c9b81702800caea632f1366e398f321612c8521be665717970f10e076f98c0064ecc6da94c65e26cdc50be5b6d28df329c3cd799f3266c3041cf36e64000d7db38c3cda001debab4699b00064ec9f97b31e5b, 0xc0c4d9be1346c182f063a2cb8429debaf716c10c3059c1ad7dc43833781c9cd39b78a05c0b80026cdf0718e0710edd62e060018172a655c1581400605ca995704e0500181729e51c1181400605ca794703e0500194b26e05, 0xcbc4d9b8e657002781d8e30b6d7dc53b1296611d939252ce55dc9e172400302e576f8e4b05e6ac19835c9000caf94327e5e26ca60d21612c8df09a36002e8df32b857000ed1d85b772ed82c8170018172be4fca1953289a4, 0xcdcecdd08392c0311b066e00195cbfe6270631337000c9cdab3580026cdc7036076be69704b9e215828c139c762ec8f06640019403860a00038f0438ac120032805bc100032803bc0e0032809ec0c0032865b02eda51ba98, 0xce59b5d96730bcee737162756e29378e374d9d0006500bb9cc001366e39c0d2e7230438dd938a5879c8003a373d9c4c166e74cead37e7200193c2ce71000ea733e6e7599bd37e7000193c2cb9d74a1b8f0e69cde00327e57, 0x7428ec0b800ce2eddd1ac358aed9c5162c180032be0cc160032be05c1781400298cbd98c0be5b6d28ddc9664cd64d9b8a964699c085672cdb9d039bb3ce39bf3aa6fce8001c7a183c2e951d26e764eb1813ad7387073a800, 0x196db4a376c2a6335e06c0f9b4d2b92cbd98f0439ec14609c6bb271c7833200076ce2961663000ecdd0a3bcbc00335e06cdb99b3398577ae480065b5319789b66302eda51bb92cc99af3a37cc0b9ab05e0d71799f063b3, 0x70417b2f6670e6ef5bb80053196f3260ccd4df1b73694d88ddb08176ef9c72f383cce615deb770006949bbb775e39b33b8a758390c136c71c51ca4b776ee0032b94728e0032db6946ed854c60ccbd99ddeba90e660b36e0c, 0x74b9c56166b7158233b00058ab0dc567400196db4a3452c8ddb08175319b70366b6c58333885e73aec9c16671869bdd63716079d732000c0d9af3765e0e6ec9c766c3bc9bdd360c00196db0b695319930666a6f830dbbe6d, 0xccea591dbbd70a61732000cb6da51bb6102ea61bba964699933be6e752609c766c2929bdb13a6c0f821dcb770006973be6773aea738ac23059adc53b271d81f051e071b9dc001a5cd39d8c13b271c7873b80073ceb137e74, 0x1c399000657348591b59a400195cb0e6300195cd239200005f2da986d2d851bb776bce0303607c119b5d8e0acc8e491a3a9ccf9a73b184764e38f0b77001821d8e06cdb98ddb184ce2ec9c73923c2778a5e687240032f3b9, 0x6e99e400650720e588703bcd2ef8f0b037419e40064ecaf93f2809e6d4274b0e6c6ca521c5b933001b90bb912c8d991bba23c5975d9072cf000327650c9e279b513426edf01f299530dedbd6640b2ee5dc0e1cd8001db3b5, 0x34ae09373af6f81b91d03f758ed33db03cf8003283a07649bd3703e758efcc0e7b00193f28666188e0c2c9372699b5b19a5297995c28c1cf2ebdbd06e0768ddc6b960e0860e039acf400327a6e1824d01ce6f4699e4de9c0, 0xca193db0b692684df330c470616473e7a13c17b329a57059f01ce7d7688d11d39d6e21bb3ae7a000439d9e7bcfa0032764f6d40e73ee6534ad7c2f67b704c0d37a6e7599ec0064e6d44349b0c36bce80d285e6cf9f40064f, 0x74dccf1e7e6c6309d03a52188cdc7e7e00193b27e50074695c009d6d452d0be68cfaf05d8301076f00c23a07648db3f000c9d93f2803a13ada838071780eb81da6d728e9519e7d00193f2709d6d5999c20e70b8e233e000, 0x13ada84f39d74a1bc72bb46c60e81ea3b3c2ed5ca1ded020032785a58ae9740000c9d94327e7a13ada84f368cc06973e3840b4171c038858b9f9d7bb776a1bd1b16507ae81e0184cfe0032864ec9eb144eb6a0b81684f660, 0xd00275b509ecc0395b194b3c398741b8d72a6111dbab7681bf30800c9f93b2809d6d40ecb2bb06f81c74168300193f2765013ada84f36329616cef661076595c637c0e3a0b30800c9e0e82d3b4d0400327650c9e9bd36680, 0x309a134290c609a0de305bcc200327e4eca0275b509e6c7a0ca5b8dd060032764f4d8275b568571e8edda06f0e2ea742800c9f9384eb6a71e8edda3730e2701cd68500193ce21db6e6db81d68400193b2864fd0237d37a6c, 0xcf4275b536813d980d2e7ccfe9bd3666171016f4186fd0ceade2984cf40032786f608eaf43000c9f93b2809d6d416c2e26f768f181ea3b0e0611dcb8c740594ef38ed0600327e4eca09b13789d6d427b30680d0237f30ba0, 0x710ec07283b07ad8f2fb96297a0c0064eca193c4eb6a0b816f3fb8c7767781d38e77459741800c9f93b2809d6d416c2e03b07aeeb3f800c9d94327e7a13ada84f368cc069b3326f4d9985c46830de619d5e6100193f2864e, 0xca19e84eb6a6d027b301a6cc3a0dd105a0b8e01c42c51cf9f9dabb70760f51b3c074061330800c9f93b2809d6d4279b4660cf461b41ba0764308b39656c797dcb14bd0600327e4eca0275b509e6d19833d1860e21bcd3683, 0x6d5a0dd903fd0e1b9d9b8f3c7a0c0039943085dcbb943028d9b3687001941629e20bae0dc73b9473a0c00657c9f93b3d148cfce81629e2588e0dc7399710528d2981719981e203c0dcda81e000ca01c8c2367cfc0032764f, 0x7242ddfe830019433d3907800f03965f26e42dbf83c00195f283b4720f001e67a291a0f2f9376fe4d7438700b63081e000c9f941c1b680b2b14f1bc37641b9c783976c16dd63b046c16c0035e6c452b43800ca193b2789e, 0x71ee508737fd12279af366022ec42eb827648db41800caf93ca439929ba232fe6070616472bc3d12003276506d4da04f660d100032b980290e2cc3304d07a0c0064fc9d9434189e0e4da9df839d0600327e5fcc04ddb437f, 0xc9d9873d03c301a0db2b9626e43b45986296d8c4f68a6d40f000650c9fa21afe8a0e4efdde039d1600327e8a0bcecc1c83f77ba280064f764f0c1f859767a2800657c9f95b29650300521c5e837325350c21772e60f44039, 0x7260e5c7bb33c7a3800650c9d95c4f36a0780fb30e7a764e382f3830ba601da3903c5a340064eca193f2b83e764175c709e6d4ef745039d185210c2173c4e5dca3b4306d991aba84de9b1d585d000d95c810ed180032be50, 0xca195f27e55ca60f330e7a13c0f9b568d0e41cf4718030cc0f47b652684ddbe371072e3dd9bbe0b2178b139d704d980c9c275ba340064ecaf93db5148d0ee2dcb83929485dd9b666e239460382d1e0032be4f768e40a465d, 0x727a400064f0b2394f1b8f072edd4be9176a77f490006dee3084e9100195f27e8dcf5a41da39029197dc590c072e3dd99e3d2000327e50d1a0f330e7a30cc1181b5f6cf9809bb83758d942c8c075fa1c1c83b77da400064e, 0xd200032be4fd21a341e67a3001b9da39029197f490591ca78dd938f52e0e5dab913bfa4800657c9f9e8c03902901bb4683c706ecf3003929a595c9e9200195f27e8d0799eb481800dced1c8148cbfa49c1bb3cc00e4a6965, 0xd1b98749148cbfa2748986308ed1cc1df700700df3ae730001b2b90d184d09b9866c6df1d914b0e0784e13b37568cf49000ca0e6f340703bcec038000c9fa341e661cf5a43496896cba309bb636be595d93bd072e3dd99e1, 0x2c2e4ca6e88cc0e0c2c8e576e0f00064eca195f2ae53cf40f346e906d4da34403b34c595cc180768e40a465f29a309c7393cfc433489df710e00729e3584701d2b8f75c0680d000c9d9432b83cd21a20b2e7a34cda81db68, 0x74478b2ebb20e40f00064eca0279b503e532efdc7bb30e4178f1ba07448e9cc000caf9e80d161cc20f1b293426ed7dbe1670780032be7a034584a438b6dc6008303c2cea65b3b8f7668e8f1ba20780032be4fcf597ca401a, 0xc1059000298cb605dbbb92cc6590d235ecf00f32e9346cb97f3d3887138200b8001beedc72e7a000db9be23726ed972e800cae5211b800ca193f2be4ecf59840d161078279b566c6ca521c59800dce61c9a17722591b3237, 0x6f4dbf2db7d6d68eca5365d1b971d13bb30796c0068d58838dbd0e0268eddbea99d1a001daac21c0ee1bd29926cdf346800c0b82c9a0bd6cb8350bb93cb60011bb9372285dbb800c9e274d20007259adb0688078699c4b88, 0x46ed9746e926fadc885136379a4dafbab0e782c003a27688eb49800cc19b349000c9e1bb2d80002f98dbbb9270796db2936d24df302e0b00182f02e0500005f46e904d997b06e67717a480065c744eec8569000198dc9017, 0x19880ba996fadcb4ab98d2cd9f49b98000dcb311e3767a5800365d2a4db49b5f70417b4a800c9d93f4a89d0b8dab4a8006cba5071b7dd2a000739e36cba5000657301a480066372405dc196434982d4c96776796dc5bbb, 0xcb6e3f4a693704d9c2f377000ddf2eb65268ddc0060bcc6e480bb60ce2ed5d7e92cc4e60b39a66eeeddb5b6558ab0c2f0e2d20f19b1e653c277b0539a73000331e0b724d8338bafd2405ddab986eeeddb2ac50bd9b72e398, 0x2139740064f07582c00017cc6ddcd2398cd782f2e3a27761c5bb800724ddcd2360d1059db460bcc79991de811bfa11be38f218395d960b00193f2709d0b40e9b505c07aed5cc000c1798dc9017730ddd4c967d119c5d7e92, 0xcd6e600be0b7761c7053c6c10ef1c5bafc0cddf31a99d26ee1b38df3b6595bd394d20d8c9b1356db98c0021742ce73480003499adcc017c16eec38e0a78d821d7e066eee11dee5d1bf979dc10c476d7dc1985cc6001bd37c, 0x70998f3165ed2f9af03698532e4cf0a1842da40a63b20219b5bc81000194b2b01002000331e62d2e69335e06730ddc0bb7d77c4d89a909c14db5bf69071da4cb2b67d300032786fd2e003059a471798db036428f98c001a4, 0x20de4a397f6dd9786fbb5d03821e360a77ceb14ca6e726d9ca601000195cbf97f000041bbb9870869335e0b02eda33303c476e2b043b5771a106fb7900069335e066c0041afb632980400060b02e691b0147722db9bbb98, 0x308e6c38000020e3d4cb77730e132f1a4cd782c0bbb576f9d03814b0e0000d20106c998f4bb77730e1335e0b02e5fc836676d00f1bd23b714db5ca608d20ec00881100194b2b01102200331e973499af03377730e1305817, 0x730e1305817d10d9f3017fd269bb2f38ecf4eb32e87000069008364cd7819bbb9870982c0b811cbce3c38299476d9dafa6ecf4395d63b2cba044001a4020d91bbb9870982c0be5e71ea64380df6f4df09b1351cadb5d914b, 0xe00032803e022001bb9a4c16e6335b84c0d98c08364022d8c38106cbce3f3d299020000381a4020d9335e06022d8c9be63d2ee6305b7702ede89ab6d6f6595c7184cbaf19d86080e0000d266bc0c045b18106c998f4bb77, 0x75661000606cd79c42f3a5296001bb8106c205c9b9366fa37c00377020d840b8706f44d9b1b7cc0c04736299cd6dfb32671770ee470870000ddc083616d205f35134c0b835c5b93ccea672f37d26cd8f03011cd6dfb32671, 0xe0611376704749bd4b10a02d9c5cee75cce05800377020d8485369c0d99735817cbcee1c18731c6ec961b8a78c0580b000c9b9580b016000ddc083690e0a586fb636e26111d070000ddc08369468d870366b29797b37073, 0x6d0e15c1e791be001bb8106c2da40b66d0e005db7949ccaa59be94ccd2438c2e90765828ef3b01be001bb8106d28d14b0706c205f03184cd69bd1d26ece0059b7e0cce2179cebb2ccec0f3a816000ddc08361c0d9adb4a34, 0xddc083616d205b36a3452c1c00b8df18261335e662999a5b23942fe43b483a9c1437c00377020da5b08df18205b36a340e19c33910accae03056081c6f18c20006ee041b0b6902d9b54b07002edbdbea16292313328df, 0xe0ddc083616d205d4b2341be8e8c2666cdee0c620166fa05800377020da46fa3a468d8438184ccd9bf373ab02ea59dc016cda3073810a1c6c08c13c6ccb8200b0006ee041b48df474d840b66d4681c0a66692fe615d5984, 0x1be001bb8106d26111d29902c1c1b0e7175ee97339e171e8ec00377020d846f93602c1c1b48176f981706b8b72399f2f67176aedcef18400005838377020d85b48176f4dbc9a6056fb8354cb8bccf97b38bb576e7786f800, 0x21451cf0e9570ae80c10df000ddc0836902c37f3536102ede89b37c474a65b726c0e1979dc383cb651dddb9421477b483a0604610000176ee041b0816d1ada46f9845328e91de5e77196dddbab2141cd8166d78c60b04665, 0xde60083b6102e000083b47207700b00002eddc083696c21c00b0dfcd799b0366d298d909b9346f8a65c7b942fe43b483bbc14040000160e0ddc083616d205c6fe6a4d8db9bd1bd26c305be29947461338bb575f99ddf38f, 0x77a611c19476e40fcb366d20e0013626f7566100001021da31da1dc20e0000866bccd81b368706c837c9a10e2fedb9da39075e7706f8006c8e3c9b9342ccdf06f80002051ca638b6dce4c9a0172cced1c86960e000327e57, 0x6eee6d1d800ca01c9bb800724428c1b6b5320011dbbb52eef5be10d4760018190a77ade94ba3b00041c6fbaf7179c40b3b37429b062184c1a43581e056f8eedd483f1839b4b31636d68e8000df34996dd7b8bce241c0b304, 0xc9e169cc000020059b99dc46e855b0b843486f7358717529b8e0686734de40001075ee2c0b23b6e68ddb09a4cd781c38bbb476001d7b8b02c8e91de051c04d306b84724d8338b83378a65dda9777ac1086986734dc5afa16, 0xc179c5c1bbb02c439823bdc18eadd01bc6e40fdb39a6cbce20702c3774eec00163cbae232f000020a5cb1b7b6d638471bbacba0011ca366e4ea4de60c000e480b66b2c8d83031db26e439b1b9a42d82c00369708e61e3000, 0x208edc5baf6f28e9e323772cef305bbb77addf453bb0000411dbaf716de51d3c646ee5b05e71776f1331bb3724e0c0b66c472ef4869866beef40036774061b36000020b0d623bacc6000083af716de51d3c67248ed1bb96, 0x46edb9da3921c04d1dde5f26c399b5e8776e69b0566d6cef01d7238778000083926c1a49da390d2c0fdc5bbb00193b2be4fca0279b51800dced347072764e38f138b000ebdc5816476ef1bca3a78ceef0510a306d791d800, 0xd0e045e037f210ef000010778e451de927208ddda3bd52f81dc9e873c4425d960b000041c83c06ff8289ae8777a0000823bd24e411bbb4724e45de94a3beb09c43910000411de927208ddda3b572277dde8000208ef49390, 0x7204d886b7d308e380a3016bc0ec1d800caf9404f66d21a4dc9b0c36d6e80b02c571edf4a603b71cdf94c0e47740ec0064dcaf9540a01400004349390769819dde6b20c0fdd9b8f3c6eec00010477a49c83bcc1797f0338b, 0x6cf82dc267458a1c5d039030a78dc783b000041c9369708e602e3c1ce45fdc838f3c79d00064fcae1bcc0369ce40000826f6ce9b3403b4d0da5dc7984298711b1b7321b82c00010724da5b0a6c18852db936729871038363, 0x6c8e3db197f218f0f3a80002069335e06724e133a2c50e3829c83c075c78f03a386c8e3dca3b242e431b1e0b000041c903b4deda5c21a458b9af036740e3829c83c075c78d1c36471eecb301850760000839207669335e06, 0xcf40010c39642d9e4003926c2da4bfb0421cdc8a3b9929878736bc3c0d9c735e750000401d9a4cd781b05a6ecea1c74bbac752c133cb731879b4873636e4533058003866f5cce79000043059a4cd7819da390584b14f19c3, 0x6faa5dbf3ba1c9a04003636ec52c5f67a000041da3901ce78db960b000041c960b6c20edda3901ce78db903b000e4b05b696c230d3703bceae3dd6147214c0f3d3996ec05c1d800020e49b0b6929878736bb2c0c045b1679, 0x193b2809e6d5a2b47072d1c001612c5787a34000106e4e3dc903bcea5fcd266bc0cd9cc2ba0756b1472b84768d8cde87142ee5f42000076e49b4b61c179d5c7947d024373d14c3c2e0b3a800020e81629e1cf4e389b137, 0x6cae434613426e6034537c6e26198183971eecc2f382384e19d626d7160032864ecf0279b538bd1da4039986607a3dc5800ca193b27e78d1da0dc589e6d4275d905d0bce0f48000ca1939c589e6d4ed347073764e38f168e, 0xe4d85c21a4308da1c5800021a0f448110781c80064ec9f9404f36a13a0f1c5b616d24d09b8c4ccadf1b8b867060e42f3b20e41cddfe694319e0c1303704e70e083c000ef9d6235cf00032864ecaf93c4f36a13a0f33c38b, 0xd24f01c83b4724dfc9a90bd0e16cb2383cb6ecde2239cc6e802d80058a78dd039c47216c2d800020e3db9373d08e2dda2c5035a35d03b2cb79adb4688c0c9bc61363cbe85db0b8772817136963700e70000106e6c1180e8d, 0xc1ad845e9a46c8e4c00215430e4dde000730381b08e00000411de927208ddb73bc722e4d0c217734419c880020d98883000020ef1c8a3bd24e411bb6e768e494bbbbcbe16c9b9361c0daf43bb634d821b3b9e46ce4400010, 0x6c269335e060b8ed54bbc06ff829e239e3c68d9cd3a042e42db1e83000041c9b9147605dda0e072041962ac43c4ed5e2297780edb05673cd6d8cd20e66c2ef0000107228ec0bbb41c0e4083605778edd629e2742dc5c98e6, 0x7780032b9607260003836e1c00000839147605dda3901c0e4dde683269a58381a407eda7353a538630db18700000411d817768e4341934d2ce4c8366b6c8d83031e30e0e85b3a390e0000083bc726e451d817768381c8106, 0x721a3c00392348d85b4b93ceb9b9d9bbc3089b860ba0757a3f35690d06dc8a3b996e85333cb670339cdd381900194f2a81903200008679cf2000de9c06e9a400037d6dfa0ce068f00004346683000e48d23616d21ccc2e6d, 0x7205854c37dcc80e80064fc9c59c4e86f6d4e89c805c0b40e81ebb50740032bb696ca601d139058ba51d9167530d7dbe9362ce0033abb3724d85b4e8fd06dc8a3b992999b7036936c4e5c856930019e4ef011765a4c00010, 0xd1e0f735e062c997c739e371ee708609e0000400d01a0008550c3997660e81f69202fa5db0b760b41bc006811861680003dd1e78c1f000020ed01e800ca193b27e57cb8e3dd9ac558478dd903a13c0f9b509d6d3a50c037e, 0x300425b0b69388e0cc2e6dc0c1cf35909000ecd81b0220c59039b6321243343b7dc0e424001a4cd781c2e3b8300000083c020c0010aa187321bcbfe62cb6c048301a13c0f9bb1372cedb4378006d006861389740390b3800, 0x218f074b3c00006932db6172ee48a51df7119380006f766c110c37fcd669039b6326cf0343b69780000e266d706615e0000c0cd8c9b9366fb81c8336a216dfc002986fc4ddb5000020dfd4c0000de86181b0207a0f8833b3, 0x6934c3636e2eef2d873732eec003bf766dddcc81777782db0bbb001a55dfb8f76642dcc81707ba3cf1e9800196dcc90b60841b4a800c0d81db1bbf6d442f270002121bd0aa18766c101ebc0c9d9acb26066c2d8dcc05c, 0x2fe8e1e1ba778c9bc37800430854379097800f9823bec9d9acd26710b4a5db885b21ad842d800d2461b43b97782388a53826cc3002d800348eedbb36ad2aefdc7bb3216e65c703a0b4d874905b77a168003bb530df89a3bb, 0x714438b2b7271c53060000cea6930583b6c8e3c8703b0019d4d266bc161c73a03bc0cd9ca394cd039e88683b000e4dc91a46d2d873abb3cdcef0c201974da4c2db7221c0f5620e33be1bdb1608032001d03b27240edd9bb9, 0xd09819371c06cee50c2e07740eaddcb9537a781cc909000041b98c000006735e067260ef36bb3cdc614c20c0770e9b03a6e182ee5d03ab17da43478e221c781b939928e2f80001072c3880003b766615c96087721bd6203d, 0x782e5cef985000e751b9bd708da4d266b0b8f070507120c42400019cd6e4dc90be180d842db8fd085fc849854d86f5d367f0b8e501ea17608e645f000724301b085b294e3c1e97f0e2ea4c2800730171d194a00016dc797f, 0x78c1c5e0bbc000e2c8738b00196dcc90c0e6d8ddd800032d805f05b6e4e980064f0722f800392726067358be6d2f19c205c74da3f390717820640005c0b6e3f4217f300f05b987174c0008483d20c61581399786789b9800, 0xce8dc8f0b8e732d8ca436526cdadbe98352ef05dd2c30dc00346689ce800162a34768f00f0b721cba308765f6c28d00038e732d8cde8e56cb9b49b36b6fa58de00006088ec0ce6b6c0da00d38b308e24b23bcc10ef400369, 0xcda438a6372298001d9b04732e0cc23c6468dc82d9c2180d9f3629934ce5dc41dece800008674468001de9a46088ec0c961706611b4e830e41c80023b0339c43739d2c200327e570b2274373c375e17962839468e11d1161, 0x32e0cc23696e416c6029973aeadd49c2ce8e65c760c023a13060006fcdf5dc3b91c3a10003b3608531bce7421ceadb926e28ef19c1a99384d8dc7136c18df73a000766de48737228e6f1c1e74000ecd82399ce8e49b4b61, 0x724dc9c796413ce2d1a800cb643039b026beea883182c0e8d5b314c000c04098720008ec0cb0477a1c8d20be2c2dc9c185b308301b4a99c186f1ccb973859e5d01de782e21dc14c0279cdc48130019372be5502604c0023b, 0xc0cf05cf3b0ce981f38ac277a389b036846b8300c6847339b0f0018001a4b300c230cd8d1a1c271fa1000651ca80600c000ccda21c2186c18000083ba77a0006068fc0c69038b602c88d5e0bb026e76f03b6372f9e580800, 0x73a1b8000c0d1e61886b5f13a0006068fc0cef180818532c0cc1937d06e21b1b8f0b2784e13a003000327e576d0275b4b830b3a29e1baf58a0e5d138f3c2e39ccb63290395b29366d6df4d31836ceeb11b059000c046068f, 0x2c171dab650001bdd039f702069b037d290e9f38bc3cb6ef81d181c149b9b31480001bdc081a6c0691b93a07649bce13a86d2523478c053238d80948000ec1cf236602001b969642ae64a4000d1aef703bbe716d833886e, 0xc18000a396671eebc001dc42a6f5c783f750e94f10e66c6ea0001c3186d8dd4000722e2db4870745994b11a56f59b49b0116f8e8800391716da438606c0f9b5bd16526cdf1d1000348d9735e077160007023b349a5f3583d, 0x47405f490dfcbadf01fe5ed099780023a02edeb3a1366c7a100023a02ede86090a73ce30ef6740004d87336b34adb1c50e4cba00008107742311d9a3a02fa486f90d606df1e203fcdad8f2eb7a71885d0b14972d994b2e09, 0x40b123a02fa48838df58a17b36e84c18df1b1a972c6785dd665c10781c0396cd07011d00026f977060000208e80b9071beecdd0a6fc18e832f66dc0c0ff39e6571cdf1c4e741cc589dd16200041dd0a6fc18e80623b3, 0x774398618167404372e8000e0df1db8e6774001c8b616d2045b73900000403836e1be41dd4390cdaebdcb26e4de30dc2bac6c6524b190a6dedb8000100e0db86f907750e411d162740b0873b0374a9b1d60c16d6de8b1b96, 0x41c383916f4ed4608e307a58885684cec9b346000214305d6684000e45b4b611be3800b6712c59d000391745975c503d716da438136186435bd3a052f81f39b8ecdb97b2e800ccad88a4e5e000e45c5b691c01c1c837c, 0xd200003823bd2ee45b0ba26f79c86fe9077ba4dbe10d1c8e834800007e599b3e930008ef39697722d846fe5d07edbb48000724e4d1d870d2edf1b08e621ae832e8001c01c1c8b8b744da483e5d6f80454be6d75f9d3463a2, 0x750e9519e63000e45b4b611be41c7003dd1eee9d43a80008edc8870d2f9c9b0ba21bedef4867476d9934983fcda58f32b80c11a54000706f8edc726930001c1bdb7acc99900023bce5a5dc8b611be1c3480c36f80fcb366d, 0x2c0e00c11a6740b14f13896c63907336d2c0003033672cba3c1e966c10b102e1df712e81c869107397db096000193f2ba96072581da3601ce0e40039e71877f3f00007b819b3966c0e58c8338070b98f0467f7419f9c4ac2, 0x606e78b0000708da33326c180d84e2686d0aa5800391d24618d33ab70a8ccd30002c1819b39662cab102e66c6d2d85cb66617c59400160c0cd9cb339e7001c4c1b696c2e5b330be2ca003033672cc0f747e63cfd82883165, 0xd2ee74b0000ce4f19ceac40008ef4bb61ce8ee8b30002c0595c93934761c34bb7c6c2435d13a077adec721650005830336734ce114b1a417cd873a23a76e594006066ce598b016534ce114b1a417cd873a3a2474ed9d0608, 0x2fb35b68466529b4b61ccc528000e002cea0d23657179af3f90673d828b2800d2a2f9c9e6b6d0d830316046630b3026f6c79c9621c275261838e0a468ea9cd9c12c0000b06066ce5972e9a62cc2f9b4233589999b0b98, 0x20d829cf6080b8ee5b08e72c0000a536013c0f40d368cd781b300c226edb5b085c73ce00c13a02ceb14b00002c00f7479652cc2f9c9e6b6d0d80a560618597ca50002ca599c99660005945f03d294da0b2233584b15d2966, 0x749b937bac34c000a566b6d0d83036602c069b491862c9a246010e26ee3db19e13859b0b00002c0d81b466b34ca59c226f34c000a51666c21c42e39e34c000870e77665980066bc0cd80a503dd1e278b036343085dca607, 0xe243837000181a3f03299c14c0c9be8378aec5b1b8fc0e7843790e0018230306e766ee4876076fae30379363bcd8c370000dee81d91484da8e0b03bd34cee5d89a4d1b82b2db6671e6074a36c6fa4203780077aee746e5b, 0x421808e177aee4718c073878c87000c0c0602db7271e43b2fe89218060000180b6e3db96066d2f19c21a473a171b43bc6e66003768d42e431b190e00181dc5b944661b8000180dcda5c205c030003040c0d1f8184e86e, 0x34816dd338f7761cb2da17728421c1e0b2c2d8486073cbe420001a4d06eec3903d3c596d0bb971c02f80c90e4d82f5b4b7429a423301060e6174840000201742e800cb669341872298eadce984764f180c297d0e4188710e, 0x6bee09bb9c2cf0eb4a4000348303479866d397b420c14d99c0ef0000b65206068f21a439d9bbfcf2dddb135f30cda7328c1d099dd361840003034790d52eefdbbb5f30c58db4e65290001b1b716ee045df90e0003805f019, 0x6cec04d36080760032d81302600335e660319c8c200003251c7009d0019c4d23927222f9c783ed24e744ee8a786785ccbc03781642c8007222f9c785b13ac0ca460613a001d985b181a3c8690e3c2efb389a4290edcc21de, 0x6d27782f3a04de9b9d603b0006902cb616d2698a50bed209b91d3a03bc001b4b61cdae3f3a9a66c6785d03b24de9bb4238529258db79a600030f063a034c0030503b076001df607c0cecdc785b1800ef2736371c4d9b5963, 0x476ed9deb9878c05961361ce999f483b3532001c8b8b744d851a00013a16f478c030804cf1bbe76781d4b9487647782f1e30019e42d8e2181a3c09bb307639c9bbbd21cd8db8e733bae81809e30006902de8f7660ec2c948, 0x732a59c0000cd78184eb686c19989be726c68ed4b1c2466eadc00004765285f3936d0d8119e8873a619e36664dcd854b39852c000f189d3482f91d8e0468a673a693cb6854716793baea01fbc46c677885b660008d070391, 0x7e589b19de21ad980005bd1e04ddf3b377ea5f0394871cec8f081300027735b9270016cc20c072c0001ee8f20c77f03bb07240004e9e36cd9adb06067000f74783e3be861e236321859db300013ada1c00c03888550c672, 0x17cecc2cb6974405f033033bc05c003976e805c0b8006c59ef4210a1839d9363a20001c9d9b8f1c00640d13426e311bb68470c785ba366cf2c0f40bb2470e580009d6cce58d201317c8edc8a345339d349e5b6d2d8483679, 0x21430537a6cce19e80b8001c02f88468f180690393b30b2da5cb38f032dac0bb66764c0c2d3b002e0034787271ed9b3c983606ec8003b371fa3c601836d2ec0f09497659b408983000e3808a976c6df49bbb0000690390e0, 0x2c042335e060e4e581eb6342e78806e664d8d85d2e8201a00070019034421e338774a03806b7401a0032965301a03400652ca60380700021859c72ba072c00137a6d70e420001a41c02f88468f1801c9d98596d205c9ae84, 0x7ab08068001c0065b201acd7819b4160210035c7a3326ada5c23c6d00e95c48e43c4d8c06800032da1c7a33cd7818b0669380d8742b9a7318283890601d81db7935001a3c1e93517ed8dd71c33c4e94070001c0065b401a, 0xd1e300393b22684dcc22966ec8cc38babc146fdcd00d000e49c794a0e2c0c9abab7549b43880071e529cdb9a7246f9d569726ae4800135d2eec800692ce4d87349350019af030e0032da1b200d2c88d72fa33184397363a5]
private def sub_c_0_1 : List Nat := [0x768ef00068f07a065b0368cd7819da164cbee48613b40000f40cb60034581b466bc0c421c9389754e97413c66c3999da000d1e0f4f136326e391b6baa000b0962ba57240004e85bd1e300c21350003800ce6b6c8581b400d, 0x61b7c1adb2d65f6b58d318c0366adfb556ad753008006b9635a6b44c016e300800afd69d86600001862f85f167b7fc0035a6b77f1ad800cb0c558a800781806ffb5d78a00302603c00d71e00001c00640b80d6d04d519b80, 0x632c6ae265d000f01e2b5cc04d758ad8cb3b8470fe2ec258530b617c317c2fcb5bbfccf300da9c06c6adb5adb7cd270260b0015f2c3b29c080032c307c06001e2b5c781809aed8cb3b8bb0fe11c258530b617bff6370c5f1, 0xb8b806e532fbbd6fda6d7e62d686cde2ec25851a2616be385f0c59b000cbed9da769ad3ec3599b7f9d9abd9bb84c16cc800cc6c96c3db7ce19d8006586139c000658af969584e63000cbd96b196356cf2f000af76a5a734f, 0x626c4c005b9b12c3309000b36f01e2b5cc04d758ab0fb3b846f8e18c037fb05800be0d6f00800c3f8bb09614c2f85af8800cb0c3d8780078ad73013c0c1797596b2fb36d39a7dd4b36001e03c56b980b05e5dcbccb6ccb18, 0x6bac518b59fb197c59d618be1850003c56b9809e034e69f752bf5a765ac698c5aeb94c4f0c5f1b4367d8a5840015ede2bc0626d76f835bbe57f99634f6b369ed4b1a626002bdbc5b1780af7b5c6577cac233b69184ac75ac, 0xce198edbb29be200308df1be0002cdbc078ad730135dbe1805acdfeb320032c640b08001e03c56b9809aed84b0d5ed96e5eb32c62e55bf69b5fb0a5a1b1b7c70c5ffbe1806c665dbfccb4006586239740059b780f15ae602, 0x69c0018ce01be4cb40059f658cb000319b436798a32c000cc198b516a174d8d00078af01ae6026bb66f05b2d658cbec1d7bb08d39a7d99c317c2d0d9d6296258ce41b896b98d319000c67385f1b5cd1d82dabb62cd98c800, 0x6a2d418e31bb86d700032cbe18618cdf26b77ede032d6bb7bec5b3bb1cc3989d836260018cbc062acb2f8618be4cb5adb5dbf762ef7b586777f6c734e6376ad9ab13b06c39a700062ad76c5b39b6d6f9a83466175eed2b35, 0x6b96670c5f0b3ad77015a06336798a3c5af8d45a8588afaca999d9bb60c718ddc3b36002c230662f906dce036ad70acd800632f02f932d6b6d76fddef6b0c3efed99000d398cbc06597c30c5f265ad6daee02626cd6be5ab, 0x69cc65e2d7db4d8018bb1cb82d730c5f0b396798ab14b4166400319be4d6da2dfb6b80018cbc5780d39ae599c317c2ceda0b3cd76c2314c0566d9ab316615f5a6351ba6c5f20db1c06d38005a2b839118de43ba6001e034e, 0x6b0c2efedbe672c68003c06bb809e2b31635665a6330b836def8d9a62ac4ec5b25626001a731978b66d8bdd3b58d2ef95adc30c1af859ebe2002beda660b74c0057eb4ec1acd800660cc58e31bb64cc0003c06bb8098d331, 0x62f6c2e032bafb801a535cb5b861865f0b3cc5c00313780d770131a6a2d418ddab69cc65e2b17b60caebee006957cad6e186197c2cf31c000c718ddc363600189bc06bac6731da5af8c559658bbe1862f95ef6b6ceefdd8e, 0xc317c18bb170016759631562e0018cbc06bb80989b1a6a2d418ddab62f7c30c5f26b6c4c00313780d770131a6a2d418dbc563969995db062ed3ace315c07682e159b6acc5c00313780d770131a6a2d418ddab69cc65e2dc3, 0xca594c530a6000c4d6a31c0019596a2d400194b2a0cf19e00189adf6360032b2df5be0032911d23a003088056340030f8080100018bdebbd2d558c800bdb7baf535462e0018997e2fc00326e562fc5f80031362ec4c0032d, 0x5060032b2da5b4003296561f43e80033043ece4001aa14d10598000ca27ccf9800c9b9449e13c001947299aa35400329e5543e87c0031320acb400652cac4148280014c33078502658003296561e03c000652ca833066000, 0x781a4b393611bf9a5e0000476e740ca336d0f00001a4d2e8edce819466da1ae80017cd6dc7b5c0001cb47a3702c6932db6973a6f5ad800cae4f49e800627899a8000627891a7000b4167d8ab4c0019472a1cd39a0032aa83, 0x6d360aef314b42c56c039c0dc6010b8e76da59cb3800034e54e79fc713664739677380006023742ad85c7b723499af03363218e39ce1672fede5cebc337a391c23b90b8a5ddc167000ef54c0e7b32000393c078a001c7b5d, 0x766c0cef183c0c60c0066b348d79b1183d0e85db0bb0306000de215181a3c4eb5b348ecced8596d29bca5ba53bd9b4f0e0c21d6680064f0f01e000135700e700001939b87da635ccd6da1b03c50340f747bb446e6f4e8233, 0x76e7b368124a6e1ace18cb56c28c4c2a92a298b38006246321bca017263000652ca62e45c80078ef9451d9c001960518a30019372be5102404800650112224000723482f9d98596d3a100c983cf0ef9c3607cf6ec000072, 0xc4588da7350c4e854fc8e2bba73cc480039b87da600900601f10621c4588da7350c4e7389e8192ce854fce8f181606ee5dd0e4e718a3343482f83c582b01669d98596d3a11d80e277e73cfdbbd6c4598692b3c0c2270537e, 0x6baf005f23b7228d14ce93d219c9b083f380588ef0e221a859b1b5d0006905f23b722a673a693cb6da5b0ba807e589819de566000d20bece9a40fd800476e4748697ce4d873318c00059d4ca3439b87da600900601f10621, 0x7564dcdfb6337e0001ee8f46e85ce01df6c6da5e20c2d00e6c0060acd6691598bed20ea00b2b3000e3ca539b8540645f66b6d181919871d1e4180b60701cdbcdf1c075c0380038f468418c66903f6acdaeb9a854001c794a, 0x2948e5373686bae4dd5800722da4d266bc0c1c1c5b7b78cedb49b65cfe8ef39106c14e791b3671c0ebcbfb5d000e3cc61fb6ba6300038f2940645f66b6c8da303233736f00dfbb2736000fd98c032da119e6bc0c5294b379, 0x3be00008564566000084673be000c61df870574c6000c9b954ae95d000042391df00040c5cd323180032965620640c0061fb0242c0038f01cacdcd39b5326301ee8f02cea10b9dfd26691e23abcd6b17033a06c642c07000, 0x3ee0032b2e95d200328e533706e0006534be97c006534ac95800653caa8bd17800cae4ec9d800cae5b4b6800cae54ca9800cae620c4000c2386ee65cbb419c1e2000627869d5800627865cd800c9b954a915200077d598f0, 0x3708bcd69cd2790a8f9c48870cb6414cf3a8bca77467001959792f20019472a1d43a8000a09789dd0e00064dcac5e0bc000c9b944a0941001947299ad35a0005c9b845eb6974ceb85512267b2d86e001899f7854003289f7, 0xca394cdd9bb001122674a0ac874684d9d0019472a1d13a2001898deac8003296541bc3780031317928000652ca62f05e0004be2e4dc22f88a2ac678f59d6bca834ea3a91c800652cac3d47a800ca594c558ab0010dd2f8b9, 0x8cf1c941d9d5e4bda67d9eb41426a22b48ce0032a2b456800189af65ec0032b2f65ec002ceb2d637122755a5b3a002ced9eb4169684cee3a36740031341569400651414828003133b568000651ca8768ed0006266eecf000, 0x9050946c5ee00194b2a0d81b00032699d33a000d68ab8a77b40022f3702e621de9000c4cafdc30019372a95f2be00189a3246400329e554648c8003135236f800655522a440031350f6740065550ea1c002561726e117c37, 0x33e67c0064d33e67c0064dcaa56cad80062648891000ca448891000c22014018cf1eb7bc0211d2787ce2a9d428320af88001b03f85a506bde003296531682d000652cac3f87f000c2200cdc0b9bda0152fc5339a4f21319d, 0x1ea476f7df28577fcc9dee001934c9993001844028049050acea13e8ab7fc006110077b6f880519e3d6f7922008474a095b2f067e2accba0c7449f59d57712242d9ebe400189abb5760032a2bb57600326e5127c4f800313, 0x5711547d4ee5e4bdaa0601c0400189a8350e7ccfbccec020032a2b85700030880300984f0ae16c2ee6dd5bc4bdd7a4a9a3b2da6e05cded00a97c678f5be33ad795069d4752f9000c2200cdc0b9bda0152f8044ac8bef70cf, 0x1b13ba2aaf2c1733d195ee0002bc698faa1382c00652ca834c69800ca594c578af001844019b81737ca2993c39a01309e15c2d85dcdbab7897baf49534765b6f68054be8bef7e02905418bc602001844018043e6734029d4, 0x6af74cfcb225c8e3e7ddb84fd85000658cc6c9ec3db7612c240059b6476e583589c0400322645be4003088054be2e4dc22f00601309e15c2d85dcdbab7897a6f6dee2a68ecb6df28a67349e42a3e78096d31b8712095d9d4, 0x6998730e988b09904d69cd2790a8f9c38904aecea0d85713b9792f6a81853058f58df11a0d86b2b2449f837b0589f4aaca3c300032802c0580032c11222400326e552b25640064f0d61ac00584c8390b225f2c3d80b23b09, 0x2e8000a961100c0152fa2f00601309e15c2d85dcdbab78854c7013b4765b6cec7235a7349e6185b4ba6a02b8905418bc61800054b08805b7c00ecea32b8601802613c2b85b0bb9b756f10a98e02777b92fa5645e8ecb6870, 0x2353ec00652234468001882a63803823b88d70ec2641c850808937b4fa5561d02c7ba1ae37e1ec0591184b57ba67e5912e471f3eedc27e4fc0032c2414820032c23e47c003088050088cae1c8b90e5d21c6190019372b174, 0xb0990489153722441bd9556da8ee7dd64c8591c25e460cd5ea7e9a99ca1808ddcdc06a01bd3b5c12afceec02236000c8b056d846ec6df766e46c006573226440064f0c0180006583526a4006500cc1980064f09612c00313, 0x904ae2a00f5836449bda7db7d8730ee148de1ade7e423a88c95de0b88c565f802c4fd4245cc702ab0e48de4cc97927230669fa6a672a73040df14b8115048e1bd36382c859aab8c9a63b016000ca008010000cb09cd39800, 0x1fcae2a00f5836449bd9556da0b09b1376f4db140191b9a0b000152c2200c0300500984f0ae16c2ee6dd5bc42a68ecb68e027719ecec728549592fb4cb099070c18835a4f0f9e1947d4a97b1b8482bc8385ee1fd0e0e6a2f, 0x8cf6770c47235a7349e1f3c328f8162da5d25d2a0525568ae0bc484058000a96116996100300300984f0ae16c2ee6dd5bc4c82014a9a3b2da3809dc67c306212b25fb3b1c8d693c3e78651f1cdbdc8bc383918714aa412f2, 0x4fa9faa028200195547a7e000c4d27a7d00195158a4f00194503a070019472a1d83b000189a2447000329a4f44800329e5544846c00152c2201801804c278570b617736eade21531c04ed1d96d698622c264100a8bd2b25f, 0x804ae0ec4eb39a4f24147000141d3ed44a148ca010005b4ba5410fa51f41ce6ceb9d481d58800570762759cd3e77be831b445911a9fa8351e00329e554588b000651ca66d0da00035a46c55a389d676103cea5ec3fa85444, 0xca27f8ff000570762759cd2787ce4144636934c00655518a30002b11fc3e8ba17883ebd974ada50549a384023688b1309d89d70a8f9ccf8ab11ae189f45122e38000ca795514228000c4d30a6100194d30a61000a08bc2f6, 0xa0f0093eaac51942aa1a32af40032a2ac55800308b4c00c00c02613c2b85b0bb9b756f130e61db0990721644be587b01647612d5ee9b22b7162182cfd000b69748fa504ac4bc0fe8e0a313f4d3a0e736759fe40f11a38000, 0x736eade21531c04ec3834cb099051f23d43227e68bd938c081d237b19387800658192324001b015f11b0d000ca394cd81b00008cacf4cfc320032699a33400326e512885100027d55942aa1a32c3000326e562e25c400282, 0x1c04ec1634c3111c17b57a1ea3f8bc1718361c30e61db099070c483288574cd619a156815dccf905292e1d9db7c6d30d4449167cf0a46f0d787a828c5536a71ecbb604187800658538a7000152c2201801804c278570b617, 0xc494444fbd90e8081bd8c976cef40b398546be9fc6140019432c0740e8000a961100c00c02613c2b85b0bb9b756f10a98e0276d32c264118aa6d4e3d976c083120002a58440180400c01709e15c2d85dcdbab78854d1d96d, 0xa885113ec83c28000a961100800f0f28300ca311415900b84f0ae16c2ee6dd5bc42a68ecb68e02760b1a61888e0bdabd0f51fc5e0b8c1b0e0e470e61db09906855a04faaee41c82948510da22c99f112e19f3c2922e3786b, 0x5189fa6744427d874da61c0006c0e8c84c3a0007f2f62f07f903cce889148aca2c18b22a8289fc3800329a4d49a000a961100601003005c278570b617736eade21534765b47013b058d30c44705ed5e8b8e1e51985119619, 0x6d2d85db4e5a3e37caa9a80f0e05c55a10f4919d18e338ed88e3800cb091923000ca19603d07a0019432c04308600327842084002cdd897f021320000c9e194328001c08ed7d20ed1f8980013ec3b878000fe5ec5e30e4cf, 0x2f05c60daf62a68ecb68e02760b238070722f3c32c6fc4d66ce3b06b72211b4b6114af9e8f86038e000a961169801801804c278570b617736eade259b00abd8bc1882a68ecb68e02760b238391b09906c4e4010810821860, 0xc015a6613c2b85b0bb9b756f10c41534765b47013b0591c2c264108410c3007476d47e0a95547ce060a8001c01c11d9a4d2ed9735816c0ededdb0c9c80000a961100a6d0018f569801802613c2b85b0bb9b756f10c40fe, 0x2a5844028fe5ec5e27e803008019a6613c2b85b0bb9b756f10c41534765b47013b0591c038391af45c47ac1bc286b48da3849b42ad027d5772930e5be8886d30f46f0d7898e3e406d2d860abe77f0296bd0002a584401804, 0xc9e1f43e800628e45b4b617f037c3c62600054b0880300801802b4cc278570b617736eade21882a68ecb68e02760b238070b09906544a42b27353e8cfa8714e0ddbe225521bda73c380009e1719d785000652ca83746e800, 0x80e6c09f61e7e8f453086023b47e0d8a582a000a961100c00c02613c2b85b0bb9b756f10a9b916c2da6bd0dd3b00155c0fe5ec5e0160e02768ecb6b4c3106d2d2c82c3c6b48d8ab470935414458369f8529c77cf054e3800, 0xc0b3dea83d19688c00152c2201801804c278570b617736eade2153722da5b08df69961320da1c077343e991af476002ab85683f8bc1884765b47013b0591c0d81f3c3d3ae0222c1eb1120d91b05229712488a0688c14800, 0x22db8148002a58440300300984f0ae16c2ee6dd5bc42a6e45b4b611bed32c2641310014bc626b4380ee687d63c41ebd2b85683f97b23b2da3809d82c8e071e04a153d6e3e0a8294473967359eb400b6a1d09b7d86814800, 0x984f0ae16c2ee6dd5bc42a6e45b0b6969961320842086ed8aab8a712b15db8116dc0b400152c2201801804c278570b617736eade2153722d85b48052f0d30c4584c8389ad0e03b9a64414bf808410ddb155714e2562bb7, 0xc2201801804c278570b617736eade2153722d85b48051fc5e1a6188b0990701dcd3220b5e4e740840f51d3b738e5554bb8a76a88d52000cb0a91118000e0deddb0c938e001c8b610e0ee9c837b76c324210002a584403003, 0x984f0ae16c2ee6dd5bc42a6e45b0b6920e3803834cb099054037a26cdf008bafcdae4000152c2201801804c278570b617736eade2153722d85b49070e0d32c264108471c1e955500e29bd3b5d08b0d37a6c74ab0c00152, 0x1960768ed00054b0880600601309e15c2d85dcdbab78854dc8b696c237c83d7a1ba76002ab81fc5e07013b0e0d30c4584c820a5525a160a1e2e6bc95879c73a3a128e311c837b2257b6411b44d3160148002a584403003, 0x5ec5e1a61884765b47013b0591c038584c82a6ce3671ce8e85d9947322312e6d74c06e42d0b7b6287720d8ab1ea476414eb3687ce2594700044864ded77aec6411dc1da6d1162618b09a6c4aa44bc87a8f9dc0000426aaa4, 0x4765b47013b0591c2c26410521aca39dc836b0c211c7b9a0f4aa99160ae291d5a176e88d4bbb5052000558f59053ad16601aa877000152c2201801804c278570b617736eade2153722da5b08df20f5e86e9d800aae15a0fe, 0xb9a0a400152c22d32c200600601309e15c2d85dcdbab789904aa953722d85b4ac30857341eb8a322c151d5a176e88d4bbb5084000a961100c00c02613c2b85b0bb9b756f10a9b916c2da6bd1d800aae07f2f62f13f5a6188, 0xaf4ad15c1d81bb8530e029349a5db2e40cd605a0de0719e771db06b086f24148002a58440180600984f0ae16c2ee6dd5bc42a68ecb68e02775e8ec6141ba0147f1780e0d30c4584c820a4e68cf8a706c8937b0859d0c8b90, 0x8363605a12aa095cb0f2215593bae6c8240e646f6b68154878006522544a80013c2e3852752073b8000558cf1ea47547d0728e000a94fdc2200c0200600ad3309e15c2d85dcdbab788620a9a3b2da3809d82c8e05e17b0fe, 0x224878001dc28f1c0ea207948735564ebae52a18d8cd2b314f0c0dd4bc000a96116996100300300984f0ae16c2ee6dd5bc4c8254c7023bd2e059b29a4cd781ddb29cc819fc8360a73da3d0ab6400a5b49d82c05251cc4470, 0x3111c0a0c38360744f9d03ae48846c5cd8a464455368442000a961100c00c02613c2b85b0bb9b756f10a98e0477a5c0b3653499af03bb60e0dec0296d2760a4ee02c28ed30c4470b099050f25e9dc7449f1f39503620dc52, 0x2760b01494769862238070b09904d26976cb9ac0b6076f6ed90f141870884f99fe19b14e2912a43c000a961100c00c02613c2b85b0bb9b756f10a9b65cfe69335a3bd2f81c8360a73c38347a156c8014b693b0580a4a3b4c, 0x360744f99fe9d6c6d34a7d5772930f572368316292c300142519619a86a313480028256e1c1b03a27ccff4eb6368862259d50750ea12bb4bc0006c0b4a1088400152c2200c0200600b84f0ae16c2ee6dd5bc42a68ecb68e0, 0x3100b23802928e9790f1dc0e106d61cee368752d2c0455929241282636108e36749ca646e6b906f632476bb1586000a961100c00c02613c2b85b0bb9b756f10a984238e108005084502bea15be99d11d96c04000978ee41b, 0x788620a9a3b2da3809d82c8e00a4a3a5e5863605a61e9dc81c951dcb4b01156482bdb2910f070b0990421112ce8dedc8409000c4c9712e0019489712e00054b0880300801802e13c2b85b0bb9b756f10a9a3b2da3809db4c, 0x25c8ecb693b3100b23802928e9786c0b4c3d3bad2c041a7026261ea3b8ab24124da5481c955ed948e450f3616d21c0aaa80444e41bd38170c470e40c46f0de00065839072000152c2200c02806008d3309e15c2d85dcdbab, 0x1c04ec1647005251d2f2c31b02d30f4eeb4a772022ac904a098d9ad25481c8dc4551933ae1ded25c1c2c2641c07025bc37b238de93e154846de000152c2201801804c278570b617736eade21531c0d32c2641c0768402ac3, 0x35a46d26a8288b4a98da8c99d70dbc5cd322c1416e74b4210a263c779441caaa2270c3120ec2410c0a4001071c0ed8e42231c4854deba3380305b166820e000a96110060100300569984f0ae16c2ee6dd5bc431054d1d96d, 0xc1238c08e6507b9b5b190a292e3043000c9b958be02d00054b0880300801802b4cc278570b617736eade21882a68ecb68e02760b238391b09904149473b8879b4b611be979618d81684b89561e9dc81ed2c0455834e52482, 0x26c000a961100c00c02613c2b85b0bb9b756f10a9b9169961320955716da5b0886b9a6473a68c52eedddd23a07a21800152c2201801804c278570b617736eade2153722e2db0b69699613209550e0a01c837ace84d9dab7c, 0x518a0e22a1e000aecea4ee360744f99fe9d4c6e84a32b3d50e2428c380002384a0ac8488971495587455a4389dd2190397c90706ef691232c001899552f8003269962aa00196d64941424d84ee26c750a48009dc6d2d2c04, 0xc06014a9a3b2da3809d9880591c0149035e40b4380866f6658e02ac3a234d5a4ee40f6952f2c3b3b6fa9f9719077b48e1126f49f0aa42323800223c48518b0c005c32fd33a2428c4bc0009b1b03e67fa841b44593aaa10f5, 0x8413a8578d3369420aa0002a584402803008019a6613c2b85b0bb9b756f10c41534765b47013b0591c014af23a33bad28d360b684c8e74722d85b488608441e2610700054b08b4cb0801801804c278570b617736eade2641, 0x20f5c8669363607ccff5088a66d07acea20e000a961100601003005c278570b617736eade21534765b47013b6986201647005240d791c00e0219bdd84c82ab0e8c389dc6d1039079485c4aa5062257b4838002f84f0c9971, 0x788620a9a3b2da3809d82c8e06473a1079415909112e292ab0e8ab48713ba431d42f92920d842084000a961100c00c02613c2b85b0bb9b756f10a98863239d1db0706f601414af2206d30c423b2da3809d82c8e1613209c0, 0x756f13209882a68ec380e02da4ec164700520b481af210cdeccb1c043cab0e88d32390e2775cd36881ed2991084b0cd259db7cd81b453f2e320926deda542a8030002a584403005052bc816803008d3309e15c2d85dcdbab, 0x468a673237bd26624070726b7988bf83dd1e595d466b6d1a200d1d046d818b1baab05779d2e7c62873c681ae4d968485b9562ab92c0334516631885a961077c0321f92c0a400152c2200c02006c2785402b4cc2d6130bb9b, 0x6da591612c574a2180000e01a0340004226ae0021000032da335b8f0e28cc21000032069b03a63482fb478c06fc1c9d98596d39ef036073bcef98182c0007370fb4c01200c03e20c4388b11b4e6a189c9e9ce2ce8edc8870, 0xb2109cbe6bc14218000196c006b35e062c0da02168f10c4d41f2183888ccb23896c6421e313774adb47204200010b4783d032d800d66bc0c581b438f466034433ae4dae48b236d78c4ddd2b633c421800360034da137e66, 0x2c25343990c6be308000e00320b1b6389b322186036d1859af388590e596cb083d7846158108600181b03e5f1ca2785f0590de43061000032da06166c7682791989e0003800c82c712db07393426e0f5c53756ec1cb49216, 0x180db4b20be76616c393bb42e535ca66052e30872800021a38610001c00641636c13c39c9a13707add5bb07242cdd085397ce5a49d10c213c00060e0973c308000e00320b1b60c06da30b35e06cbe3944f09e0001672dbbb, 0xc9b958b41350002acd6c40238000d82288824300065347842c0031320e41c0065349441c006545340a4001cdc3e00f10007012d3310e22c46d39a8627052ef0430e539f77aeeb33012001de0e00320b1b609e706dc1ba934, 0x2ce002f4c83a0e0b4b080063487c044ee1f4b699ccea5060269d9532a8000148cc43e41c85b302185654191c29d22e3d17c2a60009a9362713f8a494e000b698dcc49ca8a2cf51f29200326e512704e00064dcaa5389b000, 0x32c0032b9422840018d21f354cb0044ea2787cd9c9545060329d961318760c880019859cc498c3e6a3220cc81f463000443ac640cc600098e59cd553b5585a174985a4c6240022f371330c2800a074f1141680019472a1ca, 0x43c8f0003133be8780065454e77c00503a7887ce80002e8744e51fe39c73c002da5d33ace70003544e8b3c7f39400326e512744e80011b2ac33c7ac83a0e0b4e2000c9b954ab15600087cd532c2787ccb0b391ba76146443, 0x3800cb836c02f9b93b30b416ce168f1c4c10f03a04de0018d31c01033d8d91d6325f996d253225091e00c21746c7513584121cc9a4a00194b2b0ea1d400067b2c3544750f90c20f7a4cb4c75067119cab439e4fa429d0, 0x608d7c00234760c1000019534da10ab5c54e0013e0e0032e0d4d0007782793e0000e08d1bda991c0e451d8e242ae54070722fed6f3126fcd6da00d693c0c8e5d53a54720001e816584e61e30e077821937b61188065c1a6f, 0x379668a50be3f68ed1a299cc9a4f39236474e940b80002c610390bece2eccdf8006f03000b0720339adb039c308109d960a37ee68c200002c1c80ca1546ed71d93726f2de000072738f03333c66e40000cb6854fa3c600e2, 0x812001adbb77740005f019348ecdc7a7c0b36681f3696c2e1b423b576e0000d67b6d7818d2e6d76a0011cb5f37ede5c8398000df1da390000f15ce37c00005dbc0be6b9669bc8000e08d1bdb7800005dad80e42a3034789d, 0x474e1b4201a6d6604d2bac7049b8c08000e03811a37b20c1c8073bf75ae000bc58000de0700160e505604ba1ce3074003796f9024c237882a001de07273803a0480037eeea04b907740000cbba6c0069b426c4666f11ab87, 0x2cf3aa2a9f3494000dab9836ceea0e981910df24b0005321c11a37bd279911c96534a8d8f03a59100014be8f6e61c07037b2caea10a80e46c6933117f72d9adb1e0634a000d223b722381bc458cb6da5b0b7901ce844e83e, 0x9875e8000c71d58bb0fa324714eaa4b1b5073fa619cdae80032965418e31c0013826d30eaa00034e7149c47b9cc00328e5438a71400651ca669cd38003a234e2acd500002067b1b634cb18e11d632c5dde24a16d258c8d02, 0x15d050e0900194b298a1142000638eac5d87eba1d15595e96d31b9893951459ea3f5d0000c71d58bb0fd744fb5e96d5389fe8a2ba0009fd4dc8dd7a00031eba57aa1d5d00061f1d431eba5016378b91424da933face9cd, 0x1a63e857cc4c819140062ec3f844f993e87989acea1e053527200008ff40cb66260019372b16c2d80030fd9dc5ca0f04e11c390f6311d127d592a4c7f053890002283610f70e000c3f6771728324447631618001934c3987, 0x4d704e2ec3f84541d9dc8a41f24e45001924ba0fa87b188e8d6465b92e6364cc9200189946c9800326e5128c5180061c90a8cacf4a087f92c0055f9885f9969b03a24fa42c3fb419240061130e4d704e2ec3ea0f0c624, 0xe47ef3b9bf82adf1c19a40b2da4fd8004f8a69d9a33cee00339072588e74dfa7c766590fd9fb00005b47a3b73aa9f3466c000064de26c466d700c66bcd0000bc179633994006572f25e40021e05339a5493526d55322e5e, 0x8bc5cc48d000018cb177792585b31a2fccb6104a91939eb3da2ecfd9e8002997626fd4822d5e8e76fa2f7cfc0021580627510b3d8005326fc0cb1962f995e166c73a5ec391fb6f86f5323891816602c8cb7159e800019, 0x77e6900cb830b2da5ae3c13c7821d168c000e740ca7c535a1519e86767a1c0023b034e25c1b9d4d88cc0c66b349a0db4a3777653730073ce6f0f43000d023800cbbc6d9a14003bc1c00b3408002724e1a613900195c9c939, 0x38924c031888848bb3f68e0d6bcf32af77b2f46d45f408815748bee1039f80065010220400643b777cb23e910019402a855001940220440008ef361bf0e4df3460be606eccef68ad1c00343e6c6f82f83939dcd0a9c60304, 0x532dec64e9500125867b1b658c72811679aa878bf11d8aa6c09f485b3ccb4ff2323e73ac81c48d01979a62622739fb4a989d2c01b4c42bcfc0007023bccb384a0942633a600065729fa580031b3e730f4a80005b6124b156, 0x658c708e97e65b408b3a1e8ab354f99b027d216cf2324c5979a600c3fd3ac81c485199eb3f69bd326ff4e68e7843b73d00084118b4b69c0008ef4d699841a6c0023b0e1a574cca9d34000b4935699a64006572d25a400234, 0x4d49c136c8b30f04e7ed3a0031761f3e70aa2667e00002067b1b158c699631c23ac658b97e7782da4b67a20e6a90fa3c8ab3548600c3e64f885ce698f22f22e7a0019149b645000c658bbbc92c2d85624a01033d8db1a, 0x779994a123bd1d154dfea4785a94000fe200c5f52000636cb0bf32dd3ba7e1013e2b264f50c41d449c2316a300195538270000c4d3d6a20019553d27a0006ab506a10004e8b3c7ed40000638ea143a7b4f8008f53f8b8e9e, 0x468a65bd8dad5a0018e31b2fccb7541595070835493985531e61806d332491d942d55aaf560009a134541eab00056cae319d540032b95c2b80021044c273aa4006a78c5aa0006a2d4d107538001f48cb5160b990c7353000, 0xd60000ad941997abc006ac924564ba006d5dab00016c27532357000636cb18e5022ce87b566a36985f996c20d53a5a1523b0d7995f6c82925ab4033d1b9662411eac0010ac034412744eee55cb001732e55cb63f72800070, 0x94048b5b6b7001ad8639c5879ad8005371d5ad61e1a7d6c0009a8eac5d87cbe1938fb082b26b5001ace81029a6e4d475420d680016355484031c50cfed660032b2c658c002f7eb1857ac800178d61ac40015b283abe220f5, 0x4fe000a09d42064a8a39dc837096524af18a51c004678e56775d80035a4f2416ba0019690f8062e264cab13cd6e93455a38d700335c8fe169abe4beb7001ac615eb90009c35b6b80019690f8062e25f0ab13cd64031386b4, 0x1845a6584c820198f3054fee911024b476e44703b674faf01038b19caa9b4b61cc56369b42437a37c26e758100d59fbfa06a00308b4c9fae7dd21a8a3e18165acc78f754336bc001961662cc00088854bb64feee5bf0ce, 0x7487a8e4a224982a4703b9530ef5d18becdd9acb205c6d20d400584c8229dd222247c2a54c3b6a3eb39c7e6917ce4f39364072069c483900161320a2014e8f5c8bb6a3ee2d402ce6d2d85d437a4d9a1053800476e751027f, 0x72002d2a0755834c031475860d751035001845a6584c278570b617736eade26418e1695039413a86d15a2ac1a60192f2c3465676df53f2e2c6c7ac829492bcd6a4dbdaa6d4e445a54314aec4c90c0d6e6e03b429fc53839, 0x6a0e453dbea7e888b88350000e69fb1b00d20a57a3849b4a90fe11c27855a6616b0985dcdbab789904a3d45536a713f969a3e8f51f3a44440010fe11699a590ca3ba3e5a4a380088eb0d4610399f5018d8a700046cab482]
private def sub_c_0_2 : List Nat := [0x2b28a24ba80000ab06980606a88b2d21f501a88da14188e5651449706a002772da9d46b49e5ef8aa3323f2800010aad2cea9dcb6911000558ad01acee5b4ba558a2f8cf502ce835000ad1560d3368750a0a07b4baeb5dab1, 0x2780b5796af67f25d26bc4a0caed2b4867f40025022874ef100059e4646c057c4774e000da22c996cfc000062e264cab13c55834ce8e5a43fa8b5b8f09f6cb1268ab471ae0060355005e07f4978888b155000368506d2c47, 0x8110909c8e5a6c7230980077821a9b00049a8e245c24001876421495580e75d4c3810000b897c2ac4f1fd185a8141d3f15d1568e2432bba7e5e07f4087f4000b89932ac4f0c2d40a0e9f926c4492e6d2040002e264cbe156, 0x180db51be1500087f08b4cb9486538d1e476b1d0c80000cfe90fdcac22d32c26412e264cbe156278616a05074fc57455a3850521ad05645774fcbc0fe857110da6134e2381bc6a922584c000ab49a64cbe1568c15147409f, 0x17c16dd3671766eed0bb94cb6e5c1e9e2032e0cd26b8704530a6a6c6d2530003a073278b5c000cb0b2164000058db70aa7cc2ceccb20bec2e0003968f1c00641636c13ce0db6a982c82f9dd85b42e535ca66052e30b0b000, 0x710609d0182000065b41bf6f9a3dda21542e8cdca6bd0003969b6bba6f30ce46bc001a14703bcc2e4d09bb765343113e0e543f72b08b4cb09905642c7d709fcb23c6d760000c8be7661cb2dbaed0c704a66b8001a3c0b0e0, 0x9fb728c997cb415915d835a7f6f93f2c3433af354b8c58e8ed3f9bf718002c2641a6f30e8f1e838c8f51f556748064649c805985db637070c4dcc13797180000ce6b6d1a20b0606c0ed8f5e8e54f94d90b1643c1821c6108, 0xd657be831d45773a90ca567892190c80043355b5e41f8964e50c8001d027e8f556000aa8e88d3558ad30990305a5f0ab13c49a2ad1c38c90c8bcdc4457180009e1562e2aa8e88d3558ad309af267e40d748067f487f08b4c, 0xd800018d00ad7a0b574c86d7dafc0064cb865fa676be001428bf31c90d498ae94443e6aa656bd0018b80500a001682b221e14ee330980037051240b8c000aa95a0062e264cbe156278ab0699d17f584d7482d5e5abd9fb8c, 0xd1e855b266102aebc0a800c9b95f2b01502a00288497d8650a65cd5d55ab7620001c03969b6c2d8600357b176325729fccb3abb080022f2bb2076080043e5c4be1562789c35a4a0245adb5b00063495926a287894475fa1e, 0x722de05b181813a3c0b48837a055c5baf000da4d235d6c0581b466bc0cf19c3b65210b11d2bb4754a65c5800632c5d32a63bd8d94000196bad74003916d269335e060e0e2dbdbc676da4db2e7f4779c88360a73c8d9b38e0, 0xcb6de5dbaa716c8b9300e2058efe192c89c347cd4ec5000c5dc8b7816c60604e8f02d220de8157179fc0034c1c0ef072a9ad0b85c9b8b7268ddaf659742cc51ba5982659840032c8fd0acc9bb6000c658bec328532e6aeaa, 0x32740b59ec1a800b5749d1d80c658bec475eedb30e7f37fb16659b573ae432d8be6f2d71dbbb354e2d8db03e180dc1826c40019fcdfb1962fb1516b9d72196dbcbb754e6d9170e2d8a0018d31c632c5f3f9bf45ae75c80be, 0xb42c56cb51f5fa99d229a6297b24001bf032de76337c2c0e400d68fd8e6f51bb87d900005a365d8e003428196c02f9ae59ad8c00215c55285b14002aa432c6b5100643ead1c62aca224f0b8b2c17314c91680b3c34cab17c, 0x71e2f919bb4d94002cf317d92381de0e54f9a054d685cc385c9a1378aa311bb20c7170ecb22f4d71b2400319d8b9ff64ec9000065a631a638c5f6436854ee0cd20be6b7a3c6005976ec108136916c981dfd980590c98a2c8, 0x172ba416c53245a0359b4cd89b2688497cca8ec0cecad8b9b0df8726f86905f379766a9c2c8c06d240982684b30efddab14d4965db60dbd880011db177783969b29ad0b85cea93426f355bb2166e8e5c850ffd1f7b10c101, 0x6be301823bfd481b0bdb6cb33b27658dbbd8bed5fbc1d9600285a9c0870b20784cd960032804c098000d4eab4e086da66c90019403606c0008658d171558cb0e8aaa56887f606a2632018c997c2ac4f069d02719b0688d40, 0x1849c10e901b2d15507ecb0000658d233767a1b66545a169c10db4cd9a0018d02969966151ecc00074556171554ad10cb1a43fb000319392faa80cec4658c658b95627834f6294237f32f32e6c73a1c9be66817cedd53b83, 0xb33a31819a6d15a3000019d888658d171558cb0e8aaa56887f6031962e018c995627834e4beaad96ef072a7c535a1761e172684df328c46edb290b37472e42b4783d1c6e20bd5ec6a9b35cebb4298f1b660becbf51685bb3, 0x2f56576680002ede3630bec2e6913e05d7661cb2de83298dcca600017c6909b9341ca9f14d37642cecc6265bd07ae1b4b9760597c2e85d00195cd11a2000065cee87d8b9b3340726f8a9dc1bb73482f86005916cc101636c, 0xa6f30ce46ca00193c4c098000c658b8061a6745d7e65d186ff676ca75e00332eaa032c698cb1737eef072a7cd02a6b42e172684dc62376716858b21a26e8e5ca66b8214bec1edec1c7b3134388a8a9c366d9662bb3800178, 0x55864d0cb1ad6cd3362171658745552b443fb018cb1700c5f0ab13c033b2dd7c2bcc26ff6468c6d0a9dc1b5fcb7a3c603b7ce4c105b0b8058db2ccd98628b3ecb898d95b3b4b3f409b232c68a526308098800c9e07767000, 0x370760a24864fa87a9dc8100db100021f14c6aa2048c0005c49e0cc1e0e3360d7075e40dd78002e255a81445156ebc001d15585c5552b4432c690fec0632c5c031931a6cb098a3b1c0a65bc6c51b59fe83497cca4c4000d3, 0x2072c22293c75e002a24cf3b0aa8003133dc864006513dc7b80017c2ac4f1560d33a2019552b4432c690fea2c264c455a3875fb2d8e6cf8a66e0a2486262000818b9a15b3c001712f9b130a5ed207b2c001ad15646e46238, 0xc163e869a1ec4db4400611007b400062e00f8940013e2b311aef000bbd77599ddd001895a8350000c4f12e2500187f10620000ad0d516727434ce8aac75e46cab47e75e0009d167355b05c6219a9ba8853d6465a4895502d, 0x355b05c6219a0b4fb5168099ecb7698000106d05a22c4bf11aef481451b44ceed20018972ced001125c5a2614bfb476942b1991fd5a5059020b768800c4bb407d0d3a0687a42d092fdb480000892e9845a625da03c18e42b, 0x33a0b4cd5701e10ac6c0b4901b5c006572e45c8006572ae55c003af010ad0d516727434f6acb033a0b768ed64ac3c282ed60012be158d8dac0015a19a961b54001aa2ce4e92b3c490267416c80da6aed8e50ada80009d167, 0xc418871162369cd4313e28c538ab1662bc54003280630c60032789612c003280520a40036dedc127b6c0064f12624c003de7b80936e0007baf6c11edb00079563ce1db4002406d81b11a36c8002b28a24bed80006a8b393a, 0xd53b6c564581db385ef3dd099a44319e679c38846a153d78a80762d0e4d341ea6f09cea027000b13639a6b4d00193c4688d001960f31e600187da65840a424f253de79c25831e2dc876db155f2c90f780061f69996768625, 0x9c003489230e2e34f34e1897a6451c8b2460022c1060e4efdd68be4679adc00710e2001640639c2fa9e71e604624c713db42a2b09180e9465ff3101a24600069808b7d77b0fb4c4763836d5c30e08d1bda99723776c21d1, 0x7d41484b64ac5b8ab245f2c8618c3a07171aeb4f30c91473863ee997bc001ea3c8272eb4000d30116faef61f6988ec706dab861c11a37b533776c21d109c48c263dd7e2fa82909304825b253dcc5a2b315458c9018ef9643, 0xe010f4abad7bc00348923947aa5640c9ad448c000d30116faef61f6988ec706dab861c11a37b533610e884e7bda46518637d4f38118938281380007171a79a70c4bd3228e45ca30000215de1f699b6ac20d33a2131eebf1, 0xdb51b81212e1b013b548c9ad5a6476c8b0e228c918002b25d26684e00187da623b1c034c045bedb3994a0edab861c11a37b533776c21d18d177a3604ea2048c263dd7e224c123dc159161ef56ad323b4303c80480014c8e0, 0xd451b965824ad44bb4aea904800312e59010ba57952a828001d78085684e8d51671a7b5b0fb4cc418871162369cd43139574765cb6bc814be9585c870468dec7013d533b05c62193a35c07831c99f866e1ea2b7db6732941, 0x44c0014ca341c187da656a9c2720e30e2cc8854f5b95b0452999a26bb8718003afc3ed3310621c4588da7350c4fb58aba3b1c05c89e9aa5684e8b38d3011b5e40a564be48e0a2f2da25076d19f1e02e4386c1718864e8a32, 0x38c001d7e1f69988310e22c46d39a8627dac55d1d8e02e44f4d52b427459c69808daf2052b25f247051796d1283b68cf870468dedc62193a3440126809404b8e369959722f15871946906e3024000b311362b000b2165dc6, 0x6c2275ce1ea2c48e80bda174a7b1370c1759828120006c4e88850c1532e78708c1001960f61ec00193c28851000864f34e5c9000038b8d3538b00023b1c1b68780b90e08d1bda19d32b2f15c6e0e3a8b404a091728d20dc6, 0x75e6a95a13a2ce34c046d6c3ed3310621c4588da7350c4e55d1d972daf2052b25f2470518e2e95e41c11a37b1c04f54cb91b09b05c61d1da2504cfeda048360e34e1a3c6a316239c91a44263dd0a570028c880e5a5f3900e, 0xda1b40065009012000641c858a6f9647246001d7e1f69988310e22c46d39a8627c500215a21935459c9d0d3dac55d1d8702e5b5e40a564be48e0a0f0638090ac8e13298a7514690480009f1592e9338ca000cae65070800, 0xee0007023bc3ed3310621c4588da7350c4e0209d167355b05c6219828ba416903639205ee06d38c79563ce50da0018e0f0206ba5790e00e16110c9aa275a46376a2d01338ca12edb0504cf9c69c347b241a84727180064f, 0xda761314123d22021568710e2000382346f63811d93a2ce6ab60b8c4323c18e4cfc3370f515beaa7b673299d283204270b97b81dc46bad7d4f783187194628ce364ad321c4003e67d41d3250001fc2d06c50038c00327877, 0x120209d167354ad360b8c43234ce886dda63c18e4cfc3370f515bedb3994ce9419021385cbdc8dc1dc38db4126fec9c9e69168e52006d000ad0e88d375e0270fb4cc418871162369cd4313ddd532ab824070468dec6806d, 0x27459cd52b475fb4b0fb4cc418871162369cd43139574761b4b9071000ebc042b435459c9d06d4acf124099d05b20369abb6394283680075f87da6584c418871162369cd4313ddd532abb14123d221c11a37b1a01207023b, 0xaa7b6f47bb442ad72a9800c3ed3112a1b7d331431d5320d54c0061fce4b9452d82db6002a9ac820db5c0061f1f23bec15530008d14cb7b1a128c001aa2ce4e83bc8117309878414da62340000833a66b68877000090e88d3, 0xdb6002ee8f6946a20e8808b7c13ae1e1f69961069aae1a048c16691aa6a261d5e225ca1223553000138042986e079aa9ed789954c004a0ac8cb49760b897b5c0061f699b5e62e9691686f6dd537689f05f65b76754c00065, 0x476ef07b8d037ef0aa9800bba3da51819aa74db6d8f7762e7f03e8f181a49b930402e3d80001942ae99ae00ecd65830360717e9b5b7b9642ed8f03800a6d7747b4a303387da602c6d8e2468d8162960972e8f07a8dc73b6d, 0x9f98b7152ad73ba1919bb31ec0011d8250326fdcee6844aa9db43e9d1e3005f35b0c6c11dfb93001776a9a3b0320b1b6536712e06cc9bf1a289dcebc2bb99a173368726d6f3c22700055c5f39304afbdc9800c9e09412800, 0x77e7a9574e1858b21f78000320b1b65ddc3ed32c222737ee4dcee41d239a1572a76d0e0ecce8f180c11138000329f14d4fcc5b8a956b9dd0c8cdd9a27000744045be09d774698f647606544553058db113aae858e4d3e29a, 0xbc4a1144800cb08710e0000320b1b60250137770fb4c7df85462672cb9a3c6921546f609ae36970ec50f58792c0ed2d0ce144a91b4cbe57de003278790f20000c82c6d80270fb4c54eda1c1e8f1802f9adb5c1a2c12c0d99, 0x510001de1bf1a00670fb4c42ae9953b5c01c069e2b89702ed0688accd160567244a3689c002883a2022df04eb86026ee8d305889df78e54f94d95742c3cd3874cac8916a27376167661085f042000a23393ae20c87144cd1, 0xc46d39a8627bbb8a2c26c1718867698f063933f0cea2b7db64bc14109c3d836819084ef068227d1e3003900e7382f80bb04766efc713bd2cc34ac1314b436058aaafb010bac6d883dea2193e913ccb227084200161ec6351, 0x1ec1b4000e71899707b000bba3414cbbc63987da6584d1e1c80739c17c05d823b377e389de8d2b04c52d0d8162aabec058db10a2193923d22b232406d000ad1d79d11a64e8b39aada40236a07111a09004e1f69988310e22, 0x48da65f2aaf0004dc9a0196383953e536534dd9570c442c78091e91c90b235c66b2c0590843c66d2dc9d2e8f20c86037289001775de0d0532064368c074c89c0d0f7702ec70386d001774682990321b5d32a744e06aa9b89, 0x2740641282c6d985d449bf55e34473d8107ac50395826f82f9ae059b34e29c230455c2b9df923d22fa431aaf0000940cdddc3ed32c238371231157123d22e4f3965cd1e3490aa37b04d71c3b696287ac3c96076968672a25, 0x6996105f35b6b8efdd98d1b33605571ea247a4672ac80e2000d5414da6108002b475e020e88d327459cd56d2da987da6620c4388b11b4e6a189eeee280481c446842828bc97486d55e1c251824000c72eee1f6996110c9aa, 0x78c9f0b2289000de00cb68058db30be1f698df34783d6e6ed0738d2466ecec12e462960544800638de00c82c6d985eeee1f6996110ca8937e1c5be68f07a418738d2713609571eb247a4672ac80e2001bc019058db2eee1f, 0xc4588da7350c4f777146c1718026228715d3331449a417c3e0dfb5b76634557d811f2c52c10710000f747ba81cee99578006f02f80c82c6d985c9b9344f8a69bb3b318885b2d8f8d70e5eee2e61f0001bc61703399944984, 0x6d985c9be6bc0cd8f331606d0dc2eee1f4f94d8b21e078cdc88468f20ce81b99729967f2c02d23db395c9800cb07b4f6800cb0b49690006e0de00c82c6d985c122b42746a8b3baf01074469ed2da81de408b9c3ed3310621, 0x18932db49fc331602c131562d685c2000cae660cc0006f02f8d2019058db30be1f6984f4dfb5b6b932dd9a152e439c2caaf73ae107cd8273891566d1f708000084df738001bc39327a6fe65b7c2e5a3c84b93000de00c82c, 0xda5b503bc81c3ed3310621c4588da7350c4f77760b8c432c7038ed6a9ba8b404cf329280972f25d3b44ad941726691c244427aa69bb0c43f8da6c019862b60ad0b140e2001bc019058db30b9372697770f9a4708a69bb0f8, 0xc3ed3310621c4588da7350c4fb05c608d88a4f446800568ebce88d327459cd56d2011b50213780320b30bb6c26e1c4c11a417c174dfb5b6b8ececd2af6081c4003706f00641636cc2e4dc9a0245684e8d516775e020e88d3, 0x27459cd56d20481c5de08d011b502131cc3ed3310621c4588da7350c4f8a360b8c433331792e90db536886a23a865265ed12b6e4c00071778ebf0fb4cc418871162369cd431380927bb59c20002746a8b3808da81de408b9, 0x6b6e840705907cd85820771eeec5df8d017db591d9720ee000d2071778d6c0bba10b2da5b080e42a0f9c22b475e7446993a2ce6ab6902411a0236a07790387f60b8c998e4d792e915d609ce24359b4783b800568ebce88d3, 0xc4f8a2eeed2da80902131c0e2ef046b840ee90c7bccc5e4ba436d4dd446536895b28332c12000813a3dde10646981d53bb475c9b121800568ebce88d327459cd56d20481c5de08dc3ed3310621c4588da7350c4f774d2017, 0x2ac5f0c9ea91da28e7f0c701823615e652b650665acd0002ac678f5bde234001ad2791f83b80023655a3f07100010afcdfb6b21b4005fdbfd7e9ac042000864d516727434ce8ab4719b05d7e1f011881a6621c4588da7350, 0x433a8657a4d7387506c4cb84a8b2df4fbdb111dd78003544e80638b92e5d2953937380010cb1c3c8b1a72b93000108d5167d5ec5d8c80c716508f24cb9c2571632cc533412b82ba708003289e43c80032c8ab244cb23f13c, 0x9be003514fb21e9c23142e0019488790f000d94da22c888fbc0013a2ce6ab2c8770e2e11d799378a9351432ca0572ef780c7167916351b986869e2800ca79550d21a0006a89d39c92e6d1164cb78a0009d1673559643b871, 0x21e792264df0009b1c393a2ce6a8126595581dc38a191a674566bc5ccba91db24d7df25e406d89be752232f6b7c651668000102ac8db1a1a6744c9cdf84a0189d4419be00004193558c68698cc1e14ec0342e018ad0cd4b0, 0x699685225fb0003b451d1fbf4000d53efa54e4c0615b283112fc800cb3a8526a6c70e4e8b39aa0ee1c657b9c1b0fbe12d2a1e154c00659d429349d1673541dc38a19ccba9257bef84b25e6f9940196f8ea4449f80027da19, 0xe234ce8c09487a3c1e81642a8dc07364cd85fdb4160034421cb3633c4e953638759a3d4b8ada637a8526a389f954efcdfabfa1874cbc70ca19b63d2a726b21a65af58eb3400650cb0184308004333968f9e448d7eefe800, 0x1eb32db20004326a8b393a92f2036c52a3a91198e5be3297f8006c71b12027e00070e4e8b39aacb21dc38b841ea5c58ddf9d43b1d1c52abfae4f4cb4c018b38cf95b28368427246916d900066bc0c4e8b39aa04996556077, 0x6c9995f78fe203b1d8b80cbd9200362f4574e4da30dc7d75d64e07e0fc0009d1673559643b871432e71f7c97901b60c9c259f737e2380cb7c752223ef0002ac7abb6738001c393a2ce6ab2c8770e2d91ce4fcbfcfbcda22c, 0xccb0ac7f6c762f2017a2baa0f5011807e000e1c9d1673559643b87178ae11ce6c79f92018b80c3aa791634e1708001c393a2ce6ab2c8770e21f8ba2da6c9995c207e0006a89d3ef92fb1db20006d2171c3e0a0846a8b393a, 0x59a0007f6c762f2017a2baa805791848159a0032b95e2bc0033593a2ce6a8126595581c4368421a674566b780320b30b9bf6d0d80b0137cccdf0c168f07b9b1da37020c8551b8e7466e3dc3b890fc9363f1932e2cb281384, 0x62e030ea9e458d385b2000cb3a85d78ab75e0032c8f52e2b6aa9bc500196732acd2e2b698dea149a8e1f7dfd1fdb1c30e9962e030360ea7cee1166800c3e6b45591b34e86a1e3840004e8b39aacb21c43684259afbddb24d, 0x535a140ce172c85809be6678cdc9c3b63305a3dda1066e686119b8f59ad93610f52e2b698dea149a8e2fedf9d33b1e953936980316719f2b6506d084e48d22c3f00070e4e8b39aacb21dde2baf326d9126d0276db1e7e480, 0x8882d295393698169e2e9643722df780028256e683c5000d333c85a42a7a8715a13d816800605cd5835d780002ede30b8bed8cde47285d0b4530e0b640004e8b39aa049965560770e234ce8e6bc0c1f8703bc1ca9f29b681, 0x7272c29517d4c14167e000cae5f4be800348a69adba10b2d8738aaf608a9c7135c27459cd56590ee1c436842d843d4b8adad429351c3ef62ec640614233c570f24b0d56ae93854c7de0032b99e33c0005f1aa33e56ca084e, 0xbf20009d1673541dc38d531b15d5db24daea000ea4cb4586a89d5752e925eba8003a836265dfe4595d400480a7e8b2a980027459cd56590ee1c47a9715b5a8657a4d9f87506c5fe8888b27e0000da108d5167274c5c062ba, 0x66b375088000213766e8006c8a69adba1ce26902cb694dcd8557b0454e38b420be77eeb3053623bae8c619c16c643b4513a2ce6ab2c8770e21b4213ef9f95d58bb19018792fcccb9c28b5482cc9015015d3ef0006d8eac80, 0x1ea5c58dea195e936feb17018bee6fdec84a36d088001fc7527d444bfa00332e590ee1c508af61fce71db24d9f5110ea1b49008440022cb7d25cca4fa0019943684262ec657daf4bf2beaf6344bf8c3daca11af73327d290, 0xc2a00212c2b3278340013a2ce6ab2cb9c0ee1c50c971637a8657c2549b37efe80c7de000d2364534d6dd08596d2d8738aafd08c105f3bf4dceb305362186a9c711c16c643b4535c27459cd56590ee1c50ce9477afbf32a11, 0x6a9c9d25a549376a0003545c56d6a1726936956d20003605a480cf2001ce60dcd40032ca199f737c0605aaeb1316d31b1db3970b00027459cd56590ee1c50ce65d48e71f7bb649b834784fb9bf4ec066a25ed3e940444, 0xee1c58bb1916c508ae6d2997b5000364348a69adba10b2d8738aaf6082f9dfb69186a9c711c16c643b452116fd8574226e759829b135c27459cd56590ee1c70b66acf2c5c060b63c9b4b6a17492e936812c698746d0d616, 0x1859b21a4534d6dd08596c39c557b0417cefdb48c354e388e0b6321da2908b7ec2ba11373acc14d89ae13a2ce6ab2c8770e28676a00c0b45075792e5b5132720edda80009d1673541dc38ed4d5e2d3696d40004e8b39aa, 0xaea0009d1673559643b871632030f24dfcd4508ae4448962ac7a8c71423aa7f615000d90d229a6b6e842cb61ce2abd822a71c42f9dfb6927459cd56590ee1c4e08c36c643b452116fd8570b6d4d60c64a115c88932c7aa11, 0x4366a2636b000195cc598b00195ca2945000c7164648c90000660f0a098580013a2ce6ab2c8770e28670aeb17395d4b8b1bd432bd269d49f51130a80027459cd50710efac7354fb1e0e710cd7576cbd926d3b9f5a8a22280, 0xb2d8738aaf608a9c710be77e065b4e8476a4e8b39aa0ee1c4368424323f86c0b425d9e70b510a0867cad941d5e9351c31c09d530b8adada5aa75134cbf5611bf599c910b320ab5960578a299e31733e8b48b599ac369000, 0x574a676cc2b1af1921315edb6000cf15c84d18c6bed90007909d1673541dc38a191ea5c56d31b727395660ea8789c36a6d61af09a3215edac0025853e2bdb58004afa985736a0003a234c126595581f9b229ac2a691adba1, 0x4220032c2a1542001b21a4534d6dd08596c39c557b0417cefdb4d11a9a9811851bcde52f523636d4da8006098990f0916dd0007909d1673541dc38ea1157b7138609879b70004df2ce4ea9ded47265d36dcb0a9a57b6e000, 0x58da633567962e2db56d106d40003f364348a69adba10b2d8738aaf6084e8b39aa049965560770e21b4212191a67445f3bf42385769317632030f24dfdadb70be193dba9c09b21aa76b1a124fe6d4a85de9666fda905b51b, 0x33cda800077cd5124a16de0001dc3892ed639ab6e0009be7909d1673541dd0ce15d31b4b3567962fb480013a2ce6a8f24df4321c43bedd4e0da926b78a77a61c9e6a2e82da4bed2000b698dce5c2a001bc0770e31f8b8d3b, 0xee1c76e44cd2a28e7e66ad633f0000fe1b02d33c9c6a2067cad941d33090274fc0004e8b39aacb21dc38d75d633f1f7bef000de09d1673541dc38a193c937f6ea706d42af690ea58d1329d971db8c5d8cede259ab6134af, 0xc2b402131e535067a8b3af0019608b9170001f8d2024cb2ab0368424326a8b393a1a6745b229a6b6e842ce7175ed8557b044228ed4cb7801c8547136a018fbc7f0d81699e70b51033e56ca0cfc09c4e4d4c24422001bc23b, 0x11b9e682616a2067cad941d5e9342754c2e2b69d781976e1c9ade8f7783953e536d02a6b4294cc2e4dddd9c33c1ae1b4e48cbe5364c0c2098fa8320219652c52a8640005c51d8701c0de22c65b6f3aa4070ed743a548b9db, 0x77670c6cd4d42dae14837472fb5a659011ff7b0e180027459cd5024cb2ab03b87143234ce880c0c95d7588f52e2c6e57ea13a8936224fa0c80001200c6988443f1a427459cd56595581dc3886d084864699d125c3f86c0b4, 0x27459cd50710ee7936ea1a26c9c26fe6acf2c64e1caf901530be1932e30929dac6d3cebd4caa1a9b44515a2b000edd4835ba9b4d950baf000c658b93a2ce6a83b871d5a065db8726b796f478e54f94d94d685299a195d1d5, 0x456605dbb5b1cb4db5554c930c5ce19d589718c754b1964090000ab2453fa260c7964000638eac5d87d6d31b9629f55656d962000638eac5d87f4f2df49b2c400313448b7c001715b4b7e3d51f448890000d8d6326000219, 0x4779ff56c97a0d995158002e264cbe156278ab0120d33a331c7816c882472201220c9acc0608d0fd0ad0880028256e6b07e000ad14654d0c8000699d127459cd521904810836e595581c43b87e422190f24dfdba9c09b21a, 0x37f3f24bd75d91a31b42a7706d7cd20be6b7a3c600596d2edd820b8d082d9313bfb30ed61dacf3d2bd270a62001960f49e90006fd8cb1736ae75c865b17cde5ae3b7766a9c5b1b607c301b8304aea003551429ad3f000317, 0x42cdd3354d585675507a09d55b0ecb432ccac573829c72f65636d45214bed3c1064220032c2784f0000703bcc2fa149a0e526edd90b37462f9864beaad8735b32a0f72f6587fb15b2b9a80000c2060b5a631962fb1515819, 0xa9a98917a784f0002a695d4fd21aa62bb4f00025059e46474469c474c4000ab13c2e24c6639932f8ab0699d14223c10f441218472206b2244c5f5980c5697a5465079ae0b481c8620e988703bc1cb4db40e85c2e4d09bb76, 0xb32eff692c8da40036529cd2da7a0f89fda4000df819b95845a6584c82de7630aa6f8581c801ab9ba3d3624c46ee1f350001c0ef072a7c535a140ce171544d09bdcd6ec859ba0a81e2528b039776796e36800cb4ad18d064, 0xcd4da153b8317cd6ddbe8f1802a51f304058db21259977fa594e2c8a6e844002996f03376b000b95845a6584c82c6b596d2532de066ed20011b58d5efb95845a6584c820673536854ee0daf8be6b6edf478c0152c101636c, 0x4366a1644c3db80011d819b95845a6584c82334166176d84d09be8e1ca9f14d6876ec3110b3c66e8e5cb20f117d735d98f3da4000ab13c2e24c6639932f8ab069a11c2372b2d31a698ad03f3fab099053c6d22391b76b019, 0x883355462079ae4c40016cc22d32e51881a707ec26412da8ed8d66c37fa383937c784edc5f3792deecd53859180e29821666fc4485190c9ab228da16f00172b08b4cb099051d9562785c6639932f8472126d2a6c6fdcebc2, 0x2c89c50b6b876faf36565bae0e5d79211adf6846c1d41dd12d68000cb0b410880004972b08b4cb099040313b4f03969b1cc2de000b89932f85589e2ac1a674498cc74225b308dcacb4c693c34c3105b43f6dcbde5be9b6d2, 0xd73af163eca4e2de0c0c0902d2235c800ae15bd796bc00172b08b4cb099058d0d83a9ae6259126f00b00ce6a70dae400024b95845a6584c839695a31a1a6744703bc1ca9f29b681535a170b9ac3cc7306213426ee1d3c376, 0x2ac5f0b8931049846e565a634d315a584c825bdfd2d0356e60d66bc532e90df931000ab09e1562f85c4988246359695a16f7f4b42e51ab731845a6584c8264c699d1399ae53c6bc001a3ae51abc22d30f2d84c82c6b2d1ac, 0xd2605b3a69731a0018bb19698c52cc354bd8d56cb31531ba58382346f6a65c8a3b348d6c0bb696c39d0073a155fa4d0aafa2a238a8de6d5a099b033a3182776ca800b3f6858a595b30d59325eb5a00032b98d31a0015613c, 0x42704e00000200524d15e6c18bd1b9c22d8e6c4b9fc326ca800532e451d8726b7988bfaf92ca05b35b6803546f0310875498dd2965000d334b070468ded4ca3b632c5d8a18db30d52f6355b2d65735b686c181b30151, 0x272c698cb17d2c8ec38234532decc6da1b2ec55aa165b2c039aa89d42a837478c0ce5a5d1d0df2c59d00b898d279928e6842a0e15b5b5e4dc0683d3a074ae1acaafd77ea570d4e016c9692e40bb6a12701a7265990634817, 0x632c5cbf32d779a975613c2ac64c98cc784001b51139db1b164be4bd39a911db914690774d90602e1cb396975f4039dfb61b30274a523a48a9b9d28df0004d80bb4c1c1a580b80026c05c0b8006996100400a49a2bd141b0, 0x6340218db1ca04878b3ea3018d318c97e65aef06f9d13e66c09f1fe90b08275d9e4644e481c3f891a594623b0e01af32af75e6fc24bc7500c620c4da82ac201f68df00193c40080000c680431b6394090f167d46031a632c, 0x1dabe08006c2f73f9eccc008102e07881080001de1bf5180b649806312637556658d1a39e16a431a000033bc37f228c4696a92324b2bc22001b2343ed520096d418d0001ad79bedb50094b28002fccb43869bd2b3f8b1000, 0xa16a54003bc486d905f35c6b6a9c0996277e3008518331a00347a1502ce3c0737854ed7119b902c40018db1ca04878b3ea3698cb0bf32d778744f99b027c7fa42cebb3c8c881e80890588df98d2ad31c03497cca50b473c2, 0x9800000321f8ff1d40013e09d03c0017e158ef18bb19010c688eb1b19ec719624acf5a8c0623ca0459c6f8a3081a954ab852b264e20c9200c10000167659b16e58065077a66398c278760a248370a00051ea431a1c356e95, 0x14d7ac004558564eacf800626640c8000c9a640c800088c8a207abb43d38174d953951d62acc91e138000024569154780a6a0b654004e00493ba2a8f09c0000e55728aa3c27000081e2bc7d0d33953b87831c88582e3aa1e, 0x9dd154786740002d0da22cda196530cc04bf3822322881f7ad74c850496562a8cc9c0000cf97e3688b207a611683ea235eb5b4a0f26b3f0134fd5de60cb497d74ab8a157ac0059f6599800011b35acff26800da0642cfed1, 0x506cfc0493ca7f7af5665a659a862adeb000aed30a5f57121b3d6ac0008b19f809a7eaecda0b488c8a207a612fc67ef5e60a139695a25fcf520ef580005a576a067a0006d11640f4c22d3684c088c8a27067404872a70000]
private def sub_c_0_3 : List Nat := [0x224de35e00003372b08b4cb09907352a76d1a3c600be6b6c11dbbbf47cb228fedc000aeccfcafd7800350e74d580005a1b4459113268003688b207a61bd62bc7d0d399aa0d9f809a7eaef05c852fd7ac0064d4586d05a446, 0xb00cb6cc2e6ff3c389cd8e77345996f8c136f000532064166176d8e249b8e7b323d81e9826099e0002991e490dd8b9f17cd6dbcb5cc0f9e1d983e180428c1b9f0014255dd64b95845a6584c835300347fd791b754edc, 0x45103e77455d78ad24199d05b4295dee1dc400370d4c95e01b70800b95845a6584c83b5b70696dbf2914e6e1001182a28c5dc0002e561169961320d09577af36b6dfda4a7163d6cd78000785cac22d32c2641a6ce7f6f6df, 0x5064a846c2688201b73000b95845a6584c839695a13155834ce89ab7306b3729cc961b575c95da9bae4002997486ff72800cb5af15a48333a0b770d0a577af0002bb57142a4182ddc800284ab490742816ee3001ab32d4cd, 0xb95845a6584c83b5b350196d0d6c5f2a7d1ee0cdf8cddce0b30bb6c60833ae6bbf498aadd63a35ae88263ee700172b08b4cb099076b66a19a065c302cdce0018d65abdd20f730ab84b098956e60005e0ad94133b32e2a956, 0x35a73683def571154a09b4d75ba40061100800d6d65a5d201693282dd000308804007968ff1f339db9c0065a568ab098e7a96172b08b4cb09904699d1d73b9b6b66a032a9dc1b68d1e2f9adee7180edd820a96fd6675c800, 0xdd3bad3e8cf559bb09512e16836229c843b0511143a790d428bf3a7001156159d436801a42441451bb00065abdd84402804a0f7bd5a2b88ab0acda006dd510775800c2201001a8345056402c842f056e9fd085b5ba8001f3, 0x608ef5d89666fc3ca396e7926935412f267f4ab74800c22010ba0035b596974805dce8bcdc5ee4be73a650a935a01a929784ad25f73800dcf844020fa2e800d6d65a5d2017742b15042a4bc3a7dce0032d61100601002dee, 0xdd124d26a825e4cfe956e700006773b81034d81adbb7702000df819b95845a6584c82c6b2d6e96f3b19c801acd08ccde38946a3d9b6a431e51cb73c9349aa097933fa55b9c00019b95845a6584c82c6b2d2a76d1a3c600be, 0x6b89c74b3b30b2a9c3f4a407c339b49d41e8c12e6cd69b0eff01aab5ae8b2b5bac92494c670000213626c000058065b661726f845a631ab94e40c1370d949c74b21b0fd1ea52238577ba7758008fb404bf6e9000c6b2d472, 0xdada6212c26254e0400537c22d318d16943694f74abb7020025256a2f094c00169d2d30cb4800cf520ef7a5fd632487a000cb59ea585cac22d32c2641635b9b6b01937ee074729c19a0b30bb6cdceb1f75d373482f9adb79, 0x17cd6dbcb5c766164f79f007cb11b0dcd744c13033b10b6b5dd61ef0002f9cee5b766e3f3a85b07c30339692cda9b9d2e6fc18d8c2d800b95845a6584c827c0f7dcd3e0002e5611698796c264163596b471cc538b1dcc381, 0x4fcaedc0ee018ba5a5239f001682b244c7020019fd2a92e5d162000b9472f08b4cb0990455a38702a640c9ef3e0e7c166176d99e1c4937b339b3341826087bc0031acb5098956b1c1a7c000299b95845a6584c82e61c81a4, 0x18ab1000178d634a85a1ef00095926bc490667416c82a14aec7a000b95845a6584c839695a31a262ab0699d1cf52c35c8ce3ca3d1268ab4707bcf86d6588338002c42f1abd62000cf52c1620fe73eb10002f65e4616a050a, 0xc33114956cf84b682b22bb14f2bedf2c473e0018d64dcb4ad098aac3de95926c83924674f78006359372d2b4262ab0699ef92f4ab6a99a1fcbc8f82c4b7c9fa7d544b407bc005cac22d32c2641dacc6a221d4dc1a5a5241b, 0x1a6744f7cd8870674d5cb07306b0e66e53de0032d31ac9a3d2e561169961320b9f9607c36b019cd4a9dc1b5f6d1a3c6035b608edcd623e1531c81636c9076651c68e53947f4cca4914aecacc7dd7d3600031acb40b4a215d, 0xc22d32c264158eb23693c2ad60016d0f5b95845a6584c82c6b2d1782b650758c9833a67c274cd25c4aa581f05191176b1b89068e2435a0d523a062e15a727953887e9b00006731b5b43d6e561169961320e5a568c6898aac, 0x5b4b107f4cdcdf697378005b5845a65cac2b47aaf139437291cc3a43539bc00584c82a6d4e3a4748002e561169961320ed637e0658d64dcb4360ea2bb5896f93f5445e547a7213935106dcc3902246a5bc82c70d830005ca, 0x3e1b58dfd6bc1920b3aa383cbb7272ed8b4193337ecf90c9fa229b819c002585cac22d32c2641dac6feb5e5a634c6c7ae4d1e8b6a41238db9b635f66fb7c9fa7d55fb409c6434d73719d4005cac22d32c2641dacc687ae4d, 0xd747bc005cac22d32c264163596a584834be2e649426dac067352a7706da3478c06b6c11dba3e15321c1636cd2c4e6cce8e539a669be151e8002e561169961320e5a568c6898aac1a6744670f55b4c6f268f43df361cfcb0, 0x37e3d00031b8546b76b01937ee7f4b139c2ba65cee6cd1cf0b340726f85ad53b8376e1645f38a1805998237e15244a49460168df8006582d65ac001f016897e0dd0a18aaee5239f0006b75d49290e3604fc1b3e00006c0b4, 0x70c6b13c000c2200c022accb4ad141a8c5d2b6aa014700033a151adb95845a6584c839695a31a262ab0699d11e80b4a215dcf4b698de1999f70edf1ef84adfa3f4af4f07515dc46a148a12f9f028e4e630615225a65bc27f, 0x730e769527fad66a70a8f4000e19bc8f6188591c3a7f00172b08b4cb099076b1bf634504ad9781a6746231474f07961c56ba3c6a1cc390352d6ddba780000658d1412f172b08b4cb0990625ce42243a016438a546af35398, 0x730e74d62c7a54df8005cac22d32c2641590b1f473c24fe0006742a35b72b08b4cb099072d2b46344c5560d33a23d0bc15b282674cf84e96120d2f8b94ad09b6b01937e9e06c5ef25cb6b5491218a0b30bb6ca8b42d0d89f, 0x1cb4d8e60ce0004c5560d33a39698d2b419c6b6150f41ea48846e7a96120d2fa2f3702e52b540586ba5795c3b7d418ea04ed5272ef74ee4f155a4904e00172b08b4cb09904f29cb9c89fe951ab730df8e66e5396002c2641, 0x9070986e8f400196b71d64dc972b08b4cb099075e0ce906ad06e9d8ae497b6b6e0d2d22e1009f9264ec72d363983d0005cac22d32c2641cb46741694499f70c67572dadb834b41b94831467000b95845a6584c825bc274af, 0x8dbb70f2a3b9c8b1dcf800dadb834b48b47cee872d36398e7c0000627753072d36398df80046384c018e5800ca44a0940009c17ac7aa2c368b6a66a83c9b0a8d6809450c6cb8c0f4c22d35665a4bea33710f48c601a1599d, 0x4bc675cfc25dc33b8670ce00172b08b4cb099040337e99318f70b9f00196ae54cd45103e419d84bc72dcfcee9b124c0316da988ef696df4bc002e561169961320c6ddb8de0790a98b1360005cac22d32c26416fd24dcfd72, 0x18b5be36e8edb55ac004afdace7d4e4a8a91a5a70000a6db79dd0a973e0012f44890b9319f800b415922425e000cff268f51e800130a2c3682d2705eb1ea5c56d31b99aa0f2680935b0a87a0d398182f2d56457697d46128, 0x58fb6a628e53cd66400584c82a71d2536358e62f5800c9e0d01a000c9e0780f000b099051d8e05326af6d398ade732cc80039572b08b4cb099067019fad68ec706d6db55beb580039572b08b4cb09905cfe9c13f22f4b548, 0x46d965eb8561c4cfa1e90b8300032c43f1a2f58002444747a8cf19c7cc7a59d2ac46d419d13606d11640f4c22d0e5611b953f72d34c4be7fac21c4c82ae06ed425d2cfcaec93ad71a2cca7103c882a43ce0694c6f5d6f, 0xa90e933aa9b47c9fe45cc5272a6c0054f95f1d4cfe11b94d3138a20d395233a9bfcf09fe45cc5273ae4003ba1460b00cb6cdbc6fdc80be6b6ecc655a1446919d1e780003969b6bb3913173a800576ae242e5a33ecb215e6f, 0x4c22d2ccceac199692f9fe38837737b3f2bb664004839279bef5e11b94d32c229bc839bc006116997294da3b0e03814cac7ad53874aa9c2732be1019f5360035ca9b8dbb7cdfa9c4ff5a94d800c22d32e54688569c51019f, 0x19c7cc7a11b506745160b419e3d48ed9900d1a196611b95969a625f388ae2c2542a9f90574ed6c18a3e9313b73e394e628f00172b08b4cb099076b16ddbfb4b060002444747a8cf19c7cc7a59d2ac46d419d13606d11640f, 0xcb4d30c425fcde9f64297e33f82e84c1f8d0ba6852b8a9f2a062e6f00172b08b4cb099072d00681f9bf3ad42a9e3eb06468cde0015dee490a5fb3a80000d59664ae927741c72d36570732a7e6f000b698dd42a12aeecc800, 0xd780011626119c6c0e89f31e8a0ecce6f36903c5a2bb90a5f8cfd09c170af3ae5a4beae174d0ad72000e50f09d59d4000ce3e6744d81b445903f379ca2d93ab3780000c338f98f42ac46d419d13606d11640f4c22d308dca, 0x51f674ab11b36903c5a65a4be7f974a9b84a67ccec8584c9f46ed07536002e561169961320e5a9c067ccec859275913ed6b5373a94d800d795913ece0a0f24c6e95d67f380004b3dad2172617e99e57649b9f5392a2a4e96, 0x9d45849e8f40002d0da22c4c303c671b03a23d3681ca51f326210f019c003680068ea87d0f6d190a67d4780019c744d81b445903d308b43e63d141a8fb32a6ce56758a43d00022c19c7cc7a2833a3ae6a10fa4c26c2cce6f, 0xd72000ea1b428320b3780083a381c89816f95af479bd02ae1ecc800721222b58005ec33b0fed0cb3881a631cc43497111aa43e29b11b4e6a189c7a0099d4504ea207c3d3ad7490399110d4629b0014968332c35487cea2b8, 0x83ba4d1a664477a64384a31c0e470fb4c1b14187b97220c90f37c820e5057396975ca56c073bfd72d86c109d2940fc07b14cdb686c09632a291cfcb6bb01481459339ba03c00652ca603c0780083ade07021537a03a44072, 0x6a189c07dddb322b14ce93d321c2518f70ca5c972bbfcdf608a503fd78c50df1decdae96d08c12a29143d580a4102d71033b198696ed1e5ba0016d2ddc3f6016e80045186b0d0002942f91b0706f5af000378bbb66456299, 0xe03811a378947a649cd991583d07b8652e441921e6f0e5057392dd5caefe62d8229456d8a3edb420cd23d201e8000704154779c839391d2ed874237801c2751d234d72389d0c1d6f8bd86761f69996768620c4388b11b4e, 0xc40a6da66211ef8892198dc46691b235b476e451a29983a3d349b4e750039d0b616d2e35dfb5013a8eb420f929589f5e58237c5c832ba562830522da10f4f947a000c3ed332ced0c418871162369cd4313ddd638bd86723b, 0x778bd86729b23a33c46d063a83e708dca5c4d313fd84dab9054d800a4a6b054ceabe3b54003bca36b74d48a38547ce262e200146e709a8352e616e80035069da61a8000c71965253553aa2a9f31f2000200ac77987f68659, 0x1e8000560401e84754d840000a6c46a9b000bd86732d778c6c67d063a83e708dca69961320a9bdb9b89646d5a4ae60549abbe33a94d80077946d6eae28547cdcc44c351b88000a31db46f6e00031a8d20eb8d536a6c0032d, 0x8aa4fb7347a1930820f99fdce0022a9fe27c7cd1d939d33b974c2f21e93af73000dc71487ace1dca002151f39cb1547d6e3000cb09e156327adf58eb21e8018c4eb7000cb09e156327adf58eb21e84ea63eb70005b07842b, 0x374df0c0eee0019672d21e4fb40b76800477994cf8cedcf4195deeb000a674dd1b9c26a09cb9895272373800659adf37ea18aa4f9de6e7dcc28e1041f33fb980032cdce4f0ab193d63ac87a006313b9c0032c532ef337ea1, 0x775bc051af62f06fecf2324c322b4b13998da6476bc2de20029b6dede00011813a321bbe454a91429073c0c9698e9342c57c2e4d3778000324e8c3b4c4ea622a4db41927fc166176d915c9a6ef0001b4210e083a6e5cc488, 0x5ec8cacf9f398f3ae29283ddc33e816efa886e472d363b3bbc006ee0da109dd1b97306e8dc8001fc5e130c843a99eecf90792e641194a0521bbe0fe9c30ed33778002f0986421d420f25c7f232ddf4db789ffb0bbbc00536, 0x33a5b4e5497780b1b608613c721c1b75c0a3205ee0ec2183c4300094167a674471f5bd4000fe2f14db79c1f8924e77a00021fbc5a66f300107f4e449270d33790002f0985e24843a841e4b96c47149b7686d0844e8030fe, 0xc2edb34709e2684dd4d0bd6ed3b1e31fb19011cc703dd04dd1cbab21d90390bab2000284525a142e0032b98e31c0032784708e0010b2171ca38b47a3437eee9afb7c6c8320003bc535a170b8c417a0034768713c0009c8e0, 0x4ec00016439872001a6232b3cdd73c6b081c001dd019147b7b476999539e157b682c17ed23375000ee85182c032db30b9bf3482f9adb79766abc65304b42efd08a46758abc00019465282cf086311a5aa4cc619210f4c82c, 0xc3e87a232b3c8e16d4c7658a0d3eaacdea73c2106d56522a54c0e1ca288e40a20003270b82c032db09b9345423953e29a17add90b8c8446dd0511112c0e7a8aeb81d8bba634394ecbd29f0a20009d53b37b4ec0032c276, 0x4ac97e65414446003680f019829b12e5901088de22618294155c2b4a2888c006d03203c0660a6cb288e4350505a88c006d0320018780cc14d8972c8085707615a1682e8ba642cca4509faa7a2300043da60cc20ef124b93a, 0x92e5b11c526274640030fe465282421d4dde3319662601233e63ceb507bbb790a2144001309077885e24b93a1fc3e87a2f6465282cf452199bd0516594470515de1e909654dc680144003680f014d8972c80800c88d179b8, 0xad55d5b6872ef0896a93760018991b2aca0d43cc899c5490f9bb3b482aa1e0b9dcab07f47e8aa330a900047098483bc42f125c9d16c00c288e8aac262cb13b0a20011054191ccdf1547f5ef9dcb693b00020e985e2178, 0x7aed22e9e0348d90a63b76d396f4314dcbf4ad5f0c2b368c4fecbd564001dd68e48321c9ce999caac8000cc5761b42126120e5e24b93a3200187f2f6465282cf4d6de86eea251151aa42da58531107e45110483175dd1da, 0x3203f97b2329416795941f899aa4c38e5a6cd30e41e9311a5a9d619d32a351852b5640000c9784c32095de6f0da10883c972d86407f2f6465282cf10fde6d30ddd4451a579182b27783953e29ad0a2f70b9373f64d1bb68f, 0x941678e8aac4c454a412761986ed1d8e0532de20eea922443da6584c8353832bed0a41aced152001906e01da000333379784c32082110792e5b0c80fe941678ed2b2a0a6ee9b6f3d526ec001784c32095d86d08441e4b96c, 0x9d48b2df4c7908a0d5dd4390a28883aea5e740a34d852a46214e4a9376002c2db4b09904a90004c241de217892e4e8b60fe1443d56d15290940cea0ccb3f148f98a20002896d1711ea8e1309077885e24b93a2d8640032f6, 0x2384c5562e2bdf354ea141948b88000d33a3105419315583d56d4408707be524d53a8b88005cac22d32c26412443d48ee65282339716d558eac8002990e08edde32cd6f9bf50c559aa7ccd813edcc1b775c2b1e99ec03190, 0x1ea33c8e98d4768d14cb8d377846e565a69961320ab297a33454d022db1f8c99317f52cd5c2b200161320bbc5c44f8c9e6fbbd1551613b35924a5e8000e08edde42b00c4ecb698821907c51e955c51ed710001a674620a83, 0x7319bcd5c555c40014cdcac22d32c2641a570751dbbcc0a9fcb6e0ecca504676e2db9814002e23279be495de4598380061169996ae53bcb0a5e1792e2a4c64d2fdee9244ef0280019d496c280019a3c854d02a5600046922, 0xa578721f1d1b7d2161fe4cc0a0011959e87f4ac003bc33e5e0ad94119d03f6e420273a761f34cd2cb880023b5326ef08dca69961320d2bc0a8f97166533e56ca08ce97b03f6e6998406ec000cea372f4003bc5c52f49f193, 0xc217ba2ad0727cae215e1e00c8b2216820006b0d5b98c2000308e9d659adcd569f83f9be2a93ec1e001713bc19d41b6e2bb3a9b8b0734cc23a7485eb790f838001bfc0a4f8ac974896ce6e527f3cb3bb0700083e4e74b44b, 0x1615795264be8bf432bb571512a059ddaa0035d03930ba18002e277983b07b4cb09a08da1d4cdf878c9931d6f72b75641b962a707000d04cb0839aa43f1566a90c8844f91642bc3c6415dc85d04001de5cacb5905790a9, 0x596b33473c2dde000468f519e475de611b95969a6584c83b54796eb3688b2ef42b00c4ee216eb0002346791ddd787a4119326372f756eb00196ae508d19e474ea2b8dcc0189dc42bdd156f8a7e3887fa6beeb000fea496e6, 0x3a27cce7c8598e8c941d4370a0034ee9f840ac8001221ea33c8ebbc11aac8dd9bf5c583b75b2cd6f9bf50c559aa7ccd813ecf63d215dbea056176a99043d9782106d90ad3051605dde28f78ef21926ec0047ba75a5b79000, 0x7ba2742b880920fecf56050004f8c9c55d42e70000cf1eac699631962e4888eb852d83d1ce13e32659e2ac9292ce140031a658c658bd022cee149f15932715620c9600d249c2800634878b3b2c6330ac03190218ac806385, 0x786424f139908a0002282276608800070d37a609cc20953a5707000658e71de02427459d0cea03954083b8712f86c1e2228c35acf54c47d54d3051ea24761c20ee65db5a5634d4e9fc3b43069ad3290df43646b60bc073a1, 0x6e42f9ae59a0e4691b4e8477ea61b5814cdaddf45014000dc8393b3ce2a5ddf81a26e59b45b8a2c6d7b05608782a60000190e4855d900e6b84254c3c6ccc3980023bc14c0b35bc3d1a2f9dce7308a300710e63c0d8c22800, 0x43d8380c9bf31baaa7e4cbcca1b0bde8ecd8e77343d97121c8fdb7c54e0781105901c2f860499714c134268d2cc115bb94821a4397eb7d03e0514ba052f6001f247352ea5c0002b1216e94b800c9e2404800052e39860019, 0x3fcd7b5544200d1d5b921eb3d50f402e9926aa8ae97b000c680447543fa890f485a13930be2e9d0133e4995d6e40019623bc1d9950f2988fc5b1af0009d51487aa98000558be17b52e000bd8062d931cbd80077850a2ac7f, 0x15e9363d1932ab2a6100de2aa003089e438a69c9c47b27c5d26427043e9ea81d493be77c0069e49b1ee7f974772000ff2e9d00aaa4995d6bc0032b9a03400018bb19634cb1de1427398166ac553e66c14bab22f603141d9d, 0xd55109e1ccbcca1b33639dcd0f643937c04403a4ca018e75e6cd35e01808800611c3f66b19e31c656680062ec5f6680058ac6b1cc0031a8fc87941d436bc0313827ac48f0c003132aa9e8001c534e4e30fe11772b18751df, 0x778e14a139cc0b1566a9f3360a5cbde4cb866423f21e0448ef32a98932030ff35ed009a64982d0440018d31c010b1a730299c35b56d499000c698bb19658ef0a139cc0b3562a9f3360a5cbd9908fc878d05c3c98064df98d, 0x558d6268de00193c1502a000c4c5e0bc0002f06f105c16f509c1a738af223e9592e8518afcce1780007067fc0a00281ada9d4024d6d02af20018d0081e0298665035b59d4049ad658a5c000cf1ea6ed8d32c632c5c9111d, 0x65dd1bfd90e61170b6720a9dc1e17dbc691ad8bed1e165b4bbfd084142da6e296774003ac747828eeb6220a00302b1a43d82dde0e54f9a054d685cc385c62137b340a49a38b6ed438b26b834e2850d4c68990f4308bc, 0x3bb324133ac607828d3362078178643a04cf3d010be97d41a61622ecc620813000b0f6df3822e0019403486900132702b1716c0b00cb6cc2e022751ad0126f932ba26df7b30460a1b73ce9fd7703e099f48260008b4ee9dd, 0x507676af8de0000218d80a5b4524d851f46567a6303c0003394bb1a3940218cb17af287a42e4cb865f8be190a1382d6d4ea35a7ce2ae05032379dd1bfd902db462a76d0e0daf82cc2edb36f65bd1e6905f3040b39c9dfe84, 0x8a48789e6018eb09a3215d746000672976347280402643f325d1cf35307ce2acee1f40980031962f817309dd9e60018d21f52e7280410b2a87ce750de1eab6a3dc40052a0e9e3a30004e09b1350140216d31b1ea0f050c3c, 0xaef47f4cc8b2f8586bcd790001c11dd1fd32b1c3047b7ccf9634880b5153950579001681bc2341c01c11dd846f2d6cc0ba101c8f851a15c8238a349a9403a629a0600aef5abb800722055c5cf4000c68e50081f447705928, 0xd0b1e34d34000a66bbe989fc722bb8000e08ef4cac70c0f9a34868aee003278680d0001d0a990e08ec041f3634c70b61caa136810f47faf2a0ebbd1fd32b1c3047b7cd1a74a9c8120f5a9a057a6800284a3b3fc7ce6ba8c, 0x58db94d39c52711edd1800634c70b61ca010d30063a38ab0acf99fe8a42ac678f5244dca216aa1c08d20ecf4d73a3c7107282adf29a3a3000605bc0704767f8041f363472af4d345d341c6ec435195dcd48a3d31a64303c8, 0xc22f5063d741d53f89b270aef5e4000c71d58bb0fa7d5595dcba0fa8f72a5141b0c9970cbf447a03282bb800c3f8b95627dc2243c638ea9ff5b5141b015ec7220d3c2cf5dc000a134ef529a00019cc681331c52e728043a3, 0xae8f50e89f3986a0ecec62ac8cb725cc6c985540062ec3eb687d1743609369a5792707148d3c85583aa7f146000c4c8d11a0002bcd8228c22790e2938c3e55527ca928c57e23d492349c22091a0018b87d1b0a6987d26ada, 0xb865fa1fe0b94057c00611216868d38a128d8ba9a1d127d899e421e0524d725d6d2fc5540062ec3f844ba0fa5b4518aa8a134e86885d34790744f993530f1fe61a1e052a0eced4928c000a362ec3eb687d1747cc4e09a936, 0x58d5e40062ec234268717e6380a642d032b287e9e24f00051b1761fc22284d3a1a2165546995f23b902622c6a0659d0f029d4d524aa800142868d3e112178bb0fa834505647d0d323b89a1e21e85457e42a329410fcaf800, 0xc4d57d0fb1ca799d40015528d8bb088bcc804d9383e62b39c69e4c82cf90000611638b1b046710018bb0fe11a5693ed021e4fb0fee1ea2b3b5e4acc8b26a52704640c800035131c43d4ef200009cb47ecf6080018466253c, 0x19d4aa946c5d87f08e8ac807cc9f3c83944d49b4ff05389883a1f49f47ed0564638c6e1fcc7b3a93c000c71d53ff450002aa51b170d3cea31c754ffcea0030fe2e23a34caa946c23900f993e7cc4d49b4ff8780a541d9d, 0x448890000d33a387d566114493f88d9ada6e9c220cc71e08900015528d8bb0fe11cea93ce8aac7a99c463d741d44d938640d3cb7c8dd3b98e59d27800636b696fa4dd3cab13ed6d5be0016d4ff5beab16f80035a7374f640, 0x1d4b19ea1e438a9ea6427dd449c2a4e750018b8aa8af36071463bd449e000a362ec225552793838af98ace753bf3fd63155000c4cef9df0018b8aaa4f270f989f15938b844f21461a6890752c6179323512708c59d400313, 0xc6b134aa800c5d87ca31553608a057a4da6893f3aaacd163a89abc88f464ca3000c3fa789c136989a2c0024fc5c554d80afa6987d26bc445051b3ae8bcea0030fd3826da793ec7da025fb45800c5c55457a2836051b0fe11, 0x9fd2c8638297031fe3ac8567370d41cc6da84d8aa9dd7746ff640b6d18a9db438305985db66ded1e691ad8be1b610c29672ad0519e38b810700d27b0c618002dc588618c30000109b493c000c77794db42e170864d0a302a, 0x61018edabcc05609800010aaf2c8000196d0691afb8320a16d3714b0b60006731a04cc70b62c661886885c7f43c0a642d3ab86c30004e6b340986731a58ce8f028196385b14b9ca010c658bd1f1f4b6a7080935b0a89e1f3, 0x1700006731a62ea5c1316c638e8f02819618d3279e617746ff640b654eda1c182cc2edb36f68f6b6d705f3041cfa3b393bf171a12cc05b62891567ad0b2f48e8fb151b6a207d5964ced55a8d2260652178af077d6e65942c, 0xd4499c0619a960376130ab23ba8620a67000c70ba15927cb193d4e54ce0006731a0100989f1592e82e0b60f06394253ea1e4ce9e9634e404c002078ce01064cba13e6340327999a960376130ab23bab1338009dc59cd5503, 0xa072150f2f10006b45591b91834c945032ce332f6ad40005f98e31bd886b45591b9187b90c82d20731ef6c4500c33117d03902ad14b800626b50f74eb3dc00327830060000041932e85649f31a2d83c18e509b409f50f4ce, 0x8547b867a0c8779856a3153daf35665a19881100da49d2d251f2cb91166cc0065011622c005a562f65907ad4000c6d8e32d2fc46d1c0ab35b233622975a8bc5866a298e59e9dd03558a5c00447518b0e66103618000e893e, 0xa13a9ea16aa0606cc14a70a926cc00008636cb58d21f00c59c9f15919887b53974d7c64d8bb1992da04703bcc2ea6b428c47164dd3e164348394db3b7d0797c9a37629a5335c20fa6c780eab4c0186694bc933662e740426, 0x1214bf5c3c980216d50e6a2a0dd180c9cc2850d43f98c4889ac3c9500275553f6a200174aaa518e8c0050ea928750d5966a2002b921e90b424bf2f10003398bb1904d25872d363aa3818d13e2b25d1339d02ce878664c8, 0x19cc698bb1904d25872d363aa6cd788fa1c09f340bbcc2ea6b428c4716590db3b7cb7a1c391a4d064df2f8c207a5309a37641f214c83519651d659d3dd553680031a199a04703bcc2ea6b428c4716c6414ecccc268a15cb2, 0x348531db872d0796c1ee5f1846cf43af12d8c726d485a1382da897c9651fe3acb3d5553d41ed401233e46026000c680427d43d1d659eaaa9953d41cda0006cc6731763209a4b0e5a6c7558d0085e2b6a6d27d43d5bd78800, 0x1c11a37b532381c89a91c4855ca80e2941c85fa6d07a9bdbd3a5d26694f11a5001074518c48f66cc0023438e3100064f0c4188000ce6340218cb1704d258703bc1ca9f29b681535a170b9b63aa4dc621346ece2d07964, 0x8566411e2b20181880031a6584318cb1777850a2acd58847cf5523b7221c11a299ccaa60135065ba149636997b2d30060620be7f8d9c207aa694be26f2c31a46ea8c8861880047b390e60711bd3d680a46a6f0006a0d29a5, 0xa0d11f56e4c31aacb6e34cd38d44000b677859d0cea0a205f356ea931aa576e2f1000cb1de13e2b264d9cea188201a49142d4b03e836aad5a9bc001bb6344741106227c5659c822000c690f9aa20e33c7ab2c244474310f4, 0xa0c018b666598fae91580062ec698c8b64debc5963bc882d44036a292f24a2397c263adad034c6f48ed1a6add3741b5229548641a106a86b79c97d01777f660a531448f6840b80016c6374e100db8de8000b665910752ea2, 0x6f4d7b26351000c5c5b31a632ef11598d201494b6497285aaa65af1000c5d8cb1a16c9bdde2f102e8a141a2b31a4036e5252d925ca16aadc532d6342a2781dc066a943ca32e1aaa05a40e49ac337091c0031a62e8ef56a2b, 0xb8c09748bee11c6440065011c2380015d289121a8800477ab68361eccabc400317632c685b26f48e744f99b0394bc541956b3ad451deada0d87b32a470006c0e8b1716cc698cbbc31a4029296c92f1fca121e93350da600c, 0x6fd8d3195bb46c85a1c698ef50db906c8d7153a0d18165c6e314b312c80031716cc699caf131a4036e1f343e6a98ca6f658ef0a14fcdc4644ab59d58c18564462698032c237ad2c7faf4961c83931e40dd886d453ada8, 0xdb87cce8b2c35487c863194deef0ab59d8c52ca914eaa6873c2106d59882275a0800150e9e21ea680018b8b65e2634806dc8c4c69962c60c2b21a600cb08deb4b1febd258720e4c79037621b514eb6a2e3025d22fb847522, 0xc2b20b5bd6968141f83ed1022380031a43e6aa63b1716cce57898d2014186d6dc658ef2314b20c2b196434c019611bd6963fd7a4b0e41c98f226b8dd6a29d6d45c6d2223840bee11c0018b8b663491d9caf131a402830da, 0x9879b1cee680c2b20b58726f8a9dafb837ad2d05f0c00b2141c53f0d1a2048690e5a4fed07d960a00018d21f6727ccd54c72d86458b8b65e2634805061b5b70e8b2c21841d8ca6f77823ae1ab2841215a6139b4087b4b4c3, 0x5195366b9d811c0032d13c918488be1710180296310b3264767f1c518f30e1013611c0018d32c48e6a90f90c20ec5d8c8b64deef19c9d13e6bc40c9bf31a4036e5061b4645044c72d8238be2b2841215a6139b4087b4b169, 0x2a6030280006345accb00cd3a42d63208d3c714b58002787cf3f0c71425390400029d1e8a7000506c690f9aa658c64b580cd3a42d6369e90e7167e6982d6001461619ae760b5800506c690f9aa20e4f0be13198f2144721e, 0x6ad5280a000668c56f78091683f86c16b254ef0d521f88681d6ecea590b2568e41d2369db34f764ed5ac3a6f0018585316b000100563bc23a33c7a922376c5d8cb1a6580885b26f48e6a90f90c0a0a0c4716b98f4ecf9996, 0x699b4310621c4588da7350c4f610563bcbde024682990326fcc6a27db9a3c600723f6df20ae69609a11d08be77a1646916658b609beb6b6296858ad806689be9296cda267cad941840b774b16ad32b25e0b669ee052d3aa5, 0x1ee90cc69a46b68ec3823453307749ba801cefcb94a35cb9be4158233e56d8a2cfb4360537b153f3082c013901ea2e680140001c251e954df5a937800469a55bdd001463de2c26f0001432ca8c4505640412e1fc3605a61f, 0x69cd43138ac7783dd2198d348d6d1d870468a660ee93750039df972946b9737c82b0467cadb1459f03ed0d814dec54fcc20b004e407a8b9a003c000500104b87f0d816987da6659da188310e22c46d39a8627158ef0ac814, 0x59eb45cee8d758f05b32456ee9b952e6da1e9be7bb5634769f0f2c96736140780025c3605a5a528387a3e44c2729bc005ef0124b87f0d81692f56e9a9b4a5062661e3f20002800825c3f86c0b4c3ed332ced0c4188711623]
private def sub_c_0_4 : List Nat := [0xd5e55d1da99d32a7254814000140040fe01e2bc7d0d344203c000500103f86c0b4c3ed33680ac77805007def0123414c81937e63513edcd1e300391fb6f905734b04d08e845f35f77a348b32c5b04dad8a5a162b6019a1f9, 0x5183322aaaa3fc40e240d0000140040cec3ed332ced0c418871162369cd4313e28b08100563bc15e3e86992823f42091abb3a9a4705d9e9408c8839946a350f1352a5185b2246d137124c0a0f72e46351d8140004f4cfadd, 0x119655c2bb01f87da66d0c418871162369cd4313840158ef13f15d45f9ee2150a33e01a5049327a7e7072274de0017118d44e0007b97231a8ecfc800da0728662238fe598000cea10aecea509b3d2811910732950f131ca, 0x51f1d6cf4a043cd789e9f9c1c89cb30000a1b40e56590101015dab82cc41d0f8a6a157a4b30000a00215ded039403f2c8402cd15537a8b3fd867264852cc00028008577b40e500fcb21022a9fe4deaab0cdc390aa2c00050, 0x48744671413a881c7a16b85772c0328c99489c000140a00206700fcb3b40200d02e8598a09d490859800050da01000465901e05068174394ba46761f69988310e22c46d39a8627158ef0b316b909154cf95b8840190fea2, 0xda0101de1663a209113e74b4a504ea2074dea2cb5a8ca5487e21cca206598000241a67447831c2d90ae6a9592e969537a8b00133b514419903c137800568090672e944f354780cc2d629a82abb45f5129f6a244e00174974, 0x69988310e22c46d39a862715856d3f0f46fb616491f97500036813a2d801b12e591f4ba6651b83fc76282c41198df400228360bc73a61a4336fa6737a00033ad29d4808bc40002444f9d137da55c40000a05001033807e59, 0x6f59be6c8f70004e8b6006b7cbd93f2f29947629f54443cde800256a4cbc8b300001e1432ced0010101de0ce028598d82285c4de8ba3a8c34504ea5cb2d6050000400a00236800f028599de6593608a17137a2e8ce46761f, 0x2e859b0d1b4b4a751379673f23dc0013a355200fc8002e96f93f194b41512a1ab42cc000286d03608a19ce594ac0200a2f22f003f0fb4cc418871162369cd43138ac7783d2e59661983dcfcd0531aae15a07096728c0313a, 0x8b0000bc42bcf6dea5900001196579178da0565460f48b10af3db7a9460032ced019829b136d156801a9f4580006d2d29d440f879d426f2b2a307a4cf995a89f70002ce7e5d40000a00232c8145e45e007ed00806c1140f7, 0x3a3216a7abb9f8001309077885e24b93a00c3f87d0f45ed9660a37a9472115d9d44479ee51800465679312b4518e8e9f21e946000046595e45e3683ee947160b35de7dc000046595e45e3680f496433053458c4c8bce8d95, 0xd45528000500119640a2f22f003f680407783ddf71749463d2879b4b4a75103e1e908ea15a5225188bd9cdcba0a3307b80099533f51522001b40041781e9965794b219829b688063204e9bd4fc51932a9f1d8a1e0030d446, 0x7295da1e90989a3aa2c14d10b3a800a86aed0f1d09665b30b0004656fab459500072a84a1e8eb89a210a6ad0000698fa2b259aabe0ba868caab8002b36815da1e32953f515570006d2d29d440f211349592cc6510f54f, 0x43fa8a3f49343c97d17d44a0cae2ca80027855b58d4a0006d0a09d440f9bdd40f4c283dc0062ec6014000611008100005e4bcf7a1a001400010028008da1964078142f0bc87b8af1f434ea5557b2b85946675c16aaacf00f, 0x362001960f79656558e5e42b752b50c425300190fde7a4a97eca80035a7349e493bde67615de7000cb215e7b00c4e93f5e999541cec5e4000cb07bcb2b2a3d215e7b00c4e93f5e9995008ec595000cb0ad99da95a8621006, 0x5e4cb1de19f2b6506a56a18ab108d880643fa8a3f49343c97cdc5e4d0167a15485d62b74e928521274d4cbb1db90809ce9687c7480058471a389642cc213905131090008d14298dd39b7142800a4b3a8d6de40006c8d8b98, 0x59cd5502bd0001962f2206a162a93a2ce6a90cea10ee1c6a54cbaa76f93f2b8890e32f38003687528328500195c9f93f000cb2caaf205a7487a42b00c6409d5e944c6d11667b3a400283525576ae083c8644c002ca82d, 0xbbd8b80a0400a1895a6631c658d31a95a88c4fdde0e54f94db40a9ad0a2f70b9b26c84dcfd934768580b21826eda3c8326d78cdccf068b2eae818aad2bf747f46000cae5d4ba800029a0d0268b0018bac868300195cad15a, 0x7cef2451eeb000ef09f93a2ce6a90cea1bd01dc388e1a94c70c2e38a0f6895c1f9aa66d116261d188edc8a342ea1af5b060d33bad21906348b3d7d3f87f0000306991daf2775800532ef27293934ba7864843793ad800019, 0x1402c20050c4ad308f88dc6233c7a922c64cb31a635c6c7489fde77f1154da5a528275103e6f50bae81cccc1c2bd93f638b456a3796f32b48ecba86bd6c03c0046888fa8b79800dd68ecc695a4ea3b630ef20001ac30699, 0x37e2b378617720d91ad9623f7a102d90a000de0dfe17058065b6137026df0c1106026001bc61717cd71ad8132c4efc85183026001bc617058065b61376e0d7cc137923e001de00f15803c003bab322b0003bc15803f17014, 0x6f1bc08f9c88f45f0098f59fc1849110ad1c2b30b82c032db09ba6c82ade47b65cd1f9acb0164c0c9b5b4b637547b6869a823a64c98ab29531eda63c43d6fa2488580b000317014b20c9cd40001586a0d4b9830600009b78, 0x33bc0e41839fc1842c2a76d1a3dae1d2c5d2402c000699a38e41ea9fd68567b157f124000014b25a0da1b41bccfe0003836d04e4c18cf1571e8be1221ea474c99315652a63db4c7887a9f44900ae7480013930633c5580f, 0xd0600142af6368504ea039d759bed2b78de1a3816193c5c02c2005069881d7932c7518c666614d0d8c93f15d2d941f1a0ddc6b8d89f95a2ea38667638d4568ad454c0d69d5e6d45088a86191d20002ac7a8cf01e47c09b78, 0xc2e0b103af29998507be862ba5b08ed07c5c375a668300f0c94e50ba8a86d0e3906c82f9ad96277e7ef4205b1ee0000a378de0ad550804a8a01c0062e69801003e30c638cb1a635c6c9d74b4a81c38e2d4004001202a621f, 0x3a4000678f515674b3797c368504ea039b4a489bc0f7c22101a611dc3c4c754eeab978c062d4c9660187b800a8b2a34b63000033c55e6f1ea3dc0591dd6e3dc001d42826d1d40f519e2ad961d2073ae942e6f6f06fc566f0, 0x381841130002f85589e22c1598b8058406989f8e92f205ab775b5e844d1c91300058f8af5b000999500ec1d20002ac7a8cf369694a09d4cdea175d0391ef6f8e900b40ebc93f4cc1ee000910ab1ea33c8ee1e263ade23eea, 0x83f83cc8375c1e0015ddbe4589f95c544a0ebd8dc0b9a4b1211f42a3dd906e56f600161165acc0dabca92a3ec8371b79000458488558f519e2b09e1562f88988e993565adda65cacb561320a7e3a4bc974903a0cb753fd85, 0x4582ac67c825776f8910f5de49f95c6f6a8946d7b6f20002ac7a8cfcb402d966a123b355ce42bdd8640f99b09d5214516f2001610ada2c15633cdfa26904aec910f5159a6643ef2dec10b2d00b482cb35091d9ab499ce42b, 0x7390af79000b086fd135be2b6488558f519e2b307ef2dec10836e5a016cb35091d9aae7215eec00c7ccd84ea98ebd97a2f350785b7be0f000ba975ddfdee000ada2c9056f85627e570bc816903906b74dc42a891bd80015b, 0xbbcacb3d99fc1e000910ab1ea33cada266998471732c23ae7215ab23208980015b4582ac679bf44d2095ddbe2443d45660fde49f95c6f6a8941d7b31c3702e53fc485bb0a913000d6dbdb7b0001563d467e5a016cb0b611d, 0x2c1a21be6684d88ccde26d0c08d5c7aceb42c547b6de1da90c7b00007ada42e68f03206b030e89523a864baac2ee807b0cbcf8dfcc03b87f058c832c88581a5783e6ab46c1e24479228507b0002442ac7a8cfc238b99611d, 0x4fe3a18e16ca863d8d20be6b6de5ae3b30b2d7c1f3696c23bd8268477eed5640611db906166de6d81a7470ca798f99fb5a1364bb508c47758ef8f1a194b6e8a20dba03e0f8001bf4fec72a196cd383a9dd019cd6e41b4360, 0xd451f90f03e01667649a5f45e6e05cd06bc91215c31c8555116eeb607c002a50ab1ea33d966a188487c0347e43da88bc19fc1ed30910ac23b778674d5b0b156831f3930b7541e99d380f9ba83e0012a74e0eab08ee8df819, 0x1df7b87b46738167574d4007c0032d483370102e50ac4fe5b56ecb08549e3404854643d800584b959042037837e2b37813bc207963f5855387313fcfe7313150d8ef001528bc226c1ed30910ab1ea33c5632cd431080321f, 0x2da3bc7b0cea3725d1f180000bd9795074be8bf43540577676a20f6000de3782b85692cd4e4a8c61a5941d481de0007bb78de1a3809a26c1ed30910ab1ea33cdf99f2f15281f65a0806748ee1abbc33a832bb57120d178b9, 0xdaa8fb0866a54eda347b5b3f7a102da2039a97e839d89a73294605b000de37868e9144e74b69939b0214e2b8ae07340057a39a9f670cc35ed6769d1cd00033ac2a3ea3722b4ca35001612e5641081969bc6f0d1c6fc5627f, 0xc83913013096af74d91588b70c14e68001ea33c55b2c23b77b3d9800000f87bb78de1a3809a26c1ed30558f519f7282011dc35778c005b8560189dc420b6000205dec35612e5641cb404dbc6f0d1c6fc56019c2e8d57b2f2, 0x69886cc1814158064d23646b8d6d53b5f70658b4a1fb48afe12daa462ad02d0d8f4f01e065341af6d5adbb0ab70d52d13236fea1012cd17fc7d5bf80002151dbf80002963d922780018bac925b001613209cdc848d400638, 0x37c6fdbe162d1e04f35e0accc428678f7de1a391360f07c16cc034c0a18c719634c6a0531b2356fe3d455b2cb429e18a2ce4b7476712022424f22aea12420000313a884ef80034c158064c1a1b87cdfcb036848c85dbf800, 0x7f04840000f6f06fdbe02c032db347e1726f9af0365fde0ea8561604da0f4850cf1efa3809a26c1e0f82d98069814318e32c698d40a63646adfc55c3e242c55fc590196c9e8692100003dbc02cc2e065b6137304dc056160, 0x9a2f991492100195ccd99b0013fa3d699810001fb25f371496492f2c28ff8005265e40b54c493278fd80013c2ad341d500001e3ddbc6f0d1c04d1303e0b660307b4c37f85c160196d84df35b7c30581b47b706c6484f59ed, 0x6f00b00cb6c21433c7bef0d1c04d1360f07c16cc034c0a18c719634c6a0531b2356fe3d455b2c77c02c561216c8d71adb5f70658a4843e755a862121f7fd24a3f31c4bf24cae82d805020218ca538a86c8dc6402240c599b, 0xa8e000da1b536d7a8da80036186adf6aa635982a38001563d46780f21404dbc6f0d1d8b8050406983dc1f12165889b4b21b77d24248000016cb1bc02c9fd1e89e156996bc87b1d2570374ec15d00f0c9645e8c292400000f, 0x5e92a61dabdc04000558f519ecb08eb9c2f84c5d54a9d548787a5024797a80031962e2b0da9d5285208c99319515680011d2442ac7a8cf23e429bc6f0d1c2b27f408d325f0c99319531eed01b045111ea38f736ac5e859d5, 0xd434e0da9d528520a9c0009ab1569c5493e66c0e7da063931a9c0001ea33c55b1a658c5c8e92223e42809b78de1569ce5ead433562a9f33607fb016aa9a110acea838eb5250f5ea000de37802c1e92a215ceb9d464016903, 0x3264c6e5c844514e0000582442ac7a8cf01e47c85378de12408ed47a702850d611d468234ee1824242ead4d070baaa4800001f242a391d0b02ac7a8cf23e429bc6f0d1c2b1a621b242c5d8cb1a018cb2f5699a6e55acea83, 0x6e44f0ab4cb6e40018d32c77d869ce6a19ab156211f33fc87f51298996c71b93c3b3cdc80031a658e718ce9f052aca25bd52f8744d8030d431d621547000474558f519e47c850ac6f1bc07b9b562ec658d1d5284cb24161e, 0x9d6620b4ce12ca558b2800026de37868e70a0f82da26300e140011d6f1bc0219221563d467813d1c0b18bb1a658e72a380c787aab300f48567ccff5e89d66414c02d206bd11e43b70abe1c2800634cb1ce67bccadc9e1800, 0x43fa89fb4938fcc70ae82d28887a012aa1baa872642a7d1330428278f2e140065004e09c0065010a214004900b0488558f519e03c85378de1a388ed3870ba774cb4cd2c4858cb1a018cb1e1b9cd548b7300f48567ccff5e8, 0x1ec7495c0dd5425753ac32b50a7070d4c9679ed0f84cc946c6000723f70574bba137a9686ac01b22c506a800158050d8b78de0131a610ac2fa3c1e96242aa9c6b35b4b364a00314800001963be6f1bc350c877cb1092fa61, 0x14db440313a99316287ca32ca0033ddde242000078136f1bc3470cf1ea2ac910589205971700a0803dc1f12144c3546a8006f0d3367696058065b610a0a18c719634c6a0531b2356fecb1df00bde1a385638527855a65af2, 0x7dc0007a006275328ff1d8b3f4f8663ee0018972ced0010dfce8824ce8bd9f737f000969bf93e8011557b5fe6fe0009f1948aa866000004b52c87a42bceb4a8c848520edfc000f019829a81a5a00189768008c35778908f4, 0x2ca00368339cb20227d8cc88f6810ca2390d2015c458000020b2a2cb7d8972ced01e8fb8d83c445095acfc0167311c665a0c9886511c8057121a8282d7dc002cfcfb802000041654599653f5bec4bb41bfae97dd0ae4b8a6, 0x20f5127d4142d900000625c35b400437f884bd98e21f19d4a9f7000c4bb430d3be2423e869b7fda35a083b7f0018972ced001103eabaf26fe00312e59da0020b2dbe458fb8cd13e2b25d1bfebe78895a2c45580086596c47, 0x8b059e481d0b7cc71bfb7f001894ac8d31f42bf68167432740ca31c920003686252ca2bc7d0d34b4021f74005ecc7277458000022df6251f434e0015932950ed0400001894698fa15e021166594fd6fb686759094255c59e, 0x1f434c9425aa107295dc4290a87f5159e9414a98e543518aaa246b63fcdfdf7000adb394e437f0018972ced0010594578fa1a64a12d37f394fba2c27e459000ff2f663910e9521f2ca003686252ca2bc7d0d34b40209f159, 0x98b0fa51ceaa4c6be518005c2b7076c3a9460009c9c89532400061f699b40850136f1bc0166964372a40e94f0d3160001078fe3314e42c29e00327e5703a53df301d001868676743a29686844263887e9540000103f0d0ce, 0xc3ed30cfbee800ba6078ce058cb58e4a31985ad5c4fa5b8b861d4a30013aab80099f4003680082ca56cbc31c993a890f80665b96712b78de1a380991fc3ed30cfbee800ba607e1a1580b22acd53fd1d547a1eb3da022c490, 0x44e001bc6f0d1c04c8f808da196712e1f698594cf9782b6fba07e1a05900251a27a1eefa216a28eaa3d0f59e8b1241d1c6198d5274c8616ea53df306944e000780cc9931d687800cb3894046d02ca5e0adb78de1a380991f, 0x568354001592e955d37d38000504ea3a8c3d6950396b8b0564ba2f11a6b8a51b2dd4511d71000991104784a3000ea30f3ee1a6a2e15dcb00ca32654432071600061e909bb057bee001897680082ca5e0ade1a81e89c121ca, 0xa8e2bc7d0d3a11568002c38b1a8946443a8e00220c47d4516000378c2e0b00cb6c26fbc0f06736c6b880000f23e428560d5011b432ce2544e6d5039413a96970f3a85c4bd9795388b03c0660a6a452013f22f51801a82d4f, 0x23e42809b78de1a385602c36b5698bb19010028ea94219e3d4559220b04770f039d74cb2834820d85f0c9931565211a62282d3162104a8b4083021c3a7cefd10db750d3310da80011a3607f12e2836972ce25c3c5ac95207, 0x9ba00153e8f010ac9a659859f576ae800628065b41a4706165b4aa71802fa8e55d14ba5a1055d000cb009b78de1a381661e073aea834820d85f0c9931565211a62282185a59c80695144021a9c7f6fd216081ab40006a80f, 0x883346150064e1b2657c956996620429d59f4724a80054fa3c050082b2a0eaee4cb865f8c844c95e87ae5e9fd3b5740000a698032cc3a359f396e58006f0a9c0400a23a488558f519e0b00cb6cc2e4f0ab17c327376ae927, 0x707a3cd235c6b61674a1fb4c93765dc9524e7449f55dd3aaca541900532ce4a8006996618a2cf48b472ae8006f0065b435c3480b1b6383d28d6c2caa7d1e020678f5156cb00511d24447c856f0d1c2b30bcbb24f5762c339, 0x632c5c85013158de0160196d9b2153b68707a3dad8db3f77b1324bb9bad32cc597629568002089c33a9634dd000bed32bac9760000400a23a160910ab1ea33d8cb1736a3540790a6f1bc34702c032db30bd5ad9077553b68, 0xd08067330becdc1673491d2442ac7a8cf0260b1b6137411a766ee9f5f6eb0f1ba2c0c779b182b7ce10c30cfe0560008f813158de00cef043491b0c61cd941856902bb0e4f902ca1056001b136f7a913a1e82b05600005008, 0xa442809e8e058065b6617cdc6f536666cce1646de8f3482faf66846aa0ada600cb2f6590287820513a70bfb5a469b0308b6c53e06402b0004f0cb492bc85b227000699662cbb1440a001aa90a4d8de30bef0d1d99cdee8f, 0xc141607a9b5de1a3830ac67eefedf3ace112869234edb07860444c7c000180fbf903e0032788811000005008632d3006205b30be58a07989d68670a46d32f9c3c80001e354da80819e3d4559220b00288ec95ab4de378317, 0x6f1bc3470ac058065b661792a14aad02b3f7973479621ce3711baa76b6fc919e6b2c0173051be7701e50469d9bba7c8081f11210e7f21ac3130c0f8007f6f9c44a469c4224000ab19fa7c0791f158de00cb5b2c06f809e6b, 0x6996618a5a162b659aaa0523e04dbc6f0d1c2b0160196d985c2955a1b6e0f374156f39729866b2c059093e0a0f46f923369a3702c456999ef0a89e1f394d1306582b0000200511d0b0488558f519ec5cda8d501e47c85013, 0x98a86c3c8000322fb35b68c148cdda380764035e039a52cdc0c2216732034002d07161700000801433c7a8ab2444766eb4c658de37868eb300ae8353fd90a0d53e8f59f386151f38b00ac00317010028678f51564888ecdd, 0x1433c7a8ab2441608e81fd559966eb4c05668899decb2ed5499314b2cc542e5060a43701ee5c0e4df20ae976099b806d2f0f049c3ce995a469b0305e6c4e806408981622e7c42a2787ce53c4c194034006584902240051b, 0xd24c107358ea5ec8c999523d500c4c01f0002b004addc3e03c8f8136f1bc34702c032db30bb154236019a327bb961c689277079ba0ab79a60581ab1be9ee07c001b51aa03c850136f1bc3471bf1580b00cb6cc2ec5d8c808, 0x1a2b3eb54e139007c0061f6982b007b7803385ebfda14a4c50b05826b62b8b11fb0560030fb4cb08354078136f1bc3471bf1580b00cb6cc2f41804cea5bab2163861d2207ebfda1648c516758bb04589d932f24edf20ae97, 0x158065b1b71c0cddc08e6b740d905f35c6b69b5c1962074eb02cae5744b9ac105aafec5167a4562a71a905809d010d2a09c8160440061f69803c8f90a6f1bc34702c032db30b81f35c0ad8ad806697705692754ee0ec168f, 0x5c4354850136f1bc3470acc2e0b00cb6c26e6d40688d1683607f61fcb388312b4cc4388b11b4e6a189c0f811190705d03025cf6018a9ed5a568415ce762960972e8f07a6f5538d2bf746290b5601a0003361f6983f85a68e, 0x789b00b48dd03f2cefc8525740ae72eca5d3b390d9d27f6fa0ae88587603400378058185643fb7ff0b04082b00047dbc6f0d1d9976101f000864d51672742345a0d825d9e71295b049450579b045111ea7ea20220000791f, 0x1de9f82c000080c68675060740002031acb43db730ce0560006a80d635b404680d0003540791f21404dbc6f0d1c2b01600d27459cd5219022c5c0400a19e3d4559220b01c48e8240ef7a1966a16385f0c9eb3394d30061b0, 0xf2002e5611699613208406359695c1d8074bc82d039d7520a661934fc3bc2d0003688b2ef0ef0b4002e561169961320840635968158583688b2ef0ef0b00018d65a056ae01d2f23b172b08b4cb0990420492073ae8c9ccc, 0x155737018a863f684b039e3481e43c6b8c14c09b4e891a56f86a9cc3cd5c4fe334116ff045800080c6b2d4ea8ce7cd58cee1aa000570d13993a8f9c469dca0d462e9a80348005709600b46880027855a658ae000d91dbe5b, 0x8ab354b093e9525f045800b95845a6584c821018d65a6f02f4fd83dc2e0b00cb6c2684ddbb0c86e838c72ae2de01602d0f619ca1445c2b32666affcb0398160005cac22d32c2641080c6b2d0bd3f7a3c6429a4f83940cc6d, 0x2a43b1b23b7b423b87600078cb08b21520002ad8d0cf1eaa1446e5a1cf1b6215ee4fc712a68ef000c6a648d5b7c39c00040cb4a0d4654d1cc0018d03a576a16e561169862003584c821032d1cc53822f064c91ab6f845800, 0xc22d32c264119e3d455b1a11a1008e85800d9687b6f01163bcd63872c81e4fdbae3cca14671889fa48adf27ea9a558e24873708f74052e8540c2708611d8f5477800d0aef30b93426edd86437417a7ec1ea9aa6c3a84f397, 0x2da8bcdc09e72f534a916eb3ad91dbeb8b9ba01640f38557ba709e61160006780f01a3d455b1a11a1008e85800cde3780e5cb43d8458e650a33ae561169862077e1abbd22a0f89f8d03bc0000f6f00354d27c17a0b072dca, 0xa9ea70c200000d1a141a8c6fd10cb70006359693f22c073aea660ef00003c068cf1ea2ad8d08d0804742c006b95845a6584c83968913780329f05e9fb07b85c1636c2684ddbb0c86e838dc429a1cbbc07b2851163be81511, 0x116000e60447b510decc4205c22c005cac22d32c26410804758d08dcb42ac7a8cf01a03dbc6f00b0018c408b570374ec2b4074bc87796e309531bf1a6c18a326985800001ab1d4cc18698005cac22d32c264108055941ca4, 0x634676a5178074ae2418b93708bc2015b28386a07dcac22d32c264117aa6872eb18547ce244461160193881e4f634aae45ed760a9f51b5000c6b2d03a57172b08b4cb09904fd83da9b5894e08bda41e563c082a4e429ba1b, 0x11a2ac678f56583d9428ae77da84b0a1f92497ce2493cf4858001221563d46780d01ede30b82c032db09a6f0cb4c682008d23a160cf9782b6506a519d07503f0d2bb57120d179b81726d6cea8389111acf1d190a1600065a, 0x8555111e8140a18c719634c6b8d91ac578b292345bf8bcec52c892066f2f91e80015633c7ad0669803dbc00d17a7ec1ee17058065b6137268dd93e0e5de0c54f6da19c2c3565cbe13c49d5f5304900004691d800ba51e800, 0xb1ee5cbb176000cb35096100c87e492480002342c0ab19e85aa519d9066e117a3d47a000468ab19e3d42c32c24403dbc617058065b6137268035bb27c1ca5e0a0d4a33b83ddf6a1906d32581614be2e50f21fd454962431c, 0x269165292520018b9a600f6f185c160196d84d0069376ec321ba252628fe12db1525363d29000c5c03dbc617058065b6137268035bb0bd3f7a3d0c591240cdebecde52694800014c5cc70640e51e9154ad1d3d1750d8a975, 0x11aa60b627e2ad50081e7aa0caeedf01901a9f05e9fb07b85c1636c2684ddbb0c86e838dc40e5de1b9b170140a0d3318e32c698d71b2358ae0c1ec9764a4e30224323d28027085f7fefec4097600003407b78c2e0b00cb6c, 0x160910ab1ea33c07b7847b6fb5527e458920ab5402065d89d167354865c64482ec000678f515616007b7847baa9162482ad9e8be0f6a0caed9617620e87e435e92ec0002c0cf1ea2ac07b7847baa9162482783d942b2c, 0x38924c9e17c326ac9a6254b309b2106964f7b29e3699d0ea4c0034cb306393d800698c508c5a14d80018c8bd6a97b09942bd8668b32bc613c9500032c00c5b0b093c2ad31d2900027459cd52190e3445c66c1a9ba035123d, 0x906b08003190329f05e9fb07a38dc42b2585b0f3289e72ef1b669a2b309ec8c42023000215c92cc2b0800448b3c64c98b3f52c000bb00a23a2ac678f50b0cb09100f6f185c160196d84d0069376ec321ba0bd1cbbc0dc144, 0xcb98005361cab0803270a8a7551f9ad1568e172cd084c4d5651a717342a3e97e5cc0032b2ca5940030f9ad15646d72c3c1435d172800c3f8b926a3834e4e16fd7a4faab2872e500124ca723f47e00329a3f47e002f491c, 0xb89bc617058065b6137de1155079d54190c65cc79502cd19228100168ed4b466480000513e8559e98b8bd3f60f46429a1cbaab61ae6cca279cb9522f5b35b23b7bd8c5480ad4bbcb980015343c0a4662e650646e20a3f, 0x4f8cd0712ac8fc14a3f0008f405317658de00ca7c17a7ec1ee17058db09a1376ec321ba0e3711a3d0c0e5de19eaa0103887a8a2425eb3d932154864aca5a3f11827cb9a4938b2c997ca68be0ba309ca281cc28fc14918, 0xa6049db880017a7ec1ea9a4f8064a93902c059343b878117ed2332f001aa9a65840142f4fd83d6eca693e0e5032a7320c5952c549c81822c059343a4020c42332d1b74103d692d45cc0018c9fb07a6903cb6913c68b66296, 0x7165932f9a229a2f82e8c2728a051f8003f7a3d24506287995e309e700001a60b919e2ac9105847a5d98c8f565803dbc00d17a7ec72ae25349f30b82c032db09a137de1985242e665e691b23b76d268902d984f64058a4a6, 0x2c90ae2a87952cb50eab971d8c5766d6a5020009100f01a33c7a8ab0b05d80511d231674e2680172cb11e9562c21c58cb176f185c160196d84dc9a37617a7ef47a181909f072ef027c8fda63718aab50eab15b42c52cc380, 0x47a5d80511d632c5c7ab2c01ede00c80d4f82f4fd83dc2e0b1b613426edd8643741c6e2072ef023055ace9c40e2a0c5ce804ad67b2623f564cfda61d1d38a05365986a97b0994553aae008c00062e3205ea9a4f8395c5e61, 0x206d32cc5a09b47fa21a6c3aba726b29252117c470002ec0288e8ab19e3d42c32c24403dbc617058065b613401a4ddbb0c86e9bc1499182ba8bd466c138924d0f13c2f864e432b24a88c9a6598d389b08c00019e2ac91058, 0x47e0010f90b8f40a65854d2bc5d80000b2785f0c9ab2d640308c00015633c7a85865848807b78c2e0b00cb6c2680349bb76190dd072ef02ecc5d8c80a23a8f52911820e87ccb161bd2430ab17c3264c44750756495242b39, 0x34f1e88c00015633c46e6f8aaa4c000cf1ea2ac910586582380591d2301b4068e501ede3782810182375966f738a04006a1d3ba7cbb47e0531e90d1a747fad36513e2b2b1940a81001a774fa0887a9c263a81001932e1c3f, 0x8831e89f1c5086ac8a33e5c9809c40bd68ec2141380011c02c8e8ab19e3d42c32c244460031902745b263c2a2787ce2c2762b2031591180002380591d15633c7a858658488068e501ede378118d42a04f9a930188234e9c8, 0x4e000431c8952dc40032c7382174e0e519d4187cabb503384431c8952cfc000bd3f60f54d0ec0f2b2ca9390a0f51118281000640cfc2b10a0002c0ab19e460ab6a111c02d41d9d23a3d59612201ede37869dd3f8613821a, 0x1a2f4fde17058065b6137268dd93e0e5de02382106d0164748c156b3aa0f5082769803046e6f526e726a9f33602174e33f2f0bda15e7b1e98580322cc3caee42a81b3c28883d026e331b4b4a990ea710dbb40bbae2352eb, 0xd64018b64c7700000d86b7d42cb337cd56f0a0dc021e5771d6a7eaa459879c0000507674d86b7d42cb337cd56f1bc242a6111ca84215955712c974918700000d81d1a10460004a9a93a584700015633c7a85865848807b78, 0xc82e640031962e2f472eaa344f19c5e87787994ead06780000060bd734e8a15a54d8766332a6c13d081e327b76e0000316c98ee880042a3e751dcd000274864e542b3608a3556f3732000558cf1eacb046eb7d42a4cf9b80, 0xd32608b03a020c9197ed1b4f60018cb542657b1db80004e03c2c34c7000315a1d81bac66c20ab19e3d5961226f185c160196d84d0069376ec321ba6f0732edecea83d389b2cc3c08563d00323ca0510e3421e52023a2ca9c, 0x2680349bb76190dd2cc3144d9686313154eb65a2cb55c8366f01926b46e640034c04e160910ab1ea03dbc617058065b613401a4ddbb0c86e82f4fd8e55c4e018bb99cc2edecc3144d9686103154f7659e336970fa1cd21c1, 0x73223442a7b0001613d990b87930138ab19e3d59612201ede30b82c032db09a00d26edd864374de00306e9d8890a31ccbb7856f01cc80024570c1380c3b19306ec4862e160558cf2f9a85a65841eacb007b78c2e0b00cb6c, 0x526ce620c58d7cc5c06006d456806e9d856866a3f543926c712b2d47393bb30bb79248157310165ee3c5f27b001682cf378c2e0b00cb6c26e4d1bb29a1cbbc16a20c62b0eed0aa165f438a62495a8000558cf1ea1619627b, 0xd1e8606429a1ca066d2c2a43315745b153db6853c3144b6501e336970e690e0b902c0e833be7d5a73896a00004e2ac678f50b0cb09100f6f185c160196d84dc9a00d6ec2f4fde8f430321ba0e55c5bc13d99327c564ba6a1, 0x50b4191625f15cefa49ea143f108a000069814318e32c698d40515a5a850223ef3b7c500000146982f4fde8f4303214d0e5033a2cfab153db6853c3144b6501e336970e690e0b902c0e833be7d5a7388a0000014d305e9fb, 0xae1a637817aa693e019de00b0ce98b94810d50385d0e1e5c81602c97edc3a464f60035522c4fc0e6836ba3a4bc93c00004e2ac678f50b0cb09100f01a39571378c2e0b00cb6c26e4d1bb27b01402c46ab82816557902d, 0x1402d5c1d81bacb1bc617058065b6134de11653d9b4282a1737eba072bc9d14ccd0657403a758655154e007000ae0ec34c658395bc6f088487d3d93c2ac2b9794cc4eb515d51c84f6001963be5709ee49a5f925418bc27b]
private def sub_c_0_5 : List Nat := [0x28d30558cf1ea1619612201ede0068bd3f60f472ae2c2e0b00cb6c26e4d1bb29ade001c9d16735486750871a99442a56a2966d446b2b5b250c98a3093e3686c8b152406a2bed134d06a00034c02814318e32c698d71b235, 0x3500032a29f280000138582442ac7a8cf01a39407b78de0d30a011d0280280585011a374ec2b8c638cb1a635c6c8d53c0073504e8b39aa433a8438d4ca20387511b4b511213ad457547200380004e5008e80a016ae06e88d, 0x2c97ed233870b00000380f6f185c160196d84d0069376ec321ba12724d7701380001ede3780cf1ea2ac9105865809c03e2e23ba774f9a84f6ac8c993e2b3a863d441435a8a31007001a7cbe47a43469d1fa7b000a84a0042, 0x17a7ec1ea9a4f9bc14f843547a1c3cb900b19ddf2ae404b7bcb2978d5ea7c000070119bf686a1c4b87c07b7801a2f54d27c0591e82c0f86597be6a96533e5e0ad8ce81f41a54abb53e000728f81f0000fd83d032549c8160, 0x58065b6137268dd85ea9a4f99bd4f98e78cda5c3e873487074cb900b0e833bae8bdf2f4b297853e00003808cde03dbc617058065b6137268035bb0e5c3ed3013d826296858ad803f96072ced0c4b88310e22c46d39a8627, 0x5443e0b915213ca7c0061fb04d3312e59da00205e9fb07b7bd699785ecbc8b29853a54c8da1d4b4b41d3f61e750ad151630a70a8800008bdea17619655a600003e1f69809ec1314b42c56c0581c4a0200780d1cab89bc617, 0x1f0fb4ccb3b4312e20c4388b11b4e6a189c0680f6f185c160196d84dc7c1825123e00000f6f185c160196d84dc9a00d6ec39403e1f69809ec1314b42c56c01fccb3b4312e20c4388b11b4e6a189c5e9fb07bbc14f957, 0x6d3829698cea6102c4dda39ef80d08641b0fa4593ad30000207f2d35a60030fb4cb04c52d0e590105e17916530b4c903b109f2b4c00625cb3b40041785ec3f97916536881cea5a5c3cea29c4eb5123d15100015e34e42289, 0x5cd6a569800cb0c1d845c45cc0030fb4cb04c52d0b15c4a0201ee8f19d4c357ad42ca37099cac5c8000ea210956b500061f6996098a5a162b6019a659da189710621c4588da7350c4f610041fbd1e323359822c81603d106, 0x6a189f14584d1e504ea5a5421879d416bb0ec9d94123b1b62092354b68a122c0af1f434e8412400187da65826296858ad806687f32c8083f60f747937032b4cd20796d2278a698e546b90bc0fe5e459611185a64b5107b10, 0x7a594990dc0224ced1e1e2d7623019206459062b132000a7c7c00701189407b78c2e0b00cb6c26e4d006b761cb87da6027b04c52d0b15b007f1510ce17a7ee986f04f8a69710c86e89b0242d3b0396768620c4388b11b4e, 0x344b61c3ba0382b4c00625da00209d1673540441247fc340440012453e3e003808c4a03dbc617058065b6137268035bb0e5c3ed3013d826296858ad803f8a88670bd3f74c19a581cb3b4310621c4588da7350c4f61064374, 0xb42c56c01fcb0396768625c418871162369cd4313e28b080205e9fb5c4a7c7c2a219d4c0921322b703c08cea5a63c0088006684dc9a3761ca7f2752d3b1b62099a886a8c9e2b9235a60006432864561f14dbc6ad6d2d1cf7, 0xd440440019f00e034468f5d542b89111d81ea4f4e1f3507ac40880063365daa00f00176aee80d00003dbc02c032db006a9a00f87da6027b04c52c081115a01c0000f6f185c160196d84dc9a00d6ec39403e1f69809ec1314, 0x1ca01c068f519e2ad9600f11a09ec8e8b2411541380000e0347a8cf156cb08e8278aae70f98f49d409c0000701a474703bcc2fa149a1376ec321ba1221563d467eaa022031b93b704e0035500701a3d4678ab65823408c42, 0x1403c8ebb6a6198456800b42c54700bd3f6a6b40a7c00e0347a8cf1573f59633304f4c056d97b2ce2d3416429809c005a162a381de617d0a4d09bb761ca01c0688d19d647459208aa2b4005a162a381de617d0a4d09bb76, 0x61f76056800b42c54703bcc2fa149a1376ec3940380d1563d46782750ac5ecb20f04e00199cfd00e034910ab1ea33c1393a2ce6aaf40710efb0c5688daa7bc95c23d04e0000380d19e3d49d1673541c43bec31c02f4fd8ab, 0x23c49005eb7300e711642b83f27cc51320005e0700bd3f601c068ab1ea33d790f6a64ae12fe86248002d0b1562ec66cbd9601ed56d3b0815b68edab0e68976187b49b90c86d5b25b18a21975f61f0001a631460d686e2b10, 0x6aa4c9abd88240c88c54b2738052c85e36824800000701a2347a8cf156cb09100bde5adcc039cbd0a4edf42b10ba70f9ba25066280017800e034468e077985f4293426edd8643744d82f47a8cf156cb2d3b0815b68edab0e, 0x1f05e00688db42c540ca7c17a7ec1e8e3711a3c728f519e2ae7eb2c241692ea603420d5ad1db523c62a5939c32ba2f50a9323c000703bcc2fa149a1376ec321ba26c04e01d998f82f003446da162a3947a8cf1573f59620f, 0xb4167b459d13604fa4291e0016858a8e077985f4293426edd86437400e0347a8cf1573f5963334d809c7c08d2f047abe12023badf37b9c3152c813800b42c56c8d90650480000e077985f4293426edd8643744d809c03b33, 0x1f25b15deb290b67541907a86cfdaf06d04e0000380d23b3f4558cf1ea2375bea1658a4cf9e6f7383805e9fb07aef30be852685e25918085610836a2c744c3e41025bf8fb5ac0540616b5b4c57264150006573244c80064c, 0xc6b8db1c1cdbe591cc9000c5c474558cf1eacb09108dd6f9bdce2b210a150000e077985f4293426edda9b0e500e0347a8cf1573f5963332456858a8277f15f88e80f11badf50e6f527355ce1f336047842b800a833a75506, 0x6b2d1aca57b32a736982682a4e4343e775f209c00354666690438988329a00064f10e21c000e017aa6b40a7c7169a0b214c39a000cab25b6f61d859950015f2d5b0b32a002c2611c3f8baf862f7378c5d5e32c378cf20e42, 0x66601c068ab1eb4c0ca964349ae043c190d8654000e017af1a4fe87cca6540000701b8b88e9221563d46797c326ac8c90001c02f4fd83d6673f40380d1563d413e2eb34150c963562ec642106d645621aa344b4f5fafe30f, 0x340716289cd000381de617d0a4d09bb7617a7ef47e817165372fa7c2c8c654d0b739a262113c90f61ec00317bd9621aaa68b0f5f1942680001ed85946b6e24934000ca19603d87b000381de617d0a4d09bb7617a7ed3e0e5, 0x15633da6192d424887ae2e23ba774f854632c5e9b0e51c0cb3551cd564e709f1593aaa7e20aa25440010fa708fd862a28295440000313a3211061015953e0000380d15633da61221eb8b88ee9dd3e381de617d0a4d32627b, 0xc5c1508eb17633a774f99576ed515141fb10e709f3223ab136561c804e00013b4c32401c068ab19e4887ae2e23ba774fcfd0a8c5c700bd3f7a3dde617d0a4dd4d6814f8cced3d7e32ae2cb265f4d02dc3daa232a0000380d, 0x1a488558cf1eb8b88ee9dd3ecb0c96a132aac93d9c547e868149900a8c645641f95f21c5b496ab49a00062e27c5662c441b409c35419500001c068f519e2ae7eb2c244381de0e54f94db42819c2e4dc9a376190dd013b4c, 0x6936ad90dc2b90d116a000c8390d69800b42c540a591b20d05915e3544001a600f1f16607c00000e0347a8cf156cb09162e0a86488eb19d43a774f9955649ece2a3f4e09a0a14ddcca8ef471bfd55bc1e14422009a000007, 0x662d519d5d8afd7d5872d4000c56be2d45b0b91a6d8e6a4b9aec5ad692c86d5ad4000d15a55f55cc0018ad7c698b92d6b0e621715720006982b590b0eb57761a4ae4000d59abdc25b00018ad7c6aad32d3d7e15ac3aec30f, 0x699613222d3c8568701b156676d2dd2d4b0f6f1aaae45b0b9990dad68b7159db10b1cb5000587b18d497300069969ebf0ad642c3ae15d8688c3ee42e4000d32c26445a790ad0e03b756d199b425a8ca192d8db116a59232b, 0xafc2b5875d861ec9173344bf92caca8ce5d23e4680270016fdaae76b836f590ae6001636c42886a8d5d725c1b7f5f17358e5d1762d6b24642c96deae4000d21875c55d0001a15bd6436b5a4338b8ab980058db10d4d72000, 0xcc68badc5a6650b900000701a2ac6788d1ea4775bb2cd42a4cd866f9aae725959519cba47c8d05a80001380701a3d4678ab9facb199e444d0d32d0d8462a3e046aa223badf50e6f526e726a9b05a780f212d4645621725a7, 0x24fa145603e3763e40000701b8442a2a200001c06cfdc88ccc13b17b497502a34cb42a8ac2603c84b502106d61f6a6fe2e66b16d2dfdad644d5b3b5c1b7ac8413800666d5172588644d16d6b21b78ca19edab5cc0016c354, 0x11badf37b9c10ba85499b03e735436dad6543e4bc2f6856600033a2458a0f0eae657649e42e851442b1799bb477a3b780f900004235ae600002c0380d15633c46e5a1ea4775bb2cd42a4cf9e6f73833a750f92d83d0d142f, 0x16bad83096160019ab34ba8c24005babc6c19a6307c5ec2718e33c64c1c0063ec6f8e31ce3b6120031fd9360e002bf589654ba000007ba36918bae41f2c7990ae61f2002d85bc650b980065a00e0347a8cf156cb00591d, 0x620c963a92753da144760e1f20000855b64a000084746200032d00701a3d4678ab65802c8e88dd6f9bdce085d42a4cd81f39aa108911785ed0acc03a24596f941e1d6218595d92790ba14510ac5d66ec099bb0000423bb10, 0x53c002e55cd63c6ec0000701ac5c46827ba3690910ab1ea33c36e5a016d61a232c0a8476c434cb43add9bb15c07a8737a93739354f99b010a3e6ea2e8655782dcb0660ec2da0d8c63a6ec674eaa0c3d15dc982b767541c42, 0x44a6d83800b4380d8a814b236409034368398edcdb56ac480000f900f6918baa2b4380c139bb5a96454f2e85d000003dd1b48c5c06e70640c86e6ae40a8b517434c02964183341b5178d9bae80016858ab4c7f0481835b0, 0x1563d4678f95d04808ead4b95735838e07789f29b68503385c93dadba8d15a5dd56205e07b2b854216a561881f2001838e017a7ec1ea9ab9401c068ab1ea33c1d2bed0e1e5c8677496b5ac2b1000001c0691d11a2ac5605b, 0xb90ba0ddb215a8a787c80000f6918baa2b4380c7cdc8bf8d300688d04f744558f519e4808ead4b94c1c703bc4f94db42819c2e49eea5ad6a8c41a2978baa3d95c2a10b52b0c42e800001ed231754568701b4c01a23413dd1, 0x3085b559ab300009c03b17b49745515a1c063e587842baaa78902d460e381de685c2e49eea5ad68a3e400315544d300380d376b500a0507f164318b066838caf1e3fc698f71b63cc74a78000f900f6918baa2b4380c13dfc, 0xbe2ba0000e017ba154d6814f97280380d1563d560d2e9ed9def88f35d0000fdb4c00e034558f50f2b1c2c51d582002d684060e3805e9fb07b4d9de00701a4772d5ca544d30468ab1ea33cbc0f6570ad02d2c14f0018c4687, 0xc077354d681a6c9f072e5a00e034558f519ed15872b3074339742b8398c7525d02a22b052009e72f2f4a9211d70900000e017a7ed4d00701a2ac7abb4a5c1e58e800080c1f42a9a54401c068ab1ea33d428ce5d1616750aa, 0x26edd803aa2699612e5642c8ca6a9b27c1ca0348e88d1563d46783a50a3398805263b9dd25d855ac3cc4f4f62a47cef8eb88baf74f32c8c8e1a67224b000101838e077985f4293426edd8645ca544d32cddad17a7ec1edcf, 0x1f2a8ad0a4000f6b6d99205a810836b0f6b17f120000544d300380d11a2ac7a8cfb9596820307b9e474703bca6da1701e17b9a49ecda40baa92cbc0f6570ad15085a31129254193480000203071c02f4fd83d77985f42934, 0x8fc87c900006996847c59701f6118adb9b2cca9aad8d510d0adae03b5f9052000004e01d5134cb08901598ac24ea6c905afc824800000701a474468ab044a6d4d8006f00b30b8196d849c938001c0ef342e1724eacc00027, 0x5646413d9c505210cd423f28d2c13821a2c2f943699e85721e578b70a4901fb8b70015f6c40834800007c82700e034910ab1ea33c90319014c688eb2c4806493469dd434d959e9f32b6b6d3ab268a6413d86dbaa0a550961, 0x2442ac7a8cf2f864c98c20146ee63dacb4ad41d6b00000e0348e922192a714417c3270816080000e034678f51564891ea526585863f21f5100000380d1ea33c55b1a6580288eb192446493469dd423829b29ad0ba7cca819, 0x47a3d59600a23a5f8be0222c291d0fac100001c068cf1564898d23dd1c2b07ab2c01447560ad62c31e90f8a302f080bf02248e05c000ac00e0347a8cf156c699600a23ac649113e2b205c1139c49437e4b01700001c0691d, 0x634cb00511d2448f529017d32b056b10743e8f91e10cbd2c7283d1f5d205c0000701a3d4678ab634cb00531952a0898e24aa059943584479ab580000701a0288e9221563d4678b648e9286fa9552a0000380d19e2ac9131a, 0x63402b470171ba7615a23d43e6440b80000e0347a8cf156c699600a23a488d5443218a322093e0c42d86d1919086440000701a3d4678ab634cb00511d6324894aad60444e8b624a7353ad79a3d001a385600701a3d4678ab, 0x6340380d1ea33c55b1a6580288eb1920e6a91f10cbd2b5960d07478ba58e2c8a3eb04001aa00e0345591d1ea33ccb32c1ba76221a8c5200d2f5bdad4818ce75655ac0000500701a2ad252f847a002fbdf8664644000ac, 0x5a980ee5641582001de29b1588f40031554402dfc29e610644001201f209c0380d2442ac7a8cf6320298d11d16ed32d08f801965c07b3656649ecc0ac60cc22d45afb60d1187321b90c3c0ba9931a6451e82248e87d60817, 0x1b8442a31716e09c0000704e3e490017544d32d099147a49d608420dac3efe2d6b456bda2603b10c919bdba5cd9d990b55b8405c00315b099058f59bc06b61922d6ced6f56b0005c8b62e9587650b5800191544d32c229e, 0x2416842a31716e2dc0001700f5f6d45a268975daa5afb94c5701b0fb537f0905b9b4f811935b5b74d55a0317bccb509000002f5f6d45a268801eebb0fbf96bf01da9b58d5190a9eb60c2c5bb351f04800041d37e3e400007, 0x6f00b30bef060e92c0cb6c26e4d05eb762f07ec7b05ad1e374ec2b8568018c41fd4f0610b737e98f530b6ed23220019ad7c6aed56dcdb564c480005a169961320e0362b6587c00fb30d55835b5b476e59300f00001c06dca, 0x1ec1695c2b4542622534a83260080034c080142f1e31c6d8cb1a2c100001c138b701f685a6584c8380d8a817afa48000db1b46c91aa842bab75f02587b726440a591682cdef199100001c0688db09904558f519e4751ead4, 0xb37626dab260040018f5d2b0f9d8c8db5b7acdda1d8e630d3ef0a4b001626bf3293220000380d04e2dc0788d69961320e38b4205ebe8ab1ea33cc8802b5b69da5b57baf6b33b30fbf8b048ea3d5a8de3783074960653e178, 0x496a7ad4b0fbab75da200200001c06b265828f5bc02cc2e065b61372684996a3076ecdd06429e00010836b0f6897f125800b736258300f00009ed08b769961320e0362a05ebe80701e0094f30663c1b6d8dac68892dabb55, 0xf47e94f000d1ec500b66c2c48551b9eb3f596dfed6b1106f5b49fa000ef1aa1a46b62604800e42a83500c0a16e001aa343b736c6d4b2161f75da233db8e03c00027699612d0817afa01c5be38c8380c01317ba2d52cd80f, 0x1e03446b54ba83d4678ab658de016617de0065b612526e499608ac02647c1f0f7d1cb89133be382d8f0307fcd6f344c07f0019403f87f000051a08c8d167c4e0b627418296caf09e0704003766e8321608007782df35c09, 0x13426800658622cf2c3a9e00005ebe827b4292daa007005911a65845a790b01cfd62ac5eea2d4029645fc590682d0edd00f612a783fdab67acf2eb87f00001c0bd7d04f685a658400591169e03c853f525b175a96458ad90, 0x1a02846a4b9fa2b00983e1efa39132161ba7602aad6cd6691b2098120d7153a01814a7800378c2e0b00cb6c26ed5413da169961003802c88b4f0180d1ea33c55cfd658c570309a0f4d8df1bdf19018d3645abd0b5800650, 0x1a2ac7ab78de0a794d0bd2487ee9822c4be98d6b3b404a710d241a0aa03c00010ad2b5800378de005ebeb5404f646d0b15b20d0edcb4cb0801c016445a780dfc64201e1fc0a341b6ad56be33515ad12d6321baea7987dba, 0xcd702521e061341eb47e6c2c40591be622fe2b57cd6b6d0f7d31edc01e001b41600344209bb966da2b40001700f5f413da1699610016445a780daa59162b641a1db97f19080787f028d06dab55af8cd456b44baec380524b, 0x6ab68d9a80d1563d4679decdac0c86bac6c69b9231e1024e9686d5dd1cf05c52a5024001de66b8121e8fd0b70001fc03802c8809da65845a790ad0e0362a05ebe80d1563d40a00ab2364046b416876d6dd35501eef05b8ac, 0x6c8d6dd096201c1650ab616d2c1071012c0c304641ec6ccc0d68ce3a390a8f98a3898048003bc02e09da65a100401e7ed7d49603d6a0f86a96605bb5b01c854563642c4691d08596c2c10713693b7613222d3c061fd8ad96, 0x24ad32c26445a780c3fb15b2cd56d1926058065b6137583a38850ac6a8034558f56c8d6cb11fbaba3040000704e00a7e817afb6852580f5a83e1a6584c88b4f0187f62b659aada366ad52cc00d23a488558f57782b05b9a4, 0xa64751eeb707d2080900004f685a658400e00b222d3c073f58a817afad512587f01eb52cb0f8b30d56d18126f00b30b81924a499b61375826fc60e6b6f81e8fd00f000049bc6f000e09c014fd02f5f6d0a4b01eb507c617, 0x1907b0f1b03422bf27428502400003802c8809da65845a790807817afad5ee0da162b61c394151f2df1d0859348d85820be77eda734b5fd082b006b1911b80edfcfd1563d467e060f5828ef3ac21a439372464cc786091c1, 0x62a2ac7a8cfb0f5f0c88a548b1408566f3a86d0a0a9b27855870ba8028e8a4ba5d0fe000394151f2df1d0859348d85820be77eda734b5fd0801c0164404ed32c22d3c856870180fb7ec658a817afa034558f519ed5c09362, 0x1563d4678c837c7b0f1b03422e38ef51c0bce803fb5513975191d8948a42882a9b0df646c829440224a0566f3a855aaa86f0003e5be07282ae842c9a46c2da4618ac04ed32c200700591169a3e01a03d8c88dc856d27eda1, 0x4dc91a8e07f591752f4323bc162567e8ede0a6ec868b682bc278012001819aa89a4cb0483f8000241ca0a8f96f8e842c9a46c2c105f3bf6d39a5afaa7d082b003802c8809da65845a790ad0e0301f6feda31962a05ebe80d, 0xd080491da996f1ae54d8e27f0b3e8e24648a52882bbf0240007cb7c0e5055d0859348d85b4e846082b003802c8809da65845a790ad0e0301f6feda3199fac540b80d1563d467b5f17cefc0906f6c4dbf0307ac14779d664e, 0x2c0da1b19bd210918641e26d2e80371060fe1bdab89bb830496c9b44597a2213d943f40822046533bc294a9b16efe037000ba8c8cfd5890de0007c8ac01ec6413da162ad300b80701a2ac7a87282adf1d09a40b2d85b4b04, 0x11a00b2202769961169e421ea33c55cfd659a8737c570dc000091620dcd6c0900004f6873587ac0c2b00380d01ec6446802c88d32c22d3c8580edfdb41ea33c55cfd658c540bd7dd1e0f73616202c8551be622fe2b6b581a, 0x6d397c9a37629b4d94d07913c2f81eac10329f00380d01ec6446827b42c55a6017afa33d3618e547298ab54aa8d08b6709c79226c0006e00e03407b1911a00a7e8ab1ea33c8eeb70de000090e077985f4293400e03407b19, 0xc063d4678ab9facb00bd7d5d82722bcf050ab657f5c1004000090e017a7ef40bbcc2fa149b827b42c5437bf8136608830e5268ddb45b4cb0801c016445a73f4068ab1ea33ef4648138000090e017a7ef47bbcc2fa149b9a4, 0xdc55837bf8136ed119802a82008000121caef17127c04f6858a86f7f026cb229ad023800c960210e830be852684ddbb0bd3f7a3d0c03d2a4321b4e7dd0e60883014b20d0745d9100e03407b1911a00b2234cb08b4f215b4, 0xb5ca616b8120003829b29a0f22785e9a46d27ec1e8194f8d515f1a297e09c0000701a3d4678ab6584f0ab6b2274e880b800cae670090001c02f4fda7cceeecdda0be01e0000380d1ea33c0b827b42c54090e04f8a685e9fb, 0xd0a4d09bb76190a683cb97a6c2785e9a46d23953e6b83f60f747ac100401c069221563d467e2e028028058400a0d3046b2cc62c53193f84b78d18ae35c6d63da001256e8d494d955e579d42817d4315c13d7e646498fb5af, 0x130000700bd3f6691b4e8f77985f42937cbe3094d0790322f80c1346ec321cb8e54f9ae10c0635af019ec8280602626e06f000381de617d0a4d09bb76190a683cb971ca9f05eeb800e0347adaf9d96b96b86e000381de617, 0xd473990886cdca1bc0001200e0348ec553e63805e9fb348da747bbcc2fa149be5f1844d1bb14d1908605f3945341e5cb8194f80f5608e37100087aa2e0df3a84c60363f5ee16a9400d10837800b6368d82a942f4d3090e11, 0xc856e1176446af3dae8d7e5f649ae806f000381de617d0a4d09bb7617a7ef4780701a0488ec5540c6c0f9d365341e44f03d56ed00643971ca9f35c2c115633c13d7e566c8c930010dc1bf20da4b656118f07d69960ee7bd9, 0x566c8c9300165361d175b7b64c284d8001c0ef30be852684ddbb0e541e6dd8b9d4282fb84c00068001c0681223a381de617d0a4d09bb76190a683cb971ca9f05eeb83f7a3d608021eb154f9a060dec662baa269961182e41, 0x2684ddbb2c11ca488558f519e1bc46bb762ec6acc57ed3aac84da7b41ed54e2dec9ba404378001c14d94d07913c2f4fd83d56ed00091a46d25334786f13026ebf0273ae50d8cbee3681bc000e077985f4293426eb0401007, 0x843930c827b39a71414843857130a33b73a224b094b51240000380d024474703bcc2fa149a1376ec2f4fde8f348da4a68022442ac7a8cf0dec508cb16699a7559421c989ed031c58981bc0000701a0488e80f1c0ef30be85, 0xe0340911d1c02f4d236977985f4293426eb04910ab1ea33f08854d3aac9dbe9f34307c4c00000e0340911d1c02f4fde8f77985f42937348da72f9346ec53560819a6c9f0011221563d467b14232c59a66110a9a7559319, 0xb1c261a607800e0340911d1c14d94d07913c2f4d2369d0a4884e0a41d829615806218f9a4509005412e34027458c644e00000e034558f5344c64bc4bd14a0021041f342270000e077985f4293426eb040380d11aedc4d800, 0x19eb535b98acde3040041f8566205b8001381bc4958913600ac70986981e00380d024474705365341e44f0bd348da5de617d0a4d0558f519e290760a5856018c410cb950404804b04ec662beb7cde09c0006f1256244d802, 0x8ab1858c9f3507ac413800136d300380d024474703bcc2fa149a1376ec3214d07972e3953e0bdd702ac7a8cf8562dc035ca3203d060b17632031aa252bd28f2f60dd3b14997dc438b2ba546290aca30c0000701a474558f5, 0xa6ca683c89e6c9a04910ab1ea33c1393e2b25d0c9c415260198d21fd451624a47eb40a70223d87d212c40543a92c7351d276989c43780000e0340911d1c02f4d23693f7a3c37892b136384c34c1362734b02718650f551a2, 0x4c531ad9ab306886189b00001c0681223a3814d0796c8ef30be85269a069b12215633c9f15932715a20b398b001a4a47eb40a7049195d50d3138898001a154d0e000401c068ab1ea33c520ec9fc2480000701a0488e8e0, 0x3f60f5de617d0a4d09bac10329f00100701a2ac7a8cf18e290760cb6996628e8a56a8af95992697574c9e1980dc1b80031a13001c0681223a3814d0792442ac7a8cf12426da669d5649ec4e0006342618c8121c02f4d2369, 0x632c5c0380d0244747029a0f227b42a7c77985c9a1376ec2f75c1221563d46789b69962a26992d47a755921a0526a0d01d136170cc84878fd2bd444b020eaf02106d2bc0997a54414a0018c8121c14d94d07913c2f4d2369, 0xcb57b938b05749906e6ad7a771c1419c4a78ad04e000544d300380d11a4744d8c1b942dc9f15987a26c006aa2830f84d80000e0340911da6c394910ab1ea33d8d0981387203709b14ad311fab20dc0029b0e51387218d098, 0x190e5c72a7c17bae1b20cfd2c2704c6b7cdf21f3da2c1380029b0e53901bc372a269801c0688d024474703bcc2fa149a1376ec3214d07972e9f05eeb86c84884de9613826042c201360015134cd2d6100100701a3d467dca, 0x1382627ee5abdcbc87b5315402600000701a1b84681223a2ac7a8cf1302175ba93cde744d867b14b6fa6309800167ad048514a0003786e53400b4289b1480480380d1563d4700791d92f4bc2a26982348ebbcc2e4d09bb76, 0xd0a4d09bb76190a683cb971ca9f05eeb8a6c008910ab1ea33ee5305c837356b8b72825e0da8d5b3a2700000701a4749f19352626c0006f0dca89a60121c14d94d07913da147280200e034558f519e7204d8a41d92f4bc2f6, 0x19e0e9428d51ceae2df0061a42600000701ac68468e077985f42934a6c488558f519e504bc1b51ab674378000243814d07900e0343786e11aa89a6098124270609412f00440880002426d5134cb0801c0688d23a381de617, 0x1a0488e8e077985f4293426edd86429a0f2e5c72a7c17bae0010ab1ea33c08b2cc2372b2d31a698c1446dceb9ab5c378985e43d8ec2b80b43bc034d3994a3008800c22d30015ca60b7380380d6342372d11da6c394558f5, 0x1a234088121c14d94d07913c6905e9fb07ba14728ab1ea33ee54fdc827984e03a50a33a972be0a304dea8a41820015134cb0972b20e5a00e0344691da6cef0558f519e5e1790f63b0ae15a05a1de019bf18830827000007, 0xe2648c9a546996618a0c100001c0681223a381de617d0a4d09bac1a6c008558f519e04460b1a6584e8b39aad421dc38992326951a65986280440001100e0340911d1563d46788d183adf508c10000095134c0f0c52c2007, 0x2e0000880701a0488e8e05341e5b2681a6c488558f519ec69960c10dc09c9f159326ce62c441b4001a4a47e538248caea869886f4b47a04e0000380d1ea33c55b1a658474703bcc2fa149a1375834d80113a2ce6ab50877, 0x1c0ef30be852684ddbb0c817a7ef47a1817ce50a61a46d397c612361ca9f35c07972ec080c8185c42ac7a8cf658b535b89b0841b549885700c34f9dfc02ec3d80359af00a14540c02e0000380d15633c0bea11eacb1d16b2, 0x4ea89a658400e03446811024474703bcc2fa149a1376ec3214d07972e3953e0bdd70008558f519e05ee565a60b906e6ad70de2617b2f21edb54ec2b84403be654d351805c0029a02200813aa26989103c00701a2340911d, 0x1ea33c0911d04e2340b811d6fa840880002ea680880204ea89a6244b0801c0688d024474706851ca9f1de6172684ddbb0bdd7003e9b0ab1ea33ee565a1399041d28597a730f32b81dcb2281570896881749d11cd4f008800, 0x61ec36eb0170014d87280701a33c558e0d029f14d0bd0221607a8023f60f4a968701ed31674fe390ef30be852684dd60b14a3a49959d84032581bb68f430b88641646d39f6e54fd60b90400dcd3fb80e7101200001c068ab, 0x5c40f4a90c84f8591b4e7dd0fa0484387cd781807ac1a6c0080380d1563d467aa2698162c231459d4767f2b324c7202181202f38abd9fd003910442d381aa7331e70a276ad26347b5204800002544d318a3157f0b502106d, 0x86c528ed1b566498fe86b00302c440010003805ee814f8044b23873f6ed00c960534049b2b1962e0f4a96872119ac0780701a2ac7ab150f49183fd1bbd8be40b8001c0a680c8112c0ef30be852684ddbb0bd3f7a3d0c0e5, 0x26e6088366bc0d4d80100701a2ac7a8cf9fd46e8e8430d6bf58b4120300000380d0240288e8e017ba053e0112c8e1cfdbb40325814d3656320f4a96876d3a3dde617d0a4d09bb765834d8011221563d46793c410cbda6058, 0x22581de617d0a4d09bb7617a7ef47a181cab881e9521909f0b2369cfaed16080200e0347a8019c44980c5fb14886a61e18002000700bdd029f00896470e7edda0192c0a6809365632c5c72bbc5c4421d003d2a5a1f0be85, 0x1c09f340a9ad0a2f40c9fb07a03c08bb42c8580a9387d0e0498c80a634d946091d658005670eed32d30ca992840640e6c9290e42c008001c02f740a7c022591c3d361ca01c068ab1ea33c009c83533f80080002e3814d019, 0x21a09c000110023e60ab79bf75ac0c00000204a0a8f96f81c9d0859348d8582002022d318a0ac477a3b783bd784a6f46bf85a405c000116980040166c2c4b380900000201c06e110a89a18b8110000080380d2442ac7a8cf, 0x1f201c068ab1ea33c3937c7426903c0596c2da5822d037a388142d2762153475065f415000183158ec4099d50a428c6d3d50a8000391de74017814000022d30008f9004429ceba559c589d080e6f9a5f4914b3c2d84ef363, 0xb2691b0b69d08c1008b4c0041e05612262a2241382837ac0d690e2758ec409bbf37c28cc6e906c4dbf49a3a4f2e091f96379508c1bc3fb4af5627c3e06209c000011580458bb19004d318a5986a97b1aad96112c540c027, 0xe4e842c9a46c2c1001011698c505605404e8ef476f077af094de8d7f0b481380000e0340905411a00808b4c628004558f519fa6413bf823a8f583b780260f87bb2c2428981380000e0340905411a004c18f96f81ca0aba1, 0xbcb8d31b2350516bf21e44050000008f9024df039415742164d23616d3a11691dec0cd880a3041580a13694a71e8547131502363d01802698c512db42758bbc200c800e034558f519eb23385e89e20a0000010250547cb7c]
private def sub_c_0_6 : List Nat := [0x2949700be99d08e34df362062f99a02ed11a2acad8334594ce43eeb1c368819800ca02441880002e01c0688d0022ac7a8cf0504751eb076f00f87bb2c2428981400062a00808b4c6296100380d0281002825bb1f8c5a1632, 0x71a6f9b10317cc4fdd898dd269e4071ea00e034468ab1ea33dff83387cea864c0806600008b4c0022b014013536050013144b6c56c7b42bca01c068400a18c719634c6c8d47c8126f81e0139a40e5055d08596d2d85823bf, 0x71aa6ca50140801412dd8f37d8c52e3426c58caf2831c698d9f32350679bca09b450a38775da2050000008ac05004d4d802022d318a25b62b63da15e51f2049be07804e69039415742165b4b61608efca525c02fa640a684, 0x11998ed7e4104e00001011698c500080701a2ac7a8cf11a05c143f823a8f583b780260f87bb2c2428980b80002fa640380d11a09c008f9024df039415742164d23616d3a11820116980083c3141582ac7a8cf62a0a009bbf, 0x742164d23616082b00380d1563d467a4a0442da830dc1b4ef41400002205c0134c6296618cb54bd8d5acb31562e09c008f9024df0394157421643c58400e034558f519ede0166f00264282e68e5a4be8ef506a5e14a05887, 0x65020df2027000045a658400f90721dafc8805c00002022d318a0011f22b00907282adf1d09a40b2d8582017633661aa5ec6ad658138285f48ef4718d77ab4b4681200009c08802698c500bd98014c5c0081282a3e5be072, 0x6a97b1ab59662a01c0680a23a0318d3170240047c8ac1563d467a3bd1d9b1ce8193f6634394156f8b40deb8301c1e05f0c0608ef422ac5d1aeb1e094821addd372c013541a8c1020445f98e23c1bf40851cfe816a76945b8, 0x15609d4aa4a0440a000027022009a6314b30c65aa5ec6ad6598a80701a3d4678ab634cb00511d62e048008f9158beb4796246e83b3117f6b606ab5b68486172fd9009fc089ce0621be3246538904e00008802698c52cc319, 0x2d85b6e60330000440134c6296618cb54bd8d5acb017ce0c558b80115801c068ab1ea2240c23e050de0166f00264288fae2032a9f473a0704da347b0330cdddad8be6b8be8a405c1354960b063062000053170022b00380d, 0xb865f941c47a3e73c1400000e034678ab0243d418cfe022009a6314b30c65aa5ec6ad6580be70634cb00511d0024881437805985f7811f033a38e429c6d940819c7e0ee1c4be1932625a40fcb38410ac6e0cacb99b80f800, 0x9fc009a6314b30c65aa5ec6ad6580be7045d6118e063a3eba6838dd3b0a8621bda06975722642b8ec4aeb927bb0cf9ad58e69ad3ef981f00001c068f519e2ad8d32c0144740fa1f3544300880c32c41c188122448f263e4c, 0xa7e87ce247e926374ec29c33aa64c686379afa5ed025b456a049822000048008ac00e034558f562e0298d031050c700f82204e2da8d81f00000409b78de001c068f519e2ad8d32c0144740fa1f3544300880cbd241c09031, 0x2814318e32c698d71b2356582340b9560e2a714c98d0c6f35f4bda0d8096e8da812609c0000701a33c558121eb3f80f801158a6c2031c2d8045a60140a18c719634c6b8d91ab2c0162340ba85a368b130a5f15da8772442, 0xd60d2d15c76475faec34a0620000f801158a6c0580701a2ac7a97819e3d95c0402d8cb0468171f2a64c686379a1b2aae07d1e3020ab7c6080a00001f0022b14d80b00e034558f50445e0678f63b0374094fe0805b008b4c, 0x628fe3380ab65896c468120c6f343606b9b768b653234ef762e3b380660000f801158a6c0580701a2ac7a97819e3d8ec0dd0805b008b4c02814318e32c698d71b23502e0098a25b7f0c56c7b4245d9c19608d31a18de6bda, 0x19e3d9790129fc100b632c022009a63147f02340b8f988487c13828d1ca71508773a40c51a69306690dc6b5bd94efd3c82700002c0faf200e034678f53a4007471b44585e02016c022d300a050c638cb1a635c6c8d40b802, 0x3541dc389d2050577472a106263431bcd79c1ac1a5a2b8ec8ebf5d869409c0001f4580a008802698c50008ac536fe0090f900e0347a8cf469a4c19a4371ad6f653bf4f20c40001f3688b00380d1563d4008ac53602c11178, 0x1a2ac7a8cf9fc088bc2f21ecae013839d747493f683050a701100003e0045629b01601c068ab1ea088bc0cf1ec375790129fc100b601169805028631c658d31ae3646a05c013144b6fe18ad8f6848bb3832c11a8b013967, 0x22009a63147f0224c18402d80487c833538a85d28779000c661a1b0620032c2a60660000581f00e034558f52f033c7b2b81ba1019608d2450a89e6bad439bd1625f88524f5135104e0000f801158a6c2016c01605c09007, 0xd606c0001f0022b14d80b00e034558f52f033c7b2b8022009a63147f0c541101811296ec7b4202f9c02032c0283e40c98d436011c186374a52c6a04c1c8f840200003e0045629b01601c068ab1ea5e0678f657005c1123e, 0x9a4d3bdabb8f27986b382a206eebdd866c0100000701a2ae49801d1c3d40581f2f033c7b01402e1555abec0361100d80001607c0380d1563d4bc0cf1ecae008b4c02810028631c658d31ae3646a236a64b3036385e4da2, 0x3e0045629b0805b00b82247c09c05af200e0347a8cf3a40113f0280080000380d1ea33c09031a6e07c008ac53602d7902214605d1f011004d318a3f8112100b60140a18c719634c6b8d91ae704b63e4559d230a9f8aec93, 0xe03428631c658d31ae3646a96ec7b4245d9c07a8cf156cb00588d1f25e07b0dd3b0ae0021560721c750e6f4be06e49a1c04ea70224a479af6b4b18bd2771ca88956ce0100029977a0650db8372409c000b44590f80d800, 0x538870138040001000380d15633f5080b03e4887aab8051a8818c9233b20cdc6800500000f80701a2ac67a614bfb901880001402c2032c2c2ae0140000022b0110a302e8f808802698c500fa9b7f0c540c089306100b6014, 0xc292081380000e0345581f0022b14d84019e3d4025e865802c46a2c36897ddf4427ec87c11000022009a631403e0045629b7f0c542001702401c068ab1ea33cb631c04460c4481847c28c022859c30a89e07705141ab501b, 0x26de37868e44c6012dbf862b63da122e23eb888501215860c44818436e8153cc5549a3d7f81800005c0900115801c068ab1ea01011027a374951f0040000880380d15607c008ac536100678f50097a0059785e43d8ec2b8, 0x7c0080701a2340203e1ee16c09b78de1a39131800163d4678ab658efaf43fe88487c1380000201009b7803e01c0688d1efbc3472261ea33c5585b65887cd54420440000b802022d318a01f00201c0688d0080f87b85b, 0x7c3d4678ab0b6cb07b8136f1bc34722677c05c1386379a045a618002814318e32c698d71b235004c512dbf862b63da122ece002c8f8129fca70e40778fc1c5d50285e41ace95a24eac8ee3d7ebb0d28010009c346cda028, 0xbf40440065901725e4924d00e0032c80bcb446d418710040100016c00d28d982daa040080000701a0040080019e3d45580102407c468046f1bc00983e1ee16f4722630002d0b0189fc009508010000880f80100e03446804, 0x69803126e964ea9c726c1b00e044092a1574ad63edb643605d39912214dc23b02cc2edb14d0bd5c44d09ba173f6e1dbb315d1e84ca6cad0300005190a0589f14d0bd6c81600b800a892c0be99bd1d3bc09000a6dbc05618d, 0x8aa33053004889aa80c15945007da600cd2c9d726c1b00f2280321ba9b35c0b8ac1cb4d8ec8180000049b10f83607c0000101634ce8e59559968120cc14c010784fb6365c56d0190da10937ebe99098ad000685da8a3f4af, 0x5000000e596365c405adacb406013eaac351112d11bb3aa0e29543d429f40c000003964b8e5a04514a1293a04e0032c971016b6b2d25a1e03305301f49b868b400c00c8b2490220000072c971017968368421a674556024, 0xc027ce1506d085355df46343fa8938077328d300621ead1a5b672754e25e0cfa61953010140f9063bbf0c9b928b24c140000179656d615a3c60c18800017354368427783969b685c2edfce42a12695122bacb1d9a1dea851, 0x7c0009d0061a6745562282189346600206e0032c80b27434ce88020660032d6590306b4b8809d4202cf9adad55868144fb4b43c0660a61a70e03bdde018640c390f8400a000001017aab0d65acb2060d6971013a856d31b, 0x1d81780000126da7e0d85c00000414659016b698d818c026b404971cb41b4210cc14c07c11077698030698063200cc1be964ea5660dd4d07c05c565360a8a865205b000ef29b2ba56b0e42a00069886c0b81700121e45a61, 0x5b45c40c00935a7cf508280b70962a8063202bf571590b8d300605ed2d06c1f017030000008ac5349f3408bd70e5903cd361ca02f2d6590307cd6d0282e216e12806d5c564d6809d4315457cd5854c6da600cd2d9d60db7f, 0x1e0330532aca065d23f83e3200f80000184aef8310000039672d21a26c16e0d81f18e3a82f6400b600000c5284a4e82f000cb202f2d13c2ac5f0c99310502bcd841fb3e43c2d800003230e565e7451fc1400000396405e5a, 0x1e03312d52a1a6ab0122f688f4edd1011b409c40947d5421bc005c3c99af87d4472fc6509706ecb53ecc842b0dc002e1e4cd7c3ea2392eac85fb7a9945d2aa93f22f88d428da1d456921037000cb202f2d4874598683132c, 0x1991f57b219a86e8a63c804e220f7818d2241b0ed083000149508c9873702a22735d604c8300f0e420c0000127855a2207f00000436b4c4eba5806018cb202f2d04207c9348d9ad47123326c449156f89f1592e81b82f4fb, 0x3f7501d72cc10a00000e59017969a669610706c9e19326307c578fa39496a2908300000436b4c4ebb3b4b5840180632c80bcb41080b86f278558be1932621ff26c8c8496fa453e715e6c1e2228061adc7a401b3e9f692c47, 0x2e92a435000cb4298660190174552d0fa2e8bba554a88721a8293f40d4001964a694a9544600000396405e5a084024d6c2a3e7a85964559ab094310af1f4018b622cd5c2e35d2835ecaec42d6d112000560e5a6c2f5bfaa1, 0x7459375127195f25d5d9740240480065a14c3307800b0854552d2ee1f45d21cc755e94f848800cb202d2688cdda230002f6c34962df588a88bd446000cb429878019cb202c4627d5581a91424dc35615165be5ed24aa1990, 0x2987ef47bbcc2fa149be5f1840f49a2c11c62f9dc2360f2dd86439729aeb872ae201f4d836b4c4ebb3b4b00ccb202f2d0428361bc7621714887587dfc112178780cc14c444351c85433868baf6118244699d15580900253b, 0x158ef072a7ca6da054d0bd3f6e1dd71640f20489e1562f864c9887f919936df06a15e8a1268f4ddb2a60f86f1d8048001c85433857b544a86bd175c390de00000c8c39525dd106a0000040c05b1062b14d27cd022f5c3964, 0x2f00304480000202f2cc4450616f0d65a4e0868448fa4b5a2a294493c822400001017966222830b786b2d468bbc43e7344911200000c0fc3472a87c52106000699d188c16c0000103196405e5a0da1082db4c01820f4b275, 0xde0a72145bb1022140021b0da9d42124143924c4897d73a24cdfacc1cb4d9bf891000418491fb17a24c001bf15886d0e39017cd6ddf8920001b421619a0e51550d36122000cfebedb023000001cb202f2d44450616c41889, 0x240032c80bcb421441ccb1a674541c4610a0000086d6989d7676960160306761acb21fe07e5a084024d6c2a3e7a868332c8ab356212bb77c3ea6021f8ea9c612ccd9dc23141b1c9522144881d7ca0aada19e39724c5d02c, 0x17a3b02c079126000368423d27a0728910019658d80b5b47ce1501908533e241171d20b1b6031a3ca6807a17208c3efe0890002bc7d0d3a10214001b04513340c000cb39680c012d541fc4480935ba85964424e003042978, 0x179656d1ad278027509f343fa8938877112246720938f4075f282a12b158760eb03a0005658412bbc0c6866590b4ed7e4412a00036a75cb487b2cb1b016b682168e542a7032d44b5eb2c3351e124254000171589f340a9a, 0x840076a646443c45c8b02cc2fbc1b613713024444a3291605cc1b861ca9f05eb76148b88e41fb70e7b6574a6d1e53656ca56620740034cd2d082720981271ea458c64655104c0009c9130748980001b5a6275d9da5b2d16c, 0x13400000e5a0da3c0b60891300036a19edb32c044800cb5964d693c013a84059f3d540487f19fbde2d06c12e5b40621c01d434b1a8f01d0000072c80b5b4c6f009f399a0632d16b10b03c9e42a35a0240c86d084d334b275, 0xcb4090e509800196405e5a2b28a141cd604872844800003aab2c80bcb41b4049ad8544f0f9ea103ac64062704344db4f94e9b271414959450a0c4c53b5b42684d8890ee2980e80032061e4589b00002f2d4a020f133130d3, 0x90697c630000037bc7b4bd15c101963be84a30c0065a0527144480b1824f8ba4d9ce20929e0c10002272c80bcb41b44c4d69b246cab1d1a9e3618c99e138640b609ba792807d2da564304000018fd2c0530d784c2700000b, 0x62e32867d1b4c141e4197d19e00035af3a0f5c13016c924f9e5821fc8a57aa68cf0000046331a9fc0a58cb17278558575549181ae88be74c032800001bde31b2d00b658efa5e97884a4f0ab44418c002f78c3cca676a551b, 0x18cc5d8cb1a19e37f3286b1c84f0ab0ca888d3073be72725a4630001589805b507026bd07380049098283c8305a3900051b15c98283c8305a37c000c6632c5c368cfcca67a8d8ae906980678009fc318061c56340a436b19, 0x6342db0d2b4658ef813426b3d2811935119400000def97a101963be84b098ce8ca00032a8d8ae1bec5c61a5f33b20c61800194bc97a31719400283a2f3702e6a059d4bd51196af6d00c6a151ee19400000cfe159a3950843, 0xfe33d963be1bf098168c30001fd960df1be00000bbed4309a214522bba8a1544899ecb46f80000232b5207f9fc501a65843b0376e531a081904bc2f657186a41261a3e3eb416d51e5094b70cf0000046ed1b15c3298b80a, 0x15dacaa7d3bccab1861a7c5342f743bc62c8d90e18c10002b27f0c6de063461e5a016cb06551b15d2f607ea162e0305b029c3510a6ac7518600000e5ad481fddf6a184b10a2917843e1dc06029194000008c31ba760656a4, 0x2ce02ce513e2e99c6818ca001aa844e59017968608c69ac59c120ca1820032d659016ee56353c2e8b6a3dd3b360934ab14e1940008d9568f4318006aa11396405e5a0da108148c115e6c126b399b3a809d0249be558b8993, 0x150e23b2d1c800000e590163055627dd542272d48c9ac4e8b3d4f1b0328579b078937e3eee9d7cb196d6b549a2cc678000021b58c99e62e0642149384c2cc96525059bc1b6665d1ca68078bb2037f2f63461660032d1e4, 0xcca39e3f8a684c35c9612b1fbbc29f043d1c9d5e3c4a04a3a400190137082500e7001964058c15589f75508919e46cab59d1cf364d813e8f633c006aacb202f2d13a2ce864d50caa9e2bcd83c41b137c726e95b4b18598e7, 0x33cc5ce2a7d085364d813e1d23c0b631c58d09a3fd431ae4b083adade122e70e4c3419947ee8ea893a53a8e900000405eaa03b969380899b24f8d86592ac1b40921a26c305560cf05353c6c31933cc5ce2d770854f2648fa, 0xa9e3618c99e62e716bba7d08446cab59d1d24e90c9aa1942bcd84df1c9132132da65a35c9612b167bc1630439c2f1f328fd04ba3aa244a4ea3a400001cb3674ab06d02402c0ee5a4e08689b0c1559aa8448cf05353c6c319, 0x47e378001ca8eb89a64907216b1a8f8f70003618be651b23e7476f0784400790001b0c658bbbc1ca9f3428bd01fa1f0b93778c4046cb762c97b0646b85f6e5c6c8000021b4096590160772d2704344d860aacd5422467829, 0x2c832db4c89094128004bd9c260c72d3639037800659016b680c0de44233c0001dd5404b2c80bcb49c10d136112305560cf05353c6c0e91e437a658c100002f2cada030c6e07e5a01837a730f743c0a684c7b95328050a1a, 0x99a3dc000121820309734cd2daa8058fe81e67c5a0d810b08036a75d9c0772ce5a08433f578ae237676f7a7d95237849be50942b07ceef196c72a22a1de06376e0e900002f2d5859d46a8658007789f14d0bd1d985c3ce5c, 0x1d2745560f8996b69a665a0493593893125da5a0799f16836042c202d61b53a81908405c498ac9c8ef072a7ca6ca6b42891c2e7210b8a488a4d187ca68a915afe32225b6207e8001fd9640591b5077bc7bada1f0000ad941, 0x1683609740f10b080749d15584c4120f891935a65806d44b698d8181fb0908151043c0740047aa3d22c811020001b421102a6c3b150acba884080065a20e1b4210f9ddf864dc945926408000010179640e8121820307f6aa, 0x918ce5419020000072c80bcb41b4211562f85c4c9c408412a6756a21bcc70748ac1f3bbea22a1de06376e0fd0001b4215361d8a8565d441d20006c0b49057bcb88c10000040965901796836eaa03a305a600cd2c9d47f19f, 0x5de0e5a6da170b9c8268f522a4561004340006d08404550d442083a4828e9001bbc7c90500147a721833903948200016802c6c61ecb45ac42ba825d964608094faab07e902924018864419085647e80000396405e5a, 0xcb41b42134c019a5b67275168360973a810a5af0f0fd49a46cd6a38919100036a24e32036c49743d160ba1934448858e2ac9483a5e390d15843882895a813315089128bbc1ea42631a4b1645a4b6c2044a800a3d390c190e, 0x533223e1f33604f86c4ea2324640000ccb2c6c05adacb542483d2ac4d2648c8000179681211122c000699d1c3eab308c41990330532daa774088d91100196405e5a1f45d16d48a3608a126b39a4a4340000103a04b2c80b, 0xcb410a649242ce7c892d765744900013a2ce7ca5b125000042b312400002c8cef019cc658be5a0842b009a603bab32649673554f682aba242001de0ac19c2d98b91900002c869192b28a24510d00045b2c80bcb54f10f167, 0x994a4092000cb396836d0543c59e64a90248c6e8554446449000563a4c46c920000dad63479e0cb41085da6b248a409312757276492cca17600000e59cb54f90f1671980a63259d18d51004b1b9d449c00010ace4980068f, 0x84b187510d19c4658bb1905985f7836c2684dc9087b582dd872a7c5342f407dec76e2d4fdb8b6aad18b068fcbe536fe14c0f3ae039b5813cb305d92420e6a8aa1d13600985d8003f7a3cf065a0da10a9692457276492cc9, 0xcb44589082924a41caa0263a245800116cb202c920d33a2ab2770045b54ec92800017968b40fa2e91ee3f8c71ce490006590179016fcea2420032c80bcb42bcd82282193b88b4fb21e5d16d11acfd3a88b00003202f2d06d, 0x95ea0d5d4402381dcbb12900002f2d47f04c41c938000179689f1592e928c9300015e43092800cb202f2d167432090d51e41946c30ace10121dc8b000cb202f2d10d22c59c121aa3c8328b424d5b57a27080921a000058ce, 0x1760000081d02596405e5a12a9c10d1361764347816c6384589292943c0a7206e9881679192833288923d89500002c929291f434e8f51f24f679191942520000080b24b9672d06d08449a4511924e33b781d15584c58bc41, 0x249b2d06d08445a3f0a62edb6c8b00024d96405e5a848473264fb898458006590161b4210c629c6b66b2903bb5369b2ba21a0032c80bcb4878660291767455613118c5388e0bb00002f2d47ba1c4f8ac974465bd66431c, 0xc2e4dcfddec268b05da0ff16a1e5d492d0003f98b8199152cc948acd902d9b4383058db009b5b1b72eef612b0003f93e6815342f46cb8b0f25909480017796405e5a1a67455613124d2be4510d38a31c8b2830e2ce486800, 0x2e8968a18001fcc658ba2d3baef14d68517a1ef0b9373f77b09a2c17683fc5a87975251400001cb202f2d06d9b3358ac80935a1de5989c14c5d8af4641ae50c000fe632c5f2c80b23655941c879b28b4eebbc535a145e87b, 0x849280839241a6ab21069f21a00005e5a27c564ba6ae25a0007f00c176c658b80b21a4ac9f17425ba28868001fcc5d8c80c21b96405e5a25a50c9e17c2e264c1412d0004b47f317632030868bbcb202f2d14328b21e4511c, 0xd08efddaea40d8db1f3beb1b726e470750ea0007f3170324a4566c816cda1c182c6d804dad8db9777b0948001fc0332c80bcb4434579b0450934929269b33ec8794584121cbe10d0003f8066590179685d90d3205b09689b, 0x2786c057cdf3c84e98cb170322b07c875cd6df1b43b46c05830368fcd85880d26d46e1ac569017cefacc1363bd81e83a106190d557dea40c338b78466668b34244180ea000561291fcc5c0cb646b62f953b832c4300fdb04, 0x240744a8fe0189c10d13621a4e8b3824354328d82280eb2ccba393a780480065a3544e87f3172521d5de27ca6ca685e8d9c2e1483ce5c1b8f9df596491f271b48760ea00000e590163f80665a0486a86524d25321cb8956, 0x1a6ab0988379144a657ca41ce31c3d000cb202c98aac3a234f2d22849a0dd9cc7e06e00005e5a0ec34c121260ec000059742b24fb2d53c1e0c71c99250ec8cb7a8760014f28fac60ec00005e5a2ce3305d92503a00005e5a, 0x9141e80000bcb43f80627003a1d83d07515e3e895e2613641c3a8001fc0300e8760f596405e5a12a93456cb32521d643925278558b88f098e1d40000bcb44e8c81259f643e100ad0004ae3d8e718e254000fe01996405e5a, 0x2596405e5a4e01d85d8ca3608a1268ad6732cf3c8db90e5c68dd2558c434003172335d7780e53aa36c000bbcb51ee450c724e39c65000017968578fa9158981310717600005e5a168360975a5750214b5e1e809160ba228, 0x5587bc81440db00183a80002596405e5a0ea1e8699d1558090868b41b04bad28c12d69362c48a2b21d4006590161e898aac1a61d40965a0189c00e87606f2286dca495e31c7390d0001d40965a0f40313810d03a1e800075, 0x20490d00c36802cea61ecb4ea2d2b4c4361b53a875cb2109561310f52901ceba836019d1093cf135d6d31b9ca394f490d001096578cc0f400000812cb202f2d0754340307f0b41b04bad2ba810a5af0f4582b28a141c84, 0x88f4505790d0000072ce5a75050c0494525655805c257dc4b4a3000003969d46590160190fc80199095f719328a00000e5a75196405839d75230958060f5200c98cc7dc50c00001cb52332c80b8803c0664c72d0b6895800, 0x2960032d1484e0514061480011f32d3a8016520929469140301487629000005e1ecb4ea32c8cc14d2028a0af45093401487012558959480001d4096590179690d00c368752d2ba8c3c434a180928a4aecea8328d3ec660a6, 0x3e030da1d4cde1e92680625b2282e000cb39693801f0b846c8e01f0004343a812cb452cda3176320324b27003a3969b0bd0ec6d8ea9fb950eb86384379307c360bb29600005e5a2907500627003a1da450af15b07e1590f, 0x2b7abe9f8090b800009136d2cd300900002596405e5a0b850755317632030a127043407472d360ec7543ad4f450a0ce554c25602409000cb202f2d0d33a2ab01254c5060119c875000004096590179683a90d296ab098824, 0xc1d7bc0497a00002c6765949b8680c0d85b541a708092ec00005e5a432260579b045186a2392e296000a095b01703f2d10d2ce2611461aa9e36086800016338ad941cb396a648f08844946c2215b41727091b01341886800, 0xaa0ba8448000023811de5901796821141cca67cadc0f21a0190fea22965da87c7543d2151c17aa9509a4981502c001c8b7817460604e8f02d220de81570e0540065933e504ad80b47799607c85471280670e01b088442ada, 0x181b5a618b02c02c448fe16836207c8411200000812477a647013926c03036b4c31605b2c80bcb41fc310f01982981125a2e872a3fd0f3102248d9ad8882240065a0165d23f9908ea3ea0ea3bcb21b6816ed013214448a2, 0xcb202c579b07888a1268ba89671ca597f5ed406d056488e5fc006590173928dada2fe000380a3438deca5800017965269b01fc306720095b53845d00026c030090e02728ef4c80b113868bb0fe1120000923bd323809c936, 0xdeaa0cc00000024d8062f61fc0491de991c04e436b4c31605844a2cb7c5fec259983ade11a659017968f993ec3d1241386a394aece394b50714a80d431984487d475c8228aa82ea1440009b00c0243809ca3bd336660ea34, 0x2366b62482738e52c354ff2e82880000126c0317b0fe0248ef4c8e02721b5a618b02c225165be2ff6672c80b30052e24c4b8543ea72980000bd87f41d46996405e5ac103e8ba2da89672a4259f65871d5d8cc0134063a92b, 0x2fe2881380935b0a8f99ef21c0c47d174cc009c000a20248ef4c8e02724d80606d69862c0b0894596f8bfe590173856d02744209c000010248ef4c8e02724d80606d69862c0b0894596f8bfd9983a8d32c80bcb43f851180, 0x179680b027368752d2ba8c3c22457a281443f89716b8b009c0000bc3d969d4659286514a30092573eecec47144000da00b3a987b2d4842e8969789461fc22400012477a647013926c03036b4c31605b2c80bcb4225165be, 0x470bda57d0157609c00659016b698de0830c0032c80bcb46b61532cc2a604006590163fa722dabdf384d69800000072c80bcb4504da1d4b4bae81ce1574440a57ed80f4330974582fe0003693669862c060121c04e51de99, 0x256650d14b018604bf9803140000080bcb40932c9315587446982702438225c1b2fe5098c98100004accc1d4683811de590179689b699272030138d33a2ab0988242fe6026ac4b198298e394b06e010c0eb130ccb270ba2, 0x24a643804203ea874a9813245fcc01920000df2c80b262ab0698270243832d06d6320333fa700ec39e454b033c6480000bcb40932c93155809c0947ac808e34c6e9948aed8b80cd5a07c0f80001796812659262ab0e88d3, 0x11107213e034e590620c655062200000bcb40932c931558744698270241c0c501f5be61b4a8373020a40617f30007c0018a01796812659262ab0e88d30241c00f992d2a0a4c080c2fe6000f80001796812659262ab0e88d3, 0x1292b554c2f25711d88a000004090e0b3207cd280bcb40932c9313a234c13a9983ade349a34cc81c1c8a3b1b03f85a12e38c5ad4f9c5086721a63c773038ac221537a7ac073956bada73135b2959af440bf2c79f20f08a, 0x4e0491d8888379944514133e56e6ac0f9f7080440000020491de590164c4138888379947059903e6972d024632030a11c52433547808a0000487059903e6972c80b262ab013e5a110c5d8c80cd5a9c00e9c55be31845088, 0x8f4b7c63640470e8b74a1e114c5d8c80c17e9c03b01f0002849b6114e15dc878bf8c84549086d17e0032aa74242002324262bc6794cc2b95e3688a80022e2fc210bf0019488a8bf00094d5d88a00000405e5a049964988d3, 0x47002de2232b3c5d0ca31b63940c1480c97abd85f8007729f774bc48f73fcba08a00007c13812b33075bc234cb202ce394b7729f774bc43673fcba08800000413812b33075bc2341c196405e5a1a6ab09882403e694441c7, 0x62e0313801d38ba620dcb3d5a5700000133f06e450b429400013e5901607c45088cb5281e210717e5287d4203211fc1480c4c267e450bf00007c13e590162285fe5a20ef100923bc4c0a406261a3d22b3294a00196883e59, 0x97b21cb895c00002f329412b72f6230cf314000059b015e2200f8270243811de59cb4c5d8c80c4e00748d0ad2f39974c1425b5390c080083f2cf569790000072ca7d0122fc1380b03e22844012cb522cbf17c3214256d14a, 0x2fc0f80bcb45709f1740ec030c551f638bd85c2f12b80000080bcb29345795c3265649f00911007c1381247662a0dc8716862800027cb49c00e8760ec0000488803e09c0923bcb202cae0af3608a12698131507c7f0b4, 0x97afbf7666532400005a283602bc4401f04e04acca9947796b5f420ac8cb4974fba86fbf5399200196405e5a27c564ba1933142bd26b39d439be51806d451f90f0cca871558ddef3140000597427d96a8fb1c5ec2e17898a, 0x6280607604f9693801d632c5cae0bf024a642165901607c452a11101b64589b2fc5f28fcb01f4678bc8bf0005705f88803e09f2c98a32522cbe14a3140000f8bf2b8628095995328ef2c80bcb42bcd824d324b6af7b2c, 0x2f52a51c449dcaa8404b1ba0e058000bf434030090e0b3269444027476573329412b65d8ae0000168a0d80afcb507c5d0d81fc2d0975a57505ae2c15c00009f2c80bcb4570c500c4e00743b0bf15e6c11418115ace43b8bf, 0x2c2240b000112504448002b82fd0d00c024382cc9a511007c13e5902c4346c0b49080580000189306c9e10d0000072d01f2b87285fa1a01810809599482380d288804ea651de590161b73299f2b605886d0f2fb1d50f485, 0x3605a47c11000000e5901664cba15927d96a0d8d81fc2d09716b10a8854fb3949b2480f80004e04acc8e04779640581f1102fd0d1a50180589f174326572726651fc4340b00000250578c1b1fc570000bf4340300f95c, 0x108210005a4b6c2045f8000248ec0593e2b25d00fe651ee07c0000b27c564ba6becb264c13812b330751a01f38e52c5fabb8fa8e130c8703e000138124690740f9c7b3252c4400b27c564ba6becb264ca44a44c29f63e8bf, 0xda1087b818170a0cd99ca4b48868416c638b1a31eb1a94aeda621f8ea024d6ca90c16714e0844822fe4986533d1bc42000cb202c368424763814cd9934aa8520ee5a0eb2c5f8007cc2fc293d5920e60711bd3d6da646c89]
private def sub_c_0_7 : List Nat := [0x1066cc6c12e10b080420000160491de6519c56ccf81f02c3832c8841f4b685f85c236a0e834460129f4976e7108000ad99f5763634de1a9412145f80000202c0923bcca338ad99f03e05813d996f0a651a0e00e0e472ce5a, 0x2966cc1124d07c0880008403e09c0907001796a5469517e3f85a12e21a5ac42e1e908ea3262288b02fc000fe1684b842c2021a00000e5901707e0da890fe8b05f80003e09c095996f08ef2c80bcb5994cf95b19c210f99b0, 0x19640593155809c0959983a8d0e394b8491e85f8000179681212e9f73544200000205813812cb202f2d01f1082fd5d8d8045a6a0fc1b15e3e89e1ca4b5148110000022fc6c08403e09c095996f196405e5a2f86420dc25, 0xcb2ab0e88d3236010664d51823e0a4000b330751a1c72971f486800002088426590164c5561d11a609c0959983a8d05fe4cb8667e23a28506434e394b8f5228d6e4d17e003265991c1130a51a521a000058d304e2fe100bf, 0x1b03fa520f702a0000081204e02c110bf2b2988e8974d7c34c4265a04849b51447b404342106d1c00593834c20b96615131c9a0560deb102a0000080bcb4090e88e0cb21086c0fe06a5ad8e50a02bbba2981500002f2d024, 0x72d015282750da3a801787ad28270241c32c8d35584c75d4a4205a560d8fe25c5ad4fc58db0088000270256654c8e0cb202f2d04204434ce8aac262090420bf2b25d093262673afb51447b40434a40155431f4d2c4b, 0x40a80c4341d80b0eacb49c013e5901607e0fc1b15e4f0ab1ca25607c000150188683b027cb49c00eb17025665bc00bd5a2da59a899082b40f8000179680ada52826d0ea61e7500880f8895128a0510fe25c5ae2c015, 0x2c3a80582215a6c08d44b044000008156320487001f2848ef3280c4341d80b0eacb4b1813a7003b964059ca249398aa4493e62b40000102ac64090e003e5091de650188683b0161d5969636590162bc7d4e6171124f9822, 0x3a0dc73931558c658b812b32de11d86d085ab45b12c95e4573296b0440000b65a02a031630274349c00eb1962e04accb781c08ef2c80b03f994a1022d5a2dab95045b46a8aa4ea3e607c000156320487001f2840310d076, 0x196405e5a3a20933a4555b43c29d81500196405e5a0248ec7002702c0558c80c4e08680eac61d41d80f8d33a2ab0121115074ed6d02283f994a14ee0240000080bcb205b2d015018b193801f048445418ea43409c3b0d3, 0x107524ade95019124e281f00004b2c80bcb407404aac257ac50c8980186c08d6dd03a0032c80bcb40540e9f33604ace501d000056cca991c08ef2c80bcb41b4210161e1155f7b6a0180740065901796a9dadaa782e114016, 0x8ea6c11436a8ab0b856800cb202f2d1d10493573a0f05b53a83b000cb202f2d01d2365580fea1044298138043a207400659017968780a66585a16d0270000072c80b8ab148f982200000405e5950767438012cb40253eaac, 0x179680e8af1f434ce56264b51d483c52884098f995b21c2e0062c603a000096590179680eea215a0255601fd631d4062282342ff0481d00002804449244476310bf0019680ea1f00d664706590161b4210710efac406076, 0x43f2c0389a8a8a07c000e003a504a131903a0032c80bcb40749f1592e864c7b80c03e2b469824ce80740000c0165d0ac93e0259685c31c58c99eafa3215a0000965901796857a4dce9ab10c9e401207f6e81f00000470659, 0x1607e07e1a1319672d05b1071d4f9cd921a0000081dd5404b2c80b0da5058bb19018508cf0e5a6c7540f8bf8c1824508c71d44e04501f00004b2c80bcb4a0ea154fa903e80321f38b8905f80002596405e5a5584c43a806, 0xcb434ce8aac0493543b6741e0298d6adaa0407400001cb202f2d01dd5407e07e1a13043541c44244024f980c24834e6a8151083c01a8150000063ad0f8c649000001cb21fc09460889824508c70126b49c47a2440000eeaa, 0x451a8a238840000072d1aa27596405c25c1a64c578fac4c1d80000103a0572c80bcb407c1145215e3e89e1f3171094b601f00196405e5a1e02980b4ea5b540e771b003e0032d0a61e1964058093e61dc0b00602c0032c80b, 0x5b496a771b003e000784ea65802486800cb429a7d812cb202c9d219d432484227d19c3eaa480c8c431c0f80003a0572c80bcb407c9d2193541d8780161083e8ba2da8fe6c126cdf1960300b000cb43c27d80b4b45a0579b0, 0x3b96405e5ac1a018b61262d04948388901842c4d81f000004096590179687d174c1a01892889019398c3e0983e0740000102b96405e5a03a0588d956b3aa0c0fc250ec1780316c0447ce640fa02c0032c80bcb43c00f90d, 0x2e8b685d80c19c750b581d0013ec87e9d83e2ec0065a14c3c005a5a1085a057a28b4b0b80601f0000040b015cb202f2d07603a07c578890182ee1293c2ac5f0b89930500740000bcb4018b618725a5a05d90b17600000876, 0x24d1053b283018470c3c1fd3e0540000103a0df2c80b262ab00b015cb43c05301fa546d18bb19019258878e5a6d06cea98795e0580065a1e19640581d55834c0b0152e8b685dd6f0187500f80002c0572c80bcb40740f8fa, 0x142490006590165f0c9ca924400000e590160760d97c3264c65481f00004b2c8a11d55ea5881d00000409659cb461c9c425c8a0589e0160004d704e1faa90f07a8160000072c80bcb40540e8d33a2ab09882402d8340316c, 0x19859f2c80b045148578fa3e62e056b1c58d39b718ad0000040a80c03f96814b1962e330b3812cb202c04aac8a4508700e5a6daa8ead48a72a0c7546024800000e5a0523310f6590160580faac2450960d80624807c00577, 0x28c49000015025968060292482b70481d2702b40000102a0300fb19cb4330b3812cb202c568d39aa508706aa8c1185418ad0000040a80c03f96814b1962e04b2c80b15a508700e5a6daa8eac60a90a0c568000020332d015, 0x19859f2c80b04514a6a8af1f47cc5c1480019698e659636490058ad19c054b3946236a1692cc943e51800001cb4c732cb1b24802c568ce02a330b3c63a7e87cea5e428c0000080b15a33b2d01519859f2c809559148a09d4, 0x8a42bc7d1f31705b21299f2b72a60792200049056e5a02a330b3e590164c66a9413a9290bb00024802c568cecb405466167cb2cb58db1c28c56ca41d42a8a170f0392380d4ae00024802c568ce282750a19540000072d015, 0x2ec000920adcb40546616743c04b2c80b2eca169bcd5b3aa0ea497600000456e5a02a330b3812cb202d2691b35b4de292ac1125d80000115b9680a8cccb3677515be8c65500000115b9680a8cc2ce87b2c80b2ec488aa022, 0xcb21b4bf31b28daa8c0d402bc8c283c864705180065908446cab50790e904c080031a3b4bc800d325e51de8e1f3bc1e10ed2ec00091176d325e51de8e1f3bc1e10ed244000706991d85e400154cb40550f012cb25da9d31b, 0x5342f4078ec5421e4fdace596ed0b25a170ec3ca35fca889a8af50a47141e41971188000bb12218ed30aa124cb40550f6590da108560f920a310bcef0214a84a35442bc8c285238a0f20cb88c4000490058ad19d9680aa1e, 0x188550920adcb40546616702596405ada2e357d419042839be1291c00c310000010162b4670c42a804aafa28a3c48b2d01519859f2cc52dca7ccc1904a6c4100012218ed30aa124cb40550f6590da108bb0c41c09f29b681, 0x10a0e62060d00c054000012b831056e5a02a330b3812cb202c114522903e89e6012d91821295b188000920adcb405466167016310912850444107d0c400000456e5a02a330b3a1ecb202c8d9ad471abdd160bc1a48800001, 0x2684dd97c576edae1482ccac64880023b1c04120d939d33394820000e1a574d56d208000aca2890b82cc842b188000008152f1964059d4369ae8a183988034c0360d15a00000e590179680a9671982b467124188504ea6ba, 0x23e4880034c0da108bb487952dd550a81248000008152f196456c522790940300b0443ea6ae5a2d8bd85792dcea7cf570c420e5a00fb4c9410a8c81040c5804d68120da10a0dd2b272621de0e54f94db40e8517b85ce437f, 0x2485da43943248001baa7cd02a685e8ec0b01e4a1800a74dfc648e523e4900000102a5e32c8ad8a44f2128060160887d4d5cb45b17b0af25b9d4f9eae18841cb401f6990a8c81040c48b2df1ad02448b78924a74dfc648e5, 0xd5d6f916675188412501072d007da612224906e958f53102470ca8d5216d00f8009419658d80b5b45c47ae5a08506cc3b4cd2d4ac9cbbc1ca9f29b68517b85ce41373f64d2b6b7607ba656609ed705487a800698bd8bc6f1, 0x450088ea1b4144088002283602bf0d5be88f59200e5a5d2aa93f0220000040a978cb202c0f80955914844da53a86d057a2814407c0000102abd8bc012cb202f2d06d15a08a294d515e3e8d6c2a2787ce1286200c640b612d, 0x908aee42a32470cb004cc72aca0e3154914521c56a3483a71c5100000204805e5a198298421748fe64242a32a933ec7d462cb2b691c32c012225a62f6de850e074c61cadc4568008c45d8434c6144000059741f40557b178, 0x3063969b1c81ea0011a41d38e2ec0064c2b28a0528ad0019680f8a61983c00a978cb202c420fa2e8b685d8221131fe3a990144985164859f89f541d3b1440032d00b198298421748fe6423ab4ccb2b687d0f09f6bd8bc012, 0x610e496a9a01e3b22e8ee0f2bb0343f528c002d059e0da108561054af42896800a6dbc05618d1da4900065a9f604a3154917643da60f0cb210848e142094db780ac31a4497a2ebb6c488000c96e23948f9040002eca1cc3, 0x1442b4095a002abdacf60bb4b93052e1ab7d18aa48bb21ed332cd435b48b126c2a14c5e02112b744516490f524530c92043542324a30f5000518bb14600185c160196d84d09200bb4b869161b0b400557b59ec165e1f3852, 0x26e4d052da55ec5e072a9a17ab05bb1fb4d9a3e9221425695db21ba87260a75af420c514000bd3f7a3c72ae2c2e0b00cb6c26e4d1bb29a4f9bc150b8775c5932f94d0de530614c24624ac0017628721c91000cb407e7d80b, 0x42b094500028ad00120162b6d2e4c14b86adf5490859680fcfb02abdacf60b8c42ef782a12f196526a2c21e3d4ab12269950d6d42a1e01b41f18b90c5148511f0268c03783e001682cf64c177bc150c86c2e0b00cb6c, 0xc2fbc1b62a12684dc1f12b2bd510bee8e1ca9f14d0bd6ec1bc2c6b807c002d00120162b6d2e4c14b86adf54917785c160196d84dc9a042de0a872c8155ed50d6d59ec170a8bc4864822b0958bd582dd8fda6cd1e5150a12b, 0x49b86adf5438c55256d0bb07cef0890ac31a1be932eb5e96d81f000158108dca579d76d97a06f000054bc0a2b4193005e5914a936d2e1a4599680fcfb15a0497b59ec176fa3110fa922ec7a956244066a1ada8541b42102c, 0xbbf1d8cd87c7e6080006500f81f0005709d67647a8001f3a39e16f01da288003bc2f22b03780002abd8058a2b3d682d2e0b15a0f8ba5dea876f81f00001628856da002abdacf60bb4b9661564ccb407c530f09f6048210a5, 0xb7c048acc6202abd8ba55f0df6781b81124d0b9a617826201a57976c996807806d0844145111f0c03d4104b0a885781000000204c8f8ac05802c699262b39649886d084a842aab55747663edb686860d208667f701418020, 0x1987472caac0090aa225be0251880aaf62e957cbb64dc99678bc0190de0b30bb6c2684dc1027c5342f4762c10f2181360582c8f9e47855040001b4be892225c2a8000039680fcfbb4a2986600b07c74469e5955801215444, 0xab0f20d9390aa002ccb7817628e9d48b2ec15400001b4b9680f8a619802c1f1d11a796556004855112df64cb4167a7d8155ec048ac9748c557cbb0206f16645d8a38fa0800000103e02cace5a07c34c9342e6993eed28a6, 0xa9b175468f500004b2c80b0da108bb18ba7425d508c9d0b5370b93451aa422e897001a39dd31b273a5b4c949c2a906d0486a74a844b80000201a22012cb41b61e41b30e4e5a63bcd0a2470b9349aea354845d0f8000008e0, 0x2abd8bc0120da10acf5a0c990aad2e4d8896f81049700ce896d4c80aa1f08781169825e450f515828d2092ba9b218af020000a855aca4872ae895800698048368427789f340a9ad0a2f70b9340b0d903c8ec13d4e9503af, 0x32001aa6a832360ce9e0fa2e8b680150236041e428020001f37802c0322b1c30e54f82f42c0791d94ea631c812e001de0a31581f0000015ec5e32c80b95e1defe8550000072d01f14c3300583e3a234f2caac0080dc988f0, 0xeaa3548033158e1872a7c17b174e40582fe1e4760020001b41a15e0f9bc01601208490682bf30670e947370353319659051d80cc006500ac0cc000010259672d06d08425d20d1190c6b4af64d00525c01000cb202c9d16c, 0xd456fa9dd4da98b68af0345769be4328d482280563d28bc0cc01000c9e0d8198000039680f8cc07c0de4587cc2e0b00cb6c2681080a97801634f2caac263bc09590f698080531d10083c27daf60db11c012bb0f52900354d, 0x80dc780155ec5e036842d456fa9dd4c5b5854ea26fa3e4e62227cd02a685e8540ee162a69880f2a36778330000641065a03e2986600b07c74469e595580101b9311e13ec0aaf62f01b42148b0f80b30bef06d84ac9a002, 0x698080530cc0160f8e88d3cb2ab0020372623c27d8155ec5e00906d2ec0ce23cc61224e472a7ca6da054d0bd3914ea9babb5b41eaa2d1f00c62116058d741e66bcef51a0cc000016980832d01f14c3300583e3a234f2caac, 0xa755374ca8d9de0cc0000b07c34c0ae5a03e330536595584c41b9d10080802a80624c6417b17802410887b4c0048c91c261de32095d83390e1f04b92b483444010002ed31a9d139390394198000040cc010000039680f90f, 0x8400a3041bd53131161871ca7a5a6188067aea6ba9051b6d0010000020572d01f19829b2c80b07cab0988373a234c020200aa5e00141b30ed30c44fb00c498c86a9a6d130729c8025182df2f61e14ed6d26f0da1095d854, 0xaa018c8126a760091d8e0532de20eea922e3248910f69961320d4e0caf3c359da0a40ce523d0316008006501280cc000010160f8698155ec7441065acb207c662ac14c0107813106e1540353b5b49bc931909f65e00906d, 0x43c0a6a482000004805e5a2ce090f26090082609f1592e8e4ce801f000048058afc3801000015017968bc0022ce864121aa0ec210ba0221300080000102a5e32c80bcb41b42101f9f63c0660a607c34ce8aac2620dc02020, 0x18e4e23ec7a4fa0880000b2e85640100c03e0481160914231c75138d1489011000003964059932b2008060150240809c1c534f06f32a3bd55186300d3b3a31aa4a7d044000059742b24f80f812cb53121eac61a7320e86a2, 0x880100ccb202cd824d0660108d1c534eab09894e06600005e5949a0880100c025824508c71d44689c69e5580cc000010040300fb1902a04b2c80bcb44f8ac974327af8110af7889349300685d09752b78d55187048a1, 0x4096590160253eaac87967541d490aa000008360040300a812cb202f2d0d33a24c61ea838791833f4fb07c05a0d8540019975523b07c000008330440080601502596405ce6270714d3aac26306c636658c08ef55036, 0xcb50f6690fad4d8990f08400004b2c80bb3aa0ea4da0ac90fc3b0000020d819822004030096590160f004aac8791ef2283c0000d819822004030090568f64d722d370780f000001025964058d33a24c61e94e5066b61e056, 0x8ea0d80a812cb30f23000935a4f01f02702d06c0b0000020d82a8020180f1c265a2160880fb1902596405876879182151f310857dc0ea3cfc252504fbd8a310706aa0780030899030f2a44a00006c0cc1100201807c0900b, 0xc02b574411f405400012cb202c0100c0440cc0ae0918f3989c2ac03a008000010660080601502596405e5a06c1501e02902c55acea83c8a09e0dac607c742308fa02a00324ca0a5609c000010441532d0330040301e029, 0x1ba7622403c0000040500800cc689d4403e60248e16c044b6819a8c8c95346e83600001b5703300140a9da1f0440000093c2ad1000b0000020298d13a00c494b6008b3aa0c0a9d13e67f8e7c532074d18dceb02a0018d13a, 0x4040066344e80b16c014472200098547cc1b21e0a834d5a4412c2b094631b05a512910360000040500800cc689d4403e70a89299090b28119054519aba2c0fa0a800000c408540248e0168c80f081961554c6c2a000, 0x104e8b60151982984211bb3aa0c2a2da5d30de93015000c680a8a61985b00300a0100d96d0542d0ab032084000c68b60060140ce9e1d10a8000b613a00ce8a9d80906c00000b1a2740180500802b1001b1f32b25d357015, 0x1ea0006e9d88a73ac780c400000629c262882800000a010b684a2e92e80544bc7f1300012b24da4c25c00015014021561315683444a0000a8029748085b43e98d33943ea0d465631080018d00a0107ccd81cf0a80018d00a, 0x19859c82ea786f498d6a38d96280e70c4d9e43cbf054000760a248621e0000080202a020050fa6342104c0ccc1a5d0b3854633b14706aa43cba56d28351918f51437a4c6b51c6cb1403107aecf2fc414000dd20721a66144, 0xd44518000156340280412b0126b4f9877d4341d0f22fa89a9ca280002ac680510524c2e52b0a00487289580002a022014932ba498000156340208da3830b4293ea1e9619e882800002008052e9010b680ab1a0a82104c21e, 0x7c8ec70234533664a11483c84e64834c952e61c68e2b08f78de8690d13d0aa2c85ba57000641b7655000001893a634d1480000040ab1a0105146e9d884c574a30c4998866ceccf28a0018d00a010024d6c2a3e7a8667c41, 0x5b4ba47831c28a4c49e0c43946c0ab1d81bb114aea1930a055171e63e334938273699658832714eac5431dc7b42f31f631411f6632fbe26d226447800c9e2644c800014020ba31a262729269b02f84f07d0541e8b698ceaa, 0x2624f0621ca36086623d642ac7606ec452ba5f07a015632c5c3f9421c0ef072d36d0275447c325432a6a409911e0009b69669826400001632028ba0fa6341507a1421cac5c703bcc2fa149a1376ec83c07872d1e2f404002, 0x6341507831c28a4c4be1562783d0621ca49a23f51463d54571bc599ac89f4bd88f00000405174634020010fa5b4ba42a0f06385149893c188728d821988f590ae46811e23c000010145d18d0080043e96d2e90a83c18e145, 0x2c05910210871746447800638b1a7327098c6040000a5d20216d0156349f50f1d2d825f40000111e020050021f45d16d2e96341507831c28a4c49e0f4633aa8701428a4728ae1b0d809f4ae000002020050021f45d16d2e9, 0x3947613ec40a89a88a28000145d07d31a0a83d18e0f0004ba4042da02ac658b945278558be13130a23cae07f8d050b510e07783953e536d02a6b428bd03385d711d52684ddbb20f2fb42aa259e789bd7609816982394b14f, 0x2574293ea1e96141f3d11b0a800000b1a354028040dd3b0312f680932c4ac000016341518e0f0004029748085b45d047a83518514958dd3b0ad2320add4533c478002575000492b0000040528c010a0d1431a2784c6661d2, 0x4fa87a5815d28953667d9d2560000531a14c6a90f925bd241c0412ba15af54b92b0000218d0a635487c0b5e902a9f50f4b0a0f9e88d92b0000041690384c23c0000202ac68050081f4b69748541e0c70479aa20e87ef4816, 0x2ce61c0031a2ba510ae6a22fa3c369cca2fa00000b1a2ba510ae6a20116770cc642fbb3cb3a7da9a5f40015d2898640ab1a0117a68527d43c1c6a697d00151267da02b80000ab1a0106a883a1f14d7a40b08f256c6e855a0, 0x2e25f41688f19920658256558968c3800010c6cb88156345f4c3ea2325510ae21e7185f4000086365f4b88156348bf60c9343c8e2851920000558d18719862b609870003c06653e31400000815634022130b99272048d91c, 0x58d00a0100087a19600c4e8ce3a28809696d1960000198d00a0106c11424dd5c6256d19c0010ae598cc32c000a149692e654000012060b760c81718958c913c2ad114c900005a23e5825a5586480012b02ac6805008, 0x1327b6304c32ec648000016352300531962e008cb0af1f44a1448a590a72b1325a9408ca204538a4d44031b892c381de0e54f94db40a9ad0a03c5ee1736c825c593426e1ca4e9646eda3c2214c36f97df53d7cc68b841082, 0x1286700031a014020d83c449a95b606bd4fa65800001004150c392b02ac6805008632c5c169033248786616711e4f0ab17c3264c629c5237043de265e32a381de0e5a6da0742e173aa8249a1371050c9bb6aa53883e54d96, 0x1c06480105430e4ac0a80a0110989e17c262616298820512175534c4706869331c34200000802634878dc10fb3c028ff0cc0a80558bbbc1cb4db40b7f4130c94e4a93425da301a10015b654e99d2c8ecd08006343c06625a, 0x42a31a01402004aac39496a291a80000082a12b30e648cb015632c5cca9a1342000c90020a861c95815014020d0ec18ff501561a10000040105430ec68661673425133d4530126840000163459c6621e62f4d8729d5, 0x2f864c9881690da891c526638516a19450004acc399602ac68050089266b54b905350000008020a861c9599232c6700a80a010684c999a84c68400001004150959873246580ab1a010684d454045fb06838cc2ce6b6291a1, 0x26a85344302c576131a10001518d0080044acc399234246cab59d24c8bcdc15c65ac73406d39d70a8c90006354989331c24c000c90020a861cd08b928a574a267a998024d080030e4accb19c02ac6805008902878b39a8, 0x14d7b4c653c3180018e097a4ca5cdb00015758e9321f36a000559ad88a2ac000013b03740ab1a01402117a563386a622c64855a881e4cf65a6cc000015687606e956b3aa0e1325ea866699697e078294d480043e684d4000, 0x2d02bcd83c449a3d1c9cced540f9a623b0e03811a29983a50b6d5508ca5eeb21483064e6484a973038821bde37afa0404f405f02c17800b32de07000a0046495a008c1c5ed3e97b0003c12d09736a0018e1b55186d8d521f, 0xd446d4d0c4599f0a8bd80000257546426a8664ed021e99d1fcd81a100000401008014c682a1921ba7615a1b3318054d09b58c80bcbd8000020080528c2ba0218d015324374ec1a15681518cc6384c4f0be19302c59d0c9ca, 0x141515a1b32791152699c52e0bcda80005a23e49a5a49a6cc0011b2ad24cc60000040218d015324374ec1a8014ad02a1b32f76754198c2f6000db1b5a866852f18c000004010543246cc052b43b03740ab1a010630bda1f, 0x1402117a5633823cd493c88a624000010046486e85402a0280402f45e958ce4643520bc000010045ec16808634054c90dd3b06a0052b40a8630d993c88a6d4c48f06380bc17800002008c91d81ba0200ab1a3505ec1698c, 0x476008051923b0374040156346a0bd82d0a8624c62b43664f222a8c05fa88c99a19f6968579b0587682a1a191983c126d026339d1edaf75e6122ac5d51006a40000188a6a0d0c5365a864e50af360c30d08000027606e815, 0xc83718da8000023e456002014648ec0dd0100558d1a82f60b42a189318ad0d993c88aa3017ea23266867da5a15e6c161da0a86934660f02f8c658ba3b468a67070820a4ae9e89a941725afcd2571abcd7c5f435200000a99, 0x379055cae8fc0e6d800001004028c91d81ba0200ab1a3505ec168543126315a1b32791154602fd4464cd0a5a15f0b9a617c9f66c161da035223b4e0aca876110cb1962f86b3a29036a0b378013542be21d9b5000634892f4, 0x2f864c9e02fd446867da5a15e6c161da01046a4db4455190b9a608ed383e45658449a3307831962e82e4b5f94194977812431a4497a06cc837d1e8af34eb9b2b9cc30e50260aba101c240eb1c9b10208000ac730d7c8fa33, 0x88aa30d0cfb4b42bcd842e586d32d0219a86208703bc1cb4db4080f0ba23950872876419062f8ce80bc000e077985f42937d02174c105d000c64da942104208000010100080ab1a324374ec1a82f60b42a1893180295a1b3, 0x1ba760d402f2e22098dc2584daa8cd15dc355a30c97b000968480af120000780cc9f6968b41b0451a8961d43b402400008f3669692b08200000401008634054c90dd3b06a0052b40a8c5cbd82d05fa88c498c3664f0be193, 0x100bcb8b1a0a87615a1a86362421319a84a2098b8e01cb4d8bdeaa3aa60a6d2692f60000080202a6486e80805e5c40531a0a87615a1a86362421315d1042bd141468d02835121999e608000010040200531a02a150c92b4, 0x2150179413a909640492198937681460000bd161b4c3415000001004c640400a6340542a1921ba7615a1a805e5c58d882121098cd15d2f6608579b045051b62c454336766782f00189934a1e30400000802014054c90dd, 0x2c86a40066f2f61000119f2b6674bc6af30586a0783ab3aa0d5dab831216e419fe90ba025019200056c7bc461f4624005a5855930ad978d5f86a07a8314a16cc1000003a85964522f60002a02f28d868adc922ca934a3000, 0x8b92915017b00000737c522f7728c94252763805ea9ad029f072e11699613208403525b57b5853581e5c396435200000e6f2f772b08b4cb099042045284a6a49d8e03520000080284a5b49ded51ca9f340a9a17a6b03cb87, 0x1bf18c20283c031a07d1b30000073780233a6a6130dd17320cd48000025e0ad80677d18c202833e6624d48000039bc0117b8a5846e54fd6996132099284a6209dc1b1c0ef072d36d0b85cf3134352278764e11ec374ec2b8, 0x5094daea10c49493c2b836a00000e6f2f68ee128063670a801611b941001d34c3107cc672bb5716120dc872c39043e13bde0394761e6399390730fa5d31a283dbe4fc6e34054465a6d400001004bd9790f61ba7615c278, 0xda0de2cced61525ecbd800080c6b2d47e3264c5fd4b35705ec00001cde008bd9a984a6d4031b7571209160628857281d13b3663803100000c3d8b093ac237282034c3104ec670e04f9a054d0bd90e1603c9b70000051de6f, 0x366000188e5a6c720188000026a45d802cb202d5601d0183fb2d0d81685ada60910484c4e88421586d8e46f022e63629deddb90a8f7e6f5b40c4ad8180620005d9240de7207291f3520006393803a074005cac22d32c2641, 0x87f0d8cb202cba2da9517bc2e11b36a0032c80bad55b16d03100000401012cb202f2d1d15584c41201d0183607f0b42d60c4d9976ad54e56d31b2b76faaf8391827bcac91c91801c030070000086c01294856c7c545, 0x1680c69c9742b76fa42549450074006590166d4060a11d4228db80000402c6c0312e92a25499f36a000010b41fc3600900b442461142f199b526df03100001c01659016074060d81fc2d01897636a8848c22849a3dc6081d, 0x3a31c5d9a9698030488d81fc2d0189b6391bc08b9b70126b6151f3a0d0116d007000004010fecb43605a16bcb202e299673547e68a1412b6934678de36e00072d363900c40000700404b2c80b03a9f4db9382ec0306c0fe, 0x81e5d89206f3604606594390a10c1616c7caf98a784a0d204c6580028256e629a90000085a0fe1b1964058c1a0c504adada4420604880000404803e090182d07f0d8cb202d2691b35a885e297490807400002cb202c21007, 0xd932d2a229259e45d31c3265d89206f1faa854e02c2bd0b24312d4ae9f14d0bd1d8e1c3c964174000010b41fc36005a219085d067800cb204803e0901807448a7d0122ec058021683f86c085cb4504cf95b353aac678ae, 0x3df2322024d47001b5103592fb6257a806385d03721e3003a40886f2bca8643230214a685e8ec3f61e5da0350002ec0101200f824060fecb43605a16b0162149734ccb21b42101d1220253e8cbc3cea0810cf7888a092c58, 0x860b1b64381965b14e42c098f98748ac55eda0b021748c0d40006f0589f14d0bd1d81603c8e900196405aaccb41d68821f1960000080bcb42e812659262ab0e88bb00404803e090183f86c0b42d62149734c0da1081c8c1, 0x2b66a607976174076548914fa2e80001200f824060021fc6a4bb65928256dd5035016745561b31740000101200f824060fecb43605a16b0162172c8bb0322e8e8aac0480d4a095b3523e29fcd081f344bb1240deb68d6a28, 0xcb400809007c120305a0d8174ea005e1e1fc2172caac262600bf8cb00000809007c120306c0b40162eb0f035cb207556131366074000ba06a04803e0901800b2c81d36a3053e81d0000d40101200f824060fecb202ca099f, 0xd5ed3119283d380740000225c3f80381201601295a3f443214ba01d0000080965901601f0480c1b03f81a8ba03a5da9cdbe19633c44a284fb5240380000404803e090182d07f0d8cb202cd48c1c3c934c00891120000e976, 0x199653e80702402c579b07888a30e11a270714d39748fbaf81a800cb29f40380202402f2d0d81fc2d0970852d6074d8228d51188b3ea2b7d53c0e800cb29f40e80b0042d07f0d810a4b80480719e884bd19f2e8b6a73485, 0xcb20261e59d04eb1b228550520d41001f632c5d3ee4b2fc642a1927c48b6885cea914508700e5a6daa8ea8bf17e0001a81d01996405e5a270714d39df114b185d0000020d40e80c01201c0965901656541ce68782240001d, 0x6a2258b80c1742fc2ac3c0400a6cee458ea09d631d01f592cc862421625659d4f07c07400002cb5ab47909512a0000083503a0300480702596405e5a1741561e029b3a09d630bf3a03e85f8000020740665a17404805807]
private def sub_c_0_8 : List Nat := [0x179688dd9d0ed9141382958d1d4e80fa5b5408858e712b2cea783e12a0000f812cb202f2d42a3e70f6690fad45a9abca1e1120013d4e62b215400002cb202c7f09119e8848d9add5eb681a80000204b2c80bcb40253e81d, 0x6a0302ae5ad479f9c0d099402240001d0259643b00c12233c8d9ad78a1d80000103a00809659017968368201130f08d956b3a1db2289512209c14b1958c7407d2daa055bc858e7194270cf0760000087f31704007409659, 0x702cb325dc3320682634268e6b18960956f1bc05e0b308642ca709a0000a83423b12a0000080bcb20480e8350181561e1f32786b43b0ad0419684495f29d9c414c75a766184d31b26b82e45d6447e2240000bcb27ccd681d, 0x3ec5c01012cb396a1e1ad2787cc448fa5b426b51e7e70328325dc33213189aac61380a4a9ca8925ab49482603e0023ad3b1380000081d06ac643699e017964f993c35a0302a87615a082cd31700404b2d0421f4b6b51e7e, 0x16074121d11a604914037d508781a8000043fb2d0d81685ac9700b03a090e88d3025163545a003e000096590160740f8af4509370e0914f40300e80003b964058350181543b01f50607c000010160741a80c0aa1d856820, 0x1a6008090d825c07caca8306a304cf95b8415141bc3c8990a80f8002720c41b80000202f2c81f5065641a8021fd9686c0b42d64b80e82455834c091ad2390f24600692e67cadc20a8a4e4188350000087f65a1b02d0b592e, 0x2584543a800632c5f029dd2aa1d40000103e0300581d3a234c0965987b9f941c3c0aa0000081f0199640581d262ab0e88d30259681ac3d5075161e02935a1d40321f8fc0d40013838a69ea28c606a00000e59016075561d1, 0x5b40d40000106a02c0f80cb359680e824cb24c5561d11a60080906d0840101043d0aaa0e504fb8786b6150750ac42c3b13558d2901f6aa1c181515d2a5b41d400615a6e1d80000135ac658b8290ebaea886aa43e42dbc09b, 0x4d47562e1a6745316be07d1f4d3a1a87a0f80061158c3ab170d33a3682b2447899a88f211107c0000081f018c6405e5a03a0932c9315587440101206a1d49c1c534f290a70c607daa9269ad5ca38302c8c58c50a954ea, 0x70e90444800002c5f56b190484c5561d1270714d394e18c934d6ae5918b183aeaa1e42256d52a9dc36c3a800997b0ca10890007455613129c6b526b17d5a1d4ba2da9144a46dcea0ea0018bead3a20f8acc8a25236e77075, 0x1e2f43dac16ec1c9c5decd1e591a32bf16a4bd0c0bebf946a6a2420ac000560134c0b329309a000c5f56d2a9dc36c48800d5a22456241123bc0c69001120015d68ea14bcc48800d5a9f29b6815342f46caba0f2bccb250a, 0x26a87c858e722c1ec00001cb3968058120040740f80c06a1d4699d187aa0e1e42a35a1567db2d940e0402317d5a0658c824262ab0368420ac1d88593558c22448adaa4b5888c8db00c0b30bef06d82cd5d13426e2693e29a, 0xd5a2b0db1d5de06348009b0000072d01f01815814e590160480101d06a1d4699d187aa0e1e42a0f6b1b0ad5c13400000e59cb402c0900203a07c060350ea34ce8c3d5070f2151ad0080818bead63209098aac044b6b0a891, 0x1ab4186aa25222643bf026a0aa6347352422400001cb3968058120040740f80c06a1d4699d187aa0e1e42a35a15596ca0702c5f56d9a6324c55606d084158aa89a1e44a44d88990e4d70a8c30ac0004d8e5a6c7544d800, 0xb340d7568750080821eb810aaa0e5032d9f70f0d6c2a0aca404489a5b58556307b12254c02000d5a269630222a7495169dd2323953e536d0a03c5ee175744d09b872a80dd9da2ccd702680000198d4df510298c95346b89a, 0xd427cd631214e002e646a31f402c0028cc3ea0d14159c22b189a80935a02d8dea304434caf8298f6030002cac22b1b0f80935a4f350d22370760a2483016000008420db96805e590240080e8d33a2ab09882403ec5d8c80c, 0x744d813e3fc72a6501f000004058045958456361f8796754180c9a50fce89cf94159196d0903a000020af361871c0c4c242aa99680c0018456361f008024d693c3e603005ea19a50f7510fa99002c00611c3e6b49e009, 0x2429c10d01f0400d457bc44509352b00c702ce6935c35b51f69e02901600308ac606a59cd51caa065d01a800003845632ca03e4d70fcca3b14f8660298811ed419749900d40000403e34c122b4703132654a065a6e285020, 0x23b611108f7c8314a0d93b1c03969b1e63993929e0ec58e07c00001c3e02e1500426b845632cab3d683262190190f141d9d22352414d3c1f45d32581d00184490a7043532a3e9d80534f806000008b2b08ac626b87c0581d, 0x59402ecf5a0c990a90c80c8785580e80643f890578fa1a607d2d00b001932d059e15e3e869928c172149f19a03f0988e808da16957b31c17007c0059eb41930578d390a5649f60b1f401b57611b94c6b6834c3116957b42a, 0x2c20740000101787c0643c8540740600003a02f0fe11008024d693c3e7a870ab2c2c2374ec1408861d94659d04e0740000101787f0880643fa8813a83878026151f30ee1d81481d0016754182701800000e1fc220109aac6, 0xb3a0800053e2d0ba42100000387e201255071047d4c8ce20d4004fb1e029a261681f409c00140c220a538121c3f5348d956659a84b08200002296f8d33a2ab27f381471ba40f800c3f844049ad8544f0f9e40d43854a032c, 0x5064441380000802f0880c4e08689b01d24387c148203a26c09f1fe39535ecea8304e73ce80200000047831c8a733c81827000010a061105202c062704344d80e921c3f8541027d55809c1a93a354e302131c726ba6662aa, 0x4f45d13eebe8fa0740061127187cd39c5114b1a731df2b207c001b027d3980e800ca279c06000c3f8440200b0184853821a26c0740f8292800832621904e1081a92527c294058001e02982104200187f089d15580d6a68f0, 0x896d307f0c1d2c6a40600000201308e1f0160309c1c534e7900e8d33a2ab098ab418c539269ad4712300f8e7849932e197e14f84f67cfb8a602c0061f3a24c55614e49a564ba22407c07c001a738a4e30f81d03ef111411a, 0x405e17b0f6c2b67ad042aa0207c0b827d560300015bb7c8b29d48257609c002ac04001c98e6f3a234e721745b4ba67f4e1b2a07c0bc2a28f4de6959d040000e30fe18207c0b9a90400005080b03e00156131cde7446980b, 0x5584c7379d11a68edbc6990400a56d6159c9822150fe0f91241a800bdf3fa2587c05200196b1b5ed3f8676e20f8080001395584c7379d11a60309a976699b5e25c4cd2c306156ab2b603000139158ab098e6f3a203003ab4, 0x6e03000001b95845a61886340e95c2bbb09904206d005aba6584261efb5815b9f5395246980c87a396369e68ce030002ac2639bce88d31584e40623b6f00d74c820052f11142dac2b312725a0024bc95a256a1403000001, 0xaf4aed6d50ba3e8e009000002c6b37def081b40061785e43da0d9d8568ae2410ef0375201b80c0000058d66fbde1001d2b831306c065079060b4060000026e117b1a074ae15de6fbde1036800ca88cb62446285434e24d49, 0x5280ca088120000054d00f0e40f4700bd2a4531e368f77985f42937cbe3089a3761908605f39446cb0471e81a6d43337d0b182cd19ac34afc1495f3f08ba12c14800003516300d8040002bd2da63747d192610240480053a, 0x79e5e014800021580148001c00653e3bcc2fa149a13758203c3903d1c6e21bb68f4303205ea9aa6c39556131cde7446994e699a5809176d320804f3972b68b1e31522d43072f98e2982fb5c44bc0c30814b940c27b6be236, 0x57d626bf326064000008e077985f4293426edd86400f0e5a3d0c27c2c82f9ca5365341e44f2c107a38f2f8c2298c04398197103957166f2a05a8c7d3763609ea28201b0aec5253aadd51ae1a3207019df884b8baaf828829, 0xd1e5340903dd0239556131cde74469a17016d334b18e04056d160c19040ca1ad873f86461a2be0a5175f804b06a000703bcc2fa149a1376ec32007872d1e8613e16417ce529b29a0f227b2f8c207aa501957bb0cfc025c5d, 0x4f8ab098e6f3a234cb214d0f227814a1706a02f26b4cd2c6381015b18320819435b0e6455f45b9fa0901c0290000040264d918080addbe92e5b1bd4675634a81c0000023829b29a4f85903c89e77985f4293426edd807872, 0x1a6080bb53763609eef5451b0080000012b24c5560d30080815a19ab7c9fa41c623702e596c453290a8100001c02f54d6814f80480f858348531b482962a926d08120000040900f0e40f7478e077985f4293426edd94d536, 0x507382a413e18a0300600000372b08b4cb099058d66fbde1036800c450a0d464602b68b20dc82310aed5c02b84b9eaa0483960ba4dc6d688ae7e1529cd0128196ed7a124e40900c0003800902026da59a6012000ab098e6f, 0x40002e561169961320840570ad252278308a72a6027000de11d8bb0f9020100000021899617bc22d302066f004374ec2b856920a5783a4f09852faf2c340334b41b948314060000032bd965cac22d32c264108000b7059d, 0xcde0087b02b19c0a74ccbd13e8f8190ac06fa054d32f0f20c8000018920c8f983200000625c491f50aa724e55ec0c80000183721c4f8290000043132cb95845a6584c82100010063105b60d820225bc0138f619d6164389f, 0x224064166f06d9a3813a9a01e3b07b4bd13e85ec2e031e773406000002189965cac22d32c26410819bc0117b0183d81583219ce7c14e8e132396368d15387306ad9db7d4de301760180003132c0405eee561169961320840, 0x6359bef7e11699728700e5a6ca685ea7111609c0031acdf6fa07dcac22d32c264119d7bc890206f1bc2ae10e4e23954d0bd11608000232b865da4589f1d161410000002189965cac22d32c2641080008060063100820da3b, 0x747cd5dab831320d41a8c3702e6a02e9041a025032d90b82c1584e1cb4d8138d2ab91807400c00010141806ac439b0602b0000058d03a5779bef7dc3465676df40f90a34c1044b8c009c9c9830560800048b84128015800, 0x4fcaece91035d3114dc486940f10101c004f1267089f2ed22810000b95845a6584c82794f30e504e00000dcac22d32c264173f55a36c4936d2401000000200b37862659846e50406996132080c33e56cce97830464b0d40f, 0x181009899327855b26d4a004a27754a883e2ec62a78a9e0ac00001018cb020131327845a613c2ad936a50022f60815c2899669e3186e018ba5a0f8200000059600ca945ec201313264f0ab64d2f8009fd0f6cf4a145703a, 0x5767515c07f8a43db3d27e04e74a24ce1207a68a197688b228dc3c490c0ac0000ca945f0ab002659846e504069864c98d84c8208003188056aecea2b89521fc7b27ea9b8336b29cb0ae7c10000002cb2e5611698080c4006, 0x57230191d45701fe2927e27459ce938c20711406000003419d42f21ec310190000020800613c2ad936a5002c237282034c3264c6c264105741944bee5e50adbf1d24fc0ac0000101810098993c220809e156c9b528be002, 0xbd9e8780cc9614ec0302b0000043d3a87440c8000010186b48dc8cd639351c002040ea1d148043c33365c5263881ef68ddd9e0ac0017c0188e08d8025767515c07fcf49fa431b81722ac100000020080613c2ad52b26820, 0xd639351c0025767515c444cf56f93f1d2206bc9748ab3707fa4364c2fc1b8ca509065094464b009d36072d369d473019000003845a6040b94008031880c91920dc8ac1827e950320000040611b35bac7268020560c8ea2b8, 0x181012691b35bac72680284b2bd625be4fc74881af25d22ae8403540e13a750e5a6c7301a800b95845a6584c83b5898aacdbfb494e16d58f292b504ed2cb698dc6dabfb601a8000020aee56116996132080c0809348d9ad, 0x49a0c810193263210060000020af08b4c9fb7280611b35bac40103206a018c441b9480e231a7e3a5190818320000045d806b099048811218bbc29dd4c2da9f84f68e3a5535501033b11701c0000020c815dcac22d32c2641, 0xa80bc15e1a282752405a54506c057ba819887a15ef3d4e6519682b000518012567886c05782f2b76f93f020da0596d2a8065b3ecca42b0560000082f0044f0ab17c2e20313e90f1eb114100000020308d9adc9bac415840, 0x7885f0aec864502bcc9aac2e202758a7e5700c8190000020ca15cb3199846e534cb099076b035133182a40c50640020fca918a0d40000606553c66611b94d30c441f9523141900000200a31a7e8c837481c8699851019000, 0xa80bf0d141b4a75337c255580a419035966264ba5488c35081b9765ed3941c0006f166454835001b59cf89953952019000004959e202f2ac5c41000c064080000024acf1017946057b40ab1710400301902b0009f401256, 0x3608a057b39da0080178382b69342a42505372b08b4cb099041a89973e0093f5be4acf1004a7d5595254e0379a50f7265a513e5d8879491bd3117b2f22e857259ab807c000009b04502bc15b39da0082e561169961320a4d, 0x129f55603e8b769503c471c8cb574ccf07c00000ef00580c1e7be00909021a354b135fb0212052968c1f00005e00806482637b901c0000a80092b2287886c05782f056ce76824d0400e0ad83e0192098dee40560000082b, 0x4158060a80092b2287886c05782f673846e54fdda0d30c424d0416120dc870539051f07c8d02b2cc82cc2f6f93f27c535a14078bd0b02910b93426e1c9c394c7762f98ae03583a3c9965f384321ca5cd4d83083e838, 0x13d524b6a9c2d1ba02880000372b08b4cb099067e8e07789f340a9ad0a2f70b9348b60c02c0a442ef3dee9a4c06902e69bb6a81f60b8550000bc0127eb7c8a0d80afb4a81e238e465aba6678510006409d16c06643ce7042, 0x55810b08dca698622c241b90f9043e378de01470d1d4a9ea72545482e824ea156d5ec080000010400ac011b07888a12b05449a0e004a7d085845a65ca31106e4387c6f1bc2c26415580f8030af05f6f8288551583e49d817, 0xb7c9f55648514b2822383e0000bcbc189056000179b0450080bc1413120800002b00c0092b2283602bc1783e041b40b293a2d80ccea10c5d2df4665054fcad2a7820000004158060a80092b2287886c017a4d0400e004a7d, 0x2cac6c06009b95845a6584c826220dc870f8de02a027277390748550000043e378de0cb6774522da3a3474e11ca174f4e2c8f2b542a000b3c2964319a0a2000178022745b019ab10840001596505e080370fa2e8b6a2300c, 0x2df6826b90f0700000082b2ca10ae56116996132098805e0081f4cd4fd6f8670200dd4215dab8a86cb58d80c012146239286a3122432380aa64e454a91bc1582a44906260c2100000372b08827277124700e90ac0000082f, 0x26916c180551aa09ce64d2a789c42a8000ba03c39106b95845a6584c831b431bcd0aa00249497326150004cedeb682a190f5685724302d0840001780207d3353f5be19c0acb28200dc018212ac2629880603863646cd6cce, 0x5e0081f4cd4fd6f86702b2ca08037038084cb58d80c4faab2842b80a311c9435190c8e02a107c23729a6584c8215456062c203541c0001f24393f862000006e561169961320cfd05e5940600999b6f8703bc1cb4db42e17, 0xe4b05bb1061901896451e9c816013879bdce5c788f3b9a154000010400bc670551c02f54d6814f8396e5611699613208023714aa77027359391c39640f23b224ed7855a0031000b95845a6584c822b03152a9dd8402a800, 0xb76f93f0422b86e02100005e0e17b03e0400ac37002b7c9f8210420000f8159650400bc010ce99b6f93f0383702e42a8333501508d8ab070000178ce04000b08dca699613208551c0ef13e681535a14078bd0bb85c9a137, 0xc821880337e99019c005cac22d32c264195f24cbd83273f2914e06200000417842070bd81f0200aa8ca84abb0565953ed9d004bc83705b2cd1135d05b00121052abb99d4251905b00133aa1da00aa0000102f070bc97b2b4, 0xa129f55d85bb7d9343f9ad0cf9d708dca6996132086d967094bdee0c6026462c1b0560000337e9b21b4000010040bc1f0385ec1082adbe88c4a0159650b7677269ad0fe97c10232a12aed3eaf233555ce5e11b95b85a6584, 0x2e8ba665339883211178cc5694141c00005e0aed29d4368505d40380400081f2f2a70a264bb390700001782bb4a750da1417500e04296b4df0acba03e000cb57b0852d71601c0000020801782b2ca0f81c2f60841551959d, 0x85a0dd40cc43d18f53a1f92e65196af6500214210000020bcda1d4283b40066ba2e309657ac4084000da1d42820e41f03e0006d0ea5a5282ab2cec843285d17b2f107c0000102f05681cda1d4282081d40380665b0030fa, 0x28201a3185b066ea0b60cc14cba66bd4f45ead28285b0000180102f40e6d0ea141041b413eaac90953cba60cacabd9792690b60000082f0566d0ea14108401aa6463199b40066ba2e2b10210000020bc159b43a9694a0820, 0x5b4c6e6702b00000404a7d559116421282e83902d8000040bc15a07368752d29410401080485b0cfb413eaac9085d178af65e49a421000002ea2464979003310f453d4e4a0ca44765a19c000010840240102f05681cda1d4, 0x3b40159f305f87b26d9d236008672f25ec8b0da07f4be984ff13e3a2080062daa136826795d0710943103800000708b4cda17280318895106cc20bb0220e00002005e00815941b4a750da207071b401f042b7c9f82d80c, 0x7c00308b4cda17281593e3a20bf0f2614583397b0384fb82c1f00631153e3441f9503141c000003b40159f305f87b26d9d19cbd8e88384fb50d6d261c1646c012f24586d03fa5fb95845a6584c827f89f020c1b3801f000, 0x28352b588a519c4604291bb3ab680627d90b2834003e92610a2946804e52270c4911c8800f1430de5d8853cb094078000ce10b61320835d38239cf89f224378218c51d05da9ebe544012885042000018c454f8d1082548c5, 0x77d1a0f9a1fd451d547e1fc400350f4a069988740622c46d39a86270702b09ec9335e6b9cc0380003801c08e07000340838070001de0e5a6c7d54e42c070000008020567f89f1d10400bf08dcada0d30f983833e56cce978, 0x3e87d47283e0000041002b3a24f8e502f03c750011f38a43c12d1cf0700000082b27c7441002f004078e5038c3c985161b419c5957b1f3ad1148e78f003c0000f0020567f89f1d10400bccf95b33a5e0a08a519c214b5883, 0x7c0000102f03cae0ea2bb0567f89f1d10407281c61fc40034b2b4cc4267cad99d2f1613110a590a20e87e239408c883bbe69da023fb50c4f8a01f0421c03969b08e3eaa73488380000245613d9066bcd739808400314923, 0x4ae0ff13e04033a709760b750c7d2e98d05700315d45f834c619f290882549240de50c850437ca1282d8002ed6748db4cb099041780265a5f852e9a953a00911240de50c2199d7ca1285613b23e6b0c605b000b698dd43, 0x9141f02b37884a50cbe05b0000bc0127eb7cae15daf65e5510310000020ac1c6d03e60bc0f1d45767443fc44b3a16cbc2f684b50c030fa8d016c0000105e0e36802b3a20795d9f33a9112ce83e01846c3fc5204f126e5611, 0x3e7845a65ca03c7515d93e3a324ac29882db07e54a3b2443783a800206ba6a1b2d2fd1205286e00000622ccc2061b4005c3465214338000020ac1c6d03e78441781e3a8aec9f1d104114813c490b656edf22c07c18a70976, 0x3063547029ad0a03c470991e667e0ddcd42f80c3a8000567441781e5760e36803e19c16ee5611699613209f3004ae0ea1fe27c080ada7e0da46cab06e2b8cb4bf0a58904a03a82906a21b4e4e12441b80002f19c0ac1c6d0, 0x33f2a43dbe50fb124890e809442a755253561ec006d004e0c46a8f94fe1f400001287124189830f600000899837228498760000041c6d00567cc1781e3a81ba2211b0fe7455d83e0b772b08b4cb099049f4e11bd2f413d49, 0xc22d32c2641057b40f981e3a8aec9f1d10400f83707f88846c3a87b4760d563d850dc0000082fda0032e56116996132087ba921f6249761d04927552508627df284a1598403d8000020bf6800cb95845a6584c8226767076, 0x2ec3a014d2603c002e5611699613208750f73ae930270533184c87b001b7c3dc970531b49c89998c1ec00001b95845a6584c82620b6c1b915a394d68501e85c79e03b9a1ec0023b06b49a4916d0ea0000082f19c16c1c5ca, 0x2f00794615904167a502324c38641e54440eaecb2c844709f498c820520000082005e008159d127c7f80f2bb3a8ae01c611b95b41a61f3b099042d86707c1b8bc2f65e418aa1d440ff1107d22f23742acf2610ea1ec3b461, 0xc2b7bc0128c8c1317049785ecbc9a60f69cb6106e9d85703e86fdcac82168d316e0b40000085a84a4482d0009a334adf06e000004b2aac3a207941c55c1a5bc2d800519511552b415a0e0002bb4fb208158000040bd792f6, 0x7019d566badc86e2df5c3506a30090060b419306012000018b7cca0b400000c2a5587440f2830400bc271f00242641b85a8c05d809000c2b7bc0166f0dca314185a2b76f9164c6904bd95c4e4a80ba42d0000039bc37283, 0xdc86e2152b43a382d4606e1e01d69106e000864b393ad432c08d9442ba29ea6ea20ea0021502005e5e01581e2b20097b2f207019ce8dc305382f08dca699613208121c0de3549120dc0000102f5ec0a4bc020056078acaf2, 0x2f00082d37a0b60000087a0b400000c440560000081e05e5e0b2a83052009792f65185641002bc160e2e1dbe0cf110e8aacd75b90dc05b0dd006e50124765ecb685a0240000102f5ec0a4bc020056078acaf207019d566ba, 0x3c56544820908a0c1587592f2bc2703573e33554a9ad0a03c2e819c2e2a89a1370e57343b2c107a418542ab060581cf3d10f21142604b5517882580000316c3b00003c008031880c9290370c50ea00000c1b0dc0003102f, 0xfa00000c630f600000e4d0f40000f02f2f0595418025e4bd8ac8200246b415dbe0c40e30f289b409f40605bc23729a604b0ec2dc3d0272766230a8e09143a4090000038343d0000031483b000b95845a6584c833f4b2a7d, 0x2f0078ac8202ca0483f93145818a42012000078179782caa0c14af60040492fa2c0f4024d6ee41062242d4af2f622c4cca40dc31409000003b804580010601aa60ccc23729a61889481b8628890001ec3e80610600000c25, 0x11220f2089a95e26f6b6cf1162704cd648400480009c92e27e4551f2ec2700061169972803188a7d2906289c0000077089b0000062289a0000bd7b00203ca30095a55e481e679590406d0bc1d4908ea145ea299424c0002f, 0x1c12287482900172b08b4cb099040101e2b20801781219d2115a28c11220e4bcaf1360d44589c1321b814800004079461590400bcbc2f65e40a4095a53a86d103c8451333d5a5c3b7c24f08dcada051da62835584c6c26ba, 0xd7587941802519846e534cb099041490313481c4587592f2bc2703573f36072cee3980a40007d0960184580000319025800c22d32e500203c5641002f02433a422b451387946029b7c0e0ae2070961d83e8b704e4ecc44e4, 0x3a20794181219c564100029ab3b84dc9709d1b45080000d8303209b000744698120499d04980003ca0c1781219c564104845580335d2da052a2c3ad2a05200000c8c0ea0000f1590400bc090ce908ab098c824700318dada, 0x6248a80000800f1590ce2b40128c05e030b8b1ba12aaa5023805a40e41c4837029c0002f0527500f283024338ac8201a67455600c5b424f08dca14209e7244b2ed2283e3781d21389d8a10000bc149d45580316d093, 0x1e174391061660004d06d206c6ea20aa0000bc14abb004ae0508a70120800f1590ce2b4ea283024a30138569c9384ff31b99e268818a900009c545cac22d32c264105e0486701e2b2080bb48a0f8159bc4971d28f856056, 0x1bc09cc1ca95621da3698892e2dc006116997281002f052aec0f15914219c012b83a8a0c090ce51829c048a90ec2a8ff4ee167390870b58da0c4bf497952620548009c843ab683116a002e561169961320ac75908ef6fe8e, 0x2b2158e502f052aec338120043e87a2b18ce19c0002f0527500f28302400854ae95b40300498516e15958876166158000a105e0a55d82003c5643380215a2a5d197e90a8e141ae95b403004985c22d32e51d402433a70cbd, 0xe50b21d106088b85f554004655c2b067000005e58560000bc090ce004079461590400a7681653a881e422897505ad45c2b00d10e651030520000f1590400bc010295767515c0a10ac728338a74b40243b0290000805081e, 0xd451d547a1e94019d8e2aa74640c47c4827a7f9de68101e1745a87220cb21664320ce0000101e5180bc149419aa2b4101592b710947ca00781d80480d33a67c090cea550507d3a38aa7fb400421c0ef072d36d0203c2e9f5, 0x5b6b8170adcbc42d4000e07794db4080f0ba55c394b020cab970c3a15200004cb027aef072e8101e174fc0728744196e0a100187da6002c418871162369cd431382f052504ce95b0243380f28c2b20803b4d577d10856a1f, 0xa1eaed5c4c9a5505069a23d455127d505719a02cf0a10562a5138b52c40385bc0982a2750ab14706302c0b0410e2e029d8850c135913bf7e38a6da2e15b825af104d000005ed8b800187ec12de5c76385b8000e4d6f36243, 0x9a00017829282008ce95b024078ac82009aa0ea56b10127cc062da63624e770d0a1e5b09405309a00000c260a600017829282008ce95b33e0486701e5185641061fc40035a6621c4588da7350c4f8a03396b19829a7d8f0, 0x3e60316d06756821e6acee1362cc274b0a3c3813e536d02a685e858da41e409000b95845a6584c83b40b784e9603969b1cc10e00026ed005e0a40f283d62024062da02433810002a10aed5c0a70ce0000f159040134121ca, 0xa888c8148002ba0b4a24ca0400000962505e0318d9710800080f19d2ba0b4a207d3145735101e00004b1282f018c6cb88400052c06621e0a62e767c834700780002f0040800f01219c0a4cf99d28213708ed050752b58809, 0x9068e08dc86a9a878338000040bc14af203c018090402d80831280c2e28bd3f48399246ca09d41121340000203c018090402d8080c862505e0318d9710528be41a382366b64307543d414148000241000118aa7d7a50f50a, 0x5d6b7153b83978301dae8409a0031734cc4a10028631c658d31a814c6c8d56daeab5029c000acc5cd33128400a18c719634c6a0527752a362284003bc1cb4db4080f0ba74c391069dcbad6e09312c00000c3612600312840, 0x1985ac388770f416800012c4a0bc061710804e8b39aa0b41c43beb11520000904003c1349d04d0000482001e2d86400362505e030b8814004080149035e413433a5fbd2298b59d412c3e4508a747627b360197841ca0a9fb, 0x16e0031734cc4a10028631c658d31a814c6c8d546a84b502d40000602410017802886ef93f08b0000482005ba981ec6605b00004b1282f0185c4200022b68b13f05b1165ac2d8000258941780c2e2100011a80b4674bc053, 0x6f03505d0001598b9a662508014318e32c698d40a1b651b364e9ef01f66345e0001f22b0179780258940631b2e20511d89ecd8067783c20e5054fd8fb0d2b7153b83d18301e8e840d8ed65c0ba000050700e5a6c2d4e9cd9, 0xc658d31a814c6c8d51da996f1548260d40d6f45ee93f1780000102f09aae0548dd3b0168030120805b31280c2e216c8de6f1163311653d5e5328bc261c5cd3028631c658d31a814c6c8d45d0682eab6ed15a80d6f445e299, 0x5e532930b1bc5cd3028631c658d31a814c6c8d4560ba1786d85a8333a64fcd89f40236a05fa750360cc0013930652a458bf0003e41780209aae0090401ba7605485ac4a030b88060b646f3788b1985b29e978c5cd3028631, 0x15216b1280c2e20182d91bcde22c6616c6378b9a6050c638cb1a6350289851653d5e53285b8ac1742f0199b616b364e993f362044540bf0660000102f09aae0548dd3b0168030120805b31280c2e216c8de6f1163311653d, 0xde1f378ad3a3eb72d7e441160005406e27216800012c4a5582002f0044e8d53a833a5e0c616b17214c268000258942002f004030b884d1ba7615c0a90b40182d91bcde22c6603314d440198000241000104d1ba76017ab8, 0x2f0048200330121d8780a6199894ab0149948bc5bd050b422d4cb7856aab8895aa11600019809025894ab02f2f0009790400ec3c2650b70b42b275af6c5cd3028631c658d31a814c6c8d6c21b616b364e993f363bc0c6912, 0xe96a1ff98b39060e3e8ba0000061a0b7000a65bc2b555c44ad50a90000cc048120800bc268761523305316b00c5e24004d00004b129562360cc0484005e0083b0cc14c3c0b59785e5249bd08b370762828a900000817af2, 0x3161ad14d2c08200000d9c18600000bcf18200000bdc17e002d7e4417800009014066027129560040bcce85a1526d82015db3b3ec1e219c989f71734c0a18c719634c6b8d91a84c56aab8e9daa2240b0098b70d82e203825, 0xb2462d3606e0820000101208001b1295605e87cc619d0fa330168f0a0a3748dd2663651019a7d0138b9a6050c638cb1a6350298d91ad84158168548bade0490c69120f8b4e808bc0ccb705f8c1bf4104361b116230ee0446, 0x298d91a86e0b462c704f5b502674cadb5095785b8000040bc0962508087c0318c33a55819809c5cd3028631c658d31a814c6c8d4208e07783969b681d0a03c2ee17098ab8e98b72684dc392c107a418360b87ba0946b5a8]
private def sub_c_0_9 : List Nat := [0x5dae0f4a264b252dc8a0ba0018b9a662508014318e32c698d5adaec6d164531913b702e800014c5cef29b68501f85d5aaae2684dc392c107a9b12dab65617605c0000045101682f33a04b12956c5cd3020050c638cb1a635, 0xc87cc619d2ba0b43e8cc9f63c2935056360f10c84116e2a45c0ac174634892d3178b72775fa362104001b6032100780ccc5cd3312850c638cb1a6350298d91a82cc2fbc1b610ad1c74e772dbb442e8b14157647ef4be92, 0x4c297d1604117429a7d8c35ecbca850dd3b022c9d219318d44208001983c29e8c300004b129560800bc013be884178d519d3182e80002f09a8b00125f4c204b12d9d2ac46c19809c5cd3020050c638cb1a6350298d91ad84, 0xa0a3744586e90001a7da7ec5cd3028631c658d31a814c6c8d47c93987e2651da996f1548260d40d7131e893f1160000a0a9170134166f056aab84988b0002b0bc87c90e4e44ccc609a00009625b3a0cd3e8090800bc0104d, 0x6e632c000018a8328000018a62e80000205e106d2812c4b675790334fabd95522f2ba55820014198298785051ba22dde536d02ad5570931160001784128204b1295606646eceda5368bd8012f24faaa8aea2f080330530f0, 0x9ca5d4678000fa018090148d134867099532de06a0ce00004b1706e90e05c6700002e52c0b8003064e6438cd001896ce809c5cd3020050c638cb1a6350298d91a8e07783969b68501e1745ae173a64d0394ce195a3d6daad, 0xbcda1410258b9a662508014318e32c698d40a63646a8ec382998d813035bf01a0000096252ac1f40302f005675790334fabd95527e2378b9a60400a18c719634c6a0531b23519c2d51d870532de23604c1a81af75bd1, 0x24050db0b53a71a37818d1f633c000120800bc209b4282ea001207b4b896ce9562360cd3e809c5cd3028631c658d31a8145ecbc95522f4fc22c5d07d1ba018b650a9d7280658ac19a33c9f9b11a06d8e9ef10dd4ac4c88b, 0x19b28083d3d19e3385aa996f0131570d47b113022117b54104000ac05e0093f012080507129560fa5b0031b4c5cd3028631c658d31a814c6c8d49f9b1a5433dc8870468a66361d3730388dea0241d288678001580bc0127e, 0xc4bac5d40750043307816b9000da392f26f45c68288b1702e00008b0dc264458000031804580002589419a7d0121000a02f00446cab59d082506d29b440eea04596b1741f46e903172018c816c9d60826531b1972193f0ac, 0x1f85c262ae3a64d03903d17032c670ca00c3583ed921c2c524bd911642c8000120800bc3d625d62ea03ae2e69814318e32c698d40a63646a32dec0069001f6158441c36bc67000003100658001c0048200330120bc2087a, 0x66024178410f589758ba80ea050012996f0131570d419c3327d8f02d7202392f200c0d9bd5059ac5c454da50dd1309c8a9000048200330120bc2087ac4bac5d4075c5cd3028631c658d31a814c6c8d4703bc1cb4d94d685, 0x5e1043d625d62ea03ae2e69814318e32c698d40a63646b610010cc1e05ae404725ecbc8030366f54166b0202e2376d288b1704937818d2241f1698bc5b93227295a2723364524e170001572b5b544481609317000009040, 0x55c34322643590a735853a8f826454800080c731734cc4a14318e32c698d40a63646b6a2d7a75590a729d0d000004b1734cc4a10028631c658d31a81431a338ad45899c3ec6780002405215c97162338000a902410019809, 0xb086d8459d3de3bc00898d224b71698bc02200009040066024178410f589758ba80ea9f71734c0a18c719634c6a0531b235b08008548b81961d8036a2b4a81e4007d1745f0b88dd2062e436ceb2bac72434a019fbc00990a, 0x5e1043d625d62ea03ae2e69814318e32c698d40a63646a0087c8a927e6c64b80674432c6616b6f40451da99aa413035bf0022000178020258b9a662508014318e32c698d49f8330121d43d6b10286c64bb7a6365c71b235, 0xc4ac6c204fb1f22b0178113a80cc0481413cf0b782dc5d63eed568c2242a21013917000240d0505a2c80002f02275019809024100661670ec2a40002f02275019809025896df59d056104000b21580440880002410019809, 0x43234047d44da6c705c0000040bc08ab8152e30090409f63c3400b21a0000096250040bc08ab800c1010f8a9d820cd3e809d44e30551562367503b4fb1e02c92fe8092567b2615b2f028486b1b2b829c5c23b170000090a7, 0xf62a86891b2accb58db1c11fa02930d200000817811570048201d40660243b13a1526ab60b8c4338953e8aa554558478d100004b1282fb7d6743d87b0002a40102f022ae0096250669f40484000c87f516c17182a8ab0b8, 0x9925c4ada2c4fc1685098a14e8ec4f3c2de0b7175912b542e0000120803c0530a90040bc08ab8c4a0cd3eaf65e551282a2f1ac0000904014c4e90c8d01a00005480205e0455c1d402589419a7d0121003b13a4326a9c66c1, 0x258942007f1a41d868bbe11ec73698d10000bc089d40258943f8411702a4012b80660242001414c3c0680d69d53258d806719b045915c1720b44b0d2000048200b81a43c0530f90040bc08ab83a80cc04e250283406b4ea, 0x4b128400280bc010334fa044ea2b80822e068a2c4fc1882f0a61e0342f21716375101690312c0440002f0043453f15b0822a408ab83a804b128334fa024200760bc4e8d51567182a82f0000820081781157075019809, 0xb70d4daa4c19e456853d3415200017a2c2b6048200a61998940138c9242a88d8620000088182d02589404c2a35b20e241b80bc0000962505e0a6a2009636bda7504100004b1284005e0095da7d03c0a4032f21865ad16033, 0xa18c719634c6a0531b23512aa10ad229b44fc0180b80000482019000c381de617d0a4d09bac101e1c80c8bd5349f3128f014c00817af2bc8c6c08e2e69814318e32c698d40a63646a9b1fc25b62ad02d0a171dc44e92521, 0x6eda04728143d27b449e8b5b93b8618000c4381de617d0a4d09bb7617a3940962505e8b0200f014c009795e463640cadcfb0238b9a60aa891678548a80dc0c4f68997f1a2ea4d3a31d3b85c69978ce7454800c5cd3312840, 0x476279e16f05b8bac895aa0c4000703bcc2fa149a13758203d4d012c4a0bd160401e0298012f2bc8c6c8182d2b78b8311901526e24359e47030c5426c7f0c56d0a171dd21e630990c40002e80f0e4418703bcc2fa149a137, 0xb71758931860000962563600817af20803c27d8a60238b9a6050c638cb1a6350282b07c8a114e8ec4f39d785bc16e2eb1f76ab46112a1fa71148a90000bd1615b024100784fb14d8940a0025e57902f0621f2168508a7, 0xa18c719634c6a0531b23505e0082082d206bc82f0629933a81580663646dc60b289097ecf64c9242a4703bc1cba054d68501e1745ee172684dc3937620c30e7752aa86478d928462a7b5c3da2b422a0d13141dc29290841, 0x8fba6431000024100530ccc4a0be4998c9006b43d05e0000bc0127e45e574090401e029b12cc92d601a4998c35a1e820800024100780a61980bc010330828bd3f6c1a0a019794c9066000090401e13ec530cc0238b9a6625, 0x320bd8bc62e69989428631c658d31a814c6c8d4310091122d51d8e0532de0560f9aa41ac608231481b89ce997aa10eb697590af4458862000de11d87c1774063ee99148000178024fc048158b54763814cb780b43243e501, 0xcdafe0a8895000044178024fc048200cc2ba8bcbc05e00d53d7b0a6c5cd3312850c638cb1a6350298d91a8624c28e28a5100120ac5aa3b1c0de0560f90b42c4d8d521761af75d6d7ba254310000220bc0127e00d53c09040, 0xae19ad787480e4fcd8bd19fe3ec2b80020c90c394150f0e86918570ae0011d865532de0700f9d268d1c8e2e69989420050c638cb1a6350298d91a9120f82eed78c60cc4e4bb10648731839672d2ebe9dfeb96c293c1f914, 0xdc4e74c81b7aa07021bf30ae1d083243ce41e122d914b6d000d8001580440962e69989420050c638cb1a6350298d91a866b5e1d20393f362f452d0fb0e80005602f0258953e80c0238b9a60400a18c719634c6a0531b235, 0x28ef05605a14856b4618da863ec0e0000040bc19ab8024100530cc0238b9a66250a18c719634c6a0531b2352ba8bd3f0412f0bd82f00632153c315a04fa0304491b0722d530a3b1c08d14cb781f3548358c10ca08e89095, 0x8198dd036760096250813ec1e42a135932cf25e05eae0780a61980471734c0a18c719634c6a0531b2352f0bd9794ca00d20259a5f458630cd81c6f1bc0ad5432eb3d7470410000440962e69989420050c638cb1a635, 0x9f629866002079b4dc6103890070000120803c27d8a61980471734cc4a14318e32c698d40a63646a0bc010331ba7615c01b07897acf64c85426820d722d73a92fa2c6373240318c33a0b45bcb31485d40e19b9ebbc34701b, 0x35407800012c4a100178020fe5c49e1564fc1d83a86d27459cec38c038000096250800bc010cc14c06c3f9712785593f06d06c761c601b000048200a6c4a0bc0101b274070aea2f4fc6324982b35a06c000120808649d0f0, 0xc638cb1a6350298d91a813d1cb70baadbb5e2394e01e00132a21903038000096250800bc0101b038078031902d84e9df0200ed7a4ada2c013ae95c27e0ce06c0001c0258942002f0041f4ad99d0a63745c81e0120ac3b18c, 0xc4a0e4048ba1ba40c035e92d8080c827d90c41e82ceb6360713f011c5cd3028631c658d31a814c6c8d5bc02cc2e0645ab6ca691a09a13703c03c2eb761941c87e0c85b641af33975dc07800378de00440962e69989420050, 0x2ec104003bc1598b9a662508014318e32c698d40a0b13631302b80005e6d0ea14102204b1734cc4a10028631c658d31ad2a9085d42080005e06ca09b4778336505a509a1ba958990660000102f036750090402826d1d4207, 0xc4a14318e32c698d40a63646b7a40e27e10646c1c8094fa2e86e90390d3ae501076374140f3bc1580cd1d8705331b02086bdd630432848b5ea72b69750d1211e88b103800017941368ef0669d4b4a048208571921f243d00, 0x5e008090400366d0ea01c2d6de97b0a60223328a4fb00d694a0e2e69989428631c658d31a814c6c8d6c22380679bc66a3b5335482b86b224305698481780780000205e06cea012080504da3a82d80181019040e0471734c, 0xb4b8d91aa3baa41ac60833236a092705b0ca9f6d78410b45d4198001c0de3549120b40014cbbc0835b6728c90864e5e48410010751a23b0c1a65e48a338f1f4208007780bcda5a528204b12e6f19a9f42b8a4066001de0f9, 0x9f7a00535143218b9a66250a18c719634c6a0531b2357782b07c8b103c0ccad28d0548a5e8d16a581ac0f000024050200a605e750089b4199451de0ac1638b9a66250a18c719634c6a6c47c8022d6bca828dd5ed3eca0ba8, 0x368ea001207b4a0471734cc4a14318e32c698d40a63646a018b601c19829a7d96ba29a017937a99553c0f37851a8a48552c53403c3c8727680700001100c0bc0d9d40241000e0cc0046d0b5b7aa9e81ca0ba82d8bca655a5, 0x9003300b00cc5cd3028631c658d31a814c6c8d44f68e1ca9f14d00f17add86507278c11f47964cbe5340f3641840842249a86283c20800002f5c0f00005e06cda1d42820482001c0fa330534800380001781b3a804820141, 0x800bc0d9413687531281c2ac5c5d413c7441d6400ccc5cd3028631c658d31a814c6c8d54d00f5823283c8721c2581da42b160966f3047000de30b82c032db09b934de00bc0d9d4024100a09b4750073129562e24f1d1075, 0x2826d1d400240e0731293c2ac5c5d10759003305d103c28c700627d2f969408e2e69814318e32c698d40a04715804c8f90a3628a42dd4311d2403429c0865a6183f40d81780015a2eb3382d8006f185c160196d84dc9a012, 0x7441d6400cc17440f0a31c0da574be00c4fa8bc6ec86471282d2811c5cd3028631c658d31a81408e1785611f2146c514c470b750e484d243746c311625dab3ec90470018b9a60fc59d644310006f1bc0160120800bc0d9d4, 0x482002f036750a09b47500090381cc4a4f0ab1717441d6400cc17440f0a31c0189f408e2e69814318e32c698d5bc04108f25cba95aa86104000416f00b00cb6cde00482002f036750a09b47500090381cc4a4f0ab171, 0x258b9a662508014318e32c698d41781b3680709e1560ea504209d42e2ea1d1480198ef0560ceb4a0090386d2ba5f00627d45e2e86ec8694040f0a31c27e33d1d9755320531b2351c36880886bdd7396b698327210df3847, 0x750070be171278558063a20da1d53e95d45f200660ba1ba40e436149408e18e0417782b0670e127f68867a3b7228d14c97508f4202de990bd1f05d857390e60711bd41c7ae4780c000ef0c187c0ae178004e5a3660c2d800, 0x800335107b1e1896ce82fb7c008da07a0fe06c049ad5e5a866481c0000482000cd441ec66625b3a0bedf0020fe0ac049ada99a855c02903600008812c5cd33128400a18c719634c6a0531b23505e0080d941b4a750da207, 0x1e189503e14b876f9190ccb3b53004c72067329de0f915829808e2e69814318e32c698d40a63646a96a9e0b12b4a34152297a34b28b06b05400009040019a883d8f014c33312d9d05f6f8b59d49920ac9d0090ee0a400012, 0x7782b009040019a883d8f014c33312d9d05f6f9195c3c5cd3028631c658d31a814c6c8d6c20020525e17901b3a881ea6480751850048368e40ccc688b224b4c150bc5b80a80000205e0a57901b024100bc1d47500335107b, 0xbd228275d262507f99c80700001c0200400000817812c5c05020050c4ad3318e32c698d71b235022032df6a2b3a1ec660a61e00701482a2f0bc9bc01b3a881ea6514a9eea26500951a8a63910aa58a68078790e4ed001000, 0xe0558d00a0114ed6d1871ba7615a1a82d0030000046340280400955801c3a80c2ce5a04c007000c68050081961d6638cc2d0b6806000008020052ac4fa0254191b2ad6741f007a782104c0070000100ab1a014330b388f, 0x43c0440000463401d8e0f002a0208d956b3ba84478112ba5122195c1ba0300000402ac680400701846cab6a1040044660a60e201c00004bd214e418dd0220000200702ac680400c19859c0b11cbd2082418531ba03000004, 0x361b006e84b2ba8a0b381562ede0166f00364a4792ba0a50c9f58630260700001301e17439106026002a7cb3d5406c0000a6340900423849a99ce50120000100631a00ec70780150100588e08f022574a2443c32376a6ecf, 0x63401c780150140218bbbcd482b05b18d477ab732e1e75032c92816140a0c8d854250ce4148000043f803b1a62e044b39aa024071de6a41582d8c6d10d5a070000040043f80631a00e3c005011048020096a1326728b89aa, 0x660000231a00ec700a80a010a0ece81b3280cc000041ba40dc66c1d9f86417800008c6803b1c1e0054040cb02d7a45059d31823c6e95d28857015800008c6803b1c1e005404107354058500ddd9e0a800002008070048fe, 0x88e0a4000020083f80ab1a0140218b8071e0c700e0094faab014b78059bc00986c0540acb3a190240bc199291e4faf6c05492418cd83c44ac5c4ab6bf096ae8aec320380000231a00e3c00a80a0100cc2595d51814c0d993, 0x88f3ec0ab7805985f780196d84d09b8339679974700f582dd8808c8bd8e5c7f833000010010fe62e04c36378de00b18d01c43e054948f2574fae19063066000010041fc0298d02443259c0e6a243ecb58e098a062bcd8228, 0x3291d4579b045111eb202f0660a4000040043f80531a048864b381cd4487c0a80862e6523a9b07888a12b24d99c0f974898d7eaa8ae833779a905618d477ab732cb3066000020021fcc690c81cd44028b38248ea6c057a28, 0x6340735121f02a02804041719b045515c2ac1c574882558104000020080a47f31a039a88050085680faa18335d2104000011880cc000040043f98d01c43e054040090ee0bc000040043f98d01cd4487c0a80a2ce86412029, 0x43e05404071014c6d8e0221309354b822000008020fe6340710f8150140218b84165a5f98db1c128262818af12e0b44119308ede0160135f0bd21d8410000100102f1fc0558bbbcd482b0c6eadc1d2cc23800004010178fe, 0xa6575a8aaa65a0bc000020083f98d01c43e0540500805e088aca28518a0e3a89a568e30110000043f98d01cd4402804041b415913e82232811e3a8af36111c110000043f98d01cd44028699d188e11c000020083f98d01c, 0x26be17a43b0ae000020021fcc680e21f02ac5dde6a41582d8c6c97477994238000040107f31a04487866029039a880a80a010ad09888f0a6280ae9448555122432d082000010041fcc681121e198073510150110a89e08f, 0xd330ca54a9c082000011372683f807ac1202edd02862000010010fe010028148156340886602f14064c2384143c5f242a389402e8dc17103887d8e057a4c15c000020080a47f31a044330178ba2880200a8a02f8c5dbc02c, 0x523f80ab1a014020110cc43c0bc500ba2f86e02090f788088000020080a47f31a044330178ba288760051fe3700200a8a02e264cbe04143c07351317cbd214288476f00b30bef0026065b6057deae8c3103823fa397a37f, 0x8e0e1a637805985f7801311da72c20190d8a70219046d990569862178654243fb08e000010041fc08881b1a03887c6e97d172020049ada0e104000020080885c9031ba3f98d01cd4487c0ab8cd83414ae31c05e00001004, 0x44374818b92fa0bc208292fc5f093105038000010041fc08881b1a03887c6e97d1720a50f04721fb3e75b1c052000010041fcc690f0221ba40c0e21f2fa65805128173a880a808632c5ecf4a047049a83d263264c58e181, 0xdac0bc4d988a55291cfa9c05e0000101c2f80882012eb863605a085c9867f0f44750772b08b4cb099060204e1183969b46d3993b8178000a612c030290000080264c25570c9735132033029822000008020fe010c680e21f, 0x19859c1162110b8797488c17588a2387540f88d1428c69cd43139570828ec380e08f04396582f00195ccb8410000080201c33e2d06c12e2060b6e1e4c2f808b08dca080d3042e1e5d361161c4780990503a28518a0d56029, 0x20b4286c27da7f5013f0570000080201c2fd70f26008da1894970d816867c6621e2ce0e042e1e8b01440000405a40c1780808e5f017800008c680a8cc0a611c0000200807081dc3c984b86c0b433e0bf0fed0c41895a6190, 0xca0000201c08187b5f28c450214bf64cb866527709c04f130328000085f8be057a0e9f685062634498838620000080e0049405fae1e4c1b02d0cf8620802141c61e88e1880000233e2d0c8107924188000020380111c11b, 0xc98144be0651ba7626795d08e4b86c0b433e0882028c10b87a23822000010288620ca028c3ada0ca0000101c008144be17eb879309712a1b02d0cfb510441016d085c3daf961c04450a3141a075592091c0290ca26e6c08c, 0x3f25af109943fc2173c8a0c4511c3ae23450d39a86272ae1051d8701c0de23c1723d1385c09760f9228178002f89f65783900d534288000080200a97c4fb2c0178000085fae1e4c05e089179b899e08800002008070bf5c3, 0x8088950d816867c32840c4a640fc96b2f828032800004070020b41b04bae1e4c3fc215464470ca0000217eb87931179b899e144000020080701117eb87931554cfac8760a202f2543605a19f40e1470fed0c41895a6190, 0xc4a6a017800008072e1e4c5182170f4470ce0000206505e574288222fd70f26008014c680a97c3281886eab435124e3fa4d0c40000200a0100bcae85128a1896d0620000101795d0a276032808014514312da0ca0000101c, 0x4761c07047821cb2c208000380100112eb87930cf8d81680bc31067078ba70f40410b11c168222f8a0d5654d96001832800004070020b41b0103129902d65f0478620000080202205e1943112e2543605a19f0ce100c8679, 0xa25764982f0000101102f0820200531a02a5f17488f14c3c04109456861c110000040100e02f2060b4115c3c984b86c0b433e18974885c3c19d61c4740e8a032e1fda1881a61902d78873c853c441d711b4e6a189cab841, 0x38013265c30440241792e2543605a19f6a3aeb0fed0c4189406b4c3205add462110b87833853c44b0e2c03cc466e36c34e43ed4025e2708455c70022000010110092fd70f26008634054be1add420450fc7e19887847aaa, 0xc4588da7350c4e034700ac35c6bd1c83d0000100161f699b4312e20c4388b11b4e6a189c0680927a381de0e54f9a074280f17a0670b93426e1c960b7607a7f071d80710c56bfda1629608ccb8778c6bf43def2e40bc00002, 0x70f1e5bb68f2c997cfe0790e76007665dad55e1508410002b0db1af084000208ac36c6bc2080077839740e8501e2f70b81335e4d09b8720cce1dbb68f0ad97ca69fc18408420841000006148410000130fb4cda189710621, 0xc2e4d22b62905e0000e15b283324288000040101101c05e3605a62510bb40b5e1f6980349512e01214c4799d334574a23a8c3d20a21d4743fa8b6c03dd38104213bc1ca9f29b681535a140785d17b85d711af3f04d09b872, 0x8542d06c12a00c0f4201f35b5806024cd2dea30288291360a400006d425b02883d0000080e00416836095009c3fb431062501ad30b5e2110b88b11b4e6a189f1402f082018b613a0401470f4828820f546042052ef342a84, 0x80880492e2543605a02f35a4f0f7c2abdf9bcad99d6360a42996bc237282034c3e62156d40fb098060264109cad04385a4f94db40a9a17b2c21c29cda542c3c8580520000101c0440101780935b7bd8d9ef33a56c9e66f, 0x5e00004804004070dc0b9135a0029d9d011b406c0b42d60a4000040120a40431a02a6b49e42ad420450fea28fc3310f08f05eaa996b1b07941cdc680012000020296340240413c35ba8408a1f02a57517c9305e0000101c, 0x28ac7042042000008020220380f5968292543605a05389029b680406369f5560853fc43e024477885d141c840b81040000907a0218d59d0ea0f4000020120700212a1b02d2df0532d7b418dd9d13532d0383d00001117829, 0x9520a4000020440240e0a6b95845a6584c820d5cfed00803601d2ac4fa2d042c4727d878a0e9c11c4484f8c508637aa7976440f948504a07a0018d31c43e01c1e000008cb414c9307a0f2418410144ac212e90520000231a, 0x4faab2a11745b4172598325392a4190000040105a0d8bdf20d6d2b40740f00001c8084601d0000040100e02265a0a517c930784a86c27e0a629b08dcada0101a631b5196101d6414faab01ab9f07b676a105c2e92cc1929c, 0x70010040122d06c12a0a65ac206d00520f13eaac0640e974ada55500ace9d81340a4000020080705a0d82d7b40202ac25c9f946032a856756d03d064000010040380885a0d82d61014627eb95845a6584c820d5cfed0, 0x370958ad89a81ea0e429d1559336f7ada05e000048040520200531a0548664982b3702e52b6a217411c7847e86eab12d02b00001014b1a05524c5c82f0a73ec14800012c68041aa43e0441527d0540000112e05f24c14829, 0x7a00189e1100a828019f750ea466583d00001004822004072d292a45e6e12b09a5060c9560a54425d01e0000040705a0d8bdf2096d15b231334190000080241101c0040ac6c12a0a62d0b5840da00a6d2da0b3d24e4922f, 0x1ca0a4000020120706c0b42d772b08b4cb099042029c1bd5c85984100001001022012072d28d81685af68040b3d6801e4865682b4195cac22d32c264106ae7c4292a25c5d16d03d11da70648431bca844f82c2ec24df2848, 0xc23b42cea7d5580f815af11bd5b017800699a6c9169c0560000e00404400814d9eb400ac950d81696942996bc2372b680406996132082f06ae7c1e4865682b41e918a843dedf03e083526b62711322ce438d5a788f8e60ac, 0x25426897085335878178356738476834cb3a9f5562da8900aed28de9c32a44302f00007004a28507213680242d62e81a8000080080e0091683609502f450a0d10ed00485ac5d02f000008110090382d06c61e10b20897339, 0x2fa498148000080241482f0146681531a0105101695d13567541a5e06b1f95603e8fe25ccb31c06733d0c83c000024661671740d4000020080a4a212a1686764902f081894d402f0000080201c0120886c0b433b208ae944, 0x5680cc1a82602426295026000088048040140212691b6346142ba97639b10e76d307a0000200a05202126ae911e6701e0000440240200a0109341531a1ba40c5c97d0aea5d8e6c439db4c178000080a41682f0540f06e8b9, 0x49a3df683a82d62e81e80000846cae9441560f000002038024020261683609516b0a6280ceba805e000020290100298d02a2360bc1331b5b461cec2b4156240ae85304c000048040380a41780a0109351c02a6340f01e9d8, 0x236360950ab0849f93ad4508400000c5c0840000101c0080985a0d82540a4ec041081894b591b0a62acae8410000080e0043b00985a0d82540a55a03d2e8b6b6816b06a14e5999d082000020020380245a0d82548848c228, 0x9c21e36cea078000010040380881312a0520bf6803c0a772b08b4cb099042024d2368e27e8b41b04b820ada4424615604e7783969b68110f2c14e04237081c87ceeb40aa459c3bc2a7a420800004024020e077985f42934, 0x74f4d89d8290000880e004012008148261b00bf6804047046d268410781b53f53f4faab24283d2e8098000020080880e00904c2d0178401b00a76811b0821730f12a07814c42a3825c6e0ec20721f32ed027db7d11f756d8, 0x120080e040da00980a8d82540184d15d4fca3014ab455821e9fd4c006b6b0656500a003088050079689508d8a600c00002008072e5611699613208151b02d020085311b4003542a9e5d174ada0b958b0f48495183126a9c, 0xc823605a08525c09c9dce17783969b02b026730ba2c8ae40ac000040040240e02202a100196d007d845a65ca1b000e7516d1668ec6f56c11c5d01e000004070020d81682149512e2836970f2c30640001966f05e00002022, 0x55888417800008088dc59eb4043c1580000800ae561169961320840da00980a8d800c0148dd9d5060bd3eaac0784ec158e5a6c56ce654f00a000010040120880e02602a10368005b3a0c94191b05e9f55603eb95845a6584, 0x5e0ca23959450a3141c2090812d56064948314028000040101100902a81cdc0d800c8cadf59d21f359bf27d064000020020380546c0b410a4b8178f788eb6ace85c05e000020090040700a95b1b0019142839961f9bf2da, 0x4c054030052745b0950d81685ac5d2079936fa755e91961441cb1b4fa43c17e1e507bd419000c5c0502834cc638cb1a63546b8d8178000040701100404c0545a0d82544b803611b95b402034c310216c264100a81cff02b, 0x1685ac5d20700c1470f4ee10b106750cb5b6a111d83c0000080481c0080980293a00c0546c0b42d632cb605125c0cb0fe20c4ad331088524b878c4622882a7f1195969d229a807cc4f8a1bc6295080c80000201207002022, 0x4c0149d16c02a4a86c0b42d62e9038060a387a772e910b10664dbe4fc7629f21e07187da6620c4388b11b4e6a189c194ea4761c2372e0c5a0f4000020120700261f69801712e20c4388b11b4e6a189c1313a2d8054950d8, 0xc46ba5a753e6a087b1383821e0f2da03d04a0c1f6a2507c3e420b9d5c0094000ac214940c6de25b81040001c0080081e83c04c0545a00600a5b09d0511b18970f0850645adde6858ad85c9a03e0000080481c0080f315625, 0xc0149d0151b02d0b5de92542e8128cb2d81441ca7d21e81e7531b9936fb0f283dea0e000002012070020220640980a80600a4e8b612a1b02d0b58ba40f3253f5be9d4762f48cb0a387f1062501ad3310885c3d88a20cee, 0x7a3e41f39d8822e0208001f3a3b783c21f60f8000020080240e0380280980296c274054950d81685ac5d2079d40958d9d800d3253f5be1961441ca7da88081de68102630c1e80002978ef2b410780001100903800802026, 0x2d62e903cea04ac6cec0069929fadf0cb0a20e53ed442360ac970a707a3e74703e27ee77780b809ba701e8000040100481c070050130052d84e80a92a1b02d0b58ba40f3a812b1b3b001a64a7eb7c32c288394fb512770a7, 0x120e01e01400a0980313a02a3605a16bbd24a85d0251965b0288394fa43c83a079d4c6cec4c94fd6faa20320400f450bbcd0a25b0b934a68329420200000080200903808820838c5cd301e01404c014b613a02a4a86c0b4, 0xa5c4b902501b76d9a0250005c4b95d904a000010d8d5ac5c1000000402402022038098030152543605a0052d84e8b58511977a45d1d840f326755be4fc0941cb1b4fa43ea21070700811d8e014e284028000440080201c, 0x6340541516b06a686928ba967a89c9942072d336d0320000063283900007001221a10c5f5683800001401004038024131560408ec128e02078b80504005ed305a6af2d76a165ba817481cf44e106400006ddbbb2cd013000, 0x49b41a92a7d63843ea18a406a2eb5100b966865a61420b7b6b4c8602131a5e44901000f41c000002f4c1e800004014110040380241023b04ade070070206098ab03223264c98918070f111425649b50a8327d21e1b53f319, 0x7442ea401b840e0ad0f4ea21ec711c03e0783864b9b116217b5485b1765da3e041000008028b42620e81f0000040140201c044024194fd0408ec128e01f2a651a070206c640400a02a0ab029932622148c16b070f1114256]
private def sub_c_0_10 : List Nat := [0x532de0100329fa0e05a16b08387f12b4c0842e90c8240740c8000020080880e0b4230214b592e40e0ac1d024099160aca28d524383e1760c0f982100000402402005044070104fd1685ac9723b04a380563782ac1d757ba8, 0x5601a4083a8b1b60aca280b85c8213bc1cb4db40e8501e2f743e170984d09b87278cf61bb68fcbe534220c20430ce19212042000010220382d0976a921c28821000005897680b44320901d0410000100101c01240d1d8e0, 0x900000e0324523e42d84773b8ac2380037e2b114a2a7202f9adbbf08e00001005038024021561684c48c03ea10bc4158181349f8218000040240201c00a2d0970322060b76862504c5ac429182ae1d4208ba1966e0ec207, 0x6980f01782d08e129de0e5a6da04260134010c94e2c8ad80b4000e5a6c74c260001586c425000008024818ba0560ca6722908eef14d68501e1230b9340e4329da2ad0f3a1c2380000840c16bbc1cb4db408136feb3164432, 0x6440c5a0212e255b578430800bc1e16b0eaea05d01674481c15ea2bc8c7016a2192e384ad5a899c7fc26021000088048040040140e0212e22d0818430805acab6af7502e8dc0757459e50f10f47141903de463805b5162e, 0xa010048322060840400a6345c4ab13105a11c0581f59431c4555404200002802012070041562e2c658be619e725a658470000140e004044024989712d7421e22284ac936a1506d549f5d410f1740b4000090080080e005, 0x1004b509933945c4d51b0d803742595d4502bcbe1676380558bd6409ade02754f967aa80380000800b56d641ba0b3782bd5750ec27000004028043bc48e2b02680000a010048080144c4ab17101607d650c71155500f800, 0x10028989710540558d1b83b00acff38c21e330b3a387882458e0480b60300000500802005131326c6ad056443c9f403c75d44030579b05867600380000a010048082ac0a80ab8cd82268060000080318d0071e002808824, 0x36c044c6979c90b3030e41b8d6a81a0bf75a20409000de004f476b6022000028020080240e1031b001c0f847010028989932e20a80ab1a0180d7131b049b4947831c1748642405b018000028040440080e1031b001c0f847, 0x545c4ab19326207c238070246e0ec02b3fce30878cc2cef104886a639aa8244cb32a048000050040100e009042030818d800e07da658408e02005131326558b882a02ac681909a06b898579b049b4947831c174864240ac, 0x61d7240600003808409014a5549526838000010090142060e80431a05a0b400021024050100380740d0000040040480a10363436021ed0064000010b408e07c1080000a01011002012070818320423618bb190100298d015, 0x1e02e80f800004014020210680b46c0082e20a80a838018030000020420d0168d8634c707800c090030000210180b4060000043e4560d8018c5c0fb4cb08044c68da598b235b641b8ce7736668812a9c6030477a372cc2c9, 0xc50e3091e91046170b923b084ef29b0130881980f00c00001404957532111e601e04608c000040120c809014206030d813e3fc7292d0ba01800002009038014191030180ad0c81f1753b8535a50105c41c00c00002415a19, 0xb09888b6623718d383aa1f6a055f1423b0e03809190e8dcb2c060000040880201c00a024190210240508180c1a67455a02426387c0462001a099a612e1b1886c216bc442eb119b840e0ac87b4e9dd16083bc46a05b0aced8, 0x2ae8ec7037821daa74c87c916084000020380145a0d8750104ad9412e22b80f00000a02005131024000010040120140e10302405010832019682b221e00e3604283a2d60f88c2b40482ea2c61fc4009903a8c450d3310cee, 0x9dcc70b6021c4a5c4ab01615c1d75127e7195110f0210000080e005008760a200c37051503cee2d8c709702ba7034c98c5804ca311402171887a85544464084000020080240281c044760a200c370515038b425c0ac3a907, 0xa888781200000a0240200c010028b89563fc1b4c28332ba514118000040140481c0243605a01e2d6084e8814c4a0f0261712ac4fc253a20ea1724b821000008020090244a8108ba0420000e005012010061b83b0510a2a07, 0x1c0290561420b7b6b4c8600731a5e408017e0f4171a581606c0000504208c0f00801464cd81ca0460000e0020463605a0242d608c00002038014048040184a86c0b4174460ec207c4a5c4ab0163b82b9d1075d44c713f38c, 0xda5746e80712ec70783174324e811bbc1cb4db408136feae964432048000020050440700481e014084041933948a0119aa0185c44bb1c0aba88ab1963b01b46e80772611da60f049af1057b1943259c9d3a80375091d870, 0x520d32c26a21ba01d26bc415e6158ba192ce2b02d85f05afd1f39433060b81ea1b1248729a90a591b686d2d3aa22f0408180000061e02e0000884c97627392c168000120140201b03c020b89560186a81080a326728cb1d8, 0x59018720ad375a2f01908117e0f4279837ce060006f0158066a8cb4c0e06b478c0d8cd8182032000010028220380240113a35406c1001e01408404193394063550230185c44bb9308ec64183eb450c702aa922ac658ec06d, 0x1402009030030041712ac614199452ba5103681b0000140201c01208c1080c27459d0c9aa03cc5d8c8080145c4c99ca15e8a04b99649ac71c98dd3b0155a604700fa8ac201b0400905605b36c060169d5285bc09218d, 0xb42cf6fd5c5382665480300028876018000014ab15704c058000040040318d6d00804a86c0430180000101c00a0240200c04208c0c01b2543605a16b17476015a070753bb12b1c2d85c4ab01615c1d75127e7195110f00c, 0x609e262280532cee561169961320d1bab81f00bb78de02b0e60e502e000060090040100281c044c686c6d02e25582e04026264c5a484450ba4c2bc449b7bd3e90f0da9f814cb315d6970f5cac22d32c26411f44b8019dc, 0x5d23e898d8430a17320e1e908935e2228bde9f48786d4fc2b814da596600c13c4c02fa68921765392a401800044024020050180080e31a25c1007d0d8169b40b89560b9879749853264c6423c449b7bd3e90f0da9f8575a5, 0x92ef10078000060306601303d0b034af079961c2320f4217100f000006088048042ce8794e2c89533ac0920703c000ba1772eb7940d800004edecc0170000300100900807002822c237298d6d0080d30970d81685c4ab193, 0x6d9e4078000040300200903800c0c0251d41bf0bb4c1d60b00cb6c26eb053600f59d6858abf85d26143a8fa5341e7440e55c49f0b2160210e800d8bd70e1c9da6c76d3a3f2e3762ec4910f1677440cc0f4ea996c735550a, 0x1759e4dc1d828881d0f4869d532d1c31c0229fa010110000100100c038024018750118949712a1b02d02e0fa2d7879d43a2175b6015c5803c0000481c0060087506fc2ed300c0eb058065b61375829b00b8d804a1d40785c, 0x300940f00f36c2b07534c0c01bc0982c2481d408b17014054090475d23e8ba06a3606584b8dd3b00cc782c800e0d5d442c9217e4290697fe044000020440240e0030080580c02503c03c7534c0de1d4950d81685add43a2, 0x864060000040063c06ebbca6da0409aba5910c80b8000120700b6aad5f32d8bb1901450805bbc1cba15a66172684dd60b7602e83d8a596b42c54088000120700b01804a03c08eaad5f32d8c94201e0000200900608806016, 0x2c0783a81962e0280a8125d23e8ba00b69811ec26d80d46c0cb0971ba7601981f00e0d436ba82ba05c566a90306346d1300c2b21d68692a92d019068035a8b363a6d8cd82ac8c076001c000040063c06e82cde004d5d2c8, 0x86401c000220040240e0030080300b01e01e044038b41b0ea09516b17481e7531c3b06e03aba2cf2878a248647132d3f4025d20f01781458cd301592e7782b0c6ac85983eee31ff3d11300b8000120101100201800c07811, 0x120140b00f00e5c412970c3e023128266984b87d4201320b89c8bdd0ef18cc18eb0401c000020440240e00300803c0b07503c0440392a1b02d0b5ba87442eb3c9b83b051103a1e90d3aa65a386389fa0101705804d642cc, 0x6981818c8e0158de14ca34486419c6b646b6b3e483a1b300f424b54a5e0600000200a0300e02201200c038e01588ef4c825040de14c92e16803c0a625078558ba85c8403505886a02e000060221f45d21000f00000806022, 0x1404b02c24d354193e8180000880200c00e8ef4c82502e0200502a024ba47d17401603da64a0ac96103048579025c340180d2b20aa01700003001022012070038204760940be05014020ba012d3203eb24a090a9368300b, 0xd788e9b766d74a58db58181682235795b2ac56013582b0094599d81a5e9e49981000e0000854b0200000600204407003a3b468de00b8ed20d9c9c8a43348d854c8e01f3a4dadbbf07f9b4563647427780d87cd3209410008, 0x1200c7d0752d6ea30f0cb17401b5102bdb111c03000004070038b41b0de05d87ca000400000900a07001007476e4470234532de010025d322b07ce64d2605c750bb1da1f1a624320c691b235bce4b3db080e77fa104e83f, 0x1923e4db66c7841ca04c153f65cd6e00e3482f953ba1247a4460059609a11c5694d1a115b583b6eeb9db366db0198d8a9ed34739c0680000a5c41361f04a06416617de0db34709e2684dc5ebc65826613658202e0000e00c, 0x95205000aae00200000c710020000481c0060086c05c0ea0db3c80e0000100280200e0400b0b41b04a897171c4a018a08170f8034e300d00000c0200501801c0e17104d87da6625c418871162369cd431458401a0940cbbc, 0x786e10390f69838670a38b5146cf407cd0a32b0b93401a0000100900800c0e0070440583a8d81685ac9512e03c170073a843c0d5d10cb3700ad0390fd4532ef24e14709f93c31ca3660c7285d0634e84cc9778817a9b1e9, 0x86404c000e523e05c000050040700380d020020b880a0f84668d81400001006022006028ba0120540540423849b1fe42a1e020000010030080880281c00e0249712a1b02d0b581002c0340f05c01c005d400643c0d71702f, 0x1200c0bef00145d1748082ac5c40902a02ac5c099d596659c199960501a8238130000140600703802401804027bc01600a2e8ba4041562e204815015632c5e65ce106007423c977d66584b8631ba760198f00daea0aeaba, 0x2044098130000085a0120240000684701402c09000028de00680d0000140600903801c1100203203405174010558b88126320b30bef06d84d09b817027b0b5527d997570a10995832a5db8c7b309b00680000a03002022, 0x77860c05e98040ea01980802a0a8cb0540220000601c00e03402009006008ba01377860e708f915802da62e902c004089b60ea0b98bb1902b25d0e21b32ce406e9d8066d91ae035750a9d06df9180815de8dc01600006b78, 0x800c0151b01602b1282f0784a86c1562d6170073a806a81e709831c0ef342801c2e4d0708ca0140000601c00e0240102201b46c7d174026ef0c1ce10160834c61e0224bad2ea90160000381c012030018045d346cba013, 0x789402800002014b8803000048010050060101100a0204a800e252ac8e00721e06a6e0878010000080600d03801c0481200800c050101b05ac9512e1f45d007813002ef09cce1d3169503ba8c3d51c008000120140e007, 0x18020020050240080300300000c010d8004000018020084a8020000120281b80900002c0680c0120b804800002058060000140044c80b0000051d801000004128010000140680801e028000030044b80400000602001800, 0x480100e0080581ca7200400003003aa800800]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10
private def subTree_s : CTree := (.leaf 11 11 2047 63 4367 99 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
