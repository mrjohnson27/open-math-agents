import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private def cube_s : List (Nat × Bool) := [(57, true), (29, false), (30, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, true), (58, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 486176) = true := by decide
private def sub_pt_0 : List Nat := [0x70630007a34b0007614b0005e04b, 0x4306300023063000130630000b063, 0x4506300025063000150630000d063, 0x31063000490630002906300019063, 0x7c163000700630006106300051063, 0x1c00f18b1806518b1007118b1006518b, 0xc01b28b0c00f28b1c07118b1c01718b, 0x1401b28b1401728b0c07128b0c05328b, 0x1002b38b1001b38b1c01b28b1c00f28b, 0x1807138b1806538b1801b38b1801738b, 0x4947101407148b1406548b1401748b, 0x4d8710004987100055671000496710, 0x55a710004da7100049a71000558710, 0x49e7100055c710004dc7100049c710, 0x5a471000560710004e0710004a0710, 0x5e67100056671000526710005e4710, 0x494810005aa710005e8710005a8710, 0x4d6810005d48100059481000554810, 0x4d881000498810005d681000556810, 0x49a810003da810005d881000558810, 0x3dc810005da8100055a810004da810, 0x5dc8100055c810004dc8100049c810, 0x5a481000560810004a08100049e810, 0x5a8810005e681000566810005e4810, 0x3d4910002d4910005aa810005e8810, 0x5d691000596910005d491000594910, 0x598910004989100041891000358910, 0x5da9100059a9100049a910005d8910, 0x5dc9100059c9100041c910003dc910, 0x5a4910005e0910005a0910005de910, 0x5a8910005e691000566910005e4910, 0x5a4a10005d6a10005aa910005e8910, 0x5aaa10005e6a1000566a10005e4a10, 0x5e6b1000566b10005e4b10004a0b10, 0x59ac10004dac100049ac10005aab10, 0x5a4c10005e0c10004a0c10005dac10, 0x5aac10005e6c1000566c10005e4c10, 0x5e4d10005a4d10004ded100049ed10, 0x4dee10005aad10005e6d1000566d10, 0x5e0e1000560e10004e0e10004a0e10, 0x5e6e1000566e10005e4e10005a4e10, 0x5a5010005e4f10005a4f10005aae10, 0x5ab010005e701000567010005e5010, 0x454618002d4618005ab410005e9310, 0x5d46180059461800554618004d4618, 0x458618005d66180059661800456618, 0x45a618005d861800598618004d8618, 0x4dc6180045c6180041c618003dc618, 0x45e618005dc6180059c6180055c618, 0x5e0618005a0618004606180059e618, 0x56661800526618005e4618005a4618, 0x5e8618005a861800568618005e6618, 0x55481800454818002d4818005aa618, 0x45881800456818005d481800594818, 0x45c8180041c818003dc8180045a818, 0x4608180045e8180055c818004dc818, 0x526818005e4818005a4818005a0818, 0x5a881800568818005e681800566818, 0x3d4918002d4918005aa818005e8818, 0x456918005d49180059491800454918, 0x45a918005d89180059891800458918, 0x59c9180045c918003dc918005da918, 0x5a0918004609180045e918005dc918, 0x526918005e4918005a4918005e0918, 0x5a891800568918005e691800566918, 0x596a1800456a18005aa918005e8918, 0x5e6a1800566a180059ea18005d6a18, 0x45ed1800460c180045ac1800460b18, 0x460e180059ee18004dee180045ee18, 0x569318005aae18005e0e18004e0e18, 0x49452000454520005ab418005e9318, 0x498520004585200049652000456520, 0x49c5200045c5200049a5200045a520, 0x4a0520004605200049e5200045e520, 0x56652000526520005e4520005a4520, 0x5e8520005a852000568520005e6520, 0x5547200049472000454720005aa520, 0x498720004587200049672000456720, 0x49c7200045c7200049a7200045a720, 0x4607200049e7200045e720004dc720, 0x526720005e4720005a4720004a0720, 0x5a872000568720005e672000566720, 0x51492000454920005aa720005e8720, 0x45c9200045a9200045892000456920, 0x51e9200045e9200051c9200049c920, 0x5e4920005a49200052092000460920, 0x568920005e69200056692000526920, 0x456a20005aa920005e8920005a8920, 0x49ea200045ea2000556a2000496a20, 0x45ac2000460b20005e4a200051ea20, 0x560c2000460c20004dac200049ac20, 0x49ed200045ed2000568c2000526c20, 0x49ee200045ee2000568d2000526d20, 0x560e20004a0e2000460e20004dee20, 0x568e2000566e2000526e20005e4e20, 0x5ab420005e93200056932000527020, 0x554628004d46280049462800454628, 0x556628004d66280049662800456628, 0x45c6280045a6280049862800458628, 0x59c6280051c628004dc6280049c628, 0x5a4628004606280049e6280045e628, 0x5e66280056662800526628005e4628, 0x5aa628005e8628005a862800568628, 0x456828004d48280049482800454828, 0x45a828004988280045882800496828, 0x49c8280045c828004da8280049a828, 0x49e8280045e828005dc8280059c828, 0x5e4828005a4828004a082800460828, 0x568828005e68280056682800526828, 0x456a28005aa828005e8828005a8828, 0x4dea280045ea2800556a2800496a28, 0x568a28005e6a28005e4a28005a4a28, 0x5a4b28004a0b2800460b28005e8a28, 0x49ac280045ac28005aab28005e8b28, 0x5a4c2800460c280055ac28004dac28, 0x5e8c28005a8c2800526c28005e4c28, 0x5e4d28005a4d280049ed280045ed28, 0x5e8d28005a8d2800568d2800526d28, 0x4a0e2800460e280049ee280045ee28, 0x5e4e28005a4e28005e0e2800520e28, 0x5a8e2800568e2800566e2800526e28, 0x5e5028005e4f28005a4f28005e8e28, 0x5e932800569328005e9028005a9028, 0x49473000454730002d4730005ab428, 0x556730004d673000456730004d4730, 0x45a730004987300045873000596730, 0x55c730004dc7300049c7300045c730, 0x49e7300045e730005dc7300059c730, 0x5a4730004e073000460730004de730, 0x5e67300056673000526730005e4730, 0x5aa730005e8730005a873000568730, 0x596a3000556a3000496a3000456a30, 0x5dea300049ea300045ea30005d6a30, 0x5e6a3000566a30005e4a30005a4a30, 0x566b3000460b30005aaa30005a8a30, 0x49ac300045ac30005aab30005e6b30, 0x5e4c30005a4c3000460c30004dac30, 0x5aac30005e6c3000566c3000526c30, 0x5a4d30004ded300049ed300045ed30, 0x568d30005e6d3000566d30005e4d30, 0x460e300049ee300045ee30005aad30, 0x566e30005e4e30005a4e30004e0e30, 0x5aae30005e8e30005a8e30005e6e30, 0x5aaf30005e6f30005e4f30005a4f30, 0x569330005e7030005e5030005a5030, 0x496a3800456a38005ab430005e9330, 0x4dea380049ea380045ea3800556a38, 0x566a38005e4a38005a4a380055ea38, 0x5e4b38005a4b38004a0b3800460b38, 0x4dac380049ac380045ac3800566b38, 0x5a4c3800560c38004a0c3800460c38, 0x49ed380045ed3800566c38005e4c38, 0x566d38005e4d38005a4d380055ed38, 0x4a0e3800460e380049ee380045ee38, 0x566e38005a4e3800560e38004e0e38, 0x5e5038005a5038005e4f38005a4f38, 0x456a40005ab438005e933800569338, 0x45ea4000596a4000556a4000496a40, 0x5a4a40005dea40004dea400049ea40, 0x5aaa40005e6a4000566a40005e4a40, 0x5aab40005e6b4000566b4000460b40, 0x59ac400055ac40004dac400045ac40, 0x5e4c40005a4c4000560c4000460c40, 0x45ed40005aac40005e6c4000566c40, 0x5a4d400059ed40004ded400049ed40, 0x5aad40005e6d4000566d40005e4d40, 0x59ee40004dee400049ee400045ee40, 0x560e40004e0e40004a0e4000460e40, 0x566e40005e4e40005a4e40005a0e40, 0x5e4f40005a4f40005aae40005e6e40, 0x5e5040005a5040005aaf40005e6f40, 0x456a48005ab440005e934000569340, 0x51ea480045ea48005d6a4800596a48, 0x5e8a48005a8a48005dea480059ea48, 0x5dac480045ac48005e8b4800460b48, 0x45ed48005e8c48005a8c4800460c48, 0x5a8d4800568d48005ded480059ed48, 0x59ee480051ee480045ee48005e8d48, 0x5a4e48005e0e4800460e48005dee48, 0x5a8f48005a4f48005e8e48005a8e48, 0x5e934800569348005a9048005a5048, 0x566b50005e4b50005a4b50005ab448, 0x5aab50005e8b50005a8b5000568b50, 0x5e6f5000566f50005e4f50005a4f50, 0x5aaf50005e8f50005a8f5000568f50, 0x5e5058005a5058005ab45000569350, 0x5a905800569058005e705800567058, 0x5e935800569358005ab058005e9058, 0x526d60005e4d60005a4d60005ab458, 0x5a8d6000568d60005e6d6000566d60, 0x5e5060005a5060005aad60005e8d60, 0x5a906000569060005e706000567060, 0x5ab460005e936000569360005e9060, 0x566f6800526f68005e4f68005a4f68, 0x5e8f68005a8f6800568f68005e6f68, 0x5ab468005e936800569368005aaf68, 0x566f7000526f70005e4f70005a4f70, 0x5aaf70005a8f7000568f70005e6f70, 0x56707000527070005e5070005a5070, 0x5e9070005a907000569070005e7070, 0x5e9378005ab470005e937000569370, 0x5ab480005e938000569380005ab478, 0xb1062010a9062010a10620109906201, 0xa9462010a146201099462010b906201, 0xa188201099882010b9462010b146201, 0xb4e22010b9882010b1882010a988201, 0xbd483010b4c83010bda22010bd62201, 0xa1ca301099ca301091ca3010bd88301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xbd4a3010b4ca3010ac8a3010a48a301, 0xac8e3010a48e30109c8e3010bd8a301, 0x9a0c4010bd8e3010bd4e3010b4ce301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb4d04010bd8c4010bd4c4010b4cc401, 0x9a4e5010924e5010bd904010bd50401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb4ce5010ac8e5010a48e50109c8e501, 0xa49250109c925010bd8e5010bd4e501, 0xbd925010bd525010b4d25010ac92501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0xbd906010bd506010b4d06010ac90601, 0xb4d26010ac926010a49260109c92601, 0x9a50701092507010bd926010bd52601, 0xba507010b2507010aa507010a250701, 0xb4d07010ac907010a49070109c90701, 0xa49270109c927010bd907010bd50701, 0xbd927010bd527010b4d27010ac92701, 0xb4d28010ac928010a49280109c92801, 0x6a88311062883110bd928010bd52801, 0x6ac8311062c83110828831107288311, 0x73483110730831107ac8311072c8311, 0x728a31106a8a3110628a31108348311, 0x72ca31106aca311062ca3110828a311, 0x83ca3110834a3110734a3110730a311, 0xa3163110a394311073543110a314311, 0xa41a3110a3d83110a3d63110a396311, 0x828c4110728c41106a8c4110628c411, 0x730c41107acc411072cc411062cc411, 0x834c4110734c4110ab0c41107b0c411, 0x735441109b1441107314411083cc411, 0x9b5641109c144110b39441109b94411, 0x73145110b39a4110abd84110b398411, 0xbb145110b3145110ab1451109b14511, 0xbb5451109b545110835451107354511, 0xbb945110b3945110ab9451109b94511, 0x7b165110bc145110ac1451109c14511, 0xa3d651109bd6511073565110b316511, 0xabd85110bb985110b3985110ab98511, 0x73146110b41a5110bb9a5110b39a511, 0x8354611073546110ab146110a314611, 0x7b166110a4146110a3946110a354611, 0xa3d66110a3966110a3566110a316611, 0xa41e6110a39a6110a3d86110a398611, 0x73544190bb1441909b1441907314419, 0x9b944190ab5441909b5441908354419, 0x7b16419073164190ac144190ab94419, 0x9b56419073564190b31641909b16419, 0xbbd64190b3d64190bb564190b356419, 0xbb9a4190b39a4190b3984190ab98419, 0x628e5190bc1e4190b4da4190b41a419, 0x62ce5190828e5190728e51906a8e519, 0x730e51907ace519072ce51906ace519, 0x83ce5190834e5190734e51907b0e519, 0x73545190b3145190ab1451907314519, 0xab945190ab5451909b5451908354519, 0x9b1651907b165190731651909c14519, 0x9b965190ab5651909b5651907356519, 0xabd85190ab985190abd65190ab96519, 0xb314719073147190ac1e5190ab9a519, 0xab5471909b547190835471907354719, 0xb3947190ab947190a39471909b94719, 0xac147190a41471909c147190bb94719, 0x735671909b1671907b1671907316719, 0xab9871909b967190b3567190ab56719, 0xab9a7190abd87190bb987190b398719, 0x729062106a90621062906210b41a719, 0x72d062106ad0621062d062108290621, 0x735062107b106210731062107ad0621, 0xbb1462107314621083d062108350621, 0xbb946210bb546210835462107354621, 0xbb1662107b16621073166210bc14621, 0xbc1a6210bb9a6210bbd862107356621, 0xbb14821073148210bc1e6210b41e621, 0x731682109b948210835482107354821, 0xbb568210b3568210735682107b16821, 0xab988210bbd68210b3d68210b396821, 0xbbd88210b3d88210bb988210b398821, 0xbc1e8210bc1a8210bb9a8210b39a821, 0x82927290729272906a9272906292729, 0x7ad2729072d272906ad2729062d2729, 0x83527290735272907b1272907312729, 0xbb147290b31472907314729083d2729, 0xbb547290b3547290835472907354729, 0x73167290b4147290bb947290b394729, 0xb3967290bb567290735672907b16729, 0xb39a7290b3d87290b3987290bb96729, 0xbc1e7290b41e7290bc1a7290bb9a729, 0x73549290ab1492909b1492907314929, 0x9b949290ab5492909b5492908354929, 0x73169290ac1492909c149290ab94929, 0x9b569290735692909b1692907b16929, 0xab9a9290abd89290ab9892909b96929, 0x629283109c1e9290ac1a92909c1a929, 0x62d2831082928310729283106a92831, 0x731283107ad2831072d283106ad2831, 0x83d2831083528310735283107b12831, 0x8354831073548310a31483107314831, 0x7b16831073168310a4148310a394831, 0xa3968310a356831073568310a316831, 0x73149310a39a8310a3d88310a3d6831, 0x8354931073549310ab1493109b14931, 0xab9493109b949310ab5493109b54931, 0x73169310ac1493109c1493109414931, 0x9356931073569310931693107b16931, 0x93d89310ab989310939893109b56931, 0x941a9310ab9a9310939a9310abd8931, 0x729283906a92839062928390941e931, 0x72d283906ad2839062d283908292839, 0x735283907b128390731283907ad2839, 0xa31483907314839083d283908352839, 0x8354839073548390bb148390b314839, 0xbb948390a3948390bb548390a354839, 0xb31683907b16839073168390a414839, 0xb3568390a356839073568390bb16839, 0xb3d68390bb968390b3968390a396839, 0xbb988390b3988390a3988390bbd6839, 0xb39a8390a39a8390b3d88390a3d8839, 0xbc1e8390b41e8390bc1a8390bb9a839, 0x83549390735493909b1493907314939, 0x9c1493909b949390ab5493909b54939, 0x9b1693907b16939073169390ac14939, 0xabd89390ab9893909b9693909b56939, 0xbc1e9390ac1a9390ab9a9390b3d8939, 0x73549410ab1494109b1494107314941, 0x9b949410ab5494109b5494108354941, 0x73169410ac1494109c149410ab94941, 0x735694109b169410931694107b16941, 0xab9894109bd694109b9694109b56941, 0x421020941a9410ab9a9410abd8941, 0x621020005a102000521020004a102, 0x5b902000539020004b9020006a102, 0x541020004c1020006b90200063902, 0x6e1020006d902000649020005c102, 0x5a182000521820004a18200042182, 0x4b182000431820006a18200062182, 0x6b182000631820005b18200053182, 0x639820005b982000539820004b982, 0x649820005c182000541820004c182, 0x5ba0200053a020004ba020006e182, 0x64a02000542020006ba0200063a02, 0x53b020004bb020006e2020006da02, 0x4c3020006bb0200063b020005bb02, 0x6e30200064b020005c30200054302, 0x6db8200064b820005c38200054382, 0x5210a0004a10a0004210a0006e382, 0x4290a0006a10a0006210a0005a10a, 0x6290a0005a90a0005290a0004a90a, 0x5c10a0005410a0004c10a0006a90a, 0x4218a0006e10a0006d90a0006490a, 0x6218a0005a18a0005218a0004a18a, 0x5c18a0005418a0004c18a0006a18a, 0x5420a0004c20a0006e18a0006498a, 0x4c28a0006e20a0006da0a00064a0a, 0x6da8a00064a8a0005c28a0005428a, 0x5c38a0005438a0004c38a0006e28a, 0x6da120005c2120006e38a00064b8a, 0x5c292000542920004c2920006e212, 0x5c3920006e2920006da9200064a92, 0x5c21a0006e3920006db9200064b92, 0x6e31a0006db1a0006e21a0006da1a, 0x6e39a0006db9a00064b9a0005c39a, 0x64ba20005c3a2000543a20004c3a2, 0x53b2a0004bb2a0006e3a20006dba2, 0x5c32a0006bb2a00063b2a0005bb2a, 0x543aa0006e32a0006db2a00064b2a, 0x6e3aa0006dbaa00064baa0005c3aa, 0x64bb20005c3b2000543b20004c3b2, 0x240000000c0006e3b20006dbb2, 0x840000006c000000540000003c, 0xcc000000c4000000b40000009c, 0xf4000000ec000000e4000000d4, 0x10140000100400000ffc00000ff4, 0x1054000010440000102c0000101c, 0x107c00001074000010640000105c, 0x10b4000010a40000108c00001084, 0x1104000010e4000010dc000010c4, 0x113c00001124000011140000110c, 0x11740000116c0000115400001144, 0x119c000011940000118c00001184, 0x12240000121c00001214000011ac, 0x126c000012640000124c00001234, 0x128c000012840000127c00001274, 0x12b4000012ac0000129c00001294, 0x1324000012d4000012cc000012c4, 0x13440000133c000013340000132c, 0x136c0000135c000013540000134c, 0x23d000000f5000000ee000001cd, 0x31d0000038d000002ad0000015d, 0x1d5000003fd]
private def sub_c_0_0 : List Nat := [0x2b03fd968ff0017af1f5f11937caf9dee0018f8951956a97b4006370b838998dec0017af1de3cbe17ac005ebc778f2f7deb0017af1d638bdd7ac005ebc758e2f6deb0018e71adebbd97ac00639c6b7aef5800c738e85ae3f, 0xc80e3320a0b668520c0149710d6556e42000e05b7a0bc82000ae904655900005ebc7d8df1b5f1be57cef6929bdccc5a103c692329b93541ff7c057041672e303edf00017bdc620a290cd2f80002bc415955ef0018df1f079, 0xc84001a135f1fd7c00063ec6e4a6f65f01c6174d8332bd8002f5e3ec6f8d894df1be57cef6df06e2de0ab8ca692d0d9903dc84ce321b8c0f9902f80000849c905e40668dbca4180292e21acaadc860031f63707a55c56840, 0x17af1f5f1be57cefa5f62537b2fc37f2ae3fef836c254656f6b7e66f7b998e4270d91157b8708652906335bd8001bf36c70c185571b6728cbdaead3200df5a3a0c48cd799a197c879100036e6a056721800082828a4334, 0x17af1b638c7d8d5bf8ff70cd06f8df2672caf24b8567ed840edf332adc9bf0e61928299eb512900740027271ee116995ac90dbd03649000d419985fc900031bb316841701e386c8e000309b61d2cbf23000658cd864e45, 0x366cbdc2919288cef2500003ada9a3ad32b2df7240ccc940031b637682075c385c1c4ce99885d3da6bdc4b626c29c80e800c6ed04db81d0b83899881d0018d9a09b76d4d7d57b7f70c3fdb601d0c4ce02f07a70ae3d3901d, 0x828299a36fc98cbcf636a68e56473358c88001a127370e46725b476766c8a2385c98001af34120792c005ebc6f8faf8df2be77b322df4bec172fc37f0f03fef836c254656f6b7e66f7b99ee46c8e10505273668dbf251ec, 0xc6f7af1f5f1be57cef6645c94d4ef7342079911ad5ed692329b90ffc9ae303edefc88001ad35308282939def668dbca497f712d6156e4d0017af1be3ebe37caf9decc8b929a9dee6840f02eb7f0f03fdb612a32acf722646, 0x41051820333c94002f5e37c7d7c6f95f3bd991725353bdcd081e644c9d93dbf8781fedb09519566f910000e3360d2727800c6f8daf5e3ebe37caf9decc8b9119c8aec94d4ef7342078d6af6b49194dc87fe4dbdee3327000, 0xca4cb728800c6ed7c20a0a65edbcf636c5a81e5c5e520001050532a65edbcf6b5e682d8cae2d31a37b9c035269439728800c6e171c2b873643a9a0e500018dc3c38d6b641af734cc9e0032538555ce190594966810b27000, 0xca2e20a4041414cd329000c9f941c1e510828288d334682d32f735b1fee5b291b2ca6e0b2880055c6c8d9b6f6d8570ce352ca6001ac3852fc5fc71b3cca400328383082ca9979ec2567adb2b586c6524d8dee6b5945a50e6, 0xca00031bdee6c67adb10c9ca8173283876e6abd03374ca0003295ee6c67adb135b1fee0dcb39408282969b2f668dbca40e9ca2d39396540018dcd93870b8e0dcb04141594d9a6530017b9b19eb6c4d6c7fb8f7049c8d9650, 0xc9edc42e65270edfda0b4c3641887f9b7656df9b612c330d4327800c9f94327800ca0d308d34bca4e0c20b2f6547b0f59486cb945396500018dc2e0ea70f94800636bdcd6db18ff3d6d8b29653ca0469978ae082ce5c8042, 0xb8dfc3c37ec9ccf7286510c26d47432fca600199360c82e19058424e49cda8b8e28eb4d9e36b2347b597e510018def5e36c7d93db885cca4e1dbfb41698abc310ff36f7c5c3339656df9b636abe5925b0995be794000637, 0xbf0dfc3c0ff6fc6546536066594f2833dc94e1728aaf36a181c3b9565e391a6b3b4e65fdaeb345a6915be5ec000e19059496a3944006376c0171bf8786fd9432a386ca282ca4b51ca0000da8601d0cbf2a000c6ecc9b0353, 0x6d97c9cb5f60ba38d995f60018fb1b143ca393957339664d60575f42ff7d800334654342fa000c7d8dca185cca26d4303624165259a5f20018faf95f10018faf5df1bd6002f5e3ec6f7c6f95f3be97daf6645c88651a985c, 0x4e21059a32f2fecec8c11969d95c00637c6ccb2f635b0f17d82e35372ce0c2e8e36722b821e44ca795597b6269c8288c3346765ff2b0006c2d893965500066cdb1306a394c0019825a6cda86440018fb1bdec6c050dad878, 0x781e1c86560018d9965f6bd995b2be58ca37c957b4270e9cc21b626727b325361bec0031bdec6597db2be566b61e1c2390c8994db0b624e2105c3b6303acbcdb91868f96000637658d6c3c35372ce0f226536c3955b120a, 0xc778e31ab5b2aee11c8360c8994db0b622909c5b183ebe8cbd9a34e4143388c37168e0a1a901e03c0031b04107cce01f000c7d7d8a1942708e41a79571c6329b6e570018df1f32cbec0f0a1e56708d3c718ca6db7d800637, 0xc6cce99c0adcb20031f636cb0d6cab9ec3d6db199363690dac9794acb22b59c0aebe4cd5b8a0ccb000195334206338cd6416a4dc557e590018d9b0e55c94ce59d33215c66c98334cb00031b20b290cd0208426759100063e, 0xbd97db2bb5b2ae07b273427077c99d659c94d872c3624165259a01e0004bcf69b53d97d1953486d790481e580018f9ad957c88d8b2c64ebe84c097b6cc9c0031b65915cce7253613d8db2f9396c9d93800637c9c17727000, 0xc9c0031bdec6b682d393346c27adb1a736844bd9633d0f0329c185c36add322000c6f7b1ad81ecaad8997a0b4e4cd2f932c67a1e08cb4d4e6d8efb05c1c6e5af900070ee14d95f60009cb2218069a4648c33cbe40031f636, 0xbd8ce5968431c6d8dc3b8636996000636674ce020657000d6f2736141195f27000c6d95d9d33808195c00637c6c1e02e38636aabda136c70e10cdb3396b2100a2b33cae0031b9ecc9ccc5b6078c9c0031be5836acb1c305c, 0x6c396b2d85d1c6cb6f9000c7cd69cb157cb6001c338536396800637bd8d6d046570f0e0dcb371cb19232d12b3d8cd1b619acb00031be3dc737b1ade570f0e59040400bacb9c31b655cdb1ca3733da329b5b4803396800636, 0x82e432f000c6e1e32e800c9c6db2306165ed3d39b8769c39f2e0006c4e18db6580018dc2ee4e0018db1bdec6b77cb2c8ae0f0ce42164472c1802e386be40031b637cb22b99c8610bae1b22000c6f7b1ad81ebe591327658, 0xcbe66d9a374194cf5a7948cbe002f93846c17b327658cb807997e5f194341ba65f000e11b064ecb0d6d9eb4f2ae52139b346c6e3dc3b4e414914673716f99201415a662cd43165f0018e31d8280500031f1572ae0032ce5d, 0xc7c508a1000c6e0f42eb84cc4001c266165b958650e36db97c0001ebd8d6ef93846c197f3066165a2bb2e8ca1c6e432c27370e189b8a0a6e86d874b2fbe40031b33acc20031b339cc0002f93607097b1ad81ec9d9632e65e, 0x18f8a19430017b2f5df103d7cb2fa05cc97d73066165b7df328aebf0d0afa6661c6e0dad65b2ba4bdb401e0018dc2e6660018dc1e6650018dc1ee640017c80f5ecbd77c72fe62bf198c655f5bef97c0033d69e50b31800, 0xcca509965f20017b00f0ff6b77cb33b4fcca5099601e0017caf601e1fed6c6536d1c797f2cb316597d097b6865e41733800ccb999c565f0017b00f0ff6b650d02e646db98330b2dccc38f328ae706d69a15f42ba4bdb45f2, 0x68407af66696e4d81c86620bf919c8b925a6575b4b936facd01419c488ddb34800ccf985a781ebd81ef340e30bee4734800ccf9843db67659965a7b426a8e2af7b683d87b4979b56caca9c0a71232d3734000c6cce333800, 0xcdc001c15f45a8414ae32f6a47b5a0b653d866dba1956883307336ecdc001afb83cd57d335ad420ae399783fcd833594b2e2579b40036e66639895b2ecd8001c0b6f28e825a966b0006d474b2fcd400196659ccf986f934f, 0x2fc603386715a8571c73707040fd03b330f000335e417139c4001b565e3a08cb3bce00031f637c6c1e59d3390f00f1c18620b8d7c5715866ecb47fe6acdb9b902b756e89112320b6f8e056a66f0019b9b78d065e7b4cdb65, 0x6d0cbcae919668d352203f6eccb8d9e69000dcb233920f85756ab2a668da5c9b7d2329101419c6ec6cc2fb2ecd20003c656cac002f932ccd21e0abb906740031f636c6e1e4ac339674cb59b83c0f02bafa35f70618b37b59, 0xc21ed9532e2579c8002d45aad9dc8b697266cb388001c797f3780067595af934f68407af63726c0e4071e69cdeb55b439236d9a4003726d2e4dbe828338d4f37800720d81b934f6859a73007e15cda5c9b7d71e7b41419c, 0x25ee0dc53691d21f9956600c2ce800105ce8cbd9512fcec001a7b42ce4e0f39ad420ad9dc8e7465f7bd953542563999de750001f457660ce8001b439236b9cc006716d0e48f69b56d21fb306727159c8002ae1d2e45ac102, 0x6c0dcb2c65e4e79090536371ecd32634e67a5fc9833b65e463260006699a72636f36c3a597e4c00193169b2f6d47af260006687b4ce32f1d2465b7b3b2b85fdab66900007af65f2684d3d9d656cd39bf3ae766d0e4b399ed, 0x6b63fdb93600339872cb2cc9c55f2c3906fc828a43340320000f5ec674d6c7fb72cbae41bf64c1c793b3032d15c10db1b8f69d9a4f69eb6d4d1c0c8190018e71e819032001b132fc848288c3346765ff348006b7975bf390, 0x55c7b4ce1b265ed480c12c6df920658180018e71e818030001b0b63bed7d80035bcbae1539362c88e1b2c36c3da6d4cd363706cd021a0c25ecd5ac145c980000c81ebd998733e57cc8d6c7fb72c9c17dc2b3a00007af633a, 0x702ca8800180007b72adf33297cc0035bcbae0cd992d3d8d61b1642cde003262ae70c9c9b0df63669cd9934d1cd9a4005ec6b63fc0f33acbadf9b9019c9d931573864e4109b09b36d97d939b4d71c3980c36b6904040c000, 0x2bcca80f000bd99833087e6d2cdc570186fae3d0383f6665fd95334208665b40190000780c8182879919b818000ce80c81ebd97aef8b5b1ff975b937e0319819b8aecd238f3333270610db1e6f6c3956f9b6a68e9c8db130, 0x7217bd6a3677226cda1b3a001987300ae0fd901c9b530c4ce800661cc02b80c5ec1c7999a1b830fcda40cb88366d90f6b6865e4100c800686cdf30e6015c062f601903cda19d1304e2ca9a711a032001b438136cce800104, 0x3319a400661ccb9800c5ec66e50f2b01970997dc536d0c4325c4b777261f9afe735a8e39be2070320019be60bd80659d3687257cd57360686d99c89022b67b594b690f4064003687246daf9800030db464e61cc02baf633a, 0xcacce9b4653cbee2831673726d7c3f33a00194c650e36db94c0034365b94f29800cc39580ce65cc02b80c66967438f3334365ae0f2990465ece80036d67432996b3a0019872b0190317b1c265f5a99c5b6b67194325a1b7c, 0x260cf198653674001a032a25d94c00019cc8e100c65f1c599dc507b285915bd37948ace800018bd97aef8e60cc22bb3281967450d02b2dbeb7d2fbdf81c7999c1b5acba1fb201806d3905b435936806400019cc3997305ec, 0x6d0de8cb675000ce9aa5ec6d0067320186dae4864b78ce63a334e59c8aca8a11306cd9a4006650c0d9995130cd20000ce647097b1b4018674db5c90ca68666cf63670f799f32b8a55f9cc300e8712e4dafb646684183f271, 0x18e71d81702e003326590fa1f332b90cd20000ce64bd8da19d64e7257cd570616c0d0dc89021d21ed94b2a65c4ad9d000bd8da00ce64030e119d669cbe38b33e596f01ec64b67cea7b1a1b3a0017b1b3b6d6f238daa5ef, 0xbae116a15e20ada9aa3433646632183c000e19ba204cee0008234e20ae3cae334be833dbf6760018df2385c70c0f1af9040f8d019512e0780000c019c9cdb464b3acc97b1b03435a99c482b67722dc59505f02e4ad94e75, 0xc7609c13800cca50b22b390000600ce4e6da3259d664bd99d4f61b66ceb5169b8f6d2e4cf685dc8a50b2035f0ba00332b5f6c990138b530781882e800c6d8dcdbb39c8e3a99583c67010056e53208d7f3b14a66c33da8e77, 0x70846882b4369c66103b546ee578969b7668cc06583f6524b400019cc809dc233acd206332942672cd9b68e26b45799533419e174000196759a732018bd9939b68c90bacbc82371672d7dc82d420ad9dc8b4304e09c00638, 0xa157b6a6e86cd0337304e0000c5ecbd77c40ce6404e3f83c6627217e19cdf7bea06400019cc8062f633acd209dc205d7159147167104e002f63845a8d9c0c38a6bee387136d192df096b2f6547b0af3436a832b22800, 0x6b63fc0c0fe720d81c26584e6e1c0e8c96e2df8750ca69c074005ec032d6c7f8181fce41c2360cb09cefb38771ed8f2f0275a60a1578ea6de075031b36e607400371414dd19a2ae290511ac02800009db8b94414ab9ba027, 0xba0001381d0337b32c2726c2e14d9828000076f60196b63fc0c0fe1c4e59b88e3c9ccc996e60cc22bb37e55260ca99a0cf04e002f60196b63fc0c0fe708d81c801d1c793996e60cc22b821b4e234cbd9513003a002f6019, 0xcbd9512b1c60002e81d4e4062f60196b63f813df64e6e39c1b8555c3fc1436c0bf983308620f4dc1b5a09338dd1bf0ca1920000c5ec032d6c7f02703a9cafb273706e15570ff050db1990420bf99f280c96e833ccd32f, 0x3a05db1386cb4ab8dae576e39300b80004e0740c5ec032d6c7f27270b7d957273706e382e81719399d94b390842bb30017000076f60196b63fc0c0fe1c6ce4ace416dedf867b390017b00cb5b1fe0607f5f4668df867b39, 0x317b00cb5b1fc3fc0bb966e409c0eb6270c6d5578e8be0db1c39ec6c395d04060086cab30130080d65999450500001381dbd8065ad8ff0303f81436c02ed853965770d95157371c9805c00018bd8065ad8fe1fe0a1b6027, 0x327b00e80002ed140c80002ecf80c000bd80600cb5b1fc3fc0e82702edc9cb0284e482efb27371c17720e516e8d45698ca28ee559e0ea02e002f60196b60a01381d4e57d939df00303f87f81772c6d47465465f9642e800, 0x5a832b32942be59872cb3619e8119a36d6f257b271986a83f8003426be410650000bada4649ec032da0818c9000da42e8286ce4046480002ed182e80003ada0139ec2040a00e80002ed10140006d0d9cf6027000b5082b67, 0x6eace4ca33900005d9f339252d4daae666ff975be33a2b4dc0db862660ce40032b6a41899d000c7c4a49480002ecf9b235fcbadff333766a6ce43f15f656ce4003706f66c9a41b0bdace400661cce1ec7f8000f07b00cb68, 0x70c9c5a538571cce59d2d45a6e41b8395412399a8947292cf19c80002f999c333e252dff2eb4c6df9ad04b2a674dc1ba8ae2b4653303550f2915bf33a0018dc3c87900005dbfe5d698e1938b8e694d7d9f119200dbd048cb, 0x5d9f35f252d30802d45a6d299db9072a514a30e9678d100035f36acbc94b8e6745159de701c8cf5a7b6e2b082103b7e6ea6519d000c7c560ac000656d481fa07666db9be2ae48cd659a17f6740000be666ff975afb4c, 0x70d98195b301d01803c94a674d75a20e4200e15b70cb40ecd1b815c6720000bb4a676515a20003da071b633436c66cccb776740031ae3ec700700e00002f999bfe5d698cf9afb3936a1832a32f674d11aea71694e1472339, 0xfcd7cdae54252cbda7919ce0d34a293100018332e66cc850d9bb2d40b7d1b69802fd9773835f6c400330330cc84c59d000262cbd9512e2620007434269e4c48c8e9ce0d35c49452620000be6667cd31bfe5d6729cc21b4b, 0xce732e660c04c595b3acacd8dc9b4e7121fb3535f26200030665ccd959c987e6bee40dae5465ed3c8c90569ad7538b6300018332e66cc850d9bb2d6b28173536d6bf9759d00002e1819ce65cccce9b1656262e4da0b46, 0x6ab7ac006656a4d8f3214366ecb502e416e8db505a4648a3403c65d680df1af9ed336b4db5b63000cac57352ccb959c93935aab4dafb9071cd8d9e34e2bc81da8b7c48cd8c00352656416f7b2f654d64f6b4107e81f36363, 0x5da637f70c9cf2eb5f67200333339cca4c5b1debcace49c9ad55a6571c839171cd473a32a20ad3da70cf03edf065a4448aca5bb85f07f98098800c6b8fb1e01f03e00332143cc0cdd968ae40b7d1ba3753005f923245, 0x6d03ff32b646c6e49c0e5f4e3939a75eb2303f800660cc2cb4571306557ac0066536c6d32fb8a7264c480b630019989886255f98195b306c66dd9ce64cace4b34b2a65e4b898800661983331b755ece732e64195959c9363, 0x4e69c5c75f100199f30df17081e43db9220ad3939a7171d7c400017cc39932bb4c6fed293987971cdc880641be2000d792966c33cca374be00032cb2f208dbc67b3625255db45ec0017c9a7b630001e06481d1fc0a1b3ad4, 0x66c509c80790f6e449680019e671a8b6f6e0d48ae5f100005f2cb2f2357b2f8b8168c6dc968cf338d45b83522b84b400017cc2cfb323840f399c3db67cb2cd9be14225ae389680002f99f30df135ecf9a3664cc46dc3db89, 0xc90dc9a30002ba415c834600005c94b456544bda280002f964969edbd8ca897b36334dbef834635e651ba12d000344753706a4572f800002e4b4f691abe0d1af600002f96733e6165e46af65f067cd1896e6436f9382fdf1, 0x5f2ce6125acb094b3ebe5991a7b45232d35a35f4be2417313905aa55db4b9336e4b400017cc2cfb325f26597b03cb92cd193af880002ecfb32384cc4d81c85f32af7b000017252cfb3212f68cd75b7b6828834103078, 0x6b251ef980002ed2af880002ed2c7f0000f0074648fe3da065b42d46ced8c8d104be3994a1661cb2cd9020cf6dade59a64e330579aa01d000e0da3131be2001afe61ccf964968790f66d5c732fcae3a19634f252415b4346, 0x65e7b0f5b6bbea0007f5f57081e43eb8b65e9c4f61eb6cb7d4005f51fc06139042716ca9978792927b0f5e5b6d66bd6ab6cbea0007f37f0f2dc9c220b4e41099a5f170acbca49ec3d77cdb58e55aab4da0b8e4e77d400387, 0xc8a0000be66724b533a131becca99795ebeedb5bf8eabe0e4d6a95c6bee39be3526b2d1414b57cdd7e00063ac780a414800cccdb498b4369e7b0755f06cee4ccaad56aed7c94df700046882b4fbec0007f5f55a8b4dc2042, 0xbea00332942be599d9b35a07f7c198651000cbcf61eb6cae119515e5a8e00d8e4c6cd994a15f2ccecd9ad5f04188119837b0bc571ace50000e116a380654579a2b5a25b9972f931bf0d37228e56b39300017e2b8cedc98e5, 0x6ff9a00064f20d9680038e4e793f27800ccf95c2fb85cb0003270795a8dfdc8e64ca2d0f2a8000be39994b2e1c7944005f5cc99a5c232a65e38c3cad42bc7b0f5b436cb94328b66714d173812dcbe4c6fc39167791472b59, 0x6ce0643e9ebcc1985b2b69beb9956adef654e0d9b95c0c4d6736e5a001964575f50017d72765a0fb9a47f37f0859783e80065e7acf632ac9d955b5b605a79932c0fe4e4525c065169196b3433dcb40009795d6d8d7c3ce65, 0x66a33904b4570218030b8acea0032765fce200333e596599ac9795f232cd1a68ce07ecd737800cb2cc596345cd60031ce3d0340680038368cd9b33673cd00003c368cca5087fb366ce811bd37932c6580001d6861e16a105, 0x6f7998ce35332c0003c01acc850f3066165acdf32a056da077330287061f9b49eb032da08281a00040866b7903a0003c01d687969b41966cd9a0f685d6cada40d66f0fd98338e737259c9c512fcea1859a01a0001fb3015f, 0x40edf72d000cba06b32143cc0cb59bdf50fc816fa3696db99b2d1eb3dad9337b69000ded04379cdeddb21a466f59bc00208cd0e09ca83f1cccbb378000bcab599e412b39a00065d0fcda40cb6819465b2d000cba1f8aeb6d, 0x7b5a11eb6c8d81c21b6cbb98338b925a61f3378ca726cab202710784b8acb586563973900070997473119cb598338b925a61f337b936559013883c2b2d632d00071ee416ae6f000465c20e6bea1f99538f4e2e07218cd, 0x6d2e11b00c9bd6065b42d50f8411a79190506cf29e436697d1bea4619cdd8988c9000660cbb7dca60032e81a6d2d8064b843d67b4db0286ced91a165ace57d43f38f4e2e0465640bd6cab29e712605659e3931ca3a9ac5eb, 0x260dbd2319b6fad588312e0ba4c0000cf6de6d87435d6b0e20a23690003272ce61034cd195368bd8cd9960cf6d00032cb2a66999f30e6470817f312d5cde3288234f65846474df42aed3496b7d6da0a5233766d00000d65d, 0x3432730e67cc9989c23600beda0982d5cde57721b366584100c87d36cda5ba5eb6e17b02e8ea6b0e20a283f66a174001ed25cd919a83fbd800014029198d902e9edbd60012319b6fada400667cc217ef6336658da40c9b6, 0x6c4abd9d33a0001740d3846c0e4332942be59859b13036d9180cb5d2349cda70c90000682ee652857cb30b36cc9989c23601924c0db646032d748d27369c174003816de828980006c0e116a90471e065399b66d39dc64800, 0x323a1ac39404206400635c7d8f410821000915220cf6fa0643ead3334da9b100019217732143cc19859bb2dbeb99502df4706d7f3333a0c4dd1baa451a0919a2b7c6aa565aa8000ba32732143cc2cdf32e41706ce864800, 0x417979b032f336da00066023033af8b356eaabdc0b556c400324a716aa0032ee65cac175c1b3a2879059b8c90019932b05d0000600c81a0000682e8c96aae11b0390cca50af9661ccf9659b6620be811b6b736c4cd1ba1b6, 0x6c594c7f32fcb5979b1000cb22bb306640843fb2d00048d980cd5eb6dadef29e66bd87adc6330414e0da1106ca6001b6e4eccd7b1c620a714d913965300199338dec0006683ce5d6d8d7ccd9306e46daf5800cc01e5b10fe, 0x66e2bb32df41a19bd02996707998dbb746b23a73980020b99338b8471f9196aad37219973392d0bee53390006c0d0c82e71000e05ae8e93dad65a08e76d000098e666c4189bab8719c8247f36200199898e5dcc0da03cb7e, 0x67ccf494b68000cb731e64cc600331b4e23598c00017232da325905ce6cf9a534c25246881b2c71ae3dc1675cbb96db8b83c886719ab7d0557d32185e364cb9b4000c758f01502a0018dc2e1b770f9d400105c979cb30661, 0x6ba3a4f69b56bcd68a115f70791000017ce6cf89492c702d74749b56b44b0000176d0d308d673232cf894b3b2fccb1a564b20a40c9667571ae3d9765b0819119bdf42580000be6367cd309491a67b9cc000176d0cf33191a, 0x1d2d5068644684d7c7435a71455d02b7ac88000a15f26b43a32200020a32b32942be59859b104cc998867a046d8dd1c26466d0001b467325991325905ce598330b3715d996fa66f2b8815c119636ee0c960002599cdb4381, 0x234cc5a382ac9640dc6b82cba39cd9386c8f9c9ca2d4054001cb36c3619c800017c88d308c12c234d1da1331694e05c635d1ce6c72e9ec3d6e1dc13496d8d97330e90f2dc5ca3546b39801515a0f4ccc1500025998db4381, 0xc0abdc3b62c8e6d5398431fd9808d1180f2d1db61ecc8e001bd644cbb91c003836be6d733374c88001aeb2f4e2462f8b620019740c3626e2e0d0535d1fc66b298430544a8ac36c2580031f12a2540000b92cc88cf9a6118, 0x2319eb3932f3db9ec000fe4e79e1af101cf40033c0181fc0a88c12a2b17c5b636072c51894aae6b19e4000176999e00065d706dc506043cc0cd43c94a72d9d95717e6b19dc003346a396457061cc19d80036f19397498e66, 0x879e3401ed36a4bdad0e936c3f9b2a72cfe001b510268ecb86887a6e0d78da680000669afb6acca10d05102cf03f9a391acfe0003f65d6f6de92367e000cfdae102cfa001570e96b038f3e000706061cb2ae6b0512f8b85, 0xc6eda96a2d32b2e3dc103d080cfdb0dee6983a872b5807a00139a716c99ec0012a2bc525b06470019746492c6df91db8b83cef9e33ce42082cd33d8792b198196b5a1d39f197e7f258002fae7dcfd9fd9a36f6f59103c158, 0xc9ce103d827bda4a9bcb5448a09c00659cd63faf9a7366cd6b3c5f0cd60000b9424e6521a632a2357cc005f126399872b85bdc003306610c599af9b61000061bfe6635e0f41e80066c3fb3087dcd799f3db8d07ab541e800, 0x7179072707b6e409c00017cc209f32657694cf998e59be6d2dc091a2324108034c7165283cb3c6d84ab3f80002ecc72ce67cc209ca15f3696e188d64e698e10a50790f6cadc583f04e00198e59ccf985afb662af901c936f, 0xcffa003c87b71795db35ed254de5aa2456a2dbef8104698d2d38b3e000d7d98e59708dcb2be416c84116ab2f3d87adb5e8000005c96b31ccf9872705f70ce1538b4c70e3ab3f80066396733e6104f9932be7f6be55f20392, 0x290cef400006b04bcaeb6c728b533580015c187305ee0000f59a351cb39d03007c72cd84000fe0300f4ae929290d7c1e8001fc06323b5a07ad843e8797089c9ae2d372aabef766b67c0f40001725ad7c13b3666399f30b3e, 0x6fcda8ca0cc001939bf879cba062f8b5c5a65672466b32adf9be994198ce4660006d8dacf6e6b000d873b0fe55d7b9979b6ca593b2ab856c09caf7000c8606323b3765a336f8a084e25133c365cd794b3ae8068594800144, 0x30d873b6471999819bb2d673948735f14e49c4a23606caca56a01c3d67b42f352ceadab2e8cc0019873038d6fe1e83f6666d4dc4ce675000654d8374672002f7361cec3f80c07dc9cdfdba65d0f2331392716c0e3ccaad3, 0x51103648cfe000660fecc399f2cb2a07b9382fe4370a819b08001fcd873b0cccc399f2ce4e0becbdbfe5870a1e4a25eecff9d5ac0cc0004bc13e75000e11b01b6bdc0007f0cc65e2bb3a0410f9981c8042198002f70fe, 0xcf0e08738cc0000607f0cc6c3a07305f565ecab2383d66ecb50599b48b949b00e65a97c7362710bcd940e1996a40f4003611fda073a0410f8109c86810001f5b08cc1fccbd9503dc9cdff2e879cfed7169e6b6d266dbf681, 0x1cccfcf61eb6d6d840065d1999972b383675999ba0cc0004b169ad407a402f88cccccdd0302af668e1db839540eabb218cc0004b01e900030b4d6a65d6e2e5b3b159652331ba1b0ce5939b5929339981ac3700bc33000677, 0x65a4a9990006fcdf52366c0019582e94365acdd228d06c394800361c8ed840003d286cdd02e61ccb982fab2a65e82321e445a6567343826660ff238006f3975afe446f866b22000cc17d59532f07ab5169e432879a196b95, 0x66adedc1b8a2be82d390426b4dcaf8b8b65e56c3d8cb6664b00065d258b51698ccca40601e900be39b06833248ba09c236071f9209568128a330002451a09cb25040055a0599945d040019e0ce6e0cd431043707a0400332, 0xca594d6a87c6f6e359a20c2ba329ad19c2bc4a9b592c0000f40c36dccce5b3a2d420acd1bcb8b2bcd51ad208252d0db5198ca60001ea4619ecd5bd9035aab4f3c3836f2529a20cbca40033036dbd999b2737a71891b29a0a, 0x7da019a20a40c338af83e001925c6b7fcccdc5a987e2becd4af80002ed308c34acbadc5be66670e39c3166066a1e724e490000609483d2bab543e1041957d1bdb8d668d246714a254cf329000cc0db6f6018ccd9389603d, 0xc9d925c620b686e2895273ce60fb29000198db4af81866593b332d4200e11cb5f1c95949ad649000066f63322be0033036dc9d99af6018258d4dbc371253949bd38c416e28a4273082ca81f12c00005da6118234d2998b42, 0xc923309636d5a8b4c803726f79399be52030e36f8e7336081d99e7128d948000192866c1b0652000330965f56db99b2937a668b4c806492b2ca739819ccada1c1929208cef2480071b7c41fe73000331b6e661a057c0c332, 0x6ecd7904b8155cab72fb59286dd8000cc6db99896649ca5a040ce65bd8e0d9be7e25450da9b66253924000ccca4deb24b6dccc4b1c6681c9cde10567e707a040001866ecc895119be29c53967807cd808d1292b6cef40800, 0x2bb949ac246d0250f23b376b4d84d80e66d6cfccb8cc000d82f7384254ce59be81000b54aeb53ccc189c9e52000db73312c6f4dd9c66520fcdc5c1a0a6ec001bdb8d4139480037a6db998966657061fb3f37b6a6910cc980, 0xc9c831ad38955e0780014266c812f9661cc996733819042cbd9507dbdc1e07f95e6dada8d7e4e6b4d840067119e3a0953346b46c02fb6d6b0e5010821000331b692cccd7d724b2f654dd96a2d307a565bd819ccb7b0afb83, 0x198732659cce0640f3611944a59b32c3284101081e00007b30e64cb20659787dbdc1e07fb5c6c26db2ab610017b87fb8a55e6d5a33896ccb56f6b7b6f281db0800cc39932c942be4cd9023615aa41197dee0f0079b6b7b, 0x6f4de5222456a8ddcbfaad55ed61bb80003d987326812857c99b11a40833dbd0787097b874b5d69c9cf4080003d98732667032d848d0e871417c74e49710d3af72716bba0400667cc217f270781fee4724800684cb094b61, 0xbee19b9a076e0cd5beaaf28a915ac33430060000667cc207b316646e8e102fb7348a911beb770019873265903207b40b2fbdc1e324b777146d5b312abdad51bd19b03c00330e64cb3a0597deec923fc3c32a03c5099b204, 0x6f599f30e812ff9382fe586e6e15c7a072fe001caaaf55b96dcb17f2aed60bf8006e0abd56e81c9d96dcb17f2aed63408006e0ab5beb7370a821c7dee4e2d77408001983ff2ce67cc2b4dbb83d2017c42038f7089c41fe4e, 0xcc399f2c8ff301a06f897f6ba3f8658e4232461a8373c9cdc8cdb483326d1b83522b4568000183003307fe59ccf9859a36f2fe1eb40df1202cc195e7828e071ae97f000101b0384bdcd7597e5c4e246b3c681000dbf2cb34, 0xd91b31ec68c001b099919e55d9b19b000e41c1b46332000a120a66c5fc001801983ff33e612fe569c09997099382fb7370a818ad0002fe600660ffcb399f30e812b4665c264e0bee14ad000cc282db964ecb0664000cc]
private def sub_c_0_1 : List Nat := [0xcc85fccce5903266cabb2f654cd8121eccfe568120006b8d9332942cc20787fb36cc84c331360408b4dba3692b40031c63a048090000cccc399f2c8ff3005680c81ecc5991c0b6f724e102fb7340c5fdc419b25acbda30cc, 0xc804a4a13420480033214340acdcc0000049990a1a0b66e09000024cca06466656300e4b3365f360d98ca1296a6090000cc5a8b4f37b60412655be980000064666611fe5ff316646c0e10ca824724b4f37b7d41209000661, 0x254d80ac1022b6ca43d673412000120184124a9b03430f6408adb2941200012018198d532737f70c1e72f19b48c828ca356684d5467b4665e8240037e6ae55ccd800198064123815a8b4cc036032a4ab3637d66e91b34b57, 0xcaf92b336826b441094b496aa00012018198824cab60686b507f9021a0e06f8a716ca08f300790f6dfd94b2eccd93871b8a082824000d048b7d6fa32f25c51011b52666d402f0230018e31d0230460001201841398199337, 0x292d532737fcb01e6f599b6aa000122096aadcf410cb2319e139e83c9cdff2c65d262e0f420006e4d503d95b667a0c003811fc40341000be21013932970c51b273546e60010482403033105e4132a3f9c32d3200343275f1, 0x46000959b16a0824002054160607f3321a081400024030825aab32d0882c680fe048001aae60bea0900c332cc28259be84be29c8a3381652b5169e6cce797742000233a0995149d08001048246aadcf41042d080f597b2a, 0xcac4a9b334f3284a5a9a05001984120cc40a08c0ce65cac655b334f3284a5a98230004c7332af0c06d72a39365ed3c8c103cd4d35aeb894e2d3c000cc40a917305f5048061991951a17d1b00fe65e8248132ecfa0fc11b65, 0x196b2a654001992f884028cca73e800048333305f5046cddaa980030ccb2a1191d39cdb915804600066180be29c8a338c652b4f39e730003f995149ca800330e601988140c332254d808115b2b0ca43d6736aa0000ce65, 0x31a0c953606861ecad90265256c005eb046091aa64e0c2dfc3c99b6c17b92332f6fa33d69e5c6bba0c0002304999341b5455d939bfe5870a1e72e99b4e59b169deb6bb7ac00023cc80933ee541c832f41b50c9c519c2e83, 0x6c0d0d6a0ff0f21ec68102718dfd99b2ec9d99871b8a083a100001903d9972b1956cc65094b4f6a77ac00023048332f595b03207b32a056a8ab830e836ccd0b231b665e3a331b884e2329ae95b00065094b57d06002f5823, 0x1980901195bd09991058181fc654686856a43ff2bb36be24a48036c71855c118001fc06343131cccabc740ce230e1da4b52252d11a90001fc061a9b71253975a4b8c209a180019419ed27428002b6914118241997ac0c195, 0x330c0657be208f2cb341ff9840c195048524131182020f597b6bc827b4f59b4cf6e0812000cf0cf0a38260017c40c0fed04460800e4690d75c281c0487b72732b72adb0130240018d83f07a67009800638c7609812000, 0xbe24088c8cdcb40f597b2ac828259c67b6d99e32e90171a824000cc30008f2ce576697c41211919a0f47f32fc828259c67b6c99e33d101368e081200067ed732d1ed36a56d57388cf59940f338000ca9a2b5a2865247f15b, 0x2337c504338ced7d1a88aecc19f42002a66651595b591ce2b8000cc3008247f119be28219c3500800ff30338000ccd97159256d75a8000198601048fe2337c50402ac9451b303506521eb34382670000120cc300060caa72, 0xc82ce1bfe4eccc51dc682400051d39b59710ab4a38000f397735b38000090661800463f904e822304033c1317199dd048001986007f01815ccc811df1cfa8202002a666d40a2e766a2cf1ac8e7412000120cc30008d048fe, 0x30008c130ae2017c42032965c56495b5d04c0007f0232304033c1317199dc80000048330c0373d042b8002722937c5aa64e70a399570266de4601e826000330c0018046654120ae66482539042be2cd0a48262304041eb2f, 0x668d81c21b00bee14132d3c86e3dbea07084001b7e8104c0006618004809b308ff6e593b2c0240000906618003009b3033266e4ab2a119ce65632eb7e6d865013000048330c002304d9d99a3516a81088067d04c000120cc, 0x18d71f63c04008000024198060211005a81e5bfb8cc9d99af6b78714d0f2164d0300002101804808c663607084a8d86836ff974cdb9015cb4db7dee55cd75c2a7107c18597900000e3dbea0c15c0000c02404799f2c8ff, 0x2b2e3dbee4840e184656652848119b0180019a59787d2b418400023048e133b0196c04a9b7deec8c18597b5d6c798c8d02067808000018032090118cc5a83fdb7e6540ad5341e760c2d99a164636ccbdaee632340819e042, 0x541080001a0477d59a024040d81a1902198b51b7818bd77c53883f6baca59701b0360031ae3ec7006c0d800046090103605a8dbc0c3376aa0600001a1986549501866e080000240463300c019084d81c212aceda0c102d3, 0x71a9c47f38c19406c000cc04609010360686b507f9026de062f5df10361e43db7f718ca727666288e299a041030000120206c0d0c810cc046b51b7818bd77c730355beacd00de786ca108a23290f4e08da0e765e06c000fe, 0xcc17d5990430f5975b8b940f64c01e83e20a3333907b000e19c3aad1980000c3946d46c73cb2f07c1ec000180879e1c687e6e2e50100232600903d00055cab5c4824000061c5b8c4e408c0003d206080000186bf9743f38b, 0x2525748207cbdb7d1a48cc0000600d07b07ad503c9056fee2f330404e4821ad333054de494945bdad259e11a0800000d01807ad51c26710f39d2f6b7f6f399922b5a66994cae87b0019800d8430f7998313870360000c01a, 0x7059382fb87ccf9972b07e6bedb5be19419800020354c8208c3c87b0f60000c65dcb64c7332af0c0e1db11b56d8da8f607b0000f43d84019996c98e66206461cadf155e9c9c30400000600d03d6a8dfdc5e66410d69cb379, 0x232e499764e364e2480000030069395f5668ca90336e19817b338622004a9a1b652326c9970cc00006b338e76b4e2894e6507c4000066704993873e786fe4603cb2e6c06cc73800ccb95b31b9220b9bc73800030069b7389, 0x6580f80001abd99981f3783284000001a03009333900254405950e77097b43cb791ce00080879cbc4040001a2597b72737f7259a48080003599c123600f24b08032a0839d1b339225265333353200001b00796cad0c12671, 0x3da39c0001a0839672bb2a0544a9b06710f2e05c601e1980000c272198db903676668d472c860082e282080003006866272048d45030e715a17d953840f2de6f6b43ce37d1c910007c5fdb338a25a3300001acf00f88d129, 0x716e33332716b4e2820948080000208cc0543f995664cad7b3348607240902080003039dca6660c0e45c305d0c00000c65d0f8e31c8dec1ce0000d02a25439f3c118cfad83388797180a80001a0544ab326656cb9c5b335d, 0xce857882b34d0a3300037fccc08dc6343c9b908738000340602012a0c1975bfb8bccc1ec11b8c686d8326a71290104660000344a81e904ce2d273e9190f6001afe5d6ff93b33040715950118ca0c00000c0400f6e103cb7f, 0x6ba4c13965c0400001e82028edf42120c0400000b8ca4e6d308c103694e353938f20a1e59694700040080a712040033c3871d4404000fe70c3a080000030d71c01b31ce0000d0600804a86636c0f2dff3307a6e24b07383d, 0x689512908193873b7f0f397466131204cf7233864e29c820b90cffa01b791807a51c00018034dc5c1b94328ab9ba3864143300001b040180000180341806664e6fe1e72eb6a6d87b0951b31cedb9ca198262408cd820, 0x800003ce5d72c5640004028f939bf879cbad8066654cfa4c48c1490000680c1472521032737f0f3975b00cc292e01391021fce199e8e90800000c37fcbaab9c3272be2d73278e667a5240001a25451c2edec6dba0cca947, 0xce0d11b1359bde4a8a33600460000d1296a6d68ca0232b1975cb023000061ad38b6f232c11a08bdedc811800034d68953607157bf26b8c1960000d018292100a3929ca99f48c119262d21a999c328565bc8236f632d6ae53, 0xc43959ab3b1c6d9cca1956f8d9414959000063300622639972b65d1921e1c7647206e54ac00003418094947292101a1b600461e49637f329999a98cb0000600d5f525208c98e660c4dfdc3e5d086e38812711fce188c9b5, 0xccc18b3537f70ee1b2e8434e2e38ac000034ccb30129047994ac35a71450c1180003406330332047996fa929263998311586dae45c9980bda1f9b034f71ce4afc5efbec565956452b0001aa32f3dad17333916dadfc98b59, 0xf5975c18cc728ab89803d0846c3388420000600d06025232d99023cc05603d65d728399c1843cf0d4d5713007a4699ddf14e4108a30420000680c06025232f30332046561a99947161e9bcb830fce35bda070f40000c5f5, 0xcf0e31389460019847f8796f2de90338c7020787f80003406094b2c0c196733e616c195dc005f6e456dcb07a20832c00018cb395f20df16b8e00d88e465e1e80065925a6d47432f0c00000d0180c04a465e6066408cac353, 0xcce4ab32b57253901a1209000061c0b92cbb9873385f700db90319b000068951436c056c0001a031991c2360cc4655b685dcce0782fb396dc914ad00003406094b36328cb3308cb0f2e2f2b8ff28c0f465800030e2c8d671, 0x6dc344a2e516782b80035f6fc8113900071f9bd6aa046fc8280015b66f99331209cd8e41bf665be481098246cb233db6b5665408904800c6b8fb1e8220440000c15b66f988cdad56fa919222096dc8240001acc99a42fb60, 0x4e4000a192a686828000182b41e73201ebd8e45b6aae40b7adaa20500006332662708568a281e55c175c895a000d81c20e74122b8a2800034061b03843604ab3b36f6e8ce741b37cd28293915d5aad5dbe8ae40e329a1648, 0x55e518000186639659c38b67395db31466543faf99446b0d1000018663965c5e576cc5187f03d4e77cc12336260ce40066140ab4c13b5a6700000d2052b41e73212a4e4dbdc0b92bd85fdc536625ab4c0001a41456b34def, 0x6333e616fee45b6e6440a17dc92d3688d140001acb2d52f6b43ce37d197e756b4cd896a046ccd1000661c9ccc7313606d8dc83d03d208ce4006616fe51b27206000061a2331716ce72bb6e6cc5187f03d4e6819c4b6f, 0x4ecc48033619ecd01139504a179980250018e31d82504a000216611968183cb396d8d8080157cb0d69b907b0f41ec00018cc2d143c95a663964809004e79ed388e867ce01979b12000000d3610c03a0650276decd8678e8, 0x6d4cf80001807a09421667cc21e5c264e0be409ca157208cb08c00003410b3087b04a404811006584a481000030e2c73879708404000180341ec95042cb399f30e57be2e2dae3801ce1e4f6372cb6cbc3d1182323919e12d, 0x4c0000c042cc399f2c87b04a4048c33ec9c17da29027281e7408263360940001a23010b3087b04a405c25ed1fecf80001a0301ec95042cb39841e9186ff93af6b546f266122b3467ccb1ad060208da88c0000340609495d, 0x6812826cca3242164eccc6c33007b6cc460cdaae08400012943c82cdccd800030069c89026cce28d8118000061b73802868219b9020000940d6657064a5a9994cfc1ec0002503009864b92722ab82100004b9872495a, 0xc92b4dad3490000959f66104c07b3215a6a81e0bfb480000600d36f702914bfb797157b496b662fe0002107b67c0000c0251921edbd19b6f2914a1b540f600012e56cbedb4cd80003409464e653017b72fb8a6cce49a787b, 0x30db5c89800bc6c9c532e1ccd5400025cca509a83496a40000d01804a07b3095a0f2d14d782766d964132d36a9990bfb446f29159a3896b2571bda0c40e3a1ae6506a00001281e694d300001a04a4a496b496940033095a, 0xbcab5b2180286de5bdb3740f90466b5c194ca471b67000d99c51b31cccb9b20000359800de656be1fb2eb32704d78313556c4409b338a360d540001a03198031665beacc82f1b26b8cb873119714ca997980c8edd9b1000, 0x40aab59f367cc0cc9c0102728b5494823bea3a5a9b2f0337b9b9800cc20f732819cc17d59532f5a85799bb6f328655b301900195b328196dadedbce5f36081db33653dadbc0001a030d573001bccad7c3f65dbeacc831118, 0x36057db10e66d6cb9949051c6d8800018034095c036e728df494b496a79959f65d328df96ab916f7938d819c40e409b2b7d000095c535a286df80001804ae51b9b7804ed25be80004a061b3e5dbd8e45bc00004a0600d01e, 0xc80d0b2080004a09c0f636000094ad5ee000094adb95000cf9a434c70ee200001a04a50c953666a5995c28265a6e1c006616c4e1400025034cfb32e606cf7d431129046df5c1b530bd9756a9946dad89b10000340959f64e, 0x6db929b3360ce9957300170c593c0001acca08f305f5664db5c9b923001f9c85ef66f9b40b81700005f3701700006b388ca25465741e4a00009732102c8c0000d025252509afe36c8590c00025284cf83e641c840000d129, 0xcbee11c536672257898b4f0c57e094b59c8ace8001451a082c000250340633366530050f3233a6e8cc99ba45416343223401a00000c01a04b99b32e566dae455764f254657419456857e0a280003009733656722abb32b3e, 0xbdad40cde5300006812e60cc2cc9bb33e6d193c0001a04b7d732b2a65f93c64b763017b72fb8a6cce49a7b760000940c5f565ecab32b3ac8866ca1e6420591daa35c71c914d895d6e8d6b3364f0000940c01acca602f6e56, 0x4a06b2f026416d49c18420f9905a9e68360600ca366cd800013042cbab55c9e68001985b120bcbd9880001a04ad4b2e1296fcd4098e661a0cf811b84cacb4f34df6726d659515ccbc00012b52c9f991b3653cb80000d38a, 0x4a828addefce60000d02503190da666567d9c1c1b8ecc4340d79314165690285d28f9a539671bf0ca8ace45ce40000c025cdc56902878694e46f667000006012e46700dbb30b62cc4cfb32e56cd8e0d6ab7b70481f37000, 0x6d00fdafb2f6b839d6a9eb6d79dc00025034d319f6725ab974cb36b2b4d8811b933619d80064304ad319f6720f99ccf6b2f208cf48295acc0cdf21196be86580001a6999b0ca062c6d9080001a6a6dc494e42c6d8d80001a, 0xe2340673d040032cb3ecfda0000395ce99f800395cfad21ca80072b7bb3b677cc19e737337c9f9eafadf41cccbd973292579f4000256d19e80001a6659e4000252b79dda4677000068128182b5987303326ab93f32df5, 0xd17a3346e8ece26634780066ed532768e0000973268d001a2b4668c000061bce8c001a29b6e8b000e5744e8a0000943c68900009743e88001994a166103ccd83e930d0e003218254099959b6860019cb42685000061b5684, 0xd2f626c52e6b12002c5d89b14b974b800bf201402800c358730e000d1b91f4b000d25a0195695001a4b4032fd2800347b885aba4c0068f711a0b48104d23a480064367ba440039520ba40006827119cb42b5f6a5a1b44385, 0x20040e61d360031b8811020031b880100001571b56e7978da800c86d319f6720f99cc8210567ba680062c5cab940030260771b4c800c1983b07000bf20134c000c1802404800c1803006000c1802f4b800c1802ac5000, 0xc7669cd3800c6b8e091ea20018e31d18cd420031ae3824248400638c7462f50000c718ecd269f0018b2a8d62aa75917ae9e00190c0d01804ad319f6720f99cd9eb2f5ab9973820b1cd9471b34d328dbf23e9d0018b31769c, 0x4fadad0390567ecbcf0cb159550e59ea4a86002c5009d3fa8090ea3019a970662cb16b555bcb3962b2b53000c7ab296500024e64f5245dd4a0031c63b35ba9000638c7464cc9800c6b8e093927001a87511a78b9a8c00638, 0x18d71e9552aa0031c1db3b600321e72698cf966ea781faa000639c7a3df53800c6b8f4a794f0018e71e8f41e80000d018d3d832c4e2cb166f6c6196698cfb392d56bc1f32ee7001962b303326c408f213936e06c073379, 0x698cfaac302aaf9c95bd8937b6334d9960f99cd6ae5dccb9c00480cb15a7ab22f55f55a17eea6a87990ad205bd851f38b930facab2ab7695cd69980f429f7e072c122f5aa2589db966f68aa8fb0ed04608800c738f47d8fb, 0x32e411b56ac0000941334a662ce0756ab0000973834c67d9c83e69a65e6d72ee651a17e355000ac58b57aea900163ea8da1c5a00316c12b42002d0d628258b6b1000c598bd6c62d0018b316c1200006812818c878331658b, 0xc742f35900001362b4fea0243a8f58800c6e24048000d5e3d29feb00018e71d8d9d5e001c2eadd5c0000c64304aab73215a0f0db5bcdecc9d99f2cb4ad56cb169b540bc5fd22eac669ab40001a030de595b302b8071bdb2f, 0x674cd50b0299c738c00025698cfb3907ccbb9973810465e6d75a6b5c6c342fc6b4000069a633ece4b572e9941a2def5a80004a06b219bd32cd333965dcca4c598427c6cdfb210b36db3093eeb4001acb578f4995acc00639, 0xf99cec4809d67ad19ece320acab5b00004b90c0d01832cd319f6725aad783e673cbb9973833d20b38f1b37e328399bcb7b69a81e7180003590c12818ce0d319f6720f8cbcda9965aad7b39e5d1a06bc98a0b6db915aa64c, 0x37b6334d996ce6b572e809019628edea1d4469f58caf29fad87a2ca96438c3ee60664d8b3102366e05f216526e03993eb7944ccef5ac27168fa26689f50cf4a4086fd6e00321eb1b1469f50e0cab1aa71658bb18d319f672, 0x50daf00000cd2f62b5ca99987aea816bb0018eb1e202d740031da995320031da9dd720031e25f4be0031d63c3f1ae00063d580b000001a04a06321e70698cfb3907cd34cbcdab2ac1956354d6a5fb58b1658b60555d5bd89, 0xccadf990d626478318155756f624dee9bce0032c5152595a9e120b31ad07b5c25fd77af11a3ec0de146408d60018e91a2340000972181832cd319f6725aad7b2ee65ce04c5986366fd9081b8b31acde5bdc1e44dae266c5c, 0x2580df54d6a13fad595302aaeadec54af1ad09c5a52b9524cc793b52710706e3ecd69ad000639c742fdf6000c738ec6e0dc0018f89c1380018f8999330000940d643d2e0256014f32cd319f6725aad7b2ee363284b01beb5, 0xd760034f921d4114f5a80003590c0c025ce0d3332eaa6fc39b4d33ece41f32ee36328de4cb2d56bcded03b3f1c6ca739e5166f832ac226b120334b809d3183b07e11c2584f0ae173998b2c59bd1216334dc11646c875bbcc, 0xd3183b07e11c2584f0ae173998b2c59bd121a6e08b23643adde612c06e1f34d32aab1aa6b52fd60555d5bd8ad684875d952595a9f5e133d6aff059eb4000062964924b7af00001804b832c5d890132a6958f2266e8b5a8b3, 0xd760032181a04b832ac411643aa71658b698cf981557ce4adec62d5cbb99738589013aab1b37e329ab9b6a7dd6057f5a6b40000600d64304ad3332eaa6fd832c6589ce59771b1946da9f5bc99667cb55af37b40e0334b809, 0xd34d319f07dcc19c83e0e30479c1990e665224b2ee426f2b55b137044ccbd95652335a758162cb17a735a590d77af35eaf5ac9afad68a57ea8f35a0001468e1faebe0018b2b45a95fabeab56bd0018bd77ebc001642a92da, 0xe615aa0bf5000d319f6720f8fd5e89907ea002b12d85b00034f2d85cb546c7ad800163ed12d9b476457ad8f000c397a5a3b20b66c7800d3d58ea930e5e968ea8d8f5b0b600034c67d9c83e23c14afd75e80003006b06558, 0x24eee06b000c738e8636bd00158b54e34aa200306558c59aa57ab21ad150d7ed430000680c60cab0249a6672cbb909bcb3e5aadc113302aaf6271658b37b6334de9c32d9c2c86bbd7964b5ead8ac8bd6b45a95fa26f533f5, 0x64358804823c19632c4b62ce01f1979b5cba05d3eeb0c84de5b82071c6cc873329d3b9886b1d53a769c6b00003406012d64ad4c7990e0cb138b2c59bdb19a6eac34c67d9c83e32a5aa658064af1acb1037d2b768f4899ebd, 0x6435897b62cb16c0aabb23b24b696b092d6e659af207cc599406697013a630760fc2384b09e15c2f6281b8d6b94b3a959338a44e09051b8383706b000c7c480900000300940d196698cfb392d56bc1f730543ac80deb509f, 0x7680031c63a30ac7800638c76680d0000c6b8f09c9390018eb1e1f93f20000c025035ad2e3e9a698cf83eb32047832c65896c59c33907c65e6d72e8174fb98321379ab0b55b822651d30079b2aca4668718e6652fd6a1d64, 0xce0cbcda8174fa66871b321ccca75a3f5a8759190d62ab024991eb7b240256aeb0c84de5b8226d3b8b2c59bdd37a62c50d67d0f30fcbec392eaa1241e0a24235c139d7f0b46b0003414af5f80063ced22bd2b0018d71c11d, 0xf9a69979b5654b572ed891c61f7303326c408c0be42ca4399b827d6f266994a26125ad2e3a8e7eb50eb232364364aa8adac66359084d57e212044e310900000c01a04ba69a633e0fb981b1672cba1f195652047832c6589, 0xc1f84709613c2b85c4862cb166f6ac58a822c8d90ea9d6f5a97ecb05952ca731937ea0000d34c67d9c83e673d06859f8800030659a633ece4b55af65d6f2ded038d600006812818c1956181557c5962ec669cce0d319f672, 0x4d8a928d4e60000680c60cb138b2c59bd961ada6a8000312ca731938220000d64304a061a6672cbacf83e69ace0cbcdae9dce6d686864c04797b569965aad79bb1316546bf22b35053832c65896a88583e80cd2e0274c60e, 0x6546596ab5ece7976c4e9dcbcd6811b546edab4681af2621f50b64cc8acd414bf5b21aee732f55f56a717aef7ea0000d196698cfb392d56bd832ac25e4e39c146d89c5962cdeb020f9a69979b501962ab256a5fb045654d5, 0x6b8358cb34c67d9c96ab5ec8597598180ccb9c03e69a65e6d4ca636bf0cab36385bd99159a829c19626c63f1c5962cded5801962b54cd5ad4b297ec118220000d64304b832ac302c5962ec669cce0d319f6720f9a69979b5, 0xc278570bd8a5adaed6d5965c6b899097aac8bd6b42fd5fda9aefdde95cc287a14fb4ebce6acb13b72cded0760ec0000d34c417832c4e2cb166f59f6720f99cd6a996019629656a8966a6093ea49073540001ac860940c048, 0x7ac0030662cb17626c669b019628edea17b4fa04f30a000d319f6725aa659909e459b2c4f200003590c0c6706b835b36196c84cc072b3b3298db0655860555ec4e2cb166f6c669b698cfb392d5019a5c04e98c1d83f08e12, 0xb19562c5e9b37a121ae0d6cd8600ca683c84fc5c2e366617b2fc0e5c8afd597335b8e0a5120938221dac91e49ccbd6b42fd614f59362a47b412000025c589c5c2a05ab15598128d4bd469ed000698cfb392d532d2c5eb073, 0x7ea002fc80600c002e95d3ba2c8585000ac4bd3168760019d9a633ece58334cd575cb62d732b70901200001803590c12e70698cfb3907cd34cbcdab2a32cb55af673cbb99706589019a5c04e98c1d83f08e12c278570be2c, 0xaa20031eab35660031e24a4940031e24748e0030d5f990c3b558415d65abe08a74341356455089cd50c0063c4a33980063b5033540063b4e89d0004c59f67ca08800c758f0f91f20018f5582b00018e71e8ed1da0030d00d, 0xd6e0031ae3c26fad80063ac787db5a000c76a1542800c7aae55c800a867befca47c352b4c99c29c1a9b596a80018f71cc199143c353000c70708e1000c758f0f79ef00092afca47c34ac159c8a3413ee7ed51ba20031da90, 0xd820031eabd57a0030d5f9d4d22b596af56130760000c706e0dc000c718e8c0eb70018e31d99d33a0030d60cbf37eafe5febff802a1a47ba3aa15cc8a341ade7ddd100092afca47c3583142eafaa3a9a87b1e769ad35b456, 0x18f12b25600186b065f9bf57f2ff5ffc01744ceeb7371b0123ce6d823b5582b3d87423526c29ab07e08eb2ba200357d51875af7610fb999408ffec30018eb1e1ff3fe0031ce3b1c1b080061ac193de9428557b3027b6b4, 0x82f2207dec50018e71d8d31a60030d60cbf37eafe5febff802731f2560acf62285aa33fd5ed02d4935648cc7323b1000638c74644c88002977e5580ed9cc91cf94c54e935629c72d6e49caac17997af762000c6b8f4a594b, 0xc3583142a899834f75b8b01f705f65800c738e8580b00018ed44a8900186b06256d904e75c127327a922eec950bb28004f69f2af764800c1834cceec639705242ec7d900031ce3d1e3b1c0063839672c000d333bb1763000, 0xd95b2f66ec9d880030d5d1d704e7062564bfb12fcdfabf97faffe009cc91f526cd57b3d86999dd8bb340061ac197e6fd5fcbfd7ff006c2d497475c1394ac97f624e695a6ee48c20d99b3400639c7a3eb66000c706ecdd800, 0xc6b8e08f91f0018e71d8d71ae0031ae3c2644c8006c4c357452fe0c4ac4e75c5f9bf57f2ff5ffc01b227b6c957b35656d0fd6e46ea8c53d9a0031ae3823646c0061aba297f06256273ae2fcdfabf97faffe0048f39b626c8, 0x265b413a278a1fb340063b4f09e0006c4c357452fe0c4ac4e75c5f9bf57f2ff5ffc0114ea8d0f34035f678f193aae4ddcadda00031ee39913060788f100047f676cf000624d1452d9c0031c63b34468800638c74624c4800, 0x4ac4e75c5f9bf57f2ff5ffc01b35429a21b1b4f646cbd96003061ef2653076819dda52b55eed30017e4cea7482891e95c18913b4769000c738f4786d10002c069c53da00031ce3b1b0360006c4c357452fe0c4ad7e7669ef, 0x1710536a000c738e85c0b80018e906a0d001832fcce08c4ae55e91b90a624d14c09f49d369800c344e75c1ef26518b66800c6b8f0a014000186ae8939d71832fcdfabf97faffe00d9649cc9eca3de4ca316cb00186b065d1, 0x18d71c12524a0031c63b3566ac0050f98b54769800c7484909000c6b8f4a714e001b130d60cba29589ceb8bf37eafe5febff80365940d75b3769a0dd6e2c36a6d534472e56ab957b3127b274d9600242c14d8fb5400189, 0x12760eb1e341b646fcc7db40031ce3b1be37c00639c743136c800c194bf6394ebf3b5b6c4143706ee4eed6001830d16cedafb60005f94e89e287ed700183297ec729d86afca0dd6e84b6a414345b4cd048c3564962ded6, 0x17e768ab0833214dc6cb0018696060c5777e6fd5fcbfd7ff0052f91cae4c89ab9fea26814ccd75b100063d576aec0061ac197e6e8eb84ac97f626cb1daac0a5ab3a5e53b63ed63dfb636d5d1001b68d5cfd34035e0c6da, 0xc18aeefcce9dad214dc1bb96bb580060c1718690fac029f7e6fd5fcbfd7ff000ed2970536199dd6f14f6b000c7487d0f800bf339923e0c560ae7644f99eca2765800c35832e8abb1e97e76225f495b2e449b890b05476ec4, 0x4be6806bc19dac0030d2c0c18aeefcdfabf97faffe00d887c923ecb8ad3a53a2129ed148a5ecb0018d71e135d880030d5d15818315ddf9bf57f2ff5ffc01b10f92479cdb2f6b48e3226ee74c85da83b4dd8003ff8692fac0, 0x9813e4f7ed7000c78f9419dac0031e259d960030d60cba2aeefc9bb3126888fecbdadb61586db4e89e36bc75db86ec00635c784fb6e0009ed300f7edb0018d71e94ddb0002e8e0c376624d111fd97869602bb1e97e697cfa, 0xc7fb593c000c186ef5b61abf37eafe5febff80365eb44ad745602bb29e3d36c6d1560ae76b6d750aa276ec57dbd19c92edc2c7246811274f11c8b1800c6a58cb1800c748a76f000bf29d0d050883291f6e800bf31593a4d5, 0x18e0e89bb00186b065f9ba23d15dac037695b5a6b62c69e274a12dad3113a4c08a452cb1800c35832e8abb377ad0b1ac0bf23d12b2789d2644d16d696a6836b000c1868b0d2852c7745602bb29f7e76f191a572d76b000, 0xbff801092bbd8eaf4e88d79ab0ae658dfd99aea815014be848005f9c3458f50121d3fafcdde0c38f2d559ac0d987453a0d79830acf78d89ed3dd2b2120017e70d6a0243a7f5fe0c38f04662a56c7e7c8789d10018e0e39c7, 0xbff801092b956058f4f921d409d26aab34953e4a06ba8baacc0061ac197e6fd5fcbfd7ff0021257258f4fab04e93569eabbda3a8090ebf37671e476cb9f3409238df836acc005f9c3458f50121d3fafcdde0c38f7eafe5fe, 0x237744005d1c35832fcdfabf97faffe00436835092b956058f4f921d41176316a42372236b000c35832fca1256058f5020dbf57f2ff5ffc00ae50dce057671c90940d9718a4291bba20031d21b436002fce1ac197eafe5fe, 0x56106d23ce6a51b2a106d60018e48790f0017e70d60cbf57f2ff5ffc008495ced82c66ef4f921d40ace2ba0d4377449924a8c449ca0491566002fca0dc35832fd5fcbfd7ff00212572ac0b1e9f243a82e8ed624fb1a44453, 0xdac0016eb11aa97440024a622acc005e0bc2c9525000bc57918aa1200186afc963d404874fa12db0ac159ac0dac97d254f7ba29d22b96300186b065f9bf57f2ff5ffc0058cddea0243a7f5f9c7425b4559ecc85643d602b9, 0x855084dc6e00018e48690d0018e48a11400052c9911b90f74c00635c7a540a8000c6b8f09d93b0018d4bb17600174ae9b23ba4002f35e765179c003055bb5976f80060ab76b5edd00159f10ed7000be186b05aa9746b9ae4, 0x576fb26e6e200034c580edc358336846250a8891a4529b853b72000c7488911000c35acb57ed0dc60035113b2a174cbb61ac19b81fe90edc30846e3ecd67b880061ad5fac8ceeb78a7b840063921c4380060cbf24508690f, 0xdc6003718b01db86b066e443fb94fcc5f9b853b72000c358335c6a043f23e0f2bb7d937372800dc77e4838b08c3b91f616780fb90006352ce59c0063920e41c0061ac19a88bb13b2a174f710ed161b8f726b8d4087e47c1e]
private def sub_c_0_2 : List Nat := [0x20f303730d8dce00203bb4d8906373000c6a5a0b4000c1853b5b11f2964c88dc85dca000d39dbd43b8f0d4548c2677506b284aff08a6e40002c069ee3d4269e2a6e3001b8efc90716186b726a780eed36242d835a80fcc61, 0xc357e4f96e89d087f74000bf27cb6260c23fb9e34becdd00030614ed6db970d6e7dd1abc876d0da514cf7eb7829b9c0061ac197e5fe0ed16034c83c53dcca145c4c0dd000372e1ac185a0a76b623f7e75921f7f83b4580d3, 0xc357e7509db34fb9106eb7dd29d238e9fd5f095fe114dc80030d60cbf31636c6e898da9dfe3f921dba40060c29dad88fee8d444eca848ddd00030614ed6c47efcee71b9a9df66e8912c78d04c6dd00030611fdcefb35394e, 0x8750512b6e90018f133ee30018d4b0160001b8b71ee4dc1ba86e6a7dd2fb370000dc786b59ee97fb18493940d71a820fee9001b8f0d5f941badf75ee98e29d374800d3fabe12bfd24fbac0061ac19b9dfe3f921dba8006e3, 0xdd2370d3c2182c2e0871f98cd01f1fee9001b837291b26452f7160cdd3bb3629db8430585c0d83f316b74800d97b8e1bc85d8fbb0006e0237b8b0d6a77d845359ee93b70975069f8b9ba40011b26452f0d60cba72a771ec7, 0x5770969291421a43ca8403dd2003061cb23f868e39a23123b4580d38a53008dabb57b2b771000bf3b8b70160dcbba483eec1b9a9df66eddc0000768b01a730b76800c3583201c0721dbb0006e0dcb7e4b011b265b8b0d60c, 0x2a12dcd052bdc80006e6a77d9acf7700095b2b1656ed00109612114dd8003706e9d45b9372000dc5830e5e1a38f7e4a5932237b1765ce6dc7ba656ab957ab2a976e900052c996e2c1872c8dec5dc7b2efc96023f868e38f4, 0x8a9bbc0011bd6fba750ea28bfba40060c237adccec521b1b3afc9b8dc917df63f985441f7480027654247ee40018337018934447f74ee433bade296e0001b93706e9dc5830e591fc3471efceecd65abc7a10eddaac3773f9, 0x18f71cc8f83c3dc7b800c35b809093929fb9306168dd37e778ea7229bba5642582aac0e1247915bc40061ac18fe61210ede2003065f933badcdc11bd9dba45c6efdc9bc06e3ec8a9ba4005f97f30a883ef0001a87511a7, 0x8de7bc580d882afe7776f0001bc4580d3d9db380061adc04849c94fdc9830b45f9d9dbc86e6b9de717c5c6f07f2ed083c03d9c000fca341efacb57cd0de60030d6e02424e4a7ee4c185a22a46f3f28d142a891ef343596f2, 0xbcec46e96e02d04849c94fdd2534a593290d7480061ac19b80b412127253f74df9d9da87511db34fbc069a7429b17c5c3f9229bba1294d00186afca0d3df1620a935d5e5340063cc7b8d49a94d9f64d4001a7d4586b066ef, 0x154eb22f7dc0003165d2b096198e6ce00186afce0cc378770f61fdae58ee95e2bc8c92f03065bd5998930a29b79eed5d200186b7014d2424e4a794b26446e4314d00058ee924aba40030d5f9c1986f0ee1ec3fb5f6eedf, 0xc595c779000c6e14028000c6e288510002c6c4af2311bc786afce0cc378770f61f63ac6b6bdd2b08c17165655c9bc400592b48be378000c357e70661bc3b87b0fed7ba4c16b2da45c98b367586b08c9ac2adab4564370586, 0x72ce502f979001985a287914599d0924a62578d92ab366cf24bc974cb6ef42fa3dde6d61ba97b0a4ef8bc800bc084989240bc7bcc0063e2e85d00063e2f25e4006371142280063712a25400637130260005657cab7572050, 0x6c195f2c5f16b8e01b965b3c43903d654c965ecf10004e79ec6507d2f60007f3861c83900063e24849000018cc228b33a12494c4af1ab3acab916ed5dc595a18e56aae2f977909812a22ae62fb7c46248fb450f2400bc957, 0xf0b51bc97000006b308a242492959d655bac4af1ae4c595c542e9fd5e5e4ed1243c0770f164e0a0a459c87928d99102b6604e9b5e5ca827253cb41709cce1b53146000681da47570c0031f1702e00000c66168a4003c95a, 0x4de9a2521790018dc190320000633095acc881724ad30f2d50bfb442e0d159c2a7cb2d9b38a6d65fa1c30b6a5aaded03b653ac5e5f2898b98aad37d242f20000d661cc8d98ed1dc9500e537dcc7ce260bc800c6e0e41c800, 0xbf33df4fd43d6e6e360ec09cc7700001acc2405c55ed7083a07f83d3ac0000d01866398451659625990ad2050f392413b455a6ce19b3542fed10b82456697c0bc9e0330d71b51045aacbdbda07682759f289806573155d22, 0x8e46888dc8554e000f161ac187715d8f4a11b0944c3a9ec2c35a4c054e0030d1dc29e3d3060d333b0575069f38fb5765c3ad8daf7611278ba788005f93b89d0f11dc00186b065f91a6676a19c73a3b555cecba507880061a, 0xc35830ee256bf2ae55ecf64e9b227d4e654e0030d1dcd704e752e0c4ac3d15dcf61a6677646d5281ae8e3c5d84bb08f1000c35830ee0f457678953e9f50b3db5a4c0d6e2c20a9dc00078b0d60c3b8aeca7aa7281b2e7b289, 0x1868ee6b8273a97062563c4b537291f29c5adcb6d07fb3db6910f3c40030d60cd65abc876d0da514cf7eb7828e58006352d65ac002a7c35830ee256d70b5256c8838faeb6ace0160b500060c33badc8dce08a48896a000, 0x6be404953312c778d253e513022ae62fb7c4688e59cdb32ef8372d14c3240370000f2b3d68d384c2e3f3c1064c20031b86e0dc001afd6577c9a6523be00139b65eba281ae09cecd8d9174f14d556252e7d46257684662bbe, 0xd60031f17727a0031b88e11c0000d66120399cb1ab3aca929af9d6c9c17da290059e55dac06e38e487501d43a5afee62fb7c41ac454b5796ac4a893d95374f5b99d8a61b80063e2a2544006370d61ac0001acc275b27345, 0x5f6f884508e0d6da8f632f2359e13883f6bacad9814a66cf2c67a0c27acd1e015c482dc0109b2078e50358000359848086b6ff93af6b841fe0f48206b000238b1ab3aca929679570d6f2e5a95127aac5e04a9d7a46f70ba1, 0xcb399f3091a2099e138b8c7021e74083c0000680c661202cc72ce676d47b19791acf09c41fb5d656cc0a533679233d06174668ef4ae23d6e0084d903c7280840001a03198480b31cb399cb1ab349471c90ea03a874b5fdcc, 0xf27b1aa65b65e1e8cc11a1d04648237ccf0cf06782b668089b81b20bccc010800c758f01582b000cc72ce612c6acd251010dc1adf289812a22ae62fb7c46248f821078cbc7f03d4e77cf3c3361a2418983706bc6d010800, 0x420000c6612c684925312bc6aceb2ae45bb577165686395aab8ef128c5e410a060f2d81b6339cae55c80658be2e01ad3721c99503d17b07c0840001a030cc7308a2cb399cb1a12495bc58912a3c00872bdf1716d71c00e7, 0x3e9b126b45850a5d24002b000bc5424d8a2a7d0370004e38bd412555df454358006cad98f683e0018becae310560f0006326040ac0063714c0880001a03198733e590424a59606069232c9535a1ce17dca358078ca87f144, 0xc9a3f9c66710560000d01828e4a43b314614c49fa806b15990ad205cca176f6343724db5c8905cd37bf4199446eca99787dcaad4c1f35c2637e138a6cc8a565ace52554395523356761aeca96d6060af18af15081ba8aa30, 0xcd6719f00950000680c023cc17d5996650dc4c733062cd405f2b65d192601c73756e991c6707a0000680c1295e2c95a9b833299743f3796f6911200400dc002fa88943cfd0200000344a4a382b292101b03430f2dff3338a, 0x80d99c51b00360000d018cbb982fab325e2c94c01436f2cdd225f46f5949200400800000d0766280f0113253cc0af30332bea08c4487a2b01b821895cba1f9c682b0000600d678252d4d788cc7286c15713007a40c82e4b, 0x3e4b8b906bc90cc2ca88908089421b1e768fc1e408a03e0000d3df3a4f7a52032086001855772c754ab1876424acd25312bc7b5ab2b25de0019fa0b64207c9d8d151809d26884000006b3001bccad7f2e87e6cedc1c9e66, 0xbc7628033f502761b6b5655bab9316001ad0c72b52f704208b173140780ac0d8a25e3576b8e642b48173285dbd8d99afb426dae45c912a3c01f2fc5ed32a17c652d5c806cd528e76aed919532f726cb91e8e569ccf0bda6c, 0xec849252b362578f6b5655c80077000100154ab1876aee58d0924a614acd895e3dad5956eae4c58006b462eb0dbc009bf500d6298a31cad4bdc108220780ac0d81f04000400018034c2aa95630ed5dcb1a12567bc125312, 0x66f982fadf4204398c004204d99410e5d5ab949bcb7b05682122b5c69a41071b290816a50e2f010efcc21800beabc444a1e7e61000023c46cdec15800c6e28410800b276957c820001792f15e064807c005772c6c2aa9563, 0x648db5bce4ecccaa0af9b07079c5b03665aaca997def252def2919a6decdd1c0406b8e011fda9cf887141af09b21b800025030108136653019908166055c10dc1b8e26399831647206dd1b80ce0860001281a03199199143, 0x68cda40c83d0000940d018084b56fa826cad99410b24669948ca2366ccd086512a36039ccab2f722e4d9b9ec36c17d52095ca2cb872b4e4d81aed4af1112fcc5b3b276244850800c6e29c4a8000340940c5f504d95821665, 0xbc9b19706bb52bc44482a1af8fc83ed1a2b319238f887c090003b276244815000030068150fe68199332e56bd8e45b68247039a73787d2bc0faf69950bf94741b2e6c6d39af8e520ce0812000cc20f732e60beacbccd366, 0x65ecab2b62e1420932919a68c0900002503154ab1876614006eb5d5aee58d5981fbc978b1662e6295a18e56a5ef65c1004304c084370a1084b56fae56ccac900332a65f948cd23607a919a109540b7b03ee7f6e0e44122a4, 0xbc4c53165686395a97bd97087958216650437900fdf50dd9299532f048d7dc1b90cccd3c3115e72205efbe5104800012df504d9942130a00375aead52ac60803b5772c6acef1314c595a18e56a5ef65c2181fbc80843764a, 0x3756a95630ed5dcb1b0abacacef1314c595a18e56a5ef65c10026cca10821e560499809615abd99a53964a722ca99787dcaa17f2894765cd7d6ab931cacf19801c0480001281804cc2800dd6bab54ab18200ed5dcb1ab3, 0x40a176f62d30544b1c93916a84c6fc5edc959a51f342654cbf261293be6532283e6b2cd538a6c54839435b3bb52bc5425153e5b1123d0b1a66761f49a182b7a2c5712ea4f58346db989081e800cc9995c502a0000940c01a, 0x66cdec15a07712176d4a1c5e0221fa060000bc54221e9b0174000250499941eb760f632811e6428f9c41e8000300940d665048006ead52ac61dabb96361575959de26298b2b431cad4bdecbece6338baf201f00d9833215a, 0x65e17800105cc621800025030cd0ad0797e93626c87b0d00aed32c32b8a46a4b2b0bc1780063710c1ec002455e02210ebf40c40000c01a04b98569b542b41e73201e2fed11bca4568b96733b61332e28306405aa41151061, 0x418b2b431cad4bdecb82407b98733e5903c2573215a5a61e5aa3452fed11bca3f48acd03014266cd24315a90bce25aca0c2b8dec120000340940c2f15446bd9a5f2be09acad079508178faa1ea2aded39ad5682219b51eb, 0x48b54ab1876628dec1585db2e0f42f2e0aab5d57c83d000c098255e0bc0000c01a04ad400f6612b41e5a29af04ecd8132d36a9990bfb446f29150d2809a20f40001804b5dcb1b0a00375959de4bc4c92ead52ac61d98a01f, 0x688de51f862b520f5a4b382520f40001a0300972c826cc2b4daa15a0f39900f17f688de522b3468a6bd9882766d7c01ead52b8d7db533cd0eda01e80003006812b5003d984ad07968a6bc13b3654409969b54cc85fda2379, 0xa1618000025031995c1e5d258db5bcb7bc9c57d2335523039903b5c1c6ca42ed74108869f705e0002090bbee0ba0000c025034092bb963614006eb2b3bc97899201faa558c105d5cc399f2c81e04c2573215a5a61e5aa17f, 0xbc601b33463ce6c0ca9ec722e4d9b85f5539455232e1cad399e17b4d85f80e3300c15d2b40845b8c72cb96e0c434d3a3af22a4487c4363850cb1fed198c17800552608c08b181fa164d0f7c547865d026c7f0c40012827e, 0x48d682f194258db5bcb7bc9c57cd8246338cdc66b6b6bc41503b5c1c6ca42ed74108869f705e0000940c01a07b995c187cc82d69852d5003756eb65d6a60ac10824aa558c3b5772c6acef1314bc807c098066843299532f, 0x706cf83e10565f905bf3535ab975b3346360065c8e5112a000128ae4121b800025ccae0d9f07cc82dfb2e92c0dc1880001a04a0f732b830f81790515bbde178000250340618503dccae0d6a801bab75b2e87cc82d4c15821, 0x300f732b8367c1f320b7e6a6b572e801bacc2810dd5aa558c3b5772c6acef1314bc807c1005eb316a5822f0b2e10c3164a328cbdb3346360654f606e032e45c98950bea0d5232e1cad38bda554d94542180004a0680c665, 0x50a0900001a0dd5dd38bf500d629855d6baa77d5326ca1691e4f49c4ac2840006264575437000646c86ea062001886b885e0000680c02507acfb32b835aa1f320b7ece610d02aae664cddc01021d37ad97b6f0860001281a, 0x5677900fdd57ea01ac561bc3b87b0fd52ac61d81203dccacf821931ccc3432b1456dae45c25edc959d1b3673654cbc949df69e0fb265f84d89c722b59548182ba280a167bd23932d9e179836b594a2875c1394ac68229d0e, 0x26410c53ecd8ab1893c21fdb62b8648002977e55860c9aaa266245229c2b8006bd444ff76d8ed14e0031f13c14c002870d734106078ec7170ac36d8a1001ad35b4520860031656aad0c701e80003006812d772c6c2800dd6, 0x58c09bf500d6298524726432c50a891984e4a7ec03413ed5cab0a7a2840001a04afd40330a8a71c75c12414d27a891a019800012ecf086284534718de5a05080004a4cb67a4750babc218a114d1bca716b1925a065800, 0xdaaaf469d3d1c8000ceeb798233c001dc4adae153cf6576b527019319c000128cc50babc21d0314d1bca71682d73d8538ed8aaff7610cc000094664538e3ae0535071980001293929e5a283d4314c6e237ec051339a840cc, 0x14d25681a561fc0008f94e2d05af5b41472cff4878e9001b94a59dc4adb576a1a2397b6d6a2bb1d0000b18137ea01ac530a1423305080019846f7294b3b8958671a250b214722bb198003061e251268b0d1dc4adae067c85, 0x66c448006a58ae40e12967d8517483000d75af60b903000fd4036af1e93162bed8204000ce8d382b50c7a10100058c09bf5b142875b9ef1603a0748ff34436142a8982895b65d081420007f46f1fe0000d0257eb62985124, 0xd7b1d36696b23200142a56273b5089456dca464000061429d0ce8d32c604dfad8a6147bd06901d704e52b6d4204419429122c1b962b1150003a4891120000976a2af50bbae2b4d321fb12870a64d6fe61c0ea1844c496827, 0x20515e12919d7a4480001a04bafcf921b2331d8920a6a1d270d111a0000952b139d70a14891f2437438531198e9b94b5c62224000b01678c446400256272464b0167dd644b66ebd22400012a854ac4e48ca4726543b758a6, 0x8adb60a3000034ff61292828a000939282844a0005e7bcd796f53272840031f12825000012d128ec2989e000db0ed2450f425d0649a00021a41cb01677fa4b80011500c2853a19d1a658c09bf5b14c2b5c1394ac44b5291a, 0x1f643487c193845263121f9a71588f94ed6d312872b014c9ad331fa95aff287c462952a47b151a6a9a1665d29ca5240001a1ed4d648ac45986b1c9151000068ed1df946528000252805ae482bb28d1d35a0a6a1c524004c4, 0x614abd530a11a66753a28022a44880a472645248900029253cb414a292000a56b2d5f0455cab0d5052800025d4ced0e14251f7aa2482b0d973ed42c74a1c298a50002684f357a78292524000252684f14296356607ca2ebd, 0x61409c80a4708e09c00163026fd40358a614284809ef2645242380004adf53f373064989c191508e09da4827000095beb3e6ce3281505f08e1f5e98470000940d1293bed25a9821cba651e892c08a45400163026fd40358a, 0x8e44a892564c098a519150007cb6245722400012b194d6999344a708e000b1b0abacacef201fbaafd40358ac378770f61f224df5520a14fc1798356604e6741380000c2853a0d37eb62b0de1dc3d87dbea7e0bcdccb1813, 0x82843ca8800d3e71c8d94b90a3915d9570005263895126452c6b9e2830360a88008e31d8b01510000681292414d270a4800034095526a0243a7ce39635677900fe1bc3b87b0fa744fd5a02f31c3a6c18e9566b96b7993d85, 0x3be6386c6d82c0daa11cfcdd43e01380004a298fdc5c2b000090e9f2a2958ac1ef265ad4a8800243a834fea5548454a8a562b07bc996b522a000129dca0e52c534712b000090ea0d3fa975f9c72a339923957d6bb435bc17, 0x22bb2e53a6e6cd94cd866822a0001281a6bf28d37366ca66c3341150000680c563048c42a92f8003756eb5772c604dfa806b14c283b02738fa7c90ea0d7e455c036e6faa98a88d333a9d1401122b14492b14993943a2e476, 0x726d659515c22a001a902604225cace6870682cac800035938d83e62b20031b89712e0000d0256a4d7f2e6682b06c1383662b00000d0256a4d7c13668cccaa0d82ac6cd48d371580000940d35238fa7c90ea03a674b52b5f, 0x154ab1876615628033f5aee58f0d813c3b87b0f801bad7555981fbc9788122f86200f4139155c1556b32f90480000d0256a55a02f31c60d59ae5ade64f6158c9152b04a4ef9596fcd4098e661a0cf811b84cacb4f34df6, 0x29b789922e0bb15a193b26bd21000001804b978210266a482dc187cce79a3273372bf9773637919ab55b838240ed71a69041c6ca720b5348d9803b62cc5db801ea38146c417b8270816a50e0875defcc13800b2e0f18a027, 0x795a18ed6c5f2c1aad5a05adbc2cc304100af90d129b762411cbee54a1ce68d4c33c689e803c0019781320b6a4e0c2107cc82d4d6ab7048d9a32766014a8f1f712900104ad083cb66b701e000aab5997c915000b7ac4963, 0x62b7e70661a2c786ca6dd7c3ac770f56cc3ec1b10959001552b2af82b00000c0250359781320b6a4e0f3415f0841f320ad56e0e0b2ee6c6f281dae67c700d4d23673c9ccdcd8024aa558c3b04022a849893152c75eec658d, 0x109626bd95c625bc16e15e47028df715e0016bac8da32bcc10b95922bc001823025ef58cb6ae5abc5c800563b44b68b6800aa5641732dbafa5780016329a56cae000284c66ed31149456c00552ac61d8ac311af6b788ad8d, 0x9190d0847dc56400024aa558c3b03c2b2b74af589af78b37003d2b8c4ab8b1060d7281e0000300972f04204cd4905b830f99cf3464e66e57f2ee6c6f23356ab7070481dae34d20838d94e416a691b30552ac61d96ea1a, 0x4a09f2f04204cd4905b830f99cf3464e66e57f2ee6c6f23356ab7070481dae34d20838d94e60620bdec8adcb5221d77bb12ea000ac58bae858cae310bc97218297200091aa95630ec8e05185d2b2562c5963bc978d8c15e, 0x7079a327660aa558c138840841f16ab70c82d4f2ee6c6f39cd9b95f19ae0903b5c69a41071b29078578120762b2fb11cbaf04045484975b477256e2f9de05dcbcaddb125d4001632b9792bdadd2f2002de5c36085dc00018, 0x20838d94d52ac61d81203ccc009caf1722ea15b3e21aad02104f1999a2c417bd915b9bc2d497904287177d89b593613a99c00154ab18764728d5f7b2664f77972177bbebe5805c9b30bdd6e59133200012818cbcd481320b, 0x700918d80240ed5a0b921a1085d42b09e333344ce5a35b9bc0bc8210e76256ea7d33d661822beb77530481a3518f40b900004a0632f026416d49c18420f9905a9ad56e0919c165dcd8de503b80ce79a3273372be335ae34d, 0xec8e552cd1332000bcadc2f200012563aa5bc2d49795f1626cc2dd2f2002c8da35ee5d40002503006b2f026084d4905b830f8b55b8668c9d98320b53cbb9b1bce7366e57c66b8240ed71a69041c6ca6a956304e0f0af67c, 0x2bf9773637919ab55b838240ed71a69041c6ca73008242f905a9a46b136353e999040b5ed60210bafb1d7bb12126700001804b9781320b6a4e0f3415f0841f320ad56e0e0b2ee6c6f281dae67c700d4d23673c9ccdea9563, 0x3154ab1e5e04c109a920b7061f16ab70cd193b306416a797736379ce6cdcaf8cd70481dae34d20838d9495e2eabc44499c2c7792f182203606c000250f406c0d800030096a95632b1978210266a482dc187cce79a327337, 0xb77538451a552af501e00049407c0f800030096a956304f978210266a482dc187cce79a3273372bf9773637919ab55b838240ed71a69041c6ca720b53cc00901e15e2e5684ba9792b006ed4af862166188b05b9006c00025, 0x601281aac754b78027cbc10813352416e0c3e673cd19399b95fcbb9b1bc8cd5aadc1c12076b8d34820e3652cbdc06416a691b301b00ed6850b882b524a57c3105896758130339d6f11caa5332fb8cfa7f0421cde85c8, 0x7dc15a68cd84ea57800018ac754b78027cbc109a9026416e0d6ab700f9905a983cb1686b3464ecc021094d89ad0e0b2ee6c6f281dc0246ce6cdc3b5a95f0c416259d604c0ede23954a6658ebee4fb5b010873b915394a87a, 0x22a4243d00003197813352416e0f2ee6c6f21083e673cd19399bd52ac61d8af2390404556b95e00006012e5e084099a920b7061f339e68c9ccdcafe5dcd8de466ad56e0e0903b5c69a41071b29c839f1c035348d54ab1876, 0x781eac59754342109483c0000601283cac754b78027cbc10813352416e0c3e673cd19399b95fcbb9b1bc8cd5aadc1c12076b8d34820e3653905a9a46cc00903b589b168684207a43821d7795eb58085f73ec472ebdd8820, 0x6e19819bb5348d9b1bca0719ad71a69041c6ca41381b03e58c1e07a2ea8e05185d2b362c0d800cbcd481320b7079a3276605b8bc444d8b3381e80001b03e58ea956304f9781320b6a4e0c2107cc82d4f3464ecc0b55b86f0, 0xa981cc1e0000300972f04204cd4905b830f99cf3464e66e57f2ee6c6f23356ab7070481dae34d20838d94e416a691b30552ac61d91c0a37dc09c00025030092a95630ecd4b2f02608482dc1e68cba1f16ae4e2bf9cf20b82, 0x65e6d406697013a630760fc2384b09e15c2e7319562dce6b572e996b1598199362046cdc0be42ca4399b828c6f2358cd33f42e0f1909e197410aa6cbb35605c0063d58c1080033e5aa1f2b181b04ec3f7830eb928e552bee, 0x28e1f5b6b93caad7341e426b494112330bf121472e45108cb88489c799a87513bc02e001f23ca24a42400025d6c4e2e208400006812818c18122ab62cb8ab96abb04b436556fd975b9625a6080b8d9c99f2bece01f33b69a, 0xfa0fcea17c2c855250b1080001281803590c245c5c1955972d5760971b165a1b2ab7f3934c67cafb3807cceda69979b5b120334b809d3183b07e11c2584f0ae171207319562d32cb55af673cbb996c51bd10005f325ec, 0xc2e240e632ac5a6596ab5ece797732d8a6dae4cc0194d07909f8b854fd8d9123309802043edf81cad7322b3b65c9c5280840ac0d84e0609f0f908497a59a4a49c158acb2494411ca131c49c8600018f88e11c0018e0ec929, 0xce6cdc0b5a1b2ab7ce662d32d62851856a99a9c214339764a442000c738e80b016000063218250358300bd8d091716ab2e5aaec12e362cb436556fe72698cf95f6700f99db4d32f36b62406697013a630760fc2384b09e15, 0x5cba84f085d2120000d01804ad30305ec0479c0af8e6ceda699f6720f9983210d66b838d94848b8a6bf1b69dc1805ec6d564feb96ababe60971ac480cd2e0274c60ec1f84709613c2b85d4662ccbade56ab626e085e600ba, 0x13a630760fc2384b09e15c2e240e607cceda6997e2dce6b572e996ce16280bd8d0c17b0d795fcc0d8811b37c6c39b21370d3a9fd4619a6f23590b8166b9300718ba65220842109798ea4de111868058006392224440062c, 0x3998b73b69a5aa1f32e996ce162b21376d5cdb5bcb7b1aca30afa176b839871b2910405c11842975530d38600015365d9ab0460019082702e0000d025030122e2e0caacb96abb04b8d8b2d0d955bf9c9a633e57d62406697, 0x120732c54ba253a87511a7d632edf26b3138191f418241e2ca0ace8d704e76c4690c800138b215489b28588400006812818091717065565cb55d825c6c59686caadfce4d319f2beb120334b809d3183b07e11c2584f0ae17, 0x32cd319f6725aad782462dc195597287cceda69979b5cba1809666ccc01f5ae62c4fc94042330bd8cab326653298dafc64566a395975c5aaec12e3589019a5c04e98c1d83f08e12c278570be73d068900b5a1b2ab7ecbabe, 0xcba1f16ab5ecec1234d62daad71597ae5b438b0e609036b55ecab0457cb7c0b060cc0cc09666428e1f736194caad0dae27e1cb8d92832ebf0210326a70852ec94be11481581b073a183be2041637a05800025c860600d670, 0x13a630760fc2384b09e15c2f718e6b03aad716d0d95446b7c320640012ee789910c800172ae6b16180002466683459e34e2fc81f240480000940c01ac1962406697013a630760fc2384b09e15c2f62b3834cce46599f665, 0xccb990ad079bd8db72507dcd2cbdc883ebda17f28b2e69c39484800c18182ab864d32c12e286400190c1281ac18182ab816d0cd7cc0366bda0999f07cc94cbd9512a32ad0873b57cd8e150595a12a121ab01c5ab62406697, 0x4a06b3618002da19b35ed04c42706697b14108325581cf8b2ab25e6bede146d89b186f9c288141603004e98c1d83f08e12c278570bdc739a245e6073a365ca474ff3565e40063c4ca5c8006371222440001804a069b133e, 0x2f4241c295a67d6334cd5757042473a5eb16854df0810f992997b2a68482c4a8486ac070d985f65c3959817e7992143993376b238cd25f2e5326a8d205f5592b509f5fa5b1e396c000095001ff03e66800191357324bd000, 0xc2e5e4482239805b0901cd8b4ed4fc99c7b53256727bb271a96d965b2c5940063a464670006430340974bd8a0859b00b6866be601b35ed04cde306064c5955aac28db1203004e98c1d83f08e12c278570b92a32ad5cbca23, 0xc278570b9655333fccd1729926285cc1c2ca003218250359b1c295a30005b43366bda0999f60cd2f62821064b198b2ab699aaeae2c492a32ad5ec5a156bede2ac28d1025403e64a6544247380c013a630760fc2384b09e15, 0xaac6fb4cd57570594edcb2966bf4b2800c860940d66c30005b43366bda09884e0cd2f62821064ab039f165564bcd7dbc28dd4ee159f07cc94ca895195684d5d0595a12a121ab17ec906cc2fb2eb1203004e98c1d83f08e12, 0xc1f84709613c2b85ec512934e5b27f18a2e5238bc800d4269e6416c00190c1281a03005b4335f300d9af682667c1f32532f6544a8cab421ced5f363854165684a8486ac071bc1b35ab832c480cd2f629650420c98b2c6558, 0x6af9b1c2a0b2b425424356038de0d9ad52129c502e0cb121931658cab1558df28dd3297aabab82f32c6583215489b28d0640000940d66c30005b43366bda09884e0c0c956073e2caac979afb7851a596c480cd2e0274c60e, 0xc2584f0ae17b153f89c1f705f320ce3ec8b6ef6a8875a011ab5c13939bafe5a1b2db07ca3387500122e0d6d13640031b82f05e0031ae3d2a65e40064304a0680c16502da19af9806cd7b41333e0f992997b2a254655a10e7, 0x6be0999f07cc94ca89519568439daba0b2b4254243562fd921bc1b30becbb06589019a5c04e98c1d83f08e12c278570ba231737145c80004a06b4b8642f20256016530005b4336632a4ab363852b5832c480cd3183b07e11, 0x4a06b4b864d985973618002da19b35ed04c42473a714164a8cab5770a817065890180274c60ec1f84709613c2b85ec50753f25ca642233ee6285cd59b8b0774c9abaaf4768f2e20ea003218250346000b6866cd7b736385, 0xc1d83f08e12c278570b98002da19b312a32ad5c3258a2e46d1119f92cb9b2f682621239d38b3e70a816abd1d5caad2c5cdc42a6d8000250359b0c0016d0cd9af682621239d38b3e416e1502b5fb8b47b4cad0a3a6d000643, 0x190c1281ad2f628b91f9532190b2816d0cd7cc0366bda0999f07c68439c951956af9b1c2a0b2b4254242d56f1832c480c013a630760fc2384b09e15c2e6d1119b6d32c1316cef5486d00064304a06b06589019a5c04e98, 0x2ca05b4335f300d9af682667c1f32532f6544a8cab421ced5f363854165684a8486ac071bc1b30becb872b305aa42706589019a5c04e98c1d83f08e12c278570bd8a2767e4da1383ee0bdde0579de97aab5c55cac12ab9b4, 0x32ad0873b57cd8e150595a12a121ab01c6f06cc2fb2e1cacc3065890180274c60ec1f84709613c2b85c9c1f705ee1a2d9b23387cb621469d0ee46b8490ce1a0168028636842bd8b100855f40020018dc1682d00190c0d025, 0xcd8e14ad60cb1203004e98c1d83f08e12c278570bd8a0ea3714c9b40052349018a39ae1a2ddc7364670481f2d893a1dcc680d0008006430340943a9b4d2f6294c8dc0c85e4b2816d0cd7cc0366bda0999f07cc94cbd9512a, 0xb120334b809d3183b07e11c2584f0ae170041d4e6a8ec5b55ae2ae5c589f9285576082125d0020000940d66c02da19af9806cd7b413378c1971ee330451b55eab2e50ea0001281ad2e190bc96530005b43366bda098ca92a, 0x212de102e0cb120334b809d3183b07e11c2584f0ae17c5b55ae2ae5c589f928223aae211824ef0ea003218250345940b6866be601b35ed04ccf83e64a65eca89519568439dabe6c70a82cad095090d580e2d5212de102e0c]
private def sub_c_0_3 : List Nat := [0x4165684a8486ac5fb24378367832c4809d2f628b286458000b50eb10eba66abae50c162ec621556e6fa6e4df95c88401000c860940d58a005a84b2816d0cd7cc0366bda0999f07c68439c951956af9b1c2a0b2b4254242d5, 0x68439daba0b2b4254243562fd92084b7840a0334b809d3183b07e11c2584f0ad89c2f86110a20ac5866d326c6421ac3a80003137e572210c800321825034060c0016d0cd9af6e6c70ad7c1333e0f99299512a32ad0873b57, 0x101630df223b8e245d1109ab0979bc28d005929953562fd921979b34e2816c5129d4469f5886429eaf03ac6b3cb46b5d972b310748506400190c1281ac19a66ab860d386000b6866cd7b7363856be0999f07cc94ca895195, 0x70a82cad095090b5538a059c81925826c642a928d06400190c1281ac1955b4cd570c005b4335f300d9af682667c1f1a10e7254655abe6c70a82cad09509162d5bad5b12856720b9019a5c04e98c1d83f08e12c278570b98a, 0x1cfa66ab860ab097ac480cd2e0274c60ec1f84709613c2b85ec518a172190fcbecd4307032000c860940d018cd86000b6866cd7b413109c1955873e99aae182ac25e6bede146d89b186fac5b3e56e4a8cab5742a6cc3e342, 0x12a121ab01c36617d970e5660b553880cb141903ace4173aa65856a3b6bf6593d90d427df406400009538b8540a9b190aa4a342e400025030e15029f9d432c258b215494683a80004a06b3618002da19b35ed04c42706556, 0x5eb5905cbd50e61d02b837a363ca2741c39a190000189672c97e87500190c1281a0319b0c0016d0cd9af6826213832ab0e7d3355c305584bcd7dbc28db13630df58b67cadc951956ae854400020f992997b2a684e150595a, 0xbda0999f07cc94cbd9512a32ad0873b57cd8e150595a12a121ab01c6f06cc2fb2e1cacc16a909c1962406697013a630760fc2384b09e15c2f62ac5d561008574cd570c0adec655837ca352f064595a9c3a9933b739d7ed68, 0x1045943c800642428b2800ac75483b659cce28d1c3ee214001a510013e0001281a00405b32e5d1944b1b6b763601900002503405b06180d0cd99afded04ccf8010645cb55f4cabeb8a0080064304a06801016d0cd7cc0366, 0xd337158262cb436556fd97b8d8b6c480c013a630760fc2384b09e15c2ef301b1651773013b547da25fca3138a6921526188000620f941a2fe00012c4c81a4e0b280004a0633095a0f39900f0265a6d50bfb446f285d22e67, 0xb4c26917bed36c00122e59ccf9851cb22148fb8da000340125ee1b3000ea4b28363140000d01868383172d57d337158262cb436556fd97b13a60c41ba33d2da606d11750b0c40000300974bd8a08454353b4170183172d57, 0xa69249261c600190c0c01a04b687062e5aafa66cae2dcce27001661692d4356b8006c4a813354369715825c6b120334b809d3183b07e11c2584f0ae17122737162dfb2e6e8df3dc835598169b637800122e59ccf98579af9, 0x4ba5ec5042c1962406009d3183b07e11c2584f0ae1703cd244fae5aafa66e2a8b2f5a9da86ab00598756b806ee1e1bda076838b33388242ec12e309139b686caadfb2f8b41b09c36751f6897f378518e3138138003162df, 0x3b9659610465eca9a081cc5999c0b6ac104b9706557d338b43ca170fb62406697013a630760fc2384b09e15c2e27ee2a8b60971848b3657c734c418a176271e611c050e6477028001626c5d8d37c6fc1402800006b21818, 0x8b448c00025d2f62821150d4f8b2d0e0c5cb55f4cd955bf715825890180274c60ec1f84709613c2b85e069652705ca9a09c00006321825035628a86a75aa008323770f04a813354692d400f6abcc399356b802e0ded03b4e, 0xc5999c0b6ac104b9706557d338b43ca17b120334b809d3183b07e11c2584f0ae1713f7154592a04cd51825c6122afad0d955bf65ec5028d4269c4e0bb2cafa26693806c9da874d33e40a0001a72465940063ac718d4c6123, 0xd2e0274c60ec1f84709613c2b85ec516c06d2349c3b52384ce5497f82c371f64c8310000778eeb1a5fc001f906cfa01b00003190c0d0250c99659610465eca9a4b5003daac01661d5ae016ab772e01e1bda076820733234e, 0x2d6296aabe0c998733e5904ccd80f3496a1aac4fb2c6ef99048b54517ab4820782e0e019507d6f7ab10ba07104d05a701d0506205d18a340c79da1ba7445fe54ea1d4469e2c0280000625b42cda26280001a04b832c480c, 0xb2ab7f16d8a2e40da9a0bad9913c4f8000340940c00202c4a9a40286beda9a966570bab41336e6a86601400003590c12818c1962406697013a630760fc2384b09e15c2eb96abe99b8ac12e31cd2558b2d0d955bf65f16802, 0x5e786495000c860940c62c0045683c37905005b3236640b9959b130ce21f5b52d56f685da96ad70199f2ceabbe4d0c132d36a97d35603f10583172d57d33715825c657f62406697013a630760fc2384b09e15c2e97048da1, 0x1768052fcc9a4354495000c860940c62c0045683c37905005b3236640b9959b130ce21f5b52d56f685f33e596a5aaef934304cb4daa5f4d5820b062e5aafa66e2b04b8d68406697013a630760fc2384b09e15b1385f0c1b6, 0xcc8d9b32e672b41e32cb5240baaef9336260009a18265a6d52fa6ac104de73887d6d4b55bda173681e597ead7000fda081cb8ac12e32bfb120334b809d3183b07e11c2584f0ae176dad2545a5cb436556fd8aa661084e534, 0xc2f62b3215a40ad99a18786a57cb32a5c6dade756e67cb20999b349d56e0169b54260a2efa67157fab19787d07eda9a0ad5038dec3c89fa664a82109c5334d05dcc94022700001a03190c1292ac18b96abe99c5b8b014016, 0xb1469c6e2990ad53421179d992e89038613e6ca981f9254fa05d89f001b476c404254001c36c405d1d5d40d713e003218250300681460c5cb55f4cdc560971b165a1b2ab7f1680202d62406697013a630760fc2384b09e15, 0x3183172d57d338b44e6616c58b001665cc17d40b33267cda197e446bf9756ab7b42f9bb278e6050d9b23b5c1c6ca4410173d7715825c6b120334b809d3183b07e11c2584f0ae17cd0a315f25dce6cdc48355b436556fd97, 0xb8d65c1409ccc398199362cc59bb27b3eccb7d71b0e66d0d99afb4265e97723ad557d977346446b8ded460e33d685d9488202e27ea615008408ea69204f51f2379332c42ee3a0ba1af01414000a064ecfcc5a1760001281a, 0x6a37c0cc34ed58d701f89f0000940c01670ed2001667ccad7c6565d0f8191b6b796cda3af615fc8e335ae3291c62700001803409401016c1962406697013a630760fc2384b09e15c2f62972da1c5955f4ce2db8b655822df, 0xc1632c58b467a57c59b363100000c02502ce1da409c13eda1afb6ad0e58800025c8783014556d3355c3058cb1605ac4a7d4f993d69b5a17400012e430300080b6770f0de5b6b87d1c915a433d65a57f3220515acd9a4b43, 0x27324b5180a0018e31e63bc758e71e98b1c06b45e1f883f8300200a016a0528a6753a8a68929017f064780b59f931d630040018e31e635c7b8eb1c98523b1649f1532e73f62c0f017f1205f80004b90f4760c05155b4cd57, 0xb196240b3876902704fb686b9a1c016770f0db747170330d9927861cc2d5730380ab1aa6b52fdac43345d2b8b17a6c06697013a630760fc2384b09e15c2f629656a7a585035d6e307696e1ed0331068d433b898741c8e004, 0xd3fabf71c1f7560cc0500004a06306028aada66ab860ab1aa6b52fd13827c0b38769000b3b9700f0db7470cd174da2c62b8b12032c535cd0e661b324f0153e0fcee39854b0c40fb8840280002503006b06028aada66ab860, 0x1482306028aada66ab860ab1aa6b52fdac427c668bab18ae2c5d89019a5c04e98c1d83f08e12c278570bd8a6f681daf38232ee1756b7d68e2b420d401d4b28a86aca85a936128a0b72c88e1be8e71bdb316a27093a38d03, 0x4a1845a80004b7b02d80004a8142080003009401016cee1e1bca45c180a2ab699aae182c62b86da2eaac661cc0d89aae4fccb9d04966d5aadeea0b21d7c0ec000252e002c000180340940b3876900084e6772e01e1b6e8e, 0xc180a2ab699aae182ac64ecbcd2547d8c5714e4793795aaded130add1c91502b5166d7c3560920c3992c5d89d360334b809d3183b07e11c2584f0ae17b153341b239a393e09c13317e380003b572e2d05f800643af85e000, 0xd3355c305585ea0080b6770f0de5c3b486d4b55bda2613edb74701db18ae2c5d89d360334b809d3183b07e11c2584f0ae17b14e88901ca2472b2130f41e00000c64304a0080b6770f0db6f632c13ee1da43680fadaae38ba, 0x65e1841fb41039992c62b817562ec4e9b019a5c04e98c1d83f08e12c278570bd8aa723c8701881e0470df0bf6cc4e127503277b8c8ec442283800060c05162ec4d56d3355c3058cd36e66008a323a0001281803583014556, 0x5fa05b3bd8c70ed215c5890196288e93387f4b7718f00000632181a04b83014556d3355c3055800405b3b8786db93b2f5ec69371d47b7970fa3922b4813eda03eb6a5aaded130ad40ad4596336be1ab0490bcac8bd6b42fd, 0xd3756006697013a630760fc2384b09e15c2f62b3220515b7b3270610fad4597b36692cb32f36abe0b575637b1240fd130bc682071478e0595a9ca80f03113341b239a391f89c0e000009706028aada66ab860ab15917ad68, 0xac8bd6b411d5fa481b31239f1b8c1b52d3103ee2215300009527123000068df1200000625711d00190d960f200190d9b0f000190c0c01a04b71c0b09f70ed21b4002cee1e1bcb6dd1c9145d60c05162ec4d56d3355c3058c, 0x59c3b482c4b54050021399dc05e0c05155b4cd570c156344b7b44cdb74724517427f3d58c57162ec4e9b019a5c04e98c1d83f08e12c278570bd8a58010a9e03bd3fa34208ad0b62d43e8e06a23c079207122347560bc, 0xc15600b3876905896a80a13800b3b80bd12db7472456f68984f83bb120334b809d3183b07e11c2584f0ae171c0244568416a216c790f01a3ab05e5645eb5a17ee7a16a81c5d58c57162f4dd8a9f1b8c1b52d3103ee2216a, 0xb19a6dd18160c21f419c263180001281ac180a2c5d89aada66ab860b19a6c06697013a630760fc2384b09e15c2ecb732091686f30e698b0018dc1a835001a7f501218b86140063e2cc5980001a39a5c00060c05155b4cd57, 0x19a5c04e98c1d83f08e12c278570be18b1447099966690ae27c13b3f3b8e616b3d1c62362ea43b73e47dc3a30bae09cba38b80cb0cda006a62db401d3199873066e6aa1441a56407a0f400025c180a2c5d89aada66ab860, 0x13edb74703bd1b62cb51236cc48006697013a630760fc2384b09e15c2e380b803d1239e85a8ba571a6ec5036984ed777bec0f12a60e0f306c000129380f00000d02500405b3b8786da2eb06028b17626ab699aae182c669b, 0x13a630760fc2384b09e15c2f6281de8d0822b42d87d1c0d44780f2122347560bcac8bd4b51236cc5c090036310e8879ca9d43ac759c2601400306028aada66ab860b196240b3876905896a80a13800b3b80bab1a25bda26, 0x1bfb326603b0000080b09ccefa25b68ba70ed2306028aada66ab860b18ae00480cd5e3d29ecadd480d80001670ed20b12d50140084e67701783014556d3355c30558d12ded1309f6dba3866a45cf56315c58bb13a6c06697, 0x6da2eb065890120db4f921d62616389f907b0581b000b145435380c594059c3b48c180a2ab699aae182c609cceeae2c4e98013a5c1b4243b64a656c2529faf486ec27f901c1d83dd88ed20ac1b4be0d8000252660f4006d9, 0x271b8cb300092107c7d9380007e7508f71e6002c500a2a00080b09ccefa25b68ba013a7c90c711c00030658906c1e2c500a2a1a9c010161399df44b6d17402638bfcd5e2f00001a2381e00058a0145435380202c2733be89, 0x9ee48cb536606c00012a4f2d4000048bc29e4e70658906c1e07058a0145434c00cd5e9e07996a3b64e2736a6340ed22c0e00000274bd51d5e2f0a7939c196241b0781c1628056a7018b28a9c1e2cdb8cb96a4a045a8000f7, 0xdc7b628925f9193f4d58e00000080b09ccefa25b6b8706c6200658a014b285d348c180a2ab699aae182c62b80133069e804178000010161399df44b6d174e1da460c05155b4cd570c16315c58bb120241b1201784e4a78e0, 0x2a0031650ba69183014556d3355c3058c571624048bc29f1c41e8e09873e75d0bc001832c4d8a014540010161399df44b6d1740245e14f8e20f43c00c59454dc3b4805155b4cd570c16315c698d2fa90024d5911afe3b112, 0xd852ca56c255fa53c59d6a76c148d180004a078c60000346c0c58000040584e677d12db5c383631162805150018b285d348c180a2ab699aae182c62b8b1330f5d2349f31501e8e00000080b09ccefa25b6b8706c622c500a, 0x42733be896dba384fe7ac180a2ab699aae182c62b8017562c5d8907a48cb53426cc480c586433197b2c8f03181d4d1eab654cbc0e32b0c80000d01c0380000c009d5fa7f06028b17626ab699aae182c669bab003352004, 0xd2e2f2a8eafd3e0080b09ccefa25b6b8706c622c500a2a1a9d65153175153779f93388d20f1394bf188a096792301c92e3f8b20100002528250400140282508a0800c7c504a0800018383520bcb140296501670ed20b12d5, 0x96eb28215020140000b38769183014556d3355c3058c1399dd5c589d3002406697b1454c052cad4e5405e69fd5f544706a49aa1900207895b220a7ce606d3f4ffa5f98e9e002000db1b4603836001a60060e09aa024026a4, 0x27253c9080ad5e1929e9a0572b2a5b80a00162806004d720080b09ccefa25b68ba70ed2306028aada66ab860b18ae34c009d5e3d35953d822ae432000012484a7939d2f62802299019ae46e1a7d31078b36e32e470a16ed1, 0x1c0002c500c009ae4010161399df44b6d174e1da460c05155b4cd570c16315c589013abc7a6b2d4b3069e9882ab1ca2e87807a40c5e000b14030026b934e0080b09ccefa25b68ba70ed2306028aada66ab860b18ae34c009, 0x162806004d720080b09ccefa25b68ba70ed2306028aada66ab860b18ae2c4d3d9ee5541ec721c0002c50041b869f4c009d2e97cb906406d0787069fd40b0208864001a5ec517201297cff8045323734c03698e7cb1fc48, 0x43717470000d2fb32c5042012b00320041b869f4c0361c1ae0a9cb7d3e6ec891988378fc7000098b15f6c198001a5cbcd8a08402560004533a618f3b49d7164ce153001a5ec5042012b00021a7d300307069f2cd2dce10e0, 0xaada66ab860b18ae34c009d5faca9e9125733f4d68001c01934bd8a008a674c0099fa7cb624c7339b7a349a300162806004d720080b09ccefa25b68ba70ed2306028aada66ab860b18ae34c009d2eb00706afd654f4cc155, 0x1c0002c500c009ae46e1a7d300274b86434035c5e03685b01f4fea037659f626a58bb06b5d6bd2e5082466cc0c8002c50041b9a60048641c068c1b0f435a19000697b140114c80cd720080b09ccefa25b68ba70ed2306028, 0xcefa25b6b878c4ff4c41a3001a5c0480a1796283213b00869c6e41e4bfae14c80cd73a607d90d85a680a9cfda05398a9800b1402832150276010d381670ed2306028aada66ab860b182733bab8b121e01ec872e60031a973, 0x1b869dc3b4801783014556d3355c305582c4b55bda26b18ae2c5d89d37a5c04e98c1d83f08e12c278570be1883dae0a9bfd3466210da3476d372758500d3866d03e80aa1a4006370aa1540000cb14028321761780080b09c, 0x2c40034bd8a008a674c00a178370d38090040584e677d12db45d00cd72190bb1738e5a7c34ed185a680706d863d1676c9913844ee0f25fd75af6101530000080b09ccefa25b68ba01562806004d72190bb1738e45409d8bc, 0x31508d800004b994d68000158301458bb1355b4cd570c16334d8bc2e60080b09ccefa25b6b870136283213b00869c6e0ba019ae4bb472d3f07b5c1538c4621cc09f69002f470cdcf59190465a0a258871bfe3460000c35c, 0x6902733b89fd12ae33d36d175a38021a71b9ae54c80a1781909d8e02ec5ce3969f83c1a75c2b9db1b46169a063d164a9c6231085212398240140d1b666a46b744385d5a098b11b09091ec19aea36600800571b4cb5cd9800, 0x940c36f0d20033e905d35a47421040c800345345050003165a1b12b7d725b0b1ab5c0b000c4989b1400c00173ae830f0140000161e0120000161d0080030658ad2e03004e98b1205801028b1755b4cd570c16334db87, 0xce658b428645aacbf4b069cd8e1484a714bc9405d05b4fc27c32000cd8c084e2afccc27d46d041740034509f13e0000c39113e003363736fb8d946b021382700002503460172e2c408651c536604c39c84a714a097a8209c, 0x1a2b561b3000062a49a3000095a2188000e555d173000e556295f0000956995300190c12b4920a000d6b3e0b79985e636707a400cad5032001ca8190320001295f178003162e5d160a33668667c191c2e4a0fa2e80067e, 0xc418871130fc578a4062f3b32bcae1b0502d70985d62b4364aceb02aa565991b22b475545d019cc399f2c8263184147934c6a1aac419536a8a51a415f2e6623466ad48a860d1b343406cc490497d2f74db016000008c49b6, 0xb120170e00401388310ae5adc02b11310b9ec3f15e29018bc979e2cb3370d82b0b02c20ec6ad73796c578816001687165b2b60b7cde000106b744180049458ec4ad65c8b72d908300186972d6e014c42e7d8900b87002009, 0x16c6d86bc37e00171ade3796c6ca2da5b6bcacf9bc0018916b2d75e567cde00061ec3ae788300186ac4805c3801004e20c4388972d6e014c42e7b0fac58af1480c5e605841e25c4e058005a160d6c18aae0aaa20c0061a, 0xb0481ea9d9000e572a9d6000094151cd000e555c1ca0018680b56d1075b83056f1480674589fcd8ab54b10954871938a6ca3e2900061a5ca182b6d6f4c871800661ccf9641318c134290a9b546906234623948a8bdfb8a4, 0x42cd99f59f53ee764003950e87dc003959c67d400395d157e0f68000357b4f3800d0ccfb2567ece79b1c2890c3405ab6883adc182a9d89b176334da0bca38db4884842a88df53e814a7880038567c1f73f1a754c734eb05f, 0xd14decfc00072a218fa80004a21843000031500f1000c3405ab6883adc182a9b23149626c5d8cd375bc02e1c008027106217eba2c1409fcd9a199f67e55aa59c2909ce672b2509838c9c5951d9a3e7e4f11cd6a879cf6a2d, 0x5eac12cad96d782900061a02d5b441d6e0c1632c5d8900b87002009c41886a9b231487640ce61ccf964130f03184147934c6a1aac4c1536a89f153348394623466ad48a8bcf13343ee6cdfb83f4787d4fc07d5aba1452000, 0x11054daa348311a3122a2f43afc844000c3420eb7060d398beb7e8b05027f362ad52c425411c64e2956899bf0018680b56d1075b83056fb19a72c5d8900b87002009c41887112de5c66f2e830937f8916b2d7b4964ecf8a4, 0x853190300003152d03000034694d280072a1a034000c34038070005eb8c9020005bab5ad89e2001a7aa9b225eb65589d96b625dd6e9d90018680b56d1075b83058c5b762402e1c0080271062137e06730e67cb2098c6098, 0xb63a72e8088adf68990e2d4098c591da400b87002009c41884073f503398733e5904c3c0c61051e4d31a86ab13054daa284690623466ad48a8bd9a1b307e7d5a0b2f0fa78f42ad53f0879f94d70d069548be59b28182b99c, 0x956854241b69bc2200020c39f2ace78000346f50600067da34d685bd179283e962cfccbd952080826580e3426cc7b4f3a09c6c829ab048410001ca8954140000d19541200012a724100030d016ada20eb7060b18b6ec4ad7, 0xc6c82a55a150906da6f1cf0018680b56d1075b83058c1496656dda2b12b5eb7d8bba0220ecb2364369354dc262cc22cb1e2b8681b4582813f9b34333ecfcab5c2e733959290432f0fba156aabe39ed09b31ed24079f1b20a, 0xcb20987818c20a3c9a60286a1aaca9b54528a11a4188d189159a1b307e7d43ee855aa7e11721e9ae73c0061a02d5b441d6e0c1632c5d8967c6b73f019ce672b4589fcd992956b8565e1f5046855aaaf8e7b426cc7b4901e7, 0x18680b56d1075b83056fb1962c525995b7688441cf5c570d7d553b84c58440001118680b56d1075b83058c1496656dda2b12b5eb7e9cb160170e00401388310d96b62b76e1af25f5672a9b236438b502630b5a73f30e67, 0x76042084000005b1d030003ce62c2f89f39e0030d016ada20eb7060adf62402e1c00802710621cc399f2c8261e0630828f26980a1a86ab2a6d514a284690623462456686cc1f9f50fba156a9f845c87a6b8a40018680780f, 0x100831e8a2900089658b2144a0000c4b044a000011cb3960000111f442000011a24400000d1d33a60000d6834280000d1943280019f66c70a6b72507dd0ab556b59b1228233f69b684d98901cf2e0cba55bce1ca81844c22, 0xc5b65d022f66078c2e85ad5ad66c5233e35b9f84b819ce672b4589fcd992956a9670a4243ea0812271938e855aa420ca642418fc50a1d3c6cf3912284440884e596576b44de92254520f6730729101c80013207b6241e800, 0x18680b56d1076884456e0c15bec5d8900b87002009c41887112e20e5aa57ab13b824217d5d05e7892cd872000c09825c12100030d016ada20ed1088b1362eb7060b19a6eb7e9c00b87002009c4188407bf5aa6c8d90b16, 0xb120170e00401388310e225e7892ca59a5bb8bcdfd9803398733e5904c630828f2698d43559536a89f1423483946208468cd5a4c922a2f44081143b349ae6cd8f63f10e135d32250000086c2040000629d132000e555f908, 0x37e000f63033a0245e69bf0001cacb61a02d5b441d6e0c168844303c5ac86a9b04b17625912254536c56ed98ba1a73179bf14806452000acd6956ba290001cacb61a02d5b441d6e0c168844303c5ac86a9b04adf6334e58b, 0x644895148a4b3562eb7060b19a6d9f1adcfc067399ca211a2c4fe6cc94ab5c2909654cbd041bf6cc75b213f1428735982243da8c11902966a6fc000250520a40068a4648c800643c8a8c8000189ba8c00066c70a480e79bf, 0xb2cc0d12dd01486ff30e67cb2098c61051e4d3014350d5654daa27c528d20e5108311a3356a45264cd1102043660fda71f503a1f4c5685340c796acd73f08b839000d14e540e81d0002203959660786ac4816ada20ed162d, 0xcce3c0c60f26a1aad4a33454c6cc1f9f50fba156a9f845c8f26d9cd0004145e20a37e0030d58900b87002009c418871159d148bcd795d03140031259a1480004461a02d5b441d6e0c15bec658bb120170e00401388310872, 0x70ad7db307d122480e7a092e199d9722512ede1040e5458855980a57d6f335097000190daba25000e1da461a02d5b441d6e0c15bc4458b0e4b6b4e6bc314bd6a9b235ed742c4805c3801004e20c43a2f4601937fa3922e61, 0x52d8d91289154c891e751f440884531f98b42200013b14cc285300004a2985300072ba68e6800c3405ac5d6d1075b8392dab120170e004013883108880c1a735e18a5ed74179592adebd6a9d8cd36fd5c3b4839b9b34364a, 0xc1630392da5b6223125945bab7ada8160018680b56d1075b83056f11162c392dad39af0c52f5aa762402e1c008027106215ed741795926476334dbf52e19c1a667232c7346b20c67cb55af32fcd86532167338c9c4dab85, 0x5debc6cea240018dc2584b000068e41c8001a29c99b50016856f2e0b606280056e1065c00068aca42440068f7119847907d208220000187001c800388d25a580b016001a030d61c00b62402009c4188711016adb62c41d6e, 0x802710621c445c2b6e2bc5203179af2ac4058b107d70a06d915bdaab64d6b98ab86c5f2f0724feb34f09b552b685620e3cf239994e62cc07adaf1ecd1168ede4bca9c720eb8567c6d18490310965aacea24a0a78912000, 0x5d57791200045cc8451a380185c00030e132fdc06000711a480b1620fae170d58900b87002009c418871156e2e002ab156dc56c4314dcf018bcd7901b6456f5123230140034068f711a4b49e94c355b805310b9f62402e1c, 0xc43888de5c362ec16d89bc0008309036646000172ab7b168b00065e4fb9a112000b5968ac82f7041b8182302b477257cd55b7a8916e55eb43655702df2eec46d8b0bad6bb98cddc2ee00187d98b3ac46d0db1ad0c95862e9, 0xe47ac02e1c0080271062101efd6deacd9635043c2301b9ae4b51bcba0a5d1f508283b8e390f524403c0001a2444880063e2444880048f83c3d47a80072a3d47a80004a98d1f000c340283058c5cb62ec4805c3801004e20, 0x1c7978396791ccca6b7ae5ada22048a462e154d170991076334e58bb1364d6badb2ee78407b04b2cb8cece2f43821df900f001a534968f711a4c0561a0c1632c9adbaa76256b97702c5883eb85448b96b6d8b45997b3ce88, 0x629324100000b5a1d900186805060d38b96c5adad79674de000c3402972d6d0c15bd7ae9cb120170e00401388310e22608beae82f3c48292cdebc2ee0034ae8f711a4b49e94d018680506002c5883eb856e19833668c, 0x2e154d7a9bcb4478517099b136311258b1008b0dae62d100170e0040138831080e7eb300ec9b64820f4b524276c6fd1824aa3c5a4f215053292cb4800c871f525800c7c5a4b480067c6b4e54a9240831b324a00009525a42, 0x3d7625fa9bf46092e146a74980001333e4166b5c1ad5c35626c5d6d41892ab706056f2c52580061ec3ae4a4a001a5747e80711a4b49e9402c58b0d00a5cb5b441860ade1f5c2b70cc19b3460e3cbc1cb3c8e665222048a46, 0x44962d1668869a6d402e1c00802710621c456545259d626a316b1e2b2d6c484169166930b524f9ec290000254ba93c00694d2ba3dc4692d2786805060b18b96c58162c41f5c2b7011198048e88cbc1cb3c8e669a344dae62, 0xcf239994888122918b85535ea8b84c883d3803cbb9bc1498bd0e0877e403c00695d1fa0349693d28e200b162c3402972d6d106182b787d70adc33066cd1838f2f072cf239994888122918b85535ea03cbb9bcb44786c4d8c, 0xc3402972d6dcd9a303056f45c20ec658b11198048a461c7978396791ccca59b9b12e154d7a80f6448e55296db4536d6d9bc52f6a97d00f001a5747b88d25a4f4061a014b96b6860ade058b107d70adc33066cd1838f2f072, 0xc15bc07ea9c5b8cb4e62fc6029000695d1ee2349693d018680506001fa780b1620fae15b82e5adb9b34656f45d98071e5e0e59e47332913220c4409148cc8c52a3c7ee21c00694d05a5747b88d25a4f400162c41f5c2b70, 0xd42fb0078160000080780f0002e0c4eb483803c00692d1fa55c4693d018680b1621c61c83e888cc19e5c2e5e12239b36370653a312300a5ca182b6e9cade20c4ca2e01f8b754e3210e29318dad43c22578bf20140030d00a, 0xd526f000563aa45d4d8800c86d68cf000c6e11022000b72600c0000bf36dac4ad630000331041d1a6b4f6977000068c116d00000b5b169000008870a5000094c00a40018b34589fcd89f8448000346784380002c7e40b000, 0x5ca7b730e60cf39b9c28646ec2447366c6e038f4624642eca513082124fa50f000d05a3f49e80711a34208bad1c16f271051e4d332f1881d4413461f8654914d99e23da00316217cce20972e59604249133e93c4002c8da3, 0x7da26c0001704f6b591827001a4f1666cd18dc10bc12b42b956b2dcc629300be2d43d8c926000d018b10bda15ca6c6c8da3378c890f226aab59acd5a65e69300009945cc39f6a26000c090f21e001a3f4ab88d27a4b4062c, 0x70b9bab125c0ac97400562b18f60303220369700000ad01a53502557da158ead624b6001e8bebd409540000238e71c004bca9da7d28800d0091ad0ae546287acea28128fa527800604c12cea31001a0123226b52c411889b, 0x68d426500098f5130a4c60000d1244c60034a680d25a4c0558908816dc2827cdc2f073370cd9a31c12072c438d949eb4fa62c43cbc4a3a7f501c72426613aa5b4ba98716dadb5622c10bcc4b60033705654af6130800, 0x71d408f55040000125650200190b22b929cc000025769c000680d2402b49e94b121102db8504f9b85e0e66e19b34638240e58871b294fa62c43a5b4c699cc2d4e4dd5880d9e14b60033705152ef513700034e99585267, 0x952ba57001a28e49c9000097261c900186ac4805c3801004e20c4272311624b1cd0f30e6270acf8d6e7e4158d9c5383cd99cf389961ac74d6ae68d19a3997962b9c694ea9c9a415bb16a865ca8e5259c8001a2815a86, 0xc3801004e20c422634366c083a35b3343ce0d33391cdca2cf8849c92a6851169c61ea74c91570b9c8304030f2675ba43ab738c000129f0266ed899800c3562402e1c00802710621c4495f12626c518a4e356e61f5b7159c6, 0xcfc16ce368b15a001101b62d9320fcbec6863d67f282c3562402e1c0080271062115a71b4585bc9c69482953a00d20afe71adc1f572e85b169f15bd3915a00346b4336c8826416c3f2fb27f1c638ea047a9c600186ac4805, 0xc423d72c82620ad301435038c54db36add18d21aa1a50e5738e42584738b47a800b135c2e727c246c3e9cd0cadc728e400004a988d280067d9f82d9c6d163d40022036d320fccfe2d8fb1a1a821ea720568ad0002b733b3e, 0xcd99cf38ad5cd06586b68cd1ccbcfc16234a8e11ca4b5cb8aeb730f15a0030d58900b87002009c4188711624b28c1ab162d61e7397b56eb37664302dbb18694000ad4406da641f99fc5b1f634350586ac4805c3801004e20]
private def sub_c_0_4 : List Nat := [0xd166b541383c3587002d890080271062147ca568015fadcb943058bb18add3ed39008000129431ea001101b69907e67f3ec2d8d0d4161ac38016c480401388310e2215a95f12626c518a47ae61cc4e159f1adcfce29c1a0a, 0xaa48c6a64ba44001000693d009199106e4e7554022f697567518a28128fa402000d2602b4a68f1e89c1b866cd18e0903962b5206c379e10dc9cdd18041dd2a4028004406da6416c3f2fb27f0add1a3d452661cf3989a419e, 0x1453d3866070adc33668c13609dc12072c4015370044c67862e5632b3548048ad1ea08402800d1662e640f544012d463d01ea003454ee1ea000baee0de05616e0ad0000090f809001a53498276e19b34638240e588f5804, 0x4e0b96d0b85c599b34637042e09dc12072c438d94e6e00b8b50f54c440131473d000a00340692d26028a78f44e1981c2b70cd9a31c12072c438d9489b35ad34c0005d3fa80e39859ac98c6b8049690236c005001a4f4a680, 0xd2602b4a680d1eb96d0d891121113e63620a16f303856e19b34662c42e67b370bc1cce09039621c6ca44d8273d66b5a6a464fa62c439804b69c07a0054ce97530e2d43d2e8db1c739d371f48ee116e8c02800d01a4805693, 0x4e6b5a68d14fa62c4398000a3d4b65632b3548398ad00a00349e94711a54053856e19b34638240e588f59e10dc54930ea730b0d757eb214b1726b1431af0a9101b68b45b0000022d050c0068f710b62d6acd1ea00349682, 0x86ba7f501213300d93a9a52d8003454ea34a0000500f440884e394686a35c52c03835b10ba8002beb12e516c001a4b41693d01a3d72da1b122242227cc6c4142de6070adc33668cc5885ccf66e178399c12072c438d9489b, 0x86bac852bed118fa5189088665d4b6000015a0347b880b6e1736044d3fa8090bed0de25ccc275b4e718b99c8001a2a761c6001a4f4a388d01a3c0500f0b6e15b866cd18e09039623d7980221152d8fa44a06c1205d6198a5, 0x1af8b61521e40d2e90a0000143d05299885435ce4800d2602a5e4351e8720003ec187754ba800d05a4f4a68f015a01c40440b6e1413b70cd9a31c12072c47ac43e8e1ea6391cdd5aaaf63539503f21cc07d92b496bcb61c8, 0xba0034512c2580034a680d2402b49ae5b43981c2b70cd9a331621770481cb10e365226c139ad69a344f59c8d3fa80e3921392851384ba96887b6c6d1c5b021308044280034a00ad26e15b866cd18e09039623d6944cc261, 0xd05a5349e92711a3f402cdc9d9b8130bc1cce15c12072c438d949eb04262f472457b095d51b222c758913258adc20d2e800d269c128a5800007d59b12bc895c006805cb58c0d85d5b08f9258004708e52523e000b971605d, 0x43d5311004c51cf4002800d25a0b49b88d1fa53401f804c08745e8ed189149664e70b9b85e0e670481cb10e365292d66e2c10462d0bae54fe67d2e9e14cb58913262c355b841883001a4dc2e6e4e153b4fa970a2f5131000, 0xc5a5b147566a98a8cc7000ac58b57b16c001a0349682d2762444a7c33c4142de6e178399c2b70cd9a31c12072c438d94e3635ad3468e2c42e91b3027d31621c2268eb4260172827136014b6175429a84c726761575316883, 0x4ba9880066e440131e825d00002ac48440b6e141399f4289c22b25b02c96c0000229c85000694d26029b866cd18e09039623d7531338dc974720e399f001a4f16a1e70b9b33708931620cc75555475311004c7a063800693, 0x2852a881ae68203c2d242a280000250ea20000b81b1159438000369b941000ac75497a26e001a03496935cb686c488908816dc2e2ccd9a31b821704f9b85e0e670481cb10e36529f4c5887c5b6b47aa1e31cc292da8e, 0xd27a0349694711a56c48440b6e1413e6e178399b866cd18e09039621c6ca53e98b10fa39411e1644986aaa2751d34e2b25b2ea7e4b495251ea400000a51e8850a14383881052c0706c35e6228f000a2a0e40344035e3a28f, 0xd18dc2b181b47c8f800680d25a0b4a00ad276242263620a16f303856e19b34619ecdc2f07338240e58871b2913609cd6b4d1a27ad2327d31621cf0a6152896d2c22097496c0068f711a5566952528a50006438f2a5000682, 0x95dc37004001a0349693d04e234790533d8d84485b70adc1231adcdc2f07366cd18e0903b4d1a2b96d0d89089983162172c438d9489b4c409d3e98bd1ca42cea5bac606ea924b47c2b55f0568b01cc0226300800349e6c, 0xbab5dd3132231d6b54800072ab39310003b26d802c18496000010b800a00340692d05a4ec48890889f31b1050b7981c2b70c599b34621733c9f52366e178399c12072c438d94a4c49eb96d089b35ad346898000aed0d0262, 0x5cb6841399ecdc2f07338240e58871b2948c62cd6e2db5a3d4c75bb39c1304802fa206380002505e0bc00693d01a51c2b70cd9a31c12072c4fa5819ce7a073800693710b96d0d89112111c2e2ccd9a31b821704e9f443b0a, 0x27e0031f13f27e00321c7a52800349e80d25a0b4a00a33c4142de6e178399c2b70cd9a31c12072c438d94e3635ad34689eb48c62d411ce3c213130a944b067d2c000d01a4b41693c6c4144485bcc0e15b862ccd9a310ba4f, 0x20a16f303856e18b33668c42e6793ea46cdc2f07338240e58871b2949893d72da113609cd6b4d1a221cc7258b3b6556fa7a52807ee00907d2af94654d33e108c7000316881463d0518000829ad5bb4614a13f5280001293f, 0xb42b940fdb0b28b7d3d294096a314a000d01a4b4a68f71002b49a4b0b6e1413b70cd9a31c12072c47ac71a584288193816580aa08e709005f64a0c2cd38f2f14a000d27534cf8424b000349682d01a3dc46931121113e636, 0xb35534cfa58504b1d3123faaaa7553aa700089d474da54e00181303b78a74005e4bc48fd1f800d27a034924b70adc33668c70481cb10e36539b9102048305a6029ce098a5400693c582242db85cd9a31b8217cdc2f07318b, 0x1cce09039621c6ca52624f5cb6844d82735ad346898b10fa38c7275528b753cd98b66b7d4aaa77d27395f62d4b00f139aacbc96998318e00007d542dd558002f15e4612aa000682d1fa4dc405b70b9b34666e55da384806c, 0xd1cfa4e762db3b6555f2df4f55352c294078a56f22814e6a9d84ab452a0000c531568001caac254e0016eae4bc2a5400018a60a5000692d05a4f40388d1e92c448444f98d88285bcc0e15b862ccd9a310b99e4fa91b370bc, 0xb77702a6a58528b76f2281574a9d84ab44b00000fde2bc8b818956657400349682d00e2349e8f0142242227cc6c4142de6070adc31666cd1885ccf27d48d9b85e0e670481cb10e365293127ae5b4226c139ad69a344c5887, 0xd18e09039623d6851032700d8596c92cd4a32f06e1c786694400680d25a0b47e930142242227cc6c4142de6070adc31666cd1885ccf27d48d9b85e0e670481cb10e365293127ae5b4226c139ad69a346ced951201b16fa7a, 0x4962242227cc6c4142de6070adc31666cd1885ccf27d48d9b85e0e670481cb10e365293127ae513609cd6b4d1a262c43a954b0a092899f1eba9d66a623c306ac93d81200d6dd8f50000941a835001a5347b88d26029b866c, 0x8305a5289ce518ed6cd1610080034168f014811104185025a4cfa4b0b79b85e68e09812eced9a0d89d4b0a4f9f717c7a1753f312128800d445425a24f0018f8b09610000094299f001a0349682d27a3dc4694b42600c76d8, 0x1c6ca4da98b4ce9847a800d1fa55c40f012209c00682d27a4b405895cb6871608930011043a7cc6c414cf05b17862d3ee60cdce147366c704dc34620748c85cb10e36529301389bb46010fa31ec7e92d4818edb03d510204, 0xb129d4cfa043e87640481688f35b1f9f4001a4b4038840858871be92107d14a447da27d00000a463676c4a75c5a67d02169502ed68a1615f1016b1e3f4b67d0005770dc63800693d01a4b376791cce15b866cd18e0903962, 0x1cce15b866cd18e09039621c6ca413d894496310d2e635ad35231b510e62f31080518f41d128e1dd8b6cd0175ac9d44dda31ea638fa1f2d888c4172487d2ee48416990a0b80000a01205a6b2480000952423100002b1698e, 0x70481cb10e365209cd6b4d1a27aec4a24b18869731b566e2001704c0978b6cd01731cb5ace8940d96ec4d9e19750cf5382e001a4f402e66e009eb1d5247c5645682113600349e92015a3f4038830067d02220cc0ddb37679, 0xd1ee2340591b770cd0e021d4f64ad7cba5061b15f2487d292000693d01a4b376791cce15b866cd18e09039621c6ca4da98b51c974fa000d26e14da84b51856400682d01a4b47e94d26811106606ed9bb3c8e670adc33668c, 0x101981bb0f55cce15b802743405cd6e6ecf239b3668c70481da68d12c47ad231b531678591555accf612424cb256616eae462f6fedf115ad294580affad177984a4800158eb4b1b4a20034002748c251143047d293000693, 0x70481cb10e365209ec621a5cc918da98bb122000b98e490b596e07ab1d68cf0b2244cf62d7568042bc1288adb361e80007a3621e800682d26201733856e198013a1a02f9b3463374906c44daef439638af248001a4f49694, 0x66f5880dd683c25658da5c13cfbcc9a437b6278005800f4c9cac800b017a59307a001a4b47e93015625c29b510e893303761000111020433e0b8ac9f40f40b80007ac5a1e800693d25a53406606ed9bb3c8e670adc33668c, 0x4ee15b8246cd9a319bbd039c89d24000d05a4f4a385504dc33668c70481cb166004e9199b88b48675587bd4486003405697da6c517d6c48600190327acd556b42f636200341693d29a01c2b70cd9a31c12072c598013a46, 0x13657ac7243001a0b47e92d27a51c2b70cd9a32d1a1c5dee0903962cc009d231b510edd8c5a24cdcab99b9e16449cdec24a45ea5e6ba7550763ad782148600349e6004ee15b8246486738e700039c920db1ce001a0b49e60, 0x486bbd0e09b4ea579242734948bd4bcd72bc00122a396453612400049026ed609b000c8939d55494bced3a48001a0b49693d00e173668c5ccdc330027434919bb66ecf2399c12072c438d9488044ccdc0bda35deb710e243, 0xb5e1bea76a708403df4908602c02efae4bbc08d759cc136d193aa1ca2c08c000254a88700001a39873000682d1fa4b49e8070b9b3462e66e198013a1a48cddb376791cce09039621c6ca44022602f68d121b510e3d557337, 0xb3a932dcd9531c3d417337cc46b4f0b224e6f614bb0904766adda750420d68b1f2d8896c11800d1fa01c4693d28b984037004e8680ba4a48d9b34622f7db5a556224aaa932d1adc70481cb11eb36a6b4482f3b900841ada4, 0x48d630b12e643438d9482e13c898e762d02f68d6e15eb3a93011d52078af80b800d05a034968fd27a52c4880cc0e15b8224b18b9813a1a0086d5bb18b10f9bb3c8e6cd9a31c12072c438d9489e39d8b4af24644c05ed1adc, 0x1a03410264178d8d6e6c148651c282e6848282402e00039c3902667d9f8d6b85d5ba34eb64a05c00349e5e36a09b2701704600341693d25a0347b88b1220002660cf39b9c2b3704edd87366c36ae09b8224317a3043a07, 0x5ce14eb2096ac5f83e85f65c396c4e3642a4150408035ab9b468040786a82c562c5b5d9eaa6e1b88c03c26278a298be00f1375a4d8d6c2d9180b4a214292341e000015a098730f391a8090c631360034128033cdf55283c, 0x86e5a44066617816c96397c6c6784d9bf1ccd5418a1ad2d54f1643d47027800643030095a4e65707975bf3912319384d8000156250668b0502934316d460d0b5ad8c2ee0f1054410b000340692711a5741023500679beeae, 0x5024e5fe0a5838fe510918000e234780ad26fb350c168723d052c372d2fe772121dc3624a8527459abe806b241816043c532da7e04f0f043439f5c8f5a1027800002d963d40062caff606c03261ce00349e82711a48fc68c, 0xc3f8770f1cc00186b0d9cc00002a29eaf33eff2291503546c400169442852469aa00002b5c6b287262c00693014fb350c1633b62443e8b0506d4448a4d0d62d1820c13d631409185010dca820a40881a20cfe0785780000a, 0x4b0001832deaea95000002bfe94400002bfc930005f9bf49200061a399886e916303f5b1835e4dbf76d8c94d61490c0058dc3473310dd22c607ec46ddbb5790a6b066155998d21c00000b081e1001833069ce00000afc9cc, 0x4b17912a306accc698514dc2985b0ba5b5f9580e7000c4385d7925b001868e6621ba57e4e760f3c3849245fc498944b181fdbec158ca5461578ca6b1864b80b0a5d8c098598fb27c0b85d6c5d75d0bf12c25800164eccb15, 0xc347318525429ac1aeda58001886b0a5400073921b1aaa0bed7e560486000e757eaaac657e550486000e758d2c607ca156729ac28f0de460cc4ab321c000c1588d653c2002c6e1abf273b079e1c2458c0f9ccba58850e243, 0x614c6aeb566baaacd54323bc8091832e50bc960001ceb1a58c0fe1a39890eb62586335fab2b12bc978eedb0561a53711d73ba896c375a8002b956cd71b44c3d2180000358d8780100096f1225b000b9d7dd924b6000b181f, 0x4b800012df24b00034980ad04e234928186e294fc68cd16203330bc0b64b1cc63633c26cdf8e66aa0d10d696ac98b21ea38486000e758b4308700058dc3458ce601f39c87121d6bb10960a6dda60b584adb1aafc7380001f, 0x6a4e1756a5c04c54daa2456681c8a25ee3183c098667d12d312c37d1d5ab01f886886ff4bea0300000821e866a4e17568724b86b7339414069a41d3fd8c5155dc6b80590e6818db0740001282c0580031b82c0580000c36e, 0x2a6d5122b340e45112c37d1d5a3733deed12d30c60f0261ab01fb4ea0880f610e10b57a86405a001a19a9385d5a970d68262a6d5122b4c6fa4032ca58d84384a15ea0b4c9d8ed697de4544085a0018dc2d05a0006b72ce86, 0x3183c09834c04c54f56872ccf9652c37d1d4971aa245669ab01f886d11a116ab7b65fa35a70cd682402b15687fd09ab885e28821ce0184074732c592340616a86b272fa1ea2aebd0740000104335b9674335270bab52e026, 0xbb172570b1cbb2974002032c76003d327406000a15cd03e048e66214a95c8ad97dbb772d89326b95760a230b406000adb27635762e51446165f4005e4bc4c90a20007fa168a0c1f1c20000d1280b40034335270b7bb449ad, 0x5aaa080035270b7bb449adcb2d312c686d5adf47518c1e04c12e0262a6d5122b34d59a3733d6cb972995c0aa28330ddc0454f4002e6a030c0b98b19cc03e950add7c4bb76d30b124ba002e5dc9638984000602c650993b1a, 0x4b8d5122b34d580fc4332f683a34301c0bf2730a6c154f04376ba543de91e0cc493407096ca7a635726eb06203ca9a6c01e0000940f01e0000600f675658cd94102b25b7c16ab416d47ac0f00003199f30b5a0bf925ca38f, 0x5804b4003524b1a19c2ead6fa3ab4687235b99ef7689cb2d30c60f0260970131536a89159a6ac07ed3b5e8c8afe1e8640007fb0e8a082b001af7610fbb9a6b72cb5270b7b8c60f0260098a9e86d5a1cb33e89698961be8ea, 0xd3ea141d09a0663852e81ed85a23422d56f7626c59234f88686412d0000ac6469f35b9674335270bab52e0262a6d5122b343183c09868d8ab3482d1412ad24253327afe4b53d01021a59c8a17680e320005f900e9e8006c3, 0x1560034335270bab52e1ad04c54daa245cb399cb19cc29bb5d2a31abacacca25e247e259fc096000008d6b4cd0cd49c2ead6fa400285eed139652c0ea3183c09825c04c54daa245669ab029072cce0fc4332f682071ffdcd, 0x7e21997b41038ffd4283a0663844d688d08b55bda5dd85af40f12d15772d930aa08a7bcc241503c001a9385bdda24d6e59698963436ad6fa3a8c60f0260970131536a89159a6ac9a4fbc228450006b733b5270ac9c55896, 0xd126b4c60f0260d3013153d5a1cb33e594b0df47525c6a89159a6ac07e21b446845aadeda0984435056c59ef154000011ad699a19a9385d5adf480050bdda272ca581d4630781304b8098a9b5448acd356052b9ba7f33872, 0x8d6e596a4e16f718c1e04c013153d0dab439667d12d312c37d1d4971aa245669ab01f88665ed040e0527fe400285cdd3ea141d03315426ac4860b161e93e0ab0016249182b191b0abfd800f4c9c3d000d0cd49c2dee, 0x260d3013153d5a1cb33e594b0df47525c6a89159a6ac07e21b446845aaded0d280d3e400a68cb545752eb212624b92f18cb00058c0fb19651752eb5cbde24b4005cd0c0b98b19cc29b61c0fed74a8c65945d4bad72f788c8, 0x2fa000015f96a4e14d68262a6d51a6686d5adf48025c29a333616bd54455a2add4bac4649ea398d23300061ad5f83142e9fd7087e0aeb78a45a0b5c557fbaf4ab0001985446600000458c0fdf935a3c34335270b7bb4498c, 0x669ab0295cd399886b9254dafa7f338720677e53c163d9e2694283f10da234202b19804cbede85563f063c559864f5586eadd0372378c7001a19a9385d5a970d68262a6d5122b4c6fa400c60f04b05f6f55cb55631d934d2, 0xcb29607518c1e04c12e0262a6d5122b34d581483966707e21997b41038ffee6e9f50a0e84d0c80662a8e614ddae95096d8750032c638c7000008d6b4cd0cd49c2ead6fa400285eed139652c0ea3183c09825c04c54daa245, 0x18e000011adcb2d49c2dee3183c0980262a7a1b56872ccfa25a62586fa3a92e35448acd35603f10ccbda081c0a4ffc80050b9ba7d4283a0662a80f09a19031ec4d8b0f49f03d0000046b5a66866a4e1756b7d200142f7689, 0x1520031b8a912c000128390720035eec235b99f4335270bab43903315426b2cdee3183c0980262a7a25a62586fa3a92e35448acd35603f10ccbda0e8d08a181731c0bf27304b58782a4376b8c748f29a0c9c208a00012a6f, 0xd5adf480050bdda272ca581d4630781304b8098a9b5448acd356052b9a2ace66d7bf21cb3383f10ccbda081c7ffa7d4283a0662a80f0e1135a37616bd0f41148683912d2982d1c28aa2a480a4708a0031c63bc726906cc19, 0x8a56c3d5e8ae4b9aaa2fbc496a2d3ad903c000d698c1e04c1a635270b7b813153d0dab439667d139652c37d1d4971aa245669ab01f886d11a116a95bbaf7a1838c7bb0b49945cba6ec69625ca0f4000011ad699a19a9385, 0x8a001a938535a098a9b54d0dab52e5d4bac6d01d0000046b5a66866a4e1756b7d200142f7689cb29607518c1e04c12e0262a6d5122b34d5814ae6a85d3e1cb3383f10ccbda081c7fe0e84d03303c2acb19ccdaf8852a623, 0x70a73310e2308a26b15da6c5589312e2708a002e69cc4a858f4335270b7bb449ad3183c09834c04c54f56872ccf9652c37d1d4971aa245669ab01f886d11a116ab7b42e20972aba5660e8a6a03baf7a16fdd9bc6ca1925d8, 0x260970131536a89159a6ac07ed048068d5b8a103d58d5ae2ac6451734e155ebca13742ac0013b06a32064000c86f186400035ad334335270bab5be900d1a099510aaa2e2ac000254d62a8000254a61e8005a1b9a6b733b52, 0x28a7088a6ec7f9a88668006a4e16f71ad3183c0980262a7a1b56872ccfa272cb4c4b0df47525c6a89159a6ac07e21b4468d69c336170cbda23300001897032c005896a496343385d5adf47507235b99ef7689cb2d30c60f0, 0x1056857287013558ad3079369722d1dd51576e4660cd285600ac8d9bd03f1690ab0000625e8fc000068e18d9000d492c68670bab5be8ea0e46b733deed13965a618c1e04c12e0262a6d5122b34d580fda08cc37433466800, 0x4b8d5122b34d580fc43688d08b54802a21543329b10f576e5e7f6b619a000a11596337a06600035b965a9385bdc6307813004c54f436ad0e599f44b4c4b0df47525c6a89159a6ac07e21997b41038ffc22e88d08b55bda17, 0x6fa3a92e35448acd35603f10ccbda081c7ff737446845ab722e49b4ac58b56c033116b38708cd0756b56e2f119159628536588452d3942b04b9c1d0000046b4c60f0260d31a9385bdc098a9e86d5a1cb33e89cb2961be8ea, 0xac58b5919e30c40cc45dad1c2b72c68c8b401e96bc9f3750908a142b04b9c1d0000046b4c60f0260d49c2deed1a322528f783c289672bb1b8fb27f3e8d68320001adcb2d49c2dee3183c0980262a7a1b56872ccfa25a6258, 0xa5735ffe9f50a07972da18240ead1e310f38b4f163203c000559adcb2d49c2dee3183c0980262a7a1b56872ccfa25a62586fa3a92e35448acd35603f10ccbda081c7fe116c4e88d08b55bda1710568572dcdd1a0e83c90a, 0xd19a2f4721c4187e3308261e04147968d16b9790d0ea40f630d9c3fd364811805775c0781d000005a19a9385bdda24d698c1e04c1a60262a7ab439667cb2961be8ea4b8d5122b34d580fc43688d08b55bdb2f68207080050, 0x7d85781d13929e484a1c39dc8295fc83a001a4f4100ad1ee21f618bd430580b1b1d6f624b6e8bd187e34721c4182794091886e5410220614b40e92a2c4863c01d21a1cfae51a1768ba0e800693d05a4b40388d2badec496d, 0x1900034509e13c0000c09e13c0004f3793067c5ae09e001a284f0ab0018e31d181b12608f835b13c0034508610c001b6b7f3e02180000a27253c9094383db9052bf90f200350bec82c0e82283a0001e08dd8908a000056a1, 0xd166d4448a4d0ce16c5a30418d9904c638c02346680001523e0f0f4190000b4a218382ac00693711a5349695b122185589e3f162c9185c435630b523013c0031b8c866cd4c2e05c0018dcae92f6e2d7c2e24e290cc5a58e2, 0x8c7180468cd00002b49e82b121e4668a57f9079cc150d3fa835a9aa10eed7459b511229343385b168c10658c1c4d981e209a0118c380cd000e543807000159aaa88d1c400005693d056243c8ab72efe4a80c8d41ad5db087, 0xd1fa55c41844342c8780916604040000abf3adf7099d37041f5ac2d2000000b6a17d80e83c8cdbf3b84dc2477f86c8a80e200002b49e820f36241609e19bae08c1b176c540439aad166d444bb5149a19c2d8b460831b3209, 0xda138a3148000e543686d000811034c4276000400440504c00000a25bad60f42dd70a071f8d7da314e0e19f40d31097800005b3c96800015ae35041e21400349e82b125b745e8c3f1a390e101b184805a679687a3480800, 0x45acae800bf2020ad800d2602b41694d2a40080d8925e21f4582836a2245268670b62d182084184c2c63660c0a006a1e74128299e1488350b4f96c4d3fa8203c578c69d8ec431ac65f097800d058fc6bed12762addac60, 0x149a1ac5a3041862db320925e0034168f39ccddaa02635a201a118b1dc62c0068276d18e310702ab380c580001442a0f42d4be5f6700eb96e10a489ab24b3322d95e30200005270581244d597a998578be800004a24af000, 0x41318e3008d200000053ecd423888058902c42897981317afdda31e34067e2b214355310a803625e002db5b7b70bbcc58000346e4c0800014fb35090a1c440080d8902c4bd3d15b3388d23105a282574aa981d6a21f45889, 0xd16e14d699e1488c1b320929056d1a2ca9c05200000a83c294a4403769b124f1480004141427c3020012c34225e00005693d043880b6a17d8402c490125fabf590a58a62ac43e8b36a2245268670b62d1820c260d99db3b5, 0xd17304438e2000e2349680c59a34eb3436cd978d26709829f8dc800d2598730679cdcdd8d227f9826c4003951de6900000ad1fa0871100272484a7943dd2406c4ea17d907b596af91fb900b20c25e3ba608870464c0c08d5, 0x65d588312cd2eb7551ba3bd187e0348d640e3cb559b344c5229b4501e84300000ad704e419bb629000341388d25a019bb543ac4000000a7d9a847110027253c9094383dba757eb2b12404a41ceb16480d8e8d372d0f431a4, 0x70a54ccf5d5baca98f18009833df5c1e2000028d8a7029f3d8cf95e3811c8a09c300067cdceb827314ce000033e57a841b90003d54084333e57a841b100000821843001a3f4a388d2ba034980a2c4c2abcd8b5ca430c7577, 0x2733da2999f486001faa7042858cceeb70267890199f486000010ce406000b19dc02670c00388d25a08051a433d9783e841d1a38ac48111024310623025fa18918d5d166c4969c33c467e81cf63c699d030c38384300065e, 0x19097400577aecb952c000b12c2b43237461756c58625cb5dd29800014c28b199dd6a284f1a374afa32ea23949c000050e200cc28d210c33a6e083eb5486285239e31868de0d68b4ce4300061ad6e58c0991b36270d21eb8, 0x4a7a30fc069438860785764348e2bc06900002b468e221893ac48814a7a2d2e887d6a43000388d25a534987d2c5a34fc0691e0976eadd647897400692d27a51c4695d1a1f4b1069ccfa31850c31448e5ccd624b098ca9148, 0x2d53e0c8000d279b3463704701892c26b001a4f49680b1398730679cdce15bb0e6cd8e09b868c40e58871b294a762c4025d0018b041253001add0e2184355dabc238218001c4692d01a53499001c5a343e9d6686588866b7, 0xd2001855d4baca8d5289f4de0034a693d25a3c05388d0198730376cdd9e4733857059b34637040e58871b2904e6b5a68d13d6918da9006156252ea24d6a9acbad78baa180ccaa347298ab15d444c084e4263320e65b31a4, 0x383624b1eb733bad450990baa95d37b5449c1a400693d1e18ab1d520ec4311c3703f0e15521cfce0de333990000973462a4cd843000692d260287130a2001a730e6070a09dbb66c36adc34610c3206775a8a15469beeaa3c, 0x65e2d5a13664149c4f2a09090d580e27e4a0270e0a70478a593230ea12270004bc9e7a811e0009df2e8db1c100002b49b0a2c7adcceeb51426401320b4df8d92ba86baa64000682d6ed5127190001a50056821c4c2834920, 0x4762d7338f0d187e0d983f4a6868612262914da280f44760034130a382679511770508280030a546273459c1000c8991e9e61495cb1860aed8b6b10264166b5c1b3e59ab571b67ece6fd7360a4c948d8ca385212df5b9b2a, 0xd187e09621a47430b571bf1783475ab82d2c398b10e33d6ca51e1c84c6e64bfcf849312d276d10d20000c53249c001ca97f2fe00172e2c42e209135620361b91e000d05a49c4695d01a4c0526225f978cf354c9e3a8bba37, 0x65277f5aa3c3907200001a3be77c00662cc26b5c1b3e4b1751669fa000094fd0e2001a3f40694d24e234980a1c4c280306939c642c4d8caf48303012f31d5deb1576ba8189315a10086f10523b04c82c4e0800438d84de8b, 0x3fc0000d1e03c00031ce3a02a0540001a35e6bc00682d27a4b4a00ad001a4fcb0a1c5a2f4768c48a642c48873f00d453026417938d692c1798db373854ba399c126b40f754ba96269a7f91cb991c67ac68b46aed750fd101, 0x1a034932e65238cc8000711a3f49682d261a4fcb0a00c6407168bd187e3471c8cbc679c2aaf35f99b4687d16a4bc786ab40e7eda0b4ec5b5d92c5d402a87ad0e2c0c4b34fe8c2b23755b31ba3c07fa186d10d20000c4b9, 0x711a4f1665e70ba34cf2af0d23c81418841421f461f88a885ce4000d05a01c46956146e810e61cce0987818c20a3c9a668d1457c0c45d536618851a58374002c4b0aba95e6eb18e41828973660cf39bb27d78146398c81ba, 0x1fa00341388d27979c2e8d33cabc1a8a6b121a45519b1e0d30141886cc21d511f8241150e758c4342a800682cbce174699e0d25dccdb422da831db9ce10266c005894ba204e758caf42003002631d5debb5d439072000682, 0x2408c040a6ccce3c0c4343246edf461f83662d10c9fdad05c11d139066f10550008794a87a23a001a4b49b8870a1f4b12696383f4fe800d019cdc2841d1a098780f2d5662059e8c3f081da752d8883f47dde91fa001ca8fd, 0x3fb5a8b82198768ec7a1fd00006294a3b0000289c8347888640031c4d5108fe8fb3fa0000c52c3fa0034968fd04e234ae80d260298503514d62434e5e33cd51c2aafd1a1f4b10aaba95e4c720c5cab995b92fb195e075177, 0x3fa001ca8f91f2002c4b0a0d22981a8aa04c7f5dba5d100204e70aa001a0b49e92d1ee234000a15409905e366140d453011b122788096dd17a30fc12cd1c16c5e2454399b9c2a5d1cc869c162caf081ebb16231c38d5bb29, 0x67c7351da3c001a011db2a476003405890f06b739a6314d494a95774b0b943058bb195e106120684d98bbe8d14991b4b19ecc19e59be8b03a589208871c73d896b29408a385184c838f8c7ca3b000734651cd0003e47c5d6, 0x1e086b1657631cadd0612f1a39845aa0768207346b4e04d9788089e154040088061fa5047aeba9cd0091e241d843ec86a7007749e2325f1fa0000110f482001fad253fb0dd020a59ed0e4ce939b1221c3c68b050ff34316d, 0xd17a3b4621c4184bd228873f04044f0aa023987338261e1a345ae5e43434503eadc595e0d9b4eaec7f4c72b79f03f58e2a0ad06c0b8249475495408fd0000095ea49001a4b4ae94d05a4dc468f015624b6e8bd1da310e1f8, 0xaed5e05501147822cb8000d00cf8d69cd474b55c12072c438d94b4d6ecfd50a2064e0925cbc377f413281a6f1f149c9c88bd5fac29e97053f5a045800652e61ff08b1160033935f47400341692d2ba3dc4680d2602ac496d, 0x2e00034168f71002b499c8154046c486976e2788096d733a2f461f8d1c21d22a1c4184bc7e9adccc16c960bc3378d84db856aa398fea1ac595d8c72b79f099cd53c22e0a04188f54786e69d8fd0009c124d2847800347e2c, 0xb161b9065776cc1809058c33600341692d2ba3dc4680d26028790f020b7c1a666116a098c668d3106cc1fb416a9a31229f8b120a0439ba1fa98c55069ac58b6bb258ba8b97162530c4b34c212d44c5229b27091a764183e8]
private def sub_c_0_5 : List Nat := [0xf021ce4043d6e60c08d8b1ea20059a1ab194ec188bf14a9061d07e00021c3c3f5502c285319f9ef41c7a26f547755431c8d6e0447a95ea10720002813b298c536b59b90787c1c80016243c0117eba2c526862da6c444d76, 0x4c630828f2698d4355e8d2a6d51a46ad48a1c99a1b307e7d5a73410fba156a9f83098b2c60811684c8180bf14a9061d07e001a00d6b3ece7998cf05bcdc2f0736607061f9c2e6c3f1a31c120769a58b1b68e7eaa04ec969, 0x9ec0c40056f4e12be9fe9f17e0034066167d9e74832f70b988d6b835aae0b3668c6e081cb11ebcc1a7f501c7983249e62700622fc18800a772ad100bf001a01faa813860447ad8933621cdc8783625b7461d92d21fb30e67, 0x706b55c166cd18dc103b4d2ff21ec4e902c438d94e36cc0fd4fd06eaeeb943058baf02cc51a3806220018800d00e173668bb1397ac627dcc2cfb3ce9065f988d6b835aae0b4637040e588f5e604aa0c64aa810692485fa20, 0x84035cffc2b40916c38e8b0504cb4364a410ca83ee853f4b54388006bc589318a690e54abbae50c072255a5e3f40000c4aa39000345392264000ec9690889d53cd9405ef31de8710e20034066135b9e737385cbc3999f662, 0xd0c5b59f1cd4767e80026314d256491c7264001faa6314dae3506b2a4f0787c8f8bac1f8006807ea019318a62d2765409c3b12040088f54781fa4ac87d3fa80e3921377aff52ec59100c55c8fbd1a1065aac02f3b327bc11, 0x4e09243f1e29c067d114524a60000122244400014105023625faa6314d25643a812a524abba20396b951dd8b9ec9f1270004e092656a3b000fd438932386046c48064c629b4fea038e4875fc9c9cc4491e4d5a1021f45828, 0x9ef632bc52ad5e2d0518525310e5f28f849c003402d5ce6046c4bf5cc2098c61051e4d3014350d57a34c4104d187e05aa0769c9383c08725a94d2aa811ea10ccf95ea104100026314d4967b2048383e47c5d64aa001faa14, 0x4d400012832064001fa99fd3e29850d031fd624218784d2001caeaa4c40034066104c54cc668d690623339056a1ab4390f2d56d31aa68c48acd0d983f3ea1f742ad53f0d05a70287ea98c531c33f549ec49042a421cc2258, 0x83c3e42e800d00fd4cfe9fd5e989c3b48cc4107468d54e08518526314d99c130f0050d4355b5431078c59855545a32ea2450dc8e59a1b307e7d5a707dd0a3b96acdf3f03e42e80f75507a290334d44743c05d0000cc19571, 0xaf26102ed8c7fe204293980a400331262d1a105c3b482ee099a8188d5a1743905d001a013138769198820e8d2ee098c4350d56d53462456686cc780b3cce355faa704c62981f9f569c1f7428ee3c5abf4fa690ba78f5c527, 0x180000c53e0ba00014087428fd4cf8522c7add018130a4003401056140a0438a60e2fd4cfd03545a7f578784e09389ce6104c54cc668d69062333b50d5a1c8796ab698d53462456686cc1f9f50fba156a9f865ed040e104, 0xb1258cceeb723604d2980c001a03308262a663346b4831199c82b50d5a1c8796ab698d53462456686cc1f9f50fba156a9f87ea9c1a707e6820a0388a610e14867cc102261124e2caf14f6bb05d0c428d1c15e01940eb52a0, 0x1fb627308261e0630828f26980a3468b5be021cc41b307ed38b818e5ca1811658bb188c091871018148060004ab3d910052001a0330e6704c630828f2698d4355e8d2a6d51a4188d19ab5228726686cc1f9f569c1f74280c, 0xb188311812fd1a5ab3c8170e20fc2925307e0034033e35a8e96a9cd6559cc08d890e22983c16dd17a30961f80b62f34708748add848e6e70a399c12072c4d34c1d76b162010d0b3af022c2903f001a4b41680d2ae23479ba, 0x59b981c2b76cd87043f08b00009b4585bcdc2f07333ecfda4197e73d1d7d34620b35ae0d6a9f870ae0903962256ca4cba45258b950b882332c8ab1226979538d307e00021c44852000e23479ad3743f408d895ca1811658b, 0x31d5db1662d43d752bbacd0c46e87ea63155624348914e1234db12d9de5b50be8c14600347e9271002b4983f31d752bbacd0c55dab11ba1fa98c555891161f42da082c5a2daf16dd6b23e5e264122001c468fd2418aeae2c, 0xc5b5daea06259a87b165d50a424451a703b33bc67e660b667b373854ba270e0e8ca9885c263e801800349862bab8b3459b53362904e1094a02a867800d00e23490aa2c42a80068a1542a800025ca02a800388d1e02b4983f, 0x130b49d912228e2fa4714c98e4f0cf000028d88a30000294089100002b5a84c001830ceeb7d9e0fc00682b120333399007e63abbd76ba8148518cfccc16c5e19ecdc39806000d1ee2005682d266eac48690180fcc7577, 0x8a44ad0a1432ba54cab46214e29c0000214e29c0000ad5e54c0000a28650c0000a2564ac000022564ac001682d71c8958000147008d8000985247ec5fd808507a489833b44820000143d07a0000143547e800d704e6308d5, 0x8aa46cab2a453e5a2c229e236003499b52d000321b582ac0034a9712360003b5e4424b788a904000c292bdd50c4acd72abaac6091878ae000028048090001a40300cd6e674dc16302633c1fb0a20891cf94e648646c570ed, 0x2924f523ed7486c18c2566318001c41ca308000051cc306001378ae61495eea8625660990584c02607eb1d52048c39879040ec46c2d1412aa5c63093db0b61193a61236000ab1709205c40000a29e5c00000a27255800462, 0x3180000616302629d1100933badc260a100c6e03491b319188ab170d8091d21984236000c219739c61000388d1eadccb8000d2030b1eb733a130508a701204d1111b6149bd59de44ae018dc0cf03e0fcc185a282554b8c61, 0x7f250c060000d2c280300c2c7adcce83f37007c0984c14233c53809237978c61e370a95eea06ede265d23a4330958ea900115b5b0862a40cc6d33819900200347b78332001ca8660cc000261491fb1876017032e00341354, 0x14c540d545223733e298dc2ac3200600001467c8d8008bf184a18660017e4dc12d003bbc348050cc29e1500c20e030006a71b930853800bf26e02612d003bbc34ab01da03353cb79680fc330000149c01f80000a03c53461, 0xdde1a7538dc355150530a700013000eef0d37e4dc00c32e664cd9a6dd0ac3688a785a0300000c01265efc9b80984b4008698bfba4a803f49f371581a60005c0a1ee9336000056b2332000056b832e00026001dde1a406066, 0x286850b4801dde1a629c6136a46c531501b93f8da80009914e3095314d078da800286130ae9a68a66c4a999b368000a195d8c46c40004c0021a4cc8093371575c95e99a698000c632666c0063cc758e5010c683e31800001, 0x246d4e01cd0003808892a3800025bceb63c6d400176445188da000003bbc348a71fa298a81aa14e0005394342803026001dde1a4da15b0246d4049ba3327013c1ca14e002744e90847280010a06c298e0000015b78dd000, 0x2e056c091b52dfb476c20344c0020240322280c0000a2de5bc006352de5bc00009099bbd116b99a11542d1532cc808000a62a1b924683f3ea0005380c0984b400eef0d265cab0911fb14c531502372362920607e03cda15b, 0xc72440880004f094c6b9a085a94c001354a094c000024a0940002505331d22c1a27d87e75099c83919f5a2500011d62c9a23fe6476c99c83b19b5a25000054c8db86487a986bec48ea9380042d8542952180001429452800, 0x8a6984bb1a60180037203f14c5406415b024954e01ba3949840031e3e52792a80039a29c0604c25a007778693b2014049f58a91846e17001e808ad81244ca64b797208493929910255b6a08ec41af00d2980001444088000, 0x271194a00c6000094ad1500e8edc3a000035a85f61f946b194941402aa5ae484604ac2e0c4c1c2500034a1e53ca0000518530a0034146439a0034a97e34c0034135614e00000869dde130060a739a94e2fc52dc88108d970, 0xb1362eb691c37a201afb42194d9dbc65d0f99059532fcc856902dec4e4185b35f812ab15b699537c7601535342a456ad04854ac75ab5832fd92094074d663186a966d704e5db4ca0a60a8001273271946a800d4476c6a8c6, 0x48534b1e0cc357e6fd5fcbfd7ff0160428407ea95630ecc74101155d1816bd95cb94186f204004000182b0bbc0184005680557e70661a2c786ca681fc3b87b0f85e60d78ef25db64ac9eec02a00006812af967d996b4076, 0x61f5b0ef0a063b5fde39412ba5562f9710131840d80004a06b32d68036092a95630ec0a810589b166f5b3e646cc6f88ad6c63a06c005680497e70661a2c786ca681fc3b87b0f85e0415b2edade0815ed82b1162572810000, 0xb16831b32093ce8c0b4385050200008698beed4100a62a01b4270c899037010000d0518010000018676c4887d17a1852052b16831b31e705c824539a64616303016870a73c140800021a5319a776e734c29e5ac75480d876, 0x39e27c1412f2eed9104a30b1820000869040764db0050127d6309cd2e01d01e4df054139cb85e0c2898100004445982d06177023c30800d0435430800d04fec2f000d1e3b827000015acc15000018676c4887d17a1852052, 0x1cacc0f382e41229d1858c0c04bc401090021a410169442850a19f58c2edce68090e80f0d54dc9900dc272040bc1842687c0400034069275a1f0006952dc184006939de1780000c33b62443e8bd0c290b43850a562d06366, 0x70a0a0400010d20801b84d0bc1843e4610e0298a84dfa001386e05801e33410000d0518c3e0000346088e3b60c2000051210bc000056a009a0000569f06e0000619db1221c1416870a8204fe8bd0c2902958b418d98e7990, 0x3600000869018676c48870a5a2c1409f2d162c52686100e150623025ed9ac61773ce824e7b64036080cb9561fa1843e0a62a014c384df9941386e03c01e3362080c000030ced8910fa2f430a40a562d063664124bd18168, 0x13c29a1bc3d408818528569ecff9cc095132282b23ff18c280006952f831800692d00ebc50000711a3d16095001a03490e311e00349388d2c184006926ec16000695711a00d98530018d8781770a4003499f80400034168e, 0x4380810612f0a486ac669bc583442990135b9985e05846026c73061320588478a07330002b09b0000335bd892da0834581bd188710612f0a486ac61ad460184b108f1a214c2c6661362f07319000237048956d378b043901, 0xd25a01c40ca194001ca8ca194000408ef570ebc65000002370066b7b125b74581bd188701020c25e1490d58cd36344299017330042b8c6001a574a01c03800349b5e16a0034938816a280000011b80335bd892dba2c0de8c, 0x1498c53281d70880cfc8d9949c029800122558066b7b125b74581bd188701020c25e1490d58cd364806885310e4044f0011b826f30e6704da345065e68681c5a81c18c29a1bc3f408818528579ece60650336435880e000, 0x8e254c8d82b7f91bc8a6a742839e9c89503c000066b7b125b74581bd188701020c25e1490d58cd3648316087202278008692ac0702bc712a6e600f230d1b91830e79c9e5887308f320ff82881c000244531500a740c2b800, 0x2a141c150372363de8183f3b33200f0000380335bd892da0834581bd188710612f0a48684389e002078b81438de46e7bd0712a39f7185703c000051b90ae0000e00cd6f624b6820d1606f4621c4184bc2921a10e4044f001, 0x1840081e34e3700e00cd6e4044f43914afe4558690000040f1a71b8070066b7b125b41068b037a310e20c25e1490d087202278534390f254c7a4f712a39cbb6b98e41840001c019adec496dd1621c4f0010d207853263, 0x1a43080103c3700e00cd6f624b6820d1606f4621c4184bc2921a10e4044f09b7f85c27b8951cfae771d0810e0003080103c3700e00cd6f624b6820d1606f4621c4184bc2921a10e4044f0f414b3ddfc8951cfae49589b, 0x3804408241d843ec8681e0770ac308000146ec0f00001471c0e0007d8370c280c000004066b713c4040e01e1b869c3086910e54c1b91b7f850dfc80540c26cada7828ca286b9a0d88280008000142a450000dc69061d09b, 0x7e2786d0bd9982a463267d162f80001a31a3180042a9683d8548008570104d89e0000684d89b0018f89309b00002843887000008748870000300305e09a0dcc2c7117c184b1a740271db611678ba1a40004d06e178036bf, 0x21b0a8688001ebb8e490be0000060a83709a17815bfc0181a46d8be8c2334088611941a4000062c683409c6919459e2e8cd00064c818ca00036c268370bc01b5fb0a0380045f0618ba58ce181f026ac043a411f6434b3ccb, 0x23c0031f11e23c00026837d4a907610fbd7b32c30c5dd46450a095da103453d18b03c3546dc915325c8808d28ed4487791c00100e240ef202000128ee1de0031f1361dc002814cc3fe36c0000a580354002410381341bebf, 0x24c000c5a7a0185c8934078903bc9300009a0df5180c4f45c807edc3fe554ae9411d649a338af0cc1311a0d28edae54cccb1b6354930002aa5053d01e3161341bea30383bc8f48b0852d41fd019f7ae46947124c0000d11e, 0x468568004078903bca000003c03026837d47a940e00184049f666d91be9256548e95276664a042bd1751a46125101e1511e26c000758af9d24a000491841b30938004f40783484d06fb408e6a5002504aac8824d246106cc, 0x1862d3d06909a0df6811c002073518be24c4d8b914001fb70ffc922d256857c671de5af5cd081a4a662dea520331e440eb2020000e0014921341bea35952a40600f40857880c5d2508d0331010011c6890d22d600033462, 0x42c89494000b1206c8e1ce43885805926000e200580b000e540580b001624c08170b6470000010381341bea317c03034ed02389e8c592626c7ff6e17201f248b49402b42be338ef2d7ae6840d2202354214fba4e3ac80800, 0x17c4041b6bf26d01e156c42ce0160d15a3f26175cd0824da2cb4089b164a10ad8cc6ca0080800d7e007518beb138fc6b91282315c1f9679125a4ec9462b415c9368b2d0226c592842b6331b28026c001f892870e4a000215, 0xb1273ac5a7d1125c40030ad160a0b408918c389c2909aed248a020831c588300952d6720b6a5e2dc00349cab2da0000523c2d6001c46920fa5000058924da2c44d8baec4a0c758c0c04d80004d0d20df685890380075180c, 0x9ee5ae440d55732d4ca8002020198504d0d20df685890380049b4612dc470e7579b165c4be2e5b438b0bf27e31d5df332a20c4608780f23783093b03631a63400018a9463400388d1eb34c1000d04678bf000d1e890be000, 0x1341b90100dafc34ed0021a940098d0991c4ca89531d5dcced76ba818b45828c597544e17e3664c45918d001a4f41388d2adc1c285b13e7e0cf33a2ee4c59aa323660018518eaef750312a2baa5f95199d0000780e037, 0x9a073681012b6044096bfd460300f03631b0446bc2a40d2d25a8422020001f8d596a6340004d0d20df6801c002404c69411ebaea311368e26e44acf790a0fc8080031d5dcced76ba818b45828c597544e17e3664c4591b9, 0xdb00d9f66a71b84463347137b1d8b4a2140868242c2b12a494acd7f008224e72753486f8c51cd3b00034140c39a001caab237c0022d4c84286f400278d7fa8e4a9f92e5172348dc533b636242dd4c35c6acfd37600034837, 0x15544ec0000240448095b4f01a4009bb0126e8ec4861e6254acd7f314ed3626a6314002c4c662d28850a1cada20db538dc223402389bd8ec5c802089409074e727524a690df18a39a62800012023624ad80107e35674ed1, 0x92a0fcfca0590b17cb498a00000b5a18990a814001012b69e000811024628f29f88d3a84fcc95314000ec11b769b63620a0d4c35c1f8d5a8a7e0001d8236024dd1de9a835c506c480efb3538dc37a794001a063d350ef000, 0x572925654b445800000c8607e816c4a2492da90ed9cb92b216549f92d2b2a2fcf924da2cb4089b164a10ad8cc6ca011300090c0fd028f5dc72164aa20442595120001da771060002021a40098a2c62c0698ed027bbc96c86, 0xd481a50622600c9e11aa058bf1989b1f8a108f00000190c0fc0822492c76d1ac953f28d4000104f400502d893968c2429698be49b4596811362c94215b198d940235001a90ed9cb3848b27c8f5dc739a4e230000708e59db, 0x39670a4296947894c9b4623753a768ed857287c1d8db2dc111da9258569e417a88b289d51a80001487d0f80000487d0f800d71a810fa788ceed36241943e0006a83f0af3e4bd2b931a94c000012032181f98a92c72e42969, 0x35cd04193440003498a41840400c8607e8980327846a3d67348501a35cd041923e0000358a34447cc4c56769b636214601a0415dc8ad709592fed301a0008098a0d2831130064f0006432351aa0fd02d893372582d6a4, 0x9f40d930e8b0505a052686138e14f3a086cc988efa67001a4e5d26200063abb62d43d752bb9820c406ccea3c8b0e14ba85b4a63c061261001a0b48a53001a4ea623c00063abb30a23657a3913c1126751a80083322768a26, 0x8aa5f8591314d40013c419d4db441f8d531a898c89d99d299c000064f066ca08f59cc68933a1407fa99da2354d3158dc8098c48d400474a1c2993480000c9e2731a201a3d4a0d770c5754c7576c5a87aea182614899da235, 0x1060033665e6140051e0834283fc41800036e153b68d0839382dc551e03c93e0b3d188713e800711a08c427c000674c75d4aee608032728e885130d4406c9840018eaec46c2bc76112675390000c57571668b0502244e1b3, 0x18b2c480439c5c4be1a42fce153f0d4178abf46a5c0e4d393e207040350000693148308f89520266c0080602063abba78c5b5daea06230487b161bc46b2582d6a439670933ec44d467530a7dcbc09b270bc4ba20cfa1a4, 0x1a96240084e10094c978ff34851f211b3b19261980e51646437792d1472564a1f92d8ede2a0560ac00000eef25a2fa4b05ad49154fa0001a827cb408970b62c272531fe690bf58c50035000680d259447f800238352c58d4, 0x6e05b00020cb129734666c148e155685f2fc6313e216ccc7382b10b0018b0858b14b9a33360a470aab4a01621460672727c1460034666c70a0a02b13139c5f8d264814669851800d04cf0518000505a1c2a08d162904fa0c, 0x25c2430ed1a87d051d8b09c1587912fccc42cbf0560001a48098a3368308f8831a87d051d8b09c1587912fccc42cbf083001a4b4e90b0018b05199021685cb602070a290209cf4c29f0d98a3001a03493883ac98400693, 0x340a21280650001a4008830bc5c2430ed1a8610a18566140180818eaee5beea062baa28e379b933a828e0e8b05094cc6237042691db9ce0ca1580068f0ca1940019b40846caf0579cc68a7dab92540ec51800106178cd869, 0x220294cc8f42a650cb792a82235cd0203915b1041800015bb83480002204cb1811000004348832e0178a1c861da3502b15b0220493c0f32de19753101d891be2c2041ae80c2b00034e3713c6a685bb106ba884a0404003b4, 0x4d4000008561e9218ad8a50d2628090ed560fe4a1ee84d4000348a533254c88083d7fa8e4a97223e90d1098a3e8494c500080706f621f400054ccc883d7e440528f4255046450d7d8880cc50003323d0a9e3f1ae6608f800, 0x5080002b0a50d254d3527d7f2534cc8f4003a8c5f2831a94a0b5aca952a0c0026a0ac54e38a82d72a0c005088e45054100029a004b4a2142850e0a4851a84ae38eb94fa0002b0a533254cad8110d29a80e05ed7fa8c8fc2a, 0x39750e4b0101eb39888446db84aa0248a768a24001991e854c6bed1822a0c0026a0ac294a98014faa0d101b603872cb2c9692bb8d3e8000ac294349534d49f5fc94d1e80054185e90c351426e317d41cd3a8300125a846a4, 0x92c1580028314a3d08842b03c4960229552e0036c6c4914a5400001a867715805e8229d26aa82528000e16bf92c17948000512019418a53323d0a98f59cd0520c20c341afc084112865bc8812a5180000328314a3d11081c, 0xaf0604118172381b9041090825034589f4fa5888e8e2548c3938d1f52800349caf4fa002c498eaef5d83162c0086f0e72762f89d8003b452a9a8000010ac54c7a19914a9a93e806506a25462905280408829785650c0f6a5, 0x187a26a50629408294530440a1c04528000082942dea6000010220019418a53323d0a9ebfd4aa52480f59cd0622348a443b70952940003d003153333afd4ad89614004aaab982322a6a9f28e51a53b2e50c0256c5d76, 0xc7e35ccc29f0000182b1531e866452a835280702f6bf3a20408801e856a500005e3de1313a1d1330ac15ca1b9c0744001991e854c03056002a514c1a0d7e53d582b9d50a500061abf24e4a7c1129e00123c8a560ae754298, 0x1f40002f04d06e019504d58224d47d0361f40000f03709a17b52806d7e071851982244f10d8c49965787d00000431062000c758f71ce3cc6b06215a5926e7d8620da1f52462d93e188000268379974075d2a000017826837, 0xb1817108a103ed984130984b2260006828f09640005e06f9984b9f63ec00321c773ec0034ae92d28e202e05c001a2a7a1f0000094f813e000134264e0308638ced761124dc0001e00c0dc2685ed7e07215ecc1f49255ccb5, 0x9aaa80aabfd8e44d93b0d48c2b943058baed5e0c082302e47037208212104a068b13e5b4b11c81c4a91812714bd4684c0000ad6241605e09a0dc0330a8226609a912278ae50daa026e2189f01b33a1554f68c0c0f10f821c, 0x11ce945a0b34a6a940068a9ea9640068a9e07d8001f263c92c9b8000343e87d0002486a2388fa0016253b2e50c0256c598102e820a016d3901d43a800d261d43a8000216242f01c09a0dd4a0066140054f8fa40881920898, 0x7fae94a0c913fe7d92c88e1f40005a0b34a6aac002dd5bd6d55300002007ac482c06e1342f6a5038019850019aa1d629c718e42189f1410366747d055d1808248ae50c0f310e2423ff5dac65780b88e2349374367d830a59, 0x528c282b01003c2601f8d531bb476c2b954a4489e45749686c308fa0987d84c0003ed62d7288933a7d800004046472bb09f31ca90305783ec002c482c020c280088626c4f80d99d1f415746060798872c605c422841532ab, 0x3a40000d1da3b4002311552826c400c9127e4654d68b0505a044a1170a424a02082c47212f16d54a9348c800d272ed52800293184710c69388440047540857a15ccc17a46400167232ff75e8fa0000dc2685ed4a01b5f81c, 0xc7e13352ebf038c2800919136768e94a9c43b5d5329a53d1d66620417a2788c8006140074582813e5a044a3a422e1484d71280820b11c84bc9b8b6d8f54837aea33046c09d53000d17a191d02867c1b966dd44740000d1d2, 0x49a1a2f1ab454f6948c80072ab255a00004a0e01c000c6e0e01c0004caa6a548f613d06d0213f8eaac8000060bc1341bc57c7e1335f81c6140044d9da3a52a7108f654c2794d2048eaab00004d0bc0181bc57437188aa9b1, 0x49a376f1ab254f69418000615752bb2572c6ac80068aa8cab0001ef09a0182f04c4e80de2ba1b3638fce883f2c607d23983d7e07185001560465562b2d160a0b408918c845c2909952501040f62c47220da5e27e0e0b6b9e, 0x15a95c18000534a7a3aa0413c2f454ccc0f60001f81f6152d4182655352d07b09e8368109fc750600001fcb591207d8568b05027cb408918c8cdc29099685007b16213d06d0224227e0e1deb9e05f56d5625e0601eeae990, 0xf60014a0066141581b84d0bc260f7a47da013230bfc4e83e89e030060000031ef0989d01b84d3a20fcb181f48e60c2f6bf038c2a2be3f26e86e311b12aa4641809b3b474a5a621dae1ec4f96854c8e8c2563aa41d9525d5, 0x143e230da232000050c9192000010c9192000030300ac91c3da9434458c0f9ef3369e0009b18af1894411b130168a0c038ac2809c1d907e2a67d0da2551189f8dd000681c350f27e2a40061abf241c86eeb13000005134, 0x424c48bf2aabc69340030a4aeaceead933b49340032354958b16aa8acd69581d52b20b6ced0002c6019851de2686683968bd19ab80da3fcbcacd379d200066b4668b2c607c9fb0a1ac805c3de2567752eb2a3de2c4a42134, 0x5027cb406770a1a149a57567756c99da3a4002ea5d64df6910917e526a4c0068f0ce19c0000648e1ecd116303e7bd3c30a8ac5a510a142bb3e9130c9da234c70a41d844649f8383a43694d39e13e5a1c286849b752eb26f, 0x1a3d60ab700190de5aa8001a0a422a7001a0a41aa60008e51b80b5260032f385d1a76a8c93f3b40034147b3b4000032470f6688b181f3de9e1850012362622b0a02d2850aecfa19234c70a41d844649f8383a43694d39e, 0xd0003478f81f00009790b21600349a860fe0002b29406037404a4d2bc748032470f6688b181f3de9e1855d4bac9bd09312de3978bf18cbc6e15550a23b4a4e2fbb7774574958680fea9953cfb39c1c09f8465513f55b868, 0x1a7aa0dc455572578e91da00001ac54fa28dad0e90000148ecdc0003707088390d84a374000060ac91c182940f61a1fe40720e1a0000dd012158f7963528018182786141a12bdd53c609905e360ff17d0a10b1f13a26e2b0, 0x3b40000d1ac35800012a66294000b81431522a40000a1522a4000022942a4002940600182b24734458c0f9ef3369e0008682e050f5326a510374e14032705047a9da84a3ef542b09f646c8c8a927e36a02068000018008ed, 0x4f0c282b0012c67bd2381f3441a0508d31521ec70bfc2791607d90d2362823a1c22d2852874fa1c45295868b04143c0d9ac4f2768239621103585e0b52ea7f023800d287ac6b000d1807d850d63f77515984708e003454e5, 0xed03ded19f54bc8d9ffa573a40487b000a203d9ffdb90122c8df0f60022348edb237c92c590f600008006483b087d90d0761a2026dc24a5e6234911ea1a0000102d2576231ffdb9164ec4728ec7d8340005280c0cd806, 0x1a99dda1c20d05160fa351ea254dc07b11035454d2b8ec024dd1f69d24ad5c95e9813244313c5341a00008627ca792c93c00046cec50f3ffb722c8a90006e256ab99f73e88d888000ed14407b1aa5e76612a9f73e88d87b, 0x3226ac92c593b4000cd93883e357610fb07636c441ab2780012090d856220000060d139b62047020a501819b3844e20f8d5d843ec868db3b06ae95c769226e8fb6dc43e4ac3d80008e042c4a9406066c03278614158009a2, 0x2aa4e06d8d546a000030689cdb1023810b12a501819b4f01580080d0f64f02d6a43b47aca2a352367611dc6210c4f80de8c0408702e2ab4356303d8000126ea6a23b0011d8fd9f646a0002d6a48e47ec000fb1100ecf5800, 0x57307e749cb1aa5b54311d4fabd5430000312d94300000c1ee6a8689cdb10238105280c0cda780ac8d53300937517b6e179a049255cce94cc00234c624709980058910c4f80de8c0408702e21ac595e2bb238470000cd85a, 0x2705550f97ddb85f40001037401a6a9a01af6253b1f65ca1804ad8baeda72bc18104605c8e06e212104a020813e5893606b50d4041f8d54bc884e5a1f923b71360002c49c61596d3908112f302a34978001ba0129e1248fb, 0x8aa9d8fb2e50c0256c5d7630208c0b91c0dc42420940411a2d2f0e20f6000238105280c0cd8060d1b127307b1af355331d835637cbeea58ba4e20f95d2aa35520c91809b703400000d3546b810336004049ba4d87ee3912b, 0xf7178c8ed9808015034664711553b1f65ca1804ad8baec604118172381b88484128082345a5e1c41ec000305281a0b80063453989c1cb0b5354d00d74d411c0816f287624cda78614158009d835637e80c0449201633238, 0x46247a8949d2e411c000065280c13c0470201a0b81432de9a83da882fa7606f92a822024dd467060001444598ebb64dd11b255314be80000c0c0341704d411c0816f2876254a19b4f0c282b0011ae6826a9a29cc4e02d1cb, 0x27c5780d926d1808280a1c594b582e53cb74868df58c0d0000ec9b683a1ec0003053237cd59d829b6242b2038e89411063f3168c6891f92e5074ecc5f10c4f80de8c4386016b21db741a000299356760b4a212871d89a98b, 0xd00001814db12158ec29908e1a0b7c768e24d4c5a31a247e62e0098be218930470000c14c9d829b6242b0684080163a45a26a7e4c5d124621a00003053237cd59d829b6242b06826a62d18cfba247e7719720f717e2d086, 0x4f08ee3ac692de9b00026626a998001354d40dc9a8000605cb719f908e536c48563168c48f0688be764db50f93a46c92a664cc000ec9b644543e4e95e3234062f1554cc000c5d8910c4f80de8c0408716b05cb748696bd8c, 0xa02687c61236578b7cfba0280d654ca9be37075bf94cc001330303f211d362860bc5bc4197d4f0a1800030dc67e4a685650dae6809558e4a522fc61012a180058910c4994a000b131c62e0098be2189328600054c1b91b, 0x60536c48563161a118aa62a60dc8d8f31ef17cd3d0e3b2a980003029b6242b18b4621a133047a24370d3eb901f17d1a19c50d178b7c623324295300028255680a8600011c1814db12158fcee32e49994318b0d08c62f9d9, 0x306e2788b0a980004706099953135550ae15d2bc57fa9c6e5004cc00201c485107c95f80026b8fd4fc581ee69d5e00014aa0c34c03574001f62b714aa0e01ab8000fb07985e53f01d5b80026a54c1ba6c1e6aa000266, 0x3363cc04cfb8ec3acd3eb99b842965042dc636d610009933e8210eb9b8b0400407832479600002ba50cd895a444afc002a82a666452a830d3aff51c2a5500009aab754d01c1b63f8b11a404aa89d0aa0000425326ea63aa8]
private def sub_c_0_6 : List Nat := [0x9b89980003029a1593322142850d5406857e134cc8091e611c8a6a71b83866e4541a811c000304cc158a6a2142850d5406857e6642699b1e66e804d893168c4ae96908eff1602c12365796145e23db7092c9d08e000cc84d, 0x605362f969442575608d49b8b29612c5993330af2c5000760d5c7691c5ca892c358a003620ef316b0c006b9533331610008ab1535cac1001a84fc90a5500000484d2e03d01f83029a1588a3ecd4e37070cc82371c54a0d4, 0x3f26723141e2aa0dd61476a24b0c23800b122189f01bd180810e05c434aaec62c70005c07a0017f80308a14558c000239701e80fc1814d0ac134049ba4ccaa1628684f00d8e52c500011cb80f44ccff02699b3740246a83f, 0x1a80262fcdc428b34000302e0b31f62668c2b300003058c5c07a2c5336b26308098be575608d280eb0cd12c0316b30006a13f30796480009a132308d23f301e242c358a0001814d0ac11c7a1701aab15632c78c2fb11a6a1, 0x1e723c3c953595382658d42bd149010000605362f805444fe5670d48a8809010009c137d652ce00011d6603029a0043480c228fb3538dc22266e2a2cd2865be2f80501332a6f9d81a90942d6a48bc644ff87b59a00070c61, 0x4427b800047060535662cd404b015fc614691882d1412ab2427004c1a8ff1fc8a559a00166202060134cc809550ff0cdc5f2bab04694074d4b0cc5ac05800001814340466404aa88be808001430bc0c0a6a02469a840b1f9, 0x5287b967869018453538dc1c3328a191b8deb40000300ac53566ac758c11c341a059e178a196f106fe480a0400b16967800060158a6acd58eb18238689aaa51fe15350d1c9678000acfb3509f98341e5619ee7f8ae0a99c9, 0x8b1354d14e64624e0ed9cb4583de565012366f4028098d250e37a941a8eddd1ba206b682c708a1140001814d0ac11d6686858e681632d009a66404a951e69e2332cf2865748a3fd08e0001805629ab3563ac608e1a0d00d7, 0xac0c0a6a02114ff1638474f40da3084d012b01352788bf01e2c214579ae6744c4dc6b288dd01570000450474f40c0a68560bc50d0126a58eae15d3f94f00163320200011d3d056060536c482c0021a4063ecd4e3713c26a, 0xe8002c482c39d62cb896a2f98b044a7e2fc80825e70516f3c2580004b97d01000586ed1130f300011d3d0301148087995333229541ea3d7f0a91081c5749a84500040422823a7a0605342b3fc58eae079ab758a4d479800, 0x8c28d0fcc6289059f1fc5708e00023a7a1145c07a0360ac0c0a6ac658eb301f81fb120b00099b5929e230bb70133a22fcc42765a51095ddccb04868f38b069c856e306b07ce1226463682c704b30205d6e874bc8b7983566, 0x37a5a510a144083ce744dc54c611581a0344566c48124635fc16111008ede1584b253638d50350e80031f8d7da3318238000ac0c0a688a2e0b19638477d899a308300002282b03029ab1963acc2e03d023a7a0e80dc26912, 0xcc0003a03002256e308662e0178a18054d4fe55d4034f035c83ed18b1044092994d81980003002256c3480cd4e3713c0470e801404c612e050d354eb9beac00916f4061d0000300223722a6a72b611c3480c4f015800c5f, 0xf2000180112b6199f66a13f222852a8315700d61bb4834198000300221983a3ec2b6b241b81c0bc1335fbfc06c34d62812822078c688a000fb0ccaa80e8000180112b61d03304d3320253c45f442850a1ee706c048dd1ca, 0x1ce2554a1702874f23791b3dc0003c8560cc7bd638302b6229fe1700bc50d3c26a7f31980288a000158331ef58e0c0088012a666452bf944250e10ea31140002b0663deb1c180112b6fb3509f90e81e5fe1531e8a0f5f9ee, 0x205750d8563b019a4ecd53224962f0790000283306600097ea8d0f0cc0000525f0ac0002b0302b6044331ef5280483c88a0d20306e2783dd1c4f29f88d20c0000300222286e6a70ac198f7d8927da304301b4380802e21a, 0x23f43cdf900c9e8ad98bb121a353856222452429bd28a0144546941da2f4601b4386016b21db741e400214442b0c8f48988c3ac450004288844895632e1e634ac3db0ed2448790008848d89141b8fd8f1373e46f753811, 0x142576c488a0588e1db4623dc8884acc00f20018509131d5deb162daed7503121e3048f27f3851c4503459620b60cf339ee000fb185485a066107118eaefa2eea0620365d5298521842280021444246c1b953060244ab197, 0x43a00203c6915e8380011b8de0c0ab2210f3b9ca9bfc4282440301106c5744518431d5deea182a8835cd04071e2b0cf70000043c478800122558cb80190ab1e314c04442280011b8de85110837060244ab1970021e5f6011, 0xdce7b90eac344c8e244c85db01a0adabf0f20001b953122b0d13489db03ad3d42d0ac4a64ea38000ed08f18b44c000f711b8de0c0ab2210f3b9ca9bfc12265e03a1d1fbbbd5f8163f256d47e3f43a0008d95358e83a819f9, 0x9ec8e0dc23c3972491e000d73b8d1e23c00000b64a3c00046c4895b02435c332380000c07ec5202c874000302ac54dfe22658624400a21429b9e44c9c471b60fcc851fa1a0f700023654c180912ac65c00c6f4428503cbfc, 0x818c268b05027cb4686212ab5c29402c49c6822664d95522684e5160000f982ac69b0825055389b00001f208b7536000711a3d5f26600007ec4a13d17a300da1c47eb75098003b0670214cc4be000d391b06e244582c7, 0x2a9081d628f072420f866c42c825c2a9c4c2550006828e0a700038821042000680d24ecd47800d2ae20aa1540002c163d890dba310e2d609cb74795980d81b40068f0d81b00066c14885904b854c21b68306d0018dc2c859, 0x9ca700064381ca3c002c31b80dca9a2634f0b458238d720051e0eb58e2bc8d89102c7e51a49291672d6525f4f435c86a139885512f80007e8180f8b058f625132c3236244cbcd451606c2ca9a358a46d006d77a4fe460ec, 0x47092563d8915e2440fa7a1ae4366a29c0361654d1ac522aa2d01cb0daef49fc8c1d908371eba2a85500022658646c0d8595346b148c9db404fc36bbd55000103184d160a04f968d0c42556b8528058938d044cc9b2aa28f, 0x6e89a168015868f0758af1225527d1ca1ae9e8aa0000f23701b95344c69e168302acff000ac32367b90ea3c1d60fe5b9540ac7602145b918494aa00044c1e46e0372a669e168302acff000ac32367b90ea3c1d60fe5b8b0, 0xb0c75a269129241f8b058f6248d81f4f435cb3a5f53806c2ca9a358a464eda027e1b5e0bdc10a7c3360a4550825c2a610b69f02c80004b7ad54000c6e21442800a1f1789fa5f0000c03c9562a6371fe1a73dc46d0ea5f, 0x8361b4002265861e48d8372a60c0ab0011b869dfe42d3dc8745823c1d6165098563232306a84296e16400079060b0c6e0372a6898d3c2d2acff08d9ee43a2c11c6b90028f07589132e550db2229120fd24cb70b210961059, 0x1303c77112d7f851506a41d84798cd68bd1806d4d23f268acc3926fd5d978f700049607c4899788c2f4428f691855345e8c0368fcf312f0a4314f3000034798f3000034648aa0009d73a01f88500046c488560cc6476c8d7, 0x27e0e310ed78b6ef5e0a9a11c0e41409f2d13e484aad70a610a0572ab85883b084baa2b52b8390000953026000024478a2149646c2b1d88b6494bcc8c4780002c81100c59f6c30a44cb0c3c8372a60c0489560021b40f810, 0x41a51465241d843ec1cc461b53307b085109a2c100ad9164932f1a85467f2ea839001a4dc11a8001a2c0d820d18e175768d0839382d8723c7aad038c369c4900001a15a2b4001243511bc568001c431a4588400007d85260, 0x122558008d71301980805900046ca98301225596185900c0441c8d725c198080390007b82c81100c59f6c2265861e4a983012255878a3c021b881cbfc072000488f125a8852581100cc288d8372a6558cb8012c660f711ef, 0xcc6826a86d478ae497145483af62303b25c0000800612246c331a00da165259d80220dc0092e44272c96c5b3725e44acc93704b80024b02015808b0a122558cbc9d8304950345b2ba228c219d373a2d0892e0000440311b, 0x80e0440330a236244cb801483b087debd830884e592d41b1a63389b27f06c6d4cc1ec7b958084d16080920adcbc6a245aa33f9754420002360df6d9b83dc000580ed8a5b6d0a1b9000164088062360dca98912ac00408056, 0xdab214698b0576338f128515a0008dc563dc851584fa1360001807925c58c0f8392ac54c2cc070220188d83712265c00a4b37251520884830884e592d3dc835584693cc2f49fc04108000180594961e49716303e0e4ab153, 0x80e4b8b181f108c78d01c21366d802a2219c464f7ecd27e6c47b4041b4210001672bb1d47b000004fd4b181315a018674851daac074c14912360d031e3a43380000215a53b63c141a63b4586d019ca14670000040f4a5ee5, 0x2a701dfe09b471ae48da1d41c2bd1a19c8ce5e6664c94927480015380e46c1b0d7c7f3ea34a1402d158dc800060559fe407136244cb801442afd072c73f324897000bf241c4d8000721e48d953060244ab19700201808859, 0x3f2058d389b2362bd63c924431586ba7a2b6760ce6b946919cbcccc99292457800060559fe1971fa838e90000721e48d953060558cb8841b869dfe4071368e09721d3a48380b0840000c0cb9561220e4420791b86e53d1d8, 0xd99b66638af0000e48d8372a60c0489567f826c578060200d86be3f0ac760ed00d3c40160eeccdb331c578008ad3110a1e200054c1c9d2060559fe09b0f246c4899700269c0b1f915f1490a2bf354048211d833932457800, 0x80e371850063e51a4f368b2499781320b5469bf1b5d50fe0e40030a3cc7f0c62364de7980068244a7f00030acd88dd04b853c6984f30000721e48d837060244ab00115e370030111af8ff6889801a788080050ac760ed41d, 0x14e8d8d35d4c903003c8002fc630d98842625d4608af001a0b4ab88d2821042000d14210420000317dc4200061406c3c97eccc3c0790c2ba97594987900006c1320b2162f31b0c31857583c8002a60c0ab1970f20e4420af, 0x22018ab1974371889b20d180000030392a60c0ab0afc7f01c3c8fd26c834578000220181c91b2a60c0ab1978d21e5fe40706c26c691e226c7da3a2223622bc0030a0f3a2c1409f2d02934338515e82d3085f05d8d904990, 0x586165136d81e272d10a4b61446c1b9532ac65c0096330634d3a01f7f85166213b0f3b0b5e9b810b168c21194c04fc1c621dae2380da9a9a86689a68c0e48ff572b3cbc9bc47000d162251d19aae2f05dea6e11d56c47000, 0x46ca986d11c2bd258361b8fb3539bd11c0008d8372a6239258f1442596168dc7d9a9cde8af0008998f1b98d2fb0470005867ca03c697d81b40003000c2bd61a26db0164470100da8f02c8000600e40880615e59c60091, 0x23654c180912ac65c0088e1af8ff688af7f826c6a0c158678a34816182002c49972ac244470afda235c8d8370cd3e80f83f3728e0dc2492ce64f524e04264992f89f2d0225c2d8b280b748ede2524304000dc7d9a9c238af, 0x7e4a6560390000c060a7a0ac1641c91b06e54c489567f83086940758689925c2d2ca4a510c9d18400060df90720c0ab1537f8352c498b2b69e82c91b122004332c346274b509f9468670974878e8b28212c21840002c839, 0x1640000d8b45562f0780b4001624e721c42c02c6100006065cab0390b3a8c00bfc14b085fca211820006e3ec8b8164000301225580095306e46c1c8591837e53d15b0ac3086e3ecd4e4448a0fd37a5154a1b600a35242c1d, 0x4ea8a6c987011a68ddaabf15656c5283611a0005a68b13e5a1c28b2b16308c605f05c640538b134cccc588001680a345d8942a4a31b58c4162c8d98b20016240d8c21696305916c040e150a85b1e02d00021a1658d878131, 0xde2d1eb0c32181aed35a95ac2d0006943c830c0064381e2d00068f0de1bc000189c22c8000301820e4ab197da02c47e9f902d14ec4859d4673ac59712f9687160892fc631c2a7e0899992e07276d99c19148ac56991cad7, 0x9024d0002d65af6a897000d0504092000d27388618000720c0ab197183b42c48b18a6234c0817280588983b60644704fe8b083a341190935a0106a0fd3f2167518012fc6cc2c1e72ee4c5400296cc3974e190291588590f4, 0xda02c47ec531a8236c49300086041181776c4734589f0642d10585f1fe0b884a08320395980342ea98504e361e81c0379240f84b81e5a02688d81e000c6c502c4d8c1875907a0700de490975a046c2889a3d55485d400643, 0xbaa7f11b85f0000e41815632e00751859183b42c48b11fb14c0b0d411a4c00218104605c8e3b62128234589f0642d10585f1fe0b8c80e56600d0ba8600781f11a15a9c05541e000afe5643e0000020c0cb956073a8c2c8c1, 0x4178d90d16c548df46080003ec2aea5d6424c49725e31680017303906065cab03c00dafd8518eaef5daea062305684025d537914e3885f33a828e08282d04bcd9b853be83ca01fe8d3b604680061463abb99dba818b45a36, 0x4dd8b4608fd8a61ff1b1fc5008f84680011a58c1e30a16895c1c8302ac65c60c718b84983c8c10000e41815632e492fc8d34e8835fe1981e84980058924da2cb4089b1685494636b18a00920005cd754310244dd8b4f1826, 0x32e3f6298790ff8d8780270a5989059311a011b330213664b097e5e3c62a9db09f7322d0608e5da0350148703202c8a4027001a0a410c1001a4c5a0b4000e09af1b71680001e30a0720c0ab1975cc234b18b44af75431024, 0x7f09e5481c04e00349d3f1820034980ad602d00003c0220181c8302ac65c00a0d3df1a466967d85355fe9021640001e01100c0e4180912ac65c00924da09d1069ef224408671060381180003cbad75446e2c6140e418156, 0x1e481c19b4e0ba0744003f1e92a61301c0ba003479fd10000046e2c078c281c8302ac006eadd60c409c234713c60990590b0438d85987f165626bbd761008544a90c733a2c1012c1f045d32e4e70a6a103a192c42d0608d6, 0x1680001e08dc5809d5930a0720c0ab19708d1c42e963da02c92ba934de6302e8000720c0ab0468e20f046e2c04eac83730a003626bbd8caf02c44ae9b2504334582003699551855749978bf3c470a37952666d1a50039667, 0x2f8b97160894fc5f8c70440e599ab16672901100003c6140e41815632e00446e2c04eac82e8fd8a61e5498b431806c800a204c82f4589f2d073cf01094100b8710ff32046072ed01a8cc2c493076c8641917504e00341337, 0x2ac0e41e02708811a3885daf362c612e53195dc39027000704315d50e40002203c0720c0ab197da02c82e8790ba0001e039060558cb8fd0f21136805d088003753fc442295fc85d0000c0cb95607314c139ce079626c5971, 0x1632c4d8bd3609905e3621609d318a60022cd0aba4d164b08b8f80379385e48770a074b51900326fcb119611e0c1ff39813309c1c81c9520640069317e0e40019004e299319aa0023d052cac72efe80e0928440c000030, 0x21604413a6314c006c49f6aeeb9430095b175e2c669b032558b805e92b2b07c3a483cb1ca99999820640010b04e98c530010324b4260301f003c1ccc023714ccc90a032000dc249327a926183900009d318019532b01f830, 0x600fcdb4dc0880000880604e98c5300101f0907a0a58422ad101cb3712b4a31554aa3002300004e98c5300125a0e4180f801f3010211b84307048c1e1e86642204400034c584c10880014d2a913e0f0000266149bc10872, 0x2253f5009693b20bc1c3bd11a0034a1d511a001caab60ba0000880604e98c530010880dc2681c0bc133686bf4e8118890713a20fc7a4a91f43e22bc1ac7e110005f992527123846000044030274c6004220d34e81187c4ac, 0x4f623c49099440886a28b24cc2c8006438fe2c8000274c62980094fd7e4482349e122264000274c6004a991b8495147c03f36a2480026314c65d15a5598e23c0016303e09d318a60020dc2681c0bc13046ebf4e89ecb1046, 0x78001850192c607d37ab3bc57901e0264178d92bdd50fe09cba0ae0e442c088064c629800844308ac076d63049549371152081daad85d2182345912d11e680678460480001388f124264478002c7792f110b04c82c13a74, 0x1220900000a04809000002048090006a0243a7ca8a742254481200004c82f1b10b00cc2813a6314c005378192c695eea87f0482c1069ef82c3e243ab00892543b04d3b22140c8000144c83b00032e2444283c088000016d4, 0x1110804680000c064120100bc1341bebf038078c6a9f04c044138a6003046804d5088a81435774931c97286012b2d4b8817d9808c209404104252f07f001a55c41520880000305e09a0df5f81c022c2813a6314c00412046, 0x7e3543a84ca0f1c89593e2824f648a423ffb712ca2243719c12000a2444849000022019850910ac5267308d923b30478000320900801e0221342f037d4a01b5f81c61409c3f8910ac5267308dd992d648a490fe00008806, 0x1aa36e489d8db9010d512b1f05c40bdd6a407dc37bd115c003666d91be0ee63ab9132000030a64c69568915323707a870793b334c3f8000320440330a04e2980083709a0702f6bfd4a092c481003c1fd5ced811e24a6aaa0, 0x1680025791d52c2cc000a5220a0e158b20000900c81100c09cd01c20ff398571531e8666484115722b80000634009c532630489551300192a0643fa4702076ac482c023398e102635a42d05c1e83e66c9c241d843ec86899, 0x4bc2d4350000220181202714c98e4f4e6003255238101644f35205a83c1e4cdd8905806485826da211cc68441003e2bbe791797597286012a5010409f2d0218fb91d4fa2d1dc3cc17f404350470005b4e42f517e003498b3, 0xd0504c5f80072ab2c5a0003368d62f06a0000180082714c09131c9593c91c080119cc2ca0f13c337a902386ad980ed24ab996a11c0007903242c1302714c00615a0400a81a640441015df3cae50c0254209404101a835000, 0x8092476e04700054c7a0a5221406020fbdb8496100b4000018138a64c60912a80192a0648581193cb0e7324702011cc89ab24a7686bcd54861e4351531e84414b82aa02a190a0801f03ed5cc5ebac8885a4e917ead023800, 0x1cc8565584836d37824000de05616e04a00012824d9e0920034a1d0180001c417b17e000030a14e82b80002402201813a6314c0064aa5515d27823ac39cc91d101b644272c0800d1af3545a41f3364e1208fb07e3541d97a, 0x1003e33c8bca37a34209404c28234589f2d0588a39cf16a2fcc851a1cac1060330092e9c378320e00d2b280385e12ab9d5f84e12027003001a01c3b486099b34364a70ad7db33420fab555f12039e79d04e6765c895bc208, 0x21609800803092b94300959582033c9404105888e8b54fa99001800440064120aeb1209d31801aee6393b062aec3f896d78baa1109f07e092000db2200480186b8274c66821687908e2440c82635a42d058a60020fe64044, 0x9941294b04a001a4e7984a0015dd1d049001624138a600211c48a639240b0ab19704c6b4858441003e2bbe7917975abc86012ba34a0261d167dec616228e4cde64a2118122d26bb0900000c82415c0186b8274c668216847, 0x17885f3725d03aed8c80518a65c40b81d00009d318a60020c25622007f3f82400008e244cb824032098030274c62986b9a085a1e4570030900c24698407e12abb98e4ed93abb5d411600c0018eac55dc3168b13e5a017049, 0x1f1af73c8bcba975930e8b424c4b78a0947b78c2558627a128006828dc1280000308e2441201900c09d318a6002120c201d14234d584249f81e4f94c60060002395632e09abb98e0c558abb5d4af17544e68bd180800de4e, 0x46471db1404c2821be909d16824e782e32029c729a66600d061d6a0e01bd8e17878f18856193b981f83b817000e543b8770000625907e00009c0184408e5581201904c82f1b10b022c29318012c62846981f848514ba080, 0xc0256c5d7802e08f3cb851009ac07c2416314e6691b0060001320bc6c004a064e411a2c4f96816a85496c5304608c0069301408c11800d6a588cf8431722cd381c8956c0811800b19626c5e9b2ac65c1320b04e00492017, 0x60000ea0d03a0000111a03a000088472ac65c01953d4a2947a0910480180081003a158882e50c025411d76af12b4cc0172ab356390170018fcf94460460002395632e0900c90b02209d318a600200c2204ab120752c2e5, 0xba9792f1ef15543d95381d000044008982360dca982761458c0f97400c98c536c2d4805c586e21a63b41c843143214f70c900a03cae9671ed0106d01900002b758170000440330a032090239972ac2440195302e2b88101d, 0x3c695d895d4bc978c376f15556195393d0320008d8372a609d8516303e5d0018064c62980081903a78c508d3049090ec8910f2956698190000440302714c006872c33e491c4383c8ac0900016303e5fb2f01100cc292bb12, 0x2119101b64420700ecd515c9d0f1c724aec489edd4bc978c3758603a000b181f2fd9780880661444a871e34aec4aea5e4bc61bb78aaab0c3da87c5b54e6694f68b03a00013b0a2c607cba0032fd9780880606e0666a8ae, 0xb0ca9c9e81900009d8516303e5d00197ecbc044030a6da0074b4891048248f1a57625752f25e30ddbc55558627aa9caf6c28eaff49a8f403a0000e89102201a6aa7450514cf782400001b5f82761458c0f974006045318a6, 0x3e5d00c9562e0178a1c9591ea61238443401fcf1a57625752f25e3de2aaac338627a5795381900009d8516303e5d00197ecbc0440326314c0040c81d32e134cc809215255239a2a2478d26a5762457aea5e4bc61bb78aaa, 0x4c86c3082b10c48d511af0b92810802b0001341bebf03c070cc45731bb601300012265c0330ad7e448a482400098c531562e0178a196f4aa9a8bea883b037c954110126ea3381d00000cbf65e022019850274c629800963, 0x256110af6c2aee3844a8b19800b8001990680fc6a839068000049ba43f3a7688390009a8cc00937519c1a0004c629b5f91293c0b8000193ec09c0301003b6240198c2fc0458526314c0dc2681c03c1335f9120482c4610b2, 0x4e0180e8114c62980080d04846c330f658676a2cc75db2850d541d088906bb81712a2282180004e0180c81003ac28ec1ab1be0b8cb8910adafc8941b2938fc0683900009c0301902007408a6314c954171990120d10a1aa, 0x4aa7ca0d8911bf27687a20072000138060320400e8114c6298008390869541700d2a646cfc19b4763d8ed4598eb18b6c9ff2d22c60e8174820b8000390320400330a04e2442b04363c7c8a4d0f44010c0001902015848839, 0x207d8176dc24a0e4069796145d001e5e70a78c5101db12045318a600211e4a8b293c0b2732317984f2ca6a43f60bc8d9d80861280000603a0444882493b2388d9d89cc92421c91d4811c005029fe924218004c629b1fb1e, 0xdb8494bc83901a129131c20de9243bc91122092730a90560000c81104e98c5300107e6e24798433a1243b800022018251c20320ac138103ec0bb6e125072034bc81d91c5a4ec8f528d2448d95e2ab1c8378000320ac13806, 0x14c98d2aa0400a29669c1e0f211c0002700c0640801d02265c4885604846cec0665873981c979d980ba3ac1d248904d8c203260e40001100c2440e82423619a7305608f238e12499220e40002700c0640801d0227d81582e, 0xb121fd1881100d39961a5502007401e5e70a500bf41c0f21bcffedc485164175943b0448048349a6850d504b0880108e2803035dc4fa0812a5b4e428d0080020e84a22066c378003b50776609991db0b5224924e12800006, 0x3a0101709104846c332c33e47680200000c98c532550fe7696182e0000ac138060320400ed8961498c530010732552a87f058b0d188470085a4ecc562364481a174b280bddaba2162010000270560e42380114c98e4a819, 0x14c004589361842189f3988e48082e68c040a18796ab3e281c3857669d4869101563a45a148150000640800604e2980e82b0080dc2681c04824802000056064030274c62980222001a954f9091a1c0100002b04e0180c810, 0x560000300434035c138a64c70680885e06e13752819b1200f2f385d1a2a8bf2af02a1313b2e5b175d8c09230dc5dc8492f4e347d3bc4a0480ac006943ae09000019b120b00880600935401e5e70ba34551402fcabcc6027, 0x3080d0000110bc0dc26ea50320400f006009354d00d7b12c2813a6314c004f921b29306830c5d1ea1e49e95550c49c1f8d53fe1d667a8227c9092c82e000018021a00320400f0b206e0458502714c5247a82ba0e1c53b184, 0x86800c81003c2c82f0379ab62401e5e70ac2813a630025a4ec8340588c41cd9405eed5e60b126c21823b988e41c14302e001979c2e8d06a2882ad2108e0000885e06e1375281e6145d12146711bb641c80014d41c38a76, 0x14c00415ac39cc0b83b0154ecb96c5d763029dc371772124bc1ca7104947c0a800c870241c800033624160110bc0dc26ea500c0126a803cbce15850274c60063904c50c2c443015730e903804702a000088060573996182e, 0x22018024d534006408589007979c2e8d2fcc281b85e03c2c80a9e33ed1c826282282555430b110c4f81639833aa8b568705ca256ea1b0a44c740a80000c010d00190200785905e06e35ec4803cbce17468aa2fcabc08827, 0x46b1544313e33a80b4602012a3cb55a07060201a7024000064fb0033c60440302714c98c021a002b27a7300192a35d21cd50216272f385d1a2a8bf2af256a5ccd93c0b47ee2a97010c4fa47a02d180807ceab40ed3812000, 0x4c60564a80600835cd024303362401e5e70ba345517e55e2189f202d18080796ab3e281ebb34e31c2004a8300560000880604e299318043400564f4e60032546ba439aa06408589007979c2e8d1545f9579f604854cec19b, 0x4e299318043400564f4e603362400c9505835d21cd502000f2f385d1a2a8a017e55e54cec19b46b1553b2e50c0256c5d76d380c08e1812461b84f931212210358e51f2642175d60a20b9e8839001a3c3982e000004138a6, 0x9cc0901583909733ccc99b2791542d0150000e41200104e2993181592a018020d734090c0cd89007979c2e8d154500bf2af4ecb944ad8baec0c0c09230dc424422711f347e90b0f08e4742580071057c2380005609008806, 0x9c530014c605448c9203362403004340c28a4a31058558cb803cbce17468aa2fcabc921f64eced97286006562ebb69c2386043709f262424358e5b4c64019824000044030049aa6806b81902009d318a602a90e4f079, 0x82e1682580000491f621f21a69d074c1450e0e400079022018021a061409c0a891293398530014c72480c8100ac558cbcd5b1200f2f385d1a2a8bf2afd4b1ca6795510c4f847a02d18080d58f2d5681e8134e1aa2026502b, 0xac46c488054441ecc8c5e9aa19a2c9f207200001163026fd52b00648f3981c94b2af217652bb57b2b40980000458c098069cc91dfaa56273ae01c84b8283b768485d94a14a72bb5a80e4000021b02e36390e21fb6c76bfd, 0x122526732c3033624530019240b0080562ac65e6a82b2a646cec0130873346a979d982c44313e02ee8c280fbd7a220f819127b1780b80000c046731f2236244db00544404c080563b012a6a8432f3b301cc042ba04c001d8, 0x58c2801e5e70a05cf18a27a2018020d734090c089499ccb0c080569aba34bf11b3b004c218d5057a2c14086d0d148421aa1f204c0065e70ba345514033a80972895cce4741982b000018020d734009d31a430f204585015, 0x2a65cab0240060dc0f6a58e423caa80300004403004340c281381512252673019b1229800a639240b0080562ac65e6a803cbce140b9e3144f4409ea58e514caa88611e0acd58d5a0400c00019b1209c530014c605448c92, 0xd989060dc04586090006ba9cc0ee0d82b0009247dcffd9906e104e60480002b01502e9247dc20d99b646fcc902a0002b19792249c6aebd99605c0015632e5075d45d02a000c89ab24b16c09800022018024d534006408027, 0x71f4fa7040c010fcbeca01071408040009c34fea0994010000274c629803011032040020d734135401a2036c8840e1cb0260924f2c39cc2d0cdc1f2709047d8d5077246026dc006000098910ac054ec02405610c93979, 0x2ec541318010d23708a41f0bc011feca9162350260390000ac138032a098c5348d3ea8180241c1b80cc0001904e00ca826314c8800e0c8dc8371f603f9900ac00027006541318a63b26d807c8d3ea3700201900002802004, 0x28a46c6a1fb0a20001b84d0bda942580004e00ca826314c0e40e0c80d24520f83900000c139762a098c530010723202685e0962c4284629528d01fcdf072000588d40981400000304e5d93180184290452bfd09600001827, 0x9901800000304e98d102048570a88885c00058c1c95b03209c53263006540d50c8dc89546e3ec07f3a2641c040814400033056064138032a098c530f507212c186e407e5c0288c807200025827006540008691b8fb08a4c8, 0x36156c702f5f61b9da8c20e61d43bd9803200347ab10ee00347ab50ea00248d020de1cc0001a35c1bc000254b41b80008611213026000d1ee216906b001b11da1b20cc0002685e06fafc0f027006541318dc7d82bc0205c, 0x90f059580dc49e0101c8000320e4090330000cc1581904e299318032a06a8009631c16241c9422b61441b84d0bc07b5fa970c0198d91f222519c6b99c3fe1721508540d2a6641840a0a643e159b010e6f402c4621add204c]
private def sub_c_0_7 : List Nat := [0x1b801000027006541318a60020ac0ca7a0660e46403092a954348dc7d8ac1239a298c064000194f41342f037d7e0ac138032a098c5300107291e459b2560372548040720002f03709bb400ca7ad7e0ac138032a098c53001, 0x4e299318032a06a8198dc01e198d931e341afe2b11b0660000c89104e00ca826314c1215848b9f868019800032244cb827006541318a60027c923c9290e6d9580ed10a0e815800032244138032a098c5301c91a8180241c, 0x46844a2ecd508c00019a7a0562c46a12d0720013d02b0240100c8912ac65c138a64c600ca81aa003234182068381a46e3ec22814ca28b11a86d2290330000644895632e09d318a60020ac19837039afc2302b000064ab197, 0x14c007764162a63d05291f059afe3945d88ae925b924d7a8c55cbb67340cad005509814016000d1553c28000c6e274260004f40ac09033396880018272ec0100c8912ac65ca826314c004244fe40c0e7761530d247c15445, 0x6415856008244138032a098c008300912b11029907e3567f82c0000100c95632e09c019500029e8158122ec0ccdb1cb0582c41cc623708d26e02b00000d3d02b02411b5c8dc06672c13976b120100c8912ac65ca8263, 0xac00c138e0008244cb8a64c6540d500191a880db4fe1b8a667fc5b1abb30ce02c8482941815b2546d41800004e98c019500322445348d4413f86e0040020b2121530566d8d5013397ae40a8300000b0159631623509682c, 0x544400ac37469b0a311270d13988febf8360e40002b36c09c53263006540d52200260b0700040320046e29984916ca99103380ccad9cbd720541c8000600fd0300304e0ac7000403265c532632a06a8951b50660000c82b, 0x20001580307256c023ec2220cc0200007256c1603040c00c1382b1c00100c95614c98ca81aa0030903311023f010020000720acdb02714c98c019503548800982c0608180c8562c60104895632e004bb1cb493bb0a9869, 0x9903501fcac0560010200540d320138000060120ac2532e55848ea58280f08da069900640000108a0100000107a00c0000104e299318032a06a80c9972ac244159630ac0c1030049250706e3ec22214e0e83302656c341b4, 0x14c5c83d9ab24a0ce54cff1aa0e47584539c1383a87708c0cc00643816118000eb0ba6f8d21cd08a00275d4496e0b01868b072000020274280fe024749583ae75cb70580c345833000068d0830000068c302c00001058ccd, 0x44940c6a0330000100195b229a9c6e16317c0641b84d0960e60b8190000100195b17c453538dc0d262cb181906646c1c9970ae3525496b032000020b199533c1f8d49520e4000010060106e6a704e58ec496105676404c92, 0x37a0ccec83c0660000200334e0a9319853b6120cbc1592c893718d4a0e1200000400656cb18691b9a9c8a0194c64a4ed98584a0cc8d84832f259126e31a941c0c800d47328b80480000100198504e58cde9d90f6158b9496, 0x92c892838d482b05052850000010018911eb258288003b64a4d391b0a05a4ec9650a0000020032a61208d963098158b949644940c6a050001076472060980000200382b09448a418281200000300876c949a74c658c2411b, 0xfe7396b9a4b7494c4007f0002d82908000062c272d64a642edd18c16e1fc00608c138283f000c0b81b03868001807018600000292885d0000292605c0017eefe855000010019634c669c949db30a0cc210500a21302b172, 0x4b1d893165862c0d216256e34ccf2e046cec2ce0863ac214eb110000020032b76245887f90a0fcb5ace32e21c000048430905288600000401804924298c298b2c256e4b1972ad1a62e15384901c3fc853702000018b, 0x200c0215b0a1248b90a617c064b1d890aa1702e8600d01fb0418b2c261440193d48218442431b382c0a03573a0b62320400a2962d4072862200002505a0b40000100658c58d89316584ad8878b03484419701215e66888, 0x14a02c000040072485318b48622816b9d06a0506c87a92c65cab4690581f80580b0007ccc39620fc00002003316602dc87e0f4b9e4d87a000068e207e0001fb0460b0280500044640801452d0f80e0c0a1e8b8cc0b045000, 0x3224942e163b1262cb09da1a51a4ab2840d454c2e00032e6643505c00000c0215b2c76250200540c10e428421d61fe7405500007825c1d8409040a00000200c0249214c58ec495b0aa1702e8600d062cb080b0bc07a03c1d, 0x17d624c59618bc6e82e8d40fe15d21c750580c34585d00000c022ce2d63542e5025941740020590f370fc85c00000c0215b0a02f80c963b1324853172110a675c80b0282182ac1d0b821c3f99390a6e0058000020100195b, 0x1a51d8340008063bc8f24b0c10a83401c0d00024ac2adc672e4b06800059494a208561800000100800e4a97214c58c430b12b62fac498b2c2174bc96fa049256505c1a81fd424072a61740000100800e4a9722c62185895b, 0x6e12c3d6b9a104903f0d484305d2080b00000c024882d61716507e00000c0204d06e6145315082c0e43d000002010018913b25a4ad85017c064b1d893165842888692a168c9ea414d1982e9d85334222d0d440921834170, 0x1aa5427fc5a53222c00001006010b1d89316584adc9632e15a102411f7222489790850103f8eb10a22800004006070e585136c88110965027bb0a98a50d30dc536e38b525b5c815110000020032b658c0c85017c02c48868, 0x8a7396b07509c118058003161fe1682c061a2c1800000258c58d893165846a4cd1b82343fc6611e540468008cc214700eb80823c000012c7624b088d8063804680004a234468008091187708d00000c020512cbbb4dc05c, 0x2b658ec4a2036c8840e1cb11116e648e02de6e01808a000004c59618cd01c3f830000004020032c7624c59612b602d101b6442070e58132ca144440b1115b8e4a9970ac22c6a08d99a818528dc5333fcbc8428ea0c0428eb, 0x1be228ad85a327a901d8958bc9276e09891c7644c0002c76247016f0602600019124b1784a8000060103f08d327a90ed83b492b282e08f00000c02051371214468000060101b84d0bc12f518be9101f92489190a1f800004, 0x9a1421110910602641800000258c6a589316584ad8511322703fc0380e8100296f8b62700000100800cad8512c7624c59618cc025114692ac5c0b7c962cc507719a78bd40caf09c000010018a64c72484c800220447666d9, 0x788126489800000c021694290501e20499223c00001220447666d91be228b1d89316584ad8b111e0c0b4a142862660387f1d71a4e5009060000020032c62c488111d99b646f88a2b76246a0981380dc2685e99fa8f5c8be, 0x924245648370fc35268507d720ec0000300856c05910223b336c8df1140c06508f07681924898843330b295e016000010981300035a189828260000040063286fed9d984404c1d91223d664c3a2bc3ec1d83b00000c02414, 0x1001963440070e581392a147768151a9ae45d815000010019f90746711a016d42fb0b183b4408840e1cb92a144ab08f53316cbccc95849244780000800c5d8d490e54203c741a423c000040067e41d0b14681d350bec, 0x2a6294880ab1388800e01392a5584885623fafe231f45863820209c000010019539242464aa970bdafc4e00000201001963b1256cc5961016fb3508163f21d11a03a16223ca98f414a2ac0ac921232543f0d49a141f5c80b, 0x143248b4891592178514485867c836c671c02700005e1af8fc130a20000100189c3381d0fc816d42fb110221039254ab09d3b116cef0e02f30b41b0d7c7f31c50800d7f0b46be3f28c6601f89d000010018743f205b50bec, 0x3ff06e102c34830105380014c0f7309adcf39b9c2e5e1cccfb313835aae0b3668c6e081da6ea22a174ec497f0f121c1e8000381342f037d7fa8c5142a40c078531720da0da0dcb5d9828400004006fb3508163f21d0ce09c, 0xb356810f0cc1602d16faa532c4be4c84e1680000c4bf168000570b06cc2c0000254a42cc0006b9221cc570b0d16d9b43073000068f40b0001a50f48ae000e234a94c1580000200309a0dc2f6a303c0705f04b14e29c006d9, 0x200c021630162700e04d06e17b5187a533afc5142a40c0150201e82d12058ac30da5407003d49e1722de8d281b64ff8a7168114e707509c1dc230b400000401804159600acde86517a43587cb4239ca14920e61b8598c7, 0x2c4e0b44f02d85c1702865bd350658cc40402c5840635c3280016c9e04e03616e024dd1ca4280fe3326a170000020034f0272349bb3f02dc0000400629931c9516c000020030160dc2681c0bda8c50c921685a45a000, 0x32e5584885617e194000bf06e0700f0a2d7e2664e86d17e0005f8a64c65407009901e6a83322013a7623ab861af0b45f8001380d85a2c344c2e46be3f178354214eb17e002464fd3562f00008e85ba8c5c80080f1a71f8b4, 0x15e444600b72d2764488601828998f1a0d7f1588d86000106e0c81e1820004e6a71b809c57911db85c89540444d22c3006000000c026a72222bc4e0dc04e302230560ec0305b8b7000b0c368a64c6380d540418000005865, 0xd1a304a1159b017a1945e90de30859da016e00012a6818400002003a11258378b00506b43780000800c5f28418200330e60cf21606010b0b00034797f180000cb84d16c9e0dd00943f19b6e2c344c3045b800139a9c6e027, 0x5582f083106000418b61060000589c0ca373538af04e2dcab1700bc50cb7a6a16c80c328000080040180b138197538dc04e2bc889630c065c2680982a9e05b1e537a8805b9694283ce42c58158350d01a2a0f0ac94858, 0x47e20c0068a10620c0001a10620c0037f6da800c94911060031f1640ca000058652a66645286922020c8febfd470a9101b644204c5b8910ad118fa2c31c10100580000800c3488323e664a9ebf14ba8e1501c1e9b90c50b7, 0xb41bb62e14ad7311a658ca1a83b297c8c0866b14e043000010018010d29e88f9992a7afc52ea3854071109b61e807c5315082d06a43dd30cd2dc1e9f2b1204b468410ca72e732b925519c7608303616f270f01e49f062e8c, 0x57430c0006914a3d06185e286a0e01bb452a30c0006914a664a9ebfd4647f52c2a0392564b6e3186000008040061a4529991e854c05a7a03e5584891fd7fa8e1522044207041c032c0b0f6c58902506a5b961397b8cfcaca, 0xd72352840c5000ae524aca9683140000100800c532632a02da43dd306e1340e01217c0ec628dc2280e61d0390000100181c17c0de0b07a1a9ae6840c500002c218c3086000618b61061786180000800c00a7a18604b72960, 0xaf2146a0c9000b0d13419190000008030089e20aee52965804dc8607e5c102c078ccfb06280000200c1ca7a09a178060c52c101c5a1073f20e80600000800c268370bda8d3d6bf0720300e01217c12c1d8c51a31724443a, 0x49894466afb4b633867de3bb2b8d945d801c00192b0dbb15ced43005b365867800ab95c8ac0ce0017a2f5327bb033592d69bc6b8c66800c01762ed30b19a003454f2194000018044f10562c4693440267346637a5a510a14, 0xc9d99cc468c43026811000d009151789a7da2680069364b987313850458d9b824648034011000cc17d730894450fd868000b4d6a187af14e76b467800ac56b71a2f1c638cb198cd001552b2a7a01c739241cc29b7f310e23, 0xb16b7972da1c5904af1adf61b6541115860758eccad7b4e3359132153a038005a1c58b7ecab25824b96a959619ac89908220440034138864b65972d52b438b16fd95b9368d78daf5af69867af6b7808b468411022eb4705b, 0xb79387927c09c328f800e01c000e701f01c786f21445bcc1989589b4a534ae5dabb155194300bd36597680e00007ce700ebc8512f12de080c4984d89b4a534ae5dabb15517db0019d6596d80e00007ce7311acb55007589, 0x8cc7660abba0c619de8bcc0444bc200ae11914420000c870182000000800f45e860501482719492f24c4602200000c0200b4f410c1c80c18b054090dc7d9a9c578c81925c243058083a353c1438cc0262c1a29cc4e11619b, 0x15e3206497090c160a01624f050e330098b068a731383b66d47b8411a8a100fd890ca09e020ec3b272c2d0ac9aa6808a19bd160a0b41094e343420035b400b5d384f2a866a4704f001179dd84f09e00001804d17a18140c8, 0x22809c64458192680d14d52e050e73486271198560d40b076ce59d901215f468412803dcda96201c0a0b404f2129c68250d2101001ada005ae6dd38224a642cd250601c0000080400602d3d04307203062c15024371f66a7, 0x36c016018d7da3162629a7236938b34fa3840b5dd054776550cd07b96a3b02780000200c0f8654f48510303f8cd00cec9b601235f68c5898b3acd391b49ca70200000080040180b4f410c1c80c18a0493c4151b8fb3538af, 0x7203062c151a8b24095894f007cb084009e5c2038b406c35c049e28b08808d9a718213c0000400200c62d892c30546a2c94f013c04c6628701c1b0d73c4af02bee309e00001804002316c49615921953c4158d250e331d9, 0x1300c6bed18b13155e4eb34e46d27035a08ab1d53a91200893628f04400164a780a8764db0091e71a42a0000060d93c05458668a622200ae3cc7a8540000d964a7880f1986ba213c51608d9a71821500000300800745a7a, 0x181a301034e40e0880000300802d3d04307203062c151a803964d894f013ed002207e101350220000040200309e9e81c80c18b0542c1402c45a0141094e3a2f430411a82b16481fb12194092780a85c0a1a6a8cc764db005, 0x3b672ce123040a0da0f24390a348b493b8cc586d0035740ea4179a5cd8e143804011362d6ede4624b7ab300e0019b1c284114816f2727c080000018040169e8218390183160a858d1a104a016204416f271051e59793e0ea, 0x8d2b0d136d891218c000010089eb1fb1e26e7c8110a64c65404cc1aba68800e0dc7d8048159cbdd8088001f263d8fc4705906c2e47881c0440000180400210c05a7a03e0e4064154f0316c481201cb241122490d258b5970, 0x118540480b458689a44a200393105c8d70ce0000087b0ce52f5083b4408840e4c413a35c470900013a3509f94666a833467118001f66a710a1ec0000300921510221038596624f61ae6813a42d249a9c2e0670006d80b099, 0x1b8fb353cc88d214c298000c61ec482631328800e4c41ae6821689000018c484691200004895632e9e833ed8118371f66a78d332029867001b441b0a64c65404c9aa440070a342d340230000014f407c3394bb120483287b, 0x120002018d78ad15c8d88c0009eb6c6d10c700c470590ce000008044f5b476c01f14c98ca8099ba68800e589025158329cb3404aa33eec85a2f46e02b0c60000080e122558cb8430169e831867b40952b09613060484808c, 0xb12195132c307e27c1468b1aea7ccc11b2cb0925b8908b42684e83573e1b2e8de2536a4ab103500001001812b13248e59b81a8a2c4e8008b743ccd09a000004018b10249240fd890ca0fd0a68b3f28d119d0e9c116c6a28b, 0x1a2c2983f40c850070912ac65c2180b4f419c3d83514c98ca80990cc8800e1e296e6801a800002038cb80b08655848e8b0a6851030670f69e84616044d624b0da006bb985c81c06a0000080403e9e90a2060ce1ec46160, 0x2c44147965e40e3a86034e07a000020010065a01410970a500b127113eab74580e122558cb80b4f407c2983f06a6d80b03c1331a4b02c344db62c48121623c4b0a221af681671981583508dd044cc422e8de4624b7aaa835, 0x4f5624091cbdd814f5383617235e6245607e584e30530006d8299f98d22176c053000010019b6442880b281c90e3505d8dc06c2e4331e21ae14c0000300800420020d182993195013374e4381c02472f7603dd1a5002de4e, 0x38c0fc2980000201001ee5296582428678d28184dbec80619c00002daa19c0000101610c0709132e5581103507a9e9101b6442070299608d3159f60d717214c000040026d910a202ca0700584301c244cb9560440d41e840, 0xd7f1a41b91b0f20da039e21ba6d802a220202a673496094158070000169e82180e32e5584882206a0f429a26341afe3491b11c05b689e20160000080b086038489972ac0881a83d0809e829867b120481dc69587b60b0c89, 0x92c7602d6a43961a8be895db235e158058cc1e61683507b3481a800d287741e800d2863c1a80000800c0880644c680e100e2ac5c02f143a8725a0ac86510042730d42de28c54b8682237c9500e0000100181100c708d0226, 0x2361280000ada6128000040020381a81100d1a43c83680e35e2b91b3c46d802a2207a040549d89cc128ffedc8b210c0000a15a0f40000100800c088062ac5c02f14333750e0ac864d5a98080b11583502c4e62df5dd42041, 0xaed752330280937550f0724288210517e4c44bcd484a0000100181182a83008006586898d126701a10c000010220180703508658161ed80201286bcd54963c51022103872c121a201c0000800604c03644a6707e158cc04a, 0x940000200301c65c26843023055060103740240300d09539829c852d61280000100800c08a0c0202b06a272509350ec0530000100180101c134cb81182a83006843020024030a94cf1d8e108d158162bb98e0be6743162d, 0xd4b2582980000200c7a1532963902500000800c0880e32e13404c15418040dd04309450cb7c6701c0000200301c65c268430230550601037466c0480609435e6a9a280f3983cc968cc168e5a1490a351420573b13262f179, 0x2017c880535865582b11f88c03800003008038529992a6019850100a65588febf8d21e601a21429050e4c8518c16345e8c041a34a005bc9c588828f2cbc81c750c069c17c00004006664a981100ca254629052e2c8a181e, 0x27f1d6020da00400005002004000010e80040000500e01c0000115701c000008040060440300e0ec265101b6442070e580d296580dc4f68ac9d00680002272c0e22136c8800301001a35cd04d50480340001100c0385284a, 0x2d0126eada10e429084aad70a828552712804be821df6067fa88d0637c17c0000400672c0e2203713d80500000200c0200b00c034f963f022c28b1983dca52cb003ddc40382501fdae880e580284bb146127448311687119, 0x4c404c000040060400300dc7e4dd8f011440070e585f9aa09144a780be0000e220020018069f263c17d34ed89f48181fa6a0ac08c5e6cc0be00000803440018069f263c045851f60142b2bb98e33a18b16d76ba9a2c1409f, 0xaee6383c862c5b5daea5d543c60813a0a25e658efa62004000018040020400300d3e58fc9bb1e61417c4cc181e2811030a5db004e42c9d1587ff6e056aee6390fa7814018b16d76ba817aeaa1e30501c3cc5c4144bccb1df, 0xe5a1884a0a2fc9c550d098a21b024800d1fa09c4694d27979c2e8d33cabd62310d0c79cc436641077cebcbc0d80000100b022070e58510be0000180400202c0330a01b8fd8f1f200404d10a142862660c0f190a29456036, 0xc305c5881e0bc1371f9f21402b06a57731d41e67d08ba82983ccd53040daa418d0d80000200100602c08802122040298064f012c7aa1b0c305f1f9f2140c28fb50832a2b02c57731c674209400c5753458282d0124b15d5, 0x3b25a4030372367e05b45a8ac0d43c8d780e1b00000300802c0109102014c088f500d8fcf921b4f02802685e03c12c2486c0e3220c29555721e62e98d80f3549a8490000100080309202c08802122040298064f012c7aa1b, 0xd8234530b60680744904d03a000058100921b0010910a60440303511a2426a88d0000100180b004244080530223d4ec96900d420468d74ecb96c591c2dd198c28c81200000580212214c030268ec10c4680001600848853, 0x68074000020160440331e3407082885e04c0d000003016008488100a60447a9d92d20182481d3ec15c1a0373f02da2b46606a35c3cc0703a00002003016044010f5122019425080bc09a6a83400000c2480b02000848806, 0x1b92b20195006800000df92c1b958f1a0016074cb956d7e0d08d9b68ac1240000b03a244ab197bf22643383400058efc8c30720306281d0000040194b3860344880b0000040180b0220084881d296770010000be02c0801d, 0xc7e7c81e80e44072f7100a84a9d120a69a1e08c8c83485a98c050008071d06d034000006fc960dca58c0e9972ac2441a63f04429434883806074000010060100e891bf2580a5ee5068880db01c2cb1586ba74db62ed0303f, 0x200c05011122018080534f012c7aa1b0c305c0f01c63d8fcf90a014c98cfd4480622b06a57731c15e838620898b6bb19d916878142b94103113120601600001003002012fc963dca52cb001f092074089c301612848a60, 0x3e4c7b1f8101223d4298a04f01340e05e03c1840580e0f301c1b16731b1749acd50160000200300202801011096178268100a6019851853ec656840acaee638ce862ba9a2c145d50e5a1810a0a2fcefd508978a203800004, 0x1ea764b48068ccb0d130c81400d40e01e04c03a6aebd3d603800003008004050066158fd8f1373e402c09a2142850c4cc181e3215020a506c2b03cd7731c18b16d76ba97550f18237a828979963be9880580001401808a1b, 0x1c35c5105108670a2b03523615e3b1f601c0000580d2d201807079026898d0403510038000030140383c810016034488530223d40330a06b01d618c8141120130e29aba2e84276238b96c58130000280800b01a24429811, 0x200000300b14c541319aa14a20c880e0808038000062a098c532c344db624580d0005582f0b60160000080a00601808810016034488f501c2d8388370bc098564d54ed420030000060280800b01a244298111ea764b4806, 0xcc59b9c2864129a431b19ecd8dc0718e6d189190ba28652fa4410210018b2d0aed03abb1945b3bbcb7c0e800dbb77d832dead80740062cb43666d7da55e36d2d72df643656b12f6026000229ce09c1dc3a84602200005589, 0x2e60681a034000060f62f038b2e01a0000347500d000d05a0011ae5d17a334705b48a86113e677d224c18800d05a4f162e5cc59b9c2b37c6c6793fa8ecd8dc15768c48c85d13cce046001c4682d27a03162e53db98730679, 0xd04e21792e5aa4b7a095a15ae5cedb59a03b5a5882c419a9cd90b0f0436f011e8d08220418e86c94ca99787d2c40d01f1d66cc0d5aa18867480b381d32ee4c5168cb464c799a818052060000189da060006436fc0d400388, 0xbbf69ad3afc494c1d8b595b840840e800634c8aefdad5f6b9ecd818000b96a92deb4204d8d322bbf8b6d6afb5ce08578d9c02600172d525bd68409ad7030076b4b1019e04c0062cb42bb6efaec6516ceef2df03a00347e80, 0x2600347818030001589beb5e06000554acb8b1729ce5bc04cac304ad2c02efb27603776e12df0260016f5a15cb54809d960300756ba29b336bd73ddf0438b6cab130260017b2feac57758982100165972d52b4366d7daf2, 0x85a371f60600f609c318130000040300a02000c020024c6298a84871586a83b03916c7644e0e009a0700f46710a1836c9ff14f1220b07a2841f0acd800b0a66f468d6517a4088730dc2ceca58e198c6b6f81303126ab301a, 0x18532632a06a80580d02647c6b8af01e42a2b45723602c00006016298a8263354038099a05100601c99712315c4c91b36d1580980000c298a826335438202111db203e33818000018531504c66a809997122264db01c, 0x36c2bf688d703e19527291539a2c1404fd0cab0099ce34894c42052a0a88c0c0000140400100300807c2c68d09cb752992fbc8690a3b0693004c00004006028030afda235c0580f3c44ed100ab9251984889c5740481d80d, 0x1a000018040140185780b01a7e40c169442850a1c858d247ccb84d8482e06a0120a80340000601635c069f98b02bf68c66514026349562e01795d4c536a0612816f0300000200a002008080060067641e4860b1a348d8d4, 0x587b446b81f024434ed85103065cab0324c11708fbbf2370967d50f370a44560d40b00a0b40412807dc8482e2c49c6822662116f40d00000800c0300a15e35d4193582b2581f9704481506a0180000186b80b01ba84d3c58, 0x4fd25f3802300009536823000019132c315fb446b8a203a19a5b9721aa2f01080000c01001842178158b949503a0000300d44cb0f688d7017a84d3cc60341085e1ff0ac5ca63d123b0068000060080080080a007a84d3985, 0x3b31688dcd60460a62f4e94f2226c5addbc8b79832b4acc0bc0000202007d1568bd1806d3ca3f9fbb7c14829001a3d640290000040500202000c021d92d207c3294a07163817bbd335a2f4601b2388fce758b046c14be62c, 0x62efc8d8b19a73ea87a2207ea45670280b00b8fbedfbc8b798356605e000a86a77f90903c0310000040200300c0280800201a35f68ac344c0680598598c0740916703e194b08af92aa0c9a99b0300fcb86a439615244969, 0x1a89961ed11ae02ccb9561220c9303bf0620fccc4eb05c0d00000202007c8dd0f5220a04f82edbf7894929bac40b8004fa9128801880000c02808002034035132c3da235c0598598c0740f81205e65cab0910649822e11f, 0x240fc7a14607688011800002018050100040bc0d00d2c2899618afda235c0581f024194b3eb9068a0c9a80c83c0fcb819b030150189cb2d276411cb428c46f528298bd3a53c889b16b76f22de60cad2b30180000080f82f, 0x32e060cc01a0000080c0180000940c0180018f89d0180018fc0680d0000180100b1afb445780d5868980d02103e060fc87491608c9acc52ac244192602a646dd050e05c0340000a00c2bc0681a042060fc8d7da20589d8ab, 0x340001302904c000030c3052000030b704c000058232e00941482605c320108230000185c02e0000306402180e0a4000060180300020444046ccb891a5644a0c0250008108d80b0344d410c0380e50c1180000ca9810800, 0x12265c110560460a41100000c2fc1480000c1801180000c08811000016068cb891030084cc457a564481fed80620680000611c0840001a042b0d13135db092c1fcc40340001300b04301ca1c035100840011b0463d00d026, 0x4d0642683101808c1a448034000030a1068000011220620000d31e3e465c4881804454c148f414a0ba0d41814c07110c5c807b60da81d0240bcb3a1b8ba07400006d720bc0000a02404800006d460b8000060d20a400018, 0x2251140d0000340f40c0250700481d82204a0000500602da85f603b4420722b42d44c0ec0003806a0e41303c0180f4000030092541e00000da841c80000c2701c00000c1d01b00000c7e41a80000cfb00e8000347c98f01d, 0x4c01140000300840c2200000800e440430000196503e00001b7183b00002c0c19701a2441082505c068d003502d0681b2c34422314503800000c0249206c0000301602c0000305904a0000d01d06a0d81e891030094a98a5, 0x88c084001970300344882105c0940d1a0587b607881c85a29510a2083492e6a83bd4a59c1f0240871740f84408a11a230eca5f2328104a09e090000400060414e04f000100200000926b025000d161240000a1a811800002, 0x19212800006d4e114000061b81100000a16210c000030090541c0000420980580d0346801c0a034409406448068094000060da0e00000b01a068d01971220601082e04a0e234c5c587b61258851e2072168a504804888056, 0x37c2042c0597a41c023800d050282c800d287a82c00000200ca01620822b079253216820d250a16a11d38d0908e0002b896cc215c0063715015c00003a0e1500000a0f814c0000a2b21480000ab001440000a0b013c0000a, 0x3615c141094109c42005861c02400003a121600069397c100000400500a0000402d015c0068c04006d2222f45d3453981b0001240d81b0000282384700000c008042842b0acde8b00ca2f485782a352c484709c300e7343, 0x50000a196f04a09400006406094000030092180d8000420f41300b01a0681284d0126881c0c808701e3304408a852644dc0953a08d98408c13ca10510a414c2a68d280106f45a108e5899406bbd21bc610b318f6ac580fc, 0x244402b44600a000029f201a068131a209a0c4060230691200480001a068d000b0420981e8092e00c4a1a6a0360e2331b600b00c1281f13c0a0e704e0263c80280003e69014253bc844c20028000040016df080000082de, 0x180183a01600004801002000008102c200400005316024000050100200000a0100200000500e01c0000a00e01c0000d00a0140001a340014f900932e2440c0222a60a47a0a505d06a0c0a606a07110c5c807b625b824, 0xdda068000020640080000500e0202204503a048098154406d80b01902a0000502b0320000308802c0000301902a00003033026000031110240000080800e0e41a8160160301b1531e88840680d0000180a80d0000184780c, 0x2a006c00006d44068000080020240c09132e54c7a0a501c0bb52c03156069108350370aa3484f059a34a0041d180800f8212c481f2f0f2d56089a700e000028600220001242d8210001272701f00000c0241403600003004, 0x881140e82902409dce44605a00800008012014038010ac0080c09101d01c0639c0342980d89903e0581680f0408802182108d11666a060454ba7f81101800003299044000030300420000180490e080000061c007c00006, 0x20140400705e088048150041580c1970360301f469a040ec0701201e881109cb0860680e80f0000184581d0000403f81a00001001c16024000030030082f80700000c1080600000c69c0480000e004048560040604880c]
private def sub_c_0_8 : List Nat := [0x8d2040051930140000500610e028000101000400001505403d101b60320480000484803c000070100540100901e0484301601200002801030244cb8430243ac0d46910a264db01200137c0903f0240000200300c17009000, 0x900400100000c76c0800000c2280500000201c028080041580c09132e0280d80c8b91a48d9d89fe0fd0a2068b4041110430340480100000cb380900000800c4c01000001c008050100540101812265c1501301e0484c80e, 0x9a0c41b82e03803825809014904068090000121080d0000188a00a0000140380832e2440c05601a0081b81c03c12c1709901c6140a02f04205c048fb0040000180482e0240000700a0200a809005b336c8df2200840500f, 0x125480400002003ea4326168d58950200000306801e0000180492c00c000062e40380000902a034000090042d8050000100081b84d0620701700e01210c0504601a0bc2a4cf06a02400003a10034000060fc02800008, 0x1001c01a2036c88402003000018b2804000018280030000200500100e014068090040f01a80e0760840185a327a90e580f0210742620614a3540617900809c1106a0246ea038112873ac098010000182e8130000182a812, 0xa00806801012218008000080080180200000803910004000008020120e0010000080200080702c0140000106a02c0200000e0140083904200c00800]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8
private def subTree_s : CTree := (.leaf 11 11 2047 63 3843 94 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 746529 486176 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 746529 486176 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 746529 486176 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
