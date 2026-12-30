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
private def cube_s : List (Nat × Bool) := [(57, true), (29, false), (30, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, true), (58, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 486176) = true := by decide
private def sub_pt_0 : List Nat := [0x7614b0005e14b0003e14b0007604b, 0x23063000130630000b06300007063, 0x25063000150630000d06300043063, 0x49063000290630001906300045063, 0x70063000610630005106300031063, 0xc06528b1c07118b1c06518b1006518b, 0x1006538b1001738b1000f38b1c07128b, 0x1401748b1400f48b1805938b1800f38b, 0x3d4710002d47101406548b1404b48b, 0x496710005d47100059471000494710, 0x5d67100059671000556710004d6710, 0x558710004d87100049871000358710, 0x49a710003da710005d871000598710, 0x5da7100059a7100055a710004da710, 0x59c7100055c710004dc7100049c710, 0x55e710004de7100049e710005dc710, 0x5a471000560710005de7100059e710, 0x5a8710005e671000566710005e4710, 0x49681000494810005aa710005e8710, 0x4d88100049881000556810004d6810, 0x49c810004da8100049a81000558810, 0x4de8100049e8100055c810004dc810, 0x5e4810005a4810004a08100055e810, 0x5aa810005e8810005e681000566810, 0x5d491000594910003d4910002d4910, 0x59691000556910004d691000496910, 0x598910004d891000358910005d6910, 0x59a9100049a910003da910005d8910, 0x59c9100049c910003dc910005da910, 0x5de9100059e9100049e910005dc910, 0x5e4910005a4910005e0910005a0910, 0x5e8910005a8910005e691000566910, 0x5d6a1000596a1000496a10005aa910, 0x5e6a10005e4a10005a4a100049ea10, 0x5e0b10005a0b10004a0b10005aaa10, 0x5aab10005e6b10005e4b10005a4b10, 0x59ac100055ac10004dac100049ac10, 0x5a4c10005a0c10004a0c10005dac10, 0x49ed10005aac10005e6c10005e4c10, 0x5e4d10005a4d100059ed10004ded10, 0x4dee100049ee10005aad10005e6d10, 0x4a0e10005dee100059ee100051ee10, 0x5e4e10005a4e10005e0e10005a0e10, 0x5a4f10005aae10005e8e10005e6e10, 0x5a5010005aaf10005e6f10005e4f10, 0x5e931000569310005e7010005e5010, 0x4d461800454618002d4618005ab410, 0x516618004566180055461800514618, 0x45a61800598618004d861800458618, 0x4dc6180045c6180041c6180051a618, 0x4606180045e6180055c6180051c618, 0x568618005e66180056661800526618, 0x454818005aa618005e8618005a8618, 0x4568180055481800514818004d4818, 0x4588180059681800556818004d6818, 0x5988180055881800518818004d8818, 0x4dc8180045c8180045a818005d8818, 0x45e818005dc8180059c8180055c818, 0x5e6818005668180052681800460818, 0x5aa818005e8818005a881800568818, 0x5949180051491800454918002d4918, 0x5969180051691800456918005d4918, 0x518918004d891800458918005d6918, 0x51a9180045a918005d891800598918, 0x45c918003dc918005da9180059a918, 0x5dc9180059c9180055c9180051c918, 0x460918005de9180059e9180045e918, 0x5e69180056691800526918005a0918, 0x5aa918005e8918005a891800568918, 0x596a1800556a1800516a1800456a18, 0x59ea18004dea180045ea18005d6a18, 0x5a8a18005e6a1800566a18005dea18, 0x5e0b1800460b18005aaa18005e8a18, 0x5e8b18005a8b18005e6b1800566b18, 0x55ac180051ac180045ac18005aab18, 0x566c1800526c1800460c180059ac18, 0x5e8c18005a8c1800568c18005e6c18, 0x55ed18004ded180045ed18005aac18, 0x5e6d1800526d18005ded180059ed18, 0x45ee18005aad18005e8d18005a8d18, 0x460e18005dee180055ee18004dee18, 0x566e1800526e18005a0e1800560e18, 0x5aae18005e8e18005a8e1800568e18, 0x5aaf1800568f18005e6f1800526f18, 0x5ab418005e93180056931800569018, 0x554520004d452000454520003d4520, 0x556520004d652000456520005d4520, 0x55852000518520004d852000458520, 0x4dc5200045c5200041c5200045a520, 0x526520004605200045e5200055c520, 0x5a852000568520005e652000566520, 0x3d4720002d4720005aa520005e8520, 0x59472000554720004d472000454720, 0x5d672000556720004d672000456720, 0x59872000558720004d872000458720, 0x41c720003dc7200045a720005d8720, 0x59c7200055c720004dc7200045c720, 0x55e720004de7200045e720005dc720, 0x56672000526720004607200059e720, 0x5e8720005a872000568720005e6720, 0x454920003d4920002d4920005aa720, 0x456920005d49200059492000554920, 0x458920005d692000596920004d6920, 0x59a9200045a920005d892000598920, 0x59c9200045c920003dc920005da920, 0x4609200059e9200045e920005dc920, 0x5e69200056692000526920005a0920, 0x5aa920005e8920005a892000568920, 0x5d6a2000596a2000556a2000456a20, 0x5dea200059ea200055ea200045ea20, 0x5e8a20005a8a20005e6a2000566a20, 0x560b20004e0b2000460b20005aaa20, 0x45ac20005aab20005e6b2000566b20, 0x460c200059ac200055ac20004dac20, 0x566c20005e0c20005a0c20004e0c20, 0x5aac20005e8c20005a8c20005e6c20, 0x566d20005ded200059ed200045ed20, 0x5aad20005e8d20005a8d20005e6d20, 0x5dee200055ee20004dee200045ee20, 0x5a0e2000560e20004e0e2000460e20, 0x5aae20005a8e20005e6e2000566e20, 0x5ab020005a9020005aaf20005e6f20, 0x454628005ab420005e932000569320, 0x458628004966280045662800494628, 0x45c6280049a6280045a62800498628, 0x4606280049e6280045e6280049c628, 0x526628005e4628005a4628004a0628, 0x5a862800568628005e662800566628, 0x49482800454828005aa628005e8628, 0x498828004588280049682800456828, 0x49c8280045c8280049a8280045a828, 0x55e8280049e8280045e8280055c828, 0x5e4828005a4828004a082800460828, 0x568828005e68280056682800526828, 0x456a28005aa828005e8828005a8828, 0x4dea280049ea280045ea2800496a28, 0x4a0b2800460b28005e4a28005a4a28, 0x566b28005e4b28005a4b28005e0b28, 0x49ac280045ac28005aab2800568b28, 0x566c28005e4c28005a4c2800460c28, 0x5e4d28005a4d280049ed280045ed28, 0x4a0e2800460e280049ee280045ee28, 0x566e2800526e28005e4e28005a4e28, 0x5a5028005aaf28005a4f2800568e28, 0x454730005ab428005e932800569328, 0x416730005547300051473000494730, 0x458730004d67300049673000456730, 0x49a7300045a730005d873000498730, 0x45e7300049c7300045c7300059a730, 0x4a0730004607300055e7300049e730, 0x56673000526730005e4730005a4730, 0x5e8730005a873000568730005e6730, 0x45ea3000496a3000456a30005aa730, 0x5e4a30005a4a30004dea300049ea30, 0x5a4b30004a0b3000460b30005e6a30, 0x49ac300045ac30005e8b30005e4b30, 0x5e4c30005a4c30004a0c3000460c30, 0x49ed300045ed30005aac30005a8c30, 0x5e8d30005a8d30005e4d30005a4d30, 0x4a0e3000460e300049ee300045ee30, 0x5a8e30005e4e30005a4e3000520e30, 0x5a5030005e4f30005a4f30005e8e30, 0x5e93300056933000569030005e5030, 0x516a3800496a3800456a38005ab430, 0x45ea38005d6a3800596a3800556a38, 0x55ea380051ea38004dea380049ea38, 0x5e4a38005a4a38005dea380059ea38, 0x5aaa38005e8a38005a8a3800566a38, 0x520b38004e0b38004a0b3800460b38, 0x5e6b3800566b38005e4b38005a4b38, 0x45ac38005aab38005e8b3800568b38, 0x55ac380051ac38004dac380049ac38, 0x5a0c3800460c38005dac380059ac38, 0x566c3800526c38005e4c38005a4c38, 0x5e8c38005a8c3800568c38005e6c38, 0x4ded380049ed380045ed38005aac38, 0x5a4d38005ded380059ed380055ed38, 0x5e8d38005e6d3800566d3800526d38, 0x4dee380049ee380045ee38005aad38, 0x5dee380059ee380055ee380051ee38, 0x520e38004e0e38004a0e3800460e38, 0x526e38005e4e38005a4e3800560e38, 0x5e8e3800568e38005e6e3800566e38, 0x5e6f3800566f3800526f38005aae38, 0x5e93380056933800567038005aaf38, 0x516a4000496a4000456a40005ab438, 0x49ea400045ea4000596a4000556a40, 0x5a4a400055ea400051ea40004dea40, 0x460b40005aaa4000566a40005e4a40, 0x5a4b40005a0b40004e0b40004a0b40, 0x5e8b4000568b4000566b40005e4b40, 0x4dac400049ac400045ac40005aab40, 0x4a0c4000460c400059ac400055ac40, 0x5e4c40005a4c4000560c40004e0c40, 0x5a8c40005e6c4000566c4000526c40, 0x4ded400049ed400045ed40005aac40, 0x566d4000526d40005e4d40005a4d40, 0x45ee40005aad40005a8d40005e6d40, 0x4a0e4000460e400051ee400049ee40, 0x5a4e4000560e4000520e40004e0e40, 0x5e6e4000566e4000526e40005e4e40, 0x5a4f40005aae40005e8e4000568e40, 0x568f4000566f4000526f40005e4f40, 0x567040005e5040005a5040005a8f40, 0x5e934000569340005a904000569040, 0x556a4800496a4800456a48005ab440, 0x49ea480045ea48005d6a4800596a48, 0x5dea480059ea480051ea48004dea48, 0x5aaa48005a8a48005e6a48005a4a48, 0x5a4b48005e0b48005a0b4800460b48, 0x5e8b48005e6b4800566b48005e4b48, 0x4dac480049ac480045ac48005aab48, 0x5a0c4800460c48005dac480059ac48, 0x566c48005e4c48005a4c48005e0c48, 0x5aac48005e8c48005a8c48005e6c48, 0x5ded480059ed480049ed480045ed48, 0x5aad48005e8d48005a8d48005a4d48, 0x55ee48004dee480049ee480045ee48, 0x4a0e4800460e48005dee480059ee48, 0x5e6e48005e4e48005a4e48005a0e48, 0x5a8f48005aae48005e8e48005a8e48, 0x5a4b50005ab448005e9348005a9048, 0x568b50005e6b5000566b50005e4b50, 0x5a4f50005aab50005e8b50005a8b50, 0x5a8f50005e6f5000566f50005e4f50, 0x5ab45000569350005aaf50005e8f50, 0x5e705800527058005e5058005a5058, 0x5ab058005e9058005a905800569058, 0x5a4d60005ab458005e935800569358, 0x5e6d6000566d6000526d60005e4d60, 0x5aad60005e8d60005a8d6000568d60, 0x56706000527060005e5060005a5060, 0x5e9060005a906000569060005e7060, 0x5ab460005e936000569360005ab060, 0x566f6800526f68005e4f68005a4f68, 0x569368005aaf68005a8f68005e6f68, 0x5e4f70005a4f70005ab468005e9368, 0x568f70005e6f7000566f7000526f70, 0x5a5070005aaf70005e8f70005a8f70, 0x569070005e707000567070005e5070, 0x5e937000569370005e9070005a9070, 0x5ab478005e937800569378005ab470, 0xb106201005ab480005e938000569380, 0xa9462010a146201099462010b906201, 0xa188201099882010b9462010b146201, 0xb4c82010b9882010b1882010a988201, 0x9c883010bda22010bd622010b4e2201, 0x91ca3010bd883010ac883010a488301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xac8a3010a48a30109c8a3010b9ca301, 0x9c8e3010bd8a3010bd4a3010b4ca301, 0xbd4e3010b4ce3010ac8e3010a48e301, 0xa20c40109a0c4010920c4010bd8e301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0x9c904010bd4c4010b4cc4010ac8c401, 0xbd504010b4d04010ac904010a490401, 0xaa4e5010a24e50109a4e5010bd90401, 0xbd4e5010b4ce5010ba4e5010b24e501, 0xac925010a49250109c925010bd8e501, 0x9a506010bd925010bd525010b4d2501, 0xba506010b2506010aa506010a250601, 0x9c926010bd906010bd506010b4d0601, 0xbd526010b4d26010ac926010a492601, 0xa25070109a50701092507010bd92601, 0x9c907010ba507010b2507010aa50701, 0xbd507010b4d07010ac907010a490701, 0xac927010a49270109c927010bd90701, 0x9c928010bd927010bd527010b4d2701, 0xbd528010b4d28010ac928010a492801, 0x728831106a88311062883110bd92801, 0x72c831106ac8311062c831108288311, 0x734831107b083110730831107ac8311, 0x6a8a3110628a311083c831108348311, 0x6aca311062ca3110828a3110728a311, 0x7b0a3110730a31107aca311072ca311, 0x83ca3110a38a3110834a3110734a311, 0xab143110a31431109b1431107314311, 0xa39431109b943110ab543110a354311, 0xa35631109b563110a31631109b16311, 0xa3d63110a39631109b963110ab56311, 0x628c4110ac1a3110a41a3110b39a311, 0x62cc4110828c4110728c41106a8c411, 0x730c41107acc411072cc41106acc411, 0x83cc4110834c4110734c41107b0c411, 0x73544110a31441109b1441107314411, 0x9b944110bb544110a35441108354411, 0x73164110a4144110bb944110a394411, 0x73564110a31641109b1641107b16411, 0xa39641109b964110a35641109b56411, 0xabd84110a3d84110ab984110a398411, 0x73545110b314511073145110a39a411, 0xb3945110bb545110b35451108354511, 0xb31651107b16511073165110bb94511, 0xb3965110b356511073565110bb16511, 0xbb985110b3985110bbd65110b3d6511, 0xb41e5110bb9a5110b39a5110b3d8511, 0xab146110a314611073146110bc1e511, 0xa35461108354611073546110b314611, 0x9b946110bb546110b3546110ab54611, 0x73166110bb946110b3946110ab94611, 0x73566110b31661109b1661107b16611, 0xbb566110b3566110a35661109b56611, 0xbbd66110b3d66110bb966110b396611, 0xbbd86110b3d86110b3986110ab98611, 0xac1a6110bb9a6110b39a6110ab9a611, 0xbc1e6110b41e6110bc1a6110b41a611, 0x8354419073544190931441907314419, 0xbc14419094144190939441909354419, 0xb3164190931641907b1641907316419, 0xb35641909356419073564190bb16419, 0x93d64190b396419093964190bb56419, 0x93d8419093984190bbd64190b3d6419, 0x941a4190b39a4190939a4190b3d8419, 0xbc1e4190b41e4190941e4190b41a419, 0x828e5190728e51906a8e5190628e519, 0x7ace519072ce51906ace519062ce519, 0x834e5190734e51907b0e5190730e519, 0xab1451909b1451907314519083ce519, 0xab5451908354519073545190b314519, 0xab9451909b945190bb545190b354519, 0xbc1451909c145190bb945190b394519, 0x9b1651907b16519073165190ac94519, 0xb356519073565190bb165190b316519, 0xb3965190ab9651909b965190bb56519, 0xb3d65190abd651909bd65190bb96519, 0xb39a5190bbd85190abd85190bb98519, 0x9314719073147190bc1a5190bb9a519, 0xb3147190ab147190a31471909b14719, 0xa35471908354719073547190bb14719, 0x9c14719094147190a3947190ab54719, 0x931671907b16719073167190b414719, 0x73567190bb167190a31671909b16719, 0x93967190bb567190a35671909356719, 0x93d67190b3967190a39671909b96719, 0x93987190bbd67190b3d67190a3d6719, 0xabd87190a3d8719093d87190b398719, 0x941a7190b39a7190939a7190b3d8719, 0x62906210b41e7190941e7190bc1a719, 0x62d0621082906210729062106a90621, 0x731062107ad0621072d062106ad0621, 0x83d0621083506210735062107b10621, 0x83546210735462109b1462107314621, 0xab9462109b9462109b5462109354621, 0x9b1662107b166210731662109c14621, 0x9b966210ab5662109b5662107356621, 0xabd86210ab986210bbd66210ab96621, 0xbc1a6210ac1a6210bb9a6210ab9a621, 0xab148210a314821073148210ac1e621, 0xa35482108354821073548210bb14821, 0xab948210a39482109b948210bb54821, 0xb4148210a41482109c148210b394821, 0x9b1682107b16821073168210bc14821, 0xa356821073568210b3168210a316821, 0xa3d68210b3968210a3968210b356821, 0xbb988210b3988210a3988210b3d6821, 0xa39a8210bbd88210b3d88210a3d8821, 0xb41e8210bc1a8210b39a8210ab9a821, 0x729272906a92729062927290bc1e821, 0x72d272906ad2729062d272908292729, 0x735272907b127290731272907ad2729, 0xb31472907314729083d272908352729, 0xbb547290a3547290835472907354729, 0xb4147290bb947290b39472909b94729, 0xa31672907b16729073167290bc14729, 0xa356729073567290bb167290b316729, 0xb3d67290a3967290bb567290b356729, 0xbb9a7290b39a7290bbd87290bbd6729, 0x9b14929073149290bc1e7290bc1a729, 0x9b5492908354929073549290ab14929, 0x9c949290ac149290ab9492909b94929, 0xa31692909b1692907b1692907316929, 0xbb969290ab9692909b5692907356929, 0xab989290bbd69290abd692909bd6929, 0xb3d89290abd89290a3d89290b398929, 0xb41a9290ac1a9290bb9a9290bbd8929, 0xbc1e9290ac1e92909c1e9290bc1a929, 0x82928310729283106a9283106292831, 0x7ad2831072d283106ad2831062d2831, 0x73528310bb1283107b1283107312831, 0xb31483107314831083d283108352831, 0xb35483108354831073548310bb14831, 0xb4148310bb948310b3948310bb54831, 0xb31683107b16831073168310bc14831, 0xbb568310b356831073568310bb16831, 0xb3988310bbd68310b3d68310b396831, 0xb39a8310bbd88310b3d88310bb98831, 0x73149310bc1e8310b41e8310b4dc831, 0x8354931073549310ab1493109b14931, 0x9c149310ab9493109b949310ab54931, 0x7b16931073169310b4149310ac14931, 0xab5693109b569310735693109b16931, 0x9bd693109b969310bb569310b356931, 0xabd893109bd89310ab989310abd6931, 0x9c1e9310ab9a9310bbd89310b3d8931, 0x6a92839062928390bc1e9310ac1e931, 0x6ad2839062d28390829283907292839, 0x7b128390731283907ad2839072d2839, 0x7314839083d28390835283907352839, 0xbb148390b3148390a31483909b14839, 0xb3548390a3548390835483907354839, 0xb4148390a4148390a3948390bb54839, 0xa31683907b16839073168390bc14839, 0xa356839073568390bb168390b316839, 0xb3d68390a3968390bb568390b356839, 0xb3988390a3988390b4d68390bbd6839, 0xbbd88390b3d88390a3d88390bb98839, 0xb41a8390a41a8390bb9a8390b39a839, 0xbc1e8390b41e8390a41e8390bc1a839, 0x73549390a314939073149390bd9e839, 0xac149390ab549390a35493908354939, 0x73569390a31693907b1693907316939, 0xab9893909c969390a3d693909356939, 0x941a9390abd89390a3d8939093d8939, 0x9b14941073149410941e9390ac1a939, 0x73169410a3949410835494107354941, 0xa3989410735694109b1694107b16941, 0xbc1a9410bb9a9410a3d89410ab98941, 0x4a102000421020bc1e9410ac1e941, 0x6a102000621020005a10200052102, 0x639020005b902000539020004b902, 0x421820006d902000541020006b902, 0x621820005a182000521820004a182, 0x531820004b182000431820006a182, 0x4b9820006b182000631820005b182, 0x6b982000639820005b98200053982, 0x6d9820005c182000541820004c182, 0x5ba0200053a020004ba020006e182, 0x542020004c2020006ba0200063a02, 0x53b020004bb020006e20200064a02, 0x4c3020006bb0200063b020005bb02, 0x6db0200064b020005c30200054302, 0x64b82000543820004c3820006e302, 0x4a10a0004210a0006e3820006db82, 0x6a10a0006210a0005a10a0005210a, 0x5a90a0005290a0004a90a0004290a, 0x5410a0004c10a0006a90a0006290a, 0x6e10a0006d90a0006490a0005c10a, 0x5a18a0005218a0004a18a0004218a, 0x5418a0004c18a0006a18a0006218a, 0x6e18a0006d98a0006498a0005c18a, 0x64a0a0005c20a0005420a0004c20a, 0x5428a0004c28a0006e20a0006da0a, 0x6e28a0006da8a00064a8a0005c28a, 0x64b8a0005c38a0005438a0004c38a, 0x5c212000542120006e38a0006db8a, 0x542920004c2920006e2120006da12, 0x6e2920006da9200064a920005c292, 0x64b920005c392000543920004c392, 0x5421a0004c21a0006e3920006db92, 0x5c31a0006da1a00064a1a0005c21a, 0x5c39a0005439a0006e31a0006db1a, 0x4c3a20006e39a0006db9a00064b9a, 0x6dba200064ba20005c3a2000543a2, 0x5432a0004c32a0006bb2a0006e3a2, 0x6e32a0006db2a00064b2a0005c32a, 0x64baa0005c3aa000543aa0004c3aa, 0x543b20004c3b20006e3aa0006dbaa, 0x6e3b20006dbb200064bb20005c3b2, 0x540000003c000000240000000c, 0xa400000094000000840000006c, 0xe4000000cc000000c4000000bc, 0x100400000ffc00000ff4000000f4, 0x10440000102c0000101c00001014, 0x1084000010740000105c00001054, 0x10c4000010b4000010a40000108c, 0x110c00001104000010e4000010dc, 0x1144000011240000111c00001114, 0x1194000011840000116c00001154, 0x11cc000011bc000011ac0000119c, 0x121c00001214000011f4000011ec, 0x12640000124c0000123400001224, 0x12840000127c000012740000126c, 0x12ac0000129c000012940000128c, 0x12d4000012cc000012c4000012b4, 0x133c000013340000132c00001324, 0x135c000013540000134c00001344, 0xf5000000ee000001cd0000136c, 0x38d000002ad0000015d0000023d, 0x1d6000003fd0000031d]
private def sub_c_0_0 : List Nat := [0x77e4ee77f0007767770c477e0007757771f21f200077777924f77d0007782fe71f0007767780e271e0007757782092090007767780d80d80007782f42f400077577820520500071d71f71e3c671d00074700c00c00075700f77c000736008008, 0x3ed0ed72c00072a77b3de3fe3fd3dd0ed72b00072a3e03e000072977b72f72a00072977877972e72900072977877972d72900072977777572c72900072977777572b72900077677272972a72900077677272972900020971e4ee78000077d1f2, 0x40425e3d50b70603cf3cc16c0b90007730b70b93d90b700077425f18f0443d672f00077418f0442593d672e00072973373472d00072a77b72973172900072a77b72973072900077b72a72b3de3fe72c18b4243ec0eb72c00077b72a3de3fe425, 0x11141f21605e40c42307c0b900077b72a7737743de1683e14020eb10f1aa0b942033521842740c0443db04507c40642321a0b900072e0b90b900077b72a3de41f4271aa3350f04113ef0b90b900077b72a3de0eb41f10f15272f4270f03e421b, 0x7743fe3de72b3f272c73572d0b918b0443db3d904572f2593d61684031aa1ae43041b07c40641d1fe73000077472a3330eb05e4203e642316821607c3e740c11172f00077b72a7737743de0b93e70ed1541523ef3e104472e3db3d94200451aa, 0x42f3d537707b42e3d904673300033521a4297330007744063e507c11043073100077b77377472a72b3f23fe72c73572d0b918b3de0442593db3d93d604572f7303e61523e716c3d10f04154130ce1141ae3d542004621840473000077372a77b, 0x6007b42206000077b72a77377473072b3f23fe72c73572d0b918b1ea3de1523e77333da3db3d73cd0600cf42241007b0811aa40c42021873300072a77b7747733f272c73572d3de1523e773072b3fe0b918b0457317334201aa43041007c0ce, 0x3de72b72c73572d0b918b7307333330eb4203e61682163e711140c06004507c4064232170b900077b72a77477977773072b3f23fe72c73572d0b918b3de7333e61683e74031111aa43041006004507c40642e1fe02041c7330007737743da3db, 0x77b72a7737740b91e93dd3fd3f23333340ea72b73572d3e61692153e872c1547303da3db0b70443d43ef0d018c41642825a72b00077404507c42373000043240b11172c00077b72a0b91e93fd3dd0ea3334263ec18c72b00077b72a7743f23fe, 0x444123ef1ab11141040301f73400077b72a1e93dd3fd0ed1524263ec18c73400077b77377472a0b91e93da0b73d43db72b3dd3fd3f273504472d4223e80ee1693e61530cd3cd3f141025a1ab1ac41c41d28d73300072b0b942642418c72c000, 0xb91e93dd3fd0ed72b3f241e43073572d3e821816940b3e610e41e0007737743db3da73407b08143273400077b7747733db72c0440b91e93fd73340542273421973400077b72a7737747797770b91e93da0b73d43db72b3dd3f27341541520d0, 0x42400077b77472a43072b0b91e93dd3fd3f23350ed41e42473504573072d0ef05f3e83f03d416918c3e64270cd25941541e00072a72b0b94243ee18c42400077b77377472a0b91e93dd3fd3da3db7340ed41e07b06073304a3ee43000077b72a, 0x73504572d4241541523e61697314214284081ab11105f21a41f4103d440301f05f00077418c3ef0441913cc73100077477b72a3f241e72c73572d43004572b0b91e93dd3fd3e81693e61537313f018c41f1ab10e41243273005f21a3d440325e, 0x77742041172e01f40541b20042400077b7797777743f273572d05f3fc3cc0443e43fd42043141101f07b20041b41e00077421521940a42207b3fd00072a77b05f3dc3fc3fd3dd0ea0b900077b77472a7797773f20b91e93fd3dd72b43041e72c, 0x77b72a77405f3dc1523dd3fe3f273572d3e716b3fc42110f1ad4244022152424204114082601900453d742400077b72a77377405f3dc1523dd3fe4211ad10f3f273572d3e71eb3fc41e11442433421542840d0452193db422044424000779, 0x18e4304202153341eb4124320ce7303d33fa3da3db25904607b4074222193fa00077b72a77477342405f3dc1523dd3fe3f273572d3e716b1eb3fc1ad4124320ce3d33fa2590d33cc07b05e3da04642d37643440e0ec16d3cd43000073005e05e, 0x3fd00077b72a3fe05f3dc1523dd3fa4263ed18e3fa00077b72a7737743fe05f3dc1523dd1eb3fc3f273572d3e742418e4304203342153fa10f40240a41e7301143db40d0443fd3fa00077b72a77377405f3dc1523f273572d3e73fc3dd3fe424, 0x3d73fa00077b72a7747797773fa3fe0b905f3dc3fc3f218e3fd73572d3e816b3e74031ad10e41243241e04573007c05e4062173d340202041e00077b77377477977705f3f23da3db04407b42d0200463d341e00077b72a05f3dc3fc4253ed0ea, 0x6004441e00077b72a77377405f3dc3fc3fa0eb3de3330b93f23ee3e373521616b72d3e71533f00453db3cd04419006042040a10e3fe00077b72a7740b905f3dc3fc3f23fe3fa41e4214263e31ad73516b72d3e74030ea1534113f0260045190, 0x5c05c00077b72a7743f205f3fc3dc0b93fa3330eb3de1eb3fe18e3fd42073572d3e821616b3e710e40a41e04507c05e3d804407b42f05e00072a77b7737743fa05f3fc3dc0eb3f20b93de3fe18e3fd73572d3e821633342016b3e710e40a3db, 0x72a3e741e0003e54234284082412163cf3fc41f41015325b3fd3d418b3fe00077b72a3dc3fd0003cf4031133fc0007730b70b83da0b80007733d93fa00005f05c0b93d84293f20007740443d800077405e05b0b900077404505f00077405e, 0x40b11143100077b72a3de43000041f41004625c3d542f00077405e3d63f605b3d600042340a4184243f74251af4263d41130cd3e53fd16a42500077b72a3dd42600041840a40b4191fc42500040a41828c1fe3d44193e51130cf41e3fd168424, 0x1521533f111242d40504621b3d078100005e2137350007733db7340001ae72d7330004261523fd11140440e4321133d23e505f08072b72c0473d53fa04a72d0004263d40d072c00072a3ec72b00077b72a1e93dd15415218c7313ec43200041e, 0x72a77b3dc3de18c3e141f16905d3d078300077405e77342905b3d97812e341f40205d0eb2163d078100077b72a4293354234207813dd3e21af3f778240a1682422413e53e80cf0eb3f378100005e7292137321fb40978200077405e77305b3d9, 0x3e501500077677701501500041142025f7810003350b973405c3fa0f03cc3d173521b3e005f73042340c07e05b2e542011142641e16c3dd00077477305e72a77b42905b3d93357817830f03cc3e43ef21321b2e340c4201113dd3e216c05b000, 0x78700004605d41f78600072a7743ee3f00450450003cf16b3e84047842e52593ed78500072a3ed3ed00072973278400072a3e83e80000b93cc3d63fa0b873405c0f00d31544124164263cf1141ad1e93fd10f78121940d24221541f410047015, 0x3fa0b87851ad7817870ee2e53cf3e316b0150007814030ee16b3ed3e82597847870001e93fd0150b93cc3d63fa0b87347850d11530452614127870ee4117850000b973415304505c3fa11210e7863d021b40d21641f4100474233e51af1fe3f7, 0x7353d140540778807e78a3d040e07d07d0002167891693f31120cd41178a0004263cf16b78900078641f3d021678800073405c3fa42307e07c05b78700077407c07c0001910157850000b93fa0b83d63cc0154263d40d10150000150b93cc3d6, 0xb973405c3fa7880f03d17353e005f7304233e707e3e700005e72a0f03e421321b40a40c4082423e740b1113e700007d3350b93fa0b87344300453e321b7893d14051120d24117880003350b93fa0b87343dd43078578705f0473e072b7841fb, 0x1133e70004303d640c43121542072d7331af4133f740007d3e70000b93fa0b873407d3e77883d10f04300453e30157891eb0d23d407d0003e707d0b93fa0b873405c73521b3e040405f73042340807e40a4241fe24225941b40b37778800007d, 0x73042340c07e40a43116c2424263d43e50d00d241678800005f3e505c4233f23fa07e0b82e53e77842593d619143042f3fc24121542072d7331af4133f740007d3e70002e505f3e505c4233f23fa07e0b87304252593d619142f3e724141e40b, 0x21978a0002000b93fa0b87881543cf42673405c3e040c05f11442342840507e78540a3f51680d33fd41b0ce2190000b93fa0b87881543cf42673405c73516c2193e03d67300d320040c3f54111ad2000000b93fa0b873405c3cc3d17353e005f, 0x7841fb3f741416d1af18e40378c0002147841fb3f742616d3e23cf1900b878a3fa0b978b00042941725978a00005e2142140007841fb16a3f73fe00005c05f4233f23fa07e0b87303e53fe3e742940973578a2413cf40b1133e70003e842905b, 0x2147841fb15243078d78a41705f2591fa3da3e44050b70d11123d44111eb1e90ea3ff78d0007733da3da00078b1524301532147841fb4140b97357343fa3d104505f73007e0b80ee78c3d40cd0d141b3d61121911b042005b25e41278d000214, 0x78973478f78579173516e24340b3d60d12023d44121ad7920000b973405c73007c3e04234147353d14050ee1124114202607910003cc3d116e79000005c4283ee05f78f00072a3ee3ee00024211315340b3fd3fe3fe0003fe78d3fd78e00078b, 0x16e16a3f74001fe2164101fe00005c05f7303f23fa0b842307e3e778e4252423cf3fe4303e80457932591913d63fe00042905b7927930000b93fa0b873443078978f7857900ee7924051124114200d125e3d64121b07920000b94307903fa0b8, 0x7937940003da7340813d842279300005f3d873478e0003da7343fe08107b42c42500077407b07b0003da73404a3fe0003e005c3f27301fe05f4233fa40a07e3e700005c05f4233f23fa07e0b87303e72423cf78e3fe1541524313d13cc3fd40c, 0x1523e93fd3e01117814037970ed24201d3eb4330ef1ab40079800077577805e01d01d0003ed42b15407b3d17970002e52e44047943e072b78415210f79542641f18f19040105c0ec3d27960002e42593e072b1fb2141523f742619079500005f, 0x25f0483d41ea16d3fd3cf15279c00004a2612e53d53ed4321523fd79b0007343fa3d105c0b81543cf4263ed18f2e540140816d79a00078e3e07967997960007841fa7990007963ed1541523d13fd72b18d79840404a2614323d57960003ed154, 0x78979015479600079679a2593d87847343fa05c0b873042340c07e43140a4184241fc3f73d44191af1fc0007963e078479979a79b40440879d1fb2143d742879c3ed1110ed78179a00005c42307c3e07844044081fb3f779c3ed42b11179d000, 0x5c2141113d27810ef79f0000ed21678141037679e00077577701b01b00042340621479d00079a3e07997343fa7963d105c1540d34234263ed3d53f507c07e18f05d42a3ff18b79c0002593d87963f92020d33d179a00077b3f93f90003fa0b8, 0x7b42c7a30004234011af7a20000d379a79c79b3e079979f3ed0487a13cf42842124105c3e93da10f08140d79f00079a4263ed3cf7a07a100018f79a3e07992182417813e93760eb4023ff18b7a00000d379a3e07997841523e901b79e428421, 0x7893ed04804800079a3e07997843d53f50b77a37a04237a11527a43fd3e93eb16a1fb3f77a00007a379a3e005c2143d24067a43ed3cf7a04267a00000ed1137817a400079a79c79b3e07991544263ed3cf18f2182417817a221440637640d114, 0x26101b18d2e479e79842102200079a3e07991541523fd3e972b16918d3f53fb79e0220220007777790220220003e07844263ed1902e479518f72b40105c3d23d71100ec0cf41079c00079a3e079979c79d79f7a00481541523fd3e9169048000, 0x4879a3e07997840d32613d101b4263ed1902e479518f72b3eb40f4010ec07b41f42c10f01b00026128d0d304879a3e07997841523fd3e972b24101b18d2e47984034210ed2163f44101aa01b00004879a3e079978479c1541520223fd3e972b, 0xb93da3d804a4253ee0487950004224130220480001fc01b02200079a3e078479904802201b7951541523d13fd3e972b79b16918d2e43fb7981fb42c40f07b01b0003e07997844263ed1902e579518f40f40105c3da73408107b42c795000022, 0x40041521679f0003fd72b18d79e0004300b872c3d43f53d528c05d41579c0003ee3e07844294133d61ae79a3e47971142e442142772b0eb79b0004174133d61eb16c1ae40318f42925a2e419042772b4000eb79a0007841fb214417798000734, 0x19104a3d63cc0d17a40007a32e44034202187a30004274072167a30003e07844294133d67a179f1ae79a7972e419042772b4000eb79f0001eb16e4263e41547a10003d63ee79b42679f15416e3e47a000042941742679c1541523ce3ef79e25d, 0x4263e41127a37a54343da07c42b2600493d479f0000b74263d47a44223e40d13d67a51b025e4127a50003e40d14221127847a57a64204172140ef3d27a50001fb0d23d27a600005c4224293e411205f0d142b3d607c1b04347a50000b73d4426, 0x72b0ec7a800078441a41940b1ff7a70004133d641742979f05f7947a025a73478407b41a7a743072c1ae41940b1ff79f0001eb16e7893d43e42601ff1124037a70000b70b83da3fa05f3d84297a00004294174133d63e07a079f4301eb1b016e, 0x1ae4263d41541523fd3ef18d3d73cd0d27a700043041379f05c73407b3da0817a77a87aa4261541523fd3ef18d7a700043079f05c3da0b73d67a91901ea7a34203fd3f53340ce4157aa00016c1ea3cf3fd1527a900005c3d73cd25a42b2e4427, 0x4112017a700005c3da0b73e43f12437a93cf3d70ef0d24117a90003d641379f05c3da0b77340814307a77aa4263d472c1541523f53ef0ed42025b41521605d3ce7ab0001ae4263d472c1543f11130d241c7aa00043079f05c3da0b74133d67a7, 0x79a7ab7ac0004267843da7a60b73d47ab00005c3da7343d20b708140440e7aa4263cf16c7aa00005c7343da04a1541520ef1133ef4202e37aa0003d67a716e7a900079f05c7344133da0810b73d64307a77aa7ab7a91543cf24340916d21a3d7, 0x2131fa16e3f62130007343da0b979542208107b0b73e042c7993d67987a93d240e7ac4301eb4263d47ab1531137ad3d772b79e7ae7af0007340b93fe2e34294203347ae00042741518c0cd3fd7ad0007340b97957997a97983d67844227aa417, 0x73407b3e44090d11122143d440b16b7b10000b93e03d83e47322437b000042272973205c4297320003e072905f7320003e073479307b40c7290004307953e47af7343da0b94220817992133d67984043ea1eb4261533fd7313f600072905e732, 0x3da07b05f42b7b20004274070ea1693fd7b30007b142224320279916e3e005f79473441207b40b41a25a41c37640a1692163ff7b200042242905c3da7340b707b7897b124379940b1123f11533fd3e61697b100072a3e63e600005c3da0b7789, 0x1b4223e07993e41540d31143ed4122e44274072167b40007340b93da0b74263cf1e918b4303ed0483d83e424316c7293d67997b30007953e47340b94303f67b073241e7b27a93f60007b23e47b14220d11124117b32e440316b3d40b80b73fa, 0x77577701c01c0000b943004807b42c4044213d87a70ed42020211342e3f900001b4227b405f79473407b3f91541523e43fd3ef20218d41a3d725a20200005f3da0b74267893cf2412434073e42e40d33f941225a21841c3d74201af3f9000, 0xef28b25b42b78a41a41a0001131ac42041025b7b400079d4063e616a3f90007343da1531523f13f004a18b0003d73cd7340b93da0b70d21533d41e918b4300480813f93fe0463e43ce1684031131aa1ae3d640179973220240621701c41001c, 0x3f93d216a3e63e979979801c0007b301c18d18b3f97340b93da11341a4067ae7930813ee0483f90003da7b51ea18d42618b3ce16a3d24061137ae40442121640600005d0464217b50001133da0b71ea3d40d21ac18d7340b94337b441007b081, 0x79573242979f2023f94304060007b17b242678916b0b73e23da0493f900018b4307957340b93da0b77897a97b23f600001c7957340b93da0b71547ac3cf73224318b0007957343e43f67ac7b041e1523fd3ef01c01c0007340b97b301c18d18b, 0x3d616e3e41127a173407b40979840b2414073e62e31533f041a0003e77340b97957323f642207b3e07933da0b701c4063f94300d31542024124263cf40901e24116d40a3e63d73cd0eb2010cf4113f31aa01e00077577801e01e0003e77340b9, 0x1e7847ac0003e73da73479501c0b70b942273201e7a77a178911201e0003d679f7a741a05c1eb4034204260ef21a3d27a100041379f05c3da0b77a77893d616e3e41121eb3d473408141a7a342141225e41a00041379f05c3da0b77a7789, 0x15a1981752eb2e675774767d62f35d2ac59b6302097ae0007792ac2ac00077a35d35d00077277515a15a00077277a1981980007727791751750007782e62e60007782eb2eb0007757782032030007767780d473900073673773974773b73c737, 0x77277918618600077277516616600077277a1a81a800077277918a18a0007727751671670007721c81c80007721be1be0002eb7362e675774717519815a7ae7b17b22be2ac6477ae0007792be2be00063059b2097b200077a34e7b1000736, 0x77277515615600077277917117100077277a1941940007721b51b500077726a26a0007772622620007721c41c40007727791791790007777792542540002eb7362e675773773d7471be1c816718a1a857f1661867b35a27b600077277a1a67b3, 0xbb73911511a7b85967b97ba7bb7bc0004d21661864f27bb00077677a0fa7ba00077277a19c7b90007777787757577471f02077b75e17b800077577a22d22b34e3535c37b700077611a11a0007761151150007767770bb0bb0007721b11b1000, 0x2e675773773d74718625457f54f1791c426226a7bc5587b60001b51941711567361b175773773d7477bc7bd20715d7b762b2e62eb57f7bc00077277515d15d00077577820720700077a7765964e90fa7bd0001941711567361b175773773d747, 0x7c00007792a12a10007392032eb7362e675773773d7476372110e95a24ec16628e57f6471797bf0007767780e90e90007757782112110007392032eb7362e674733b7b357f15d1797bd64728e7be00077928e28e00077a33b33b0007b62eb736, 0x4ea5fb28e7bf7c24ee7ae0007757771ee7c20007767770bf7bf00077727727700077726f7be0002eb7362e675773773d7477b67be7bf3457c167d7b600077a3537c100077a3453450002eb7362e675773773d7477bf2a17c06477bf0007792b3, 0x2032eb7362e67574ea4ee2940f663259b35d7c400077929429400077677a0ff0ff00077277a19f19f0007b20f63454ed6367c07c300077677a0f60f60007767780dc0dc0007783037b60007392032eb7362e67577477ae7b677d7be1f277e277, 0x7c500075719f1617363363455c37c400077a33633600077277516116100077522322300075773773d7477ae7b60dc20771f2eb7362e67c37b119f0ff35d7c41f223154d5ca7bf26a3455075ee0cb7c30007767770cb0cb000775231231000739, 0x7c77c800017515a4ed7c70007767770c10c10007757771f01f000077777924c24c0007721d11d100077277917e7c600077277a77874719c75734e35326f5482fe30367a19c00077775774726f27161026f00077677a0f20f200075719f7c4630, 0x7ca0007767770cc0cc00075773773d7390bb0f219c7c97477be2717c85581c87c800077727127100011a7361150f27390bb75773773d7471617c619f1c41d17c85e171f0dc7b667a62c4d234528e15a59b7c900011a73611574724c1f00c17bb, 0x7c875773773d77d1f277e2774ea2947c94cc10c0cc5ee5547b32eb00077677a10c10c00075773773d16718a1a85a163735d7c900075773773d7470bb7390f219c7c97c85e171f7ca54977e7c800071f7b654957377d1f216718a1a84f45e40cc, 0x73d7c37c22237c554d1b577e7c300075773773d7477ae7b671f7362e654d7be2eb11a1b500075773773d7477361b11561711941b57bc1792ac7c07cb0bb73911511a4d20dc7ba5e111a0004ea5231f22090e910c0cc5535991677cb0002032eb, 0x71f7392037362e67c328e7cb4e92ac1b516119f4ea59777e3365e61b50007367c37cb7577477ae71f2e654d1b577e1b50007777792497cb0007477ae0dc20775771f7362e67c37c62ac77d54d7bf7c24ed7c30007577477ae71f2037362e6737, 0x19815a1b11be7c32eb5537cd26a1b500073675773773d1b51be7397477ae71f1b12e67b617519815a7c32eb7cc2645532715e67b135d6187cd0007772642640005580cc26a4cc54d0ff1985e67cc0001617c619f59b7c30007477ae0dc207757, 0x7ae0001b575773773d7477367bf7cb7c226226a7c377f2eb71f20971e30e4ee2be2ac7bc6475582f418a1a85e463733b2eb00077830e30e0001b575773773d7475495f31947bc7b65e224c5e17b12eb00075773773d7477367ae71f7b61b5175, 0x7cf2717ae00075719f7c671e20973621c7c328e2a15230e910c7ce5a11677cf0001561ec54b7ce0001b57477361ec21c21e54815d7b962b5ca33b7cd00077521e21e00077521c21c0007757771ec1ec00075730e74771f73628e2947c3647205, 0x5582f418a1a85e463733b7d10007572097c619f7ae1561711945977ae0007577471c471f1b57c87ae24c7d05482447ae00077777924424400075771e20974771f1792ac24c4ea5481ec7d00007c87577c671e20974771f1b573773d7ae4ea7cd, 0x71f1b573773d2ac7bc7d17c82711f80cc4fb4cc1ec1c85487d10007757771f81f800073675773773d74771f2be30e2ac6472f41b57d12442641ec0bb7d233b7bd62b7b77d100066a5ee7c17d200075730e74771f1b573773d7362be2ac7bc647, 0x75730e74771f2eb73773d7c018a6477d72547d800077a7725545e81a67d700075771e20973773d7474fb4f47c87c07bc7d60007d40cc4f47d50007777792577d400075730e71e20974771f73659b4ee7b135d0d867d7d300075771e209747, 0x73d7367cd4ea2be7d654c5482f42641a655f7c17b36377d800077a77261855f1a61a600015d1c84e94cc12e7d600077612e12e0007477bc11a24c7d300075730e71e20973773d7367d17d320522321c7d57d60e910c7d85a65a129435d6327d1, 0x7477367d128e1752a17d37c87d07d81f00c12714e91ec21e5581671a87c92be4f25a210921e00077677a10910900075730e71e20973773d7d54f45a60e910c1561ec5a155835d7c95ee2547c90001b575771e7d37c87d030e20974771f2eb737, 0x5495731ec18a4e963e2ac7ae00021e1b575773773d74777d7be1f277e11a7c84ea7ae7b657363e18a11a0001ec1b57477cd5481797ae0002eb75773773d74773671f30e7ae21e7be2775fb2050d877f28e1752a17d821e00075771e1b573773d, 0x20e20e0002110e94ec7d800063e2110e94ec7d10002a17c018a5732f45e662f7b17cd00011a21e2eb1b575773773d7477361b17bc54d2ac7c02f463e7c90001b575773773d7477b67ae7bc2ac7c063e7ae00075773773d7477b60dc2071b57c8, 0x11a1712445492777477be73628e2eb73773d2f47b65e55fb33b7ae0007b130e26463077d33b00030e7b15e626400021e2eb1b575773773d74773611a7ae7c97c85492641ec7cd7d12be7d85731671a84ec5990cc33b5ee5a220e11a000775778, 0x7c619f1c47ae28e1752a163e2f47b65e654c7be11a00075719f7c67367c36302057ae00021e1b575773773d11a1717ae5737c918a11a00075721e1b511a1712445492777477be77d2eb73773d7365731be1c81a81a66367b17c900075721e1b5, 0x11a0f63361b573773d28e2942447ca2eb24c0c152b6340e87ca0007767780e80e800021e75774766517124419c26f2eb7c90005e171f7ca54977e2eb0007571617c619f6655a11712441f821116754b21e0001b575773773d7477362eb21e11a, 0x7bc7c87ca7d324426f19c2eb21e00074762e7b67d862b1ec19c7d30007477577c92ac73773d1b573611a33634521e7b17ca62e62b7b67ca00075773773d1b573611a33634521e7c90ff7d37c87ca62e5230e97c90007570ff7d335d7477b1736, 0x33621e7c018a7d47bc7c82947c962b19c1ec7bd7b711a0007472077b67bd7ce7c900075773773d74721e7c07bc7d47362a111a3453361b529424419c5e42f47b66475e120e0e81f00c14f229400075773773d73611a3453361b574721e7c92ac, 0x15d54829400073628e2447470f211552a0c17ba5e12490001ee21e17124454921e0007577474eb5a30f20bb1f02075e25e17b121e0001561ec5491ee0007767797777750bf2491ee4ef0bf00075875c75a75b1b500073674775773773d1b511a, 0x77d1f259b7c800020971e4fa7370001561714eb2940007360bf75774721e20971e71f29473773d21c5a31f015d7bc21e00020515a54c7bc00020971e50b73d0007477360f60d811551b0c17ba5e573700074773617124428e2494fa21c5ae1f0, 0xff5e629400011a7577360bf21e2e62037394eb2942447377ca54d0141be7cc21e0007360bf7577472e62037397ca4eb54d7c97d928e1987b16697ca00077277a1a37d90007397362e60bf29454d7c94cb0ff7ca00017515a1987c85e67c9000, 0x75f7617dd00075e75f75f00072a77b4d34d300072a77b4ca4ca0007da7c27bf7371987db7ca15d4fa0ff12a5cd4c97d90141be7cc7dc00077612a12a0004ed59a7ba7db00073754d15a1987c92947b14fa59a7ca7da00077522b7ca00077e71e, 0x79922e6047df0003e071171205c3f74141a57120007957af3d74091857120007842141fb3f74141a571100005e32832800005e3193190007107127113c371000005e2ec2ec00064757f17f7de00077522d22d0007727791811810004ca4d3, 0xb94264124343ec1af1ea3d328b0ce1fd4113d02150b73cf28b0004004011eb3ec00005c2170ec3d221700072a7743ec3ef0440440003ee05c42342807c0f042c0481147e10003ee2e40473ed3fa0b904807b42c42b1117e00002c22996982c2, 0x3cf24124216821540440e3fd2177e44300eb7884123ec1af41142025e7e30001eb18e3cc4200b91af4017e40004263fa0b904428b0eb2167e27e30003e83d03e34301eb1e978c18e3fd3ff3ea05d3330ec3d34204010cf1af4147e20002173fa, 0x1530ea2174307e73f40cd16a42141228d3d61913e416e3e83ea73579816a00040241f2167e83e83ea3d37841fb16a3f716a0003e33d07867e80004301eb3cc0b97e67e44342167e27e70003e37e52167e600078f4213ee7937e50004267e30b8, 0x4003cf0f07a07310004303d016972f00040241f16a3fd72b3ef0447343fa3d13cc72f4122167e805d4044323d516a0000b805c78e3fd73143072c1ea16818f4003f740372f07d1ae79941372f0003fd1e973116972c3e373100041f4027e3152, 0x4347921fd07c41842a05f4292591913d61fd00040216a72f3da05c41f0eb15241228b4260d30ce0b83d641b3cf1ae21516c42073128b0001eb18f40016d1904097310003da05c3fd72b72f1547314263d61e90d33d572f0001544261eb1ea168, 0x4180003e87843d00b73e34307a51eb1e978c18e3d63fd3ff3ea0ec1534013cf3ed2594223e440925a4144160161af4202154020460203d301600077777902002000077677a0160160004307923f928b00040241f3da05c28b4303d0216421412, 0x4204170210210007777790210210004301fd0b716a40241f4214127e33d61eb1914263d442d11225e42040321542d00026128d3d428b3e87990167a57e30000b93fa7344303e33d03e878504678c4187a50004303ea40905f72b1534263ed18e, 0x2142a3f73cf11407c1fb1fd40f41b00079916c3d61fd0001fd0b716a40241f0211544263cf1682153fd0eb4120d30ce3d641b1ae16c4207310210001fd0b716a40241f42d3332167e84043e83fa7840b904a7e24224294263d407b1120d142a, 0x3d425c0b84153ce2157eb0003e07844133d61ae18f79a7977ea0001fe3ee7e072b7e715210f3ed4040492413cf7e900041b3ee3e005c41f42a72b07c1520eb79d4263ed1903ec4000b97887967e70003ee3e078405c1544263ed7e12e4190049, 0x76976a76a00076976c37a37a0007e97e67340b97e60001fe3e005c3ee7e97e17ed7ee7e90000b97353d17ee0004290227ec7ed0003e07983e579d4177ea4261521130d272b3f47eb0ed4034282e57ec0004260ed1523fd4174283e54320d23f5, 0x7137157117122837df2c24097f32da7f30004277f37f30003e44071391507e66d96982982ce7f27f300068a6977f03c47f137d6896963997f20006d76c53997f10007696c46957ef7f000068a6973977ef0006c468837a6c400037a76a37a000, 0x4053e436e37342c1834307f61547f70007f57ed4263ed18e2e52e319042772b4000eb7f60003e00b97353dd7ee3fa7f41540b84263ed3cf7317f50003d60d34123f51140154057f400005e32932900071d1817102cb3e07843197227213b3328, 0x4057fa0000b93fa0b873405c3d13d67f84301833ee3e378f04505f7893354231130d14117f900018171071d2cb17f3e04d27f33b43297147157f71842dd3d63ee7990227ee7f87f30007f40f07f80003e07f77357994223d61a47f7000181710, 0x3e413910a1506985a24303867fe20f1b018350542121021000072a50550500005e20f20f0006d97f238837f6d86c67fc3c46c47067fd7fe0006d86c63977fd0006896963997fc0001a41844227fb00018171071d3287223b47147157f91a4184, 0x10a1506985a243038620f3f95055050005014018000001851a54235010007fa18171071d7fb7137153b47227212107950ac4455011391506987ff7fe2100004301eb1831e14260453fd1537ff0003d15010265010007740ac0ac000181715405, 0x72272032940144f8032d62dd0223ee2100007f742905f8030003c53da73479501c0b70af80215442644f1ea16d3fd3d214e44f0004301833f93e380200071d7107143b33b47228010003d67fa18171071d7153b472272180005c79501c405139, 0x42210a3e85a220f10a00018171071d3d679944f7153b472232880005c7953f673244f0007993e018171071d3b380172232944f0b97343fa05f7301fe42340a07e44f0001817107993e02d680280318b44f00018171071d7fa2103d65053b3801, 0x7de2ec7f352b21044f10a1a47fb0b97357343fa3e050510a00005c05f7301fe42307e40d40a73579941350500018171071d3197153b472232810a05c5013f75053e02d77301fe3f242340a3fa07e10a0007847df28350500032879501c18b3f6, 0x77403903900071071d0b97353287343fa3e07225053b41a471580300072a77b4cd21000073674775711a2ac7c677d2e620373917124428e7dc7da7c27bf73721e71d1b54fa0ff12a4f61f015d2077dd4d11810147cc22d18a1a85c33365cd, 0x7227213a96d969823f78420f7995af6082cb28371223f0003e00392cb4454495af08323f7343e873205c02280423f0003e041372905f73080440c3e640a10f8040003e07a04174294233d87343fa73007e40c42443179a2424263d43e50d2804, 0x31973628e7577472ac20f5af2cb2c23b38017fb7223d63297f72dd0223ee2c200011a71d1817102cb78475777d7137153b47117127222833a92c26086984053e44097fe2da80272b4270d31140eb4122c200018171071d31944f8037fb7153b4, 0xdc12a3364cb5bf1817100147cc1c87de2ec21023f7fa2c23e00394454498057153b42d77227213a96d96983860837697343fa05c7301fe4235c807e10a0003e018171071d3b38017fb2d67223d673280232920242980500011a7fa18171071d, 0x5c362f3458060007367dc74723f20775733619462f7cc7c118a5ed7d88060007cb17554d7dc0007477364e97bd0c17ba0dc3365e562f7cb23f0007572037397377362e67472ac7c677d21e11a71d17124428e7da7bf7c27dc10a7ca4ed7db7ba]
private def sub_c_0_1 : List Nat := [0x17119423f5e27ca0ff4fa7da0007577377475491711945e27bd0ff7ca4fa8070007577472ac7c677d21e11a7362e620373973710a23f7ca15d4fa0ff12a7dc7da7bf8060141814c94d11b110a0007362627dc74723f2077577ca22d26a8067b7, 0x2050d88087ca15d2074fa0ff12a8095c262b7b70141811a34d11b17da00074720715d7577ca73620511a3361945cd1a30147cd2f422d4ec10c0cc5ed80900077277a7761a31044c91a30007477367bd7db3368080007577377477367da262549, 0x7367378072442627da1757dc0d880a4e97bd0dc12a3361944d61810147cd2f412e5734ec1677da0007367577377da7dc0d817580726224421e11a7477ca15d2074fa0ff12a8094d162b1817b701480a00073680726224475773721e11a7477da, 0x80a0007740a80a800077405e05405400020971e44d30f00005e30f24f00077405e0520520007477367571b575e0e217e00077277977777b72a77877617e24f4cd5490e20e20000110141151b11231be4cc80700077612312300021e11a757747, 0x10a7577472ac7c677d21e11a71d7367da1561ec21c1ee73d20971e71f0f60d87bf4cb1817100148071234cc1c816718a1a817e05224f30f46546944e57f0540390a817f3e080a1a27de0235275a221f52700072a5275270007577475cd67c7b1, 0x81100077405e0570570007686a58100003bd39e38a6c880f00080e3bc80e00038939d6c780e00077405e05a05a00077b55955900072a77b4d74d700069a75e80d00073662b62f28e80c0007577477b17c15c380b00075773621c1ee73d7da000, 0x2838133866a73b06966d737e51900068b5f62738130007740998120003c33c471481100071d7227203b43ad6da69922711d51951900071d0571817100393e020f8117154a044f7357fb4a00003b30ab4a04a00007740ab0ab0003b47110ac4a1, 0x4a044b5193e02cb25352b5718057fa80344f4a000018171071d3197137158113b472272132881338611c6a701c3b005c8126966d75016ce57137e57100071d05718171031920f4505193b33287137158113b47117214a105c8125016ce5713f7, 0xbb7da4a05e25497b117162b59620710a0007361157da0bb0f221e11a71d7477571b520971e71f73d20515a4d61817100147b822380b62b5e15bf80c17128e0c12713455585e41c80e97de24f75e80d7604d755905a76176280e80f764767810, 0x7841f51f500044f71d0571817103b37227203b43ad6da69980520f22745051a11d7b80001817fa80344f44f00024c1f05195270002050d84ed5190000bb7390f275774720771f1ee5495961714a000075777d7c67472ac73610a5270f2115, 0x6500018171071d7153b472172244f3197fa3e02532d781357138611c43a76901c06505c1fe5c84237b006500037607e40b3fa7b07b000077406506500018171071d7153b405720f1f523a5714a143a05c08e5016ce3f72747fa00077408e08e, 0x1b17c75481f02490000bb7397361150f211a71d7477571b54a062b5e117128e2490c11f052754962f4ed7c720971e21c4d61817100142232713455585e41c80e97de31924f67775e80d7604d755905a76176280f7647678107b806552b4d217f, 0x7477ba7b911a7364c91b15594d10140d820b57e57100077577820b20b0007477ba7571561711947b74e955900011a7577477360f21157390bb0657b97ba7b15e220971f2494d116301419c7c11566105c31f8065000772775163163000747736, 0x5c843604c0634d76983947b000077405e04c04c0007b906c43a5c800061761a7b140600055975774719c2441ec7bd7b73e700016371020c3e03e773479501c0b973279340632171420d1654124307a70d320d00005e32132100005e20c20c000, 0x2024124048034072e02d96578055c82c604e61c8020006956d637a80500005c7340b93da0b77fa3fd3ff2178030004263cf1687fa00001e21405c7954097340b97107137152d72da72b4274072177b80007340b97954227ba7b93d67fb60406c, 0x4013d60220483e44294073730d318d4123fd3ff0eb8150004301651833e381400001e7477ba7b97367571b52ac11a0145597dd54c33677d4067107b171d7c605c2143da73479501c0b94220817b07994097b83b38017fb7227208023290d3154, 0x1e600001e7ac3f716371023a1643fd8164301eb1e64267ab55f1537e92863ea19179f8170003fd3f71524263ec0eb3f30cf3e53d22d77e97f681600001e1637108017fb2393d68140220488153e47f73730d31547a04127fa3fd3ff0eb815000, 0x8197f67ea79b7b000005f1fe7303f23fa42307e40a78d3e51534267840b83cf1fd4092593d61eb4303d141042f0cf42878a0f08190003fd3e11828180001541523e93e900001e7ac1637157101f520d4308141e655f2652862106043946987fe, 0x7ee73516371050123a3f707d4007b01eb7f87927a581700001e07d0b93fa0b87ee4263d41540d27923ea7b000001e7b91f054c1637101f520d71d8157137157df3b48005017227218171e63e94263ec8180eb7b00224294072da1e60004267b0, 0x1648164303ee1eb4267ab1124187a13f981a00001e1637358177147157f91a418440581700001e7362627471f033675777d10a1637101f54062ac7ba7c606524451b20d11a0145597b91b57dd8021e67358177147157f91a41844051e600001e, 0x1e3f716371023a81a81c81d40081e1648168160000227958183e90eb4268197ea81e0007951eb1914267e93e981d0007954301913ee3e33f281b81c0003fa0b87347961eb1917893d40450d281b00001e3f716371023a3e44224292d72da407, 0x52b3ce14e1e600001e05c7340b97471f07107ba7b97367571b511a7157b87df4ca75e81e82000001e7471f01637101f520d7ba7b97367571b511a8178157137158005018167df4ca75e81e81f00071d3b47223b381a81e0003a938069881a000, 0x1e600001e75771e20910a1637101f520d7367472ac7c677d06511a0143e73365597ba7b971d1f022d5484fb24426212351b4061e617581f05c2143da73479501c3d20b94220818203b38017fb2397227208143d64091542028034044072e0046, 0x7577477361ee5492442628217cd8220004ec7d80cc5ed8210007577472ac7c677d10a06511a1630145591621f82115737ce1e616200075771e10a20d7472ac7c677d06511a1630145597ba7b971d7361e64e924428e17e51924f6467de7c7807, 0x7de8260007577472ac7c677d10a0657ba20d82411a1630145597b97362a118a7d47de5582f41ec5731e682500073682351b0d828e64682400052a51b28e8230007577472ac7c677d10a06511a16301455971d7361b51e624f1ec75e0e20e2000, 0x7ac7477b911a1630145595481f07101f571d23620d7363e73367c17577b17ba1b58267cb28e61a82757f0d87dd82805c7347950b942206381363b7fb2733d68280007ac16371071d8178157153b450158f3f727482800017f1a25a2827000519, 0x7c15593e733616282271e1e60e21ec8258072490e200016282582882500074711a10a1630147c17577b12ac7c677d0658282441ec4ec1e67d80cc5ed8280007577472ac7c677d10a0657ba20d82411a16301455917e54982805246582800001e, 0x7577b111a0145591627b971d7de8285ec54d7c24ed81f8203293b372281f00071e8258280002ec24f2108250007477367cb28e5fa4e91f01e60000f67bf1232945e64cc2091674fb1620007477577b17ba7b92ac7c677d10a06511a736163014, 0x7577362e620323f7dc1714c916320d7100141f51625fe4ed7c257100001e7477577b17ba2ac7c677d10a06511a73657116320d0e27100148242e62031f555916281f7c71be1f05fa26226a5580e200001e7477ba20d7362e62031637101f51e6, 0x655710e211a71d73624428e17e54951971e24f62f4cb1980f63361638235e10147de2711c85588290007577472070dc71f1ee4e91712445495710007577472ac7c677d10a0657b97ba7b10e220771f5711ee4e91712445490e200001e06511a, 0x2361f52a15ef2715581c81671a88270d82f45077dd1e00847227213b33a97156d96987fe0ac0838144611508130003b43aa6da6990840840007ac5ef7347950b942206381363b6442731e03d61e000067c57f8278270007577472ac7c677d10a, 0x1a210b4d282900001e05c7340b97b87df7df00001e1637101f520d8178157137157df80050181682700001e7577472ac7c677d10a0655710e211a71d7361b582951b62b4e93361ec21c1ee17e59a71e24f0527cb1754cb46546916320d710014, 0x79501c3d23b38012390b94227227208144097fb0813291543d680320240740e2e063452b10b2e000001e20d1637101f55e971d7dd82705c2143da73479501c3d20b94220817df3b38017fb2397227208143d640932915420280340e4072e0634, 0x4ec7df00001e7ac7577472ac7c677d10a0655710e211a71d7361b58131f015d4c954816320d24426271001482462b1f53365e95fa0d82f48291751be5732e04ca75e26524f6185511a27df00001e20d1637101f55e971d82705c2147df3da734, 0x2e024f4d37607612e00000e90cc5537fb00001e1f41f57101f40007757771f41f40000e27577472ac7c677d10a0655717df17119462b7df00001e7577472ac7c677d10a06557111a7df0c112a4cb16320d7100141f512e5ef4cc2441ec16718a, 0x7101f55fa2e07cb33662f2e00004c94cb12a82700017519862f8240002037362e60657477571b511a1b117119423f1f015d54c7bf2e04d64d112a81300015d1f054c7cb62f7bf7ca71d16320d01464622d3457de5995c32ec18a0ff4fb12e7fb, 0x2ec8285fe7cc7c21674ed0c112a12e5e90d44fb44f2c22397992336081f50000d42100bb0d400077b72a7787765484cd0d40d40001630147ca1f015d22d82912a12e4fb82900001e7362e68248132030657477571b511a23f1f015d82716320d, 0x2445570e20007577472ac7c677d10a0e27df2e02448132037362e606511a1630141f51c87cc55820971e1f80cc4fb1f500001e74775711a7361b52ac10a7c677d0650e27df2038132e68242e028e62f0f620d6468291637101f501424471d7de, 0x4a05e27b110a0007dc1f554d5fe1987c70e22948070e30007767780e30e200075777d7c67472ac73610a0657df2e62031f40e22070dc71f23f7dc1712441f55575fe20d0650007bf7c24ed1f500010a1f47df0e275777d7c67472ac8132e01f5, 0x2f412e4cd2440bb7bd8081942a15734ec16720d0007477ba0c15495e11944cd0000e21045e90c72e00007767770c70c700077677a1041040007362e675774751928e4e90f20bb5965e27b120d00011a7577477362070dc71f0e32e65710f20bb, 0x7ac11a71d2557100657153b47227213a96983867fe1df0e51064124212561df0004303ee1df2c169d1df0001031a24d27df0007471f07577ca1ee11a7ba12a4cd2e00bb01412e22d4fb7bd0007362e61ee0d820511a74720d0c17ba2e0014, 0x141a871006571d3196371df3b33208017227203c53b43aa6da69937b3b66854301e41e13fd3ff0e40e40000e51061456856850006c480537b37e68969639637b0006c46d76c58083a73966c86956d637b37b00068c69939b80800005e320320, 0x62b7100143361942f422d7cd4065734ec1be1a85618220ff7df6181f72650d40e45a263817f2cb1df4d23b38017227203c53b43aa6da69937b2cc14172b14100071071d7153b47227213a91df6987fe1df00017f2cb2ce4d23ee1421df00011a, 0xe262b7b70141410007577472ac7c677d06510a20d11a2440bb1417b16850140e21045ec1410007477577b17362e61ee7c15592f422d82118a57368500001e7ac0bb7362622447577c677d0657472ac10a2e620d7bd15d1f01ee0d811a71d2e0, 0x7228130007477ba7b97362e617124428e5485276d60007477577b17362e620510a0e21046851631815cd63833624460f6950007477ba7b97362e656e5501b15275617cb6850007362e67577472ac7c677d06510a11a1ee20d1415495f2171194, 0x2dd4143ee07c10642c10600001e5a263720f8290007362e67577472ac7c677d06510a6d663868511a1412096950142f47c17107b17ba7b90d871d1b52495ef27152726f7cb2a10f233619417e61a7dd55805224f7df4654696371e01df0843b3, 0x1f77d27d20007ac7478131ec7572ac7ba7c677d06510a6d60bb4e91f073626211a1412096950142e63e733640622d5596386852f47c17107b971e0d871d1752a18027df82917f55f2650d41df8013b310672282a0007ac17f2cb55f7f7287795, 0x52b7d21037d20007ac82a11a7577472ac7c677d0651412096950148131ec71e0bb7ba10a6d64e922d4fb0cc1f07362622e63e73364065596386852f47107b90d820571d8027df7d217f55f2650d41df8013b31067221060007ac01e59d20f, 0x4e93e75591f022d3364fb4060cc82a1061be7d217f2cb8027137158203b450172272121024f81e3a959558f4ca6983bf39e3866b876910600075e2102100008017f78020001847f705c01c7af1074057f700001e1842dd3d63ee7990227f9184, 0x525cd2714654487df0835ee4c228624900001e6986d975771e2097477361b51ec0bb5592100524444480834c249e7994ca0007577472ac7c677d06510a6d673611a1412096950142f47107ba7b971e2e60d820571d1b56856388132621ec0bb, 0x6957103b310605420c10a6d67360142f47c12e60d82054ca2490f262e5e47d424900001e7ac7577472ac7360d82e67c677d06510a7b97ba20514111a20969501471010620c05471d3b34ca2496986d93192f47c17b171e3e755917e336548557, 0x71e2092e60d82057c62ac4d776176204c80e76449643a7676858107343fa0a10530353d96397d26968136390007137153c43bd68970a39a8130007693877d20007730940923d93d900077409868500001e11a71d7577472ac7c677d065141209, 0x7477c17ba2e67571561947b762e5192a163900001e7577472ac7c677d06514120969571010605420c10a6d67ba7b971e11a71d7361b53b37153b47212493af3a975e6a738668b6391751b15270d42490007477367571b575e76080d713811710, 0x14171e2097362e60d82057472ac7c677d06510a11a71d7b97b16957100147c16d610620c2497223b47153206390d40524488130f23364375cd08479501c4221071060003e719c0bb8130007477367571b575e2100d40f20bb26f0d40007362f4, 0x7ac01e71071d8188013b37223b43aa0843da73401c0af14c46e4c31fb49f20c81463881800001e71071d7137153b47223a96d96986950837340ac46e4c279949e20c6388141483fd8181648180006987fe69500017119462b24900001e757, 0x7c677d06510a7360d82e614110624982a0e22e01046330c11f01815277c75617cb10600011a0147362e60d820510a75774782062b24428e2eb0c152782a00075771e20910a7477361b511a0f233621005244843781824428e7db1f015d548820, 0xc11810f61e657e82c14100074773615d1797c74ed5197c254e82c00010a0e21041417392037477367b97ba1e664618157e55719826282a82b0000c71045e782a0007477361417b956e18163864628e14100073667c6773361410007577472ac, 0x4e97c724428e26f1f554c82d0007477c17577b17b97361b11945590bb26f61054c26a82b00010a7577477360e21041411b115617119482b7b97b157e5ec1632095c21410002e05961f082b0001040e210a74773614120373982b8242e063367c, 0x73479501c0b90af42214c46e4c31074307ab5cd1657e223901682f00005e31c31c0007577472ac7c677d06510614171011a71d31901418a10a82d0f282b7c17b17b90d44fb0e90e45ee82e00082b7477c17577b17ba7b97368132037397b7162, 0x3b332072208479501c42210783100071071d7137153b47227213a96986953867696ba6b83be6ba00077405e04b04b00077409109100001e71071d46549682f7153b47223a96d969808349e4c279983000001e71071d8013b37223b43aa0843da, 0x82880a5ed7df0e95a24fb7f38067f300001e7577472ac7c677d06510a10611a14101482b7b973654c2625482037ba7cb1f522d7ca26a5585571b582d0f27bf7dd7c23367c17b171071d20c0545cd7df82e71e5ed31c80d83009146443a04b6ba, 0x1482d0f27477ba7b97368067cb28e1e646920381880a00057e6467de80600001e7367577472ac7c677d06510a10611a14101482d3360f282b7c17b17ba7b971d1b554c7cb7bf7c226226a1f57dd5575485587ca22d20318a8316467de81f20f, 0x7cc26280a00001e7367577472ac7c677d06510a10611a14101482d3360f282b7c17b17ba7b971071d7f31f02710e320971e0d405224f43757f80a20c05446e81f4e924428e5581f516761a82e1a27f300011a7361ec21c83081f00010a11a141, 0x7577472ac7c677d06510614101410a7367ba7b182b82d0f23367f315a1be80a20971e8074cc7c70d40cc1f05fa5582620d400001e71005420c11a0147477c17577b17b910a71d71e0d405283043744882f7154ca3b43a97220d40007577365e6, 0x7115e04a107110851a1e600075771e20910a4ca11a14101471d7477361b521005224f4371e67cb26a8065581c81e600010a4ca11a1410147477365fa4690c12715581c880628e1e68182031e60007477362442621ec0bb23f5fa1f04ca00011a, 0x5e036f1083703e542a2da1e600001e75771e20910a4ca73682411a14101471071d7471b55571e60f21157395e162b80c0c11f02713455e328e4ed5585e426f6462231c80e98067df05720f24f59f75e80d7604d72cb05a76180f80244e7153b4, 0x5967ca22d4fb5997fb1801800007c677d55226f00001e73610a82411a14101471071d7477571b520971e1e61561711942495967391f015d22d4fb5e954c55010c12312e7cb5997df6468062ec20f24f80d7604d72d276180f8027137153b4711, 0xe35af0c12bf5e980244f2c279923360818000011a7577472ac7c677d06510614101473610a4ca0d41e65f273926f7dc64620362f3363455fe26a6100ff1801717cc16718a1c81b52107bf82471d0e912e0e31f05e97df8292bf1df8027f3000, 0x54d2627c211a1410147577470e35ae4cd2035961715577cc7de1c80e300001e7367577472ac1067c677d06510a0d482411a14101471d1b54ca1e67dc5fe26f5f262f6467c226a2037393363456100ff1801717cc2101c816780620f7f34fb7ca, 0x55821018a0e40e400001e7577472ac7c677d06510614171011a71d18031920c73610a0d48240141b57dc54d62f26226a3363456100ff0e37ca1f015d22d5e160c57f2034fb0e97fb18a5991715572101a25ea0e41e600073610a7dc62f336824, 0x43b2c23b37223b43aa0842874c32c20007ac71071d7153b47223a92866d96984c20832c20007471f07572ac7c677d06510a10614171011a71d1803190d473615d82454c2627cb62f33660c57f1a25ea01422d1e671e2095e12034fb0e926a1b5, 0x60c34571071d18031964726a7bf57f05420c1b57de1a25ea2550e417159918a2c275e80d7604d74c376280f7647678104ca3b32863d61b718968b5aa22e0e40007ac71d7227203b42873ad69956c1b84ca00072a51c4c30007ac71071d0524a6, 0x7c677d06510614171011a71d1803190d410a5ea2554ca3b32867137153d63b43211b768668b36f37068542a3fa0351890007ac01e11a7577472ac7c677d06510614101422d1e671e2090d41f073610a15d82454c2627cb62f3365e12034fb12e, 0x80d7604d718a76176280e80f7647678101893700997227203b43ad6da69926d1b856a0990007ac7103193b37153b432160b26d6ce09868b6c71b726c3d60990007747730980993db0980007ac71d4ca2863d61a71b76163700007ac7577472ac, 0x57f54f1c826a5581890001561711945960e40007ac7571e671e2097472ac7c677d06510614171011a71d18031905473610a0d48240141b51f015d22d54c57f7cb7bf26226a62f6473363455e160c2034fb0e90e455746c46e17105259975e, 0x43718933662f7cb28e46981823f2030990000e411a0147577477361891ec20321c62b80c2eb28e0f60c14ed1890007477367571b571e0e421005246e20982411a0145965bf24428e62f6470f63452c218917f1a25ae5ea2232714fb5ee0e9189, 0x80c2eb54928e3450c11f027171e4ed5e421c31c5bf80d05246543b1e67223b381a6ba0990007103b408471579501c3204221071e600001e7577472ac7c677d06510614171011a71d18031905420c73610a0d48241b51e620971e0990e4210052, 0x5c3f74141a557e58371f10a0007ac71d0c771027e3191e67223b381a7156ba3213bd28331c28060b10600071e0ff12a1f554d7c90d400001e06511a71d75777d7c67472ac7361b510a1061417100140d482418020c0990f21157390bb24962b, 0x1800007ac0c771080271528371214100077406f06f00077409c09c00077403403400046510a43b4697bf10a0000c771071d10610a7223b408471573479501c0b942210710a0007ac01471071d3b381a3a97156ba6d96982832800835587341c8, 0x9c54d5497bf7c226a1f57397db5ae5580dc12e3451c81676104fb06f2325af14157e31918010344a2c23b33202827224133b43aa1076da69901c29a06979d06f00071071d7153b47227213a92c26952c20003682ce42c2c20000c10dc7ba5ea, 0x7361b55965bf24428e0d406f80d2102807394a05588241c81a85e431c57e64625314106f00073628e0650990c77577c67472ac11a06f15a1988077db06f0007ac01e73628e24411a71d0990650c771027e0141f475777d7c67472ac10a052034, 0x6f3360f20991f406575777d7c67472ac11a1ec20321c1ee57117e5c971e82405210a0d400011a0650990c701475777d7c67472ac73606f1ec20321c1ee2eb71f0c162b80c28e0f64ed06f0007ac11a0650990c70147101f475777d7c67472ac, 0x20911a0c70147101f47477361b517e59a5c928e5965a30f22532107d614105256e44444810617e0007577477363363455962445e42eb27117e0004a05710d400075777d7c67472ac73606f0f23360d423f28e59a62f7c215a71f54d06f000736, 0x7472ac73606f2050d82e62f40d420d17e1ec3700f262b2eb28e0c151906f0007ac75771e20911a71d0c771027e0141f47477361b521005224f4484373681c81be1a85480c12715e45ee3365c91067df56e3700004cc5580cc3680007ac75771e, 0x260007ac01e7101f471d82805280644444805404b17e6ba3b33202827227983b43aa08449f3db0007ac71027e17e7153b43212833bd60b17e0007ac27e3b33202823bc60a17e0007577470f27390bb2eb0d400011a0650990c701475777d7c6, 0x3d63b43aa1e46da69943037b14c1483fd3ef18202600071071d7151df3b452b7227213a96951424303ee1831df0000c70140e971071d31917e0267156ba81e0260007ac01e0c771031927e3b332028260660a22e3941463e43d14fd026685436, 0x7203d63b43aa1e46da69943037b1481da3fd1820007ac11a0c70147471f00d422d20715d7577ca71071d7361b55482e620382454c7cb7bf7c226a62f55833634518a5c35990ff2104fb0e912e7dd3db0265836462531df8013b32821843c5722, 0x1426950ca0001421db4301420007ac01e7367bc11a0c70140d471d71027e1f47477571b554c55f2e662b56e6383362536181415cd0ff2101827153b47227213a969869533f1db4300ca0483f57ee0f00ca0007ac0c771071d8013b32823c5722, 0x141f471e2104fb0520cc44444817e1da3b33202827227983b43aa08449f1df0007107156ba81e1da0007ac11a0c70140d471d71027e7477367571b50ca1758241be0d82e62f457356e63871e2104fb24f12e55117f18252b7153b47227213a9, 0x77d7c67472ac7361b506f7ca1f015d20722d0d40262442621ec7bc0ca0543195515fb0d82e62f462b3361df5737cd7bd1be4ec7dd8090cc0ff17e2101da3b332028218241360660a22e3941463d14fd6850634710260007ac01e71071d319054, 0x7dc3365e68221f52037ca4fb0ca00011a0c70147477c17577b173626a0c61f84cc1be54d2e63e757133682217e0003aa3b420905243749f0844967c215a4690ca0007ac71031928017e31c06f0007ac01e11a71d0990650c771027e0141f4757, 0x6da37b7577472ac7c677d0260542823207980ca71e3197b90147362f47b60e931c7dc17e6b86471be31d2bf57f4150c83fd72b1870c800072a77b4cf17e00011a0c70147477c17577b17ba7101f471d7361b52100ca17e5ed2f47b62110e982d, 0x1e7ac7577472ac7c677d0650990260c771005411a71d3b37222823207980ca71e3b40147c17b17363aa6993810c85ed26a0c62801f817e1be54d2e63e75718223360c60007ac01e11a71d0650990c77103b37227203b43aa6993833818013c5, 0x2097ca20d0ca0007477577b17b911a71d73682d3360ca80a71e24f3682442621ec23f5fb1f00ca0001be57e1e41de4303fd1480ca0002f47b60e917e1be57e1e41de4303fd1480c80000650990c711a71d7477367571b506f80d1da0c60c6000, 0x2823c57227203d63b43aa6da69937b3813836b80c80ca71f5715ed2e626a54d7c90c80007ac11a71d0c77101da3b37223b43aa6993817203836b88013c56da37b2823d67477577b17b927e0141f47360ca2052e66d63e756e6383362538025cd, 0xb50007740b50b500005e3111870002110e905a44e17e0007ac74775711a0c70140ca7c17b17b97107365ed2f482d7dc33664667f80a2531411be57e1410007c17b171f7b65ed0ca0007ac11a0c70147477c17577b17b971071d7361da8013b3, 0x21028071e1410b50007ac11a71d0c771027e0147570c828014120971e05224f17e0b57153b42833bd72260b3a905c1de70a7344c60b40b50007740b40b400005e3121de0007ac71d24f05228027e3b32823bc7223aa60a0b918773470a4c50b5, 0x9608a43a0c800077408a08a00077409609600019417175774755963973982d0b50c600077a77835334e2fe30367a0b500011a0650990c70147577472ac0260b50f27398130260007ac0260650990c771075777d7c67472ac7361b50c60b580d, 0x572532ec4c37fb24f4d70c847017f52b18480f7c21f47153b42837227214c832814205c0ac6954173f779926c18549842903714200043b46f08a1840007ac71d05771025327e8013b32821847227204c73293100b942941542741725d141000, 0x47017f1417151423b42834c805c08e3f76ce18522f5b90c800001e7ac7367477572ac0267c677d11a0650990c70140c60e41f01b115d2072492e654c7cb7bf7ca22d73915619462f3455c30ff4fb12e71d06f57e64671027e26a17159918a806, 0x1e75777d7c611a0650990c70140261711567472ac0c60e422d1947362072492e61f01b115d54c7cb62f34559918a7ca7395c30ff4fb7fb12e26a7c27bf71d71027e1b506f57e6468062530572ec20f24f4c37604d776280e80f7647678100c8, 0x7ac01e73674775711a1b52ac7c677d71d0650990c71f47100140261b11561711940c60e47ca1f015d20722d2492e673954c7cb7bf62f3455c35990ff18a4fb7fb0c880d1da05224f3b328244443b8067220543203b43aa08449f7980260007ac, 0x3da3d01fe0472163e03e54161fb14200077b3f81410003fe0997891913d626105c0c81693fd3ff10e2164121ad3773d44350d107c3cc42a3d80c80004023e110e0c80000997a042b0c600005c0b80803fa43507f09900001e422405735065000, 0x3ed3e01423fa0b83fe05c43504841307c07e43079942a1913d10470d17a23d41840003fe05c2e50b93f204a4350484133e03ed07c4303d026179942b0c61913760c840143340d18c1af1423fd3d40cd1420004307e618c3fd1413d3217153046, 0x7e41440f3103110007ac01e1fb31000001e73530300006541320d2fe20d0007ac2592fe0000651df20d0001420483ee1df0000651421840003fe05c2e51423fa5053e03ed18442b42007c4357ee0ee1420003fe05c1847f57854301840002e5, 0xd0007360054a000070b70c43349f0003b03b270d43300031131d1140f04213f80003d63db0b97f87343fa4303e378f0b87893351120d14113e70007ac01e1fa3db00001e7ee31d0006bf6be7d231200006518420d7957e90b930305c40d3fa, 0x78f81c1eb2ad2b57893354143f73d449f1121532ac4203fd3e100c4a000d4c37007b42b774d17a2ae68e74e4c574f4c668f75130a7526db76c4c82fa1c15814ca00039176c4c800076976b4c60007d23886c04c500074974c74b4c300074700d, 0x3de51c00072a77b3de3ea2133de0007ac25a4fd0003110b973405c3fa31d0264ca7854301140f07f54342ad1fe2b507e49f4022ac7004cf2b868e68f4c54ca0003a73a67014cf0003110b93fa0b873405c31d0263127e93e73f84303ee0453e3, 0x28b56c00001e7825710003f756a3fa7344014293ec1eb4fd04743072b4270eb56c0003fa0b87340653104267b03d44292600d24fd04772b4271520ea4303ee51c42055956a00010e1533e01123d107b3eb42a78c18c3d40cd0473d355900001e, 0x60b6393ee42c11460b0003037f561663900031d1846162e33ed42b1126160000b973405c3fa42a07e41431007d41879261600007c7915aa4263ed19060b00001e79d5aa0003f73107343fa56a56c30331d57107d0474004071eb7e93d67f8418, 0x5747016c63823143a438d71b7073ad6bf0007ac01f01f00077777901f01f0003110b931d3e773401505c07c4146be0003d63db0b931d7f87343fa43005c0b801561605f7875714167e301500001e78b6ba00001e78d6b800031131d73405c56c, 0x6b86ba6be00c4a000d4c33fd1541120ee74d1ea4303f442074e1b018c01f74f4214107517526bf7694c668f68d30a1cc4cf2ae6db76c4c82fa1c15814ca00049f7c62ac0264c568e4cf2af6c468d7006966dc69c37a1b92f23a83c33c46db6ca, 0x4123fd3ff0eb7490006d60163d07e20b74263d40d17120006d670b70c0653e43f91143e370b0002fe0223ee70c0004043f92fe0223ee70b00001e7996d60003110263120b930331d7343fa05c4ca56c60b2ad05f1fe49f5aa4095714072ac07e, 0x18474c3d63db0223e41543ed7f62e38034077670003d63db2fe7493e44300d31541143d53f54266ba0b740974b05f4fd40e3d71af1ea1904203ff33374c00001e74b74b00078b7894094307a720274b00070b1846d63e43f97121140d3432, 0x1e7987910000600653e478278d7914303e31eb7a142611278d0000653e478278d0601541144264041eb7a779100070b43011420240478d00042940977378200001e2147730000653d674c7493db4303e476711442c4044212020607e1060, 0x3ea19116b3d63d40d17cd00073405c3fa7ed0227ea04742672b1520220003d63db2fe70c3ee31d7f87cc00006006578d3db7a97914043e34087941b07aa41779b7cc42678d0007ac7bd7cc0001523fd40440837725a72b2e418d4204000ed7bd, 0x78e40842881b1df79c3cf18f1ae2184201df00001e1df1df0007843fa1547963d173579941779c79a1df0001df0224303ee2e51917cd3ed3cc1120220002e54031423fe05c3e03ed42b78407c07b4144233fa1fb0470b872b1521534303de3eb, 0x79505c41781c1df07b3d842c7ea7ec7d60492603d47d60003ed42b1117d60007347e931005c3d61df30331d7b007d1eb42842178f40005f79b79e1df00011410f40d79b00073405c1df56a42979b05f1df00020d3d63103fa0b873405c02281c, 0x7550007ac27327300076968f68d2b87540006d575275300075075175275375575475000074700b7e60003120860876c27e30007740870870007740860860000b920d07b42b3ed1127e10001911ae4303d572c7de00078d7d67d600031170c7cc, 0x7c600c4a07e600d4c374d74e74f7517507527537544c568e4cf68d70037a0312b12bd2736db6ca7012c60357556dd7563936d92820ab4a246e7ee16348a2b100001e7ac1ed7ee0007ac2822820006dc3b13ab6e875639e39d70a75600001e22f]
private def sub_c_0_2 : List Nat := [0x6820d80a00039334c8038090003953946e08030006195cb7c25cb00074700a80200019118c3fd3ff0ea7f30003114ca7d67cd79509902204a7de7674303d00c818c2e53ed3fd05c3d63db5597a23d40cd3d37e11533eb0267e331249f77d2ac, 0x2736ca7013827556cc5cb1980f634580980c5626de7cb37f6c269e80e3832b43a36432117d859911b33a53b2b400001e22280e0007c62be5aa15379503580c06943b48213b80c0003958036da80a2ab3b743b53b13680c0007761361360000b9, 0x73600653b0003112b14ca7d67cd79509902204a7de7674303d00c818c2e53ed3fd05c3d63db5597a23d40cd3d37e11533eb5aa3772614123ff21610e7f302631200c4a080200d7542be77d7c64c568e4cf6c468d70037a29d2f23942bd35a, 0x14014000053b7cb7c27bf4ed24c77c0108185078220cb0e81865518280005af81f4f07c03450e81095a263721182200059d4f010981f0008131668180001f620e5518130007757771f61f60007cb17915d1f581000075700e80f000757010010, 0x8300007792ca2ca0001f482d82f00020b16355082d00053b7bf01026a7cb7c277c8287b682d82e5071be1661f620e5548280004d21661864f082e00053b7bf01026a7c277c80f1091400cb0e85ee5063457c12355ca82d000775235235000776, 0x675d75a75b83200074774874800053b74a74a0001098308300000cb0e818083000077c01080f53b8108282071f022d81882f8301091400cb0e80bf5ea2ca8317c15a28280007792d183100053b7bf7cb7c277c80f82e4f01982ca0bf59c104, 0x31249f81a3b38390008373b48380003813aa69983700072a77b4dc4dc00072a77b4da4da0002632e75ef83600005e2e72e70007ac26326300015d7b959a83500077a36b36b00077a3653650000c17ba0dc5e98340001f40c10dc82d833000759, 0x13301c31d05c4178410006cd6fc6253393a70686cf3fa06604d6786780007ac2682680003123803886c138183f84000037d37e6ec83f0007ac26783e00083c6a083d0007576a183a83c0007577d26a183a76883b0003b03b170e83a00074a748, 0x6ce70f27a4c062606984500049f39539470f8440008428438420006cd6fc81273479506806584300049f0983946856ce70f73406927a05c4148420007ac27a27a00074a74831249f76376576683b6c083d83e8403883d66d06c12686781ce426, 0x5724f5ef44a8398418425ed5526258443946ce70f6a370d83c3886c12686260691a13d71a100074a74831249f6fc39570e70f4336a17d26c083e3d66251a062500049f8428456cd6fc39570f2794bf6250688420007ac27927900049f844394, 0x26a8280dc7ba0c12e01a12358181661f620e0bf1791c85542ca6472f41a100077c8288300dc0c180f7ba2e053b7bf01026a7cb7c274a74831283275f49f4f01862542ca0bf1f420b16383383417936536b8356461801982f48364da4dc8382ec, 0x2f46806980a6d425100002683c2c64c56a28280003110263122b42ac83275f24c2b14ca7d67cd79509902204a7de3d62617e36250313942bd4c54a46a383e4a400074a74831249f83c83d70d83b39476676176376562500077c01080f53b7cb, 0x2b549f3fa5aa2ac07e7004024cf75468e4c525100031179505c4ca7d62e50267cd0223ed09904a7de3d67673db4303d00c818c3fd55910e5aa7a23d40cd3d32b12b424c1792ac53b1a14a48286a070d7d22512c96a170e36337a39561b198560, 0x8424260ea4112604173db0d13e42b40000ec4a41908420004013ec1eb0eb4304a400077305c0ec3d20ec0003113771ae42611210e16a36300031172b3ed1520ea4304201b011210e16a2b400076d76c2b10004ca7d60267952512ad3f205f1fe, 0x1fe1547934301eb17b1698477123d779141740e3343211ac42d30a58a1e41e16e417b00001e7ab8470006b81533e53d205f8460006c86da3988450007d269b6dc6c56cb3633843ab39071a8420003c33c56e436300042706072b2b43630ec429, 0x4ca2510607d67d24c56c068d4c66c168f7544cf2b042769769d3a069b7717702b176e2b42ad75275384237d37e84517b4261eb43072f0ec0eb4293f505f4fd01c4170d317b0003fd3e13ef72f7fa0b772f0003632b44270607d68463fd3e13ef, 0xb978284b0003118484ca2510607d62b68464297823fd7733db7a97aa18c43084a0003114ca2510607d64261ae8482e33ed4032b684978284800001e1fd8490002514ca4272b472f2b60ec4298480000263122ac00d00c4a04c374d74e74f751, 0x42b0c63e43771ae35a3db7a984f3d479141724e0d228c3ea41572c4120ed2f28508513656225d41f424e0006245d71f68510002e33233c32d964285000001e22e84f0003fa02204742984e00073401c7e184d00084b42905c84c0007347957af, 0x7aa1ea1ac11279343042d4206bf17b0005aa77305c3e57343da7953d78470b70654098490813f618b3fc40443018e3f60003112ac02617b68e4cf7003a870184868d76937a6ca3826c47e600c4ca2510607d62e329d84a84c84d05c84e07b7e1, 0x3db7a970e3d479141740e39527a28c3764b561b80a0696d417b00077409f09f0003114ca2510600263122ac00c4a000d4c374d74e74f75117b68e4cf68d7007693a870184824e4272b42ad2b68467525aa4297823f63fd3ef77305c3343db7a9, 0x7d91634ca61b0001794b54ca00015d7b959e4b50002ac17b24e2510006fd24e24e0006fe6ff3a624e0003110264ca7d625106017b49f8021a12ad2b484c2e382884d6a070d05c84e0477d237a39409f07b7e16a142b0c63e44333623771ae, 0x6ff55e7be56119f1610267360e210454e61a5ec2e633671f56e5971568480007476bf7577361c415d7b95610e477e7be6fe2e00e271f54e5722e66ff0007477364cb6fd1156fe0004d617515a1987db6fd00024c17955e6bf000777779252252, 0x7577362f40262e663e71f0bb0f262e7c15e162b24c8540000267577477360dc12a0c17ba12e54c5232e60bb0f25e18530000267577360d80f61151232945238520007477362521816bf6ff55e1f00c18484d10d811523f4c915684a000757747, 0x5f37ce2097cf1675615a13707b18570007363363457d385600001e20320431220300005e2042040008528534d10267577477362052e62f463e71f20971e8544ea5231ec15610c0cc7d05487d354b7be1f03361677cf5a15617b1370855000747, 0x7b663e8590008558528534d102675774773685754c71f7b685863e2034ea0ff2945973368570001f216154d85800002675774724c1f023f20315685685771f7b663e8570007367471f024c23f21c1561ec2032717577be85202629452310c0e9, 0x23f20315621c85985629452310c0e963e7ce2097cf1672105a124f7b157f67d1a267c5c920c85700001e20c20c0000267577477390bb0f285954c7be24c62b82b19c19c0000267577478558577390bb0f285954c7be24c62b82b19c85500071f, 0x7b14694653705061f423620c5071e00847227213a93b37156986d90ac7fe08381446115008300001e23623600082037037000002675774773619c85754c71f8598582034ea0ff29459733685700019c85511a71d7477367571b502624c1f0271, 0x8598565e52947be3681e00000267577362e62f485457320971e4ea5237ce0cc1e000011a84a01485271071d7477367571b50268538558572052e62f485485963e20971e4ea5231ec15610c0cc7dd7d054885654b7d37be1f07cf1672105a1052, 0x5a55231ec0cc5487cf7be1f03701ec0007577471c415d1c81e01e00000267577477390f285485919c1797b962b19c0007367cb17528e02675774711a84a0142a10831c415d1797b91c81e07390f285962b0830000e41e002675774723f2031ec, 0x7577477361ec1798572f463e20971e7d04ea1561ec00074775702611a01485971073663820c1ec7c17b17b98572f463e2095a55a11671f87ce1ec00071074775702611a01485963820c19c85273662b2493361e08538578232052f463e20971e, 0x71f33663d5982032490005a063520923f0000267577365224f37390f21151f21617da5981ec0007477361f420b1636ff54e84855e0d80c14d11e00000837367cb17528e74711a7100142a119c1ec2e68571797b91e019c00011a01419c710026, 0x7571e01ec24974712a77e3700c784837000021e4d13700007577471c417921e21e0000d80f62942490000267577361ec7d91045224f31151614d61ec0000267577471ec0e224923f24c1f07b159e1ec0000267577477360c70e223f7b15e9617, 0x7367570830bf19c24977e71e0ff4ef1e02051ec00085854d5a07c61e00007360bf0830267574f35302098580d819c00073674775702628e1757cb08319c1e01ec71e0ff12a2493707d923f5a07ca85846120508300020b0e2506461000736, 0xd87bf82a7fe0000087bf77c2490d800c2527d054c71f7d38582ac4f37da0002070dc4f17d300024c1f42527cf7d00000c11f04f17cf00077c00c0084d10c10dc12a3704d650b1617ce0007c27bc37000000c0081f420b8334d10d87bf54e28e, 0x6a90001c419f7c61611230d80f67bf2947c363015a22371f54c4f40c124c1f083184a64685200020b0e24f184a0006bf0dc71f55e4d17be0d88235e619f8480002070dc71f7dc1f554d7c98207b182300019815a17582459a2078200000e20f6, 0x3987fd6e03938550006d571d31272272181a3a93808533c63bb6c06e37697d237a3826ca6e18543c13c469c8556cb3936de3b13b07078540003a73a66f58550006896966e23963936de8540003c63c87203c60003a938069e8530003aa3816a9, 0x7203c73b76c48056e185a3926cb6e23963c269c85b00085637f6cd6e039485a0006df3ac3976cc85600072a77b4df4df00071d31238081a3a96c06c23b36a97697d237a7218543c63bb3823796ca6ce3a76896cb8558056de3c43936e5855000, 0x2733943b039661d6d96cb07485e4b78604b700008e85f8600003da73479506508107b02802a42c85f0007740280280007fd6df36339285e0008056c468969639685d00071d31285585b72283785c00071d31281e8543813aa6c26c169f380388, 0x951d379547a3d70601963106104917ee47a00071d3127227213b33806c068b69876937a3826ca6db3d961d00077523723700000c0c17be31271d85505272272030f3813aa8378383c73b76c16c269f4df6c480538885c85a85d3783c26cd69c, 0x4f31811f800c22d31271d0b947a37908d02808e8606c25447af79501c38038a7827e17227206cd69f2aa3c73ad6cb8053a86cc6c63b62aa00072a54454400077408d08d0000b920d57e31271d6d531905457f44b44d61d3813b46c268c699086, 0x7ac28786000001e7ac1f71f70007740b10b10000134f42116360112374f318157e00c22d2aa7343fa08e02c86008f6d55aa6db05407e44b44d05309267e67e00031271d08e02c6d55aa05444b44d06d61d3813b468c8600000110134f4237, 0x5ce8051fe03a42a4990007ac27427400073405c71d3803787226cd0b12734bb1f786049941730349900073405c00c0110134f42374f325218155e0c157e5cd36b31271d67e37946a6c20543803784df7226cd0b12734bb1f7860499417303861, 0x31271d5ce3816c07216ce76937a3828122746ca44b41407c07507e84542a80503a86200071d3803817225ce00077408208200073405c3fa00c01125218155e0c131271d46a0544df4996c26c038176937a7216ce3822746ca41407c07507e845, 0x71d6c23807223b468c6da09586400001301136b73405c3fa00c27177c7be31271d8626c16c23803787226cd0b127339d3d64c786386061046741441719607c07e3031848648620007e942c40d3448640007ac26586300073405c3fa00c1f00c1, 0x87d04994990003fa73400c1f024c0c177c7be0131230117fe3120d80f67bf29471d56184854e1617c619f85220b84a5e661a2a14b74f416722386149902808254408a8624df05444b44d8645ce3816c07216ce76937a38209a6ca499000312, 0x55e6bf84854e7be1f07cf5618311617c619f8525e661a4b736b6d505444b46a44d67e61d86438149900077c00c0084994d10c10dc12a3704d650b16149900001177c00c0080d87bf24949954c55e71f2070dc2528584f14f32ac49900001100c, 0x7be56119f61a36b8520d85e64b77c61616bf7cf8311f00c154e84849912324931271d05444b46a44d2aa8645ce3817223b368b6980942aa00001128e00c0087bf7da55e4990c14990000080131237bf77c2490f60d801128e49973431200c71d, 0x61a36b8480c14998525e64b747a6bf7cf0b931271d05c2aa4df44d6c23803786cd27368541744b27468c07503d5aa2aa00005c0b920d00c1f00c171d5ce3793816ce81227444b41707427368b44d00001301100828e7ce0f677c00c7bf7da55e, 0x49a79144d0007ac28686100073485f08d3637fd6e58053c467e0007740b00b00000b920d3126c16c23803786cd68544b07403b6d970539c1d86c643029111752344d00000801128e7ce0d87bf77c2497da00c55e7be56116119f1f00132710f6, 0x69939849a00071d5ce3817223b31d26981d20000b979578d0603da0087bf0f677c19f00c0110138520d87be5e64b72491238311617c64f42231f00c131271d4df44d5ce3793816c07227216ce7d276937a0b03822746ca3a768967e4bc1f7861, 0xc71d00828e7ce0d87bf0f62497da49955e6bf84854e0b97be0c11f02717cf20d56107b16119f8525e661a4b736b47a2aa79501c06078d44d31905457f44b46a08d0287e12e342a1d26c23807227206cd3b406c49a67d3671d20008056c468c, 0x6362b32d12574f15ed22b0c44f30fa0000b920d4684490540ab65463306c49900054c0b920d37804c6cd46844906c05463347a0000080bf77c00c71f2070dc7d33672ac8584f35a00ff44d0002050d850636700024c7cf2aa00001301131277c, 0x73d4d75530ff1a85ed34e00001e7347950b90654290682146cd40922e22e00006802b0652d10005cd61a1f42b300020b84a59e7ba27f00000c7d301301177c6337b17c10fa77d5ed5ec22b25700077727f22b00077a7797757777763530fa34e, 0x6465fa2524e40007d37cf0bf34e3194b77bc4e41754ef6460d834e0007bc54c0d82f404c73d4d75530ff1a85ed4e400015d1c84f112a12e3534b700072a77b4e43530000bf5fb2050d82f473d4ef5531751c834e34e0005fb7bc0d82f404c, 0x54c54d15d7b971e59e5e57d90f64d67790002050d82f404c73d4da5531dd7790007ac0c71f42527d37cf0bf22b27e34e67e7792050d82f473d5531a81dd5ed4d60ff34e0007721dd1dd0005fb54d24f7790000bf17515a4ef0d84e45fb31967e, 0xbf7cf7d334e77917515a1981be4ef59c0d87d98242944e27b15e605224f30f46f5fb26528772281a3a92863808536c20a97344aa08734e0007ac3122652873813aa6c26c169969f0aa3da7344ab08928700072a77b4e24e20007d37cf0bf779, 0x5611751981be82464746f7b161a2655fb5e87cf2867223813aa6992d036a79d2cf00081a3692cf0652860007ac71d31226528772281a3a92863808536c20a97344aa0872650007bf7c273d4ab0007ac01300f01100c71d0083120c71f425222b, 0x84aa77955231b5531be1a854d5ed7bf0ff4d64aa00077831b31b0001817d90bf7cf77940619877900001300f01100c0084ab4aa1817d97cf7794061984aa00000800f4ab00c71f71e71d4e205224f30f2cf4aa00001e01300f00c71d008312, 0x1817d90bf7cf7d34065fa19805454d54c30f4b70527da00001300f01100c0084aa27126a0cc7791817d97d340619854c15d7b959e4aa00001300f00c71d0085611981be2944e28207b15e671f05224f30f4415fb26577900001300f01100c, 0x77777646e4400c40c40005531be1a84d65ed0ff7da00034e01300f01100c0084aa7da2cf7bf26a4ab55231b5531be1a84d65ed0ff4aa00000800c01100f0137da71d56115a1981be8202947b15e671f73d12335305224f30f0542cf5fa2712cf, 0x6c268c6990957340b908652c2cb52b13a3d21fb7984af26713a00002600f00c12a2ac52c86252c00001e02600f00c12a2ac71d3123b438168c69922f8123d27957af13a40952b2c386200003409152c85200072a52c52c0001812520c4848000, 0x72085285200001e8522d079d0757347957af0b942940921485200001e3b780582952b36a13779d72b03d2e473479501c3ed06511207b42b8520007c684846c85252c00001e7ac02600f00c12a15d7c62ac01171d31205484846c85261d3b4381, 0x71d3125527da7d427126a1f85611751984ef7db4067ca15d36b50b0ff12a13a6d552c8543813aa8526c26992bf38082952b72036a3b779d8056e105f25a1373d761e3fd1c213a00000f00c12a01101336b0082f40d871d3123813aa6c2699380, 0x38172161e00004c71d3127223b438152c3c73b76d56c36c26c169f6c48056e138804d3fa2d16cd3946e03926cb6e23963c269c61e00004d02906641f04d0003b73b43aa3ad70352c00001e7ac00820502600f0d873d0132f477d7c600c2ac011, 0x3b36ca81a6986db3af8456dd8523da02a06704e42106700001e06902c79d85200004c71d31261e7203806c06c27d237a3817218543c681e3b368b6983af6dd7033c46e43936cb6dc39a61e00068969639a70300071d31261e3806c06c2769382, 0x1dd0bf7cf4ef4067fb17561e0673805ce72272068c6993aa3ad4b76d53536db0ff12a04d5ec4614d33fa0547ca22f0b90862d16cd0984a21ed26749148c3d605c0383f24177ed42981c22f00061e04c71d3126c06c276937a381722721854382, 0x831222f16320b26f71e71f2676fd0f60d87bf12354e5e71751be64635305224f4404416472655e82867223813aa6992d036a79d22f0001f015d55026700001e7ac02600f00c2ac7c677d34e01301171d0083124aa2050d804c73d13a1817d9, 0x81a3b34aa0007cb2ac26f71f2671f50c17ba5e92860007fe1040e22657cb7c27db7ca1f015d2075e95507b11635cd2650007fe1040e282a40661a2050c11f07b17c75c956116326500077614414400001e02600f00c2ac7c677d34e01301171d, 0x83772285481a3b38620001042e059e2074b700000800c02601100f2ac7c677d34e22f2651987fe0131441040e22861634aa4aa0000087c27cb34e01300f01100c71d3121811dd5ae1f015d2075e96467ba7b104c5ec4d371e35385b837722854, 0x3aa8371434d385b00f0007ac01e69f08204c57f1dc1430aa48c4a61ed1430007ac01e3d73cd4771fb14348f21d15550714300000c34e0110e210483401300800f2651985611dd1811637fe14471d3124b77b97b15ec71e71f35354c04c4d385b, 0x47a49925727f3197ca50b77e0ff12a2b35a04d32d122e00f6cd2c339d65f00f00002631200871d00c01100f0132ac7c677d34e22f0e21041447fe2651984aa5611631811dd8348621f027159e0ca7b97b15ec20971e35305224f441855722381, 0x1dd7d937054c0d82f473d0fa14319f0ff4d750b04c1f27ca44955350605422b83415500000c77c2ac7c00085a06367ca3455c914300071d3126c23807223b46997950b900c0111d21811632aa0080bf7d901377c7d337054c0d82f473d4ef2a1, 0x5ce3817227218553b36983af1554991dc04c6dd00f0003da73479502a04e0654210811dc0000111d21630081810bf7d931277c00c71d6c238072283800f2ac15571f2070dc3678584f35a00ff00f00000c77c2ac0111d21811632aa0080bf013, 0x6db04d3fa2d10866cd0984a27ee5ab48c4910383180001d91364d227d00022f0131dd2f422b55322f0001d91ed22e55122f00077727d22e0007783181ed0007721d91d90007950111d216300800c1812aa7d944d3700bf54c0d84ef31271d00f, 0x6d52e762e4773806c23793816ce0988127347950b963b47700071d3127223816c16c23786cd68584f7343fa3d10f41221845053ee47700071d08331204c61e6d585483734e00071d08331244904c06761e4d33805ce69968c7557227203aa3ad, 0x39338976e76f3a570839c4994aa8056e53c44aa0003c53c37064aa00039776f4990003637056f439c3976de48f0000836c037a7693826ca3126c32e768b3bb7056f43af3976de2a52f863b3bb00005e2f82f800072a53c47a00071d312091, 0x2f92a60b93d842931800005e2f92f90006c33c43c353c68c7056f40950933da7060006996da37953c0006f370485d8083b74aa0000833126c32e771d3806c26c03793817d276937a76a6ce7213c83826ca3a76896cb3bb48f2f84aa6442a53bb, 0x27d0131dd2f422b5533180002050ff71e77e7d90830e24612077ca1f015d5a05cd7c62ac22f27d0132a12f434531831800051b08331271d31805434e4684694776c347a0343bb7227203816c16c23883786cd4aa7066c48053ad3d90926e03fa, 0x6c13798546d46ce84f39439d0a75dc01c0f45dc00075539e3955dd1970f53404e88540003126c037877800072a54654600053c39568c6c837970600001e20820800005e20820800001e7ac1f14770000ff71e77e7d90833186355ec7c62ac4b5, 0x2fc0006c26c138868e6913a76c48543b737a6ca85b00074768d85400001e21f21f00000c00d7fb5531f84f51f624e3122e704c70657362e46944946b03409c5465dc68e4cf6c47003c43a869670139b39e85469f5dc0003127067d26c0778388, 0x3943a86ca38233d6cc1dc8523f21fe80348e40d33965e00024e39508331233c6c16c269969f38038885b68e4cf3a46c468d70069c3c437a3943a86e26ca38233d6cc3933386de6ec3ab2fc0344691dc8522fc00042a2c542b65e34c2fb2fc434, 0x6518420d76c79542c7e930334a40d65e00024e39508331203446906148c48d65e68e7d26c038006805c85205f6da6600aa06800004c6c36d53da7347950b90657930686cd3946d90af6e302a04e42106800006124e0834cf68d70076937a84f, 0x73405c3d16d64173cc3fa42933e81c79c34a33e0007ac79a34a00001c7903cc05c40419142933e0003123815c233c7d26c068d3803888404cf4c668f6cb6c533e42b65e33a5aa5da2e43c442a5a96e123076c40e34a2300006da6ec3c43396e1, 0x833125c233c24e7553952fc38106823068e4cf68d70076937a84f3a86ca38233d6cc42a33842c1842e33ed42b11201c31d16a3e43eb05c0c604a0f51537de5aa79e40106800073405c3fa3d16d679133e05f04702216a79f07e40e16a000, 0x3a86ce23068e33a85240f7d201c6c00f423000063724e47720800c00d7fb5531f84f51f60833127535dc4dc21f5c206870169170238184f3943a86ce68e33a37e7d26cb6c56c038423040f3390f46d93eb4dd1e3121426068000310773607230, 0x5f79e04718d0bc3d30bc00069074741d0003802fc4a283e26833e0f533a3d24de05c1974175732f033e00005e2f02f000041441d05c0f401c33e00004f8120987347950b96572fc00077405e04f04f00024e47720808331270169170238184f, 0x4dc0833120bc6c16c238038868e4cf68d70033e37a3a869c6ca39b39a3826cc37f1dc6e08520bc00068e7003a43a371c33e00006104c4dc24e08331233e6c041d7d276937a09868e4a24cf3a82686ca38233d6cc3381dc05c4143f70210f53e5, 0x3215da02d0000f533a3e54de17d5a900024e3126c16c238883e68e3d64cf70084f17c0653e40f433e00063724e47700c00d7fb5531f84f51f661a5ec08331251b06805444904c4dc21f5c206148c2307550bc3813b46995ab4910380bc00004c, 0x39e3955dd34019759505c7347950b909f04865f6e03891420000b90770651420483d83ee04800072a77b4e606800024e47700c00d7fb5531f84f51f661a5ec0833125c24ec06805444904c0614dc48c23002d7554a233e3812685a95aa4142b2, 0x7517d91e02f41dd2a11d92057c62be7fb55322b1f85ec61a4f50e24611ed3452311f60bc02d20321f57362e0684dc04c75246944946b07769139e39569f02d00024e70663737980e1427026ce84f39d3400a740f7347950770b965f077000637, 0x77e0ff12a02d5a05cd7c634534e4684494690770362e728f57367a47a19668509168b7050af0bc0004d36d50910770007d977e71e0ff1e031800c00d13627d2a11dd2f402d5a063616134555361a22b02d00024e08331200d00c4c374d74e74f, 0x50b1f27ca5c934e4684494690300701428550917226c36f46a90af3786d900f0006d51422e728f63e14200072a54214200000f0b979578d0603da20d0111d216300800c1812aa7d944d3700bf54c0d84ef77c73d0132f41dd31225727f7ca50b, 0x14234e8554684697227200700913816a98376c36c13883783b72e76cd6d96c480585d63e0313c578d7fd2910bc0000b920d0130080111d216300c1812aa7d944d3700bf54c0d84ef2a177c73d2f431271d3da79578d00f0bc2ac0fa14319f0ff, 0x73674775775811a75a71d75b38075c72275e3b43aa6991420000111d27d918116344d31271d0bc1558558387220bc0000111d216300c0130081812aa0bf7d944d54c2f477c3700d873d2ac0fa1430ff50b7ca5c91f219f0b920d4ef2a131271d, 0x77c1d216300800c1812aa7d944d3700bf54c0d873d0132f40bc25727f7ca50b77e0ff5a07c622f5cd3454ef12a02d22d00f7e33f20b920d07b31271d05444904c0672d14d35ce3801426cd84f6854514a27ee5c33440f442c3e42a002d0006c1, 0x38209a6ca02d0000111d216300800c1812aa7d944d3700bf54c0d84ef77c73d0132f431271d00f3f20bc25727f7ca50b77e0ff12a5a05cd7c602d34e47a4684696858120771433806c23813796ce00f00031271d7226cd3813786c2143000011, 0xbc0003c73813fa73481209a6c40ad8374aa0773c36f43a86cb3923916e50770006c336348f7056f46c439c3c46de53c3ad07700000f3fa73400c0111d21811632aa0080bf7d944d54c31271d8553806d56c26c004c38137976937a4687216ce, 0x31271d85583872207700002d6d56c385c02d00071d31202d7223816c26c138872000f3fa00800c0111d21811632aa0bf7d944d54c0d837077c04c14337846844907768c3b76c48050920bc02d0000bc1f21614690bc00050b77e0ff4695a07c6, 0x2e32b422f0007d63ee3f81550004d74d385c0bc0001ec00f02d00001301131277c00c71d0081d27d91811630bf2aa44d37054c0d82f473d4ef00f3fa02d07715525727f0547ca44950b0ff5cd06761e04d5ce3806997227203ad04c6db00f000, 0x31106c34e00076929d33e00073405c84e2b22573180007d67cd42b4292b42e42b20007d622f2b42577cd27d0003113777d605c0213765aa05f72b2b410e2e53ed2570002301552300000b960b73405c7f578543023000015573479584d0b9, 0x59e54200031200c83477c71d7be24c1f05fe59e5a320971e71f7b14fb64623f5c27c60bc28f33715522f23027d3182e305c7e333e0c63ed42b6c00f35ce3806c11432a034e44d06048f4aa4734e60003111ae4aa00031119648f00031135a44d, 0x33715522f23027d3182e305c33e7e16c07785ce3806c17222a00603e448f3db5734172ec8606025ab0001440e282a0087fe0c700c18161b7d916377c4e654c20771f54264b8585fe2a15a94e600077d77e4f45a90002ac77d26f5ec1631817b1, 0x71f5fa24c4ed59e5a37b123f5c27c60bc28f33715522f23027d3182e305c7e333e0c642b6c05da5ce3806c11432a034e44d06048f4aa4734e60003113435da00031200c0c70e283482a0087fe77c71d54264b8586355a50ff19f7b10bc5bf28f, 0x5ab7b123f7c60bc55828f15522f23027d05c33e6c05ce2216c15dd6070001735dc4307f65dd0002a01733e44301545dc00001e2212210005a36382035ab00031200c0c77d90e283482a0087fe18161b1631dd77c71d4e622322d2115ab20971e, 0x20b55e7377be7ae54d60700000c0c77d90e28340087fe18161b1631dd77c3124e62036075fe77d77e7be23f63d64b54c19f7b60bc57328f15522f23027d05c33e6c05ce2216c15dd4e60003127ee00c83477c71e71f5fa7be24c1f027159e646, 0x64b7804e60000087c220577c00c02608321c21e1811637d91ec0e282a23f64b3367b171f5bf2e01f021e00077c00c00860721e54e6ff20b0e27ce21e00077c1f40c72527ce19c21e77e21e0002497fe0f61156071f425219c60700008354e6ff, 0x6c26c037938176937a7227216ce0b03827343fa6ca09a4bb00071d3783807226cd0b160765e00073479506c0656070003126076c237883e3804bb6cd0b95c820d4bb0003792683816ce4bc05c06d41460700018177c0080e27fe4e602608321e, 0x40e3fd7a71537896a900031277c00c71d7c62510bc6332e704c63828f15522f23027d05c84e33e5c86c07786cd3806900003115c85c800000c77c71f71e3120082058347805277c65e90bc2e704c5ef4bb65e00031271d86300c26343a4bb65e, 0xb90b74074271530cf3ec7fa3d305d75c00073479501c0b90654292e43ed42b1127580007ac7a86ff0007917b970270019e1cd40e3fd7a71537896d60000b920d7b97477004cf68e3886c170283e26879141705c3da7953d73d20b708119e1cd, 0x40e4303f96d60003db0b920d3da08101c3108474094fd75c4301eb74975c0000b920d07b42c1542023ed40e2e335942a75c0000b920d3da0810b707b3d67913d26d63d78471ae1eb43018b4096ff4fd75875c6d600072b7343da7953cd8477af, 0x7ae00072a77b1520d03dc0443d518c3dc0003100b905c4293f22602e40493d44a41907a800006572b0b907b42742a4a442615215310e4303ea42b3f941a4a40003f741419e75c0000b920d7b97027003da01c6d608175c3d719e41441c7730d3, 0xb93887d285b6046c731b1ed05637d7ef6cb69b3853a11c959585b0000b920d0740af61385b0007e600c22e2527477004cf68e41d6546c71ed37d6066cb3846060000b920d0740af5c67fa0000b920d1f420b6040740af6137af0004a248a1f4, 0x38868f6c170200d7e600c24e6d605c8123f242975c3102747a842b0c63ed7e13773433e442c3db2217a93d640e1ae19e1133d44a451c28c0d03dc0472b81524154123d33ce30a15e7ae7af7fa6c760637d85b6046cb1861ed3846574a4000412, 0x3580007b974741d7004cf68e38868f7020b920d07b4a47953d805c75c3106a93ee42c70c7e97ec3584027e04a400079505c3d80b920d7cd2e504a07f3ed7e17de3d64013db1cd3eb3fd1536a90000b920d07b7b974731241d6a90867004cf68e, 0x41b05f1fe5aa42919e3592e540140219104640042f7de3334206a90001843103fa0b873405c02284e56c56a42972b4271903ed1521530ea43051c42055941b00073405c7e91df3db3d135807d70c42940705f7e035800005c42842105f35841b, 0x7024cf68e38868f4a473405c75c3103586a93037b007d6d605f7f57927a53580007b97024a473405c75c6a907d30370074741d4cf68e38868f3583105aa40919e7854006d60007b970074741d4cf68e38868f4a470273405c75c3581843fa0b8, 0x3d34a41f40c725222e0bf6056c86553791ed0540556e15fb76c2fa19e0000750ad5c560500005c4a46050750ad6124a400074768d24e31200d00c8024a04c374d74e74f7510540557538056123970757717067706e12b14a40007b974741d700, 0x7b97473127e64a000c24e18435619d3d63db27301574c7674307497950222617cd2e504a05c68537707f35a3ed3d040141268e0c87d218c6c068d3fd3ff83e08638834355915310e2164c66c168f5aa7a23e580e2bd16030a19e3d43107ae0cd, 0x7fe77c71e71f65e69023f19e7b124c1f059e3560001040c70e22e019d7b182d55023f18119e0007b924e35819e40f06535619d3d63db3e43e770b74c43042c11419d00019e35879505c7e97cc19d20d0b93033fa40d07e40f41431040f000358, 0xe28340087fe77c40f77d5425ec2070ff69040f00031277c00c23f0ff19f7b10bc2e704c63d57343b28f15522f23027d2e305c84e33e7e13586c07784d817448f3e46772212075bf40f00031107035800000c1811637d961b02d0c70e2834008]
private def sub_c_0_3 : List Nat := [0x77f63d5f22441700000081811637d900c61b02d4e62f42050c70e28347fe1dd77c71d31235640f52765e77f3455ec0ff19f7b10bc5534b75e92e77d41f82512078595735f27ee8635bf55f1701938291700007d918116359c65e00000c02d0c7, 0x25102d00077c00c0085ec64b19f25164682340f0000081811637d900c61b02d7fe1707c277c7cb77f65e26a0e20c71dd2f440f3565ec55319f3560002e62623365e340f0000081811637d900c61b02d7fe0e20c777c4e62051700260832e6780, 0x53800046c46d0a36a90007740a30a30007ac27227200016620e55469000017519881f4ee2be4e60001661867b359d40f0000c72652ac35600002d4d65610c717000077c00c0081811637d961b02d0c70e27fe1707c27cb77f35640f71f780646, 0x8c0fb00085371c3aa38169f75c00005c5aa07a6603aa38169f7490003110b97d607b2ff05255044127207906885365f5947952e53d804a05c0c67cd7de70b00005e2ff2ff0007526d66d60006d535327255004f6a946c5380396d600072a538, 0xc00d4c317b14040f30e4e62be1441be74d52b2351f674e59c5cd74f83135d75166a63219d2f46906376d670b0fb0fb00031173405c3fa19d5cd24e5522ff05234f55044846e44127206874903d05f04772b42a07e0fb4147003103545d075c, 0x5d00001f40c72524f335600000c77c71f71e0080d835608317501102d4d617077d7be19e17000000c77c71f71e0080d820577f7800262510111701980fb7db83573d1f082f3560007fe77f0e20c710419865e7c355220971e4ee02635631224e, 0x3fa4f40b90862d116720d6cd68527341705c32901c3d71d35548636107e00f44361d30003d64131967e00002072521812677af00000c01100f1040c70e28340087fe77c7cb7c277f5ec20971e4ee0bc7c670b00019f0ff4d76d60006c36d585c, 0x77c0087fe6d60e20c710400c23f3297e93290001040e20c72097ca5427e90005a077d7c65ec4d771e32900071d3127223816c200c01100f1040c70e283401314477c0081818317af55e6bf54e5197be2712742f461a5ec56134504d20971e7c6, 0xc710461a34533960f7ee5c35c22378640000c782d55e32918132900077e71e5ec86200077c01100800f7fe6d67207223ad6db00c1040c70e28344d30131441d332916323755e54e7be52785b5ec2a11617c671e4f41d30001f416356185b000, 0x4021fe70b0002520e21047fe7af83444715a2057c254e3290005d031271d5ce3807223b469968c0bc1d300071d3127223816c200c01100f1040c70e28340087fe01377c4d36d670b1d343a04f8120987956cd0658620bc3291617be8640bc000, 0x86527d8685aa42970b3d870b00086527d7944fd05f78e02141486772f1106ba3d28680007340b97954294fd3d78663da0b701c8460d13fd3d41ea8670007340b97954294174fd8660000b973405c70b5aa4142304fd8650003fa73407c07e42a, 0x4133d605c7aa72979886c00042727d4303e478215440772f4fd2170eb4173f50d321700071381171571086a69511a71d3b47217223af6976d838668b70337c6d76c539a86b0006ac8697d23886c086a0008116ab8690003111ae112426868000, 0x3b786e0001e97697d21b92f25777ff00031118171371586b86e0b930331d7343fa7f97b87ff3f80f01142d943402107e7b80001817107d61832d986e86e00086d27d7952d73d81fe5aa3fa40207e86e00043027d2172d73db7a942986c86d000, 0x4300457891533fd1ea1e21c15861e200031171d8657d627d74c70b05c01c8687954273344202db7347217222ce0b023e38068769486f37d6e222608d5af49302e87000077402e02e00001e2262260006c76d939486f00001e23e23e000720722, 0x188717e81e205b05f04742a0180000b973405c07d3f74c876c4307851e23e38710000b973405c07d41407c3fa07e3f74c876c0f03dd3cc3d11e27353e040a05f40824201841e3fd1520180007727750180180003350b93fa0b873421b3d10f0, 0xb93fa0b873405c7927964003f505b3d17352433e041e05f7300d042340b3d41af1e20000b805c4c876c3c31541290d34263cf3d61ea16c2413fd14879b43442107e4022d92e32a753605b0000b973405c3fa4c876c2fd07d4143f707e07c, 0x4053d141878c1fb4263d44160ee11225e4200180000b93fa0b873405c7881541294263cf2007f47313ed7300ce2190ce0000b93fa0b83cf42673405c3c305f78b42342840907e7852e52ab4003f51ea1af3fd4201480ce5363f32d92154020ce, 0x1fa0000b73d44264c876c3c305d3332fa5861e13fd3d30cd2190003d00b73e34304c876c3c30167e24263d47a43e40d13d61c37ad05d3332fa5861e13fd3d30cd2000004c876c3c30b97343fa05c0b80181e20ce43078f3d03e8785046784735, 0x41711172d4032e540825a2e472b1110001523fd1544174c876c4293ef2e418d2da25d4034151114044322a74003332fa64f11100076c4303e33d03e80b77842001fa3d64131eb1c31b01914263d47ad21941225e7983de40e1130d2420417334, 0x7847987aa41779a4261541523fd1112007bd2194003f50d03f43de7eb18d11100078472b3e104425a01d7343fa42341f07e3de0004261527987844c876c0ed3f40d228c7a63e541505f2602fa72b2da2a764f2190001b0432404200000426152, 0x19105c4174137a03d83fa3d107e1541294263cf1ae4202153fd1ea1684004027863333d541525c1680004133d64261ae4203c31480cf5364152d92154022150003e072905c05f73042940c3d81143d13de00041311172980405c1110004133d6, 0x1110002e41904274073d701d26041101d0004133de7987843d605c41716825a2153e41544263ed1eb1ae1902e426040042741133316800073379718f2600493d421500005c4133de7984294233e540807c2e51683ed42b1131680002ab2e53d6, 0x3c33de3e47977841541291140d305f25a4264044123d73331ea4273fd2da2a71485361480000181fa4c876c3c33d64131113de7847981683da7340b708140404a3e44091541294263cf1ae01d3ed42025a4173d73341ea4273fd2da2a7148536, 0x1140d342640414878c1fb21478b3fb4293ed1901480004227327993e41140d341240415442678440914818e2e41904273fb0eb25a72b1480004227327993e411440e4091544267841483ed1af05f25a3d71480004091481480004204224c876c, 0x8107b1fa4263cf2412433e44090d321421a16d4123e640a3cd3d70eb2010cf3f34111aa16d0004c876c3c31541523e43f13ef22a24379940b3e611323c42e2a72e32d95b71fa0000181fa1111481110001481fc1480004227327847993e4154, 0x3e03ee7992612e52ab1913ed3fe05c1aa40124116b79e1fa40210e7810ea2183ff4121ab10e00018c0473ff3d30ea0cd3f41fa0004033ed4c876c3c305c40109979e10e55943540d07c23c22842a5b72da1aa00001b42220242905c3da7340b7, 0x79005c0b87307890d13d44191eb7a210e00016d4303f94c876c3c33e03ee78479d2612e52ab1913fe1aa07c3ed42b1133763e542a1fb18c2d94163fd3ff2fa0ea64f1aa00005c2143da3d20b77891130ef7811aa00011101816d4303f976c78e, 0x2e51913ed4301527ea21979e4001aa0004133d605b42505c7ec4303ee19105b0004133d63d87343fa05c0b841773042307e81b43079c1ae18f1aa42040379a2183d13f540005b05b0007844241aa00011101816d4303f910e1aa2593d87343fa, 0x25b10e00001811110e3d64131aa79f05c3da7340b70817a71eb16e7893d43e411241a4034201ff21841201800001810e4131113c305b78e42505c4171aa3ee7ea4261523fd72b79e04725d3ce4151692164001aa00041378e42505c4173e03d6, 0x5b1fc2e41aa0002e53d605b18f78e4263ee72b1521fc0001112e516d25f3ee2593d841973405c7301aa0001117814203d605b2e518f78e2e44263ee72b15216e0007a116d3f94301110000b91e27343fa33532307d05c41142041407e41f410, 0x3cc1411fb3d83e00c800042643078e3ee1913fe18c1fa3fd10e00010e0ea0ea00011116e1aa4032412181fc16d43016b4267e52611917f34124023e11ab0ea3ff0ea00016e1aa4032182431113d641305b78e42579778f4301911fc0001111aa, 0x16d3f943005b0000ea0c801b3d641305b1ae37778e42642515205c09972b41772c25d41241532301b0004300c83ee3d878e7343f005c0994237891130c80004301913fe3d605c0992617890c818c3fd3ff1533234164121ad3d410e0d10cd3e5, 0x25e01907e4127e801900077277a0190190000b93d11121544054303e378505b0000ce0f00450000ea01b0b91e27343fa33532307d21b05c3f74143d13761af0f04104263f41130cd04578301b0000ea01b42205b3d67a91ae3e442611201b000, 0x79c7bd3fa07b0442e37ab0c63d472c28c3f54153230440000b97343fa05c0197353e03e805f7300ce3dd42340c40807e43140a2420190000b93fa0b873405c3d10454303e33d03e87a57850467844263d44054180ee05b0d11fb4203d63f7414, 0x25c0563f50180004303e33d00160b73237e24267a43d43e40d17ad01600076c4c801801b0190444303e33d03e80b77997983d63ea1eb1914263d47ad0d232441704400076c4c801801b0191483d641386c41780478479879a4261541523fd200, 0x3884c68703b772038068769486f37d0186e26ca08d01948476e1c301b00076f3a60190003c376c4c801801b0190440161483d64131683de3da7347847980b70900813d24043fe3e44091541294263cf1ae1eb01d79725a4173240e741542745f, 0x69801d3a970401b00069868b39a01d00031111a86e71d8657d627d74c70b05c01c8687954273344202db01b3806b001b00031170b86505c7954273247107477af11a71d0837d627d74c01c8683344202db3da03b0ec72f15443018e0b77347b8, 0x1c7958654270ec72f15443027d7937d674c86833441142025e4123fd7ff6c00d17a16967046d74c512037d6c786f1333a80444f804400071024e15d2074df2670c70440003118657d627d74c70b05c01c8687954273344202db11a71d86e01b, 0xec72f1544307b827d7937d674c86833441142025e4122db3fd3247ff3da03b71018e0b773401b3126c00862210440453786e237d1274791961b31bd05b6c11040ce67b01b00005e2f10ce00043c4da08d05b0006d96c739a04500031170b05c, 0x73674739477c1b569475e01b0003116f36896c58657d627d74c70b05c01c8687954273344200ec72f15443018e4110d17a13da0b773438812037d6d96c786f68549f69470448522113d3b21c74fc1f22095520e700031170b05c01c795865427, 0x4273344207d62db01b6c480585d0e77d26b16af3884c62b16e16e437801b00049976f7707710e70003118657d627d74c70b05c01c8687954273344202db3da03b71025279341125e4120ec72f1544303fd7b83247ff01b6f30e76c069868b11a, 0x1416f486f7051d83b23145841410003118657d627d74c70b05c01c8687954273344200ec72f15443018e3fd3da0b773409b3a61cc4731410003886896960453b237f6d811100069569768a7f239c6c70ea00031186527d74c70b05c01c868795, 0x70b05c01c8687954273344200ec72f15443018e79341125e4121d83b23145741480003116958657d627d74c70b05c01c8687954273344200ec72f15443018e79341125e4123fd3da7340ea3881bd1110893c46c48057fd37f6c76e41c12fa391, 0x3a969475e01b00031114168b6958657d627d74c70b05c01c8687954273344200ec72f15443018e79341125e4123fd3da0b77347033c46c48057f06b17fd37a1b92f26e16e408d1c33931487053946f409b3a61cc47f1480003118657d627d74c, 0x1b86527d6c011a7367470831b571d86e80d3b42cb23e3bd2d27217165be3af22316b6976d85b96bd37c16d6c501d16e0006966d737e16d00001e24016b0000ea3881680007ac25314800001b6951411487d26b16c011a73674771d77c86e1b5, 0x7d674c01c86833441142025e41205d0ec72f1544300d17346b137a2f26e45f61c309045e46a7bf1aa7362633121ab0006ed6ee6ef3911aa0007d216816e6b116e0007d21686c011a71d69516e86e3a916e00049f3c47d269570b77305c795409, 0xe21ff0004a07cb7c27bf7e600c2ca1814f04d61401fc00000c8024a07c27bf7cb4ee2311612091e27e61fb81f2ca1fb0005301fa1fb0000c70e210455259c1631fa0004a08027cb77f1e20007ac2451ad00031186570b05c7954273da27d793, 0x31b1ff7c62512005832081815ae2010002be6471ed30e64625218126f2000004a07c27bf1e200d26a7cb8027e600c1ff71e0ff1367b23455ed31b21164b2ca8314f05a12311ff0004a07cb7c27bf8027e600c4ee2091612311fb1981fc53064b, 0x7bf1e200d26a7cb8027e600c71e0ff1362014f02be2ca1ff2f45ed34536b66c2010008020ff4a000d26a7cb7c27e600c1f620e2312352015cd59b36536b2be5ee6322f42010008020ff71e4a07c27bf1e200d26a7cb7e600c24e1983455ed2f4, 0x7c27bf1e200d26a7cb8027e61fb1982141ff4ee2f42091615531fc1dd5300c70e25521fb00000d4a01fb34526a7cb7c27bf8027e600c24e2be2514f05af1090cb0e82085ee2002f42140002014a07cb7c27bf80200c81f1fb2be1fb0004a07c2, 0x7952e53d804a05c42b0c67e17de2142140004dd4d83a92140007e64a07c27bf20100c8021fb23123550b0e20c710424e4772081f181819d1ff0007ac01e5e92671f124e1f10007521fc1fc00049f6d677f8625ec4d72097c64ee1fc0002014a0, 0x31105230331d18748e0f421500020100c8021fb23100d7e64a07c27bf23550b14426a1f66901670e20c77cb4ee1dd26f05244e7c61e246e1041a82be20e18a63735d5cd0fb14016674731224e0b980a21486f0a985365f1e20003110b97d607b, 0x7c620e1f616626a2f469018a1a81dd16763726f35d5cd1ff05243b04c4dc21f1e25c34fb73406133c2153182ff21a21b1e20004a07c27bf20100c8021fb2317e623550b8182e019d21b00005c05f5aa2190693102745b221a0007ac78a219000, 0x8024a04c374d74e74f7517e67bf7c27cb2011fb2312354ee50b7c62511040c70e20fb1fc1e22002082ff5ae5831811e200024e74731200d00c8024a04c374d74e74f7517bf7c27cb7e62011fb23123550b1040c70e20fb1fc1441404ee2512be, 0xbb0f41c12fa3913126012211ad2631e20ba1aa7c27cb2156dc04513d6d04d66851c44710ba00081e1fb2014ee5970ff2150002ac77d7c68232007dc7cb17530e5611ff2010001d91631817d957f4b51ff00001e2331fb00024e74731200d00c, 0x70b77305c79540901b1480397b869516e0ba3c470368b0ea1110ba00031186b69570b32186527d05c7937d674c01c86879542733441142025e4120ec72f1544300d13fd3da7347733d26c48057f085d7fd83c14b1ab1bd08937f4384666c76e4, 0x7954273344202ba4c676e0190ec72f7733d23128696c17785ce2ca68d6cf7af6e93806fc0ea1346570e820e4f216e00005e3080ea0003118657d627d74c70b05c01c8687954273344200ec72f15443018e3da0b77341bd08947908900086527d, 0x74c70b05c01c8687954273344200ec72f15443018e3da0b77340903934841ab0003118657d627d74c70b05c01c8687954273344202db85d4c601868976e0196ca3b73b616e16e00016e72111a16e0003116cc3a88657d627d74c70b05c01c868, 0x5c01c7958654270ec72f15443027d74c1c31ab1ab00001e7ac7a621a00031170b05c01c7958654270ec72f1544307b827d7937d674c86833441142025e41277340901b3213fd0ba2db7ff03968969604508916e1c31ab2150003118657d627d, 0x6d74c870b05c01c7958654270ec72f1333a822a3b66ca3a76936ce16d23300031170b05c01c7958654270ec72f12038827d74c8683344110d17a115472111a3126c184022121b2284f884f22a0006f96f83a822800038538483f21b00031170b, 0x68f33f71f30e6822410008403886f86c121b2400007361aa6f077823c0003116c73884c670b05c01c7958654270ec72f12032127d74c8683344110d17a11540453a81336d74c86e42333b43b771d6ca11a4cf3122214f82072672330003884c6, 0x3da0b77342406c168516d4856ce1cd2420003113884c66c54c86e46c76d970b3218657d627d74c05c01c8687954273344200ec72f15443018e4110d17a13da0b77937343b43b771d6ea11a38431224022186f84f68549f48519d1c71d05c1590, 0x33441142025e79321a41c0d17a17733d26fb22a0e10fd68f2676801085c14381960e10003884c66c54c86ea6ca24211a71d7213803a93af6a72420003116c53888657d627d74c70b05c01c8687954273344200ec72f15443018e41121a3d73fd, 0x3113884c62336c54c86e46c76d970b3218657d627d74c05c01c8687954273344200ec72f15443018e3da0b77342412423b672111a2406850e14851d022a00031172111a31222170b05c7340866c501c7958654270ec72f1203887d627d74c868, 0x2420003112413884c66c54c88657d627d74c70b05c01c8687954273344200ec72f15443018e41121a3d73fd6ce0e13b66ca1cd30b58a0e10003118657d627d74c70b05c01c8687954273344200ec72f15443018e3da0b77341d009b485241000, 0x33441142025e4123213fd7ff77340918e21a3d70d17a13da0b77341ab6d96c72336c54c82a923c6e422a13d3b269d3be69b83a3b16a821b37e2410e13b43b771d6f86ca11a84f68531268f4852211c71cd1794fc5b21f22420e100015a7c2561, 0x6c48546ca3b73b67216cc11a7f12ba3a83127786a20866cf6e96dd3806fc1340ea45251d6040911ad7be4a60e10003884c676c76e6c72336e42416cc76f3b66ca1ab0003113884c670b05c01c7958654270ec72f12015443027d7937d674c868, 0x6a53bd2d27165be22316b5b96bb6bd3be16d7093b101b00031170b05c01c7958654270ec72f1544307b827d7937d674c86833441142025e41277340901b3213fd0ba2db7ff1480393da05d0d17343d22153881204c60e176c76e1ab37d6c5019, 0x6b16c011a73674771d77c86e3a91b569475e0ba00031186527d70b05c7937d674c01c86879542733441142025e4120ec72f1544303fd7737b840901b3210ba2db7ff0e16986b16c011a73674708371d77c86e3b42cb23e3a91b572175e80d3af, 0x18e01b2d72dc0ba14103b1ab31279341125e4123fd3247ff68969608921504516e3930890006e26d73780452150000ba71011a73608371d77c86e3806876b069412086f37d6e208d48415a0fb1b10e11ab00072a77b4ce0e100069868b7037d2, 0x3127108657d627d74c70b05c01c8687954273344200ec72f15443018e3da0b773404513370404486f09f7ee48954a1c71964df5e310404400037d7786e216e0003117b870b05c73401c3da0b77958654270ec72f7d627d74c868334420154430, 0x3da27d01b2d774c01c8687954273344202dc0ba14103b7102520ec72f15443018e79341125e4123fd0b77347b83247ff1ab3120893881206c129c0ce16e6d96c70446f386f68570448513d3b21c769d4e22d53be6b35281440440003116c76d9, 0x5e30716e00071d86e3801410006c480585d0e77d23886af4c60892b137d6e404400031186527d74c70b05c79501c42786833442001b2d72dc0ba0446c480585d0e77d23886af4c60892b137d6e401b0006c52150890003118657d670b05c, 0x1ab3b66ca18e0003117d63f83e37923350b973405c07d3f73f03fa0b831d3e74301eb3d44265aa1558463fd7b48684207d24c64c823c4cf3a72b751f7af29005051964a1ab00042631d8686c76d96f386f16e70458a13d19d1c76804e210818e, 0x5771961b367b4da10808900031104414111a08901b2da5aa7107b816838837d8402d94c66c16c77d61553f84c837e0b931d4303e33f07343fa3e71b01eb79205c0870b84263d407d3358461203f73fd7b47b532318e0453a813370445486f6f9, 0x3e71eb79205c0b84263d407d3358461203f73fd7b432358615a0fb1b10e104400031101b0442da5aa7b808918e6896960453933786e32d97d61553f80b931d2f04303e33f07343fa3e71eb79205c0b88684263d407d3358461273f73fd7b4323, 0x6cc11a3a83127786c12f06cf6e90873806fc1348124514be1081f04f77ee54a5e31960190003351eb2fd1c358608900031101b7b87100442da5aa0893126876b069411a73608316886f77c2d937d7d61553f86e20b931d4303e33f02f87343fa, 0x6e40e72b108900037d6d76c50196c480539601900031137d6c53884c61687d25aa04401b7b82d90187d61553f80b931d0391484303e33f07343fa3e71eb79205c1fe0b84263d407d3358461200d13f73fd7b432308976e0198546ca3b73b6721, 0x49f58a19d1c71d017a68068f1084380c41960533d962b5522157be22a0007ac2152150002450254a221500077402502500071e0534561ab0003351eb1d83b231759018e00031211a71d86e3b43a97216a73af1270006d76c50450e10006c4805, 0x3fa0b81eb3d44261558463fd7b432318e69d3be69b12714111a6a22f00e18684201206c759026f55204513d22a24052585416e2467be5ef22a0003110e11eb4268463fd31d1208680b93fa7343884c60896c76d91411422f008711a24086f16e, 0x4263d407d3358461203f73fd7b47b53230e112714114208711a21b37e84018e69d6a23be69b6b31ab26f22a1d51616df38d7183bd2d265d2110e95bd50380e0190003117d21683884c60896d97d63f843031d3e73e37923350b973405c07d3f7, 0x1b32c583167b10836b18e0c44d60530db5831410003117d631d3e73f84301b01551a01616675a11ad2111f85e418e0003115aa04401b7b87d21683884c60196d90892d97d61553f80b931d0391484303e33f07343fa3e71b01eb79205c1fe0b8, 0x6675a11ad2111f85e40c50000c40535835520d80c54d60c500031185d7f22d97d63f83e37923350b973405c07d3f73fa0b831d3e74301eb3d44261558463fd7b432386842014803976969613d3b212769d1412f03be11a57769b6b386983d196, 0x66815900031185d7f22d97d63f83e37923350b973405c07d3f73fa0b831d3e74301eb3d44261558463fd7b43238684201b07694c601823c69668969d3be69b83c3962c56ca3b73b672111a3128696b32f08315771961b367b10836b0c519f161, 0x3117d63f83e37923350b97345aa3fa07e0b81551fe31d3e74301eb76919f1611595774792030645c40640003117d60b973405c3f83e379207d3f733531d3e78685aa3fa07e1551fe4301b030376985d1965c420315615967b31286940936b29b, 0x1080c418e3786db0340a005270a58365d2f70640007740a00a00003126a502617105263e5832f418e0003117272d97d631d3e78683f83e37923354200b973405c1552f02ea31211a74708371d86e3b42cb32871b6603b67b66ca6472b7159000, 0x3352f38463f75773fd3237b40c500031185d6966895aa7694c67f22d90187d61553f823c0b931d0391484303e33f07343fa3e71eb79205c0b88684263d407d3358463f73fd7b43231410c53b043369b3be3bf2d36bc7270641595771961b367b, 0x69868b70301d3b16c569f39337e6df04400001b0192da6c480585d3884c608937d6d76c539601900004401b7b80196896960450640c569511101900031185d5aa2d97d61553f80b931d4303e33f07343fa3e71eb79205c0b81bd4263d407d, 0x1273bd7160440e137c6dd6d87612d939d7d61556bd0b93282cb2d237e73405c6516602f401900069868b7037d26c011a71d3a974773677c1b575e6a57213af69a0836b10446d73936dd6d83892d96bd7d615516d0b93282f82cb73465105c044, 0x4ae7ee26349054e20c0c50003893907080ba0003c46b137a6e476a8056c40e776e39301d3b10446cb7093ba39071c06400069801d3ae6cb04400001b01969868b0ba7037d26b16c02da11a73674708371d77c86e3b41b53a972175e69a7603af, 0x1701700012773479507b06512700005c7301270003113c48057d61553f80b931d0394303e33f07343fa3e71eb79205c0a142607d84614b3f73fd0c41d51110003117b87d61553f80b930331d2f80394307343fa3e71c31eb0870b84263d40d1, 0x874292192fe2684ae1590003111275aa7d20b930331d0157343fa8680884200ee4266ba1eb3e54094300173fd14111f0880000b813c0a13b145514100079507e0b805c4263cf1e916c18f1ae1ea3d142040001733321842f40401700077677a, 0xc642b7e108d4307f304a11319118c7e43d03e53d63fd3d41ab27522a0cd46a4b03d315c1b209247649616118e0007ac26c22a00001e23a1ab0003116b171325280503908874c15979501c4297828687734204033d20ef16c42618e00005c3f2, 0x23005c0ac07c3187ed84c42b08d43037719118c3d63ff26122a41246a2f21b21c057957c31b1c00005aa0193c46b137a6e476a8056c40e776e3937d283c76968b71325201b7b83986ce3ba6cb1112e318e22f2303ed05c0ac07c0873187ed84c, 0x1270391590b930331d2f80157343fa8680870b84200ee3354266ba1eb3e54094303f50172fe0203fd4ae11f26356419a2945244550351c00007ac02002000031174c15979501c4297828687734204033d216c0ef4261590003112e35aa76922f, 0x31104a7de23a00033e7693e43db41725d2684153d318c18d4002f25f664431b2330007280193c47132526b137a6e476a8056c40e776e0c518e1c070918e0003115aa0193c46b176a8056c40e737a76e6e47d283c71325201b7b82e333e1c0, 0x6f871a39f2410000193c46b137a6e476a8056c40e776e3937d26a66dc0ba37918e23e00031101b0193c47132526b137a6e476a8056c40e776e0c52e372883118e2d722f2303ed05c04784e07b7e142b0c623323a3d67674013db43079e55918e, 0x71d6cb3b43c671b18e0000193c46b17d206469c37a6e476a8056c40e776e39368b69823e39418e3903a37096cb6d06923983ba3796ce18e00068b69801906423e3943c46b17d269c2413a971d6c911a31237918e18e0003c46c471c3b43ba383, 0x31d01573486805c42033265d66030e07000031122f23005c0ac84e07b42b3756740ff19f0705440c41440700003936c26bd11a3903a371d6cb3b43c671b23e0000193c46b137a6e476a8056c40e776e3937d268b06469c18e6c26bd11a3903a3, 0x1272d70391590b931d18701573486805c42065d3322430000193c46b137a6e476a8056c40e776e3937d269818e3b269c68b3a36cb3903ba71b3c611a3127132ca72783123e83c25201b7b86dc3893790c56ce2e32c63980701272d70391590b9, 0x23a3d484c3e42b93db7a91fb22679141740e4960d237220c2353ea7af8344f214f14f0000193c48056c46b137a6e476a0e776e3937d269818e3b269c68b3a36cb3ba39071b3c611a31223e0703946d03796ce39801b7132520c52c62e3727831, 0x6c40e776e7d269818e3b269c23e39371325201b3903a36cb3ba71b3c611a31268e0703946d03790c56ce24322f23005c0ac84e08d09f14f3d627922a4b40700003112e323022f05c84e07b42b3770c609f08d7e10ac3ed3c62ca2523c46c41ae, 0x8056c40e776e68b7d269818e3b269c23e0702416a63936dc0c52e37288312d722f2303ed05c04784e07b7e142b0c623323a3d67674013db43079e5592430007d23b269c3c48056c43973942413a93af6f924100068b0193c46b137a6e476a805, 0x2431c001b2e337939771b3b43ba6f96cb3a72451270391590b930331d2f801516e73486805c4200ee6ba4092ab2b564a1c00005aa2e322f23005c0ac07c84c84e42b0c623a08d6853d622a2734b024500031101b0193c47132526b137a6e476a, 0x2f4861c00007237247253c918e0000193c46b137a6e476a8056c40e776e3937697d269818e3b269c0701c03823af71c71a3ba39f6cb07000068b0193c46b137a6e476a8056c40e776e7d269818e3b269c23e0702416a63936dc7287132520c5, 0x3bd8056b17d23c269c3b068b69801d37a6e476a0e776e3936b90446cb3ba72211a6c23a16ce3796d03947083a07132ca2527b81272d70391590b930331d01516e7343fa86805c0464200ee3353164266ba1eb1d64091c05916581ed23e00017c, 0x69c04401d6cb3ab71a3bd3b068b6986b93ba72211a6c23a16ce3796d03947083a071318e83125201b2e323e22f23005c0ac84e07b68542b0c623304a23a3d62612734bd23e0002e323022f05c84e7e184c23304723300001b2e30193c46c4070, 0x703c269c04401d6cb3ba72211a6c23ab3bd6b976968b71a3a16ce3796d023e7d61553f80b931d16e4303e37343fa3e71c31eb7920870b80b64263352fd8465813fd1c91b947b0b60003110193c46b137a6e476a8056c40e776e3937d20703c2, 0x37a6e476a8056c40e776e3937d20703c269c04401d6cb3ba72211a6c23bd6b968b6983946d00c52e33793b11272d70391590b930331d2f818701573486805c4200ee6ba4092c42ab64e1c90003110193c46b137a6e476a8056c40e776e3937d2, 0xc50000193c46b17d20703c269c01d37a6e476a8056c40e776e3930446cb3ba72211a68e6c23b03bd6b968b69871325201b3b80b63907083946d03790c56ce1c922f23014f05c0ac3d606084e26127904a09f4c10b600001b0193c47132526b1, 0x2264004962f220c5f614f0003112e323022f05c84e07b42b3770c60870ac3ed33e8317697d23d60607673db26143041218c7f33fd3ff5591532f23e56431ab80e31b7b67af14f48a03114f00029d2f263a14f0003900c571a0c50003a13a06fb, 0x2e30193c46b17d20703c269c01d37a6e476a8056c40e776e3930446cb3ba72211a68e6c23b07133bd18e8316b976968b69825222f23005c0ac84e07b7e142b0c614f23a84c3e42330473db39041770825d26839409f1fb4153d36d018c18d08d, 0x14f00022f08705c23083125284c3e403d3db7a91fb2264174962682374a65db5a910c14f0007361b50b60000193c46b137a6e476a8056c40e776e3937d20703bd3c269c01d3b00446cb3ba3ab0b60c570814f0700001c915514f14f00031101b, 0x2638634263d74b84bc1ea1f277e0853fd44411f23e00077408508500008d09f3f23d83db27922a7824b84fd1c90003112e325222f2303ed05c84e07b7e109f08d42b0c637736214f04a23a3d676726127922a4304b418c0aa3fd4c413b0cc463, 0x5f1fe0b804609a2195aa42931007e2fe2c42ab19181c7de3e542f79c42033331334a3ec1ea64e3d13e93fd04c12913145a23e00031174c3793c46b137a6e48057d283c6983f209f08d01c8684201c98667910ce3343263d26095f60ef2697ee, 0x4401d6cb3ba72211a6c23793b183c71325201b2e314f12723e0b930331d1870152f873486805c05f4200ee6ba4092c42ab64e14f0003112e33c46b137a6e476a8056c40e776e39301d6cb3ba04472211a6c23796ce3b169874c23e7343fa05c, 0x3937697d23c269c01d0446cb3ba3ab72211a6c23796ce3a171714f7d61553f80b931d4303e37343fa3e71eb79205c0870b809a42607d8463f73fd1b91cd47314f0000193c46b137a0706e168b6983946876e476a8056c40e776e3937d23c269c, 0x30d1c31eb1d058123e0000193c46b137a0706e168b6983946878057d283c24e76175f0b66c23796e476a6c40e776e39314f06470969c3986ce3ba3833816cb71739f14f00031118e07068b6983946870193c46b137a6e16e476a8056c40e776e, 0x3fe1fe05c7303f23fa05f42307e40a7842593d61914302e54030b84020463d572c1fd3d11542bd13551e1fd0001273936cb0b930331d2f873405c05f23e2e30158684200ee32d6ba6514092a52410003110b973405c31d3933f83e7428430335, 0x3796ce39837a6e476a0e776e39069c3c271c3a62417d674c2e333e2b82433d83f21c901c7938668680ce4206443343263316094120201c900031174c2e339424e7343fa05c05f0b80462195aa4293102c47de1fd3e50f56666637b12430007cd]
private def sub_c_0_4 : List Nat := [0xe776e39071318e8317d283c68b69839424e0706876e176175f0b66c239325201b69c3c23c03c975c6f471d7173a62ca3836cb71c1c91552302332b80227cd07b3746766717c12410003113c48056c46b17d283c68b69839424e76175f0b66c2, 0x14f0006ce3a76cb3936e46e63c42450003ba3b871b2430000193c46b137a0706e168b6983946878057d283c24e76175f0b66c23796e476a6c40e776e39314f39024101d0440646cb3ba3ab6ce71a3a114f0003110193c46b137a6e476a8056c4, 0x7d61553f80b931d1872f84303e37343e71c31eb79205c42607d3358463f75843fd1d52410000193c46b137a0706e168b6983946878057d283c24e76175f0b66c23796e476a6c40e776e39314f3b239769c2416f43c22432456cb38338139f717, 0x6c23793a76ce38314f38939f71a3816f93af7092412e37136b68313937692527b822f2302333ed05c0a00870227cd04a08d37707f7de3d676726127922a4304124b64b418c03d3fd3ff7a212f0cd2f25641b24765791c40e24df12f000311393, 0x18d3fd4838461c32464302460001503c88056c476937a76a3866e16e469808d3af77124676e39312946024600076f77024600031101b0193c48056986b137a6e476a6c40e776e0706e101d7d269c3c268b3943a66f43c083c24e68776175f0b6, 0x76974c2467343fa05c05f0a00870b82195aa42931026827a81c3e54a80d20173fd11e14114100031174c01b2e30193c48056b17d283c24e07068737a6e176175f0b66c276a6c40e776e6e47132527b83f208d3da01c0b70460b303b1594fd3d7, 0x6ce3c239f3c038338171a6f93af7092412e312f1410b908873405f08800031112f0193c48056986b137a6e476a6c40e776e0706e101d7d269c3c268b3943a66f43c083c24e68776175f0b66c23793a76ce38314f38939f71a3816f93af709241, 0x1552302332b80227cd04a07b37707f3747de6713d619d7ba7b12612794df6271041410003ba3ae69c3c23c071b12f0000193c46b137a0706e16e414f38968b6983946878057d283c24e76175f0b66c237976a6c40e776e01b01d3a63a769c6f4, 0x37914f3890886cb3ba6ce1413b00440643ab71a3a10880003110193c46b137a6e476a8056c40e776e3930886cb3ba7137d283c68b69839424e0706876e176175f0b614f3896b68316c225201b7b869c3c275c71c71d3c82ca71b6f912f1c939c, 0x3c46c46bd71c3ba3836cb71a39f0440003c46b137a6e16e476a8056c40e776e39301d3b00440646cb7050ba3ba3ab3b871a0c53a17086ce38a01d0000193c46b137a0706e16e476a8056c40e776e3937d283c68b69839424e68776175f0b66c2, 0x73420105c05f24624a17554e1ed31b6602530007ac24a24a00064e65130e24600031115522f2302e32c605c84e07b42b3756740ff19f5444e214424100073673800500673a73c73b1c900073e73f14f0007407417421410007433940640003c2, 0x1294481c70003113da0b701c74c3932597733263d225b0ef1c345a4301292590002527af25a54e1ef7bf44725b00001e7ac1ef1ef0002060d844725a00001e20620600005e2062060003da0b701c3938668673db74b45a7121292590000b92f8, 0x6f411a2ca0646c268e14137914f6ce1c93980982412537d62e32c61c773405c05f4292a52b524620604c2f40d825932965d73d04400023520b5af20726725900031174c3d83f208d3da01c0a286842032925912d0dc0c14e21d81611c7430370, 0x3936cb3ba80539869f37983c2522537d674c2e32c61c77343fa05c05f0870b80464292192fe2a51912682742463d54a32e72f428a5f80ba0003c269437a3c46e176a8056c40e776e3937d283c2520443903a30ba3897276cb3978313ba243722, 0x2523983a769f6cb3ba3c871b72112f3907057283978316f40ba1552302332e333e2c60227cd04a3ed37707f7de3d676726143041218c7f33ff2f21c70ba0003b031463f1c70003113c239072869406414114f1c90988313c46c43a711a68e2ca, 0x5641b22537c603747623300085963f2095fd5a624616757c25300005e2f52460003791c76c27471b52410007366f03123783796c21c70003117b801b0193c471369868b6b137a6e40700887d201d69c0443c26946e176a8056c40e776e393769, 0x13652b2530003116b16ce3837d269c6c439f38171768b3a34cf76a8050e737a76e6e483c76969871315522f2302e333e05c3ed84e07b42b0c63777e323304a7de3d67673db26122a43041218c7f33fd3ff5591532f27a23e53d431080e2750cd, 0x6c40e776e3936ce3ba6cb4cf0b669c3c268b3a36bd72883123374c38171d2ca77d2512c67053c07092c75aa15903b3da05c3f20870ae4292193fa2fe2a57de19126881c03507e4203d542f79c4a830934a0d02003d104c12945c2530ae00012a, 0x1ea0ce3263fd6445f611e7ee7d825b00005c05f42915900031174c7d63937952fe3d82a519105c1fe4173fa43079c34a3d13e91295395321390d000031101b7d62e37b80193c47132526b137a0706e108869401d0ba8057d283c75e2416e476a, 0x3da0b73c46b137a6e473408d01c7d269c3c268b76a8056c40e776e3936cb3a37286bd83c76969818b1541297824266ba25b4fd3d222a3d71ea3fd11e52477e13613c4604b809e09e00031174c3c46b17694263e28491ae7824204fd05f3d7417, 0xcb4f20ae0003117b801b0193c47132526b137a0706e108869401d0ba8057d283c75e2416e476a6c40e776e3936ce3ba6cb4cf0b669c3c268b3a36bd72883123338171d2ca6980447d674c2e333e0ae0d009e43018c1eb3fd42684609e000159, 0x7e05c31d3036ce38171d7d269c3a34cf83c76957156c4096be6b86ba80e8683fd0ee1541334204114302e301f2b74283f04102f20d028f64a71f11d64e1d50d00001e91b938757411d0005ac22d2111671f80ae4e969011d4f20d00002541f6, 0xe737a76e3936cb7d283c0d02fe2a53d686813c4200ee30c42664a1eb2b54302281291505390d00002fe3d60b973405f05c31d4cf39311d2e52b74263f81df64a0ee8464303f771f3fd1c358464e1d513c0007ac72e11d0000b97343fa05f5aa, 0x3ba6cb4cf3a30b66bd72838183171d2ca23309e0b93037343fa05c05f0870b80d07c603513c56c4096b83fd1ea1ba47601d0002517c62f831d3932fe2a53d620086871f30c42011d2e55843f81c343013c0000b973405f05c2f831d6ce38176a, 0x20500c71d6c206738132946a4480520440705d061d04400037953c6ce09507000023022f05c27d84e03d01d42903c0440000193c47132528056c40e701b7b869868b6b17d237a76a83c6e476e3930706e108869475e01d69c3c20440ba2416ce, 0x3110f40ba0000833120081750d871d09e28f4d35d085c03946a06761e5ce38069968c0bc09e00031215523027d33e6c05ce48f6c10602a009e00008300817500f0d84d35d085c1d306704446a03908800022f08301131200817577c71e2090d8, 0x1553d67674013db43079e55915000031186413c00031107b0d000000c0081756bf08301131277c71f71e2090d820571d0d06c206738132946a4487220390523bb5d03796ce0988127347950b963b06700048f0ba0bc31d0d000031174c0bc000, 0x10419f2a11444f42375a035671f19e7be61a0c102d6bf0e23122f471d56e67709e52306715522f23027d2e305c84e3ed0d00c642b0f304438013c48f7e06cd7671500607a24303d47f327563a1e900031123027d2e422f05c84e07b0c642b3ed, 0x77c00c71d20971e71f17019f7c61c44ee0831752a131201102d00f35619e0e21041447be0c161a4f42375a00882e704c56e1e94bb5e333709e52306723004431838013c5c86cd0440000080d877c71e2052091707c64ee08301100c1c417500f, 0x77f00813c19f7c35ed34513c00077c0087da5520c713c00077c00c00808317500f1c45614d677e09e0000082f40d820577c0260832e677f06708863e18a7d455306700024417154908800008377c00819f7c334533667a0670000082f40d8205, 0x1b538069975e7223aa2330000440670110c72521701e90000440082f40d820577c00c1701f422b4ef08317500f1c41e94d677e17000077c00c1c41c85531e90000440082f40d820577c00c09e77f4ef20b13c5522711c47c355e19817000077c, 0x82f477c0831752a10116c12520e238826f63e2a029184c0603e40474aa3db3d479141725d0d23d351c18c72c5652d914985d25b00000820577c00c0e21040fb7af8346bf51924100071d3807227100113b423323300011a73674775771d5ce, 0x5aa26900073422f0b925f0bc01d48f26900031107425f0007cb17556125b00077c00c00f5611c42410002332525ce0080d877c00c0e210424108317525b2e75d00776d61d38621c44d71d300023027d1552e322f05c84e0d042b0c67e13ed044, 0x7062ba2bd05c70b03a3fa0b93f225f7d62e32d97e17052d33787e05103db2bd00069868b2c984f3e42d300026971d7343da7950b925f0607d648f03b6b26987053817227213af2bd0006c480528a2ba00084553c37939868c28a00026903d075, 0x69968c1930955514af86019300072a5312d500015a1985c92d300063e20971e4ee2bd0000080d820513a2bd04c44913a00000877c77d7c625b24225100c13a0d82f42e773d4ef26f7da05426a5611981be7db8355737ca50b0ff12a67a4df269, 0x3a61cc30a56f2f50003b03141d45742f30008056c40e776937a76a6e42ea37f2f10002b176e2ea00001e23223200000c0114ee7ca4610dc0e200820b4ef1811616fd17901383131b71d3124490c446c04c5d03190772d561d2cb0253813b4829, 0x3fa5aa07e41101f4102f52f73f014b7132527b838837f6d930869f3c269c0456cb3ba3ae6ec30b0003c480538883c1ea2300b973405f3b11d511130771e1874e23080001bd3885743070003933916e42f70000e72ea4c63881bd2f36df3986d3, 0x1667b31866347c15a26372113170006f96f83a63160003783936e831300001d2f00193c48056c40e730b4c61420892b13786e130b0000193c46c480501d2300b973405f5716be3034096b83fd31d6ba0ee05c56c1ea15443001b8684202e3428, 0x3fd05c56c3c46c43a63a72b76d36ce3ba3813136c708913376a4c61e53886b46b339f2b70006c48053964cf3a62300b973405f05c4284301ea0896e44c61c12fa39138869c3a339f32438671a1e532b5881e500031654016e0e8317588324000, 0x3fa0b801d0193c48056c40e76cb3ba6ce09a1cd3243786d075532837f4c62b16e10391ab48a3240007fd6eb3b83280000896ec4c63841bd4733240005ce11a0b97343fa23005f5aa07e31d5716be8683034096ba0ee42041101f4102e31546b8, 0x31d5716be8683034096ba0ee42001b41101f41005c2e342815443056c6b83fd1ea0b801d2f00193c48056c40e708780e2b73242f72ea4c63881bd2f36df3b10a11d54762b700031d2303030b973405f4096ba15443005c56c6b83fd1ea5716be, 0x7343fa23005f5aa07e31d5716be8683034096ba0ee42001b41101f41005c2e342815443056c6b83fd1ea01d2f00193c47138056c42f52f730b5ce08780e2b711a3248312d43a76b46ce3883ba3814c63130892b70000b97343fa23005f5aa07e, 0x41005c4284306b81fe01d3c47132528056c40e77b87694c60892b12ea3781c32fd23c6e10391ab1422225ce08780e0f41211185c583c43c50e3650697c254e2941ed4d65e819f16127748c5e605322200001e2222220002220874452220000b9, 0x4660f41185c536532850e44908f3280001aa2300b973405f5aa15a2057c243c54e0691ed2943245e84d68631d14dc3280001090cb0e85e83240003110192303030b973405f4096ba31d15401b5716be8680ee4202e33f014b3fa5aa07e41101f, 0x1c208f4da0f80db1187bf29446a4cb07519f1c561a55e27032d0007ac2702700003781aa2306b83fd0b97341fe31d25280e3286e11c24da0db1187bf4ff54e20b32800031180e0b97340875ce3782306b83fa05f5aa07e1fe31d2520391ab438, 0x33112450e15a2057c222554e46a1ed31b06933257b61f1f61a83655a211100054f5e87b33320003113781aa23031d0f80db1187bf1242944385230251240003fa7341c208f43c46a7bf3310003111aa2300b973405f5aa3fa31d8056c46e16c3, 0x1aa1ef1240003c48052f02303030b973405f4096b83fd31d6ba0ee05c56c1ea1544305716be8684202e34283fa5aa07e41101f4103881bd2f383c3f014b1fe2526c40e737837f1aa2ea6dd76a32832d0391ab11181e69f11a3c269c6b42c5831, 0x6c41aa32837926369f54a3c231b69c57b0451c847f56f0503310007360093280006c36d586f2250000b97343fa0193c46e408f23030305f4096ba31d15401b5716be8680ee4202e33f014b4110d16b83fd05c56c7132527b80391ab3314b9498, 0x452c513d8316cb3ba3ab3ae72237411a68e1e87af54e8342fa0d825a45d09213d0003111b01ed31b57b1a81e863767535d1e800071a71c38c3740003c480583c7133317c27cb7bf4da77f3792635f554a4ab20b3310001e23c46e43920b8713, 0x23005f5aa7b801b0193c471301d2b722211131d3034096ba5716be8680ee4110d12523fa6e408f2f005c56c6b83fd1ea07e42001f4101542e33f014b3884301bd6d93081c21243314b90753928054282f383c1b07b56c437969f3c238a69c18e, 0x42843056c6b83fd1ea01d2f03c47132528057b82b72223881bd83c2f31116d96e430839212422537913d69f0081c93283c238a38c83114f69c1410452c56cb3ba3ab3ae7173747461e825a54a1871ad64111100074374474525a0003110b9734, 0x1f3f041014b1112ca2cd00871d00c77c5ce38029530b7207222223ad2c03881bd69f6413c271e30069c3966cb56f1281c517a15d6fd1110000192303030b973405f4096ba31d15401b5716be8680ee4202e33f014b3fa5aa07e41101f41005c, 0x2cb3807207223ad3ba69f3c212469c3884c60892b13786e11240008056c43963b06cb2f739285e6e13781240000b97343fa23005f5aa07e05c01d2f031d3030193c47138056c401b7b857156c4096be6b86ba8683fd0ee1541ea4204114302e3, 0x1201334202e52bb51f1210003c46c43a631d2302fe3d68680b93fa0b81212e30467854203d543033530c72c5701ce1210000b93fa0b823073405f3f83f03e343078912114b4381210003ba38131312800001d0193c48056c40e77132ca71d5ce, 0x5f05c2526fc6fb2b516e39765869d6a20e820e1ed30e3a026f6b383163e2110e94f51c50003a63a76fb13d0003c48056c40e73884c62ea2b13786e11421280b973408737d31d2302fe3d686829b2f03136cb3803a63a76fc1211bb4260ee154, 0x5a61e80002302fe0b973405f05c31d2b539416e1e80db2fd2052f44282ab77f2bd4c20341e800031d2302fe3d68680b97343fa05f5aa07e23e2e37852ab42042f64732a1e80003c437f7f03b83ba24339070a71c38412f12f00011a2300b9734, 0x2e01960f44382bb0004be4772220c149b2354f224d14043e2b700015d1794f224310924d00015d1797b959f2430007ac24d22200013d11a0e74c62ea2302fe0b93fa30339769d6a20c51e84be47727049b23723549d09d4a64c246e7ee2c4161, 0x12f3bd3a118e8311e86dc8423b069d1e80000b93fa73409a11a2302fe3d629b2f031d3031e868f2b72b539416e8442bb2c023123549e03505263e31b2110e95a95a65f27ee1e800024d2c046c1f02c00004f224d14043e2c00003110fd0c162b, 0x6c40e74c62ea2b13786e11421287f03983a76cb3b812f3c269c3b03ab69d6e70c53800c500001d23011129b0b97342f00193c47132528056c40e701b7b87d21683884c60892b12ea37837d23c6e10391425ce0871281213843b813d6d01c5398, 0x7137b84c67f00892b12ea3782f76e11425ce1280c512f3b81c52c50c50006c96d03813a66fb2c50000e74c62b176923029b2f03b81c56fb3803976e769d3ab3c069c1c50003783c48056c43136cb3803966fc69c6dc3c23a375c12f0003c4805, 0x43072b01c15205c7f62cd0003126c16c219583e42c3d618419619500019534443006520d17430331d7f81950001c50f62c50007db59a0d87b17b21c500016320b1f477f4ed5528331c412f0007474cf68e1280001e811101d0193c48056c40e7, 0x26c0007ac3123370d86f26f17782f826c7694133380f842c01c29d17305c72b4301527f626c0003113282377363121aa16320b1f45525f216119f1c47ee1ad5ec83336b5c33370f11a31953796f16f234d7782cd19500076942c18417329d0f8, 0x6be7d60602a03130003111aa7363122e720b1f416326f63d1957be32819f1c463583355036b7b667a0f11a319255f26c3391966f237926d6c16be7d60602a030b0007ac26d26d0001aa3126c26c03797696f26f126c2f833820d0f801c16a3f2, 0x4294174fd2b47f62e30ed42b3f41ae39000041780428c78479a4263f40ed3870007d67343fa78704705f2b437c0004143f719b3750006f26f17787691174303ee17333100063567a36b32a0003117363121aa19255f26c3391966f237926d6c1, 0x1aa1a810c36b5545a960c0e87ee2631ad4fb55f3313791c72f96c16c237a37583e3103d61741bd4301171220be31d3e43f53d57d62b479f37c3873900812987f640e4150d26cc56d34b34719b30a2e251a4e862369b3ad37c00031137c07b060, 0x3783d61741bd1991990001990b960b1990004307d64292b429824741b7f625d5683f53d515241530a0513fd6c444c46c1990576233b23bb7433a886f6cd0a61990006cb6c53b53bb00072a77b4e03b200031100818625431377e1f2736312328, 0x2cd1732470813d531300031132826f1f277e7d57be0082ca1aa7363122e763d2541865507b63130b532a35d37c5e45ee1ad1996f16f234d3487782cd1990000082541867363121aa26355f0e81ad3281c914f1413791c72f96c16c239237583e, 0x34942c6392982477914174292b479f3183f53d525d40e41534b05135d0510005d705144c4b030a6236c43bb3a86cd6c70a605100031107b3497343fa60b5aa0472b434900031137711431d7d64172b241b07b37c0003112f83487787d6318769, 0x7367d63bf6c076937a33e1736f072b42a4302cd10f10f0003117d67363121aa3781966f20603792a06c13bf0005e35e436b32a0003110082ca1aa7363122e763d04c2543282633136f26f03792f93926c16c283e3d61961741bd32a43037c, 0x511ad32a3cc6c06c237a29c3796f05aa6f12f819734234d7d63f602133e0510003117363121963bf29b6be5714fd3cc0000082ca1aa7363122e763d32805132a3c83370510003117363121aa10f0b931d0db60b6f23796c16c23442a042c3c8, 0x2477f63184297912b479f6243d51541522e375804740e3ce3de09b3a84b05b06c507549a23b05100031116320b1f46543cd0744e247a4b04400913de00053d3e42393cd00001e2392390003110082ca1aa7363122e763d2541863287b65540e8, 0x490007ba83463325219900020b1f416326f12f2c51aa7363120082592ca64b2e718625430b57232863d1951f223777e7d57be04c23519919d1c805119e6338365ef3651ad3136f26f03792f93926c16c283e3d61741bd34943037c42c639298, 0x3926c16c283e3d61741bd34943037c1220be42c01c31d16a3e40493f52987f67912b479f3876245df40e1322e234b6cb6c56283b537249a05100001e7ac0b941307b3f242c05c41779842b7cd2e341a4293e472b42a40e2600491103d43ea79a, 0x16320b1f426f12f2c50082350517c30be5527c80510007b135d5ca0be00020b1f416326f12f2c50082592ca1aa73631264b2e763d2541863282372351951f277e7be7d530b5720510dc7ba19912e5ef36536b5a97ee1ad3134fb6f26f03792f9, 0x5a118a5540e92461743537ee05260f1952600003287d57363120081aa36536b5ee5a10e924618a3530521747ee6100f11953682600001aa73631233704c1923c84693cc26c1950005c34fb0f117400055019d6335ea36512f0000be59b110000, 0x6f23792f96c15dd30b0007363121aa29526c37829b2216f25b53792f91876c17d642929805f7193da04326c0003117363121aa6c06c237a29c37980e6f06f15b62f80f834d1de42916a3d826c0001aa7363122e76383287d526063319d7c156e, 0x520b93031874973de0007363121aa1553313791c72f96c16c237a5dd2981732a03033db7a94303494292b441779137c2b225d40e5df3762e26143130003117363121aa26c30b6c06c237a3796f06f13482cd34d26c0001557363121aa378221, 0x7426c0003287d54f418a35305246f1aa7363122e754a19526c4fb3133e06c06c276937a3796f06f12f81177d64301731950007363122951aa04c37829b6f23792f96c13de7d64293e07943e00002981737194300431223da31d16a3f23e0000, 0x18626035d7b163336b5ee0e92464f418a35305246e46f1957ee2631ad4fb56115526c3786f23de3792f96c13752a02472983494292b42b225d7580473773d362918c0433d51950003111aa7363122e76c06c237a3796f03312f834819a579318, 0x3123376f26f13787786c276980e3382cd29c5aa3e51973423f63f702129d1724044213fd1580cf4303f30eb0210007363127ee30b6103cc26c00036b7c163326000031171f00830e2542ca12f7be1aa7363126462e763804c32871e2092be7d5, 0x3e45f63db1100005fa6e43c470739858c6f505c2767346010b911000005171f71e20916320b1f41aa73600832831225923530e2372be1862542ca7d56462e763811012f7be19519f1c456e2605a118a5540e91747ee26c6106c2021379021000, 0x3411967207223d612f4df5d02731431100002cb3b415569949a0152c32cc78284b2577cd12f00056e71d02631254e6c06c27d276937a3817217223c63828556ca4e22cb3b315569868b2c12ce2e17036d81b24305692453791b46db11012931d, 0x68b24570319500031171d2cb3126c23803410f472072201c31d3b405c49a2b22cc25717200071d0263124e24df24f05285570664746e46f72072252c2d02bf38169f84b0aa12f00031171d0263125fa6462037ee21f56e6105af1105ce221380, 0x27136b1be1105c34fb1955d00772363535af2cb1721555ce3816c07217692c16dd1174301b218855756e8632ec55417e05a03347002100071d0263121f412f2365af2cb1551725ce3813796c07217227d276937a3c63822c12ce3b36ca6d8698, 0x12a2317ca50705a0002be2ac5af0510007360070070001f416305120971e71f0214ed4ee7ba0c17c62e06fd0082592be02100005171f71e20916320b1f40210d87bf0f67fe2c56465fa5e754e7c359a83502677d2010c17b131271d013237123, 0x1856381ad22f05c3f74143401a56ce1721720003791883405aa41405c3d74ba1851850006ce5661721851a55aa18800053c4ba0951720007ba0dc0c117515a19805a40f4e64ee8132ac15d59a1100000ff12a13605a59b2be2ac52b05a000136, 0x23623120e1f61662be7c677d11a01231220c0071f46470d82f45197db2531100c183483012e1803458184dc35d1c804c2e783669043d43b5ef5611f80727ee4b05c34fb1726c16c24c53440f483e6ab86901c31d16a049371713185000379268, 0x7d427600031271018819526825705c0ce3d722f1a51ad5aa63d2d71880003f74141a52570003113126c16c24c583e8693d67131a41950003113127147151a43c53d66ab83e7d26c018800002100777d7c61850dc823519185000311021710051, 0x8177d63132c32575011a471386a8161838143db18b34a6046080ac79c4a67ae3fa0941850003117d67147158141a47673130003113126c16c26ae4c52f08697131a42c330b00080006005c7952c300083011a3122f42e74dc2ec18035d5ed636, 0x1615520d44cc21018a1c85232445f22e664b8062cb44f15522f31305c3b48157217222ce3a969502100031102171020c0071f411a3120121852c51c577f4ed1983450dc0c112a8344ee2091612315525af1862541885f220304b27664b30b0ce, 0x4b91e21ef24a49820b7af02124c17902f46c1c50003fa0193c47132526c401b7b80394b91e21ef24a49820c7af02124c17902f46c1850001f402171000720c18571d0110142360261b55af2c51c577f4ed1980dc7ba0c112a83412e0e44ee209, 0x5aa0752fe3d629b3fa2f031d2522512b517c02f24e24c27620b0e24df0fd12d2c51960f45558277ee1614ea12d0000b973423005f5aa0753fa07e1fe60560c7ee2c500024e2528345504df3293288318592760003fa0193c47132526c401b7b8, 0x3b169c3c26b78318590b60002300b973405f3792f005c63c24e2075aa0753fa07e1fe31d20b0e24df19d1c42766052c57ee21d7be5065c95570f91bd52143012227600001e21d21d0003111960f44e94cb7ee77e5492760003110b973423005f, 0x8056c43ba6e86cb3813b43966d569c3aa3c269f0e00002301240c50193c48051e883c1112fe3d601d29b0b973405f5aa05c2f031d3037132526c401b7b837837908e6d96c708976a1851c507512d63c16e0e030224e76120775f0b6276542641, 0x49820c7af02124c17902f46c1850003c46c48057fd1853b83866e86cb6fc39669c6dc3c23a375c1850002302fe3d629b0b973405f5aa05c2f031d2526e972113d38011a6d068e6fc2b516e65863c0e820e1ed0877af4f22bb8340751850003c4, 0x30b0003bd3c271830200031d2302fe3d68680b973405f05c16e6d13a630d4287851fd4301222c50003803866e92760002301240c50193c48051e883c1112fe0b93fa73430301d7132526c401b7b81aa0e018537f6e422508f0394b91e27c27cb, 0x37d6b43c23c07272c50000896e476a4c66b338838b6b42c50002302fe3d629b0b973405f05c2f031d3c46c42c563c5ce08730b2bb65830d2bb0000e820e4f230d0003c46e16c48057fd3ba3b46e96e76c93023ad3ac7096dd3c039471870a39d, 0x30b3380ae3423e010935d3404f267923123518749e3400000b963419d7c155063727132e4c73e000005e32e32e00083110436536b84863719f1617c62115a13420007ba83463436533800020e30d7ba83459f36530b0003c48056c42f77fd2c5, 0x1e81112fe0b93fa7343037132527b87af2bb6fc3ba3b46e96e76c93020b23ad3ac7096dd3c071834071d2b704f2b70006fc0193c47137af8051e883c01d23011129b2fe0b973405f5aa05c3fa2f03032526c47b863c5ce11a2c58312b7092096, 0x9249611a1ed8480692c534219f5cd2c50000193c47132b70e26e120c01d0c52f72762300398051e883c11129b0b93fa2f03036c47b82bb6fc49b3b409271d84830f11a7c62c583131b63e2bb00001d0c50193c42f72762306e10396c48057fd, 0x193c46c42301241e81280b93fa71325201b7b80b61853926e10392c502f24c17946c0b60002300b60193c41853926e10391aa8051241e883c01d11129b0b973405f5aa05c3fa2f07132526c47b82b720c0e22bb20715d1f07ca63c46c3705ce, 0x80583c1112fe3d60b805c01d71325201b7b824c17946c03918539208f6cb12d37837f1aa6d57fd3293b86cc2b83f81df3e34303f77891bd84632d3fd2c50000193c401d23003918537a1117136c401b7b86d96c712d12d0006e46e1378185000, 0xdc43e1850390b60000b97343fa08f3922302fe3d60b805c7851eb1df42647f3f78461c23fd32d0003a72300b973405f05c31d4303f80f01221542e34004266ba51e1ea3e51313fd3020000b93fa0193c46c47340b609a3a72301241e81280c5, 0x2300193c401d1850396e411171301b7b81681e81213b82ca3ba7211210002301112fe3d601d29b0b973405f05c3fa2f03030193c46c401b7b81241e80c51280b63a709a2c530278581d1eb1bd4281df3f04263353f78463fd14b1cd32d56f, 0xc537f0032761aa8056c40c124c1f043e0e27fe7c72b73988567201407bb0030000193c46c41211280b601d6e43787132301851240c537f0031112fe3d629b0b973405c01b17915d2bb3027851eb1df4263f78461cd3fd1680002ca2cb71d124, 0x3880e02f72766d33976df6dd3b13ad3aa69c6c938b86f71a38e0c50000b60b93fa73423001d0193c47138056c46e41853781211240c537f12816800309a6ce6d33b43976e76df3ad0030007b80193c471325223001d18503946c0b66e4378124, 0x3d68680b97343fa05f5aa07e0b805c1c41791213a63961ce6d34263d42f70ee8461544203fd43001f1c130741071f05312448216800004c02864a12400038831d2302fe3d68686cb2f76d31d04303f81221fd1210006ce3c48056c40e72b14c6, 0x80509201b02f05f05c7132527b871d6f871704f1241c50a71e824a17555e7be2b725b46b1d12bb0000c11f00ae2b700064a2062460d82bd1e82537c619843b1e800040f7db81f8351f02078131e80006c48050e72b14c638812883c31d2302fe, 0x1d0190b60030b93fa3c46c473409a0c53786ce3ba8050e72b14c638812883c23011129b2fe05f05c2f03037137fd6d33a63976cb6df3b13ad69c3c238b3c07278312bb3803813aa71a64570832e2bb0006f20193fa3c46c473409a6ce3ba, 0x1d8056c40e70032b14c63880b60b93fa73409a6ce3ba2bb2f76cb39669c3c20c53786c73a372883139f6f209201b02f12883c23011129b2fe05f05c2f03032527b871a38038671d22871704f1241c51e80a724a17555e7be2b725b46b1d11e8, 0x3e52a743001764a3fd0d814e1e50003c714e53914e0002f76cb6c731d2302fe3d68680b97343fa05f5aa07e05c42041111d2e501f4263f81df4108461333f71e53fd1e50000b97343fa23005f5aa07e05030c41042041101f2c50000193c4713, 0x63c62b0871964761210003110b601d0190030b93fa3c46c473409a0c53786f26c76ce3ba01b02f8050e72b14c638831d2301112fe3d686805f5aa05c7132bb2f76cb39669c3c23a37288311e83ad69f5ce3812c51e50ee3354266ba42818f1eb, 0x81c2e501f1bd3f74283f041014b2f343e3087090393c04df70586f14b0003110193c46c401d8050e70032b14c638812883c0b631d2301112fe3d686829b0b93fa0b873405f05c2f001b02f09209a6ce3ba0c53786c71e519d1c41213961ce2c5, 0x1e512525114e53952471a1391390003786f225263c1245ce32964a2060d82595b225350b7ca1e500001901d3883c46c480539669c3c26c76d931d2302fe3d68680b97343fa05f5aa07e0b805c71325201b7b84263d40ee8461541334203fd430, 0x1fd43012214b00001b0193c401d2f011123029b0b60030c56ce3ba3786c71686d91216c48050e72b14c638812883c31d2fe3d68680b973405f05c7137b83a63966d369c2f739f3a314b18f1eb4204300ee33530c3f81226ba4002a73e51ea3fd, 0x8056c40e70032b14c60b631d2301112fe3d686801d29b0b97343fa05f5aa07e05c2f001b6ce0c53ba3786c71396cb2f76d314b42041111d2e501f4263f84284108464302f53fd13900038831d2302fe3d68680b973405f05c0ee3354264281eb, 0x24c1792b53fd46c1310394536c337808212d1110006c43a78050e72b14c638831d2302fe3d68680b97343fa05f5aa07e0b805c2f042041111d2e501f4263f84281df4108464303f73fd1bd1cd2f51c147356f2f716e47f6d008211d0000193c4, 0x3983a71116c737837f7fd2766df8563973b06cc69c3b86cb38b38e71a1110003110193c46c41393a712101d8050e70032b14c638812883c0b62301112fe3d629b0b973405f5aa3fa0b831d71325201b7b811d0ee4266ba1eb3e5430302017122, 0x14010b83066e4d11981110003c480571d5ce3806937203883ad69c69f3c20b600001d0193c48056c40e77130b60032b14c63881112ca71d5ce3807207223ad3ba69f8563c22f769c6cb39600300001d0193c48056c40e70032b14c63880b6139, 0x4fd7943da01c1853d70468682b118d4204034c63fd3d33888466b802083c69c4263d241c4123c22187e21113922a812611d53969f1362c75321110003923790e011d0004268056c40e72b14c63a74cf3a67136d32f737f2a71256c76f25391ce]
private def sub_c_0_5 : List Nat := [0x79505c5aa07c0c67d62a038874c2fe3d81fe2191917913fa81c3e579c3fc8493d13e912213f52413900083e26841712d0003127d26c03883436c16122681210003112d001901d01b2da6c43a63a78053960b63ba0e70037d62e47b874c05f2d7, 0xa21eb1bd1d84760a20003117d679505c08712d13905f03d0227cd68507f23a4a23d627313900031179505c3c48057d62c66c43962e35aa07c0c61393183ed7ed7cd7e143035a11337223a18c3df3d67a23fd2733d460c0cd19755b139000311, 0x3c46c480539638869c3c23ad69f3817d62a73ba2e33ac3161390600a214b05f4fd3d718d3fd8466b84263d21eb14e4301250a20007d62e322f05c08704703d12d84e4ac7e125d3e44173db14b00006038884c78215918b7343da4300860b7, 0x84c05c0870ac07c0227cd12d7ed0c67e137611337246643023a3df18c7a21973fd3d46120cd1390003117d62d722f14b05c08704703d0227cd12d04a07f4ac7de25d76740141410e1af10e0007056f41251250006d46ce3943b76e08053ad125, 0x7093c012510e13974c03912478215918b7343da43008604618c1bd4780a200031174c5aa6c70193c46c43a73a601b7d62e37b87952fe3d819105c7914173fa7a03e504607e79c42f3fc7de1c08494201c53091241240005aa7d62e33c422f3ed, 0x7132520867b803d6d36ce0a237f3ba0b62d06c73a371a38038631668584f48a20b23583424d2c046c24c0a20003110193c46c43a73a66d301d37f08976a80539638869c3c26e46c76d92f76ce0e083c7130b62ca0037d625201b7b83ad69f0a2, 0x3d3a368584f48a20b8341256fb71c3861250002520b62d023524d2c046c24c12500037639234c26e61f12400031123027d2da6c480539601d38869c39f3a74cf3a60192e422f05c84e07b42b7e11550c615023a3e43db7913777a940e372221, 0xb611a25d12169c39f3c21ae3d43ba0a21240e03783796c769f3a31253ad71a3803862280a200031101923027d2da6c480539601d38869c3c23a74cf3a62e422f05c84e07b42b7e11550c615023a3e43db7913777a940e3722217132520867b8, 0x3103db7a940e0a200031101b2da6c43a73a67132520037d62e401d22f15005c84e07b42b0c623a0a276969314b0a200031101b2da6c48053962e400322f05c84e07b42b7e17d61500c623a3e43db7913777a940e37641771325201901d3a63a7, 0x227cd07f0b600031123a07f07f00001b2da7132528056c40e700301d0193a63a73960a26fb0b67694c66932b110e1850a200038838669c6fc3c23a371c0b60003110037d601b2e401911122f1500a205c84e07b7e142b0c637737223a4143e4, 0x1351250000e72b14c66ce6fb3793922256cb37f3b87fd1250003113887d62e474c78e05f4fd79429c3da01c3d704686818d4033fd3d38466b80204263d24128491117a37e21221110003a71312b951e11100001b2da7132520037d601d15014b, 0x37d62e401d01910e1852b14c63880b674c78e05f4fd79429c1113da01c3d704686818d4033fd3d38466b80204263d24128497a37e21251223ba11d6cb2f76d32b813051e0b60000e72b14c62e46ce3791253922a82252b837f2761266fc52e, 0x3b88122746cc46c30a19d15e5e948a20b10e0006c46ce6fc1246cb6d03b884f6856fb48a2b820b2358342c011d0003728056c43b40e06e71243ad85611100031271d3807227205ce0773b46db6993ad10e0003110a201b2da7132528056c40e7, 0x8050037d62e40197b86e418537837f2d77fd27622f1503ed05c03d04784e07b7e108642b0c63771ae07f3d43e43db7a922179141740e25d0d23724153d34ac3ea18d18c1521494003ce4570bb10e2ca11111d39869f3c269c3b06df1246cb6d0, 0x7f3d43e43db7a922179141740e25d0d23724153d33ea18d18c1524003ce1110c53920e072211d2ca1110007fd39869f3c269c3b06df3926cb6d03b88122746cc46c30a19d15e5e948a20b11100031101b2da6c401d3881282f10b60a2713252, 0x1287af2527222ca05b6ce2b913130b4532fc05b0003922a81266cb05b3b81041406cc8342b852b05b00031101d27601b2da6c48057fd10e3881282f10b60a27132520037d62e40197b822f1503ed05c03d04784e07b7e108642b0c63771ae, 0x2da6c48057fd10e01d3882f10a27130037d62e40197b837827611174c05f2d74fd7947343da01c6c33d70860b704603b86818d4203fd3d34788466b80201b31bd3d241243032512205b3ba2d00e03920c53982b913185645353f7202fc0e805b, 0x3d708604603b86818d3fd3d34788466b80201bd3d241c4301220c50e03922a81266cb3b86cc2b813052e0c50006eb6ec3860e000001c2da6c43ba2d06cb3920c51351316d30c50003da0b77342e445360709b6d32b953f67210b0c500031101b, 0x30a09b6df6563ad10b71d72038009b00020e1ed2c083410b0003881282520e03922a808e6cb46a3b815b7216cc2ca2b809b2594b04921f00e000031105b6c701b2da6c48057fd10e01d3882f10a20037d62e40197b874c05f4fd7947343da01c, 0x37d62e40197b87fd05b6c70c522f1503ed11105c03d04784e07b7e108642b0c63771ae07f3d43e43db7a979141740e25d0d23724153d34ac3ea18d18c2631523dc4003ce0e03ba2d06cb39209b6d339869f6df3c23b069c05b0003333972b8, 0x6fb64c3863c665030e0e00003113e43db7917a93ea37740e3723ba69f3c269c3ae3627226500e81ed30e53a8625ec1171f24fe0e00003c67210c50003ba6ce6ec3983ae69f69c3c209b00031110e01b2da6c401d3881282f10b60a2713252805, 0x6fb64732c11d0002b924c1796fb5673b81110002b813052e10b0003116cb7d62a72e405c05f04784e1503ed07b7e142b0c61ae07f3d43e43db22141725d0d24153d318d18c4003332fa0e02b830a6480e00003ba37f38883c2e40e03b13982c7, 0x7d62e40197b838812810e05b2f737f2a76cb6d93ba09b0c52ca0e03da79501c22f7930460608682d74fd4204032253d718d3fd3d38466b80204263d24121eb8491267a37e210b11152e11d0c11310dc2f92e78665f183e05b0006cb52e1310dc, 0x8312bd5f327100826a1f818171d3124ee1617ca5615574611982d30dc36b5e55e11930544e28552327225ca83736a5aa01b03d25f73405b00001b01d2da6c48050e72f10b605b4c61422b118501b00001d01b2da2f10b60a27132528056c4003, 0x4c05b63e4498630a203d4b103268c0a200005c70b0b93f225f7d64297ed2e333e04a4307e17783d051009b0a200001e21309b00001101320b0e24ef83173d31b00c00805b0ff12a6364613457ca59b05b00001120b0e273d00c01331b0fa4ef, 0x77c00c2528311d309e77f0a20262e663e2441715f35572711c45550a20000080d820577c25209e77f8310442f400c2411987c35527da20b27140636b13a6360ff4ee7ca7db0a25d02d50770a20000080d820577c77f23022f05c27d84e71d2e7, 0x55256120b0e219840636b13a0e000000c0080c15270c500018a7d45530b60000440080d820577c00c2330a21700e21041440c726f63519f7b15521f27be77f19e1752a12076bf5a959e2370a200023371d22f3807220b15ce0440082f40d8205, 0x80d820577c77f00c5611611c44ee55e12a52710e0000080d820577c77f04406771d3120a26c238172285523027d1556c076929d22f05c84e0d01e92f40b65610e019863e2e766d2d50ff10b0000c50080d820577c77f04406701131200c, 0x10b0000440082f477c00c6365ec7c17be61710b0001e90440670113120082f40d877c00c71d15523027d0a26c06c276929d38172285510b1752a109e0e210426f63e2e76d66365ec3457c17be6170a20001e900820577c10b7c67c310e19810b, 0x41405b00077c77f31263e05b1ad05b00017983510b0000a21e90440670113120082f40d877c1752a109e0e226f10b3456361112e728f63e09e00077c5d06d60771110000441e977c0670110080d809e0e226f1042a100c10b19f7b15526177be, 0x19817565e04400077c1e909e05b7c60e005b00009e0c50080d820577c77f0a21e90440670113122f400c71d10e1980fb7c310b4061700b655236b20b63605b20304b2ec2e75d00770542cb0c446c63761d3813b469968c3600955aa4914fd773, 0x4409e85801102671000c0087c37b229410b54d7b14ee7be12311554c20759a7c04f48571671714cc0a200001104477c00c0081981be7c91b17c32947b180782077f24c7fb0d44cc09e00000802d15a19865e05b00000820504406701105b02d, 0x2442100e055f1111a25bf60c1f41110005ee10e31959f64b17f11100001e20f10e0007ac2780e00005975967b10a200001102604477c00c00809e8580a20f634577f4ee54d0ff12a1c40e054c24c1f04ed09e0002077b64ed6367c00e000077c, 0x71d1241a210354f52b31964b7b82cb7f780112400001102671000c71d5ee10e31924364b7b82cb7f78011240005bf60c1f411d00000805b01109e21c22377c04415a85833680b3450267c554d77e7d500c7be1b571071d54c2077b60e40a20d4, 0x64b11100000805b01109e21c22377c04415a85833680b3450f60267c554d77e7d500c7be1b571071d11115d0e40a20d42444fb2100e912e0e011d1245304fa7b82391258011393137f91110003111a413900071d3b43b3722125000011026710, 0x14200000c77c7be77e0081b504471d1797c08571710d42100e061855f1a213a00000805b09e22377c04415a85801102621c7c554d77e7d500c7be1b571071d34533680b1111797c054c8572077b624417111d0d42100e055f1a25ee82931917f, 0x54d7be6307b15e57b62070dc85877e7d51b571071d13a0e40d41424fb21010c0e06181a255f54f1245307b844f12514b1240007d61817147151833c52dd4301492d927d2173db18b7a986c05f42914b0006c480549a37b8451490001232234fb, 0x77c05b0111b502671004471d09e22321c15a7c554d77e7be1116307b15e50dc2071246171f413a5bf1940f22104f614e4ca64b55f06f1821da1110007b814812523014b14e0007ac27e13a00000c11104477c00805b09e15a01102622321c7c5, 0xd80f67bf29408311516216119f1c47c321c4e91711420147fe1a34f661a1f41620001151b508302671d0d80f67bf29454d82362f19d7b17b221c4e917121016224f0148067fe20b4f616200077c00c0085e519d7b137059b12400000800c, 0x6467df31963257f5ee17015522f23027d05c84e2e30d03ed42b10517f01671586b3b47211db2564304120e50c80007101258011391493d67670603db0c801601600031137717f0007ac2551700000087b882612544f14b16800061a66c14e14e, 0x7107147153c514e1393201687d60bc42b0160160003d606070c2e516800031136e14e00024c17954c0e500000c77c11171f71e20905b01102671004471d0081247be0c124c1f027162f19d7b17c159b22321c15a80b1620f24fb0e914e168530, 0x64620c3195a51710161897be5fb0d40e02101890000c800877c11120971e05b0110260f64ee22321c7c433680b7d534519800c71f71004471d64620c0543193215a525724417118255818a1c84f454c0e91f05e41897391890007ac283182000, 0x18919363320c5bf4b51f054c0c80007107b812580114b3c51938651491e42d94303f819300005b7101897b812580113914b1931890007f930319300000c04477c11171f0080c81980e520971e05b0110260f64ee22321c7c433680b1b571071d, 0x72260a08414601c08400000c00818924c1790e511119820c63118900077c00c00864620c4b51117be1f059e5ae7b115a5a01e020918900054c7bc19859c11100004477c00c00805b71001102611120971e71f0c80f61983364ee22321c80b0e5, 0x70b41725d0474153d332318d18c40018900031110710700000800c77c0111b50260c804471d1890dc20771f7b609e64b22321c15a20c3197c58581ec4ca54d5a05a577e7be7b11717d555e0d413a06f1424fb7dd21004f1da4684433b3320282, 0x77e7be24417119c7d51895556bf46646a19d0d41424fb21010c0e01e65ee54f7221033b33a91a452b6983d62993db5bb1a70003111a71a400020c00800c77c0111b502671d06f80d1da3b31258013202821077223c57d679101c3aa14905c5bc, 0x5581c500004471d0085fb7bc13a1af1c000000800c77c1b504471d19d1c417915d8200e40d456177e0e02101af00001102677c09e5b32091ae00008400800c77c0111b50260c804471d0dc71f7b609e64b22321c15a20c0543197c585854d5a5, 0xc1f00c171d3190265e83661e53b38013201077221e801c16a3f20631e91e666d60208d1e50003db2734f91e90003110630630003113731e800071371586e1a41db3d668b2731e500031133f1db00077c56154d1892091d300077c00c1c41c8, 0x21c15a0e56471c07be0c11f02712aa1625a32441711c557f1d319f1617c57c418971e62f46a4667c180b5a10f218a7dd4fb0e954b04b1e517015522f23027d05c2e333e84e7e10d00632b21e93d641707f8604297210272980010840000110f2, 0x83e7914911a700071d3128630773810ce26861d60337918900077c00815a1987c300c10b0261b153082711512400004477c00c0080110261a708464b64620924c0e51241980840001a708400800c77c0111b50260c804471d20c0543191ae223, 0x44043e1f255322b1a71ae6c06c276937a38172272161d3b33823796986ca6ce3587343fa09a1c500000819877c15a7b271d5ce3807223b468c6990957347950b935806064d1b31ae00031271d57355720304b1896c22f03807223b468c699095, 0x64682482f0543197ba67e43e64717022f23027d05c84e34e1d35ce3807223b486068c41406d1c500031271d6c268b3813b37221d30000c800815a08477c0fb0441982941240773127c300c10b1be71d7b27b15e50dc71f7b664b20b0543195b3, 0x4ef24919c00002654e64b1f471e19c20f00077c00c00800f19d1c417915d1fd5e54e40f684a4d612a1fd00000c15d17977c1c40dc71f84a5831fd0000e20c754e1ec0000840c804477c00c71d00815a1980fb29410b7c31243121c577d251823, 0x77c00c00877d7c62518236461c500077c00c0087be24c2711c564671f7b68235ed19f19c00004477c00c00808419c7be0c124c1f02711c584a64671f7b68235ed19f0840003457c136b6691c50000840c804477c0081c51ec1fd21e20f20b19c, 0x7c97b11fd00000c2aa0080f61984ef1fd21e21300008471019c20b00c0e22aa0c804477c71d00820971e71f4f302677d7c61fd4e215a1be85505224f73d7224405fb12328744120f00008471004477c00c19c1c564b20971e71f3565fa19c000, 0xfa6304f34df19f85804f4e215a1242d343e85523285c3127227201435ca7063813aa16e3940723b76c26c14936c480537885a64d08e7950840000440c808471019c20b0e221320f00c2aa31b77c1fd5e50fa1fd00077c00c0080262511fd824, 0x2940848312522070c80088586bf4d659a1232234f41fd0000848312520c804477c00820b23754e5fe15a1f277f5a912319c00077c00c00877d7c62518231240000c804477c00c71d00808471019c20b0e231b20f2132941fd0dc2077d3251179, 0x77c00c71f63019f4e214314300000c2070dc00815a8202d310b5064df1431b11154c914300000c77c71f71d3125d08557067227201433b738116e3946c26c17d638837885d6d964d20f2b57cd14300031137120f00077c00c71f04463019f, 0x8312070dc0c80444f41f81a484844b1896c238083e2f060a60279116b3bc1182185183581890007343fa05c70b04784e5aa42907129b5a82180005540390a815523027d3184752e325f3587e14e36985181a483e16b60a1a40001b11154c9213, 0x703587340700000080c800c0dc1fd15a10b20750621331204477c29414382024c2d31be71f63019f0842527b671d4c95555738632ec6181891f25fe05484844b1a718900071d36631200c7b677c71f19f5732ec04b8637ee008123077353084, 0x4477c29400c71f2070dc0840c800863019f1fd15a1be2d310b5061231432130773531890700540390730a823031844125f3585926986d91b307000077407307300007731277c19f00c71f2070dc71d84844b1ae6c238172261d3b301d698, 0x2cb2c23b314300000800c77c0111b571071d14806f15523027d80d1da1258013c52d914907700000c77c71f0c804400819c0700e21ec82a19807000008483125204412400c7b677c71f2070c80080fa0700f61983457ce6bf6361c40ff6fd070, 0x14361761836610352b2cb2c23b31e672214200000807001100c77c71f09e21c2077100441242237c50c815a58320c33685880b5bf3450f654d77e7d57be71d3190541b57b60dc0846bf46a55e0e40a21af0d42445ee2104663661031e652b722, 0xc00820771f12407001109e22321c15a7c558354d77e7be0776bf55e19d0e41426fe07000008407000c77c71f01104412400809e22321c7c50c815a5830777100542076bf54d7be55e19d0e485877e0d44ea2444661b52101421af46a0dc71d, 0xc7b17ba19d02600815a7c921378014900077c00c0440c807071020c0840771427b17ba19d71d31901102600824c0e51c07c921378014300000c00814224c0e55e519814200077c00c00882062f0f67ce1c45614d677e1420000840c804477c, 0x5d012f12f00062f5e524c1890000700c804477c00801102614318915a19809e7c329478080714300077c00c0e557e19d1c415d5830e471e6fe1890000117100700840c804477c00c00820c07714219d7ba14314954c7ce7be1f016214300077c, 0x7c87c97ba10b2947c31be08414325271d1f027102112f2cf10e2cb19c15522f23027d6c21d305c38184e72272134e3b32e12ce2c143e01d84c7070a803846f01d00071d2cb23027d5ce3807227203b42cc49a19c0006475af10e10e00077c251, 0x2621e0f67b200f0000841432520700c804477c00c71d00815a1987c310b1897ba7b11497c97b27c831225101d55082d73d12377905431943e6472cb19c22f23027d1d305c34e84e01d00077c00815a04419800c0701897b17b22510c8149312, 0x80b71e61a05c2e318a0f284e7e17dd4fb4ea0d00e924433e2b246654b0631e504b1e93d641707f86084c72102729800100100007004477c00c00809e7800f61897b27b101d0000700840c804477c00c00814325201d54e20b14219d7b100f7ce, 0xc0700e500162f7c471077c71d54d5837be3191c009e0002098580270000080260440c800f1ec01d21c22371000c0700e577c1b508471d19d7ba7b17c157e54c0770543197be1f027146a64757f56182b1622cb1617c57c415522f23027d5a1, 0x71001d22321c00162f3453367c40275c30ff7d509e08457e15d1c80e45962445587be1c05e10d48250010000080260440c800f1ec01d21c22300c0700e500162f7c471008477c71d0773195611c07be0840000080260440c800f1ec01d21c223, 0x877c00c1750830111ec1d21c400f4d60f619d77d1245e525b7d007000077c00877e71e7dc00f00004477c0080c800f0010111ec01d0010000fb15a01d00000f77c00802600115a0fb01d00100002600f0700c804477c00c71d0081ec0e5, 0x8331271d0230c86370fb5ce3807223b468c69909536022f5aa4fd1ad4af0c800031271d6c23817223b30f26980fb00031135f0f200031271d2cb19c15523027d6c033e0c80005ca6181f70a80004d64f412309e00002754e58335671e084, 0x4e285535e7227208373813b736a6c26c15aa38801b85d20f2dc42b4204fd32641400100063608301120b00c0081751d215d17977c1c419d31271d05431984844b46a0c863e5232030fb59610e0c800071d5ce3800ba72201c3b468c69909510e, 0x8104d62e00c101b0000087bf7c277c7cb77f26a02d00c20b0e231b7ce4ab7da1c400f00077c00c71d0080440010831752a131201102702d1ec1d219d1c415d00f4d60f612307008409e35620b31b2232415c94f37be36b5e50dc71f6360a80c8, 0x2d00077f53078025255255331b01b00002d77c00c0087bf7c27cb26a00f01b2f413c71e7807c64d60c710428600f0000087bf7c277c7cb77f26a02d00c01b58319f1c47c357e3457b65ed01b0000087cb7c27bf77c00c71e71f78057e7c619d, 0x7c302d01b71e55331b2f45527b22521c500f00077c0080017cb7c200f1987c300c10b01d1be05b26a7bf01b2517db2071f07ca82f50b01b00077c0080017cb7c200f1987c300c10b01d1be05b26a7bf0ff7b101b2518207db0c52077ca82f50b, 0x67d80d1da1033662323b31258013201075074f57221e87d601c16a4cd3aa05c0b13f22037396996da70b2b244a4504ec29a2e308c5aa3ed54511302d0005585531941561717b67d85e173901b0000080017c27cb77c7bf77f26a05b00f1981be, 0x3b380132010728244a12e1e816a60a10645005b46405b00009708b6cd05b00019417159904400000c77c0080017c27cb00f0110267bf7800676300ff4ee7ca7b17107c326a77f2627db24c7c001b1be58320c5c971d3194d61671b50e97b631c, 0x5834d620c3195c902d5f320304455705b13a1035ee02d00000f0110080017bf7cb77c7c202678026226a77f02d5f373900c0676300ff4ee7ca7b17107c37db24c7c001b1be58320c5c971d3194d616710b1b555721006f13a10a2321da09c507, 0x80017bf7cb77c7c278006702d19364b31900c26a77f2627c36307b10ff4ee7ca7db24c7c001b1a85ca67d1f77b65ee05b00000c00800126a7c27cb77c7bf77f00f0112620267807c30676307b10ff4ee7ca7db24c7c001b1671be1a871071d, 0x3452623366100ff4ee7ca0c124c1f50700002031ee05b00000f0110080017bf7cb77c7c202678006726271077f26a00c71d10b7c36300ff7b14ee7ca7db24c7c001b1be02d19364b53020c3195c905b1a27df57f0dc02d00071d00f710011026, 0x7800671b571d0dc7b68238105535f30b624c16720373904411d2102325071034d15301930a800077c00800126a7c27cb7bf77f02d34500f01126233661019f19802678006758364b19309700000c77c0080017c27cb00f0110267bf26a77f02d, 0x17c27cb00f0110267bf26a77f02d3452623366100ff4ee7ca7b119878006771019364b20c5ae24c1795e157f2031a211d0c50000885e162b24c08800000c77c0080017c27cb00f0110267bf26a77f02d3452623366100ff4ee7ca7b119f198, 0x3d60493f20c807f06700031109f80a0b97d607b2b42e384d42b7e10a03773e46e03db7a906979140e0c800000f71020c00c77c0080017c27cb0110267bf26a77f02d3452623366100ff4ee7ca7b119f7800675ae0e30770770000a800c77c008, 0x5c12b801600000f01100c0080017c27cb77c7bf77f26202678002d33626a34561019f7b10a808873907005b0ff4ee7ca1980671b571071d0c55834d620c5bf1030777c001b16704421055723206f10a1da09c80132010728244a1e87d601c16a, 0x12627c27cb77c7bf77f02678026a34561019f05b00c7b10ff4ee7ca07011d1b51930165ae3b41253217c072272171386b70b01b3b61675990440d42102321da3a95a231c3bd6986d95ee68638629917086136f4c61552300182b279f6ca17f, 0x1301400821e15a00f00077c00c71d0080017bf7c27cb26a77f00f71001102626278002d3453366100ff19f7b14ee7ca05b07009731906701601813a5570e47c001b0441670010005ee5ea7b601800071d00f71009731906720c00801102d336, 0x10140e200f01308302677c00c0080160d801b7b27b101b00077c00101308300f7c301465e0e220b00c0080d87bf1151894cb0dc2071564f601b00077c00101308300f7c300c10b01465e0260085304d677f2521b15578270bb016000001, 0x101308301400c4ef5067af04400077c0ff71e77e01b0010141040c75ec02d00000f00101308301477c00c00820b0e201b0f61984ef1817ce1c415d4d646112a01b0000010140e220b00f01308302677c00c00801b0ff12a59b7b27ca36701b, 0x101308300f7c301465e02d01b0260080160d87bf1150844cb1b101600001b00f00101308302601477c00c00877e71e0ff12a02d04465e7c359b7b25527ca0d81f450602d0000081980f601b0010130830140441f416382c28e04400001b00f, 0x2608300f02d0160f61984ee16101b4d653018100100000101302608377c00f0080160f678077f02d4ee16105b00c7ca33601b0141040c75ec5527b11635bf01b00001b00f00101308302601477c00865e7c30167fe0c777f78055201600077c, 0x18154f64b30e02600000f00100a27777e1f277d00d7e64a01752a10161401445a92232111671f86907fe50701b0007e63561e24a03674f354e18101600000c4a000d11a74f4c374e74d01400000f31201300000111a00f00000877c001014013, 0xf0014a019815a00a7b235d02d5b364b20902d00000f00100a1e27e62522ca5fe63230e02d00000f00100a7e64a077d1f277e01b0263674f30162ca15a1987c835d63259d20e01b00000f00100a27777d1e27e64a07fe01d77f2051ec1d9, 0x64b5fe25202d00000f4a036700a1e27e67c625154d4f171e1814d606f00000f00100a1e24a03670273242940162512be0ae4f205b06700016620e54f05b00000f00100a7e64a015a19802d2512be04402d0005af23523120e63236535d5cd044, 0x7517e64a002d1407fe1040c701d0772055191fc5072512ff2314ee5ec0ff02d00001300f7e60c71044a07fe00a01424e7511e21ec5fe18171e2ff7520706d67c623f0770004d775207000000f01b00a1e27e64a036702d0270670f606f01671e, 0x34550606f2230165a10ff01600000f00100d4a002d2a117524e20801b00a1e27e61407fe1041440c70772052f45071661f620e2314d219d0830844f47c625156159e1810770001671f85540840000ff86208300001300f00124e20801b00a014, 0x4a036700a1e21618580671987c935d6325e825406f0003677dc06700000f00a00d7e68314f31f21610b602d00000f4a036700a1e200d77e0ff2492947c906f3456365ed7d401b00000f24e20800a1e200d4a001b02d1752a10773670670270f6, 0x63734501b00000d4a063663034508800000d4a02a11757e600c54f3327b31861d934563754e31b00c00000f00101b02d4a036700a1e200d7e606f4f32ca07719f5e663634506f00000f0014a036700a1e206754d1987c963235d07700000f001, 0x8680ee1544204114302e301f01b42141030a06f0003111b001b00001300f00124e04f20800a01475100d7e60160e231b1ed44b0547532ff01b77d7c62be07701600000f00101b4a036700a1e200d7e602d06f1f22774f335600c2ca08835d632, 0x5f4fd8463d73fd18d0a800024e31d23086516e12741d0770880150970003113e708800000f24e0b930323016e7343fa70270005f1285aa38868f06f4266ba1eb3e54094301310173fd0770003110170170000b97343fa23005f5aa07e31d, 0x3111140fb0008673e91fe0e40003110fd0e30000bc01c05c3f205f1590bb3d12192fe34a81c0d400000f0970bc24e7027000ea1280bb4c50c568f0c80001eb4301300df3fd3ec1ea0c50007d670b4260a88674292193f21912fe3fa79c0bb, 0x3fa07e0173fd0cf5605cb1981030000bc7d62e38684030bb16c1eb4300e46ba0fb7a00d32fe78215974b4fd3d23d70fd1ea3fd1030000fd7027001310fd00000f0017e624e2730e313568f7011312b66c485437a6ca3828513655d459e2d90fd, 0x25e85441230a1030000160977d62e30c80bc24e20886842010377305c0ea3d27010ef1354264301eb10300000f0e37d62e30bc8684031e24a024e0bb1eb16c4300e41356ba68f7014c512868e8541ce37a1034178664fd2743f21fe1595aa3e5, 0x3763d351c43218d4000df68f7014c527412868e8547000fc37a6194b280a06980310e00070b7d62e33182b27e107f3e410a00070b1270d022f84e10600000f0160977d624e0bc0c80d486810370b05c0ea7957937014273a833468e4204117d2, 0x1584a246422b5f954b1cb13c00005404f2080b916e32049b12f0007347950b90601240003ff18c41f4273762fe7cd11500000f10301609722f05c1062b217f7d627d2e30c63ed84e24e04f1e210a4aa07f3db7a93d442979141740e28c0470d2, 0x2087730ea32149c14900022f2b205c1430002fe7cd07f14200001300f05400d7e631b01624e04f2083d61243db05c70b12f7d61680600bc40176702204a7cd3ed1504307e37e13d05aa11518c48a1133fd2037ee3eb0dd31080e7006916c1273, 0x3f205f1593fa5aa3e507e01742f3fd05532211e45815600013c3db0fd73405c10610a2fe1590fd0003db7d613c01624e2080d01423e47828681433f24fd7943da3d70b714970b0bb86718d0461eb6ba74b3fd3d34303d20200fd0fd00005404f, 0xfd0000fd13c01624e16286614914900000f7917d67e60e205c3f205f15970b7a00bb4173fa5aa3e51912e54aa81c07e42034a0e442f0173fd0dd6c48543221567d276933e11e69652668e8082d60191620000134261eb4306ba7d67697d2087, 0x12f0fd00001300f00113c05401624e04f2087e67d60fd79114922f27d05c2e31062b284e4173ed0c610a17f4aa07f7e37a93d442948a0d228c04722151c4153d36c072c1524327d276937a3f53ce12868e6ca0df2206c40fc3825d73233655d4, 0x29b15919300024e31d16e0ba41d1710005ae5af2ca1700001e200d7e661a22b5535ed1a816200024e05c0ea01c7020e31490000017e61ed00d31b36b36563713c00000f00100a2be2517c677d1e27e64a054d7dc15a19804412f00024e0fd303, 0x41d27448f6be19300000f7d633e6c085448f1280600bc5da7cd19300000f70b1717d624e1935a37544c512868e70019444d0e32b201c3f21710007343fa05c70b0475aa07c16e3184292b519400000f0137d670b33e6c08540ba12801c5da2b2, 0x39419469e19c00031135419400000f01300a7c677d24e1932037ee57319419c41d3942735f41930007d624e48f7e00600bc2737cd7005da12819c00024e16e70241d27448f6be19400000f01614970b00a2517c624e2085a31714cc19316e702, 0x59819400003421944105f07973419400031107907900000f14970b7d62e300d10c1a824e3940e319427301c4e57914170c62747013a81a268e16a0497d23f207f4aa8543ed84c3e43d425d0d241551c30a72c41204900031135c1a200024e41d, 0x24e0497027003952741284174143883db83e0fe3556c11941a410a1a721959805f80e3d204900001329b29c4291a700000f0136c17d60600bc79502204a2610372c90874a91a40000134173db70b7d62e370a19431810a7e10604d83eb29280e, 0x2311a810c17055317522b1f85614f51d91810cb55f19319c0492f00b923016e5737343fa03470270005f43b4413a72741285aa02974907a6be6601bb19404c6e70490000b80b23c748719400000f01319c4a017500d10c1a801614900a7c677d, 0x4174462740a970116a1a20a900000f24e41d6c016e33e7d61a400024e86f19341d69839419c00031133919300000f00101300a2be00d7e631b77d7c60b613c4a024e20812f0d82052511ed0e201604f1e25c919d14970b1620ff35d34f50b637, 0x4dd6910a908748a04900000f00101324e7e61ed00d31b4a034563700a1094f523135d5c314970b1a41db1936cd16e1e21f67b319819d55f2734177d60a965f81c19129b02204a7ea72c3d50a900001314924e1db19348f6cd57316e0e327304b, 0xf0137e61ed00d31b01624e04f20800a1e24a077d7c62512be0b612f0d813c0491983456377b310935d5ed22b1f80cc5614f51811dd1f623159e19d14955f70b27206821f5c35a319c33c1711a41db1936cd16e0e32737d601c4172e32740c6, 0x4294fd0a900031070b7d62e30c60a93fa3180471593e51912fe79c12f5aa0a90003fc0fe16c7023d10e312f00000f70b7d62e30c63103f23ed2b210a17f0fc07f4aa3db7a940e68e4293761137d238825d41051c85468f30a72c4120a9000001]
private def sub_c_0_6 : List Nat := [0xdd6c48547000553227d276911e13569668e45870139b04b08764114900070b24e0a90b931d23016e73486870205f5aa0fe3e56ba0ee1544203f02e30a900070b1060a94174143db10a2192fe05f0a83e46ba3d20e30fe7020a90000a979522f, 0x8642974b0d383e4fd3fb3f51ea0df3fd68f7014c51312b668e8547001ce37a33e2736ca46438248f85159635d20362c0e400000f01370b0770bb1eb4307d62e34aa40316c0e46ba4207a07e60e23f205f1593fa3d15aa3e529b07e01742f3fd, 0x3ed2b210a0c67e37e117f07f4aa3db2217a94293d479141748a25d0470d23d351c18d4323dc4000df05668f6c65d437f25f86f07700001300f00170b0777d62e30a924e04f20800a7a00bb1eb4aa43040316c0e46ba14973479501c7938663d2, 0x770000133a870170b24e16e7d62e310600d7e631b0e201604f2081330de13412b01c42002d0c608717f0fc4aa63e16a3d40bb20307f10a48a3db7a925f7913ea5d43dc0af0de00001300f70b04901624e04f2080a90777d61062e30e422f84e, 0xc300000f0130010497e60e201624e04f20870b07741d6c06c21a416e3947d276937a7d669869e12868e6ca2e33a36c43a838269c0de4263ed3e21eb4aa7a016c4304201563da79501c79386664074b0e30d30c320304b3f585148a0563655d4, 0x18c4123fd0dd8547d276933e68e2f263e63f02d12b04900000f01624e07777305c0ea7343da79501c0c33d27017020b90b70813a81357d668e4307d21eb8544263d40ef0d14207ad25e30a41207700031108108100031173401c22f0b986874c, 0x7e304904f20800a86f6de80c64163d80e03c48a04900001300f00a01424e7510fd7532ff0490490000773d61240492306be2fe05f57104900000f07712405c70b3d604900d7e631b0e20167d61680600bc7672617cd3ed15043017f5aa1157f3, 0x134a01e210301609722f05c1062b210e1505aa3763d67d676743011527d18c3fd0dd24e70027385437a2e33ed0c67a23d40cd7d268e0fc6191980f63a870139517f0602614127f36c47692f233e8506c68096ca3943d33db84e7e11133eb2ff, 0x2e30c63ed7e124e04f2081e27e610e3d60607671503db2614305aa7a24121157f318c3761133d43fd3eb0dd0cd6c48547003d37d276937a33e2f239427368e6ca8503a80fc6c661904980a37f6c269880e48a25f0a46224b122e04900000f001, 0x27368e6db6ca8503a80fc3826c670161907734c3930816d90ab2824bd0490003a86c66c470339a3c469c6da0813a438d71b0810003ad3b16ca6dc3923916e50810006dc75639a07700000f01300110322f01609727d05c84e7e31062b217f7d6, 0xfc37a33e2f26ca8503825d485136501600001300f00a01404975024e75175275310301609722f05c1062b217f7d627d2e30c63ed84e04f1e204a07f3d67671502614305aa7a24121157f318c3763d43fd0dd0cd6c48547007d276937a33e2f2, 0x1631f424e20800a4a077d7c62512be24225b5af04900000f00124e2087e60160977d610322f27d05c2e31062b284e7e13ed0c617f0490603e44294aa3db7a90473d47914170d228c51c4153d372c4323f53330df68f7014c527412868e6c4854, 0x4900d7e60162374f40df10c0e40005a220e2316374f40e90df00001300f00a01424e7512ff75271e20904900d7e60162374a00dd2a14f45a110c0de0002d566d0f60dd0003111120810004aa0770770007a20bc15007700000f0017e6016235, 0x1f400a01424e7511e24a071e2ff30e7520de35d0e42540fc2d50f60d85e80de00001300f00a01424e7517521e24a017500c6d60d80fc00000101300f00a01424e7512ff75230e71e04900d4a00e42a12d50f60d86320e400000f00100a71e209, 0x2f46365ed7d40dd00001300f00100a01424e7517520497e601623520b1631f42081e24a00ff35d2d50f60d85ca54e15a0fd00000f00d7e623720b1631f400a1e24a026f0e483163e0e92f45fe1f25a90fc00026f63d0e400001300f001049016, 0x85470016e7d633e1060774260810d40de0fc0c30993d468e44d17f6cc7e623520b1f420800a4a02050d82e977f4125ec72c28d3654303d65d709b10a0fd00001300f0de0497e601620b1f400a01424e7511e200d4a07520fd0dd66d77e3455fe, 0xd7e623720b1631f400a1e24a00dd0fd0ff19f35d5521f22770262705a66188310f653002600000f24e7010ea68f4c512870016e1060774260810d40de7e601620b1631f400a1e24a00fd54e7c90fd00000f00101624e7010ea70b68f4c5128, 0x24e7010ea70b68f4c512885470016e7d633e10604900d7e601623720b1631f400a4a00774260810d40de0fc2030262a15a61f216155202600000f00101624e7010ea70b68f4c512885470016e7d633e1060774260810d40de0fc20368e44d049, 0x17e60162351631f424e04f2081e24a068f7014c50ea12868e70b6c485470038216e7d61060261430bc0d40bb1eb1ce4300dd55e46c15a19817540f0fd3fa3f23d88664290d32b65685af2540260000460a44880fd0002742734170dd00000f, 0x4c56c17d26c012d7d670b7548541060497e601623520b1631f424e2081e24a055e55515a1981755af59a2ca1a20fd1030bb0a90de51964b0a90007d63d60600bc7671502614305aa41211530a10300000f4c56c17d26c01bb1bc4010fd00000f, 0x2083a868e7d24c58547540a910e0bc1032b217f0a900000f01319d4c56c17d26c012d1d04300de0d41a70bb1351bb54a2035964e90ba10e0004307d670b2e310622f2b284e10a0c607707f3db72c79f3f538730a4150de00000f0130013a868e, 0x41d7001282b84c56c112d1030de0c80d41a70bb1bb54a55520304b19d4435960ba0a90001037d670b2e310622f2b23ed10a0de0c60773db18c3d47914173fd0d251c1520de0001060bc1032b217f10300000f10670b7d67e601620b1631f424e, 0x2084a070241d7002741282b80de4172194c50c80d40bb83e05f6c11121bb1eb7343da54a4300862030d346644355c0ba0af5966c719d1187c74d17bb1400c800070b7d62e31a73187e111200000f01370b7d67e601620b1631f424e04f2080a9, 0xf0130260a970b7d67e60161631f424e0c83a80dd27368e6917914177d22686c08540de0d40bb8664fd1bb1eb3f21590875aa3e54303fa4661540460173d525c55b3bb0ad37e6c812b00000f0130010a910670b7d67e601620b1631f424e04f, 0x5ee5c730612b00000f0017e60162351631f424e20800a4a02ca15677d7c625124225b5af15600000f0017e62ca00d83100a71e2092372354f410c5a25a135d15600005c0c333430a42041141225e14900002624e0a912b3d610327370012b000, 0x1631f424e04f20800a7d612b77305c0ea7343da79501c22f0c31247933d27026910b73a80ce68e7d24c56c08540861494272e37544204030ef4261bb1eb16c54a43074b7ee1ad83e1354430fc4150ae0ba20971e30e15602062d7d53f536b365, 0xb931d86516e3fa7000b81563f83e308843006f78902600000f01312b0b97343fa23005f5aa07e24e16e41d2f070012786530302601600a01475101506f4266ba1eb40942f29b0fc2ff3007526db15600000f01300102604900d7e601623720b, 0xde00022f0de05c15600000f0130266ca1284c568f7d26c001600a01424e7510b93032308652f07343fa12705f5aa07e12b01506f4266ba1eb40942f29b0fc2ff3007526db06f0000b93fa0b886531d3f83e308843006f78912b00024e02612b, 0x7d26c04261bb06f7d62e33ed6ba4304c568f2b86c17e601620b1631f424e04f2084a00463da3d505c3f205f15908725c0a90c812d0c55aa3e50dd10e46601743655b0ad6c81197c74d17bb14010e0001548464303fd18c17100001c0d405c0de, 0x3d87824fd29c3d718d3d30203f53330490ce0c811904900000f06f0266ca1284c568f24e0a986627311900000f0134c568f7d204900d7e601623720b1631f400a54a0fc5767ee2093015a669769d18a3be30657a04900000f0130010266ca128, 0x12b04900000f0266ca1284c568f06f7d615604970b05c79579342714902600000f06f0266ca1284c568f1560bc0de7d61710490490004260491eb04900000f01306f7d62e30266ca1284c568f6c17d26c04263ed3e21bb4aa16c42010e3fa3f2, 0x1718684264201bb1eb0162030ce2ee0a91120c80c52734e90ae52e51911860201600000f01302637a8541284c54c62b10e78054cf4c86c53c369768f7e601620b1631f454a5781ad3010fc01600086570b27d7d605c79579342714906f0007d6, 0x1600000f12702637a8541284c568f06f6c04cf4c64c86cb38476c24e2e32b82a701631d16e0970151716cd52e4261291eb43001600000f01300102637a8541284c568f06f4c676c2a72b82e31276c04cf4c86cb3846c124e2081e24a00de0bc, 0x4121157f32fa64804900015523027d2a722f2e305c1060c62b20773d484e3ed10a07f3db7a984c79141704725d0d23d34153ea18c18d4000ed2fa64804900023022f27d05c84e24e68581270202600000f02637a8541284c568f049016230156, 0x22f05c84e7e11062b23ed1505aa1133eb24e70275506f76706004a3d026117f7e30167e658e20e1ed1701f416323d6134ad58b25f0970000011861665af06f00022f05c2301062b217f27d1552e33ed76c4c82a70493d60607671502614305aa, 0x773d43fd0cd3d34c56c13d63db84e7e11505aa1133eb80e04a3d04c60495da12d7e31e27e624e7028127555b009719d59a1980a95ae48a0c518103a5640970000c92524ef0c50001e27e623d85b6971c60a900000f0013d63db23027d1552e3, 0x6004a3d00164cf2b84c60497d26c05da12d1e27e619d0a911d5ae0c57d903a5640a90000010167e682f8181700c800001300f4a015523027d2b84cf2e30603ed7674307f301664820500a0d877f1287d26c06cb3846c518c22f05c1060c62b2, 0x166480d82056c51284c56c13db7e11062b21505aa1133eb80e7d26c012d7e35b07ae0c819d0a959a1980a900001300f00a77f15523027d76743018c2e33ed22f05c1060c62b20773d43fd0cd3d31284c56c13d63db84e7e11505aa1133eb80e, 0x84e7e11505aa1133eb3103760607f311504a3d01287d26c05da4c56c112d4c62b87e30167e64a024e6482050d80976852730a916075582f0c54a24a409700000f01324e3d609727323022f27d05c84e6854a01552b84cf2e30603ed7674307f3, 0x7e11062b23ed1505aa1133eb76743018c3fd06004a3d00162b84c54c60490770c61e224e4771607557bc81854c7020d868547f02b6ea51414d0a900001300f4cf6c515523027d76743018c2e33ed22f05c1060c62b20773d43fd0cd3d33d63db, 0x5c84e7e11062b23ed1505aa1133eb80e0600164cf2b84c60497d26c05da0260770c64a06cb3840971750a90c502b29247f59619d0970006c56ea3633bb7f00c500000f0014a00971751287d26c04cf6cb3843d63db23027d1552e322f05c84e, 0xcd3d30607f33d61505aa11584e04a3d02b84cf0260164a015a19817540f0a948758d0410580c80410007d238876b37d6ea39176c0c800000140f48758d04804120e59d04100019d16059a0a900000f0131284c56c13d63db23027d1552e322f, 0xcd3d34c56c13d63db84e7e11505aa1133eb80e06004a3d05da12d2b80261e27e624e0c883f6cd0b22734b14681f625419d16059f11d3650a900000f0011287d26c04c56c109721b15523027d76743018c2e33ed22f05c1060c62b20773d43fd, 0x84e7e11062b23ed1505aa1133eb80e0607674307f304a3d05da2b84cf0167e64a019d1605962996560e820e1ed59f7b336504843d0f60d867c10e00001300f0011287d26c009737d15523027d76743018c2e33ed22f05c1060c62b20773d43fd, 0x3d63db23027d1552e322f05c84e7e11062b23ed1505aa1133eb80e0267e30161e27e64a024e0a910e4684772736c75822051190a649347d1660a900048a47c16311900001300f0010a91287d26c04c56c109721b3d63db23027d1552e322f05c, 0x7f32612b817f0167e619d16059629965620e1ed59f36511d5bf6332731f46c76132dd0c800000f4c56c137e7d26c021b37d7e30c883f6cd0b227310e19d16011d7ae07525f6e60c80004874641b810e00001300f0011287d26c009737d4c56c1, 0x27d1552e305c1060c62b20773d417f36328420f61311900001300f00124e22f23027d05c84e1552e31060c62b20770261284cf4c56c17d26c012d5da3d64017674301505aa06004a3d03db7e13ed1133eb80e18c3d43fd0cd3d30970c821b37d, 0x6c13db23027d1552e322f05c84e7e11062b23ed1133eb80e3760164c60496c012d0267e37e624e4772736c711912b20b48a6050ab0551491600008056c46af6e128a14900022f05c2301062b207727d1552e30167e658a65318112b00023022f, 0x3d417f84e7e33ed1e27e63d606076715040126104a4305aa4123d011518c7f32163fd0cd3d309784037d21b37e0410a90c816054c04c6e700419c1ed05812b10e11924504100000122f05c2301062b207727d1552e358d65618619c00000f013, 0x4d673d77e7da0a900017f20f3c55c66131f409700000f22f05c2301062b23760167e624e1f416382f27458c3c437205805800031112105800001300f0010164cf15523027d2b81284c54c604922f05c1062b27d26c05da6c112d0262e30c6077, 0x72c84c04725d3d318c18d4000ed12b09702684e7e301600a00d7e64a024e2520a965484f0c80001f40c725222e22b5a30a92740c837e2935ae6482050a90002526ce6c838529a2856566531ed0c80000bf7bc4645ae16f55f54c1d91d10d82f4, 0x4725d3d318c18d4000ed17f40e3767d26c02215da4c56c112d0167e624e12b0580c810e7d937255058c2740580005c66123c310e00001300f00122f05c2301062b24c56c17d26c012d5da2213db7a907727d1552e30c67913d43ed4170d23ea, 0x1b33db46441726810e00000123027d22f04725d3d318d02605c1062b20771552e30c60167e64a024e4772746ce58f0c81666481702050c800017502c47f0c800001300f23027d1552e33ed3db7917a922f05c1060c62b20773d44170d23ea84c, 0x5800001300f00123084c22f05c3db41727d1552e33ed7917a91060c62b20773d40d23ea04725d3d318c18d4000ed7e605820b1ed7d26c04c56c101619c21b3850c812d5da22172c6c509702684e7e300a00d4a024e6060a984f0a90000603e4, 0xa900000100f01323027d1552e33ed3db7917a922f05c1060c62b20773d44170d23ea84c04725d3d318c18d4000ed84e7e13dc0164c54c60496c17d26c012d0267e31e27e605820b1ed19c21b3853840c57780c810e4680a94a20900540566e3, 0x2306c012d1062b217f27d1555bf6331f46136122d910e00000f01300102622f23027d05c84e7e301600a01424e7511e27e64a05e17ae11d36525f0a930e0e820e1ed2ec59f2ca1862546181982be6546590f64dc3947520c80000016345ea254, 0x7f2214cf05819d84c04725d3d32e33ed7917a90c60773d40d23ea1523ce15e0c827470259618c18d4000ed72c0164c604900a7e62ca2be29a6536ce09737e37965939c39469769d6dd3a084204900000163459f20e11900001300f6c122f05c, 0xc60773d40d23ea1523ce15e0c827459618c18d4000ed72c17f40e37601600a7e64a010e1043651192ca2be29a0496ce71e37e2935306480d804900000f00101323022f05c10604110a3db41724e15527d2b81284c56c17d26c012d2b25da84e, 0x5819d15e0c827470204920b0e248a5bf7fa07505405636551575369711939412c2ca2be54304100001300f00123022f05c10604110a3db41724e15527d2b81284c56c17d26c012d2b25da84e07f2214cf05819d84c04725d3d32e33ed7917a9, 0x418547007d23a868e04100000f01300102623022f27d1552e305c1060c62b20773d417f84e7e17e33ed01600a01424e7517e61284cf2b87d24c56c06c112d5da04110a07f3db2217a984c79141740e04725d0d23d33ea18c18d1523dc4003ce, 0x37a6ca38227d15533e2e30c60773d417f2ca2546386242ed25c28d41509700023022f27d1552e305c1060c62b20773d43ed72c28d3d679141710a0d251c05800023027d1552e322f05c84e7e11062b23ed84f75510a3eb1501135aa04900000f, 0x3650c85e920b59e2d95d462272c28d4303d679f1910970001f425259e0c800000f24e04170168f4c512870004922f05c2301062b268e44d01609711909700000f0017e601622f05c2301062b204168f4c512870068e44d24e7010dd0a91ed854, 0x5c2300dd1062b268e44d6c427d1552e30c60773d417f0161e27e64a01812522d95e961762220b19828d5d455e3d679f17c10e00000f00124e04170168f4c512870004922f05c2300dd1062b268e44d6c427d1552e30c60773d417f0167e6097, 0x7017000493826cc68e44d0160dd2e06c40262e30c60773d484e7e13ed0147511e24a010a07f3db84c79f79141704740e25d0d24b241561951c80a0693332f20f63dc80385002a7535d453723912100000f09724e04170168f4c512870004922f, 0x4a035d36510e66433d1213d60607671504305aa11518c7f32f23fd8500cd6226191f422b3455a023f1f220931b5ed09700001300100f04168f4c512885437a6ca7e636500a09725135d23027d15533e10e66433d22f05c1062b217f05841224e, 0x4305aa11518c7f33762f23fd8500cd6224bd6193d37d925f0a40f61985614db1d180a43d02600000f00122f05c2301062b217f05841200a09725104168f4c512885437a6ca24e7017000dd27d15533e68e44d6c42e30c60773d43ed1e200d7e6, 0x38204905809785102610a07f3db7a902600000f0017e624e04170122f05c23068f4c51287000dd0971062b217f85437a6ca38268e44d05862422e00a2770cb4120162e027d15533e6c40262e30c60773d484e7e13ed1e24a03d606076715004a, 0x22e5e96223252d952604100000f00141268f4c512885437a6ca3826cc01600a1e27e60a962430e1ed27722e2665fe5f22e904100001b0fb43001b00000f00124e15522f23027d05c10684e2b217f04168f7014c512868e85470044d37a0dd6ca, 0x78e3fa5aa3e504607e0173d525c61956019804100000f0010260bc7d60d41714261eb4308682e340316c68f4c568e1287001ce42085433e7e60162e037a6ca3826c470112724e1597823da8662b66ff04618d3d33fd02011e4120417b3365568, 0x4984f7822bc0975e50f652d45902a02a0000d804e45909700000f0017e60162e068f4c512885437a6ca3821e24a08511095161f620e2355fb36704900000f68f4c512885437a70068e7910260d40bc7d61e24a01714261ce1eb4300417953d8, 0x4c512885437a6ca3821e27e60ae04105b1ed30d5d72ca36563304900054f7b318663404100000f68f4c512885437a6ca3826cc70124e70009868e0260d40bc8687d60161e24a004170b05c3da7954277a13340ec42041172f25e15413341205d, 0x10e1ea1ac42617115413342d44704e02a00005c7953da0bc7d63fd8460ec4264274151ce04602047e41204e10e00019817559a09700000f68f4c512885437a70068e7010164a08240491344261ce1ea3fd5800ec04900000f0010164a082468f, 0x8056db3946de37d80a6c55cc3c323b5cf50f1040dd00076c2fa09800000f8547007d23a868e04900000f68f4c512885437a6ca3826cc70124e70009868e7910260d40bc8687d64a002a4772222740dd05c3da7953d23d77a140e0492050d8097, 0x1284c56c17d26c04cf01600a0147510dd47f37d21b37e4958037520042a906f10e58d0dd0000010e84dc43d05710e00000f4a00d82057d60260d40bc4301eb4261718463e11911593da7341284c54c67d26c04cf01b8687e624e04c04e2ea0e7, 0x24e2224770161e27e66cb2a906f58d0e820e10e44a1701211f416346a12b00041d3786cd6c70a612100001300f0260bc7d643019115973424e6854a04772222050970d80d41eb42617101b8473d740e8463fd1ac42d8680bb3d20ef4203da0b7, 0x2f40d80bc0bb6c10ce7d26c01208684201593da0b773401604e12b21b38447f0c577812c2a11342fc11910e7b312b00000f00101600a7e62ca2be29763e63871e0e252213400000f7d27786c038406f59a10e19365762b29712c000001013026, 0x6c10ce4260d47d26c01208684207d61911593da7340160b310968259f1340b30007d651344a0b30406570b30000010e820e51344a05912c00077d7c603646903600001300f0017024c54c67d60260d44261714270984a024e47722220509700d, 0x1911593da00a1e200d7e603612c0b38312a17d45ae77f7805f30fc1ad03600000f01300102624e2220bc4301eb0bb4c56c10ce4260d47d26c01208684207d61910160b316658d3841346570b300000f01300102624e2224770bc4301eb0bb4c5, 0x4770bc0bb4c56c10ce4260d47d26c012086842015973401600d4a00b32a10fc58d6827b30b300000f7d26c00163841346570fc00000f4c56c17d26c006f59a58d80a21b0020b300000f0134a024e4770262220970bc4301eb0bb4c56c10ce7d6, 0xef4273da7341284c56c14c67d26c04cf00d7e64a02050d82f40980dd70212b2ea0e780569b3a03a169d03604c6db0b30e820e51305932b6e73800fc38175c6cd3c308b80a4a15ca2373655cf0360006c56898400fc00000f01300102624e222, 0x2220bc1eb0bb0ce0d48684207d61914261714278463fd15984773401600a0147511e27026492a90042f57520286de27039509f4b805900000f01300124e4770260bc4301eb4268463fd0491cc7d60d417101b1911598473d740e1ac42d0bb3d2, 0x4a022203682458137d4c837e0590042a92000b33947537526db84532157e6461810360006de64d6e03150b300001300f0261eb4268463fd1287d26c000a01424e7510042f57526de39400400001300f1284c56c137e4c64c87d26c037d02624e, 0x58a0dd0000017e64a019817581f4ef2ca0b30000161e24a05e554c19805900000f0130010260bc4301eb0bb0491284c56c10ce4268463fd1cc7d60d417101b1911598473d740e1ac42d8683d20ef4204274c67d26c04cf01600a01424e7517e6, 0xd80980b30dd04e46844902e6850937ef05603b0af65403600000f00101324e1e246868570202602e0168184a07bc0491287d26c04c500a69b3a069d09345b77e13646944a1d112155f10e4dc2543802fc0930004302ea50f0e78053231e13c3, 0x4178664fd3f21593e53fa01701700005c3f63d74fd09300000f0010260bc0d401b02a0491284c54c64cf7918687d60161e27e64a024e4301eb1914260bb1597a18461717343da3d284740e3fd4270ef3d71ac42d05d1cc0367bc82f8182e0059, 0xd2f420500a1981be17566b7c32e85731210001f277e50b0fc0000ae2e00dd2050d83674611f42355e95073650e85ea0dd0000ae5fb0e820e1ed4f25fa2ca1f44f10dd0000d41544261ea0170935aa86605f0170000d41544267910bc1ea093, 0x2f424e0b65496362e70ff6d650b15e16000001e22c15e00077d55a46503512c00000f0014a02057e60162e000a0d873d42000d2f412b2a112c2e86cb2ee0a935d3655cd1621f212b00054963e77d12c00042066b77f2e854912b00000f4204a0, 0x1f154a3652e80a96cb2ee12100000f4a000d2f40d82057e60162e000a1e273d0fc12119f1617c612b34536b2b31210006365ed7d412b00000f00a7e60162e04a02050d80fc73d1217d200d12b12c34516012100000f0134a020500a0d873d00d, 0x43803b0397f07532da7064da6e31981752fb66b12100000f0130010360260bc0d401b02a0490173fd1301287d26c01544261bb4c56c14cf7918687d60161e27e64a005c3f205f15908770b1a741712d3fa3e52e52b80cf4200dd1211f416320b, 0x3b0397f07534da2da70616000000f0137e60162e00360260bc0d401b02a0490173fd1301544261eb1287d26c01bb4c56c14cf8687d600a01424e7514a00d81217343da79586618b0860ce0ec2177824152e32b829c02042062b4120ba51b181, 0x30e5835a57c619c00020b1ed5a56342be19c0000161e27e651b1812524385fa55b05517c00000f0130491300260bc1287d26c00d41544261bb4c56c17d601600a01424e7517e605c0ce0ec7343da79518b4270867822b829c62b0ba51b181438, 0x2e01215e50f619816070b1a741786612d2b84fd3f20878193e53fa0cf17c0ba1a41817d96621210000165e12037e619c2521a24661a400025203a55b1a200000f00100a1e24a00165e519802700d3450f67e62e052a6622a13655990a919c237, 0x41786612d4fd2743f20873e53fa0cf16017c2521a246617c0001605aa0167e684a6335ab6551f407546617c0000167e61811635ab84a16000000f0130360260bc0d401b02a0490173fd1301287d26c01544261bb4c56c17917d60161e27e64a0, 0x173fd13012147722217c05c0ce0ec7343da79518b42741508678202029c16062b0ba4e97ee1a284a63802a00025246655c03b1a200000f01302624e1212224770360bc0d401b02a0490173fd1301287d26c01544261bb4c56c17917e670b1a7, 0x11e27e64d11d955f4d20cb12100002a7910260bc0d401b8687d60e370203605c3f205f1597a00bb5aa3e52e512f0360007917953d27a10fe40e03600000f0130260bc0d401b7d60167e624e02a0491287d24c56c06c10361544261bb1eb, 0xd87c74d17bb14017c0000164a057e64617518b00000f00101600a1e27e64a07bc82f17c55e55019817501d1ed59c12f5fb36563225417c0000010161e27e64a00c722e12f5fb54c1ed1754e417c0000014a00d82050167e682f8181210b312f, 0x161e264700c00c00000f00102601600a1e27e64a024e17c2512221a45500c722e12f5fb54c30e17564b17c00000f00101602624e2228184a01e27bc00a2517e60e21ed12f5fb54c25419817559d7b235d1a40000017e64a024e17c47784a18b, 0x7e64a07fe17c17c00000f0017e600c1d900a4a01404d217501d17c00000f00101600a1e27e64a017c2522ca00c55e55017501d1ed1a464712f00c0000017e617c2ca0264a024e4772220ae30d00c0d87c74d17bb14000c0000017e62ca252, 0x7a320228b0360000267e64a024e02a19d03600c1811637d917c1210d81a44772224f102a0000161e24a054c1111751a400000117c7e600c1630260161e24a024e1a42227bc8181210b312100017c7e600c1631814a024e4f152a4771751211a4, 0x2fe1590d40bc8680367121546ba3d23db7824fd01b0d341c24e4772737027001284c56c129c0fe00c1601af00002602a2fe1590d40bc8680367121546ba3d23db7824fd01b0d341c0e30fe7021ae0004263330eb4202e318f72f0eb0003db782, 0x5e96171ed34563735d5ed1f80cc4f51af00000f0014a00161e27bc7e682f2e08180590d80b300a73d0fc00d2f455f1a67b31861d11d93455a27da1f81ae0007e61ae00c1811637d91af17c12f1a412f00002624e2221af1af00000f01302602a, 0x2222737001280c24c500c1606c129c0590000161e200d7e64a02e07bc82f0590d81ae8312a14ef05900000f0014a00161e27bc7e682f2e08180590d80b300a73d0fc00d2f41ae22e1af55e7d91ae00000f00101600a1e200d7e64a00cb25422e, 0xd34120eb3f33fd1eb3da7340167e624e47722227341d70083e0861280c24c51bb6c129c1601a284a6335ab65425f1f44660c200000f01302602a2fe1593db7824fd3d70d40bc8680367121544261ea7d601b0d34120eb3f33fd24e12f059477, 0x260d402a0bc8682fe0367121544268547007d21ce68e12f00005902602a2fe3db0bc0d48680367121544261eb2171597824fd3d77d617d7010492b80eb00000f01305919d02602a2fe1593db7824fd3d70d40bc8680367121544261ea7d601b, 0x1544261904201eb3da0b73cf0d37347d61e24a00dd15f68e7d24c56c06c183e0861bb29c1a251b0ba5e166220336519c0a92e82ee6cb16000002602a2fe1593db7824fd3d70d40bc8680367121544261ea3fd6ba3d213113070113000000f059, 0x1211811637d90d81a44772224f100c00000f0130260167e60d402a3db2fe78205919d0c22e00eb12f1281307d24c51606c06c11817d929c66251b0ba02a00000f0130017e605919d0160c22e00260d40bc86802a2fe1593db7824fd3d7036712, 0x12f0000167e663851b0e21210000137e67d918102a2f031d0166330e251b62b0ba0eb00000f1284c502a0b93fa0b886502675417a3f83e33fd4308467890c200000f1284c568f02a31d0266b86ba3fd1541cc4300590000267e64a024e00c17c, 0x2a0b97341284c56c10877d26c02f04c64cf02605f5aa3fa86531d30301619d05940929b2fe3d68680c262b0eb0ba48f12112f43803903a8057f00e72b11851492dd3c50753f878f3353276800590000137e61212520160e210454a1f17ee4e9, 0x1543f73fd67078f7b43230eb00000f00c0598547d268e0497017006c419d02602a0b973405f5aa3fa0b805c86531d3030167e624e1811637d94f16337553e54092fe3d601b1ce4267b03d40ee8461711543f73fd67078f7b43230c200000f013, 0x31d30301624e1f17551ed4096342fe1093d61211ce15442612100043054019112100000f00c0598547d268e0497017006c419d02602a0b973405f5aa3fa0b805c86531d3030167e624e63384a7553e54092fe3d601b1ce4267b03d40ee846171, 0x2f01711545966c23f00f50eb0000010c202a0b973424e00c0590497018126c419d3fa8657e60eb2ca03a12112f44b2350c200000159f4f210912f00000f0017e60eb2ca25200c05985476937a6ca3827d268e04970170019d02602a0b973405f, 0x30e1ed2fe3d601b1ce4267b03d40ee8461711543f73fd78f6737b42ca2be2962f263d0c200000101300f7e60c236500c05985437a6ca7d268e70019d02602a0b973405f5aa86531d0161e24a024e0dd1192732ca2963d684a51b1ce638426203, 0x161e27e64a024e0c27fe0e21040c72e06334772731817c73d654e1ce2054265088460c200000f00100c05985476937a6ca3827d268e04970170019d02602a0b973405f5aa3fa0b805c86531d30301600a7e624e0c23650eb4777550a93e5409, 0xf02a8650260b973405f30324e00c0597000c22b54096b83fd05c56c31d6ba0ee3fa0b88547d268e0497011cf3d45aa1541713f07b47557e619d0162222e08126c420b05544b0eb00000f00c0598547d268e37a70019d02602a0b97341fe, 0x2605f5aa07e0b81fe05c86531d30301600a1e27e64a024e00c19d0596c48547000497d237a70168e6ca8120c22512222b52e057156c4096be1cf6b86ba7558683d40ee42001f6190f61985082050270eb5fa1f422e35644b05b1360a444c00c, 0xeb00000f7e600d22b0c71f400a4a02050d82f405973d0fc5ed0c234536b7c61620c200000f7e62521f400a00d23f12b36b0c200000f4a07e60c71f42520d82054ef17500a0fc73d00d2f422b0ff19f4d65531dd05900000f00102a0b97343fa, 0x54c02719d5e534512177d77e4f30c200000f00a1e24a017502700d2a11217dc21119f7c65a112100000f7e600d22b00a1e24a012119f54d5531be12100000f7e600d22b2521f400a1e24a07c91e05ed36b12100000f01600a1e27e64e464b251, 0x1284cf56146854559369f5731d965e0292be1bc5d16601940c200000f00101600a1e200d7e64a01f40c722e22b0c231b1ed5fb2050d805973d0fc5ed34536b1625cd16105900000f0017e625222e0c71f401600a1e200d4a00c25fb30e0eb175, 0x2057e60e220b00d8312a14ef0eb00000f01300100a7e60e24a00d820b2050fc73d1ed00d31b05900c02a0b97343fa02605f5aa07e1fe05c86531d0161e224e3451a810c36b61761a19d0e30ff19f35d81870241d7000b60b30fe8123523552f0, 0x2fe83e4095e16ba5da0ee0d141114900000f0010c200a7e60e24a00d820b2050fc73d00d31b0591e212163661a2be13c13000000f0010c24a00d82057e61ed00d31b0e220b01600a1e20ff35d50b6372311862540b355f5ea19d1210004a00d8]
private def sub_c_0_7 : List Nat := [0x1e24a02050d873d0fc0c20eb1211305ed6361981f80cc7c62512be56163713c1811dd1094f581819d59e14912868e7001334263cf15f0c200000f01302a7d21496c03d62f067a57348f14900000f01302a7d26c02f00260b973405f31d303016, 0x10c71e5a235d5a17c625120007003430f43b0540290690286e10ad6da6c839501400000f0011e27e61ed0160c25fb25413c00a2771f600d31b0e220b73d0b31af54c19d0b300000100f7e61ed00d31b0e220b05900c02a0b93fa0b831d01600a, 0x11e27e61ed0160c25fb25400a2770594a013c0140f65e561a19d35d54c63217501400001300f0011e27e61ed0160c25fb25413c00a2771f60cb00d31b0e220b02602a0b973405f5aa3fa86501424e7514a00b337015a22319d0274f55e51af, 0xf0014a00161e20590145fa0d820500a7e61402e001d19d55e8181d94f055f25402d00000f00101600a1e200d7e64a020b0e231b1ed0c25fb2772540142a17d464725102d71e0ff2945ed34501400000f7e600d83100a02d4f320902d00000f, 0x1e20590145fa2f40d820500a7e64ef23523782f19d5e936b3655a22be7805306360ff0ad00000f0014a000d0161e20590145fa2f40d820500a7e68312a17d402d4ef16382f19d5e936b36507025126f0a930e07000077f7805305ed0ff070000, 0x14a00ad17507000d0161e20590145fa2f40d800a7e61812ca55019d5e936b36563730e26f6360ff19f4d60b30000010704a000d0161e20590145fa2f40d82057e60ad1812ca55019d5e936b3656370e820e4f00ad00000f0010704a000d016, 0x5ea63725407000026f6360eb0000ff19f4d60c200000f0130b34a00161e20590145fa0d820500c02a0b973405c31d02612700a7e619d0e382f41d73d0fc2f00c263863d2510b300000f0130e341d7001283886c11122302f01ad5f20c200000f, 0x161e27e64a024e0590145fa0d80701402e002d19d0e317555070241d1d98122f055f4685ef0288634dc01400001405901600d7e60b35e936b07007000000f0014a00ad17507000d0161e20590145fa2f40d800a7e67d936555019d0c20eb30e, 0x2624e0142220e205963318100c02a31d7017020491352731284303d67d21d06c02f067756e48f07000002d00c02602a0b973405f5aa31d0e30fe70205900002602a0b973405f86531d3e56ba1711543f002d00000101300c02a0b973431d026, 0x8650893f83dd13568168f2d94c56c412808900000f02a31d01424e0702746be8680167e61040262220e205963300c0b973405f8654301eb4260ee17113342068078f68e14a2d84c56c48054c668f0e70892ea2fd23e08900000f0137e6016104, 0x590262220167e663367718148f56e08900001305902d02624e01422200c02a0b973405c0167e60e21046331810702746be3f708941d7002f01316773fd48f1cd56e07000000f02a31d01424e0702746be01b0167e61040262220e205963300c, 0x8680b973405c3f702d00c7001313fd1ea4260ee4201cd4cf12841d2f00590262224773030167e64a00897d936556e11948f2ca62b18b29b2972056cb37d2905b108900001370202a0b973405c01424e2743f770002d00c1313fd1cd6be41d2f0, 0xd80986c550e2d800d0000130017e60891ed00d31b02a31d01424e7022746be8680b973405c3f702d00c7001313fd1ea4260ee42041d1281204cf2f005902622247701636b3651196822541345ee7d400d00000101302a31d01424e7022746be, 0x8900000f00107005902d02624e01422247700c02a0b973405f5aa3fa0b81fe05c86531d0167e64a070241d7002741284cf1316be3f74c53fd8684c66c11ea1cd4263d40ee1711547b442078f08920b1ed00d59e2d32ca1197b358d57f21b205, 0x7000001300f0017e624e01447705902622208959e18100d2733d64c568f02a31d00c1354301d07d26c02f001600a30e1ed56e67948f0ad00001300f24e01400d2733d64c568f02a31d00c1354301d07d26c02f00590167e616320b56e67748f, 0x6c001600a7b335d0ad58d07021b6c507000000f02a86524e01400d2733d631d00c68f1354301eb4260b973405c02d3fa0b83d40d23f70ee02605f5aa8463fd7b417178f8684201d04c60700592224771fe0164a059e2d32d857f2050d809850e, 0x2733d631d00c68e1334261eb4303f80461ce7341280497018126c47e618103a2d948608900000105902624e0142224770167e608959e0702ca11907000000f00108902a31d24e01400d2733d600c4c568f1354301eb4260ee1d07d28544cf6c1, 0x24e0142224770597e607036511918600d2733d600c02a0b93fa73486531d12868e85404913376937a7014266ca8121eb1ce38203f4304883f804604900005902624e0142224770167e607008959e63320b07000000f02a0b93fa86524e01400d, 0x7e607036511921b3842970c562b19309800000f02a86524e01400d2733d631d00c0494c568f1354301eb4260b973405c02d3fa0b83d40d23f70ee02605f5aa8463fd7b417178f1d07d28544cf4c601676c4c82fa1c158108900000100f016026, 0x6c02f06c10162224770597e607036511925418607e1fe1e24a06200f60986cb58d37d37e0e820e0045d651222900400000101300f02a31d24e01400d2733d686800c0494c568f1354301eb4260ee4207d28544cf6c02f06c1016026222477059, 0x160262224770597e60703651191860b93fa0b886503f2de48701f00001300f00102a86524e01400d2733d631d00c0494c568f1354301eb4260b973405c02d3fa0b83d40d23f70ee02605f5aa8463fd7b486842001f17178f3e31d07d28544cf, 0xd2733d68680707d93651192ca1860497d24c56c085468f4cf1354301eb1d04260ee4200890042de01f6cb58d81237d1ed65558a3c43637f000400000100f02a31d24e01400d2733d686800c0494c568f1354301eb4260ee4201d07d28544cf, 0x5c70b0475aa07c01401508801400073405c70b84e0bc01400000f0131aa7696c17783796f200d00001300f1aa28f15523027d33e6c077823c6f23792a86c184c2a000c00000f00124e7e601602602a0b931d86573405c05f00c014477222059, 0x7b41c32f201f71f30e0e562b1ff19d7ba1ec54c4d156e02a02d0490003110f802d0001ed2b733202a00053b02732800701f20b31b0265a563e83101f00077d7c654d02600000701618125254e01f00053b00762d63d7d97c65720160007343fa, 0x540700000040015aa05c0e563c1ff62b06d19d7ba43a54c56e0f902a05900000f0130040010b973405f5aa05c31d0148688653031aa24a00c53b00776937a6f01c73782f82a56f16c256c4096b86ba80e3fd0ee1711541ba4114283f04300f5, 0xb97343281c914f14153b00720971e71f30e0592063de74307008956e19d17962b0590001817d962d08900000401300720b0e20701817d961b2aa5985487ee0700000040070e253b0702516bf3560700000045aa05c63c62b06d19d7ba43e4df, 0x86573401405f0496c077823c2f00ba6f23796c11224301eb1bd4268461713fd3f017605901631b07062c63e19f18a57304900032800701631b53b77d7c60b657362e1a807000053b00701608925257226f19f62c0160000130010041aa6f2379, 0x56e02a0f901f00000f0ba0f56c209800000f0d40bc7d61714261eb43005937a2a76c076c1224c60590000bc0d47d61714261eb4308682e340316c1aa23c6f076911e2a53fd7821591ea4fd3d705900001300f1aa24a02800c32853b0070b931d, 0x2516bf3560b300062b0ad19d0ad00000432800731b0e220b79563b62b6077c146862e2aa8310ad00000f01300400177305c3d27950930bc1aa24a00c53b0073786f06f23792a62f91c26c17821bd22101f71f30e0e51ff62b1ec19d7ba54c4d1, 0xbc1aa24a02800c32853b00701f6c06c276937a1b93796f06f11c308901607031b62c63e19f18a57301600000453b00771f0ad08956e0b319d62b08900000453b71f00720b0e20ad2510b30c51810ad00020971e4f30c500000453b71e209007, 0xd277d7c656122e7d05fb0160000040015970a235d7b11f00b30d20005fb6342540b300000100453b02700702659701f19f0ff54d7be2770702070a217908955f0ad0000013561d955e0890005fb5fa1ed0700001f42525a501f00000f01305c, 0x1423e41540817120360360001553ed2e304900000f01300100400c53b0071aa24a0497d60bc0d405986801b70b77305c0937953d24273340ec4204113fd72f21a25e15441c4300980162032e70ce6c23786f06f21c20270ad71f30e0e51ff1ec, 0x28c4150d20000130010041aa2e720353b0070270ad71f30e0e51ff0d21ec77d7c656122e7d05fb0ad00022f05c23010614317f31827d0491555aa41415031010a03607f40e7a90590003db0363fa3d10b81540d14303d41eb0360003db0b97d6, 0x736b10453b0080f84f371e0fe0000042372117c17b10fa6360e210483123f0f80000083283652ca21163763630e0080000043280078317c04f10f500001300400153b30e71f1aa2e720332815d7b757f0a97b30e300000f22a7784177692f2, 0x53b77d2510e31f02715967b17c161011e00000400153b71f2092030070e359619d7b182f8185c20fe0e30000040017ba32800736b36510453b0f50fe5a25a12be0fe0000040010071047ba0f532836b36553b2110fe2512be30d6370fe000328, 0x32853b5975a619f1f85845850e327b11e0002111675530e30000130040011aa0ad26320332853b00720971f30e11e59701f35d7b10e324c7c05ea60c5a625436b21163701f00000411e53b2092030e30a21f00e30000130041aa0ad263203328, 0x5c1060c61430773d405817f4120ad0d26f06f23922632e720332853b00724c7c011e1617ca58458512166536b7c111d12800031136212100001301f22f05c2300ad1aa27d1552e31060c61430773d405817f4120d26f226d4176f03922e7203, 0x400153b0071f22091612311301337b12be2ca84a6357d91045524f11f413400000159f2ca84a1317d91045524f11f413300059e0c816355213100000153b23120900710935d3654f22be2ca84a63513000001300401f1aa23022f27d1552e3, 0x40675520670000011427d95ec0ff1631812aa8347b15e92075424f32310671495bf4f60f10670000017b10be6177bf1ef1aa1490005305060671aa1ef2065fe0670000132037ee5f214200032800720b31b0f563713c0001f42524f1135000, 0x23010614307720715d58258139a12800000420332853b00712813359711e0a20ff83120715d1f013411e00000419e82f4f313400000453b7ca1305967ba13300000400132853b0071f22091612311301337c113430d4f214013513c067130000, 0xd74000ad00019b1785aa0ad0000130041aa2e720323022f27d1552e305c1060c61430773d405817f41231800c32853b0ad2630d26f06f224b3922a841084c33307f01f11e77d7c62515845851331211285967c15c36101f801f00000422f05c, 0x22714900015522f23027d0580492e305c1061430ad0c617f07776937a4123d40d76f02f243011e3ff1281330003d61243db0d105c3e470b7cc18c12800031119a11e00001300f70b1aa6c077823c2f06f27d63792a80ad3756c142940181c191, 0x48c16200000400153b7b135d0ff3280070be1661f620e23123567d5c97b636b0845ee7d47d56372be1600003db7343fa3d105c70b04701403615f0493102fe40915f0000364261eb4303db7343fa3d105c0d370b4160470490f021915f00001e, 0x40010131aa2e720305c70b15f3f20490b907c2b20990773d43db10a7d67674301283fd0cd3d37e337a3281c914f14153b0070ff35d7b116020715d1f07ca22d2e082f67d8181ed2ec7af67c4f336b2512be2006715a27432a370669b075035, 0x1301622f05c23010614337601f13327d0491132031552e30c60773d400c32853b0071aa3d67671504303e51281151773fd6f10d51c71496c016283e17817c36b60f1f42525980d500017a61017c0007d41f859917a00077d1f259717800000f, 0x17c00026d37517c00000432853b00736b7c10d520b67c71f67f1780000045c95cd7ca0d500001623022f27d1552e305c1060c61430773d405817f41231804937611301f0d510a03607f7a979141784c3ea28c0470d73d376917623c01f00000f, 0x55d17d00000101332800736b3651aa2e704b20370b53b2512be2005a224a15522f23005884e2e31060c62b217f0774123d40d26f06f237a24b1762a32a739237926d3d369b4142c60356d848c25f0750e149a3c317d0001aa17c6f222a11e3d6, 0x1552a705817f4123187e32e35a12a369b3140536d84a74a61853b169969f0aa1850006965a723d18500001300400117c20370b1aa2631ef32853b00720715d1f07ca22d82f8185cd36b17d59b5a124a83124818a1555a516f33e23c24b1762a3, 0x1f420b23523783467f5e720971f30e17d67c19d82f24c2b77be2711852be4f21095a22a369b62814d6cb44d35b6cd68c65838018b1850003ad3b73c769f85d38a3c271818b00000f0131f46c023022f05c10614327d0490591130473e579183e, 0x1622e732853b0071855cd0d52097ca7ba67f1300e231b2510fa18500000f0040010131aa2e722f05c23010614327d0490591130473e505817f41200d3761552e30c60773d40cd4102f27786f214923c7911621783793926c020300c32853b007, 0x6cd03a00001304b2032c60356d848c2d90752ba19a0000040010073651043288317c00f57d37ba67d5ca20e19400001300f0041aa22f05c23010614327d0490591130473e505817f41200d3761552e30c60773d40cd4102f27786f214923c791, 0x1ef2e717c17d19432800736b36510470b53b1f620e2311805a12512be4f16370447b624a67d15522f23005884e19d2e31068180c62b227117f0774123d40d26f06f237a24b1762a737926d6c03d33f36c141419a80569b03a33044b62934e386, 0x2542be2ca5061f22091616302aa0fa24a31b7b615522f23005804984e5525512e310622b0e82ec0c62b23b217f0777434123d40d20c06f06f286f37a24b17637925f20f3fd3f36c144b6d72ef09162944033013b69b03a00000100401300f1aa, 0x1044f632836b7d91aa2e753b4f11792510c563631b7b621164b57e5a103a1f25e60ad37a6f01c711e6f13d615f0b97d60602ab0ad00000400101300f1aa1ef2e717c17d19432800736b3651047d970b1c914f14153b03a5ca5a219d7ba0fe186, 0x1aa2e75ca2071f017d5e519c0000130010073651aa2e73281661f620e19a5e803a03a00021108419a0000130010040073651aa2e753b7ca2311945ca0c07ba13b00000132800736b36553b0ad2ca5a221100863725130d0c0000013004203007, 0x36b3657d91f020715d81882f22d53b7ca20305c70b3f20490b907c2b20990773d43fd0cd3d317f0587d67e31aa6f23796c16f039237a1ed2ef7af2675a522e22b7c62be12c6295a21b22e269b2c60356d848c25f0750e149a3c3035000013004, 0x5a23142a369b03500001300f0040011aa22f05c23010614327d04905911315518c2e30c60773d43fd0cd3d30473e505817f41200d3764102f27786f214923c7911626c083e2e731853b2071f003517d5e65fb27712c00001300f004001328007, 0xf0130040010073651aa2e722f05c23010614327d04905911315518c2e30c60773d43fd0cd3d30473e505817f41200d3764102f27786f214923c7911621786c083e2a731800c32853b13b03a19c0fe2071f022d03517d12c5fb27725461c, 0x32823720b1f436b1047d970b53b7c62512be05126f4f25a224a15522f23005804984e2e31060c62b217f0774123d40d26f06f237a24b1762a339226d2a83d33fd3f369b4147ed07e7e80532165de0c414d25f6cb6c744d0fe00000420726703a, 0x2df4934706cc62934e06d6c76cd68c20f3801ab6d76c54df3ab3a209671807e00000f0010040136f037a6c01aa6f23793927ba0ae32800736b36530d4f25ee14d7b66cb44d35b6cd65865538018b12c0000040011aa1ef17c0073652355ca7ba, 0x20370b1aa1ef20b2352375ca5c319d7ba0fe59b5a124a8312487c018a15522f23005804984e0ae2e31060c62b217f0774123d40d26f06f237a24b1762a32a739237926d2a808e6c03d33fd3f369b4147ed5da07e7e81532165de3e512c18603f, 0x7c17b10b55c320317c00001312c3780ba2f086f0d425f31813b00031134112c0000132037ee0e454a16f0fe0000130010040077d91f420b03a7ba3651aa2e753b24c2b77be13007e2645e80d200000400f00101332800736b3651047d917d17c, 0x4f74344346c70613b6c06c217d7693795556f11171b243013b00000f0131aa6c06c276937a3792680ce6f06f14141170754301241c317d0000040010133281c914f1417431aa2073782f013b6f286f17c59625f61828f02231834913b000004, 0x2078332350ae5ee0e830d50713b0e416f17d1a35720f119f5c30e400001300f55e1aa28f16f15522f23027d05855505c33e1062b26c023c17f12d2a76216c129817d00000400100f01320730d1860e80ae55e1753281c914f1411aa04b2ec3b2, 0x773d43fd0cd3d30473e53764102f27786f214979123c7e801f0f32e732853b0071331621781857d93650351f420b23519c19d0d282d71f7b626f0eb12b8317c07d41f20e407e0350000040011f416355e17532836b82f7b623771f20b0fe365, 0xe400000400107753b0071f416320b23558658720f3c58346c60d257e19d17924d6332ca0d200000471f1035836c419f1c414767f4d10f10d200001300f0010041aa01622f05c23010614327d04905911315505817f41200d0d743018c2e30c6, 0x130041aa2e705922f32853b0071625c967f5cd0e21300fa25113300001300183e00d0d74301aa2e70070fe58258144d2753a86cc2ef57f7b31b60a94640310fe00000400119d17915d0e44ca5c92ca0f11191091db4dd0fe0007b3186166243, 0x773d40cd4103332f27783183d304784c07f23c6f23920d21133e51497916c07e37e132853b0070fe0dc20771f7b61330f146113b1c44ca5831810fe0000040012070dc22f05c23010631814315507f27d2e37e14d443a5060311407bb13b000, 0x2301061430770ad0c02ca16620e13c5895885865873b90ad00000400132800736b36510405c0dc2077b65060f50f11620ad0c02ca20e63713300000f01300423027d04922f05c1061431aa2e715505817f41200d0d743018c3fd0593762e30c6, 0x1041330ad0f143c51025f01f0000130040010073657d96f23921aa2e705922f05c2301061430771620ad15d58258157e44d1ed67d0ad0000130040010073651aa2e71940ad7ba5ca67d20e0ad00001300132800736b3651047d91aa2e722f05c, 0x2301063181aa08d08e6f203500001300f01622f05c23010614327d0490591133761552e30c60773d405817f4123187e100d0071aa2e701f0d743018c3fd0cd4103d33332f20477e877823c84c3e509b6f22a702907f7913921490350d20fe7d9, 0xd200022f05c23010614307727d1552e30c631820f25f4840c000022f05c23010614327d0490591133181552e37e11aa0ad3db3e43eb1496f26f12ab0ad00022f05c23010614327d0490591131aa3d679110a3e52266f06f22a80ad00022f05c, 0x69868b3db22670379137251c5111170c000001300f0077d901f01605923022f27d1552e305c1060c61430773d405817f41231804900c00d4c51aa6f11c739237908e37a2a877884c7ed07f4301283ff7f30c06d96c70e137249a8506d86c639c, 0xcd4304107f30fe49a8506d86c67f120f6d96c739c13300037285d0d20fe0000d28506d80d20008503c46c67fc0d200000f0130071047d901622f05c23010614327d0490591133181552e37e100d4c51aa0d22a76f01c737808d2ab3930c03e4, 0x23010614327d0490591133181552e37e100d1aa6f26f12ab1773e44303db22611779144951107513b00001300f01f01622f05c23010614305937627d1552e30c60773d405817f41204900c00d4c51aa1c739237937a2a71762a87783fd84c7ed, 0x1300403522f05c23010614327d04905911353b0071aa53c6c85110e20c70838340384481f22095f20c000000403505922f53b00703807109523f4477af03800001622f05c2301063181aa0c01336f213b08d08d0000c000710401622f05c, 0x2ab1776c23e484c0604303db22611e0ed1177914172680c013b0e231b73d0fc4495f303d7d464464363e2517d363b63a3a313b00001300f1aa6f23786c226800d4c553b00713b25228564213b0000831335cd50d44807113b0001f22095f2133, 0x64216200000f03522f05c23010631827d1552e37e100d4c50070e24495100556c480585d7fd3c514700000f01300408d01603501f22f05c23010614327d0490591131552e30c60773d405817f4123187e100c00d4c532853b0071aa6f26f1378, 0x453b7b116067c20717d00000453b1335cd7b11601771780000042071f05e91770003db03523022f27d1552e305c1060c61430773d43187e153b0071471620c708313350c5cd44835816f00000f3db00d4c553b73d0fc4495105f203c284, 0x37a2a71762a86c27783fd84c7ed3e50cd4303107911494103d37f337583e16f0d91780e21ed31b18b35d7b116067d20713b00000432853b0075cd0d52097ca7ba0fa13025118b00053b0071780c725262d17d18567f17800020973d5cd0f1185, 0x7be1f024c59620362b71f5495e219f1940000042071f05e117600000100432800731b1ed0e253b18b35d7b116067d20716f00000f01300100408d01f01622f05c23010614327d0490591133761552e30c60773d400c32853b0071aa13b1c7379, 0x3ff7f33db83e3fd0cd3d31470d916f0f119420715d1f01765f158135b14700000432800731b0e21947ba7c10f562e19400000419c00d32853b0075bf1581942eb60c1617c62525a019400000400d32853b19f7b11765bf1581942eb19c000004, 0x41751c2680ed1170c073d0fc4495f303d7d464464363e2517d363b63a3a314700000f01300413b08d01f01622f05c23010614327d0490591131552e30c60773d431800c1aa1c739237937a2a72a86c277884c7ed3e504a07f4303107913d0128, 0x53b0071620c75f70831330d250c4488050530370a16410370006f26f12ab16f00000f01300432800731b0e208d01603501f22f05c23010614327d04905911305817f4123181552e37e100c00d4c553b1aa1476f26f13782ab6c23e484c3db791, 0x1f22f05c23010614327d0490591131552e30c60773d405817f4123187e100c0071aa3db0363e43eb76715031043018c7f31153fd0cd3d316f1c737937a2a76c277883e0370d91780f162d5e325203700000f0136c283e3db3e405c2e300d4c5, 0xc60773d405817f41200c00d53b1aa08d13b1470373d679141710a3e551c1520ed79e0536f26f13781176c22680c016283408313344850d0384d550a15d03700000f00d4c50072522856421620001aa1c72a805300000f0130160ad14708d035, 0x4c553b1aa6f26f116f3783933e484c6c23db79141751c2680ed1171335f603820f85d6d76c564208d2da03800053c37939b6c808d00000483408344750a44850d09503800000f0130040160ad03501f22f05c23010614327d0490591131552e3, 0x83e3fd1335f70cd0d20fe6c480585d6128340837fd3c56d96c708d0d90f117d67f71f5ef24c27563a0160004474483d908d00000f0130371f400720b16303a0160ad03501f22f05c23010614327d04905911305817f4123181552e37e100c00d, 0x725126f4e930b71f33801f00000f01300400c00d4c553b0071aa01615522f23005827d0492e305c1063181430c617f0774123d405937611301f0350ad0371f416320b03a0381c737905337a2a76c284c7ed3e577807f43031079118c7f3115, 0x40c02517d36380c00000c563d0c000053b0ff71e77e00c32800712b63e36b20363503808d00000100401600c32853b0071812528312ca7af7d801f03503755219f5ec0eb36b0380001f277e4ea03700020971e4ea03500000400101600c53b, 0x2521813281aa1671f80845537371851ef0fe40656106819286355713b00001e2240fe00000453b25177d01600c3280ff12a4e922d0d90eb0008214ec10c0d900053b71e77e01600c32808d7d82031420c008d00053b0071f40c72520c00c0000, 0x2034eb83153b7371ed2510eb4fa7ca1300c10dc7ba13b0a935d13b0000130040011aa2e720353b2510072ca3288312520c10dc7ba83012a12e2e01197b33651995bf1ed31b13b4f51f62310704fa1ef5cd50b0f113b00000401353b7c677d007, 0x53b00771e08d31b13b63e08d00000432800731b0e220b01600c53b2034eb73783113b03714712b0d910c22d5234f612a13b00000113b00701600c0e220b2034eb2ca32883131b1ed53b0ff35d52363710c14700000400100732801600c0e220b, 0x11301600c00d4c50071aa6f06f22a72a837984c7ed3e504a07f4303107913d018c7f31155f73fd0d20cd6c480585d3d37fd3c56c715854a1811634ca43603109a05063c0310004e94ea25116200000432853b24c2517c05ef85914700000c328, 0x1130160071aa1620313787786c237980e16f3eb3e551c0471523fd3ce15754a1811634ca09a43603100022f05c23010631827d1552e37e159e52034e09a00000f01300483423022f27d1552e305c1060c61430773d405817f4123187e3049059, 0x21f1425a167671e7c617e0524e209a04a3d53dc1583d009a00001322f05c23010631827d1552e37e13e43db2215f65293bc09a0000040312071f05ef03100000f01300400c14753b08383413322f05c2301063187e327d1552e37e1143049059, 0x63825109a00000400c0c001600714703110409a51b6380dc03100000100401300c0c00070317d954a03a32836b36510414753b13323022f27d1552e305c1060c61430773d43187e104905801600d8312ca30b6377b62110e97d81195a25a97b1, 0x5fe16f0000011407fe4d217501d1470000040675527d983416318153b1a17fe5fe0d22051751981fa1150000045527d983416318106753b1a15fe2050d84ef0d21750670007d980277c1d94ca4d21400cb55f24c7cf0d200000420971e71f4ea, 0x131aa33723010f10f0000040015521631427d95ec1157b11775bf5421d918161b8340671471aa16f3281441dd0831401fa1780f14cc17d64b17d0000131aa3372e75f263d1ad3c817d0001784ee2317ca5071780002be2ac52b1780001ef206, 0x1f63e20971e4ea01f00000c0c001653b00709a63d77d7c606709a0000040010131425521d91811637d961b5ec8340671401150837b11471aa3281dd14416f1775425bf17d5c913124c7c02e07b65531f87d52315070f15234cc28f10f067000, 0x703177d7c62512be06720971e71f30e33851b4e914422d4fb0310000130042030381aa2e701600c32853b0070350370675fe19f1611c46355a57d936b07e12b57e7b603100001300100401600c32853b0070c00317ee09a1818312ca7af7d8, 0x87b354b5cd0841921f624d57f03104a3e484c3db0537916f151c0da07e00023022f27d1552e305c1060c61430773d43187e10490583d53dc1583d003100022f05c01600c00701f2030380311f40c74eb01f00000100420303801600c32853b, 0x133e43db22179163b64451c0ed63a6433a309a00001300400101f13b32800731b1ed0e220b05822f05c23010614317f41231827d1552e37e10490591130ad01600c00d53b85963e20971e73d0350c55237ee2ca10c0cc12e6655a1637167, 0x4905911300d7ee0c054903104a0463e43db2217914176c051c28c1523d33ce1570c000000f0130047ee01f13b32800731b0e205822f05c23010614317f41231827d1552e37e104905911301600c00d4c553b71e71f09a04a0314cb3681dd0c0, 0x317b336504a4b518b1153e484c19250b3db05357f7916f10da51c0530002ac59e7ca11500000701f0e220b01600c32853b07e77d7c62510c07370d90e307e0000e31f80e300001300f01f13b23022f27d1552e305c1060c61430773d43187e1, 0xe220b01600c77d2512be6340dc2071301620f50c007e00001300100401f13b32800731b1ed0e220b05822f05c23010614317f41231827d1552e37e10490591130ad01600c00d53b07e8317c018a7d44eb2aa7d351b7ee7ba12a54b5e10a9522, 0x1aa01f24a01600c32853b0076377b335d3656656362090355a12037ee21d22d16723708454b5cd0ae1926bf05300000101600c32853b00701f0e21ed31b0530ff35d07e5228312ca63752310c01f00000100453b0537b135d0ff19f00701f1ed, 0x3280537c00078311aa01f24a01600c53b0e20c707e2032e70350375fe03500000463d63871f07e00001600c32800708d52305314405300000400101600c32853b0075225231812522ca10c0e90cc12e05330e1ed63e038203053000013001004, 0x19927f08d00053b0357c677d1aa01f24a02801632818a2a24cc3530344691920b62095cd07e00000401301600c53b03525151b0dc0c11aa01f24a2032e713b4eb5fa1f405300000401600c32853b0070538317c003552251b12a035000004013, 0xc00000042717b65f30c000061a60f1920ad00000132800731b1ed36536b63707e00001300400153b0352be25101600c3280071aa51b0c10dc7ba83012a12e05363862b20b1ed31b4eb0a921d35d36507e27f08d22d8184f50530000dc15d179, 0x25256135d3650ad0eb00000400732805383153b0357c677d01600c20b0c07370eb0e34fa4ec7ca12e4f60c000001300100453b0352be00732883107e1ed20b1811aa01f24a7c677d2525612517ee21d5570ad35d7b163420771f0c05c960c192, 0x63b17d0007950657341806347b906c43e17d00003924a0282a52fe3d82d64b917700001300100725218153b2be7c677d3281c914f1411aa7437061312691570000c40525521ed31b6377d418a5531310000010071811aa01f24a53b0357c677d, 0x2525613288312be25101600c0c05527af03871e71f30e7ee4cb3173385ef0ae27119a0eb11919d7b17c10ad6105a21574df03917717d0b98653fa73423544b17e0470c00000135aa17d0b930373440905c06d80e63c17e0000040bc15948f17d, 0x6783408371f01f6382034fb16222d00c00000101300453b0357c60070530c777d0e206771f1042be2511aa01f24a1817af0385612037ee54a0eb0ad1197b101f0000530c020313b0380530000130040010070531811aa01f24a53b0357c677d, 0x100c32853b00701620b0e21ed31b0c50fa63067d35d01f00000400c53b0070160dc20771f64b77d7c62510670c713501600000400c53b00764624c17925182f64b19e0c501600000432853b00700c01603577d7c62510530e21040c71447e9, 0x31d0d40eb0000130071aa2e701620b20332859817a36b0c000000400132800731b0e220b53b0fa0f51ed5531a863635d13c01825405300000453b00720b0e27d32510dc2070f571f32831b19f1616365a036b0380001f277e4f3035000004, 0x17700000f0131aa33720300d13b0ba6c06c237a2686f022617711e5ac3d66be0141682fe7e116800031134617700000f01301c31d0eb05c7d614305827d04905917f0990773761134123d40d743018c3fd0cd4103d32f20476c03e583e79113b, 0x1792034f60f531b04b00c00d0f13375304ef0ff1ef63654d19216846417701c31d0eb05c7d614305827d04905917f0990773764123d40d743018c3fd0cd4103d32f202f5560c000000f1aa0ba6c037a6f022617711e5ac3d60147cc2e52fe7e1, 0x16186173651680000040130013280071aa2e701631b0e253b71f20b7d32510fa2072aa1ed20300c5a52310c063035d6321682540c00005ca6181ef1680000040131aa2e70160070e220b2aa0dc20753b71f7d32510350380530c03280e3, 0x23005827d04905929d05c1061436c017f08111383e2a04127913e40d751c17700000d17717d17700000f01300d02d6f037a6c02f01227d643017317d00031d0eb7d60581734303f50d717700000100c53b0071aa63016035d1ef632168254160]
private def sub_c_0_8 : List Nat := [0x1790dc1aa2e704b00d31d0eb13b7d614305827d46429829d17f41204f6246c07780d73b20302a03804303d06023f917d00000f0130ba6c06c237a0ce6f070b11e33e7d60880880002030070f11775bf7d917700000f01300d1775551ad15522f, 0x1ed04b20300c00d53b0dc20771f7d30f54f61792510fa0350380e305322b0cc0c01601775304ef0ff1361ef63654d36b5bf5a03371922314f508831d0eb13b17d7d631827d46546433e6c07781db2a06cd64d0940c000000400100f013254186, 0x13416117d0e35ea4f525417e00000400132853b1f21610b623135d1097b30074ca11523f6361ed1a85515532541f84f517d0000010071ed36507e5ea25417700000100c53b0072512000f500000401300100f0071aa2e70160e220b2aa32831b, 0xe220b2aa0c01798183287c053b0350c531b1ed00c00d0f13375304ef0ff1361ef6360e55fb1a810c36b1920882545a013b4f51615581f80880000130040011aa2e70160070e220b2aa0c032831b53b0c50fa7c01771798180351ed83012a12e, 0xe220b53b0c50fa0c02aa1ed08827f0a93650880000130040013280071aa2e701631b0e220b53b0c50fa0350c02aa1ed20300c1797c08181775bf17e4f60880f15a55304ef1611361ef0e30535fb0cc2544f50880000130040010071aa2e7016, 0x6f06f12f81177d64301730c000001300400100c32853b0071aa2e701620b0e21ed31b0c00f50c50880fa63067d35d0880000130043280071aa2e701631b0e220b53b0c50350887ca4f30ff12b5a036b0880000130040013280071aa2e701631b, 0x3796f06f12f81297d64301730c00000131aa20600c59d00d0c03786f22f91945e21ad83e1552305dd2981732a01061437a943017f5d21170c000017e0ba19400031d0eb7d617e27d17e00000f3bf33e6c017e00000f01300d1aa6c06c237a379, 0xbe7c817e00000400c53b0071aa01f20665e10b0c01f420b82f03a24c02101f00000100400f01353b00c1aa2067c300765e08800d32859c5b310436536b1f22097ca2314ef0be5ca12b7ba31b63d55257222b0c04f67ee26c5e26c06c217e37a, 0x2077ca1774f35a00ff16000053b00720b0e20c503532831b19f16112b5a036b0c000000100432853b00701f0dc20771f7b617e20b0e21ed0380c00fa0352aa16005322b01f00000100453b01f71f20700c0071aa0162060c065e7c31f4235552, 0x6f24123d47915ff41784c3e439228c04751c3d31520ed3ce64c15b12146112b0f136b5bf05300000101300453b00720b0e20c52aa03532831b1ed0881aa22e22b5f32635fb0dc03805303800000453b00720b0e203532831b0c50c00b60fa2aa, 0x37a1921732982a043012211701c31d0eb6cc05c27d05984c15637534b25d60d17e00000400f01300720b0e232831b53b0fa00c00d1aa7ee2631ad4f654d15522f23005827d0490592e305c33e07c42b0c66c077823c17f07708111383e2a0, 0x1a400000f0131aa6c06c237a3796f06f119c02d1a20eb2cd1a300031134d1a200031134819c00001300f1aa17e6c06c237a3796f033102d0eb17e00001300d1aa3786f06f217e17e00017e7d61943f83f05aa0f917e0007d61550b905f734194, 0x70b4141710a81540f93f00a80000040130dc08832800731b53b20b0e20c563e0fa2aa03501f00c00d1aa19260c5e207e0ff53017e4f61a33782216f06f21a429b1ae31077337517e00040905f4fd3d73d21c21263fd1ae00015523027d0495dc, 0xe20c50350b663e03801f00d1aa0dc05354917e54d1ef4611a33786f06f226d0a81260000a822f2301a405c3db4170a800001329b0a81263033db7a915979340e3d20f90a800001329b40919405f5dc3d73d24261261ea3fd1260000eb7736ba, 0xe232831b53b0c50fa2aa03501f08800c1aa0b663e1261774ca1ae1af5304ef0ff12a1ef05354d5490ad0380001af1a33cc10f1af00001300432853b0075495737ee1dd5bf8270f11af0000135e15bf7ee1ae00000401308832800731b53b20b, 0x20b0e22aa53b0c50350c00b60fa08801f63e16000c1aa0382064ef5ae1790ad36b0181777d900d54917e1a36bf3786f06f20a826d01800000400100732822b22e53b63601835d0180000133280071af5bf7ee5f360c22b0ad00000403800720b, 0x3804c2064ef5ae1790ad36517707e2540181ad15522f23005827d04905929805c33e2e307c84e6c077842b0c67e183e2a017f0773761130f73d47914173e462451c28c3dc1560306c46234923bb25f3a86c70180000010040130071ed32831b, 0x29855f6241bf1560306286c44923bb25f3a86c70c000000400c53b5ae0210380000041aa01801620600c53b00720971e71f5b335602124c17982d03500000400100f01301f08800c00d32853b0071aa20b0e231b0352aa0c50fa0c00b663e160, 0x6c70e10642286f73b506400000f0130040011ad22f05c23015527d33e6c083e41705907c2e342b0770c63d428c00d2a084c0473d384e7e17913e404911351c3dc0f737617f23c1aa7780582631793280e353b0077b60ca5530ad1a83655a2186, 0x42b0c67e37e183e12d2a017f0771130f73d47913e441251c3dc0da0c006423f7b16770ad0f10e94454465045020aa06400001300400f0011aa33e77817920604c00d3281c914f14100736536b5a21862985516cc2b80306c449246d25f0576d9, 0x1f40c77d022b4ef0645f35497b60aa5e15e27b10640001a310f3cc0aa00000100f01300400c1aa0180162060070671f45ae17953b5b32310c74ef32822b7d022e0e308863d04c01f00d7ee1ad15522f23005827d04905905c33e2e307c84e6c0, 0x17c32a5a16f06f22631ad83e35d0a83922f955e15523005827d0490591a441b0df19b1732a034b7a91862984004303d55683870da37c1560305df6c462343e1513bb69c3990456d80af01f00000401808863d1aa01620601f00c32853b007067, 0x41aa01801620600c32853b0070350387c001f19f1616355b336b2375a101f00000f0040130011aa01801620601f08800c00d4c532853b00763d0641f277e7be27777f5b33561632352370215725a97d51791a30aa14410c0e912e134378, 0x81822d7ca2be77d08800c5a27b310935d3654f54f05cd1440e90cc5ed71e30e55122e5ef7ee5c34fa0f103500000400153b01825103815d1f02078182be00c00759d59c36501f00000400c53b0071aa01801620601f20715d1f07ca82f5b3018, 0x5ee56e0e91a326c17404500000100401353b71e32800701825103820726015d1f081822d7ca2be08800c0455ef4f07ee5c31740f11447370450000040010e80cb20715d1f02675511d904500000400101332800753b01825103820726015d1f0, 0x6282c62c732b56b6996240432854506d76c50573ab3a271804300000100401f53b0182510381f020730e04535d7b10a904500000400153b30e71e3280357d40070182510382072600886380f522d7ca1f015d77d00c0450c722e4ef5517b31d9, 0x182070f532818a7d453b77d7c655324600706722e7fb25126008863815d1f081822d00d35d7b16335ea7d90e85721a30aa3781766f06f21ad83e37a0a83923792f915523005827d0591a41732a034b7a94303f53d584c37c3903874102f669b, 0x450677fb5530c722e2464ef0430645725497d92631ad19963367915522f23027d04933705c33e2b23186c00812a00a81d95510350000010130e80a80680574b134e3805410a80000011d91ed56e0a80001a30aa26c5c30640000040010131aa, 0x5c34fa0f10a800000100435d7b10a904500000400181853b2be2517c677d3280b63175510cb4f510c0cc5a25ed35d04300000401300f00101f1aa01853b2510382070f504c32822d7ca1f015d2be7c677d08800c00d00763826003518a7d4, 0x7c10067b17b90075e261030e7d41f822b3175a160f8132be3655a200500000100401353b0182510382071f00070351ed04515d32822d31b04371e00c0e24ef01f8180f57ca2be7c677d0880a97ba7c15a218a7d40a87ee5585e40640f151b064, 0x4a1130da3e451c08800001300c00d1aa3781db22148f5b83d67cc15f2fe04a03100900000401300153b0182510382071f00070351ed04515d32822d31b04371e00c0e24ef01f7ca77d0887ba7c10a87ee5480050f10aa51b00500011a009005, 0x15d1f07ca22d01f0350e21ed31b4ef04371e0450643650050885c24fa0f100500000100400f01353b01825103815d1f02078180f52be08800d1aa7ee1765483370096c06c237a37980e6f06f12f802d1a27d60d416a05827d049059031143412, 0x2ca83153b1f25a910c5a15a235d01800000400700525218153b26f0f571f01600000100400c53b0071aa0182512be0051f416320b25901620600500000453b0182510071aa0052060160f50e27d300500000400153b01825100c328007038207, 0x5ec36b0085a10080000010040070052ca32883125200c53b20b2352377af01f5af05124c17901882d71f06719f1615a15ec36b01800000100400720b0052ca25200c53b1aa1ef20601601816f71f30e5fa64724c01f000001328007237235005, 0x2636bf01f00000f0131aa33732810c0070052521811925551ad15522f23027d04905931814305c33e7e31136c077843912d6f207a19b4d00380006795c220303500053b1f20073280058315a15a910c01f00000732800583125253b06719f161, 0x3280058310f10352034fa0371440aa5a94cc16703500000400732800583118153b8595720aa03500000101300400c53b00877f2777be77e1f20050077af0183288312521811aa59b01f2111671f863669010c36b1701790350f15230380aa555, 0xeb0bc15912281c0c000079522f4294fd0af00001300f05c0ce01c1246c21221bd4300ad0000130070052523282037ee32a08800000401353b01f7b119f00c00877f7be0050077af0182525c95e903560c5bf7ee06400053b00877e1f2018007, 0x79525f64d4743580ad00000d1aa19c02d13b0c500000f01300700525218100d3281aa32a5552e75830ad0af6c23796f11171b24300c000001370b00d1aa3782f06f27d61063752e33100af0c00580593181437e10f917f3eb41251c0d70af000, 0x35884803b25f6d86c66c739c03b00000100400f0130070052522ca7af32836b53b35d83100877e0df21163730b1811aa7be19f1f82771676902435500351f20181040884fa0c02636bf00c00d04b2e70c56f037a6c02f083e0af60105c0ad734, 0x77f01f19f35d06410436b0df2111671f86900be2435500350884fa0c00ad8595721ad1a315522f23005827d05933137883e1a41732a005c1060f91c739237979151c3d584c84e2b211703b6d920f85d6d76c52da80801f00000710453b19f005, 0x5a110c03b0000040010070052ca32883100c53b7af01f20971e71f30e0355af06f1f619a4f410c5a10df35d01f00000400700525218124c17955003500000100400f0130050077af0182ca32883125218100c00d4c553b1aa0081f277e7be277, 0x4fa0f100900000100f01353b35d7b30073280058312ca07e1ed2521811aa2037ee54860f0091923376c06c257f55e37a37980e6f06f12f802d22a1a201c0eb3d605c05827d0490592b210a41211351c0da00900053b71e2090073280058314f4, 0x60c5bf7ee08800000401353b71f71e20901800732800583110c7c10640f17375232037ee5480aa0640005c21ae20306400000100400c53b78071f71e2090073280058312ca01f07e31b1ed0e20187b335d59b03b0841f627717024c1790095c2, 0x63735d03b0000040010070052ca32883153b20971e00922d4f403b10c35d0df00900000100400c53b78071f71e0073280058312ca01f07e31b1ed0e201818100963710c7c16345c924c17906419f0880f15234cb0aa009000013018007005252, 0xfa0058312ca07e1ed03b5c92521814f45a913612a4f54611661f65542710880f14f62037ee63e0aa5495551c40640000040010070052ca32883153b20715d1f07ca22d81803b10c4f44f513603b00000400132822d53b7ca0070052ca8315a1, 0x1a80180070058310f14fa5232037ee0aa54b0af00000100401832800701f31b0e253b0090fa0058312ca07e1ed03b5c918177e12a0e34611c41d10840ae24c0880f14f64c92030aa63e0ad00000101300432810c1a801800701f31b0e253b009, 0x58312ca07e1ed03b5c91811a810c0641f21612310e35534f52718301360884610f15234cb0aa06400000101300401832800701f31b0e253b0090fa0058312ca07e1ed03b5c900c0641f80ad4ee0af5bf0882037ee7be5f306400001332810c, 0x5ed0cc4f523107e0e201818b1aa50b1742037ee21f67a55719256101f5460eb02d6f06f237a26d6c048f0bc6be0640007ac26b01f0000010070052ca32883153b01f1ed31b00906463663735d00900000400101832800701f31b0e253b0090fa, 0xcc53b7c677d0180070052ca8312521811aa0f14f67ee21f55719256101f5460eb02d6f06f237a26d6c048f0bc6be0c000067a5c32030af00012a25352a2ca0ad00000101300f53b0070052ca32883125200918126f1ed6371097c677d0e335d, 0x11304a41209a09a00000100453b00925101800c00717850b1990e206400000100453b0092517c677d0180070052ca32883125218100c26f0e30e21ed07e63710935d18b5ed0cc2714f523106412a0ad0af0c020715d04304300000101300f328, 0xbc6c048f0a800001300f0f11aa0f52e753b2517c60180070051810a84cb09a0b931d0db0146f048f37a6c009a00001300f0aa1aa33709a0eb0bc02d48f6f06c037a09a00000f7d600732800583100d4c505827d0490593181430312e317f081, 0x3384f51740ae21f7ee54a5ef0a82713b25541c809a0000010040131921aa33700953b71f0f504c7c600700518100d3281c914f1417430527064800a815522f23031803103d04a84c0a800000400f1aa00953b71f0f504c2090eb02d6f03de37a, 0x511f604300000100401353b04320971e71f0070052ca32883130e63710936506435d00977d25209a5c360f7ee09a0000010130040070052ca32883153b04330e63736501820935d5cd1091aa00971f0f52e725131771e25218109a0e21447af, 0x3f20ad0000010040131aa0162e753b00700525218126f2092ca2517af30b77d32809a36563419d7b18185c32717ee61009a00000401300700525253b6775e37b17ee5c309a00000400153b00925100732800583100c04371f30e31709a22d084, 0x83101c31d0eb05c6761060da0000010130070052ca32883121f0c501c31d0eb05c6761060c500000f01300d1aa0ad6c06c237a37980e6f06f12f81294301b91583fd7123ea3d61531eb4260c50000010130070052ca32883148f12c124014676, 0xf01319d00d1aa6c06c268b37a37919734e6f06f140147d1171c34300db00000f01353b7c677d00700525218100d1aa0da0ad6c06c237a3796f06f12f81297d64301b91b23fd56111f22a3d67918681913ea7a10ad0000010070052ca328, 0x77d0183281c914f14110436563419d56e1574df0c54fa0ad74625a1310392690730a322f23005931814305c25f0db3787e00f76f283e3103795f70ad0003110f70f700001e0b97e079907b1963770f440142c3e43eb2e53ed15311379e79d0f7, 0x1300100400932800704331b7b600c53b0057af05125106f1aa0162462522ca30b3384ed21109a0ad2e718126f71e2090e901863419d7b156e5cd0c51740c500000400101300700525253b2512ca7af30b3381aa01604c2e718126f71e2097c6, 0x1a800900c53b22d2111f805106f0510000016901f606f00000101300453b0092510180070052ca25218100c3281aa04331b7b62110e97af26f01605130b06f20971e2e72463384ed09a0ad0c510935d5cd1747ee21f54a0680a81c83b2043000, 0x53b7c136b01835d0d57b31a80097c677d2521811aa7ee21f5570681922465615540a80a80000010130040070052ca3288311aa0cc27101f4f581821f1c80680a800001332800704336b53b00977d01800525260f5c27ee09a000004001328043, 0x2ca4f51671f85530ad0000130040011aa2631ef53b35d1097b33280071850f10fc50612a12e50b1612310b60ad4ca11523f6361ed1a85515532541f84f50ad0001812524d65571920ad00000400101332804310c1090070052ca8314f520e1f6, 0x4ea06204f3b210f3cc24a6c237938129c0c55b91973107733f70620005aa29c4fd63e4140ce0c50000011097b344343f0620620000045bf1aa1ef0ad0dc5064f60f10ad0000040015bf10932853b0070ad4f673712a12e4fa1f21612310b617d, 0x3287c100736b01881806215d06200000100453b35d32800706231b7b65e92520c823f25106200000400100f0135bf1aa2631ef53b35d1097b33280070ad0e22e01440c70830dc71f5425ec23f1f22771818312ca4f41671f869024d5075550f1, 0x6200000400153b32804310c1090070052ca8314f52317c136b01835d0d50644fb0f106400000100420e1f653b3280437c100736b01835d0d57b31a80092517c677d00583125218100c1925610620c11f02714ed5540f10aa7d8062000001004, 0x53b3280437c100736b01835d0d51097b310c1a80092510052ca83125218100c4f51f620e23109a0620dc20771f7b64ed26f5540e20c006200001300132804310c1090070052ca8314f51aa2e736b1a853b0097c62520a806206471e08357331b, 0x4a04f70684c44b03d01f00000f1aa0eb02d6f06f237a26d6c048f0bc6be02d0000010040513280437c100736b10c1a853b0092517c677d0180052ca83100c10935d0d54f506220e23101664709a0e231b0dc20771f5534ed0c0062000001004, 0x1f1704f52070e86340090000040010133280437c100c0070052ca53b00925106266a36b10c1a87c677d01825218100d1aa1f620e18063420771f7b64ed26f5530e22710883370f10c04f613621f4cc19256101f35302d15522f230031671318, 0x81807031b07e0cb6371a810c7c14f50880fe1925558630685461d10eb8270ba6c06c237a2686f011e0bc6be02d0000040011aa0092060053280072077af0f51ed31b03b01f0000040010180070052ca32883100c53b00925104310c7c1051062, 0x1811ed54e1923370e82ca32883100d5724cc2ec13b5460ba6c06c237a2686f011e0bc6be03100000100401f0070052ca25202d1ed30b03502d00000100400f01301f1aa0092061ef0070052ca32883125218100c53b64763224c1790356bf19e, 0x10131aa0091ef53b0071ed0082770052523281f28315a90f81680fe1f816777e20618154e0e801f1c914f14136b0883371925550311d10682ec05774663e47025a1ad22f23005931807a07975c03b00000100f0131aa0091ef007005252206, 0x86f06225f5aa73405f06400007573479507406506200007303967605100015a1aa3120436c037a6f011e19c0bc6760430001aa21d2063786f23791492180d035867664d3d80430000011aa0091ef0070052522061811ed54e192031555031000, 0xb92f00146c011e37a6f006400000100400f0130091aa53b02d71f0071ed0081f23280058315a90fe2ca0e854601f21d0180f820e2430dc30d24c77e1671ef2772521687b603b63619f0315bf10435320618154e00c0bc04311e8480514df706, 0x490591732e305c29d07c4303f53d542b84e77823c0ed04a6f208839203100064d64c12108800000100401300f53b02d71f3287b60070052ca20e2430dc01f30d24c03b1aa0091ef1ed0082772521f28315a90f81680fe20618154e2ec0da064, 0x76727d0493d511e1520466f03fd3ce15b03b00000400101300f53b02d71f0071ed00827777e1f20052ca0dc01f30d24c20e2433287b61aa0092061ef83125200c00d5a91671f80fe0f816803b63619f03106463e57332a1ad15522f23005827d, 0x7d94e225236522d2111672370fe63774635330e30d0fa6367fb24c1f22776180510c40430b93032308657343fa04705c5aa07153c64e0031492d64090030000137d61aa0091ef00700525220618154e32883100d63e57319217332a4301ad247, 0x2ca0091aa20e5a20fe1ed0081f21ef25220618154e2770dc01f30d24c0180fa1680cc16703b2ec0438480da21d4f677e2436f037a6c00ba5bf0030514df70686f25f0627345aa05905f00300011a31215a3281c914f14125a83136b1aa2061ef, 0x1353b32802d7b671f00700583103110c63619f0091aa20e2ca5a20fe1671ef1ed0082770dc01f30d24c2520181440fa1680cc20618154e03b2ec00319c11e6760bc00300000f00400101300532800703114453b02d7b671f83110c63619f00c, 0x1816bf59f0ae05b03100001300100400f32802d7b653b71f0dc01f1aa00921d2061ef0180070052ca25218100d1ed30d00854e24c2770311440fa4f61680030b931d23073401405c05f11e5aa6f06f219b37a37556c6c081c122003000001004, 0xb973405f31d3031aa00921d0073280058316f06f237a1496c04090ba2f029b7d104300000f0130091aa37811e6c23d637915f6f10b97d606076704a4303d015c03b0000040013280070052ca02d7b68310036377c10dc01f1aa0092061ef252, 0x10c36b7c15bf33703119203b6f06f204337a3791496c00510640eb0ba4f60e20080837be0374cc0381c400300006422f05827d04905914305c41234719b11310a57d4d051c0d70640001240bc05c05940119b06400031134405100000f013230, 0x32883125218100c00d53b00377d7c60160f55610e21ed31b07e0dc71f13c4f66321a87c103b5bf6f033719237a5575736c013b0ba00300000101300f00401f1aa00921d2060180070052ca32883125200c00d53b02d0dc71f7b60036326371a8, 0x10c03b1926f06f204337a3791496c00510ba0640eb02d00001300100400700336553b35d10901f1aa00921d2061ef0180052ca25200c77d2510160f561a0e20dc4f613052b5c20f101600000100401300f01f1aa00921d2061ef0180070052ca, 0xd3281c914f14152b24c1796bf07003b1926f055537a8636c03b21db0510ba74386f53a6cd01c31d16a03c6857e347100d00000100401300f0f11aa33701653b00335d1090091ef0070052ca32883125218100c00d0dc71f7b652b6366bf1a8, 0x2771614f50e302d0000010040130070033651097b31aa0092061ef0052ca32883125218100c02d00d0c112e8340701ed1f66474f51796bf1670fe19206855586300d00000400101300f02d0f10031097b31aa0092061ef0070052ca25218100c, 0x6360e21441ec1a80830081924cc5237be1c403800800001300100401f1aa00921d2060180070052ca25200c02d4f60e203564730b02d0000130040010160031091aa00921d2061ef0180070052ca32883125253b0c112a12e19e0704fa7371f6, 0x71f07000300001300100401600700336553b35d01f1aa00921d2060183280058312520085c25bf1f22091617ba7c116f60f05366500800001300100401600700336553b35d01f1aa00921d2061ef01832800583125218100d02d0dc71f7b64f6, 0x7d55a15ee7c030d00c0000040014ee2a10df22d2115076370e80090007bf7c27cb4ee0080000030045e619f7b17dc1890070000040031f015d2071757cb54c0050000040011aa00753b00c0052520091ef20600335d36501600861a6307be277, 0xdf54c21171f6360090000047c17b119d37020522371f5a16302a101800000400177e77d1f23560082777be16819d7b100d55f55e1d901600015a1757c800d00000f0040010087b17ba19d0f619855f7b31861660890127c10093702232077b6, 0x2be01f0000037c27cb00859b0ff02d0000030040011f015d20737040f0075e530e7b15517b225425164701f0000030040077be0095e500700000f0010047b17ba19d2777be77e1f277d00800c01600d01255f7c17b318616601840f0092a10d8, 0x803724c2b73175e854f35d15a1757b203700000100400371e20900830e71f5fb5e50ae7b10180e57b21750370000030010041a17c27cb7bf0317db25102d7b22310be03500000501f0310000040030017ca1f015d20737081801f7bf02d81f, 0xeb0bc0280ba46a6ad1390640003127103202f06ad05300001304328f2156c904f05100000f15523027d14333e6c06aa5da86904300000300400119f35d7b10385ca15a54d7be27761803b0000011f620e5e803800000400100320971e71f30e, 0x40010030647c27cb02d7b22310be06400000300100400f0130373240077b603b6307c95e66367be2770160091a810c6171a63327101790e431905406836c0518594e904b05348a04f6c906427d0490591430f38696ab2ba37206400000f, 0x39d6ce0a77347950b904865f0880006cd6d404839e73405c0a703d66000a00075700a00675975a75b75d75f76276476683b6c06a038037883a6cd6a139438870f6c13aa3953796ce0060000dc0101c817977c80f6902433657b31995541ed07e, 0x83d6a084038883a6d06d709a6cd33920d3033205d507e00049f0913a86d168a3c53c36c43d909270f6d93fa0a00903da09a00080f18153b0102f40d874a74831249f43c43d0544da76176200670676406876683b6c083d7783886c137900a844, 0x83a20d6d06d733909a6cd07e00053b0102f40d819d0c180f0dc2e077c83012e1c815d1791a174a74831283275f49f07e7d422b1f84f523516620e5ea3652d31996174ca18108804c4da4dc05421f2328395bf06148c48a09176376576683b6c0, 0x53b0102f40d820519d0c180f0dc2e077c83012e1c815d1791a174a74831283275f49f07e1f622e4f02431752a13657b34f51996171f81ed27f18108804c4da4dc0540e083986360c0614a64a20520915f376376576683b6c083d6a02f0840388, 0x6265d93100aa00004c80f77c1ed20e53b20519d74a74831249f6c96c376383983876576683b6c083d6a084038883a6d06d72ec8415ef5e11f40881703a80a808800004c6d168a1dc3c38526c46ce3a70a800004c6cd6783db3395d8088000, 0x6507e0006cd6c76d40a67348124b34943db0c000053b19877c20e0d819d80f2e074a74831249f04c0884da4dc8388392ec0570ad6cd84380a49d4bf3db08800074a74831249f8443946ce6a370d83c3886c10aa06933a7345e16852684c00ad, 0x4dc7613946a36d937808800019d0c180f0dc2e077c83015d1791a174a74831283275f53b49f2050d807e1862542ca08d3657d918061820e19808844a43c0574dc76176270676476683b6c083d7783886c13790c08443946ce6d90a7734795074, 0x2ca18183104843c0544da7610063940686a339d37865f6d903c08800007e0c10dc17919d1a177c0885fb6342540880000b920d53b0c11a119d0dc07e5e50f617982480f2e077c83074a74831283275f49f20e1ed2431991867d943d43c057074, 0xf617982480f2e077c83074a74831283275f49f3657b319908d43d1ed2ca18143c0544da7617068440a703d65803d00053b0c11a119d0dc07e5e50f617982480f2e077c83001012e1c874a74831283275f49f0b90883657b319908d43d1ed31b, 0x29a84b05c0a05fd26827a4a708800053b0c11a119d0dc07e5e50f617982480f2e077c83015d74a74831283275f49f08873403d0b320e1ed2431991862547d943d43c0574dc7617068440750a70aa03d00008873405c53b0c11a119d0dc07e5e5, 0x4dc76583829576683b6c083d6a084038883a6d06d76c13a868a3c36c43a76ce85229384b08800080f01077c1ed5fa22b25418620e53b5e50f674a74831249f84439470f6a370d83c3886c10882ec0573aa0ad0880000234dc06828f37908a6ce, 0x7617634da4dc7650540e08637664a64a283b6c083d6a084038883a6d06d709a09a00003d53b0c11a119d0dc07e5e50f617982480f2e077c83001012e1c815d74a74831283275f49f0b320e1ed2435fa1994e41862ca1f47d95ab0887617634da, 0xad0007347950b904865f0a000053b0f680f2e074a7483120a00ad09a04b06162b09a00053b0f674a74831249f8443946ce6a33798524da4dc7340548636850864a20ad00077c1f680f1ed02309a8446ce2935ba6587730a000074a74831249f, 0x82477c83001012e1c815d74a74831283275f80f49f03d0883657b319908d1ed31b2ca2521818315fb6476257d26c03886c109a3814dc06876108270637908a39d84439444270f0a005c0a75fd2680780ad03d0004a20916854a673427a05c5eb, 0x6c03886c13797786cd00677c7b346a02854608a44204873409a09a00005c77c7b374a74831249f0780b14144dc76208276476683b6c083d7783886d46c18122684a209a00074a74831249f4da4dc83808800053b0c11a119d0dc07e5e50f6179, 0x3af6eb00a43d43c0c000a00008208a85f44281200a48a4a27ee00a00001053b80f83177c2ca4f52231812527b374a74831249f08876200670676476683b6c083d7783886c137909a06800a44a44208a09a00074a74831249f76276476683b83d, 0x2ca2521818315fb6471f64f522309a00a4da4dc05483986346a02c60c4a206100a00004f2fc6fc6ce68573405c02c65802c00001080f83118125277c2ca7b374a74831249f76200670676406876683b6c083d7783886cd6c16a23796ce39570f, 0x1bc0610003d65fc31d1875831d84300f07f511442106100077c20e53b0f64da4dc8390576cd46b80a84349d4bf3db02c00003d53b0c11a119d0dc07e5e50f617982480f2e077c83001012e1c815d74a74831283275f3657b319908d1ed31b20b, 0x5fa22b25418620e53b3450f674a74831249f02c76200670628f76406876683b6c083d7783886cd6c76c16a22993796ce39539e70f3af6eb06143d43c0c006222362a5e031000600006537908208a85f05c06183e2794a746705209f60056c56a, 0x17982480f2e077c83001012e1c815d74a74831283275f49f00a0b320e1ed2435fa1994e41862ca1f47d95ab00608876270628f76476683b6c083d7783886cd6c76c129937929a6d45aa84b06208781248a22180e40900600080f7d901077c1ed, 0x8396fc6d03a76c43c368a6a26c16cd19d17953b0dc07e8240c11a15e515d77c80f5fa1991f425222e3657d95ab5fb29220e2ec05724f0652435833391861c65e146b43026880a13273442605c1cf3f700a00003d53b0c11a119d0dc07e5e50f6, 0x6c08406d03a76cf6cd53b0c11a119d0dc07e5e50f617982480f2e077c00a1ed0545fb1ff0b343c22e86336580a60c7343fa3390290661845057e700600074a74831249f00683275f76176376576683b83d6c03886a083a6c98406d703d6c3838, 0x7d97d054e00a00001053b80f77c1a119d17915d0060dd2710ae1c82050d82f45276902a15070e855431700a0001791a177c80f0dc0c107e0064e41ed5fb64725400600074a74831283275f00676103d49f6c96c38388396fc76376576683b83d, 0x3d00076104c04f44702c00077c0e415d1790060ae19d1a153b82002954f02900019d17953b82000a00615d1a177c80f0e820e1ed4f22ca61b54e1f40c77d302900015d77c1790060ae19d1a180f53b0dd00a8240410e820e1ed4f22ca633104, 0x4dc21f3805bf6cd6253886c13816ec33a5aa2934ec0f401c85244743d46a04f0a36c30610003113783394dc5bf21f06100053b0d820574a74831249f6c26c06a37d283b6a162576643370e03d04f39544704c4dc3813a96fc041000761763765, 0x6100073408785248b6c87ee0ac4a206100074a74831283275f15d00600a02953b2050d802c1797c75190107b677c0ae0e41c819d1a180f23569036722b2711f80cc1041404b761704118106104100031174a74831280f77c23506101053b2a1, 0x6c10023853ad6e86e74c80020000aa6ce06937e1dc76c00200200074a74831249f3808386cd6ec6258523888401dc4c676c0020650001f474a74831249f6c26c06a37d276937a3946a168b43323970e39506180a6cd6d43a98526e71dc3826e9, 0x37d4be7f26d73c506600031153b2050d84477c777c80f5071404da3671f41095ca2ca4615190ae74a7483120650026cd6c723950911c51b0232994432037ee60c54a3411960603e701501500053b2055ca74a74849f62584439438870f70d4c6]
private def sub_c_0_9 : List Nat := [0x5c85204d44306662584416e3886ce4296c129a0150001f480f77c2ca14074a74831249f3cd11c4bf0666e78380a36ce4be39523970e6a46da4331ab6a140912029f3ed0660003fa73474a74849f0b203f6ce72b39511b70e6da83d4330ac388, 0x5071095ca80f1403674470610ae49f0650026c76cd23950911c51b0234510747348520ac6d46da39500200031153b2050d804f44702c7c777c80f5071404da3671f41095ca2ca5190ae74a74831201533980a60c6627343fa7ee83e1ad292023, 0x3671f41095ca2ca51949f04f44706101500280a7343fa85204d06670f07e39400200073474a74831270e6a46da4330870ac6a14a238837d83e7f26d74be3c507e00074a74831249f3956ce6c88386e73ad3b780506600031153b51920577c0d8, 0x1c800600a0e40290ae7b62050d85197c702c04150724d1091400e82ca5ca55461b2714da0026c903d83876683b6c083d6a038884083a6a26d76d00150a83976cf04d06580a3fa00200046b43c0a301500053b0d820502c7c777c80f5071404da, 0x45e82540ae63724c36b7c16170150001a177c80f53b00619815a46182a5061f42355e75073650cb0e85e800a0001a180f0061811630d20060000021a177c80f4d10c71406bf7bb0060001a174a74831283275f77c01080f53b49f19d17915d, 0xf27b33b23956fc3836e776276406500004104d74a74831249f6a183d62543383b6fc70e76639503d06100074a74831249f3803a96a304d00074a74831249f3aa3816a404100000f22f23027d04905905c07c2b20f383c6a170d121029000001, 0x2544f508800000100300406449f80f1a100a0e21ed31b3241234f601536502961a0825cd5a015a2232ca3324f51f606400001e7ac1f308200000400f01383275f00249f0290eb0ba6c06c26a37d283b6a106162576643306570e02900000137a, 0x9a0000040030010887d733235d7b615a6477b22be09a0000015e863225408800000300100406408877d7c62512be8230ae30d6473171757cb54f06400000400300149f80f1a100a0e21ed31b3241234f601536502961a0825cd15a2233321f6, 0x35d3656304064ab0a80000010040032011757cb02755e2944f31810a70000030011ed0ae84a2ca0441757cb3320440000010030ae1f504433215a0440000040030642a17c018a7d409a80f83184a0640000030010ae1f509a30e30d03b2be630, 0x64b5b30a70a800001e0a70a700005e20a0a700000300400106420715d1f081837000501f80f0101a11ed22d32407025464781f7c01234f506400000100300400f0640100120e21ed04424c1790a70a80886320bf2ca064000001004003201016, 0x2542ca5500a817b7613b24df04106b06c00074a74831249f8396a904f03d76683b6c083d6a038884083a6d76d006b06b0000506c43c368a3a86fc0327343da7950b903078d06b00003206d5aa0320003113a76fc06c3fa06b05002f41f050000, 0x7bf0b220e0e833b4f200e2ca1ed64600e00057f5e87b30b20000e820e7bf7c24f04d21860ad00064757f1860aa00001f03b5fe63077d06d00000f01300300400149f80f1a10028323245e782a75f3657d903803a54e15a1755ca17040f59d24c, 0x1860aa0127c12f46375ee7d40ad0007ba7b911a00e24c54c7bf7c20ad57f1661867b34f00cb0aa0127c126a7c05ee0b221100e0000e810957f1661865a20b20001d91404d10aa0007ba7b90aa0e80ad54c1f000e7bb00e0007ba0ae7b911a0f6, 0x13906d0ad4e70b20003113690ad00031136d06d00000300100401f06d7c21f525102d7b22310be01f00000100300406d71f30e5fa18924c7b100e64715a2be7b206d0007ba7b900e2050d882e0cb5270e85510ad00e0001090cb0d87ba7b911a, 0x7b67be2770096366181a810c7b30c04f37b814e13906d0ad0c44e723027d04914308106d0000eb1240143f20c400000f0137d90b27156ad7137b80b312c8695a54c50436c10c529c1083e50c000001e7110b300000f0017b37d901210c1a8107, 0x7d971014e1390430c401100001100b1d12777be1c455f00b00000102625130e0ae33206d00000100306406c01f1757cb00506d02625130e0ae33206400000f00400300106406c01f7cb5e717554e7d90122a171029432402700503700703b5fe, 0x101306c7d971005401203106420303700703b8596305e60117be2776ad33212c3190510c000000300100400f01306420306c01f1757cb00554e5e77d90122a106d0371420077be27700900b7b68591a61c85730116ad12c48f0430c406c000, 0xc000000300403101604440624c04400000f00100300403132406c0642030c06bf0ae04433271001230e31930d05400703b1867b66305e62a17be8596360511a810c36c06805100000f0030040317d90120c02a17c018a7d409a0c000000400f, 0x3b76e70d000000140f3b25c909a6fc3950c000031135109a00031136105100000300100403104415a1757b235d0be03804400000f00300403106c0270510440120c02a17c018a7d409a04400000400303129403700703b7b65cd63622310c4f4, 0x83c0c45da23014305100000f49f05109a0c06a17d26c048f5da0c423014305100000400100f0130f26cd80f36583275f00249f43383a6a270e6a07684c576606103d0650c06c20d03780c000004174a74849f6c16a44c539583c83d68c80537a, 0x610000137ee2030820a75f30da0005cd61a0820d500080200277c80f53b59c1f420b23583382d6312070d85070c000000100380f49f32415a1750883652d309a6305cd0a709a00000480f65e0020294c905109a00001300f0516a370d12c48f, 0x636c06a37d20db6a10df12106300031d0eb1430df0003111010db0001db48f3d60c415f23006058902b06300000400f01383275f01080f31b00249f5f32ff05276103d3b26c376606105483b4c54a66c06c106308773405200031283206175f, 0x2071f000522d37007081825481f6471237c04f504400001300400100300f06c04401080f31b1ed0e200249f3240647ee20300a12309a3321f62540ae24c0e57c06bf0154f57d91d91811dd2231f85c90c054b0d50da4f30520e03b234f04f468, 0x510290000040010030020102071f022d8184f581f12305200001300300100406c01080f31b1ed00249f0443240647ee2031750052a10063320151231f62540ae7b34f50e517b1f83b20520e001500000100300432406c04480f0100021ed063, 0x100404401503177d7c62be25106d82330d17564701500000100300432406c80f0100021ed0150880297b315a22357f3324d22071f62540ae1237c04f501500000400106c80f1ed0e200201049f32408865e36559c0d58312ca0294c90525c9, 0x402982d64624c01f00000f00300100401303501502932429403101f17554e02706d1637100122a103700703b5fe7b67be27700963633205b6181a61a810c7b324d4f40440682ec33c85904329500700001e23804400020b20c710029000003, 0x10401500000400300100f0353240150295e700749f80f00216323536554e15a17540f08859d2ca01f0375fe64b05115522f23027d0592e305c82807c42b0c66a070d0777d22793d46a141727c43370e0070007ac25005100024f2ff3b2037000, 0x7d238837d06376b6d276c06300037d3916d206300074a7480526e737a6c083d38805200031174a74849f0526c06a37d239483c68b8050740a43fa05200031174a74838883c83d6258053820a46e93fa37f0746c705200053b20580f59c367, 0x3ac4336c077c80f1407343fa07e03f09d53513714d5302ad66f35035968408c39e4627193c003f0007696c04c606c68a3c36c43a74996fb2b13ac6e706c0003a839706406c0003880636c16e83853840640640007d268883f6fa6d76e83b5064, 0x80f14068a3c53c36c44992b176e6e46e73933ac6e86fb0a53950ea03f0903da0ac0702b92ae65a03f0003f20b96c453566f14d3594263ed5aa4141907a840118f07000049f3958443c53c34c674a7487696a06a26c44992b16e476e3936e86e7, 0xa307301053b1be0e85540cc19817531249f06c03f3976c40648443946ce37e6e83bb3846e776c37439d71738c0700730000707343fa08f0700003110740866d90903da05c08f5951b41c247207000074a7487696a06a24c60a349f2ff04f77c, 0x4c837e37d06670f6da3940ac6c773407406200080f53b17519865e1f482d04f46c77c10923540f74a7487694c66c16a26c083d4330736d716d4c837d6ce0668446da6c71ab0625d306200074a7486a24337696a083d6c06c14c677c0cb04f46d, 0x626c903d83883976683b6c083d6a038884083a6d76d007346c46d0a30620004c60506c46cf3c376c68a3a86cd6fc0327343da09007300031177c0cb80f1f482d53b17519865e40f74a74849f04f46c46d0a30527694c66c10626c083d3856e8, 0x5000080f77c23553b1985071095ca1f482d7c746174a74831249f06244704f6c903d83883976683b6c083d6a038884083a6d76d00506c43c368a3a86fc0327343da7950b903078d03200077c0cb80f1f482d53b17519865e40f74a74831249f, 0x3fa6c70a606c00074a7486a24337696a083d6c06c149f2ad2ff04f01053b1be3126d706c0626c40643c33bb84439416e2b56e36e76ce65c07039d38c71706c0004c64997ef0620620006d76e83c33b86e16e976d06200077403e03e00072a534, 0x3f23fa06c00077c80f2355070e80cb1401f482d53b17519865e40f7c774a7480324df05004f46c44746d03e0527694c66c183d6a006c3856e84c837e6e76e13ad3b76da03200074a74876983d6c06c14c606c4c883f37e37d6e76e16ce0a4844, 0x7694c66c16c083d3856e84c837e37d06670f6da3940ac6c77340ab07300074a74849f0502ad03e53066c06c4c56c10703856e807000074a7487694c66c183d6a04c837e6e76e13ad3b76da07000031174a74883c83d80570d37a1016e701c0a4, 0x71738c0730730000737343fa08f0730000860ab6d90903da05c08f5951b41c247207300074a74831249f0704df6c983807000074a74831249f04f46c46d0708380734c583c6a183d80543337a70e6e73953833b768c07000074a74831249f838, 0xcb6c904f46d49f2ff01053b1be0e85540cc19817583f6d76e80736c47f03973b803f6fb07b35734f3950ea7346830ac03f00074a7486c17696c083d83f6e86a24336d76a04c66c901053b1be31249f3c33b57ef6e76fa76c8443946ce37439d, 0x4f46c44746d03f4c583c6a183d62580570d43337a70e6e73953820a46fc6e93fa3ae0a66e86c739303f0006c974a7487694c66c16c083d03f3846e84c837e37d6ce0668446da6c70ac0ab73403f00031174a7486a24337696a083d6c06c177c, 0x70f10136401c31d16a3f201500074a7487d26a083a4c56a26c16c003e49f2ad2ff16d37e0626c40643c339416e2b568a65c78d3a539d7191380404303d03da09b05f78204000053b1757c719877c40f80f65e1400cb07046174a74849f06b6c9, 0x16e2b539d65c03e0000ea2b639e66003200031180f53b2050d800617519865e77c40f0107c77c05272f400274a74831283275f49f0151f423582d5078221091400cb5ca7c103207003f4df05004f2ad46c46d53066c03e06c4c56a20406ce395, 0x80f53b17519865e74a74831249f2ad5a64ee1ad55503f3956ce6fc62516e2b54c56c129c1b46613f604000031170e70f10136401c31d16a3f203f00077407603e0006c35380680326ce03e6fc0487343fa08f6e76e10a40320002ad2ff394, 0x5008b59916a0f405000031180f77c2ca74a74849f6ce6fc62539416e4c56a370d6c16a283a16d03c78d0505a65992b034368a42b2db03c00031165f05029f3ed42b12037753a16a08b05000084b66105c05000079502208c03c71c6d908b03c, 0x1be6900cc1f82357c774a74831249f03221f23203e08509c4435cd48d04d04003c8443950ea70e6a470f4333646a142c7d26c002230331d2f07f51200f462e6163ed29e02200031142c6cd0507950222e57cd04a7e10c64e17de02200031165f, 0x53b1be1f66900cc17519865e46125255040f7c774a74831249f6c304f2ff46d0220415380682ad63606e0d00c536007870f03f7340a00b90b474c4411a002200031153b17577c19840f1f680f65e4612525506c304f46d44746c2ca20e637010, 0xd820583201575f02c0150000021a174a74831283275f77c01080f53b49f2050d82f44610061757c71985277c040f65e0152ca2528225502351f63671041406177c102203283806b0150005383b203902e46c03200031180f77c2ca20e637010, 0x1097cb17555f2715545ee1a803200000f00300100480f71f2070122f40d82057db05a77f2514ee1782311090be5ca12b7c102c0000010030040290d820516323503a5071091405ca19d4d117552782f0157c301671f55202200000300f004013, 0x336ad04d1390c403300072a53e04d0001db48f3d60c40402305940410007ac2880400000010041090e861855427103e0000030012f40d820517503c5074d216603c0000030010042a11090e80321861666375ca7c103c0000030010040e80cb, 0x2e704c25b5ef44746943d19517207205000000300100401300f0070220122f480f7100290d820520771f02c1757cb2a103c19d1c41790e41c80ae03e50720e23106f23619a0cc2710684dc5a94066182e704c5525735f244746943d04118804f, 0x7cb2a105003c1f022d8180621090cb0321a61867c15a20320000014d27b31865a24f510c06200000100400300f0130070220122a17cb1750332f480f7100290d820519d1c417915d0e41c80ae03e50720e23106f23619a0cc2714dc5a9406618, 0x1581881f2545510e802c80f05a17802c00000400110b1ed65e55002c00000100400320540f10b20701502c3671470150000030040010070d820502280f03303252710b40f05a1780cb0e855103200000f0030010040330070220122f40d8175, 0x122a103c22d0625a20cb7c11a605000000400300100f7cb1750d824c1f07bb03c0500120500000500aa0d80500001090cb0e80aa5e80f605000000400300100f7cb1750d84d20cb55f1f036703c1400120330000030040010d820552710b40f, 0x4980070001047101390ad1073bc4e706b00001321f33c0110640000641390111075a331d0660110002c314b06600000f0131047157137b80b38695a34c50436c129c5aa3e510806400000f00300400102c7cb1750d80337b318616605055e1d9, 0x13906602c00000f01201200001300f0030040010072050d803202c1757cb05019d0021c417915d0e45c90ae3671040122f42a11c803e50720e23106f19a0cc2715a961825b0640684dc04c44746943d07206b6ad12c1db3780116cd6d9221094, 0x19d06e07007307407603e50706f0cc07b07e6180680640640007ac28007e00000427107b0000010ae0760000041c80740000040038100730000010040e407000000417906e0000032f406b0000030d80660000032050320007d97101487b8230, 0x9b00000317509a0000013240940007d901280f0071f403206606403c08508b01505a08c08f0905510640000010e80900000010cb08f00000100417808c00000400105a05a00000140f08b0000030045270850007d901206b0660327100071f4, 0x5e80090ae09d0000040012640ae0000030090090000011660a60000017b30a000003555f0a00a30a40a509d09d0000040010be0a500000130e0a400000120e0a300003555f09a08855109b09c09d0a00000037c909d00000471f09c00000135d, 0x105b05b0000350940a54f25e60e40a47b20e509a0ea0000013320e50000012be0e40000047be0da0000040012b70d500000424c0d000003509d0b40be0760a52515e67b209c09a54c0cb0000012770be0000011f60b400003509d0a00a65ca, 0x1809c0f403b0be5e60180000011a60f40000030180180000033700f10000350d00d50da0e50a403b5e60f000000315a0ea00003501280f0cb0d00d50da07b0ea0a305b03809a0ed09b7b20ca0e46470cb0000040ca0ca0000030048200ed000, 0xf90fa0110fe2030ff10110f11401100001312c04329c29b40911400000485910f00000f6c11010000132210ff00000f4c50fe00000f8690fa00001312c0f900000f6ad0f80000032a10f50000047b60cb00003501280f0cb0ea02706d0f00f1, 0x22d11c0000047ca11b0000041f011700000415d0f90000042070b300000702c7d91f40110644f101806e0110000033670640007d901280f0071f406403509401819d06e0700ed07654f06d0f06180a45e509b6300cb0f56360b27150f87130b3, 0x3111b11c0f111e06612612c09a1347df0110000661300f503306213108f5a20f41321340000047c11320000011861310000037cb13000005a1294ee0e412c00000181f12900050b4ef11f09a0f506212600000113611f00000181811e000004, 0x461b1380000047d013700000122e1360000b30f91170f102c03100580f65e02c0001170f90b30f102c65e12603302c0000011d91260000661170f90b311e0f180f01211b11c5cd12c09b09a13402c0000071f47d980f01202c0110b30f9117, 0x1102c1440320645c90c719d80f01203c14d00906b13214e5cd25120912b01100000351914e0000047b114d0001f402c03513c7100181411487b822f23028205c14b4171821440000044ca1410001260c713625213713855f0ea09a65e13c000, 0xf30eb0ba1070f80f300023027d0491431050f314f0f300000f6ab14f00001333c14400001321f1340000012310330000041c402c00001280f01509a03c03311711c0a00a613401500006603208508b01505a08c08f0905510150000071f4, 0xf909a4d103e0000660320071f471080f01206b01519d06e0f907002c0730745c907606403e5070a303306f19a0cc07b07e6180681341440f34e94fb04371e0eb0c41070f871348f0fa5730fe1511011a70ce03e0000130ce0ce0000132f0151, 0x11e5fb11149f14408b1531551570a864659d17b03d3b21582bf83b23027d1597d682811100000f6a015900001376615800001375f1570000013651550000011ed15300000f0048321440000031111110000110071f403206603e0c72520644ef, 0x70d12115803d17b2ff63616a00000f6a116000000f83d15c0007d25da15a15b00000f6c015a0000047c00c000014415749f06e03509408b0c015503859d0881530a817b03d3b21582bf83b23027d1597d68280a80000350940b30f90310050f1, 0x1109d0100a809a54c0e50f415313216a1430eb0c416f0ba48f4c909d0000100cb1441570c049f15a16d83b15803d17b2ff63658316e16f0003111a016e00000f6a316d00022f23005914307c1430000100cb1441570c049f15b15c83c16083b, 0x1733721740000132ba17300003e0350940110071f40c713625213711113506e09d0ea4d155f05b0e50f41311720100160ae09d0000030160160000c016a1234f517200000312312300000322316a0000070c71f403e13625213711113506e035, 0x1f401103e03509409d71080f01203129401819d06e07002c0740ed07654f0f002706d0a45e503b58363054d0cb3190540f563610c5a906816a5c936c1740f35234cc0430eb0c410748f0f80070007101f44f144b14804f0591436c915b0fa14f, 0xc410748f0f817800023027d04914310515b14f17700009d03210b1300f903e0115c96171f417500000410b10b00000412e12e00000100483017400000412a12a00003e03b0110355e509d0000047ba03e0000040dc03b0000040c1011000007, 0x18a4f513117d0e45514f40a411b6360a517e00000125417d00000701212e12a09d06606e0f902c07417517717817917c00017914315b0fa14f71320f1790000eb0c41390f80ba48f4cc1790000030046fd1780001771271780f34cc1770000eb, 0x11d118900018414300701103b17c11e01212e71012a09d0660321771794d609a18512911b0e41785301482cb03955046c02902e4496c904c1850000030014e618500015b0fa14f71320f18400001103b11e09d06b12e12a0321741a8167, 0x13955e17e0001841430c47101901914dc54813a48f55e0f813913a0000131ad19100001328f1900001841430c40eb12771006618b4dc13a55e1390f87130ba1510fa5230fe1011120ce18f0000132e718b000003008008000003001004110110, 0x17e1855c911b11c19212c0e40f54f517c00006603211b11c12c4f40f519200003e03b0111f40295e918500000701217c17e12e12a09d06603217403e03b0111841431270eb0c41851617c61897c31100080f50f418f13a5230f30ba50b0f81f4, 0x20020000041a119c00000709d06603203e03b01112a17c2e017e7d915519611050b4d619b02c17c00000483319b00009d03203e11b0335ca19600012a09d06603203e1855c950b11b17e00000712a09d06603217403e03b01101212e17c11e, 0x61719c03501d17e05002201d00000301d01d0001f425259c17c00000701103b03e09d03206617c80f19c0022e019b1a06171362520f44ef09a00700000701103b17c00211e19c80f09d06603217403e7d915561817d1364f055e09a1a0000004, 0x100402a02a0000037bf1470000037fe0c800001d0110d01175c959a0c84610221305e701d00001d06e0f91750760c807316801d00001d1471306170f413601d00001d08b65e17c61719c7c305a4d62e014703b14700000314714700009a17c, 0x1d02203501614d61a14700003e19d02205002200001d0320ea0c81476175e70d002a01d00001d0c80ea1f40c71362521371410f41470000037c20c800001d0660c809d1471f41362521375c911101d0001470666175e70d002a0ed147000, 0x1003d41600bd1a100001304b04b00063e5e419102317522f23027d04914344305c0990771003d41600bd1a000000400a00a0000d05e702a02a0000355e702909400761a0825c25cd2031750ea16a5e40e57d40cc0b417d4f517e0000137ee175, 0x4f23b200a0c017b2ff04f1231724f54f35b344b44c4681f81a020304b5984f61a14641a20eb0c40280db06c16d1bb12042606c00023005827d0491437d62e317f1001600fe1160d66136156d765b3c01a200019122f23027d04914305c099077, 0xeb0c40db16d70d83c1bb1204261a40000b311c11e1294f51231290000012ca1a30000d00d51531a007b31b5541a20000031be1a000014749f08201d0220355e715301031b13217e0e202909403e19d00702a0e554c55e0b417d0e00b3126181, 0x3d405937617f7d627d2e30490587d20fe11615961383a8282d95b45c561201a01a0001a422f23005805927d04914305c7d62e317f0990773761003d41607d20fe1161596132d95c561201a8285b410000001e7ac01a01a00077577701a01a000, 0x1a700049f08201003e00a4f612310001a0eb0c40514f40840e01a67d215a1201bb42610000014415749f03e19d15c83c16062583b70d4331580f270e6cd0651181a41a600000f6c21a400014301a83c16070d12101a00022f23014309905c077, 0x7d682833e15910000001003e00a12309a0ea13219d55510020362e5e41f80db0db0000db23005927d0491437d611308133e15a15c0ff0fe3eb1011aa0db00001380e1aa00009a0ea49f0820eb0c40514f40db16d0ff1b31a75b50db00001329b, 0x1754f61000840e03b234f1a162e0bd0eb1a67d20fe15a1011510ce12d06c00001312d12d00022f23027d04914305c0990770813d413b0bd76915c0bd00019122f23027d04914305c7d609907733e3d415c0bd1a10001755991911a123027d4f4, 0xc40eb15a15c1201bb42610000049f03e19d0db3b234f0bd0eb1a67d20fe15a1011510ce12d0e00000138630db00001d0220355e715314749f01031b13217e0e202909403e19d00708206c0ea09a08b65e59c0881a21a383112900a1230db, 0x1a7d617f1210a733e2e34120fe11615961383a8286d764c32501a00001013249f19d62e5990840e05551a623027d04914301a7d60a72e31217d21160d615983a82864c0e000083c16070d1211210000eb1007d20611a61a600000400f061061, 0x3856d73c33c03b86c465b13d2ff0e00e000001300f7d26c02406cb6d03853843797786ec0e000001d0220355e715314749f01031b13217e0e202909403e19d0070ea09a08b65e59c0881a21a383112900a4f60e01a15551a623005827d049143, 0x3e19d00701a02a0e554c55e0b417d0b31261814f200a4f65980c01231721a16374f565e1f85e404b0e01901a646404f06a6c34a605400a0001a15e449f22f23005827d04914305c7d617f07712133e2e30fe1160d615910161361558883a828, 0x15749f03e19d0c406c7d283b83c16062515870d4330f270e6cd0651a41b306500015a15c0ff1a70fe1011aa06a40906c00001329c06a00012655f0ea09a65e02a0000b417d4f501a00006c01d0220355e715314749f01031b13217e0e2029094, 0x650000030bf02a00001d19d0070220350945e702915314749f01031b13217e00a2031755e47d41f80cc07b62e01a5e802a0e55550ea09a59c1a34f513406500a00006523005927d0491437d611308112133e0fe15a1010ff1aa3eb065000144, 0x23027d7d633e15a22f05c1430770993d404908105911307c3eb3e410a7912922845871470006c976113d0000132ec1290005e462d1751a14f60f200000a1f40c725202a13701d19d31b0cb06b63154c09a0e500000130d0e000000a0ea09a17c, 0xe50c00f220304b1295984f61a113d2ff04f17b63646407f0d60000100c006607f0eb0c410016f7691221bd43007f0000101230a61314f506622f23027d04914354605c7d607708112184e33e0d611615a5861473db16b3d607f1b754707f000, 0x1361041371f425202a6180160ae01600001d19d03e00a1f40c713625213702a13c06555f4d10a00665e80d60ae01600a00001d19d03e00a1f40c725202a13c0654d106613613755f0a05e81536311311110e054c09400749f01014422b132157, 0x11686f6e802b3843e454716b0280000137060bd00014415749f15a7d283b62515868b03d25f04f44b05200014415713d1000287690520280000665830bd0eb0c416f16e0651511185ff0ae00001383e0650005e462e1751a14f601d00000a155, 0x14415713d17b0100c00cb49f2ff63604f04b1a107f46402b00019d03e4d10101230900a30c04f514415706654c0cb13249f20304b1294f613d2ff04f17b63644b44c46834f0ae46402822f23005927d04914354631807508112105225f0bd, 0x1041f413625213702a61803e01d0ea09a4ef0661110161350a801600000a1551361041371f425202a61803e19d1530a30907d900755f4d113106611154c13501649f01014422b1320cb0c017215708b01d2031290284f613d08202b17b5a501d, 0x59d1a302823701f0370cb5fe64b0820510af23027d1437d68281211597d201f00001615319c00a7d954e0ea0a315509a59d1a309d03a10402802b0a80280000042aa02b00000117002800015300a7d901603a0a31550320225ca01d00000a155, 0x123502800001600a1557d903509d5e808803113607609a01d01f0000046bf01d00000a1557d90a315301603a01d03554e01f0ea09a5ca02801600000400133b02800000a01036b00219c49f0161530a30901557d900709d54e0ea09a08b, 0xa91680c017d63702200013622b5ee02b00001600a1551047d901f0320660501f41362524ef02b09a0644d10f901f00001f06603200a1040220370b30f911711b82d50b05012a05000003201600a1551045ca0b402802b06403700000418002b, 0x4a248a17502300059662c01f02200001301f01f00001e20401f00004b63e02302446b01600000400382300a00000a7d915501601f19c02209d0940385e808817d13609a0054f201d00500000a01f01036b19c01615506b02b0220370b3117, 0x61702404f1f800746b47003703836607512962c03700005022f23005927d31807a7d607933e71c15a05207500001338005200001329505000000f0380380003123817106ae3b40380000686c908a03700044c05707206804402304b02463e024, 0x19022f23005927d3187d607804833e0750790fa6ec0fe07a10102400001337907a00000f77807900000f6aa07500009d00580f03101819d03506e0ed0f05e571009407001207407654f06d05b6180a40e00cb09b6300f563610c02702c00a5a9, 0x33e3d415a0750fa0fe10112d60e15660d28c0cd3f73fd79e18c7ed43003700000700580f03109d01819d06e0350ed06d07607054f0a40f061809b0220270126300f502c5e500a0cb63610c5a90e005b07409471061702404f0370570686c936c, 0x16a0160220241f45c90370eb1481900501914f16c910704f0f871344c1a70fa0720fe7ae1010ff1aa06a40901800000700580f03109d01819d06e0350ed06d07607054f0a40f061809b0225e522f23005805927d04914305c7d617f099077376, 0xec0350000bc0d401b8683fd70b72f7730930361547a142d40e1ac0310000fe1017d215a0eb1271510ce11202400000501280f71000703509d09403101819d06e07002c0760ed0f054f02706d05b5e56180a40e00cb00a09b6300f563610c5a9, 0x9b0a50b403361802d04800000580f09c0b303b01201806b06603200767a5e210c1f20be77f02d6180f50a00375a95070840a30480000011090370000eb0c401b0180050240fa6c48050750e776976a2ea2e942133e70b05c7347950b9427031, 0x6603200580f00703b0b309c04820302411d0fa6c48050757130e776976a1391072ea5062e91f40294212917c377f55206d00000580f09c0b303b01201806b00704877d2515f35e207605709b61804800000326a0570000b301803200580f048, 0x19103506d19d03e13207f0155e41f402907b5ef0350000040b507f00003519100501201806b80f00717606d0110d007807b0da0765e45f31a80a455406d0000040011f024c0c118616612f07800003519100706d5e106d0000eb0c401b191018, 0x10130e82ec2e74dc07f0000037c706d00000501201806b80f00706d1760480110d007807b0da0765e45f31a80a455404800006d0075e104804800000501201806b80f00719d03e13207f0155e41f402907b5ef06d00000501201806b80f007, 0x37604901806603201280f06e2512b801503c60d5c01f40297c377f7800cd5523fd16408a00001806603200501280f0b30f911b11c11e12c09a1300f50f406208f08800000501201806b0660110d011707807b08507606d03c07f074554082000, 0x84009d00003523027d7d633e15a22f05c0050750fa0fe10112d04808a07609409400000501201806b06603206d59a03c07007407f55409400000700503523027d7d633e0750fa0fe05814317f15a22f05c10112d04808260e2030990773d4059, 0x11c19212c0e40f54f50940000b40a35ea08a00000700503523027d7d633e0750fa0fe05814317f15a22f05c10112d04808260e01818b81106603201280f08808a09407606d7d41f80cc0576180a003709b5074dc03309d5a97f161106d00000f, 0x1a006807e11020903209a10b6c937d12a2030a82d984e06b11d0972512b82d553006312b86f6850ab0b246c06300000309709700000f86a0a80001f25a90a500003b01803200580f09b08a0a509408a00000501212e80f12a17401806603211b, 0x18b81106680f7d41f805701a6180a009b0a56117f109d4dc11006311b06300000571003523027d7d633e15a22f05c0750fa0fe10112d0480820120577d406d12e1741f801a6180a081100705814317f60e80f09b0a56117f109d01806618b4dc, 0xfa0fe05814317f15a22f05c10112d04808260e01818b81101206b06603280f6106111a87f106f09d0945ca0a04dc09a1107c320955306300000501206d12e17400703523027d7d633e0750fa0fe05814317f15a22f05c10112d04808260e018, 0x40210210000047b702d00003523027d7d633e15a22f05c0050750fa0fe10112d04801201806b06603280f08206d12e08a06377d1f20be00d77f02d0f50f40a507008407f00d00000300d00d00006306d17400700503523027d7d633e075]
private def sub_c_0_10 : List Nat := [0x19d00d01806b06603200717a02d5ed03c78003525102d0000047db03500020317504801500000501201806b06603280f00703522f23027d05c7d633e15a0750fa0fe10112d04820300d19d03e13214d00902d01561003c0217d425163678000d, 0x1500d00580f00762c59720906300003506e0d001502d01800501204808803c04800001502d00d01806603200501280f00708510b08b05a08808c59608f0902510c055110f04800001502d00d00759662b0b303500000580f00914d01213203e, 0x653d679106310106d08413b5523bd8683215ad14386605f06d00000f6ae08400000f19506d00015112d0ce06300001803518b00571015a1a40f87d237a0ad3bc14f6e73c538371471c3bd04800001502d00580f0350d025104806308a035000, 0x18b00d06b0667100075971f220916111b1960e30b612b0220d90a001a1a806e55155307f12905709a6c906807e61a36c04806d07202e0962d54410910220000a001502d03508204b46d4a207207200000501201806b0b60e303501500d710151, 0x50070070000030f600700000700580f01201803206600d01502d03508202208859606e25103c05a4ee08c0330375ca00500001502d03508200d00580f00703b0222515960f909411e02200001502d03508208a00501212e80f12a17403b018, 0x25106e0a60b44d255f11f00802200000700d00525106e0f111e50703708f09011f5515ea13101518900c00900e0122090f50180e35a200900000334501800000100400300e00e00000300c00c0000010aa01500000500d00d00000319800d000, 0x1310150120180e35a202d00000700d00500909c25106e02202d5074d20350c80a013177e0890120180c016a5a202200000700d5074d20320c818954d03500000700d00525106e03708f09011f00855f1310150120180c00cb63702d00000700d, 0x9000c5ea00c00000508f11f00c00c00000d00706e00909c0221f216103303503708f09001555f0c802d01246103c0670090001f40c72520bf4a02070dc50603c0000050180cb0575ee02d00000700d03706e01502d0120c001500000700d005, 0x2200e0f503500000100431702200000d00750700c11c0f506200c00000182e00c00000700d00506e2510090b311b11e00c4d20a01310220120180c011c5a200900000700d06e2510090b311b00c4d20151264d102200000419e01500003708f, 0x9e06200000500d00700901519d0480f907303c01201807607004554f19a03214e5070f50335a105a0000370900a90480000010030dd03c00000d0070154d208f09055101500000700d0090350120151264d101500000d0a011e0f100c0900a9, 0x5fa1f44f17b814828222f23005c14b41718207e00000700d0120a350716a7100293194f14dc7b80663205a67d606d1900720a827d07529d07e00000f6ac07200018171014b12511a7d61833c52dd6ab86d7d22d96aa06d00001321d066000003, 0x5ab32118225708800000700d1900504dc0850000044b508400000501201822f23005805927d04914305c7d617f0990773763d40c914f7d20fe15b15a07510107212d6151453be43061418c0cd3fd08200000700d0120a350716a03271006207e, 0x84e07908e3586e007e00000500700d01201816a5a14f47d503219d0487100700f90885fa0293190544dc0665a648c19022f23005927d04914305c7d607c33e08184e0430793585bf4d86d91390880007100700f91f40820eb148084107085715, 0x7d633e84e0750790880fa48c0fe0713581016e007a07900000f7e308800000500700d19d0f907303c0120480a350716a4f40e90185a17d50320e071007607001607e0885830293190544dc0665a648c19022f23005927d08205c7d607133e46a, 0x327105fa0293190544dc0665a60791270eb0c402519148c08908a05c32173479571535865c14602500070b7d633e15a0751120fa1010fe08a0007100540b905332015f4ae5e157348f08900000f05305300001302502500022f23005927d05c, 0x16a0327101270eb1482cb5fa4dc32006614b5a632108a08200000700d0120e916a03219d0480747100700251f40820eb14864b0843191074dc7157130663211820fa5a63f74140fe0241911015e157319702500000500700d0120e901816a5a1, 0x64e0cd0473d306200000d00700523022f27d05c84e0597104dc10e0383b380a0696ec03800000d00719d0f907303c0120480a350716a7d50e00704f40e907e0250625307b808223027d7d606d0720a807529d5a663e01f02500000700d7b8012, 0x22f23014309905c0773d427d04904779e18d3d30cd08200005923027d04914311322f07c05c06207e1502d010a0842390620000078056c453352f39807e00000700d8056c422f23014309905c0773d405927d0491130704de6ce1cd3983fd, 0x4200000500700d22f23027d05c84e08805814317f41204908105911302c0a40730f90a350703254d77e0270e071007019d0ab03806659616215b1840fa07517376906207a1490691a43eb3e543b43d0f723951c08204248a0d7575517095038, 0x23005805927d14305c7d607c17f41206233e04315a0750fa0a80fe2d910108212d0293190546155e14dc31f2030af0790620000030820820002a164b51908200000700d1430730f90a350703202719d0387130fa15b62b04201f0620000040a2, 0x19d0480f90a350703254d77e02703c0120747d215a0880ba48f4cc0e957320302416208900007962b04201f0880001910245e107900000500700d01519d0f900907303c01202c05a0a40480a350703202754d77e0250f516a7d501871007022f, 0x4d215d7b959e02500000d00700901519d0f902c07303c71001204805a0a30a450703202754d77e0250f50620eb0890fa14f7133c571408b0825300291071410150001482d62d75fa32032142908b00000700d0620c40eb01502c05a0a4073009, 0x412e757306200000100424d05a00003555103500000905a19d0f907303c03c00000d00701577d7c60090e40250f182f4d150612611b4d250b11f05a0000040010030250250001040250250000e20c77fe26514083419852b7cb5611d9163181, 0x14f08b50608c14a1484260031e306200000750614110708c0001f40290035ec13908b00000325b00300000d06b7fb0e30c40eb7d215a0ba48f0625731340240d906200000500d01206b0f87131930620fa8110e109d0890000030130d80684dc, 0x4106804100019d0c40eb08908c1f40290035e913908b0000c41482d60031395e932014b2d732142908900000500d0070120157c677d0e30090e40e00450760187100c40eb19d07007305a07404811954d0337fb52b03206b0f55540af089062, 0xf90f111e00c08f09003504100000500d0070120187100eb0150e47c677d0090760e004503519d07007305a07406204811919a54f03371e52b03206b5540cc08b0f87130410fa0795c362b01f0410000ba04104100000101306f20e4fb4cc21f, 0x14309905c0773d417f7d627d0490580120180150e477d00919d0f907007305a1190760e054f03309b19a04815b1840fa14f7138053c50622c60646271f401500017f15b1840fa14f8053c50c92c66270620005c32031755e1048000009012041, 0x7fd09829152303c00017f0c308115b05c31d0eb0fa14f10605810a6c43c562210303500000500700d0cb0180b30760150370905ee02d7d455f63713102d0000017bb01500000903c0120150f111e00c08f09003500c00000500d03c04122f230, 0x120cc7d40eb0c46ba1e314f7d20fe15a1010ba11452303c0001797102391f40351430eb0c48461543fd4301e407203c0411943f04cc5aa09803500000f1b91bd6c00410000eb1544308463fd0c401b1713e170b1691fe16477340e6c48053d2, 0x130c503c0000050127d40187100b323903559903c22f23005927d14304105c7d607c33e08184e10a0753e47670a804a4303d016503500023027d0490410000c419113911d03c0007102390120cc7d403503c03500003c23027d04903c000426, 0x7101780641f40291420357150f871386b1ab0fa0fe10103c0494260410eb0c41bb4cc5730ba0245990350000490eb8461543fd4301e104900000700d0fe10122f23014305c0ac12d15b11311d4a65993e51a50712934d904900005903c03c000, 0x14f7d20fe0750721e10031f414859e05a0007104260410eb0c41eb43004910714c0720fe14f1e30031f414859e0490000050410c40eb4260120180f87130fa1bb4cc5730ba2030245990490000050070120cb01812b0b314e0cc7d402d07419d, 0xde01600076933e2f210f0620007d628c0cd4173fd0361287674300500000120cb0b30eb8461543fd43005a7150f871386b0fa8111e10fe1200190031015231f403c06a19005059e6c910804f3e54431aa03c0000eb1544308463fd71010714a, 0x12d60e60d0de03500000500d01200900c0b307602d0700740cb5547d419a0cc0a507354f14e02c19d01809c03711f6370e401603504903c22f23005805927d14305c7d609917f0813760773d441205041006215a0750fa0fe15b10112d60e60d, 0x1f414808c0490000127d40cb22f23005805927d14304105c7d60992e317f3760773d44120504103330357d276933e0fa14f2f26436c471320f3c515662228103c00004123022f05c1430770993d405005937608117f05815a0750fa0fe15b101, 0x14e0a501650703303c0c400315a0750fa04957348f0af62e09b0856370030000eb2030244ec5990ba04900000700d0c40eb03250714e01207407019d7107d27690fa14f7130490031e342684605a1543fd0644302361b94dc57318b0030000eb, 0x15a01657348f1bb5e442617519112016201600000d0077d215a0eb00c00901202d02c0030900b30a350703200a77e07302719d2030241625960ba01600000500d00701200900c02d07407302c07019d0cb0180b307609c55419a54f7d40cc032, 0x270e00e407071009c16204205a2cb2d74dc5aa07a09807e05a0000825a502905a0000c40eb48f1bd5e443017519112216203c00000500700d0c40eb00900c01202d0730030900b30a35070320270e00e416a02c00a77e7d50740cb01809c7d2, 0x50703202702c00a77e0e00e416a7d50160fa07576909c07457303c1a407071010f0f505a0664dc31906f64b06600000106f06f0002cb2ca71006f00000700d0120f50160fa71314f3c57140eb00c00902d02c0030900b30a350703200a77e073, 0xd0160fa0757690eb0c401b12700900c01202d0730030900b30a35070320270e00e416a02c00a77e7d50740cb01809c57303c1a406606a1915aa5e41970933f770b08a07d33e42103c00000500700d00c0b30120180cb00902d0730030900a3, 0x1511a77d608a33e6522f20660530007d60eb0c486805c3340ec7954200312e306600000d04b0fa07576971380514f0eb0c401b1270ce07a06a70b08a64e33e0b90533b14217343fa15f1df5832f28190b80a13f71e33fd4761ba053000005007, 0x3d44120fa0507134100380620f500300000700d00c00901202d02c0030900b30a350703200a77e07302716a0e00e407009c0eb01603c2031294dc0531625a604205a0ba1a400a0000fa07537a76980571314f3c56c47fd0eb1270850531a437f, 0x50702c03258302700000700d00300c00900100a4d116318101600a0000047d301600000700d00111f02c4d618113800a00000114000100000c0b300901202d19d0030900e00e400a22f23005805927d14304103505c7d609917f3767d207733e, 0x6b30380000700cb07419a5547d50350000044b702600000700d00900c0b300a01507302c00309c77d0e402685b02506402500000d0b307606401654f1a30e001600000700d00900c0b300a01507000302916302802702d00000700d09c0b34d2, 0x2f207100000700d00300c09c0b30091311a384a63d2035a316302802711f0011784d102c06f0000eb0c48680621e75ee4260bb09b0ee6364202d22a22a42d46e20620003111a906200003803c04205a0003c93ca72704200000f6b403c00000f, 0x11301507019d07620318b4e95964d74dc15b07115a1930522144dd07a3e40365a67a979119a3ea03c0380d73c907c05200000f6b507c0002307d627d0f503c0382e23ca72707a00005914337604123022f05c0770993d405041005817f412769, 0x4f0002307d627d2e23ca72707a00005914337604123022f05c0770993d40504107d627d07e0f507a0380fe2e207c03800009c10f63e18e03807d2463052f66cf07e00005e30407d00000500700d05814317f41223022f27d05c84e041081059, 0x37818e6b638908200000d0074d707c07c00014317f2307d627d0586c36cf07c3bc15607e6d16220822d93a32f76d007c0006fc6cd3a73936d008200001381a07e00001383807c00000700523022f27d05c84e0590b304f39d39e44706980a6d4, 0x1040260830520387d237a04f10f63e18e07d07a04d5a613402800001e07a07a00005e21207a00000700d0b30150730764f205b03252b23022f27d05c84e07019d0f518e03c07a7263cb72704f04d07c08204c38a43d0b10b06ec04f00001300f, 0x900c0b307600a01507000319d02d0730160261a30e05540250e20c710408302c09c0671f203503c04272605a18e52b70b0622300287d633e02800000d00700900c0b300a01507302c19d00307609c06f0e052b4f203305b0280320644610c7, 0xa01502500307007302d0160e20c710408302c09c0671f219d0261a30e003503c0427263cb72705a18155402877305c73479501c22f1243d20b90931ca1e77d61cb4260338461541710ef3fd0314304277ff0280003c13c26f603300000700d, 0x1a30e003503c0427263cb72718e0280330380280001f203804005205c41731d23004d0a504f6375a109b0380001f201c22f04d0a504f6375a109b05200031110d04f0007ac25804d0007ac28903800001e7ac1f903300000700d00c0090b3076, 0x9c0671f219d0261a30e003518e18102758305a03c37a0427263cb72702807d24607a32e0336c96c37d670b13407c2d233e5a602500005e32f03300000700d00c0090b307600a01502500307007302d0160e20c710408302c09c0671f219d026, 0xd00900c0b300a01519d00307007302d0160c71040e20261810250270c40eb7d215a02c09c0671f20830ba48f16257201f0280000c47d215a19102460c54a48f02700000700d00c0090b307600a01502500307007302d0160e20c710408302c, 0xc713700900000700d00900c0b300300a01519d07007302d0160c71040257d215a02622f23014305c0270030000fe15b10160c12d02700000700d02500300900c0b300a01519d02d0700730160261810e21040c702702859660c175026000007, 0x7307400a06b5535540a400a00000d0d00d50da54f54d0a400a00000d0030da1170d000900a00c19d02c07385b56159e18100900000700d1170d00150014d116318100c00c0000047cf00c00000700d0030090da7d91044d102c07356100a000, 0xf18800a00000700d18900312a03e03b0112e01264d600900000d0030d01170da00901207b00a1310780e00ca00e0220f500300000500700d00300901207b0180d00d511700a0150370905ee0cb06b57f00a00000300901207b0d00d50da02c, 0x73400a00000700d0050031740a613101103b0700f14f00090120f50180a013054c06b6370a403e12e4f511c1192516361890e316771012a0c20fc02918504417900a3535e120304b18b1295466c90c402e1394687ae71586f0ac2d173400e000, 0x7137b80fa07963e5a501f01500000700d00500e0a000303b03e1310090120a61740110700f14f00f512e4f511c11925101813054c06b6370a416771018912a02918504417700a3535e120304b18b1295466c90eb02e1074687ae71586f0ac2d1, 0x1890090120a613100317401103b0700f14f00f512e4f50180a013054c06b6370a40e31f203e11c11925116712a17701522f23005805927d14304105c7d617f0803760771053d414f0507d20fe15a10112d60d60e2b801500003e03b0110eb107, 0x4f00f512e4f511c11925101813054c06b6370a416718912a00a0150160220eb0c40257d215a0ba48f4cc00a0000fa14f7131e314a42602500022f23014305c10615b0430fa63e07507102200003e03b0115bf1ae01f01600000d00500700a00e, 0xeb0c414801502602715a0f87d27690fa14f6c48053c514a7fd4262911eb7d63f84300150000c40eb0ba48f4cc0270000eb03e03b0110160791070fa71302600063e5a501f01500000d00500700e0a000303b03e1310090120a61740110700f1, 0x5927d14304102205c7d617f0803760770163d410505014f7d20fe15a10112d60d60e2b800900000500d0070031740a613101103b0700f14f01300a003e0090120f512e4f511c11900a01d1f400e18901854c06b6370a40e31f225116771012a, 0x5814317f41205937604123022f05c0770803d40504103337d627d2e30750723c32d932365300a00000700500d00317403e03b0110a01310a60700f14f013054c00901201812e0f506b4f563711c0a411925100e00a01d1f401522f230058, 0x1550b0f10f902c00e00e00000704123022f05c1430770590803d405037617f7d627d05800312a03e03b0117d20fe15a10112d60d60e2b83a600a2e001550b0f10f902c00e00a00016100e11b01500000700301103b03e2e012a0167d917800e, 0x590803d42841824170150002307d614327d00303e03b01100a00e0120fa14f07571376907129d20f62b5e10162510c017511b11c5a600a00000700d00312a03e03b0112e000e06e0f150b16111b4d60167d900e00000700301103b03e2e012a, 0x301103b03e2e000913625202a01d55f02200000408d01d00014315b05817f41205937604123022f05c0770803d40504103337d627d2e310603e03b0117100fa14f1840436c40757130713c57140156222b83a663a01500022f05c230143077, 0x1103b03e00a0152e014317f2307d627d0580092b839703515304503362713625255101d01d00000419903500000700312a03b01177d1f20be0fc0085fb03203300000427f02d00000700301103b03e2e012a06e0f902c08417818102800000d, 0x22f05c1430770590803d405005817f4127d627d6c480501d3c50354694684490920563d33d518c01d00000500d00750b23022f27d05c84e14304108104c80a4d75106d91fb03500000300a01502214317f05803e01101d62201d0008056c4003, 0x4d75116da01e01d00001e23401e00000d00705914337604123022f05c0770803d40504107d627d0584684490300553d53d318c03000000d00700317401103b00a01502811e0f103e0225e915300955117d4f013012a2e050b16157f033041230, 0x6222b80307fc3a880a6d86d22fa01d00000500d00700312a01103b03e00a0152e00280f150b11b0225e91614d618102d17411e15300955117d4f013057f05914337604123022f05c0770803d405041005817f41211301d3233c462203004c069, 0x152e001d7d94d616102c50b0f100a00000700d00500301103b03e00a0152e014315b05937604123022f05c0770803d405041005817f41227d84e7d600912a1740225e91530280f111e55157f50b17d16111b4f04d613018102d01d85d689323, 0x1218414f4ee12e7d20fe0f515a1015a912d19a5e107f00a0000f906e0c813002101d0000811637100157157131ab3e53eb04751c3d31521643ce0150001637d620f13914f0607670fe04a4300723d016501500000d00700312a03e03b01100a, 0x3e2e000a0eb1851077130fa01212e0291f412a03a55006e02c01d07456117777d1f208801500000700d00900312a03e03b01122f23005927d14304105c08011307784e3d405000a1f402918501555002c01d4d65615fa2e010577d1f20be032, 0x319b01212e01871000912a17403e03b01119f1617c600804855f00b1671f80446100680db00b00000f00b00b00001500301103b03e2e000a0eb1851077157133c40190fa01212e02912a06e0f907417907959663801f01500000d00301103b, 0x2e000a0eb1851077157133c40190fa02900917401d0791304f017d0e455178064b07f63d01e00000500d00700b00319b01212e01871001103b11e0f100917455f54c17d0be06b4f00f501a1671f80e30440a40686370db09b61001d00000500d, 0xf31934ee0e10f509d5234dc19001500000500700d00301103b03e2e000a0eb1851077157133c40fa01212e0180f80291f400912a17401501e02719316718a0e104901a09d5ef55f4dc02101500001326302100000700d00301103b11e0f103e, 0x31850291f400a0c40eb00912a17403b0111617c602c00b0080f119b55055f54c4ee0121397b80f512e0f818f0ba13a52200b00000500700d00318500a0eb12700912a17403e03b0112e01070127150f871312e0fa3c40151617c602c00b0f1, 0x18512a01500b4d61397b817403b0110f111e01e01d1304f05300e401d00000500700d00312a01500b4d616300a0c41851397157133c40fa01212e0180f80291f400917403b01102719316718a0e104901a09d5ef55f4dc02101e00000700d015, 0x2659662b01f0150000030f900b01600e06e00a0c403e03b0111397b87130fa0795a362b01f01500000700d00a0c400312a03e03b01102918501500b4d61631397b801271312e0fa01d06e0f907417907959663801f00b00000d00700a0c4003, 0x2717915a0f80847d214814f5e91e33c53200bb71432101500001502c06e00b00a00312a03e03b0112e071001212e07417702708415a0f81482d67d25e914f3203c57142d732142901d00000700d02c0f906e00b00a00312a03e03b00e0154d6, 0xf150b11b59e73d0fc11e17412e0e30c04f502200000411501e00000d01500900312a01177d1f20be00855f01d00000700b00312a06e0f902c01d1780157d902801500000702c0f906e00312a01d17801500b00a0c403e03b01171001212e074, 0x3a43a36d438f38a6e202900038e3893c13bc6e202900000d00700312a01103b03e2e04d61817d900b0150f150b01e73d0fc00e00a0c40eb7d215a0ba48f52219102454902800000700d00900301101500b03b03e2e012a4d618102a55f17d7d9, 0x1e18e05a02c68b6987033c239d3a30091744d74dc6d002d07e38e38f6ec02d00001383702d00000700500b00301103b0150f14ef00a0eb12a2f11930ba6c76d95223a339d7031906d03c438f6e602c00018e03c0427263cb3bc3c1029727689, 0x1e00000d00700301103b0150f100b12a03e2e000e4d650b7d918101e02218e02805a03c0290427263cb72702c69868b7033c202d08238a6e600e00000700d02202803c0427263cb72702900301103b03e2e000b00e12a4d61817d90150f150b, 0x190fa71001103b01511e0f10e30220f50b64f006b31c0e464b01900000500301103b03e00a07912e0185990491755e102200000500d00e7130fa0f800301212e01801500a0c400917403e03b01116718a0490a501a55155f0a40215e154948f, 0x6b4f00f501a6371671f809b02761007962e06301900000500d00e7138110fa0f801201d01500a00900303e03b0110190e309d0e11930790220c00b662b06b12957f01900000d00700900300e01212e1744dc01e06812a0f800a027715713811, 0x12e01871001d01103b01511e0f100b00a0eb00917403e2090a473d55157f10717d06b4f00f508901a63711c09b59e5a025101e00000500d00700300e01212e01801d01103b01511e0f100a00912a17403e0f87130fa0fe1010190a455157f17d, 0x1900e71001d00b00a0030111480392d62d70234a60924293fa0b90230007d204915a02800000700d00e01200900301101501d01e0e312e17401a55f05703b11e4f50e455100a06b07f02202700063e5f319102200000500d00701900300e012, 0x6c455f02104b20302712a11e4f50e400811b13071000b0c40eb01b03e02964b1070e60547d67ae14a32142670b7a02b802f3cf5d43fa16c3d874b01b00000700d00300e01212e01103b0150f100b0091740fc73d02a4ef0e355f0f501a029000, 0xe312e17401a55f03b11e4f50e400811b55101800b00a0eb20304b1294dc0210280fa0536c48051735235990ba1a40ce0235a301b01b00000d00700501900e00a01201800312e01d01e0e302814f3c500917401101503b01a5511294dc0fa173, 0x1e0e312e17401a55f05703b11e4f50e401b02202712a00811b13055101971000b0eb0c486802964b1070e631c3190167d64dc02154948f15a7d20fa14f17332170b2e342031e31a71801600000500700d02700312a00901101501d00e01201e, 0x11b5ae2cb2d206800e00000700d01d00e01201e0e301900312e71001103b01511e00a0c400912a17403e01a4f555f0e400801b0161482d62cb4dc0215e154913348f32015a7d20fa1733212d742901600000700d01d00a00e012009003011015, 0xf301900000700d00301103b03e12a00b0150f100e16150b2e07107c600800a0c40eb14855e0257b81390fe5e907232006d01600000700d01d00301103b01511e0f100b00a00912a17400e71001212e01e0160f50c018a0b64f006b0e454c008, 0x301103b03e17412a00900a0eb00b0150f100e19f1617c650b0084ee2e055f0120180f55a111c0165a01077130fa01902602413a00300000500700b00e1617c619f0165a000312a01103b0150f14ee03e50b2e00120f512e01800a127665523, 0x1810d200b00000900400800282f00a00000d00700303b0b300400400000319c00600000300700d0020080011040e20c700a0044d203a12600100000400600400000483400a00000200801100c00900000380f00800000300200200000500700d, 0xf6a201a00000801000a0110010070f58314ef01900001501006b01600000301001000000900400d00200654c01500000349f0120000090020040f101100000e15700e00000314400e00000b03e00c00000100200600300700a00d0084d1, 0x1f02100000300200100a01801600400901000873401b12422f3da19106c54850044548f0565e45ef22b01e0000030160190fe1010ce7d215905c1240c322f01c7957732e317182840342663e16c06a40901d00001308601b000010005018018, 0x510341750e34370d910202300000400200900a00102148f5480222034eb02100000800900225218155502200000900800d00a0070030060020211267d918155f0d213603e60c02100000700600200d00800900400a0014d155e03e2525e14eb, 0x1d431401e62e63e02148f0511754370e303f0d901b0000030180160120190100fe1010ce7d215905c73401b22f0937733d27931240c301c7953da7d61de01d4273340ec06605d4204113fd72f3ce25e21a1d515412021641c01e62e63e02148f, 0x1d00000300701100a00101205c3da0b712401c7957d60fe10101a0ce02370f01b4263cf1eb16c43021713f01d50b0a701b00001801601200301901073470f09f0fe01a7d215901b1240c322f01c7957d68461541711200363fd0314304277a1, 0x1ea1d616c3fd01d2170ec41504602001e41201e00001200300e00d00501505c22f0931ea3da73443383a01a70e15970d0fe1d737a09f62548104c80a04e6cd01e01e00001327601e00001200600d0154300fb15f0d327909f4123d556346904e, 0x1200400200901601977305c3d20c322f01c7957d601b15c83c16076970d43370e1de01e84615417113e0ef3fd03143042750b4201b92f21fb5484091912c863e01b00000301b16043383c70d05c22f0933da0b779312401c7957d64263cf1eb, 0xce4271600616253340ec43313d4204113fd72f70e0d11ea1ba13e1de5f056f50b1751911fb15e63e5a42af01b00000400e01000301601205c7957d615a1a47d276929d0ce16006162563b43313d17b0c070e63e1de01e00000300701100a001, 0x1500000800282f54859801f01f00000310670b7d611233e10115c0fe02000070b7d618c3fd01e42684608114301e0000771eb1430c401e00000e00300900400200701100a00101201601977305c79501c22f0c33d209301b15a1a416d01e7d2, 0x4fd27a3fd0fe3e515c83c1600cf37a70d1d656200f00000f6a400f0000030207d601e43076702101512215c76901500001500400900600200d0080100180160ba0207d670b2e31204260770fd42054818b2e802201f7d915555e02b2ee1296e8, 0x13d33a70e3956c86ce3b76e776276401500000301200d0067d601e4307671544260416ba00f15a16d7d237a83c1604331d670e01d4170174fd27a3fd3e55620cf00f00001200300d00601e4301540416ba4267d676701506512d41701710100f, 0x2e301c0c60773d405041017f05841243383a01a70e15970d7680fe2f229d15806162562e03d1933956cd6d43ae34c6e876276401700001901801600500301200e01b00f0eb05970b7d615a1a47d276937a83b29d07183c16006115862e805433, 0x1a00000f0b901700000f23001500000300900c7d601b70b10600f2e301c0eb0df0c605805904117f3760773d40500150171607d20fe15b15910101a12d60e60d39700f00000301901801601200500e01501b00f0eb0591060df3760417d670b, 0x18701c00000800316d01b0000081a401400000f01500c0040020090141510081915e154848f00800000f01901801601a15162e0ba00800800000100a0060140214eb17500800000800900600200d25218155e00600001701a01401400000f31d, 0x11e00200000b17400b00000b01012e02400002300e13d00e00002100306102300002100e0036250220000207d202100000815a02000001715f01f00001401e01301300001308701300001773401e00000600700101100a4ef01d00001b00f012, 0xa0064eb00100001401c01600401900900d01b0150122031aa63e4092c400f00000f30300d00001e01505f00900001d00800901301701f02200702300d00e01502400b01900200c0101911904a54dc02e0a01314f559f11c004000009002004, 0x1500301201600b00701100209833a3e56c86ce6b83b751200100002037a01600001e0151fe01200000380500300002100383c00300000e01200a39500a00000a00370e00a00000a00343300a00002100316000a0000095aa00600000f001004, 0x100201500e02e00100000202201300800d01700f48b00200000200400c00f00159600100000201011c00200000100f00401901859900200000101a00600501400900a]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10
private def subTree_s : CTree := (.leaf 12 12 4095 63 4482 96 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
