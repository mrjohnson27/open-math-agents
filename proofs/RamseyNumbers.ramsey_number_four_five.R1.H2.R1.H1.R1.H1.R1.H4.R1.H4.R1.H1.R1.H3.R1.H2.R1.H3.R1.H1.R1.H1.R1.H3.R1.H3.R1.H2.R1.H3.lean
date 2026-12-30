import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def cube_s : List (Nat × Bool) := [(57, true), (29, false), (30, true), (71, true), (43, true), (85, true), (113, true), (99, false), (100, true), (127, true), (34, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 486176) = true := by decide
private def sub_pt_0 : List Nat := [0x7604b0006e04b0005e04b0003e04b, 0x7a14b0007614b0006e14b0005e14b, 0x7a24b0007624b0005e24b0003e24b, 0x23063000130630000b06300007063, 0x19063000450630001506300043063, 0x4c0630001c0630005106300031063, 0x1002718b000580630003806300064063, 0x1801b38b1000f38b1c00f28b1c06518b, 0x55471000494710003547101805338b, 0x3d8710005567100049671000396710, 0x39a710005587100049871000418710, 0x49c710003dc7100055a7100049a710, 0x560710004a07100049e7100055c710, 0x49481000566710005e4710005a4710, 0x556810004968100041681000554810, 0x49a8100039a8100055881000498810, 0x49e8100055c8100049c8100055a810, 0x5a481000560810004a08100055e810, 0x59491000354910005aa81000566810, 0x598910004189100059691000416910, 0x5a09100059e9100059c9100059a910, 0x49aa10005aa91000566910005a4910, 0x55ea100049ea100059aa100055aa10, 0x55cb100049cb10005aaa10005a4a10, 0x5a0b1000560b10004a0b100059cb10, 0x55ec100049ec10005aab10005a4b10, 0x5a0c1000560c10004a0c100059ec10, 0x55cd100049cd10005aac10005a4c10, 0x5aad10005a4d10004a0d100059cd10, 0x5aae10005a4e100059ee100049ee10, 0x5ab410005ab010005a5010005aaf10, 0x4d6618004566180059461800454618, 0x598618004d86180045861800596618, 0x45c6180059a618004da6180045a618, 0x4e0618004606180045e6180059c618, 0x55481800454818005e861800526618, 0x4588180055681800456818005d4818, 0x55a8180045a818005d881800558818, 0x45e8180055c8180045c818005da818, 0x56081800460818005de8180055e818, 0x5a8818005e6818005e4818005e0818, 0x5d49180059491800454918005e8818, 0x458918005d69180059691800456918, 0x59a9180045a918005d891800598918, 0x5dc9180059c9180045c918005da918, 0x460918005de9180059e9180045e918, 0x5a8918005e6918005e0918005a0918, 0x59aa180055aa180045aa18005e8918, 0x59ea180055ea180045ea18005daa18, 0x45cb18005aaa18005e6a1800566a18, 0x460b180059cb180055cb18004dcb18, 0x566b18005e0b18005a0b1800560b18, 0x4dec180045ec18005aab18005e6b18, 0x4e0c1800460c18005dec180055ec18, 0x566c18005e0c18005a0c1800560c18, 0x4dcd180045cd18005aac18005e6c18, 0x5a0d1800460d18005dcd180059cd18, 0x5aad18005e6d1800566d18005e0d18, 0x5dee180059ee18004dee180045ee18, 0x566f18005aae18005e6e1800566e18, 0x5e701800567018005aaf18005e6f18, 0x354520005e931800569318005ab018, 0x4165200051452000454520003d4520, 0x458520004185200051652000456520, 0x45c5200051a5200045a52000518520, 0x5a852000520520004605200045e520, 0x5d6720005d472000354720005e8520, 0x5dc720005da720005d872000418720, 0x566720005e4720005e0720005de720, 0x5d49200059492000454920005e6720, 0x598920004589200059692000456920, 0x5da9200059a9200045a920005d8920, 0x45e920005dc9200059c9200045c920, 0x5e0920005a092000460920005de920, 0x5e8920005a89200056892000526920, 0x5daa200059aa200051aa200045aa20, 0x5a8a20005dea200059ea200045ea20, 0x460b200051cb200045cb20005e8a20, 0x45ec20005e8b20005a8b20005a0b20, 0x520c2000460c200059ec200051ec20, 0x5e8c20005a8c20005e0c20005a0c20, 0x460d20005dcd200059cd200045cd20, 0x59ee200045ee20005e8d20005a8d20, 0x569320005a9020005e8e20005a8e20, 0x4d46280049462800454628005ab420, 0x458628004d66280049662800456628, 0x45c6280049a6280045a62800498628, 0x4606280049e6280045e6280049c628, 0x526628005a4628004e0628004a0628, 0x49482800454828005aa628005a8628, 0x516828004968280045682800514828, 0x45a828005188280049882800458828, 0x45e8280049c8280045c8280049a828, 0x520828004a0828004608280049e828, 0x49aa280045aa28005a882800568828, 0x49ea280045ea280051aa28004daa28, 0x460b28004dcb280045cb280051ea28, 0x45ec2800526b2800520b28004a0b28, 0x460c280051ec28004dec280049ec28, 0x526c2800520c28004e0c28004a0c28, 0x526d2800460d280049cd280045cd28, 0x3d47300052702800526e280045ee28, 0x498730004d67300049673000494730, 0x49c730004da7300049a730004d8730, 0x4a0730004de7300049e730004dc730, 0x5e673000566730005e4730004e0730, 0x45ea30004daa300049aa300045aa30, 0x45cb30005a8a30005a4a300059ea30, 0x5a4b30004e0b3000460b30004dcb30, 0x59ec30004dec300045ec3000526b30, 0x5a4c30004e0c30004a0c3000460c30, 0x4dcd300049cd300045cd3000526c30, 0x4e0d30004a0d3000460d300059cd30, 0x5a4e300059ee300045ee30005a4d30, 0x5ab43000569330005a503000526e30, 0x49ea38005daa380055aa380049aa38, 0x566a38005e4a38005dea380055ea38, 0x5dcb380055cb38004dcb380049cb38, 0x5e0b3800560b38004e0b38004a0b38, 0x49ec38005e6b3800566b38005e4b38, 0x4a0c38005dec380055ec38004dec38, 0x5e4c38005e0c3800560c38004e0c38, 0x4dcd380049cd38005e6c3800566c38, 0x4e0d38004a0d38005dcd380055cd38, 0x566d38005e4d38005e0d3800560d38, 0x5e4e38004dee380049ee38005e6d38, 0x566f38005e4f38005e6e3800566e38, 0x5e703800567038005e5038005e6f38, 0x51aa400049aa400045aa40005e9338, 0x5e4a400049ea400045ea400055aa40, 0x51cb400045cb40005e8a4000568a40, 0x520b40004a0b4000460b400055cb40, 0x5e8b4000568b40005e4b4000560b40, 0x460c400051ec400049ec400045ec40, 0x568c40005e4c4000560c4000520c40, 0x51cd400049cd400045cd40005e8c40, 0x520d40004a0d4000460d400055cd40, 0x45ee40005e8d4000568d40005e4d40, 0x5e8e4000568e40005e4e400049ee40, 0x569040005e504000568f40005e4f40, 0x59aa480045aa48005e934000569340, 0x5dea480059ea480045ea48005daa48, 0x5a0b4800460b480059cb480045cb48, 0x5dec480059ec480045ec48005e0b48, 0x45cd48005e0c48005a0c4800460c48, 0x5e0d4800460d48005dcd480059cd48, 0x5e9348005dee480059ee480045ee48, 0x5e6d5000566d50005e4d50005a4d50, 0x5aad50005e8d50005a8d5000568d50, 0x5e6f5000566f50005e4f50005a4f50, 0x5aaf50005e8f50005a8f5000568f50, 0x5a4e58005ab450005e935000569350, 0x5e6e5800566e5800526e58005e4e58, 0x5aae58005e8e58005a8e5800568e58, 0x56705800527058005e5058005a5058, 0x5e9058005a905800569058005e7058, 0x5ab458005e935800569358005ab058, 0x566f6000526f60005e4f60005a4f60, 0x5e8f60005a8f6000568f60005e6f60, 0x527060005e5060005a5060005aaf60, 0x5a906000569060005e706000567060, 0x5e936000569360005ab060005e9060, 0x526e68005e4e68005a4e68005ab460, 0x5a8e6800568e68005e6e6800566e68, 0x5e5068005a5068005aae68005e8e68, 0x569068005e70680056706800527068, 0x569368005ab068005e9068005a9068, 0x5e4f70005a4f70005ab468005e9368, 0x568f70005e6f7000566f7000526f70, 0x569370005aaf70005e8f70005a8f70, 0x5e937800569378005ab470005e9370, 0x5ab480005e938000569380005ab478, 0xb9462010b9062010a10620109906201, 0xbd622010b9882010a18820109988201, 0xa1ca3010b4c83010ac8830109c88301, 0x9a0c4010920c4010ac8a3010b1ca301, 0xa49040109c9040109c8c4010b20c401, 0xa24e5010bd504010b4d04010ac90401, 0xbd525010ac925010b24e5010aa4e501, 0xa4906010ba506010aa5060109250601, 0xbd906010bd506010b4d06010ac90601, 0xb4d26010ac926010a49260109c92601, 0xaa507010a2507010bd926010bd52601, 0xac928010bda27010b4e27010b250701, 0x8288311072883110628831105a88311, 0x6b0831107ac831106ac8311062c8311, 0x5a8a3110838831107b4831107308311, 0x62ca3110828a3110728a3110628a311, 0x730a31106b0a31107aca31106aca311, 0x73143110a2d4311062d43110838a311, 0x6b163110a4143110a3943110a314311, 0xa3583110a3d63110a3563110a316311, 0xa41e3110a41c3110a3da3110a398311, 0x828c4110728c4110628c41105a8c411, 0x730c41106b0c41106acc411062cc411, 0x731441109ad4411062d441107b4c411, 0x9c1441109b944110839441109b14411, 0x9bd641109b5641107b5641109b16411, 0x62d451109bda41109b9841109b58411, 0x9b14511073145110bad451109ad4511, 0xbb9451109b94511083945110bb14511, 0x9b1651106b165110bc1451109c14511, 0xbb5651109b5651107b565110bb16511, 0xbbda5110bb985110bb5851109bd6511, 0xa2d4611062d46110bc1e5110bc1c511, 0xbb146110a314611073146110bad4611, 0xbc146110a4146110bb9461108394611, 0xbb586110bb566110bb1661106b16611, 0xbc1e6110bc1c6110a3da6110bb98611, 0x931441907314419092d4419062d4419, 0x6b16419094144190939441908394419, 0x93584190935641907b5641909316419, 0x628e51905a8e5190941c41909398419, 0x6ace519062ce5190828e5190728e519, 0x7b4e5190730e51906b0e51907ace519, 0x7314519062d4519083ce5190838e519, 0x62d471907b5651906b1651908394519, 0x83947190a314719073147190a2d4719, 0xa31671906b167190a4147190a394719, 0xa3587190a3d67190a35671907b56719, 0xa41e7190a41c7190a3da7190a398719, 0x8290621072906210629062105a90621, 0x6b1062107ad062106ad0621062d0621, 0x62d4621083d06210839062107310621, 0xab946210ab14621073146210aad4621, 0x7b566210ab1662106b166210ac14621, 0xab986210ab586210abd66210ab56621, 0x62d48210ac1e6210ac1c6210abda621, 0x839482109b148210731482109ad4821, 0x9b1682106b1682109c1482109b94821, 0x9b5882109bd682109b5682107b56821, 0x9c1e82109c1c82109bda82109b98821, 0x8292729072927290629272905a92729, 0x731272907ad272906ad2729062d2729, 0xb2d4729062d4729083d272908392729, 0xb394729083947290b31472907314729, 0x7b567290b31672906b167290b414729, 0xb3987290b3587290b3d67290b356729, 0x62d49290b41e7290b41c7290b3da729, 0x9b14929073149290aad492909ad4929, 0xab9492909b94929083949290ab14929, 0x9b1692906b169290ac1492909c14929, 0xab5692909b5692907b569290ab16929, 0xab5892909b589290abd692909bd6929, 0xac1e9290ac1c9290abda9290ab98929, 0x8292831072928310629283105a92831, 0x6b1283107ad283106ad2831062d2831, 0x62d4831083d28310839283107312831, 0xb314831073148310bad48310b2d4831, 0xbb948310b394831083948310bb14831, 0x7b568310bb1683106b168310bc14831, 0xbc1e8310bc1c8310bb988310b358831, 0x73149310aad49310a2d4931062d4931, 0xa394931083949310ab149310a314931, 0x6b169310ac149310a4149310ab94931, 0xab5693107b569310ab169310a316931, 0xab589310a3589310abd69310a3d6931, 0x5a928390ac1c9310ab989310a398931, 0x62d2839082928390729283906292839, 0x731283906b1283907ad283906ad2839, 0x73148390b2d4839062d483908392839, 0xb4148390b394839083948390b314839, 0xb35683907b568390b31683906b16839, 0xb3da8390b3988390b3588390b3d6839, 0xa2d4939062d49390b41e8390b41c839, 0xa4149390a3949390a31493907314939, 0xa35693907b569390a31693906b16939, 0xa3da9390a3989390a3589390a3d6939, 0x9ad4941062d49410a41e9390a41c939, 0x9b949410839494109b1494107314941, 0x7b5694109b1694106b1694109c14941, 0x9b9894109b5894109bd694109b56941, 0x4108209c1e94109c1c94109bda941, 0x61082000590820005108200049082, 0x5b882000538820004b88200069082, 0x648820005c082000540820004c082, 0x4a102000421020006e0820006d882, 0x6a102000621020005a10200052102, 0x4c1020005b902000539020004b902, 0x6d902000649020005c10200054102, 0x532020004b202000432020006e102, 0x4ba020006b202000632020005b202, 0x6ba0200063a020005ba0200053a02, 0x64a020005c202000542020004c202, 0x53b020004bb020006e2020006da02, 0x543020004c3020006bb020005bb02, 0x6e3020006db0200064b020005c302, 0x64b820005c382000543820004c382, 0x4990a0004190a0006e3820006db82, 0x6990a0006190a0005990a0005190a, 0x6490a0005c10a0005410a0004c10a, 0x4a98a0004298a0006e10a0006d90a, 0x6a98a0006298a0005a98a0005298a, 0x6498a0005c18a0005418a0004c18a, 0x5428a0004c28a0006e18a0006d98a, 0x6e28a0006da8a00064a8a0005c28a, 0x64b8a0005c38a0005438a0004c38a, 0x539920004b9920006e38a0006db8a, 0x5c192000541920004c1920005b992, 0x53a120006e1920006d99200064992, 0x542120004c2120006ba120005ba12, 0x6e2120006da1200064a120005c212, 0x64b920005c392000543920004c392, 0x4c29a00053a9a0006e3920006db92, 0x6da9a00064a9a0005c29a0005429a, 0x5c39a0005439a0004c39a0006e29a, 0x4c3220006e39a0006db9a00064b9a, 0x6e3220006db220005c32200054322, 0x64ba20005c3a2000543a20004c3a2, 0x53b2a0004bb2a0006e3a20006dba2, 0x5c32a0005432a0004c32a00063b2a, 0x4c3aa0006e32a0006db2a00064b2a, 0x6dbaa00064baa0005c3aa000543aa, 0x5c3b2000543b20004c3b20006e3aa, 0x9a40006e3b20006dbb200064bb2, 0x9fc000009e4000009cc000009b4, 0xa5c00000a4400000a2c00000a1c, 0x101400000ffc00000ff400000a6c, 0x103c000010340000102c00001024, 0x105c000010540000104c00001044, 0x10940000108c0000108400001074, 0x10bc000010b4000010ac000010a4, 0x110c00001104000010e4000010d4, 0x112c000011240000111c00001114, 0x11540000114c0000113c00001134, 0xee000001cd000011640000115c, 0x2ad0000015d0000023d000000f5, 0x3fd000003250000031e0000038d, 0x115]
private def sub_c_0_0 : List Nat := [0x9dd3b0004eca3546e76cec00147a8c4ec9d80003e036564ad95bab311d48c002b8a421f03e0005bcb7d00a010000d68f2de5bc0001b518570ae0002dfa3f4641b0360000d68f2df5be00290d1fa320d41a800a3747449522, 0x56e44c8aac30928c55aab15884ac962c159eb64519a7568b2484966578af45e4ed0013b28fd199e93b0004eca4145e79cec0013b28ed1c9e53b0004eca3147a78cec0013b28ed1c9e13b0004eca3546e77cec0013b290517, 0x5800dc24adc0aeb7677048254b167780006a8056eaca590b6cbd4ee0014856fab85bc0d81aa010944ad609a856e454962c659eb64249a7562b2451966568af4848bc578b0400519a4347d6fab85bc0d900835094155669a6, 0x17844c8aabd5853c0e588d5b2b5d58ab917a0de7aab459258c10ad40420015c2c056a12678000a3eb7d6f1a6350b0961000a334841b2dfa3eae02aac19deadcd32d5252b015a8495820028fadf5bcae01ad21a3244c8aab5, 0x5bf47c10adb0aab71702ce06e120d3ab522a4515bac734c8c96b2d23982f000519a42ae16f0365bf47c2a8215b8b381b9a756a4555bd2334c4a56a8210014669087ca3eb7c1aab85bd3b01b51da34154254ed582ad959523, 0xae08410800a3348500ab85bc0d96fd1f0422f05eac906eb6d1884a0aa4515aad222a7315bad634c45000035a434668f8365beb795c2ce094b742aad734cadc8aab55801248a000402b216d97917a00100ab8a434656f036, 0x594b60b2856000ae2908572285e40007ca3eb7d6f035a32ae290ab6a46234899155bb3b961048094b0d622325a6b3ce59cc498b6094800a42ae01b2de5be1f02b914350adc8a8211782f564837562ad95908d11a0015c521, 0xa43465008365bf47ca8aca5ba420242bc58a44d5bab358e698470a55a01580051906d47d6f835a42ae290129a2e5e56e84a9deadcd30485a2afd66cee5945e9681cc0acb600f01e000b7a90ab806aad560037092b702b856, 0x2f4290002de06d47d6f835a32ae2909a856e44d5f8485ba1542b8215aeb58e588e0000d96fd1f06b4655c5214024a677ab7566698bcadd0901280f0565783dc472d014a29163abb2a0078005215701582b8bc0ac0001a929, 0x1ec084962ca5ba2916d0480953d55f2c52cc4a96704900147c1b2df570b7a7612911c6a15b915226ac55c8379ea290100200014855c201a3b4682badc59212824ac358c4ad642db04008000035402b296e9635b44b1642db, 0x5bcb7c1ad21a324a4d42b722a44c102dd9dc120962c359e28c240001ec0d95a12a000124948a52123d8000a406cadc5280003cb796f9a81480000f0490920016f036a3eb7d00835a32ae290cec2526a15b9130402395e2c8, 0x5861295e81c144b500e0002f24a4249082f4000b19652ccb18bc8002574855c04a2cc00052ade5be454b2800256541189630004b100adb2a000024021258000518481784ac00048a42ae02b8a30004a80f0480900028f836, 0x13da2523200073095893126000511a6396ae8e600014b47d6f913396000bc9292a26980017a0382880051f4020d96fadea320d690ab8a3946d650570aa450108bc17ab24d3ad7350adc8a837562b204690956844d6da31, 0x5bcafcea2c0000af851ac957e0009612b17aaf8000203983155e00003c08010000a169755d80090d43127d109094455b0009ecaca4025f56a001592b35640027b44c4652964025f4e693159800464931392b20013da25a4c, 0x57ab3c0051ba402a567000a4424e7b2cd89824c002b556cb296680058eaee7b4a48969d16500056cb1d5b00057742d5e2c0a1943960ac24e4b1563800588805b2ac50004a8100f75880016f2bf3bcb080002039834160800, 0x39834869000a16b562b4458a8b596c000a1c98d6b000a174356a8000fe201692d30008c966d0b5a40001001e1002000051ba381fc3f80059c2a855ca65a20016812a1562ac002be1463d9662d0000b3c240aa154000bd035, 0x9de0016f2bf3e93b80027489834a764ed0001f1622f79d800290ab80cd1300052157017a25800398b3c63b65000b562b2d65c00022ac464c4b70002d93f52dd6d0005beb78fd1fa000b795f9f95b20001012a1a2344002cf, 0x114002704e19c4aae70000a2f4808f11e00080496430860000952d016f3cc0012a1ad3c800201588dc9b90002525e49d4f1000b7cf19e300124642a7c9e00005292928851000521a3219432800a3eb7cf41e8000080e60e6, 0x1f1622fb5f600290ab80f61ec002cf3983d47a80050b38a682b09e80025bccf50b388002dc28925265a7c9e078d314f16e5192794f350a9be184d023ca81a64e059d4883f88a138f6cf1800a374744e09c00146e8e08a, 0x916980329e351d3d2322629e13b248c9f0feaad2e4f53cea5e6e8ce6d5434ccb353c60001b0a466acd40051f11c664cc80003c23847000a3eb7ce9d0d000b1100b6a6d4001678ce19c0016f9e73ce00267cd01ea1ed7dcf5, 0x1760028dd1c11622c0051ba3a27c4f80059e1205c8b900148432064000b78eb1d600054095a2e45c00068a739eb4628f000402b11b7518000b7d6f1df9ea0022a4455c0d952fc4b9db21a774ef51aa716e2cd91a7a22e4b5, 0x2c62ee1c4380007309589012000285c568cb18e2a281a4a000952d01682d00012a0403b877000a2f48052ad02f21208e11d2372f88e800254b40570ae00147d6f9f83f00028bd202494900016317710e918005a0080950bb, 0x2c6e75ce8002525e4a694d0013e634cc8482002902413a80015fade39808162201a16974ea0c56ce314004c89ed320004f89ef320004c6516a2a65cc700131a63cc853931800365120af240438a4d49c0051ba4029a93000, 0x6a94b000528a54f9a95800a533e0b452a00058ce59655874a40008e9f054e9400057c28e7c2cb9f000024519a421567c00011c720e400003cb78d29a5000598522d49ee000b18bb8851080015043a8740051d43086000165, 0x14855c074a5e0027c19232400269cd53f13e66446aa5ad99604685529064025fa5c001b2abc9014b4000ae23b34e6a9f81dc2d26a525a4f31e7ccc80251a00b25d580314ea47e482a20a6b9d43087608c429ee694e452b, 0x51732e6529b49b19a9a8005beb78f55340002ba69cd53f14b1add2e98d31d459929a932e652a9a5f4c1b8af3a6315e99254a6715a960002a04ad0e5330000d4b341fa64002908480a14c4002c4402dc5b880059e73074530, 0xa045f29cd0d33217d9031c66a55cab80003c55cab800a74c819000057eb795c037a740028c85f0be0015c2bf0494e4004f82f85f0000352cd05e9c00025654104d370001f162300a6c0026acd3a171963545c9913e6634c7, 0x482aa4a6b9d5d34ee98c484c099a44c8b584b0562957000ae09583ea7600290d190ee1dc005359a7354fc4d48d715e332a99914c67ccfb98c06c0d4fe51740265ccaa02a7a97d30a6cbcd421928c8bd12ed3788b1729c264, 0x2c8750c21547c7527b9c87186e4db3dfa7c0028e1b636c0028e1b9372000d353d718e30002bf5bc078d3d3d0014811f23e0014750aa15000ae15f82ba780003e2c45f4be80053523b356699570ef31e7ccc8a5b2012eac0, 0x7bd3dc44809000b3c448890014e8b2b1a634002961e8a694d4574d39aa7e0aba5f896d969f4d45529069fcc6580a2e2e4cb49a55c002c4402da69f800a687a25c8ae23b3566987798ebe17d4f9a634f15494d990025ce815, 0xa34630c60009f3320abaa98d297d2ec802ae0022a39d4ba539209570002949494e29c0028d51d2da2240011d9a7354fc52c3d14d25cd352ae3b85a4d48a81de63a5d9f29066414d02ce758d1d44314ee98c11884024d2a1d, 0x2a05bcb78000122b88ecd59a67a29a4b9a6a224abcc603606a63a8b318750c423e9a932e652a953d4be982548af19a98a9b5274d9ea2848c89752cc459b6992964947a800269cd55414b0002be146f51ea000a34620c4000, 0x9745b4003d40122b88ecd59a74fa63cf9a5d320770128d0224629575114f8003d40122ba69cd53f1351548ee6e34b94416f98c0529928ba7d32e652c04a911633264526a124a2a04f936e9f000a3b46db308f8294f800049, 0x15ca25b8a1c000731678de15c00269cd53f02b804bd4a7d15a355252db321548ee9f2dc663a89a640240012b2da5b40051940347c1ad215700d96f2dfa3b468252dd0ae450d42b722a44c10adb462b0c2a8bd596870b696e, 0xa7d34cfc4b02df4ce58d40a5cd6e6319251732e655304a8d6a2bc66a82a129c464a6f2c0002bf39d5040037196150258000a374744a54000134e6a9f88ad1aa92cc85523ba7ccc74394c9ea5336e34f80012b398255ea000, 0x2832c000179282504002cf1b4368000202543746e8009ab351548099a65114415798c05145ccb994952332848c89769bb9396245aa1000a2f4808b11600058c5dc36962000b2963726e4c000a55a048c918009ab350772a9, 0x231208918005a02948c118000120bc917a860010092c84d0980025f26b20aa100014a4a49a93500145c9f93f00146c6b8d70014f804cd39aa7e26a2a91dd2c208532247509b8c551ba97d2ed378cd1ae588da22d499a4b93, 0x9900480b52d246226a0218a5c3b85a468750975600c52bb1f9aa53380d4acdc81200028e9ec0680c0027c08e2ba5740053e9a7356584c79f332296816024024fc41016848e970dd1ae55ca213f69350920aa98d0b0213543, 0x74879df821d88c99d334a03ce000523f07e00016824b4960002424a4940028bd1a20c4180054323120a97000246576031b97bcdf9e8cb000145e901267a20015f0a37a248c002df14a4388700001334e6a9f8a7d2c263cf9, 0x8fd1a4abaa929c226a02189a91a03bac06354f2580b468f4b8f395d6c14aa94416052929ec3d1170bac04800a374805c0b800058045af54940028d51c2c0580005343d12e50c21529c439c61b936d4adbf1067a2f7d2524b, 0x88b172642649f331a63a8b8cd4e265cca928a6d49d0d53ca82294dc4b32466da6f012000091e8a694d66acd30133227ccc698ea2e6a4cb994aa52a4558c915e33284012000091e8a694d65c90e01334e6a9f80280540b52d, 0x3ce001621cc59e2d0ab8005714843e2891bc1b97c8b40000526a46b55297d208290007e27ccfb98c06c0d4c79fca2e6a500910aa4775014c89868144da16975602bca7e048004d39aa7e0091e8a694d404a5f4bb4de2a480, 0x89699a4715791a9ca482574b130a5025596000235a669314393946b00125a48a6054b24e358009ab34d30a6791f2592ad2c520a4662bf0000b028628b51522257a672af2b9279e71a33d562a4b0012124c511a2034a264ec, 0x4eb4b262c6b000fc133a6691094235ca053ea9660c6b000961504c08d60024b4914c0985532a5940fc0004d39aa04a6446a8d2aa63450c8fc0a696c4b496fc24444952294235a5496125a48a6054ca965024b00112644250, 0x9a7354048129911a814a5f4bb200048009ab34c094c88d40a634aa98d092e4146b516a2a444af4c299e2328995c93e5829f54b2701480098b30d2c4b000134e6a81299092e414695531a2350298d6a4148caf91098641c8f, 0x4e5518002644c3256a2800496aa0fc4884c89864ac4551b2ba5853e50edc6a20000407306e53e000b795f9e996000145a4d91099130c6b98aa8d5049b8d60012d25593926d51aa298927546a749311ac000203983b525800, 0x33a6f4ac33474454ea48002541f1625202588056fd1f2cb4e8e58a214abdc60d488948e61210c3bac3da7930a900029012c4022956fd1f2cb4e8e58a2a2f31a7b239848430eeb0f69e4b6a400092b2594ed470012564b50e, 0x17658d442878c093a634bd2a62b2a491b6a01401503d97107d4720b43d0f60f8001ec2901b51ca34ca59f158a920028fadf9f02385d8a357c125442878c074ea4bf12a6ef5e09902a60016f01ea394683e4f811ca2143cbd, 0xa3623a8fd1da3931987930698d3c418ac128669ecbfc4166f9be8940008056f92ca3e2382452114a4a5442878c074e1224ea8e66a5e953a9307c2814a9712454727792054c0051ba4145ce58a20914868fd29a325981ad1d, 0x82e31c4a0000f8b10e62cf0904a96fd1f2588068e8bb2c746a905179f14a451abe5ef1554428797b20234c4a18e29e300c149c74e63427488486a423984854c7e96a1290d08011b2d0f044a0002cb4e8529cb14407810520, 0x2b0d6dad1911280028fadf402b1095020a33484e9c468c8da4634455002502ec7a8aea104a0000404a968201a3eb7c9651ba402ecb1d1aa3a5981aacf399319209d315109d220c688a30623094a913d847a398685a905953, 0x546a8a4f8c69409692acc118c001302741a51304a0c60007315f92a5888068cd215be23a8f8a406cb780f020a3946aa3cc65503b4fc8944a697a48c8588a9dd43a889212f5468e751c7d6564d6970db8369dd334cf8ce883, 0x5aaa8d502548af1994da939b93688da7c50936c0a0008ab2152ca6b9b646c004458a898c768005114d06eb7118c000fc0149011f6342a84969052fad5902b5a228c65114d06eb710280012fad55ad1aea228e4a7516a3490, 0xa72bdc0025d580af29f9f90014855c0780f00000a4d29a2aa40a0003f005285a5d580af0a9cd41deaaa9f814000b3ce60ef1de0015424ba7e54c001f80293227c81298d31d45cd49973295424b53ca34630ed90899287494, 0xa42ae01b2de5be1296e8572286a15b9150422f564837562b2046909569326658e706e0027c81782e0000a4d61deaa96c9f99a41e120c5598ca2a64a8d5eed95b4a6390ca1d44c5f6dc00222c5050e9a243369000b64a9afa, 0xa3634c69800a6e97cfcc86924965b91e23a28706f44a8bea1e35800588805b844a0004ad679cc2cc0d44a8de82a378002bf3a2744002bf3c4788002634d11420f8005beb78fa9f5000a714ecca5620009583706e00100835, 0x9614f9b8c6b000b640a4d65553483c0ef3f2db92fc809913e60bcfb98c06c0d4fe5154026483799740558a8d3eb07e434928d6a9c69c934c140a22544894c06a436e0014668f82aa900003e2c4602c040028751317ea2000, 0x244000d353d706e0c0015041482800517a344008000006c3d997b2f0000d8523416820001554849d2b27f00057eae28fd190560aa2f02a0000796f19d33a00222ad95543be0fb6990d2c29f3716d200146a929313ec00287, 0x70648aa554b3a6d56050a7a96000242cf14e29c002dfa3f42e3ec813a674c000890120526b0781df3203ecf95dc06c2618c86af08ea54b0014842404c0980028dd1c0fa1f4005282a51fea5000a35470a91520005e424122, 0x57eb785203611d47cefc8d04e7799f44d3355300051f5bcb7cee9df89a77c00521a321b436800a3eb7cf99f30000256c8149ac3bd5536ea16b556b44518d1ae573698b04d6594d20f06767f3412ba72197cf711240105392, 0x8b142e3e9d349c6ba564f741505044d4007ad6da095daa00028cd2907a0f40008e35c6b8004584a711e85a8a3e693a49c878bc96836c91683532a69c88393dea754f0014a512d4e0000d4b341c838000a812b427534002b8, 0x152c04ad902935877aaa6dd42d6aad688a31a35cae6d31609ac474d12ca69078a9f31a7ccc8aa0e0c8e9007ec8d6023d0aa35400051aa3856aa880057c28de83d000028e9ec048080016823546a0029e8a37ecfd8004ae, 0x6d31609ac6b0f00540b47d3a66d8dc85d6cc29ea99d447d550d74f74150510aa187be054003077ee48aaa000783094b4d28244ddea9800092540b4969000af851bc178200290d190ba1740051aa38562a900004007841883, 0x9ef5380a800106676a935b6b46480b0000120526b0ef554b65b750b5aab5a22c6b18d2ca694aea9754041d526b6056644f998ca28f999206ed680a8000120526b2aa9a43bd6cd4b6dd42d6aad688a31a59550aa420dad95d, 0x8b0da4000149acaaa42445a1697527a418ab192652508b119d4295d0000240a4d65553483c0ef5b2dba85ad55ad114634b28b11ae23a689f72b80aa418ab319451f349c0de4c49390f17958a7b0db246a6816683530e441c, 0xa3e7acf580011d47cd01a0000054048149acaaa690781de7e6344c89f331a65d508a954c001f918d1aea5d500011612746389a982284b24bf53ea5800a167e4fc8008ab191404b20000526b2aaa1697520c5599732544250, 0xd8523436860000f1bb376000048149acaaa6915d6d2056344c89f331a65c63992a5e33a4e89a98243ab106e1e2a99a03d752cf53700007a86e9ea000b796fa01588a20f53703d4002a5b41aa952c005215701baaa000, 0x2e05c663170000078de9bd000054048149acaaa690781de575b4c688c7322594f998c0de65cc9562a5e33a4e89a982284934bea7d2d37037705cf988333b5480b1ea894d68d0287500649a1c5e9b6cbc353700014643506a, 0x2cd07aa9800992ac66349390ea7d3d8699b65c439342001464390720001f1a1171001484348690013e04715b2b6000959702e00028ca01a3e0d690ab806cb796fd1da341296e8572286a15b9152260856da315861545eacb, 0x288e5b486900013927391b558001652c6e55ca8003e75203683daa6fbaa7555000291f73ee00131a65cc952f19d270375627ccf508333b548dc9b602d129ad1a05006f4b815b324d0d97b424c11103683daa6d0800035, 0xa4c8d5f6d4c153461f6800a3b4828d89215303454800aaf21df6a6007b111f68002ccfb5f6800a621b4a1bdc691502ab80011c6fcdf8006835562226090f4c6aa45ea6ee54913dda4f55aa034890a50eaa8002525e4a1943, 0x8d09780480002adc1f6c54a174312eac057943960ac24e4b152e8006e0054048149acaaa690781deda6344639ed322594f982f3180d81a06f32e64ab13e6a5cf546749c4d5a1555340720dfc6b9ef5590554e90ae5491438, 0x4bf202644f998c975b74d39aaa280928b3f0aa4774578cd3286329b52694622a64928a8d504da9b89648dcdb50846c004d19a8a292e80001334e69015456000a812b45605400009029359554d202a975454c69f29066446c, 0x4145a67bb553906b853b0774648891000256835068003984ac4d89b0013e2949732e60028cd290841080011b5aaaee6b0145523b8fd4d38ad1aa35cc888b4d67c8124c9438f44c64e487145c5792894a42c914f8978002bb, 0x4bc46d6aabb012108b9a8a98d3e66446a9031f6401d302a26d6cad65244d52915d8d72193420d244dc1c8a5b4b4fb65048527646c002774b5279f68009233054fa569404edc880014a4a49d93b00058cb2b916e00002e935, 0x1dc7e9458123f231a6544553c9924a2a35409f248a6b4e536a872935ab1992a012000aa5544d57220008da2b9a897663241554a426abf04ce9992f4c153f4b25025d000a9952ca04bc00115abb2371a12ecc898d3e48d800, 0x4d13ee49cae53e96929a4e982050003910248ac04cc602e0de65cc9236a2cf9cd59ac26db72d951b42d6aad62ba31a358168b12192726841b17a43c1c0db5300b000a5287c8d80045646d2eb914831a62ac6498d321454d6, 0x4f605c0022b029352344c89f331e3180908404a2a01a82e06e6a89b68532e634c952f19d2701506ea74f99eaaa1134d0260a9721c0b0000248ac04b9102d3e520cc85771f64025f5ab1aa40ad61360516c95d9ac31a35c47, 0x2a26d2734202c05da0b2f3406fc449008d6df2ab54c24146054816000b40529202400000b0120291a2644f999731915cd498f18e64a978ce9381bc5453a7ccf500923605d304440db5201ed5302e00249c87aa955a42c91, 0x90cd5571b47a5512c6f01b000b3c6581b000804964240340000b2bb4560526a4c748204a49a9f54b2464e2914c32680b800029350090094565cc214688a918e7b4c89f305e6301b0340de65cc998e46d4e9f352f354f5467, 0x92f24945a57936a7e964c5236002910d21360146590c0002956f90c196000b296373026c00016576b1cae8294560526a4d502e982449e888c51263cf99911f807a4129a7e285c8449eaf1600092e610962ace0354b86901b, 0x53f304048004560526a01658e5766acc79f332007abb48253414d0b578b000484288c5118d0174c1224f406d07a06c8611b8993b2258392e6024000352cd054b98005704ac1c83900005a85ac790893caecd50293500922b, 0x1206c14800a35470ae01b000b7c5291202e0029e8a380e058001652c6e800a00001203c09000a40924078000240595d8096d20a5445341ba3140480002cb1d5d8149a80491595d90935663a4101299d3349a4bd24d45a9d, 0x99e448000091904300051b190320002e06ca97e25ced90ca7277ceea3d2367849f922aad2e4e3928a391728d5b93b28c0653ad22e2749649d19d3fa8552f39a6e8645f63d45c89f11748e9201202805883017052ea40a000, 0x2dc2265da960013e29496e2dc00120a499789740051ba402b12480059e12056a410001fc863352ba665aa9bf43e8ac0000930487c0051a304608000361ecc78df8002a54a23e95d0014868c87a0f4001584e22360014ba96, 0x146a8e9672ce0028d1843080028dd1c104208002be146f25cc0001474f5ff391000a598d3d9684da5b70000126c1b4800a386c0d80007190198f34200002490b1e00145e90121242000474f8a39468ac958976c680016d, 0x7302090f9848b2d5491bfe80f1a1ff000848e4e345409791a000311848e4c36d409731a00053a2cac458880082ec79a3c240000245941700146e900b21640028bd1a1f501c003c9120d85ff0002d2e81e4800a5459e3f3a0, 0x6c27d8004f83006000000932a6540051a32a6540051ba402d45a80006a59a1042000147cfb1f60000796f1a1342002908480a81500045488ab816687f219489672dc9db234a24dd19cbec3207a9cd1dd15d0d6cc975b7391, 0x6b8000d353d70eb800045488ab81b2a5f8973b6432545393be7751e3c723546adc59b3c248c9f928aad1725c51d38c0a2cea44430894dd19c46d7dbfe0f61e82a1a13ad33a734779b47da1040e2e02d40935c02c654c0160, 0x8f49bc8dc858d2000694869dd3bd4e28d51d2dcf54451a24495990c88eb714291b8cf1e8fb2627fc0c23724e84137d3e2569831a40025c4ab27e60a7c8400028cd1f0600c000365896be9ff000aa4d725cb870013e047159, 0x53000234c8c90f12160a5490d1a4002cd0ff4886948656d1162a45f1a2b692fa545b92b4f19449dc7da78a625c1191c3c6976f32cb815a8d20028e51aa2e5688137a2b4000bd03576eedc000d290ca354711253911e34a5f, 0xb1e2a1d63f4b6646c865b097d2a2dc927268a225c93ea61314f053a898a541c05c7cd8ccaa0daa600053a2cac658c800570afc1702e0004a45294a294000a812b44c8980025f91b21a323fe9c4a14182988cf1b927420, 0x5a0b40012b3982626980006a59a09cd20011b12dca09a20012d2ad8911493da5b93f2513925390b1b00045f88b151314558c89ad4247a8d400163c54840b7242a51840002499444f72454ea26295070171f36332a836c20, 0x90cb1d6c493935082355374a33449acd2a7350686c1c8b934cf406d4eac46609439a9356100008acb352eb9170e209cc4b995087cf412385c9126a80001291122000a40911220004024b21742e00112a9b02d9a80028cd1f, 0x2590b216000a408d91b000a7343485c5c6221b6100005be2948590b000b1e2a1d65b3236432988a50814f4d55b91aa48cf04f72814c00090ca796c53726b34a9cd41a1b17036b1128735a6acd50014c297d369ac0022948d, 0x1484308610000d85233a6740000d116a46d1c6db496d405c0b80025436c6d8009c53e69180014f49a404f900142d5e4e200045a971160009523548053d0800d23546d0b1edc0e9dc7ccd14c09aa0004751f34468800201, 0xa6a00294a1b436001678841080029086c0d80003e2c4606c0c004b599a9fa970008ab1914252c0013c248c9f4b33540029e4a8b1e2a2dc8d451248cf04f727e4a4e55568ba6ac728ce00d42c6429a05e9c999674cd430817, 0xaa0974420829ef2e50d9e88182a8002e95e9532a800001352ea6000a2f4688254b00033a2b2cd0fe432910aa8c94dd3a2b69e2c0c3206c602975c8b87108209cc4f797287d0d923866c788b523a6ad24a0d35000e4d87039, 0x13a0016fade40046c002594f927c670001a511d5b4543f4b66228aa8be97d6e4642362a8000ce1a511d5b4458a87596d2d91a2b3486486a589466aa6fa5c0c1818aa0d82a8000d288eb343f90ca442aa78a6fa6a51170387, 0x5ece81780034d4f5c538a001556799256e4c09bd99805eceaaa8000f8b11813020002956812524a001edc0ea6a6624eb350cb5540051f5be7ee9a8003a2dca7989d81d4b80049f9ca745b908a16a275eda000004ace609d, 0xb3ce60f213c00290ab80f21e400200a734baaa82f7146e0cc4f76e4278178002542784f000a728029755505ee28cc3729e627271a00000080950f19e60029a99893acd4329980014f451c02714002799256e4c09c5198, 0x4000028bd202326e00012a5a02a0540008f519c8d82f8103c88b1786ea660ae82f0005e81abb1330000bb1772f139cbc000092540bc1780013e2949772ee0028d51d2ec5d8000352cd06079000a8280017c9f0f22798102f, 0x9ac1b65acab51555c0048b9689806700091b35678d37901219669445c033817935400e41baa1d2bb3deaa88405e001a3d2ea98a59b0555000d1e0c52e000ec5a2b90a4506000009714ec40051726ce28000a80fadd5ea9b8, 0x6f34c57d587b55640051ba38216ac000a37480578af000b6234acda444303face5823454c2c78a8758fd1a15b32364325453d4be980179aa9885546605e33aab9e84bae46061bc12d3dc0b8002542584b00011c6f0de000, 0xa444303face5823454c2c78a8758fd1a15b32364325f9ab3c5310aa8cd56ca202f5c01041755c96b22d3002f0007a0de4199ee876ae0005704ac20841001218671e80db56a2553605d56c001e84bae46061bc12d3dead000, 0x5e0028bd1a204408001e8ab8d68b855c000b6166ac78a8b64d0c8d5b8510553875307ea5ccb591620818260aa13d298c647309890fc919e156d3dc9f9ca8b8db0127b6a600012380cc6aad8005c0e31d88aa000b6234acd, 0x12196c2cd59c1fe910a97b40baae99e9541b6ad2f3ab40004751f33c6780015baa331aae8005633254c00002eb1e2a1d6342b65608d191b2196c2cd59c1fc865228d20bd6e144154e1d4c06dab5570174ee5d0bce64902, 0x8760009484920240400170abaf6aad000a16b00178005b0b356707f21948a34ac75823462a48691ab64d09d602f56417a9853889928adc2882a9c3d5a23c911ce21d9ee6f0424b506154298b9824687c0b8002ca58dce39c, 0xa000004a1eac60028ea1e43c00043561ac4f6843000a374744bd6200039e77ccaac20001012a1ce39c0001e0402184300088ab624224f876f414b560000b615b11dabcf42af80058eaed4b10187711aa6d5e00058c5dc3b, 0x6ead1dd8d6600054a9447eaca00222ad890893d66a9663426c56bb137cba5c6031ac80015c2bf0620c4000092386f80051c37c470001a6a7ae2c568002f21402800057080494835a42158252dd042b20842bd2382b4282e8, 0x1972258a86dad80029d16562ac540051f5be774ee800570afc13d6b0015aaa621f68e45a043a17935a800360ad2f248b408ad4001a3bb168b4883fd686c0a598d379ad2001e4d65acf5a00056668ed15d8d670014883f90c, 0x3380014b31a6fae74d0d73000026b8d7200145ca2d710014c52ec455b121127ab605f3895dacd0a1592b5550ada0b2b7570ae0000b825d0a0d6ab79e89595c000519a52102b7800a1693e24cae4a15b80056bad95b4001dd, 0x762ba5c603070f2d5ad5747b40015f9d73ae0000f2de33e67c0048410d56ab05314bb1156c24fabead817ce2576b36b1d70ae4ba41803196b5ceb556badb5d179b5a0595c0001e8338cfaba00006c2919f33e00023a8f99c, 0x2d45a800517a343f6ba800a35470aa955000f6a634455b121127cca3e621aad560a62976afab605f3895dacdad5541ad1d7ad75b41857496b5c00048410d56ab05314bb1156c24fabead966d707b46f8cfc0d3af5aeb6b15, 0x350adc8aac6210af43991f160ba04680023d592b200015e2c6655700004a9680b116200222ad890893d5b2bb59b56aafd60a62f6a634ca4a07ceb82966355d9d356badb14a25b3337f595ed0002ab5d4b5379aec0028d51d, 0x49ef6ab82966350ed2ed31ac931a6508d240142b7ac63e7070468005b11155b484ad75b5632c600093d281208a42b6259ab666b180001e3566ac0012b11a234000365bcb7d5c20106b4669084a5ba0856408d5b68c42b914, 0x59aba2b506d3af2265a9d50a00028f9d53aa00222ad890893e634ca3e75912ed778775e0005407a92a6bb8005b11155b02f9c4aee422cdad5540ebd6bada0c18ad6e96b5d4f43286b4d50bed640014e9943280011156c484, 0x2b4df1ab684fd018916618e01d8d640010eded4455b121127d7011b5e08f02f59a7d6b25409732f4f457958c2b611ba535645abab8058c0012e8848773dc4b5790015402856405814000050876a596c44556c0be712bb, 0x111a2aa67ac8002bbd409732f62d1e846709963000a408cd198008ab1193288d000b6222ab605f3895dacd11a14036d319132e61dd40ad475ceacb50a000046c455b121127bdaae0b36bc11e4881412eac6ac92babc850, 0xa42b103e25f0bcbe6bd8005114d06e8c5af40015da5f8a15e0000dd7b52f634800106142a03d97b40006ed3e4932f4280005b0b3634d222181fd6701788b2115d82f56c93c693da0a0474a1c3b11ab186290eadd2deb2017]
private def sub_c_0_1 : List Nat := [0xb020023494323b5fe28365afb601b399d7222365acb73f15fc005341bad9ec0000402b11b3b6700050e712b6af431446cb733a7e2b24b50db5f6bf33e0735ae6957f0001f1622f9afc000a186daf95f40057b6cb5f0002b8, 0x996a6264d85b0c000fa8e78956140029ea6112ac20008d250ebc57f05f4e62857d8bb434ccd81b0719d414635b26865ab3a0615fc0045da1b604fc56496a236435824a9506ac9eab0600128a9e8ab26948d8200116224d64, 0x2b32e8ac00052cc6ac558b000b3ac4d8a0014883fbd9b120000bc6928647566d7f1a52195b391634675cc5752b5506c43c9120d52bf80086961c8b5880015d4b5370b0e000b18bb8690d000584ab361a2535a44c568ad000, 0x49b071da970b22000bd03576aed4002524a72625729cb20001abba559d63c0050b465621e4bc1b1b48ec700043e5aac6b6052d6340021f2ab631b011d2b2f66c680043f5d9b0159b18000ac31a50e5640051ca3423a7c158, 0xa1711e2b2321a562ec88caafe000e60ca19400223c563ae0c685a32b1d646c79eda692bac91eeb220016f9ee3dc0025745833b3f9a0b2f053648002bf3da7b40050b8a111e2b08d46563ac7d348c164242a656021b4154ab, 0x54b6462ac8e5116540029053d1566128850f2222b29d4b924228257b2a0003bc9892721d4fd91b26a2e4d2678ab2c9442878ad2b927c638a03ba25b655f5650004c191ea7530c9ab2600152a7b8ab6440014323a05e34d7f, 0x95ca2d47545920a8951cc2940a7eca0000ef6514559593d659504a04cf156324b250e9c22b4df560a126f4484af12db2c635f43baca00091e98650279546ab224c8898296148c639656580028a53f23d30d95b2a002cacc1, 0xb34002ca2bb8a097ecb9343f0a2945c989349853393b89a17587c6bb3111e7754dad7071b8203b3200294a034060006346b95d6600053a2cac3d878002525e49a1340003b877d25b2e000fc5941deaa8fc8c68d72ca31cfb, 0x8a097ecb9343f01dc6346b8c115a23d4db38a4acd2a09409849dc9589adc14705da1a48989d4b2440029d165626c4c0059a984aaecd0003f031a445984c2a4a47c9353f670002bb8a0a7d2d59ab360015dc5098294a4c593, 0xa8a000911f85771412fd97b28aaacca8a51726249d9853896a48d99000aee2825fb2e7e2ca2aa8d631a30122b376724f2539232153bd990014962b2a98d7650005945771412f922552aaa92922000026ca599b3727a49abb, 0x96518e86510580b16b5cec89712142288b2724e4f5964eea8248cdf53ca6a57593001516cca9fb2b6464c593b260028dd1d134268001f98a112db2afab34002cc9f81deaa8fccb28c73eecc28b51d516482a35452826129f, 0xb3311944287a8b64df82905232625729c2440014528b93124e43cae53964648d9300048accc4650f5162b2883f01de5959a1dd18ec9a8a5172625724fa8a00004922b3311a32287a8b15a520773f16686409a1dc2ca93d11, 0xa8b64eab4467e12464b4649649dd30c8e5096466ebf0000b1d4829e8c92ca432998c698e3d0ee8ad12db2afab26000912c70ef24e43a9fb2323e60a61934a462ac64964a2143a848c72363d0ee4c715a25b655f551400122, 0x4c29ce31c9c4da9ed2d2ad915275364de9b896d3f47ca8a000913f0514a2e49c87934a7ec8a614e7271f8000a8afc143c5588c99d4825e982a7d504a07e0002a29220ef64df82888ab11933a5e982a7d504a07e00003b922, 0x190b0939595b2c000049227e1514fc29f91e9865346c98364e4d48853ca41445341ba31a4c8c8585655395930008056236cb2a0014f9227e151647a618d9304fc253523126290c64bf65ec980058ea2945c9390f2694fa64, 0x85f0bc00288a68376cad990004a4bc949292002c9c93244fc2a29f8940a8228c51001146cb2524a714a28800982ab12dcc089239cfa9eab2c0025348851165a60c854b69ca294514bf144000099103769a28853ca42cc499, 0x599f0b4f0000245691cab0c3074b8a238000511cb69e3a400009b321b6cd4b03c12f5b78d31d2c0469800a363a474800588805b7b6f00147cf01e0000026caa4185f0a91cd9a0014811ca390008049642a8540010092c, 0x4c29cc68cf58c723e41c969449b55025253ca40a4ce59bf122404975329f836cc84d939e7d4de9fb40280d028f34dd2cd991a6a1ca1cbd23820cced52378d5e7b955aea5a9a7cae44ede8d48d3001470d49a900054113a27, 0x8f93353f3f0000a4a97d308acbfa8c25fa6ef86a0cd27e00028cd29076f840007c588bf97f00096b2b14934f000a79484ae8c933529a528f912149a7e958488002d588f43c8e0000121de639f8244b1df8545b2724e28a64, 0x58efc126c519013daa2a92a6115a5ad18a6e1b4f999ea82d0269083aa45a9abd930000d85234068000126c8695c9b287a4e5ab1f12ca939bd335535450014868c8738a200248c9669efc24326ca1eb552fa599853792b2a6, 0x1a648a48d9389017526c9645d11e43254b260013650f5aa97db2cb258b3b152aa67c3379171d183a8b8000352cd0760e8001a766543a802452453dd93964aa9534b59be9fa6726c53721ac98001a766543a802452465ed11, 0x9583bc3c1f360635c71b6bb260028d8e31c600004c9390e9ee48a268c6a0143c6d4a32c9554b54eb2726da7eb352023e4f6a1ab14485269a406905a39a4f4980051d41682c0005d6cab16765417c3072cd00050f44540599, 0x993192668ad4bf4dd29d513852023e4f63529f83d33c9594e4f9cd276a5a8e100006c2919e33c001470e11c2000a1e8891cb332f563c6350034e36d9392721d3dc91a4d21a5726c53aa46754c98c93352fa538f89f83d4b5, 0x92cfc1f0ac59a42411700050f4448e280b32b1c69c8695c9b2751c2245246a2c480ba9351749638400069d9950ea009149190c9b288a7ba8b2c9552a696b33a6fa7ea8a000914917e1516a280092721ca1a7b922a754894a, 0x24511a4299e9614faca92200034e8891c4be9462448695c9b129a918f92d13f4ce99aa6649a7554f370cf000b32b1e318d38daa1d4051123964cce9c2a4c4892a292a5f4c2244b55fd46036d4145c7cccf3402440022411c, 0x24434d43cb0a7c3162819e4cf1552f934b2f1acfd1108db4942e8786266780053e50f2c0628d388d2152925f26921ccf1fa2211b69285d0f0c4ccf00014ab7c8811000165e58594438aa8cf00058e991398d19eb18ecca6d, 0x366c1d1a3901ef6c07800a5281d03800012aedc554b242c3d173702d2e8daa8a8a4c0015dc5090b245f6bed0000249a2bb8da17686b1371552c90b0f45cdc0b4ba36aa2a1f80005704ac1e22e0007e88846d626174e1000, 0xb4000b2963734e680051729652c000a528e51c000a2396d29a5000a374744788f000aee2813494817686a4e61f49a6156b5c603c5380f000aee2813494803db843437003c000094ab4342e9342d282903cf783a6b8d1307, 0x277535b81694153dc07c628fb1353508f9bcd293754b24251ca5aee7341302d202a8b31831551526c0dc6ceb9be22c5c1ad38efdc0780034d4f5c6b8d000238e2d51001464310620014e8b2b17a8a0028ea024040029085a, 0x4a12412ba589bce340000f33c48933c465106b6572919229dd52c9e38e00090a54525158d680093124e43a9c4f724490800012678914a41a6aee2825f26965e2b4470f0aa8e10c68c0fc27dcae4a6a3a48498546a8a723ed, 0x3f454ea38a73bb09c0d239b360010092c84f09c0000f33c48869a678ab1925946e5109c13750db272bacd463a1693d2a498b26000771fa9f74fe2b365b34001c6c633f564ec98001dca3a9fc906caa8e2b4de54564c0050b, 0x93c878000098c92ca3750d49d31aa39dd58ab386401a5f54fd1a8523f4440f70a99990b11221e4d4e7e2114f7a33aca78002525e4a794f00058cb2b9f73e000a8224448002908480a414800009a17159554b28dd18e86a4e, 0x152002908710e200024234b360028cd29088110002012590b6168005beb78fe9fd0009712acc2b260013bc9e4f69712ac87984936210001de1e1552fa73e0000799e24529069d9388ca20d6caeb3712db294f5232453baa5, 0x5d4000523e942c00294a1635a00004b6589603ce3c5551034e374b28c8678914a435b2ba21491534a74a54909309354ccc6a8e776c9cdf5467f679c636deb012bd2259c3226141d0350b57d53f08966c928713dc2a575562, 0x3b0774fcc951be7d5b922400146c6f8df000b7cec1d80014d60e9ad40e89e094f733b520d722d5d40001b0a46708b40052945a89c0049349aa74a539a92a89d121dd9ef074d71ad40e859751ba448000471ba374000523e5, 0xd87b3325d40015c12b08a114000481782f00051940347e90ab806cb796fd1da3415c8a1a856e454898bc042b6d18ac30aa2f5659742eb3845e0005bcafcfe1fc00002649a4d98d27a25cc29bd4d551cf38c6b01122ea, 0x9652b91259349a7ce4c48751c50c36c63580cca7bd4e8395acec30e3f350c59427448000369ae3788b5990008ab10a75365896a225946492727926a244ae7f2318ee3f4a3951d3f92b37ccc9dd0f50759e0bc08a58175224, 0x3ce3c555106790f0a98c02a40021e33c03ce3c555112f469c6e9651909144b6cae7e5a8a92775353826e99c8912a49892721e77a4f9dc9712a86d8c737acd2a333326d169dd106676a941c6b45c05480001312e2aa88, 0x93124c90a7b95d2454e9210000240799ea22488699c78ab2ca3728897a17454d1088f21a863654a918dcfc871dc7eacd4b52861b57d199a1a1491688333b548deae22b887aa18a90004b1fc21e00146a8e51b2b8221ad95c, 0x1e000910a989003d1245538e679990d38dd14285abc58129090c9153d2b8a7a4e07351ceeac59a548890800891156322848f89c0909c7922a694f4ae66400054c4801e6789126788c484e3a90922890002774f7278e3800, 0x52848675b8d4dcda84f8d71e55f81c92200147cf2121000aee85ac018a9045742696a8d53ac2e9827cc548002442a62800f5114d06e8c501e0009119ea222a62850ba1944007a248c8cc890a704dce365724f92095d2c4de, 0x8367140051d40c7840051da37466948a42cc2384bcc699410112b0b5a8714e280014a4c098000a3747044088000b78f099e000d3d3acc1984a78a7800577646bd50b578b0223455554a4454cb097b2d436a7598293a3127e, 0x4ae962502bbb2327c9128729e93a3129471b1b948c914dd14d3f4eb97a50e722bc580674cf12138a35db519e0000262459191114a532aa29aa465ab8c9221b53a88836153660b4767d144f9a4e2615ae3f2e89a54c0e29e1, 0x45879000009910a51c608836071974b4767c1d898063616790e19c3000238e19c30000d8523443c80015c0630c6002908760ec0028e1c638c00004a41107501c61b06f2f64dc1c500114007d7a91114869c484a126285c90, 0x97948c9133c0000480f8a5122530d38a142d602bc5775ea442509212612ba5893f28272591244a1ca1cbd29f145274628a71fa372940daaa8a6a9171b246a699e38a70ea91bc6a93de039672a4791a3b7711048800150, 0x3f4319800002543887100090caa55525e8db2d4368749ac93a49cc14ea8b0002b8a4273167ac40f92664d0741d0c003a000582b093959944a000912c701f14a24556910679032539231b12dca044800223464964a123d206, 0x968c0260a764eb281800003e6938f546d1c47e86330000097a68c55458000912c701f14a240d3a22471122881ba896435824591565a4d10dac003a224000a225a06d8aa37563a5390a9ca434d69269d6609f349c7aa368e2, 0x940d3c000ee3f4dc5a20004a6a462ab3800003e29122448a1d16225a1cb5580332b051564ca9160000128a53932cc80022450e48912c48aa94f80787458f14869b00552aaa31c6d502a09274ce9573053f2764eb37d80000, 0x9409d916000244aa5555256cb12d2f80f4bc34e5853e2ae31643c8e8da95126a90b272ae60ca04ec8900000f1a71222912258e89143cb0a7c8b180488670d3d54c6d49d2ae60a564eb280910006712d1a246d49d3052b275, 0x45918a36d0c580b1ebd51091123a24cbd4a0ce036a7e921262bda574b12805494f242a51c6ceb4dc35db50a900034d5522496a48954d256ca03d2f22c0db5ec6ec88892ce1274c14aa95a5022c00121e4725449aa42c9cc1, 0x5aaaec69cb401f18a36c6f3f41e16b46b18d11e4448e8932f59c28e0da9f9f6c90930c0551aa2940968a7a949d73786ba6e60689019a2c0014668f833066001622016e68900012201e34d54aaa4bd4952fb6588c89288cb5, 0xb2f1588e4630f12c9f81343848b00012201f298698a98aaaed2f934b2e8b2928783851ac6351188f1248e3f0152001161221531552fd975aa03cfd0c6b2922224ad649ca3a7dc90546a8a504c24aa8b0001221531552fd97, 0x26894df6d4d69ed29748a711e1f520883a80f5916000012e28a3b704153dcde55115ad3c0025f6cb1ba9fd0d60000054a8701ea2246c4991d220914a61a68b12fcb28dd18d272c74a071e484984ae960a7ca045800288d0b, 0xdab8a92cbd91b126444a68c51b63f25080f2424c2ed4ae962a94a09c853e28a94386e34a780015203d4448e286a1e88cbd91b1264412294c34d160ee3f4a38fcb008ac4703c4fb38f2424c2a3545280a7a4d8a71f63706d, 0x2440028690b8dac4c3b94f0012de4715724400054d7a96f2c29f0c51a60014428796e2a4000d301f298910a9510a1e4448e8932365e943458aa55514d4bca44cf525a9b5592fc4b6ca714a7a4e9829552b4a001e002474b5, 0xfb098ffa2c9d63c91da0e810f54cda420000796f19b3360028ea0e41c0029023b476000242424580010092c8507fc0053929e70c002de57e7fccf000040730798f3000aaa9280f1525352fc4b6ca48abd5808c6a08a7c67, 0x14828dba26a8298530000404a87a0f4000024914528912995552501e2a4a68ddaf51424046350533d570f333c70d21135a6ee544d20b9a466d0034968e5067593820cdd4cc1524840028b938270002bd480a69600480a8, 0x3305d8bbce715000004c808a0e5505cd240066d2f000013202284528912989ad379a2e544d20b9a466d0034968e5047f9526eb5d4dc1387ab3611aa364505fe1e3ca2e03fc0051a2fe5fc0051d4508a00011d14c6607f8ff, 0x8ce53c5400055434e318a929b2c29f2816cf33ca7a828b0488004508c69cc68cf54db66667cb75023fc002aaa4a03c5494d94c48a244524852de444b0a7c31640463386a0667aaf2363d07fb671202a2131ff4583c92f407, 0x45e0022ec774fe5dc004a48ac97e2336589719e6790ba1b1743683d90e9524354d4dc3fe3c56b0d4c3d7d8f31eb3a49113829e0029d165628488000352cd0687f80001eaa8698a929b494544631fe97e25b652452dd41580, 0xeece80d888360680ae2ee5c754844d2aa86f81eb20e4869098a000013159b2a5f6cf2dcbb999a1b12d3fcb59741dd9d01b110680e415c5dcb8e7bd521134aaa1a2f7ac90921a5e000b4121a4300058c5dc3948400294a2f, 0x48e91c000b5a48dcd738cf19e000950cf19e002632ce4763a5a78e316adcdba000402b11ba3730008049643269e000bc92f25e0028f9d03a00028c8670ce0016f9dc3b800004a5e9cd159b2a5f6cf2dcbb999a1b12e5acba, 0x6cad9ebf4464c5290a7a822ee97a733140da0f643a54520936434c6b275364f0ff4f2a86b5ca09cb3049d9dd4e0770339d061f50c97b7486881c67b4f17090d23afb874151112e719e0001a966844b9c0051d44488800520, 0x5542a42ed0d8e31612fb6588d5f8abd3b90e9514824db272793ca786292826254d1fe7764a8e73ea7a9ba00090d2493c314000a41464984bc001314464beb56872c15856552380015003d550d31525365bc56a683752fc4b, 0x5542a4a6be58b1220859cf7d3128738c1163262170e123ad1df480059e384708002543046080053aa424c3e9000b7ce79cf0002a007aaa1a62a5411778ee97d3fc6f71b2ad2928c930f940028a529269c680019f4fa5800f, 0x35cfc0005294108200000926897e4293b6e082a7bbe935c955c24c1342570e02032b05b5f53f0000078e01c00014f4d338470800226c774d4fa4000cf01eaa869b7489afa535477502abe32c784bedd00037419f4fa5800f, 0x6ca29e32c26502a19f4ce94ab36cff26a3ff2751e9d4a9b0d22d08f7e00016823d47a0028fadf3fc7f8000a990a4ee9f4b01a697c9a4718caa05f485d4aac3df854d7c3275f8000012fa49a25f90a4edf83704106c27bb84, 0x4ac97e38c28000936c2b651811c6254ee9893092b428000b3c600c00014c27744a84400152a5598306c0044d7d29a940c788ca97dfc00001eaa8548a819f2c29f2476e897a42ca41a65364c49390ea953ed859349c1f8367, 0x8e2c3d2b3e19cadc1052079ef074d71a20647ddc21b0392570e0b7b2e2625f65240a34bde917006400051abe7a4f4800521090144288009f0624c480003c724e48005bc7dcfb800a3347c19032001616114c449b0a261367, 0x4d4776738326ced94538c08e31961344a4ad394b8cd6a5e70433b023fe308ea45a1840028d8c21840015f9f138200138314989534b89ff47a7521a45a11e5c4002df3e45c4000094bc9360dc9e5433042eca429aaa92f934, 0x84d12a1a11d21e6e16734c3e20016f8a521e43c000c27e003d550a915033e5853e48edd12f24d85106e484a05429e660c584ac5c4003f001eaa8548a819f2c29f2476e897a428d32769c1fc24d95706e4f2785430a260c95, 0x50c9ba3bce93fce3492cab9852813a9250007f679b731743946608b13ed3e2512521ed389c1f2b2c494001f253eb9cf90003e489e7b9c86fc7c8005294527c80051b1983300012a1ca3940012a5a02e85d0006ce29c6008f, 0xb78f6125000080700e00002a007aaa15233e5853e48e979f80c224a9e24849eb0b221f2a4d836308000c27e003d550a915033e5853e48edd12f48594834ca69718faf964448eb0b552484d6542c52a69f14bf19637a81, 0x6cc29c621f20ec81c311ef6e689c88cc418800052adf2224440053a2cac6113800a3e7bcf78000f8b118220700091cf62e984c474f9000268c3c313e1624dc0831696445c4cb1ec000124cb1960014e992971000b3c620c4, 0xb0b0a249c879969560dd5450d352758e3ac53bd8a4c4a9a9b8fecf39b6dcced9ef8388a4002bf3b676c0005d48e97a4294d92127ac2aa54ab06e6d49b49b21e4d4cbaa89f54313b3bb3ae6a0e01c758a77c92a9a9ba0e125, 0x8373064aa5694137e7293b3baa6d4307b1eaac019314988beea68a71803fcf8c268945b8d6c5a23a43d8241d47cd30aa9a27b6b38190002f40d5d9b040002a007aaa15234c67cb0a7c30a67a818cf434622a14f091d2f485, 0x8c87ed35a6f420db6748b71e2e9e6e9752be95621c0268c498d91326fe57c000092db4ed8253630416838af463e220a940760e310000cf01eaa8614cf50319c548a89614f923a5e90b2906985da1a3113c2a145326126cab, 0xa42b796fd1fa4145e8e056094b7410adb4272492a05e4beb20842bd0ae450d42b72265440e2ba22aae484ab41ee31c5a4872745b02a8bd59269d6bacc03a8c561acb5ecbe41d84e50f28e4ecad3e839927c458a89cd3149f, 0x1f445e3ec362d0260002de06d47d6fa012534855c0350bc97c2b04a5ba0856410857a15c8a1a856e44ca881c5744555c9095683dc638b45b684e4925417ab24af83e056d90e736b83c26015800a360d95c0354024a43e519, 0x8c8a0d35a101300ec2749d3f6db45b8d61e30add3caf2eaa3a21ccf4900ac00519a3747e902de5be4a500836a42ae01ad1aa2e158252dd042b202b914350adc84ab417ab30899080384555cabd03ab6d18ac30aab2d762e1, 0x4024a56f520a3746690adfa3e158252dd042b6d09c924a8b20b610857a15c8a1a856e44ca881c57431c8aab9212ad07b8bd59807518ac359215565a5f0bc2d24393a0562546e4ad9787d07324f1591162a2734c4a364fc55, 0x29b1281dc8e0bc9e660c943e60ec0000f1a71f454c859492382aa7953f2524fc6f39f5352f9f10bc0025048e4f21540049890b2909d9dd1883fe9116aa9af8415c928df4bd455455e33188103b0005e41582b0000d95c035, 0x3d550a915033e5853e48f2601d8e1180256482a14f00c8614674bc5364705e85c475a39352176002f00091c9e64a05e3e73042f000090b3c580950002a007aaa15233e5853e48f24150a7893034c1944d8fa30a33a5e, 0xb442cf90ac0015ee37877514be26305aa6c38eb139a0bc261a48ac00145ca409800145c9685e00002407aaa1522a067cb0a7c91e4c4901a60ca26a5e90b2901dd301803858a54d0bc7747f96da76c12bd9828debd03b83b, 0x16e5c1b1b621886285a000176f2c620002c62ee1e8b7000080750b4000026aa47748f1363e94d5542b0440b21c34d82d0713d855db28a70fa2c056000a7a28dfc8b00011dd23c4d8fa535550ac6ca29c6008f8df4d9b8077, 0x1a60ca3e8cf18533d40c671522a25853e48e97a42ca49212601dd5450d35a75b14a9a2b2ba9b81683104a8c016f5eeb146f98ca281d8009a94da6305a0a21c45baf840429e1a0c400002642c909acc52a68c81c22d29b051, 0x1894d82d0715f0d945388f5ab442a6c34370dc0f910b188002c2c229951f642a4729aaa84a8c01c75ed6ac6fa201dea6af85d21308ec2e24ad9885b49270f44833702ced845a1961880005dbc516800289d1515800007aaa, 0x736398002df3a43700017927c3580051b17c2f8004ab9829d4640000131de5853e48f1363eaaaa2c536110aca24310640e0a6c168388c7afcbd89a1ec0c44e0910c4000024590886ca29c3e8b018e0023ba4789b1f64294d, 0x19f2c29f0a848e9781dd851a630a67a810651de26c7d8cf2165214daa8a1a758c492726a65aa54fa4ecee8c89a8382778be1c758a494c4af75353746f8381dd4f9253deba670b661ac42c6e3706e6786798e61c0000b2963, 0x8de4f8000492523f87f00006c3d99493a0014668f82604c0028f88e3344b4000091fe0f4b75366081c4c10f71f445c000361eccc47d0009f06147b800542a964f0f1000ae03586b0013a67fab09af361508ea00003d550a9, 0x90f19c9f28a8de97e25b656cebec8588b13e2e1a50881342c9ef0b200132a43c4d90b29255cc153f1bd2fc4b6ca971b3afb92531071d4d4ec45c9f13e0000262692d04c77e5245891c42eaa33e2b04e87f18261ecbe25877, 0x44a9464303b000025550a8a2c03c698a929a33e5853e48f2912f48518519e67a810651f626c779900eec28e090f088564caa253ea7e8ea1894ec358f11652782ab143bb5347f83200133e428b24dd24a8825c5aa2c800009, 0x5c50c2b88c40b27f4678e00014e8b2b1b19e0015c0590b2000bc94c1880002423f184002428b24a34396a8a800003d550a91a62a0194488a098a2348552124c1dcb0a7c9f45950e924b5528832000b05615951640025bc56, 0x5ba085640572286a15b9095682f5661132100708aab957a0756da31882e789201c0005e4a30ea000026245548aaaee404501509c939d0e8a4b549ab329a33583a493b0a3213ecc93e73524f8be15e37e1730123a3083b347, 0x9573053b5350394d838b0165e220ac34103800249ce312b562b101c0422f0aa99b08a070000352f4ed82280034d4f5c48210011466a0cf12b5882281c03a000bc81c0380028dd1f5bcb7c94a0106d4855c035a4145c2b04a, 0x4e71489ac994a76158a4e3a1cb56aa0ea296072634513e735067895182076172e223a070002b80b8074000098900ca5853e1c11555dc504e52493eb149c652e498eaa972027b38a4e7282294994a7616872d54b35500781d, 0x925266292d54fa96529935a6f24e5001c09531a55cc14ac9d82b44aa6c73c38b01110269a0b772b01f4a93540380029f0e117d1ad80b4a0601580024e515350708c1694128000098900ca5853e1c11555dc504e52493ec93, 0xa62b89a3b010b2312b887661ac2c678570760000f1b70ae0028891c4a321912c5895c94c2b0000651555dc509614f80e4851654396a84a8a4cc80e0001a33d6ca84a000024194b0a7c382245548aaaee4045001e9c939d0e, 0x763bc3c3010db2d29881c8aaaee284859569c939d5651521a9a0c69347b6c2c4a85d3245783b0000240e0328aaaee4045089003e5bc560774d06ea2590b21939c5226b346abc93934322c29f39931285f0af1bf5621711d, 0x92721dc55269dc969b81d719080e0e05c00111e42d4d0772ba7f24e9561b6470ff2775ad8785700117a2686d0552387f9dd07600004b410366c197bd92006e1bc81b0000ca2aabb01f1400e05690a0eeab0dd03800019448, 0x73215c0025f88f162c8485a9b1589a2bb0b80ee9885d90e15d490570000ca2a81c4bf4448e00f1ba20e2c4bd4935002e2524a72625729c17a00004cbd8b12912fc560f03be23934577216a681b076176868579f6a4989c98, 0x7a1b47f857001156c825f96917a55a4d49c7ae4c4ae8953bc2e0000651540e25f88f4448e00f8b164242d4d97b1587787817ac049a2bb0ae0f65a45e95617526d4f93124e5749a996a352d255276c4e70b701895c90aa03, 0x11552fc478ac75e4285ca9a0f65a45e956935271eb83932e255620b80022aa5f88f158ebc85a9a3fc36cb48bd2ae86a4d3d704a0e2030b80001945503897e2b0ef0f02f580d1123911c07c58b21216a685733adc4eb85c, 0x3643800001e38833c0002003c2304600001e15c194555760712fc561de3196cc6350519c3c0bd6034448e4a426894929c9892721e65a9c52aa9d2d0690db3125a45e9589e52b1a00bb26e6db43626188393b11895c98b069, 0x44a170000328aa0709a25f57603e88c562383bc3c4a417ac042bd3418cb6631a828ce171292530d326249c87996230679bb538a5553a5a0db4c581c0498917a5606c23c9e52b05d9d726e6db131c0188393b161415c0051c, 0x7c3071b80f1188000a82041e20028688882e3bc865956c95349d8a76e02c1041ae9ee37c000091102200045526897d5dc7d3be1a580c171de4305e8c7a4b655b593b24ad161791d19e000048df17a0003c0778de1a40050e, 0xec0000e0328aa9492fad50b92614ec870af24d3ea9c9889e64949aaa92929f4b0268aee86a559367746fc6b6020c43b876a4b2d0d0925188e10d74f7436828844120ec00294a122100024c29d93477649ca4576311d8a27, 0x19833c4c34c2120005294219e0003b4850651540e25f5aa1702bd3e9603be35b01aa94ee43a921892498a2a793c3100054d3ae3fc620000651540e25f5aa17252057a7d2c007a5290f5524c29d563268678768e23bc3c301, 0xa7d2c21152fa612413c2793ef391a78b50a6c088a0008d66854085ca7d442890aca294c14dc903d53a53c2793ee7064fce4212d0e6f96011692aa61955d6ba9e885375444c0052109014c29800276fa53805d49ac0c914c6, 0x90b1552fad50b92929f4b0268aee359a1227535370ff60676c7ace9116d0c8a49e0aa426980e52120005c25f5aa1712d1141ca7a8929159209e08a0000b8496482799887ce55d469849fceaa558c4454000e31cb32872800, 0x1f5529d86b90e4247090c2269688a4c14aaa7e379090009354546f228000f54875032142e53e9612782aa784f24ec89a9b9d337df485d49a48a630cf130d308980090b24a6254db0a7cc7fd463ba44c0055490e1ae9da81, 0xa215348ad0d22f5ad87d75762bc1881582da475ee9150003fdb221b14f3dc581ae22e00242d4d90e3869b05a9484323ec4d8ee31d3faf60c75ac8b9150000244d09a0003101945503897e92d168ca1d96a85c94815c9a2bb, 0x8ca176869170c75ac9136427029db80b04106ba7b924000c3ebabb15e0c40ac16d23af748b8000651540e25f5aa17252057a7c4258090c82e268440c48caa0692d1601f1c43b4859604d15dc879ac450708ac9574da8905a, 0x98d2ac5e9eaa6c0b856512a215349247d8ee31d3f9462c022ca41ba22e130110b06ad5281100022ecd831d4a5de45c0051f11c690a4000576d0c23bde27cf450514228c000b296372c508000a47de4f8002b825611c23800, 0x1e12f8c498c2f69b07192721d2d0c82120026a11406e2f4620000ec0ca2a81c4beb542e4a40af4fa5800f18919540909602455434e90453508a03717a0880010c82e2684425f8caa0692d168e32156a85ca7d2c09a2bb, 0x8d64549211449d24e43c9806f2693e9259df5889dc9261f53412c1c22a00242a5f5aa1725253e9604d2630afac445e6b0c0158b8a8911da210baa69259202dd3c279371311cd10f24800249c874b43208b8003d54d816115, 0x121e5253e9614c04a8c0ac42b04951223b442a68ff874094dc30f124000048921240028bd1da36d1c9b14568ae5c490920009692acc1248000110780651540e25fa4b4583485d01f1c43b4855aa1702bd3e9604d15d909, 0x7c23fdb816da774aa9b3541801d8000570651540e25f5aa4d15d85c9481d8110780d34963285da2c456aa53b0d721c8a12412443070913044002634858aa97d6a85c9492c09a2bb8d6248f51259215182a9133bb4887f892, 0x4a49677c1c9255344900090a15c1945503897c3c46550203c114580d34343bd3e960b549a2bb22e49038876aa8a1a6b4dd6289e137428985336a325694137d350920012162c50d0bb4fa5848e2769cd87c9e4f10a2a31dd, 0x1f16129c884be1a42e878a4b4fa581345764ed39b0f9492614e492a9b5adb80df1e31ae0e1251be0000e0328aa97c3485d0f1494078228b015e9f4b0268aee4289222893a49c8791132d3ed542769cc84cd461f26235d62]
private def sub_c_0_2 : List Nat := [0x1237c6f800a346446f80001e08a2c057a7d2c0194550384d12fabb0f01a69285d12494929c9390f2212d255aa837c2549c949260eed95a44b388642a8d647492ae283829c78c341240000e0328aa249294870af24d3e822, 0x65f531c2310a94475768a718ee88e98c70011552fc8722f551808ef1883100009201e08a2c057a7d2c01945503897d2925392721e65a7daa8c04440ef17ad04ac32f1be3c5ad02e05b3092aa9f8de424000361eccb878800, 0x98c31eaa53b91c4ed39ca421844c8bb0f5cc1748144d3bebc47f93618e00294cf82d64d8004854e74fa58115a2144856422a8c775f08ff22e002a6d6b1fe454004b005c1685630fa25442a6d6b1fe44c000886834d8ac05a, 0x628a4a97876038002472739484ee5f47d3be3fe9116a1c353489b042b0401f73456d21f48b93600069a9eb8122e000a821422600004a0b1c20001901c0af2c29f092212312428228aa97d6a93457603c778e1a4a45225516, 0xaf12e2407600003c0e0a91dea1e88832a16b1e862c03f2088e3d103af12c1cc919a55342b800a16aed5e39f0440001900f8aaaec0e25f268b542bcb0a7c0884910990a31063b01aa94ee4713b4e64d82ea4d248c3e4f115, 0x1e2a54909207b219440320772ca3747e9ec31285abc896e7c1d800038a1c078a990ea4a4328891c77e318ff4c65a870c4d6084218d4f77dc72062000a22aed2f91c076fb6a683b0012b126a8a8a62480000f0382a685822, 0x1531201d85d04521d26a888b143543a921240f64348e06529063c64964e7e318a75b309c8492492c068ee93600112243a4da9a9b9380ff3bb23d2aa5693d379511240000251c9090004d5f693b22ac3c63800038a1e43c48, 0x5252183c0ef97a0ca324b273f18db28a75b309d8f10928b53492434a805be952e97824749200092c068ee945000471398d19ea97db2ac526c0000e28891d12143d1101f1601dd0d26c471398d19ea97db2ac50760000781c, 0x2393d9f6d4d1ff500b7af460887c920000760714380f15321d4948651123a240781df4465ec580bb434111369484909abed18e4eea016f61ebd2b5a1f60831c0001c50f4462428891c03e2c50d26d2905485d04521d2683b, 0x24800131d4d38f244638006cabdc6200001e070548781dea1c19487890a4a4303b18e4925946e8fd3d86250b04512c1d800038a224700f1521e077a8797a77c625402debd18221f1880014448e890a1e88cbd57697e3e9df, 0x8bcfb436d4d248520000578fb3d8078320382a47787828a50d43c1f18e97c9245e0da51800143152a1e324b28fca127b4638f431223c5e18e1b492145000a1d444bd248ba6a63b165e5bd8d3416f2da492000106926a001b, 0x4f7246ab4509f697e31cb228c0002b80f0382a43c0ef50ea201914528d11e4325f52514249d564f7244a28000af1f67b00f064070548ef0f05154445850e51a319484bf142ab26c9233452ca5b4db378a3000286a1e8891c, 0x286a1e8885d4bec4c8e54c948fb5d8d4d6e0490b4d315dc5205394c74429c000493205300053a6465200014628a070a180f1521e077a888b0a1d318c79493ec924ae0da93a560c700015c0781c152a1d4403288f21949493, 0x8c72c89a857949141f685d4bf53589b837626b9b84f741415c0011caac9b248cd14b296d36cde0ae0000781c1521e077a87a22a222c03207615ca294618f18e590a78a0472ab26c9233452ca5b4db3781d8005111609ad0d, 0x6415e43c4852424aa405323898d2fc639640ec002886820a59794c20329092369a9a8b8b54916129dc539b893c31ca28530a60005dbcd28a0029d32d18e0002498b14e0001d99d01e0705487850f4454445806450ca28c7, 0x37ccbe6314c8a256c3b0760014e99587600015931cb28c615c0003b01e070548781dea1c1944790ca4928a9c90f19259498508b1e3d46318814c0000f0382a543876077218a329290e0ec0003b33a03c0e0a90f03bd43d11, 0xa3946c200736f9324428400014728ed1b10a25dbe15f000a2143cae8b03fc924fe2480002498f2a20025ed926085a90f8ff6b7500a30003be77526c9518e001439430da4929122e2d41d841b1a5e029c002875102b5a0829, 0xe619c138000f8b117f8730000806a040000730b2d3a2564a8522cfa7a6995fade571484b30352bf32474484920c526504062e09c3303c72e2656a087716c2cf486e83409c0051ba3b470204c610a25dbe0400014a68cd21, 0x1e070548781dea222c28706415e52450b21192594635b23127dcae294a754d498920249510a74ef238639462de4058d15115b5d89252241b5351707604eec5be82937c3ea6306a49aa2a3102700124013d45699144204c2, 0x93c0ec002d2b164300bad112742e23c56b1c3481881c04e75d825349707e0e11167790d1e48320011222ba6804e00007a68038000078320382a47785304f42d5dac7580af0fc82294875e258399a548aa6ac501e0002983b, 0x2ef18e86999342ce82b80088d12243a5490d12c0bad1126aa4fc564b071b41ed0d3324559a85300005c07ad112723a5c1f83b12d41ed488181000044890e9524357801eb641888d7fca2132cb895c7e148c6d9229353bd93, 0x8d20c81d8570612d6244874a9219b2d7821ca22c0455af814ca7a8219e9fe31cce34219c3b54c63d56c2b80014472da90760007306686700005c49ad1afeb488611d8d20c81dc48896d96bc3fe5f010087288b0014ca7a82, 0x4740b8935a31a6bf8325a562c860401a4e62c43c91216342000023a05c49ad18d35fc192d2b1643243c4801f5e12a3658960ec2bc8e5b52e2570403b118cf72ed964f2533a918690b2cd84000005c49ad1afeb488611d, 0xa692342000002e24d68c6923b5fd6910cb160c8204e205eadabd0d291d21e2400f0af2e0ec085b3621e043c9064001b03bc43e21c002d1127569e808500142d5b2c757693d2a0579309d02b800a174315e24f896950f3857, 0x176ef46680068f5a6a60c70010d08b52368edc1d88c400142e23c501a429c0011d02f445688938d20c963ac11a247159c8691a102c5a887315d4ad54112f200534077925744c8320014883fb751320012fb656ce25c004b0, 0x6fa5a0000092ce59c0051aa3a5c8b3800218b4c49ad18d2d80a314cb1715ebf53128c0017700f0c32027b0e89db3b22307f59c5309236028c0006e883a7d2f5c8a49248001334649649be3d0e8001531d8b605c0c686a000, 0xa16b02712bb06275c0d2654e95357d4d2072608000a75a44316983202e24d68c6956c311e4d37072242c68c722c3346a14605259cb43985db4c4b4c57216e7daa38c33a5d4004578c23a1444462d2000078e81d00014b31a, 0xa45535174ec3140008e9006c0ef10f975000f26b2bd514e0016910c5a60c80b8935a31a4539751a403ebc4508cd38817d7a18eb688b1821a6628fc0675612d5b518533d330338001a67e25acce30a628004578cc9f8c2800, 0x3e0000782faf462dd0cb891c760c7800a16ad9654e2316a5976887a6262c004e297b42d5b2ca2ea6296018ba62bb58d5767435ad7607f6f2cf86598b00142d5b18a594b02710876355d9ecba10ff5ad7618b000b2a712bb, 0x5a31a41910c18e45807cb891c7e0caa678da664cd1a20004b1f919a000b4c0b8935a31a41910c18e458ec56a034a598d13b6f2654000935a2b4c5390c8d2640a658bafd4c4c88005da21e9899000146824d1c9f00784701f, 0xb1b1586388d22ca21d0c6021614c000675a44316983202e24d68c694bf12c6391614f634c78cd03e6464383b344951445348ab11abf5800a653d411778c6936c99969592782ab6007a4ed8d3790760000bada8c72c969893, 0x4cf1b4cd19932a00095a0534e00033ad2218b4c19017126b46348d207742e2b0c45b20c4ebbc90a64d2123470ab5302618e348000c7c63344639b0bc21e63d05c4ea31c0005dbc3344001b03bf0a063c002e35dd5302a800, 0x364000511cb6a26c0000d488f219772f805259c5516833ad52a0bb7aa637c1ecc696a648d400002eb48339a488e97e25ad3126b463483221831c8b2b6188f26c68cd32207e43254ab2b6418b9f3daff9479ea91b2e0ca9f8, 0x4a8488910014f451bf332a00033ad2218b4c19017126b46349a490d11d5b2544bf12c1d8c418ef24d3916b1a3506699132a6a0181b0364bb4db83da91506a983b000bb5aa54836e0016983202e24d4b31a298de6234f1, 0x388c68ceaf422163a98c871ff2e12924d07aa225583b0000c56cb1338800046ce29f275ce081a382001442878acb6932c639647040047d901204d72089ee6c8004808fa174d400012023e409951221fa7b9a4000b3c3f07e, 0x5111a643040150acc86032aaa4d4e3cf15c0c69aa15aa827380000f8a114a394704c871c005230faf54338005a60c80b8935a31a56910c0ce0ee715236ca310d245679223c6903103875ce9c7f351204d93a13824d5c1a1f, 0xa6911e4348b6cb5f12fa54b000f6a0d5344d34e251e100003d331d20000ed60ac75664300bd11238b4c190935a31a52fd3790019ce715d1f759ce70002521247d8fb00024d68ad302f4441d91ca6eb1d2fc800ceb0468c8d, 0x12711a78ae02b4c681d8001214b433832000b4d6889302f44634832076b1d608d1238ace4348d080431441ce5b9156234633a4a0a383658969504bd7c18f56485d4122d19cf50a73f0442c158d37e6c03286d3c205c00288, 0x1a52192a5410774d0ce840b03161700d19e23340f94c334568ccd4889b14d3083b000b4d6690c126b446391614e3486a486b1a0ed4448d8b0344620cd34e644a65532b40f6459b04c20ec000361ecc84ad0001a521969ad1, 0xad679cdf9e700003d4414c91d162573602b5530b39e7a912b0d828b3d800243d326080f4efcac49a79c002cd218b4449ad314f63625c864a921cc8191b16336988d1af9235441ce000b34860c7216b4449ad322c29ec6c4b, 0x6ab4d0ced4c05259dc61682a6640dbc63018a00e73683fe3307a0b99d60ec002de3ca738002cd218b4449ad318e45853d8d89605c8583b01e739608cd32321d2a1ec88d5f2c0d343cea598d1156f26fc9d83b000d8182167, 0x10c0aafa3de0015c12b08610c004ad90e7da789ec000d80c82ed43f2b6439bf3c6195dbc8b2e00f6a99e7000b4c86445582350688175a2d99aa8292ce5a0c84ad90e78cf2800126b4569acd21831c8b0a789605c1db66, 0x8a8b0468adc90c35246a543ca42ea09e752cc6ac5b79aec6fcf65315d27c4e03ea08269d85bd53331f62e1f20bc1dc2fcc699332e2728d51698a7a4640760023746255316233a7f3e4000df1c09927000031a2d02a8f79f1, 0x1a4b06259f4af8234fbcb729ea08bba2ba1a7ec002a96887dc00288287238fa00014e21cf8800b164300bad35a2e45cc1e543e79c0019d2b2d6cf280088b151608d15b9234a21c000112d6690c5a6b44498c722c29c1dc45, 0x40a00049ad15a6b348603b23b62cf891638079c6900f58312c0b9e533b530b3a1f6cce96b5ae361e32cfa1fbaf8e55e49bfa1b175a557d07a810fd80006010a99204000b341d91d38079c860173ca87d68d8b33ae96b5b66, 0x896b34860175a6b444983b23b62ce01e7582348f89163f6f6502c8792650ebea0b8bb2ed2ace042a835ed9a381d5ad87d7519726915a35ab4f1c1d80003cb78d19a300058c5dc3e41a0002423741600166d8b5a6952cd885, 0xaf2ea2128ada980a48b1ab704808004e25769d2260d29d87ec0044b59ab4d688930771a622c54380975608d15b962e433917312352a082aeb2e65e4593781b67bb1143a45a589a73f70e9cbccb2400ec002020bce5cfd800, 0x5a224db31f121c8165748746a50ec0a0500015c17ac721805d69ad11268086391614ed56a60292ce87cb43a13206de464879595e926c8e8887750580005eb1c0bad35a224e34a5d909232c5c3b10b5dea011e4892e65e9e8, 0x381140f3ac14160016691db16b4d688938d27016382f56d2121d8d249f1204294358c814002cd5a6b4449c4b076b1c17ab60ae7ed0591db1621502c699190eca1ac607600166c4b076ad8fda0b23ab4c2bd8b10a0bc86017, 0x42637441d3e0a12f5ecd40426001b03472b2a588ebd9426002ba96a6ea5550900056c314f390e96f606b223591082c0002728711a2aa653ce0008ead390c215608d28a0314874aeb028d44280023a701059e71a47000011d, 0xed66a05380ad8428d228712042800076b348ed8b40a24d68ad32187c44291658ead862a4f41643a4255a16f2f5e39a743e8a51888500047518a3100079c8012346200109214aca8a40010963d05d0f9552d484d0a000, 0x3f201803000a16b015dabc58a01a4a1d94b09f0764ce93c1cd500799b80180012a1d83b0001d83f001a6720b3b23c907800a3e764ec800a5283d058009d33ad57a05000700ed8f2380000a812b460700000ef55475cfc8b7, 0x937306ba92d8a27010795b2b60001b0a467e83c000361eccb0e000096b2b1450ec00003e22d0b90893e4628990c50d5e2c05772929154d45cb167644b0722deb64524a12ba4d4944f924548464508a14e020599e839078f2, 0x111685c8449ea26430b7ad6af1602bb8c8a1102a224522492e2769849354546e124000790397406617618445200142205286a250ca221375d4dc3b187690698af0634e30df3697d4888001504328640056c9281b53b315, 0x91850e22d0b90893d44c86ad75b05babc5772926549a9283b036a7662b5d4492574b130a2924d8a312e3f1c05d85ec49000a345ecbd80001f11685c8449f23144c8616e50eb5d6c9343b24a27c99401a5249e2b624948092, 0x51719d42a949b62480014351311685abc0dac557b575370ec520aec8765bd0eb289ee550de335718da4aa00003c550aa00088b42e4224f5132185bd6b286af07606d62abdaba9b8482bb21d96f6505f5e83270a28880000f, 0x2b726d481d98c93694a89200003e22d0b90893e4628990c50eb5d6cadc248ed8b700d2922944b44455249c8996a970eca9f9b85500000f91850e22d0b90893d44c86ad75b05b8069482492845289688a49a7b2a92d65629f, 0x2b726d484643f2a1102a953aa4e0664da8dcd24ec9182a8936c980600081685ac05765501cba0330c70a89540003c9ea976a50660aa00001f1164248c51250e85a4f90d5aeb656e16eaee520922a89424d4941d89f13b258, 0x12904907f01f230a1c45a1721127a8990d5aeb60b75772687606d62b5d4034528966fd9a952a511f80300094803e4614388b42e4224f51321ab58b7ad92687606d62aec6bad6e9289d93e092218b383f806578aed2c49e, 0x59a4300bad158e0bd5b3551a55301496743f120b43a13200181cd3800c00007c45a1721127c8c513218a1abb9495ac5bd6c1241fc860064a114a25b3523054a9447e00c000a1a8988b42d5e1bfaea87d8aaee0da1de5a918, 0x5a62156690c126b446391614e0ec030921a805e244501a323629288841151b33552a67a01496743e6c08c1680ee6429c1542300001c8380080049a954001466948380700024690e718ba58d531778460002c11a514049000, 0xa62ba51bb55a73080df86147319a960d40011c2392a9472000149672d08dc0045f22c641b0154a7259e052224600022fc458a905d8f1092b6759aa96743f4e02917623a90698ae9444001de4b152c5d8003a18105a8ad800, 0x2e018490d41a2312228395116348c0cd47e518c88292d22a88599d6cc018002a85551c11f800a7f2ca324552164608c0008f5185421180004616988559a43049ad118e4585383b00c2486a01791aa222fa3052cc6ac5d76, 0x49e8086a00010a0ed6690c02eb4d6889318e458538061540bd5b0c56aa34846d4c05259d0fa37890e31de190a626701cd503614e03b80600111a2aa3f8d43a23823955242e5bd8015400049ad15a62156690c18e4585383b, 0x88c3444108443f2365ccf73d0875d4146322e4c1c806000646354463220018f4175c614a2fc66286a1188c240d83697d99100117e3548022d01c8c3a203f080cd003332518000bb780460002d35a224e34acd58eada420d2, 0x2e4d47dc524613c58d2e01a800086555acc57442800126b456983200c97d5d892a6eb3634a5d8bf116c5b911a2e604108491b5d65ccf74372c5c8116076001668175a6b444983b10a01a34a5db163504946a8bf115c8b98, 0x8d220a54244ab50b8a34ee00c0005dbcf28c000249871a800049ad15a60c80325f57624a43251a6eb348601707631068c8d9aa2149a8d48a43193323907600049ad15a60c80325f57624a9bacd2180ec620d191b21928cd5, 0x1943496c0175a6b4449c346e0ec41d8c68c1641f693b9108d6ad11930e0028d520a2e3f48cbc72320000aaa872a0ec000175a6b4449acd2180c8032bb4bf4dc494864a20ec8ed8b722e610fd881a32366a90e288351adba8, 0x4bc995f6a524a72692f00000cb6223ac15a224d69c698ac3296958bb1c61de4b60a9942c491347821317186037ebb46901718cdc644202b200aa55a4e4bc0009d48e0da808002b80c018000006a1711c49134582b4ac5c56, 0xa1711c4911d582b4ac5987792f04261345b0b4449ad38d31586558e1a4d82a62e30c0c3d2f13b196fb6c790e8c16412f00000d11e2b2d35a224d6c469582b488ed8b19461de4b60a9942c4913478213171860b1c348fa1bf, 0x582b4969ad1126b6234c5619445a918c753400003447582b4969ad1126b6234d0b125158650d223b62ec718711a50e43a9ab37569e398700029d2f29a00047480bbc4bc00003447582b488ed8b30ef25e0a5ea4661c00006, 0x18ea882990b19a77e9f81f4109967b99a35c14c002c23bf5ae26ab43aed981519da68cf8ef8008df158eacb06ccad000155b1a375ed4bd54400049ad15a60196c469a1715a238ca582b48c38c479362de0a9b00061c03447, 0x37b5ac66b33aed4c41ec8e57b20cee85300093926caf57a00285a658c92c9374735747515e00056eae4b02ba0014f451bfb5720015f0a378cadc0029a00cb6223c5611aa22300935a2b4e34d0b194b0569187188f2449017, 0x742978a656b706f058e30f3cb4c465abd91d222630d218237db12c300020e9f0507eca68000092b8570000935a2b4c032d88d342e2b447194b0569187188f24490d211aa225ec60534a6c2988f3a71fcd41b25786680d01f, 0x587091a3d4c762794c7b7952c05c00006a1711c4905326824d68ad35b11a62b0ca582b48c38c47923480b88f3a71fcd4481365499c1b1a33a794ae21f60eb0c3037163899698bed90e9496180051142e7ca9aa22472238cd, 0xa702480006d07b520b985300148c8b34568eec40b800126b4569806a1711e2b2d8582328494695a461c623c90a64d00bd23098d1c2abb10c0c3c0300000d42e238920a64d049ad15a6b6234c56194b0569187188f240ba9b, 0xa148c8b3795c0385173dd5c2c242609312600049d0b31e24c005118ac470c381c31e00223c5604f142384665b29c4650238bd1e53f1870014668f823046000bd03576032800006a720e5a9b550a6248d04b51260000e1d7, 0x22ce31be81c04e10c0ac6661836836361692c0c839070004a42490720e000149676faa6c0000602e3765ed400a020e91916a98c79d88936d356dee8e1086e417703909942e2398f126001d8b1ea980180b8831bb2f6a0576, 0x5375d82852322c41c260555d88b8302c3684da48380000c05c418dd97b50049a9baed48c83ac86d2bb161a2e20e0004980602e3765ed4010645883b69586385c9039a1663d64000a46459bca13370b0c000dd97b50041d23, 0x91ab0db4b8c6fa10d64aee61897e9bd39596d4cee8930001ba58548916b2c0003e9161b41e9730dc00095ab8a425981a83e0dd0541f000590269648000860557bcb28c6b20000835c0490dc2c30000180b8831bb2f6a0093, 0x68b5d4498001262229191600cb31a2ad752d5d5af893000b51a289a762df56b80068eb4dd8d2268ab5000347762d15bc87f5a60006e85097a41ea02cc0002204d4177ba41c0052300c05c418dd97b502bb09353641e23ab6, 0x6c0ea0918315b63bc262e1388bb4882dda1ab7c13065384ba83683d1febe40045e8ba97d75000288708e100023a404a19239700c4fc1c2384000511cb68cb7c000361ecc916e8001de92e382db00148c8b006126c6841b5f, 0x6151b56faea0ca50cfa4b84c2bfc004632d4556869998c11610925f9645398986090ce4645d414a869c27026838c280052109013827000062708e22ea2214356eaff00024c8ed2322c0198d19d106d7daa5752d487d0a02f, 0x624000e21106200010fd2322cebcbc18461504585854172b918680025049e75b0b0005e42412724e00052ad02504a0000352cd085850001264757c907a46b314b04c5da0f48b0066bf5d570a1f11105e030ef496bfdd410e, 0x5169362999700024c8eaf920f48d66296098bb41e8066be87c4441780c3bd2589a22d18d7fb5421c73986831384c40a400c03ec498b197644d58360f49a065c0018432e3de73997000124cb99700122e4526562c00096405, 0xaea7d00019712748c8b00657742d5b08d3ce1302a9fb0c07d170cec276708002f91264744441780c65d6dabba16ad8f399700024c8e8885f305e030ef20ea5966523098bb41e99757742d5b057af47ec46cac95c50e5c487, 0xfeb058bc6962d090a611d2869798c487b37319e3a4d324d298b00048837de3b18000ac9773100c0235444bd7b5635b02ec298b058b3170014e98eb1600148986b10001535174ec61a0011fc578cd4b17f800a4645970aec, 0x47623c867309514b31a2016265dcbd0da786438659e2b859080023aa1c80b9863a00084b1e82e20e9f0501ba4925e9556d2e60803176847bd8d8001ba20e9f37d97b5018b800428c7a0bae373ebfc8488d6213b4302ec, 0x1bb5025eb2b000474218606480c69191600cc95eec106aada48739109d21ca1c55b02aa286c6d5be17d9480005259deeb250006e2bab91730da54b3dd648001cfaff56a4250a316636c8e1231600112d2fb1daf911990b23, 0x4a29ce42b2d00087ebab1638424e9191600c070f3c704c761e2853789863d70b2c000a59b00dda812f59480038465d7c89323b48c8b006098154189f40c121a23a544bec5994a9665687dd436021d5025eb160000194b35f, 0x65c510630dd8aab6418d378e0bb98080f19d4e429b2c00087cb515590148c8b00690d11e46b2da720e5aad877c0b6539cf58e0cb9494d306efa8d4b2e0014e42ccd258a13928afe65c002919160aa7d03c04e8aebfe28143, 0x6aad4c189dd3b0b2d97b2d0007098b23f32e24e919162883186ec555b20c63805560203c0e0ce67f11c29d3768c00011d39662cfc002d98db1c19733100003d3026889ecb8001c262c8fccbaf912748cb521f544ca596447, 0xa46458031c262ccb195b4697a401afb2d038d3e383515b298d928ca30f4e4e100063d05e2bc661b4505a4b51000072382638a1130692ec69e00049b4697a40291b2c656c58e11975f24740348688f235cc32d2134e41cb25, 0x14642c058000238d51aa0000a482172000024821040014768d5172e4411bb90400105d963186aad18001f896a14e5e8830a1502c5353ad676196549200da5c632d0007e0ec4b527414d9600080c48c14b16000be44991d, 0x88c50cd50003851581cd3909824e5e90096e65d7c91da46459aad4c05259d0f97280ce569c109630aa407cc66a531e9fa74286d2a429aa4a2a62022453540002424548a00230c5763d05e634c76952d4d505849c14da0352, 0x68c0016824648c00165109577595d031e9c505d71843062181bb9f96d2995ecceca44d180044c1a4bb196800a4601849cbd2004588eaf9384c590a35f212c7a5bc5632e1329c8396a2d4d9680fad6d19aa9aa4e85c95db52, 0x1156235815529ca86c6d89a17da900068cd49a3000a16b027157a1074f8284bd56d5016518a212851ec87f5d8d4eb5b52000aeeb2ba063d38a0bae30a542ebd083a7c1425eab6a80dd88035168c34c2bcae48d011e855d, 0x5f224c8ed2322c01a5e90062cc7884a146be6a892124000374418502492f5b4955718e608012400148c0309397a4008b11d5f27098b2146be4265bc5632e6a82a9f465ad182956b6a2d4d2fb5228721ecda5478f012ae9aa, 0x730a598d58a722d91b499b25adde280051c2dc1c48009e232c02805000426919160aa6a9ba0523ef50639584a1b619bf244852e040019b25b135bf000b1ad51b315968d625ba0005d8d4c12b46000c7a383130a46a8001c2, 0x28843abd1c28ac65d7c91da464598f109428e4591b2b900e069c8390b2e259180023b2195aa88a6960128b892bad514b31a200e2e5d4a80a66a69b3dc9a6e2400100202e2a542337160014b11d2010265853497ae2800212, 0x22c01a4332380cc59b49007232e8008553e8139c0d41b0961a43d7d0db202bf2334a30b8008006ccd9012b810004025d29623b48c265390726a02c8010a69465438ba6c6f9ee4d3002001b3823a720040080090c4906e893, 0x20014b1007372e9cf0008995ad174501ff5f5cd8001bb5ea2b5230994e41cb66716e3400288a68896280d24e8e25b205396b228eab8b0009d2260d2646e240007c588bf5918002483744994421d5e8e145632ebe48ed23, 0x38501a54d636d26f9f5197001041ee9a13840018b1231052a5198df7a065c00272164490001442872de472641260028880159ab488e00100148c8b0061264757c9973851589257a21c5106e80144ae34fa56b73cc5ac7a14, 0x4a3130cb90e754be65bd744c8ea8002c2582d4dd98004e4b1c008ed8a8b61668063e9131170935b92152fa5190117ccb90e7552f6571004a6569d8000aa81b57cbaa00050c8700a5f20008eac24e44921510932ea598d100, 0xa91170cc882684da5c03d9370f000052322ca5aa03456bf5d5de8009732f4f43b60000056c2cda464580334502eec6ba8881345a1afbb0000b09392c70023b62a2d859b48c033b00994e41c9a88beecd629432aa5aa42cd2, 0x8beecdc9a1f52cef5d6cb997a6850db429ee211d9800a465a9173b33e94e5e280058e9c9613aa780005d825d1dab6166d2300c6e2baba5766dba9ca2e3e8f0c0000176097476ad859b48c8b00676cef5c9d37072c3562b11, 0x95b3b91a0002cc0d42441e81e8d11a00058e0056c2cd22c01876a72584ea9d825d780f0de2bb36227d2263c61fe1b65c882684de5b4baa000ef41ecb978c00163a72584ea9e000176097476c545b0b369191600c1329c839, 0x2b616691600cec188a5d78ce4cd3a34972f004123400148c8b001760974032d859ab1d88bc620e156bb3aa90ce4cd3d373e9152458267c21942fb5396b50546b9f838ecd7fd9b7800005d96387eecc005480db17d2a234, 0x9a68cd6c9a1a6d2a20308279a0008ed2322d0be0b8556e2149a8bcb000b1e2a2d828850e46c5f4c897e5bcb873ef140048658f1516c45c916099f0865780b712fd374a334a42d0d4e7149e180028850c05bc0000eaa432c7, 0x1a84384b3987973dc84ad934221203234000005d50065b0b34fa234786476432c78a948d6e25fa6e9464045f90a1b6ab26221cf2ceb3cd1c25a9a9d4185c8ce541005dae6041109384f34002cd825032a09098330ba17841, 0x3acd560a167796001a9c122d4f3c0000685eb64d09d6ab6d4d0fbcd000a59aa0969ee211e190985ec596cbcb000e45cc155786001d5486002b1e2a2d859b48c031f4468475e1bc55b8f352fa5152c0f62fc855dac82ab262, 0x5b11155b02f908b34034bdadd5004156daecd4dd5000002b6166d2322c01963c547548d02653907317de5bb0726976a02969732f50dcf7108f0cdc2e02aa66da9a340012196680623a50d6e25190b5593110e796f360bbcf, 0x5760bc260397975b6b5a5d90893c8b54d4e8f36293bd78c259284b962b3de4a49a3715d4422584709da7920d9c126cba12d5e4076615518a2cf4ba000a35474ba174000b411c2380010edc81b879a00162d4d4e9349e5800, 0x5e1301cbcbadb5ad2ec8449e459e6a9678d5dc4b3159ee6e2ba8845e49f241233ac1012ae9740000051a4455771192ead890893c03250928962782389e49f106994179581b1d704f8000249943280005dbc85e400291c45, 0x576b369191600c1301cbcbad65d070a7c77af19e4315026ec49c20e7289f000296aee25919cf77a0212aec047900012ec4505f48c8b392a98c79d8b150db2e4411077bad54d0a7c00001800ad859a8d222ab67605d291abb, 0xaea26dd68000028d222ad890893c17abba469f16d4ae2a6a3a5ba7c000005d825d5b08d222ab605eb36918064f87d0c556b6a75d50f89b52cef5e309663eeda7b86075a211a11a14f800000bb04ba8d222ad890893d5b02f, 0xc0056c2cd4f8ef51a44590893dd825da46ea9e401378c458fa3150725d1d89381c2839ca01300148c00a34760ea93e25d5b11155b2cd22c019d6d6b3e80e4ba0e1724f3d8f27c00058c5dc4079e0022282f576b15a9d4d, 0x5eb369191676097409c8c9787eea00820980e48382779ad0870829724d558f1a179e04c000017609751a4455b121127ab605eb369191600cea93e29678d5dc4b4f710804eb5a2e6a65d10fb0663e6ac3040462c91009800, 0x8a50b9d804b240b99730001964ee8c3b0000aee575814a0ea8000130028d222ad890893d5b2bb9189d0fdc46098512574614a09f0000130028d222ad890893d5b2bba9a62a2304c28850e574614a05d0000015b08d222ab6, 0x326580e03780a26ade840463464c0051a32664c0004930c6180056b11b11ab21dc78c9b9384cf3b8001b50db1b533e75a29140f18001cc256280500003b6772679dc00111a295648ce36d381dc6d4ef40004c4a0a74fa8e7]
private def sub_c_0_3 : List Nat := [0x3b92512c08d22c9ba678cf1b6abded1fe9b4d2d2b3db000288e5b4b696000030014691164201323a9f0a1ad856caee2327449eea88752305e1301cbcbad6b99668c53b92688b3562f0618791939cc9f949cac7b4000bc4ca, 0x286b615b4464e921127baa21c31426006072f2dde91dad6b99669dc928960469167b6f18edccf19e36c8d9fe9b4d2d2b3c600148c00a3488aaec178134f850d6c2b688c9d24224f7544386284c00c0e5e5bbd23b5ad732cd, 0x980e5e591d88c9d2b5ae63b9251e345554cef52c3db1b72688b2296ac618831933260006d09f4528a40056b7deda86d8da9d68a44f8db00076cecbe57de0026dcce540f94004899369d9ed800a460051a4455760bc09a7c, 0x4691155d8134f850e232d856c01a91acd05e2364224f7544386284c072f2c8ea74ad6b98ee49478d155533bd4b0f6c6da6e326816751411b4abded19300001a918015b0b351a4455760bd5b27c02650c46c8449eea8870c5, 0x8b464c0000146911409a7c2872116c24f75443862ab65771193a08d8aa47417acda46018260397975ad733bd3b92524d2589e5279e32a67b636d371933b3339504da9b8a54f80799830ba28d7060436c002de3e07c000001, 0x2e8002534a44e636c002b259404c0052300c0056c2cd469116422bb05ead92781323a5d13e14311a36cfa56b6a687cc9c3b21248eadb1a2012a62d1be467010008000028d2228134f850e422d849eea8870c523aaeea03c8, 0xaf5601c6a294f8cd686ae60008b91a3703709f00022ead7032152964e4e95b8575468000d09a08da8a4004ae866771e843a2e07c00024646b160ee00024756cc9b693b2000aca967c064c00116002f24b91b8212dd6adb69, 0x1bb6022838d4f9092be2e3084dc18113b5cc0008ecb56955f41ed0d33321d9aa4db36da66343a6ef58d8100097a7c08036e3e00008b001793594b944690c9d06d88da9a9c8ba43b3b305e91b698d264df03753e0674f293b, 0x8ac9ca9182fa72dc2282e3276c0a5bd816a5435012ea60400091c17a464598f456a72b8c17c50002f269a0dd4f8d6e1257c060c09810000035964308d88d5353a0db2e9159391167925ca91c3b3b2c7a0bae66ee7c2bd534, 0x4e89c86da122e8b994b35288b2117902f2fb582b82c66c436c00116002f26b297290c2357329624711aa6a741b65d1095236056025ecae3b9501e3b67aba6760235200045800bc9aca5c84692382ec7a2354d4e836cba212, 0x246e969c99c8d0f01a90004e4b0962b8d000b1e422f22fada80029690cb9abbd40488ed891ba575075da900090c004035706c4b18918ed58f2117917d5cc00291916848910a24ca3b8b1800486003595e491600d11846d4d, 0x7b40eca73bd0012ca2ac64280864a13da0004a4a014000148d6382f58af2ea6a74b37260fac1c790001e8404abaf18003a56c884817ab277a0014b0db90c45800bc9aca5ca918065b0b350935278f575b540488a3b56138d, 0x958f21e83c62f8675a445388850cea8b33cad48000352f412167ba87702cc59800ae08d5b14582f8a2e29bc800036da928897b502572960035948b3c990c04d09172a46019de99d78d5c11a9203b8d8a2c1232e1575e40ad, 0x42548de8170874c40263bd288a21c9b6a77a002433d02e10e91700697b2b8412f077a7ccbe40f33a671b545c77a001e4cc69585ec29c8005eef4000db0035948b3c990c04d09172a460194b3525112f65754077b5ad7803d, 0x1b721800d2322cb19733c628850e572358c2132cdced90eb18003c9acadd9730001b6006b291679321809a122e4ef5632e6104eda54ba548848dd41d758c0024319d106e956312375075d630006a436c00d6522cf2643013, 0x793594b9486026b18848db6a448cdc52300cf19deb76706f22a04bb97a0f4f43067501329c9d7796f20003457001fde4000a4650cf384cb373b643bbd0000048b2966344057335200036c009166a4b198d1015ccb1800352, 0x6eeb180048602645800bc9aca5c86dac6370425a9123790fbc418824363b65ccbc58e50c36bcd62a8b86d8001075025ccbc97a86c424f7436001a9001aca459e481342548c033453ce13170d6b6ae674ce3c07de0008b001, 0x3f32d5fc488ac850df9caf53cfe000291516fce55bf800050d3bc489229d1f980059aaca85bf20000069191600d218098db23afbdf80db0001412ebf0000d16b43c8762fbc003c911026963377577595e4000134221e495d, 0x7f0476b2bc942436cb91437f3200f3a318aefee5a8a998f008004f6212910bdbc77f60029184c4a93b643bf90000188b523002fc9f7d657928486d972a16b1c17ab60ae93de59e7909242b58d3af52f4802315e0cb20b853, 0x1b6c0a014054e93b626446a72d4829af060400007c488a11c0a1adc80a002bebf9804001fc00622d48c00bf27de4746dbc99764020144611ac0aa6a744e52d6c037096e4ee445825172ad8100000c45a918017e4fbe5d900, 0x81ce7d70aff09c95243b1d00148c265395b68fe5953f8c6b66070007f00188b523002fc9f7c458a8b70a1bc58be132010007f00188b523002fc9f7b021db1162a38d5b824e9cced604001fc00622d48c00bf27df595e4a12, 0x5c903d90800244c204640f00148d8ed7e88cc0a013f800c45800bf27df595e4a121b6951909b85c213a4386d97722c800267c2d5db8534aacc8400302804fe003116a46005f93ef23b595e4a121b65c9a914363a6e084923, 0xcfbc8ebf860511e2b2d811a79dded116a41308e30d6e06e1d89190765c1ed43a3ce001fc5236050098ec468aa7499084ca7303a385805532dd8100063b1558140288c749fc00622d48c00bf27df596bf3218af198a086c, 0x5b8d48a19238d05d0001e77e0006b2916792fc9090831bb2f6a02e628640046d812e92deb248846af1e1d1702e8000f3bf2003595e4d2300d11e2b2d8038bfc418dd5981325e9ef61b501f1be06d2c08003f2002f2691916, 0x2e548c032542e8c74418dd6372f6a02e6200e60919b8592b85f184e6d321e49be04b8f8645c9d4ea5d0001e7002f269191688b1516e3c5726c46a003d976c74003023cefc06d916002f26b2972a4601986bf92e83b622c54, 0x8d52f46e99100079c009162e86454b31a6a4b9a231008d52f46e97400148cba31b3cefc000d6522cf25f92122e401891b1e82e424c8ae37303742930d97b15da89c53220017fb9f636001811e77e0006b2916792fc9090db, 0x3ac424a99232e8000c8974350131811e77e0006b2916792fc909172a46018418dd59903a5ecb72475018f1097f6b99cc4056a3132639c5694c74003fb98c160be2f178e0dc4a9c50005d0261e70024594b31a6a4b9a23100, 0x3ce5d285ac705ead82ba4f7972124856b1075e9664bd16f50069ae62008c5963513f274a231437e6a7948caf1b6000eb8b73f34e00a8b700079df8001aca459e4bf24245ca918066045d026539322c7622c548d4e3562b98, 0x98e8c4000011b6aee4015d22cf267b21223afec84c1763d48c030dd6a32dc294c75c6d28e29e70000046dabb2baf269191684820c6eb7697b500c8800a464588ebf002ed15e43b12e800000bc9a46458035652e436df9212, 0x576005e4d2322c8c58138b4620018f2da604e54b3b0200105e5ecb75b4400fc47096a14829af46040020bc5600236d5d95d22cf26404f64245c80311d7f7318f3af06b614e9a4b596e8c54594395d21528a310012022bbfb, 0xd80022b0db0d89d1395780d8000c8c561b6aec0306c8995aebc44838e03ecc9438e12de42a644a72203600032305d8f45600236d5d95d22cf26404f642548c031e75e08c69cae30a515e331410d8d260786c000644f38db, 0x1c8390000492fc5f80000600236d5dc809ec5d0ae916792848b95238ac48c8486c7f6e6222c548be9c9613a576c79ca190e90b2dd28a649951252986c001091c9d403ce000008db5765748b3c99013d90910932247436398, 0x8989c64297e462f408ca515c2dc070d3804717a3c98546200119a980a225578a3100036d5d86c5b601800c809ec5d0ae91679284a91b1e212fedcc0ed03809cc8c708ccd44a1a63283141a4a7490a5f94c3621c879c002cf, 0x8c31214925b09d2be722e146a8da9c8595fd3be69837920c08bdcf513885d953276b25cc140280005410ba1700058c5dc41604000249813020003600600236d5dc809ec5d0ae91679284a9181c04f1c2331434c6b6628274, 0x49ca350b85b00060626a170011b63800f4c0604003c964ebc5658539de982484534ee93a6085b300ca82d800a3216c2d8001b6aee404f600c004ba15d22cf25092317306e2434474a21b291c85922a20a1a594ee60646c57, 0x36d5da3f5b72027b00179348c8b0062f7318be2df302b65468c699355949370a703854900005036d5dc809ec018009742ba459e4a12462e60dc48688e9443652351050eab4578c31214904e95eb869c8590b65ee634c9, 0x1dab64a1c8675094487485aac0a0000db5761b11fadb46311c1405b19d5e007d568e03196c82800036d5dc809ec018009742ba459e4a127306e223c860d88fd6dd2309cb869c859524c9c298ce8e0b6463538aac385b80ce, 0x88e944f6ca885c8cc1400000c0046dabb9013d8ba15d792458362db3ce0a00b85b106375bb4bda8005c00116002f246dabb2ba5ca2a3935b3501d43b60b6000f386c00c0046dabb9013d8ba116792574b90285b11162a45f, 0x3d0404034809ec5d06e8288ac16e54a338086fa033e3212386b1c3a0500015dc804a32a119c2ea820b829d369a7561ee05b00005c008db576575e491652cc69bb10097a3765d9e820201a404f62e841d1fb715b31c00e486, 0x21205c0040c855534360001b6aec144545b005c0095d7924594b31a6ec4025ecbb3d0404034809ec5d128ca84670baa0cee76758df185b34216c002967270508710097a16c0001700236d5d95d7924594b31a6ec4025ecbb, 0xb7661b8c2f18c7704199197af18800ce000b65191c472a13070c340b6001b82e145c0a0000db5760a02dc8602e3b40b8001b6aec1445488a05c0095d7924594b31a6ec4025ecbb3d0404034809ec5d243197584384361c2, 0x79284a2b17219ca20c8b1a106d5ceb9e575105c6700095c36c0ba5f8c08d65e806002b5623ad8a2343d691745765748b38378c400c880000c0046d8174beb5623ad8a2343d691748ac1315dbc9a464593e2e1370ec5e403b, 0xc05d1094bd8c0400cbd9b3b9262649434e82be42af12fc3380059b46b2bcee000370466aebfc32e0015c0700e000171b77086644000db02e97d6c0cea68674c88ce000018008db02e97d6ac475b144687ad22e8aecae916, 0x7ae05c0000622d48c00bc91b6aecae97202e1312fad588f1596c511a1eb48141b87620ede405b18c338419e50020006d8174be45800abb2bae0e2b0ce792b5623ad8a2343d69006a46130143b1790b8c21b9551a645b4870, 0xa175d4dc3c902f52a1a35b1c3534b913580e42c6708d8fd050dea4e07a36e4192d2c80003e3341b6000d44070ba3386700022d12c9a028a9ab0a270cd25a338cd0ce0001240f16419c0015f0a377c0a000417134221e495d, 0x41a8c6a6a0d0004b200a31000b41201e700094d274ab3b8000035755b020d8d44733ad5eb5af0197158ebad5a2343c0e1b8003182441646beef060d316c45d06f96798d4c95e83d8bc5900017a06aee0ba0003af5acce883, 0x2c80016c19d63401aba8836ae32e23c563aeb5688d0f03942dd89b80025914408d268835e4817076318b200051001841b1a33ad5eb5af0002ef066d3103e5d0b3d3207b2ed7505d37e7724a2794b679d2b4e09366d90a92d, 0x5e60a12c1730400285ab6af4070c118200142d5b2c057609cc11f902b4e01cba0316608003c990005caec076b65c9068006355d5d880100d42e23c565b020cceb57ad675d7815c2c920013adba62d6de096779352a03b77, 0x5e20004d27c524001e48013043b55dce2aca900c10004802693e2400002220bbd74f80016523105e2dd202c53f299520000576b28eba3158b5353a4d24800029107f59cf551880004ec6800806106675abd6b3aebc298a0d, 0x3d0208d80c79132b0764074c11fa4149a49c31c0036682886d8e80005eb1d8d0015e2c75f821b812bc4002c79080bc008065e0c08299b09127558e80023b42d278c581250ca25338c32b928302000ed8871e81046c2449d5, 0xa80f59788003715d4c13c9634004032bb9c40beb2bcbad6a486388333b5e869b6665831c00001792aeeb2a921960be712c72c95d5d89b890893eb72f118e3845392d912671b33f04370ec63800002f26b2a92a70c75db10e, 0xc834f280a339115a8c5c585318be36217f32ab81f374c028001cc17e2fc000be2f6d89a88002baf26404072e40040bb1a68e834f290e338f000500a00000578a1b642cd00039396247590800a7c37578cbd5e200041850, 0x9614f943d957f0000d510963c68583b770a40c070c578ccef65abbea1a9fa313f30010d1eac08336ef8004708e47e9de8007626e1a90e16b2f54cdbb80010d1b81b86b2001cab77342d48003c92bb20203b342e40040bb1a, 0x7626e00080630431e4015d80e5c99a00a770d49fcb571c248ccebd57f04762fb6980231c00311a6248da131a802001d89b8002d49f98e17f0fe4001a89ecd6518bd577cda4cdd395ab43a87a727f03b45838463cfe000511, 0xa7014001eb3db2d60200088b150eb40200023e00c0100105c4d0889f21f5ebc010005918d575370004033c918f2195b39890005cae91d7e101eb39726a22fe633622f8cd1adb5777031c0019d3391719a0007925918d575, 0x3015ad95c2ce37debc0e75d17ea0a88b0d612028002f40d5d73ae0001b4de5507ce14a070002ccf9df3800804a220290281c7a928c461d13c6384503ad0140054105c14d7440e00131ac340580a0014f52fb094daa0c04, 0x338cd22fc458a86c298ac25e1541d0c4c0ef436394524c90140031a00cfc1afce2a5b0048e99233a6722fc8b3614c5785500be64800006634d7e430bf6c538a96c010fa241ab8cb91b016459b03aad6c6f99298c6480031a, 0xc31dde3f06bf38a96c01325015abd6b196bc298baea73038df90b18e0029688f0fa848b94f9462d5dadc0e6b2385a931e7af0e0d0c0e0013e69688f0faee1b29d63366aa93b751c30380031a00c005de3f06bf3888e99d, 0x88b150f6402a62d99adaf0a8209a0d4939e205264cc31beaace81807720500017a06aee5dc80093b27155aab0009712ac9d8340012fd7c88d4c678c8782a0000080661ab0a1a411000475f8567324000b231aaeaec4dc001, 0x83d06c004e25767e0ec4b591c1b4c5af6aca8c60f00063401abab57196004b20c76cad7de4a5facaa4a259b832501e3f01458ead8fdd6b5e14c64748caf506c000066ae32c00b656bef252fd6552512e08c8691a9520aa88, 0x83e17e4197c39a935dac2100147ce69cd00097e25bfe674aa60f800002b1c17ab6315225eac0825b0780000163459063b6500d5d5afbc94bf5954944b370d5e0db9861b3b6b5ac2822f5619af005e4b41eb6691275ebd0d3, 0x18ed94035756bef252fd65524674dc44b83d1162a2dc7806c210c8673122d2a487a62bc2a805f7800020d99c7620058d16418ed94035756bef252fd65524674dc44b83d1162a2dc7806c1a3b3461ab093938d7ab3b085b69, 0x2c8f022b2d811b444a611c19b06c0052d1201f5eb3c0000e82b2bd62c8002ba9b80020198d16418ed9625a5f780fc10dbbc730f2586c3318e000b20c74bf12db2806836671e04f19db3b2458657800020d99c7620058d164, 0x74af4208c210009755dd0b741595e82b615cf525e3d6104f40002bbacae812ed0b58f21127ce2594628fd9099190edea95752d5dcaaa445e4f40bebd0000fc000ce2836ef1e4d652c8bc6a044576cb09d2c1e00138800a96, 0x6d312e9ccbd76ce3613445288901c6422000fc063d757626e00080661b0854b16420ef6576369ad6e860602f8454d25e9006dc5a0f7c21000ed8769006850880000661afc063d75370005de3c9aca59053af1a80da5db3f4, 0x8780008ed386cc03e5853497a401afb981a50d8004bd63d05daab603f07614b1593615d9c60536d3526190007150a1b021f8560008eb8a7790a0004b050e316128003715d463c1e842fc1d880100cf26b29647e2fd978d40, 0x3b014ea4c3d00047685d7aa7d2f55b540594426144332d50d80031e82f42ebd42556cb288495bad70ac5b8d38640a4b3a1f86ce31961598640018f417a710d9b300f0a50f17499d960981c62cb4d10d80031e82eba4d8053, 0x7785321f000002b60bb03987a000639b8aea005de29620eec68582f8960e6198e1a9b0d623432202a6eb9b5586c0021943687b0c80031e82f42ebd083a7c1415b4bd59550084d762b70ceb58e162e0a5b4b553ae68069cb5, 0x1b014a04b6139c5e2058f224e151758d80000806c0d8000424adc176aac79b015952ce2a1fb7d1c30ce1a1d65853d6380400a45cd74d3187e000d09a08e10f02943f0003765ed110031588e08d87d0f8000830a1500b20cd, 0xfc000ad888a0e69cac296308ea03b6842001f80c7aeaec4dc00183d086113bc52c41e1b43d1bb2f48029b87d4e46c2eb31d078003555b4a22c02eb0006a27b44b0723606c00082ed558f43f1bb4f8282da97b18e38540, 0x792575eb4400003765ed4018eb3288c1e576fc2babb1370005de100537088c791c0ba4d066c4d69407ca643f6d24b5be86c0840a9864400010f5ecbfd0515361f800258ff5fe8002aa5a9ecc3d0000e69c8d88670d470c22, 0xaea6e000c405b1115e02c252d501d2bb68800015dbf018f5d5d89b80023765ed40780a6a3007d2ba4d4e99b28510cdc90e18800020f2bb7e031cdc0013510846ec4097a23c3ed407ad0840041e576fc0638011bb2f6a0440, 0x742bb2b5c320000be85c4b0730ca1080018f5d4dc0067e10795dc21881105660dd97b502213c9a6ebb22b4600c04d42ac1e000004034337ac8b8aeaec8840015dbf0002b6222d375852c54b54074aeda2080083caedf80c7, 0x864554b55767b2476200007420a1bf1df864000118020080029c90b0080089a00200105e8582faf4ada10b555947ee1910901e62ec6cb891ce84ec18b0015ea85ac09c4aec41d3e0a0ada5eaca31550084c337b2e803f955, 0x36423d69aee30f10400116317444021a89ec3622b4472391000e05d30e61c0041763c426200292ce87e190dda7c1418bbc197a4022000021305daac401ba20e9f0508ad11de0cbd3aea58803a1aed1000010982ed80aca96, 0x201883c41781109e4d37072ef0bab0d5d8a6db70605dcdb80000118f07a20bc020f5d5d89b8962f5a2115d779088baa3788400063907aeaec4dc0018acb61fb5112ba471de0cd20007ca629b87eda5be8e108605619b12, 0xcd1da10fb80e3b4f788d63710d86bfe868aa231a803671d1f32188860000f1b336600159109621108304349d8b06218004e910a210004e5536524342131080015d792ec4dc1a8a7301ddf3771c31040041e18f5d5d89b8, 0x86f5583b6941a000dc575002db94b3bc79231caebf16d2fd2213f602f079d8c438d297c7dae3322dddfc8421c2835a54b577c43a8683d45a644004ed88c510a1c4890e951e34ae48a91a5c469000004aebf47ecfc40bbc9, 0xbb1afa2ead6a5a06441000f24aebd67f20014b03d6aebc2b5b6e00107863d757626e000b6e52cef1e495d02efc5fb3697e9104c8b65a5b01e071aa6eee098390e1c28342105296f0d1df4b530a99231449a1a644000e1, 0x25abc01ec8988920ebd44991093a218003220be712bbaea01a1b3535d95ae1b00083c31eba9b8002018c8cbb97a7a1b71077f310d6ac565b0fda2d85c5101f46686c03e75e1fb666fc664c8800002019e04410734e604c43, 0x58f38817b5f793595f7a9280f1fa1b0cbad710d780a7a620f4c51b089715e414484c122641d7a49d2222180000201962c08a9b0d80041e18f5d4dc00100c6455dce205f0d9e4964acafc621ac5811534c880052cb1c65d6b, 0x8223063652d8fce0d271306a11b0000a2396d41a800088ca20ae80100d01da8c6998cd9545a0696f1b00002740caa95447040c001c1bf623b1a40000102e575e499282301cd4411000a58c891d83d5d5d89b80020195dd0b, 0x52c6460f0c7aea01ab5ac25e111698c6c1f71a4b9192770d9696b5b04f15da8d3496f1fddc00052c03e63c4c96abc01ec7f0006448ebb18860040bc1e00d5d54b56b5e00f4d81b8792b086254d88a32cae8c788ca2224c88, 0x14f0d1b4a7271911876ac94c6a2231cbd5006ce3a3e6430ee0003be0355365180077110c008172baf254b19123b07863d757626e003469324e09b2d2d6d2d45ead4d45cbc2988278af17e3fd9996f1b00044300205caebc9, 0x7b15e241b0888982530008c28b698ccc00110d4b19123b07863d757626e0008061db17dc65316d2bc1eaa2e98e0016c383a6842e304a60014b4e9c6c00110cc891d18eec4dc001792575dc46c1f701e401a894674db2b10, 0x9b0002872721642c8002325669c8594d70012215e8c198cd41b110298e0014b41e00d5d5dc35f370005d0c6c94c1f65300052d07803575770d7c009b87431b047c43802d5cc891d18eec653365a7331e9a4cc21743583531, 0x5102366f00000d5d60f29694d5ad7803d3234c621ac288a32ddc35f23aec4dc0010fb1f6401a8a5b1b0dfc5636475e1a0e181505e63d3451031a6d03b9b80026b9095aa2c89acd888c1f4d94348845a8144da0004d485b67, 0x7626e003296886ee1afca61975ad612f088b4c41ecdc9bd004479b018953670c8891d31c13c5796e98145c83770002248066cb31e2f4c70014d144446914754ae38c70409c9a4e1000019afc7d9006a2969bf8ace0e63935, 0x733b53b80088b3863126942f1e9471f7553242592774a72453b800a8e93a26c4e5773840002f3f65cc1ccde00098145d479b80025aa6051720e53000ad632ddc19123a31dd8b3e6d2e31beb0c08710c0019123b07863d75, 0x8e81783ec697d60022489a1c2055f59f94550d10420a8dc8a8005294548a8000a47d6fac0036589697e76ca600032e24c8897ab0ab5bb83224760f0c7aeaec6470278af3c62b38c96eda6a4ca6a913726f277a1a5cc48537, 0x32cc8c43a632393bca658522224cf19c24b65ed6b7704760f0c77626e0008064d075e5c22a6fb4c844548016030d828b95815e2f05d12918d401ce7d64d634b477241f4d909400117a86cc623a004034ec3fe304ea350, 0x4552996156b19647400d3104f15d3bd34a912d644a604ee002534f1aeaec4dc4de88aa22235378685cc70d397243ec9a9bf4ee002b58068acb61341d7a68a2191d31a642680a8c6454000659918874c64727794c2522b094, 0x9e28aa532775e0e2544445909388179fb072fadc60886d2ba6219e86cd5cc70cdc356cf5f503f07e0014b31a7c13700044505f22621c43000e325a8884c068174d3808510c0002f4d075c5bd38134fac0041e322ee04a4f1, 0x823232bd22a000b0ab591d00d14a2844857742e7102faf54c57b48407293d28494994960f3bdb25a8a9c637d16e268f38001106f9a38ad0bc47a3f3ff4ac71a7022a000024e31c60002516156b7706448ec1e18f5d5d8806, 0x8d8250003b83224760f0c77626e000806196b084a03f3ce8aa85c565b075e9a28811a4d234a770fb1b0d933d07e0020a4341c2cf4003475ae2213b800370ec463c1e322ee06589407e79d6156baea01abc365896bd976531, 0x2900014414c50f2f5de35f4929240000676231e0f19123aee0dc57507e79d3b9344540bc0230d00229c0bb69718df4f7bdb00001a1b3537928a8000019c4d962b2d8128e0c9a08d51118085ca3742f24f38009c45743eba1, 0x276fae22c544c8fac00458b031248ea9b5dc0197602f00292466a647d617e271997ff4c5f5487906935f5800afc8b5443ff0000bc8e9b08dafa8cca2d7d600298d481fefa8000065d80047688d0c0a2124add892334a4264, 0x886664cd01f16928e6707a066eea518002f40d5dd3ba00017e51c9691ea56794aa946000f40ff4ea9da504f200093545c9a9460022746e0bf10c000361ecc999300005f152232858c8724cd1998b91e13fc110000be24c58, 0x58a79c0003f18eec4c891d770a6e0f575370004031e74ee4d11502f21601186ced7b6bb1af9488ace30443697d728e22d345103febe531290000442ee9da0bd3922588d150d0c118ce99154c642a2d85930639d42e1e1052, 0x65b14a281c75b115076d374c92dd6ec728ce14936a437b68a8003c24845e1ed80000cec463c1e322475dc2772900feba9b80028a81790b00800d8dced332e32294503cf331b493b8a904532467454002281c7582b093910b, 0x12920047b7680ee8485804998face3d999e20fc000013715d41fa2a128ee0c891d18e5227148011edda03ba1008ec476c5f7194c5b4b337aa8b9f58002900fc63bb1322475dc29b83d5d4dc00100c9dd152bb26a3edd0804, 0x47ee31b4c117d6000a400100c4d528c5292232d3dba1927506983b07700009dc6a8a44d5150007e0476402882913c62844838e03e98c705b84d5832e20fa6440044690a944a400018f5d4dc00100c6448ebb807e521154e2, 0x1c21869c22a000bb58da37718d544422a0000fe23ab690031e4319123b17e98b1180f115f85753700040322a770fae103a119666c040265ecccc3e8080000fe43447290ada2a44518f5d5d89b800314865a6474319d42c64, 0x9e28a928cd5196e86a0bb08593be980af9920200003f88eada4040718eec51510b006665dc3eb0c21e199b8c6d28a8003365d2221f58008cc8e6963b80000fe23ab690031ebabb1370005d099b3ac8a8484010fa0c974b33, 0x115d5cc2967f2ec5c8b697806452f1482764388045033703070c526488a9d0a2a0015061490b3549116e4a84a28a80029620e8dda137d5dc10cc880007f11d5b48090c31eba9b80020188ebf03231162a45fa62c4603808, 0xa90c90d822100009e2bc484c122d920002568851080007f11d5b0c7aeaec4dc001730e454b1006d2f01fc9914540001fc4756d21863d757626e000808730e454b369780fe4c8a5e2908aa788080000fe4344737000463ab6, 0x17e240194cca3038485d0d4a2c19c944ea620f624457360981d800007f11e4300101123465d75370e86a0cbd454fc08e8c776201910b5f129331c110b4420001fc4756c47463bb1718b6df848652c5a070843442ba60cd31, 0x91a4eca40cb56c31ebabb1370004033a14420a4443b06bed1d7710b8c31626616f33299236c700ee5bc00445286a24b7b1a2995d86696f000885b488807f11e4300101123465d75370e86a0cbd454fc08e93b18eec403094, 0x23a6c24585f2de001f844790c01a4693b1973b162d41a1a8b698c870cb22c1ed486d754e699520000fe23ab618eec64000897a8a88ebf02def2603952790c19bb53107b1222b9b0916980040000112f5153f023a0fe43447, 0xa62ba57b16f3d0ec00a29602800223ab690c951f84155107b08eb6500c7a00a3813a124d2e255185381d81887600015f0a379cec00044790d5052a2b69e27d832cc983530d559d0312ee4b82213a0002ae9026f8884003f0, 0x4eb274e800052d21a23a5400d504e8493834099f0b6b83934ce8000742759b33a382eee400088496e31d8000050d9625aec2a40001fc47010fc24325482a4752fb6556c31ebabb13700040315d02efbe03c7d2a4a20f6459, 0x48805000254aac4d868cf5a834621603715e7b0004458a8990e800023b11db2bf000cd7d1b8012a52192a41556ca222a3b05dc740b795200111d5b4864a87b22a4456ca019af8012a497cf43b9216740f905f89d3c649a5c, 0x6ca97c0a3987228a94b3699772f5fc9914bc52278c87afa37622c545b80200003f88e0212fb6590c9515b0c7aeaec4dc00100c475f8415028d7d4b2374ee54a4693b196b16a090b8b074288a4919a990f6226530885d31a2, 0x18eada2a3b089717e98ae988b4e4d400100cbc0b79e8702d5c3e9d677c386051ec45400029025a707b00045488a0054b23764301dd09d67463282915200111d5b0017312c54b0140000fe23ab690c31ebabb137000404254, 0x90d5d5d89b80031c007cf1290a22468cb034e86040fb1c2e54a900007f11c0444ba720e55b1a818f5d5d89b80031522f81423afc298bb05d25491548d5b432ce840896e3843c538028001d89b8aea0fe238080720508ebf0, 0x91520d34225152a2945caf4d0002284450a0ee4299e57e247698b803613c5302cb91520d34288152a2945caf79c0017a2e92b2475f8bb900020c283f10a0002385383429dc001552d4f55150000280fe238088974e41cab6, 0x6c425a6317c12c0018f3956ee68414a7c4ee149e72688b82102989600117df5bef482fc6588841053de5e8961080017a2e9634475f8bef001510572f45d2560b691d7acfac0000f0a0ee4f28537e247698b803613c5302cb, 0x56d21863d75762019d8096a68a21ab9489e3140eb26218c904003b118e475d83f007f11c0444ba720e55b1a890d5d4dc00191ab689d8cb034e86040fb1c2d1e050bf12c258004f90fa8c484a2a63cef870b926eea59b4b51, 0x370ec6ba8c707f11d5b0080734e40a056730a59c53c07f2a6e110080005480a03f90d11c040598974e41cab618eec48ebf076025920d34510a58a41f72e73c698c5038eb702b135a6cd1c5f856000fc08e81407f11c0444b, 0x5b0b34044540020180a365a5a2403ec5f2b64242b3a334356deb91d7e14c470ae59a51300a00005259deb856001115392c21dab61668088a80040335358a87cb525fa6f0226945f444139d19a1ab6475f85315ca05000001]
private def sub_c_0_4 : List Nat := [0x7e064a043658bf34a9884e5e0548004454e4b087680102e5762a2d859a021e48067aec79bbc071f71f6401a8a5b165c6ced5b93b28689383ee30b40826ae6725a8a20be31c000a2396d345100096f124e8096001115610ed, 0x642848b92961d84748712374a42476000002f2590a965b0b34aea1202f115610ed00c5490db57ace671b2d2d6a32d66317c6c42fc1bcca1d8a2e390ec000005e4b2152cb616695d42405e22ac21da020033806d231da10e1, 0x2e4a587615223a50c91bfb5b852242d7778c5fab83621d800000814792b6296c07642a596695d42511561006436d45abcc66685f07636249c2fe650ec0011156c0061d901c7dd2d71a3b00015d7923b44b445584b6166801, 0xc051e495d02e3b1628fb642848b919252c48d8f10981072c70b6918e0500015d59a021e480100cfc5ea8e145c549a930501512ce580080e3ecd452d61a548000142baf2622a721dab6166c54002019b2d2d8bf01d90a12, 0x69a0000331a104671aba68000934e697c76a90400254a82ed60e170396000008172baf256c014a73115392c21dab340445400cc84b91925c2a5891c4c2131a1d289321c52242cb712d2b99c0ec001115392c21dab6166801, 0x84c02694202872159c0c700101c7d90ba5ae35da80088ab08aead859a021e480100ca588032180e3eca947d9006a296b8d9db37286b6969a31dd83c6ac7319269cd76aec00041972e429e30002e03e1cbbb00007a2a422d, 0x5e75881bb38000f256c014a731156100100c3b2038fb2a51f6404599da72d20cac4d031df85409623b0004454e4b087680102e5762a2d859a021e4806760d5cf45485b52dd781d05528ba26488893239da9726eabd1b48c7, 0x6229740015d792b600a53988a9c9610ed59a0222a00100c3b10f9552d4849154dc80e3ec84c7d9013b56e123126fc19c3b04a95060e49390e8993dc911d8002635939264bda6562ab0de9d80007e0934e697c83921eb7d31, 0x7e6028050005b0b3404539a1a2588756760ce01b2b698bed0a98a7b000005e4ad81d94b603b2152cb34aea126cb17c0a53988a9c96100800c522a08bf4ba50db151869840d2e8000924a48190300097658d409792e4a183d, 0x7e15dc91bfb0140012e801792b607652d80ec854b2cd2ba849b2c5f0294e622ac200cd45abca9014c457ca6818e028002d859a575e48eca5b01d09001642a5803445584d5cb93658be05c0a5391db52298c5c2469ed8f109, 0x82ea88030824372eddb4bc8670edd140c0db4dc1cac764007c6a19a9d86641344e18e001f800a5b00529c8ed8a911400a1b1052c65dcbc1214dc36b2d5b8c44498930003b56c2cd002f24ae8eca5b01d90a122e4a592e80a, 0x64b2f6a025d000005f83c159a0220b90977887caa96a064a8863bc37e30f6a04bb97aeda5e03d7440be9c99988b151772c24e414a15144840c26260ec4bf1ca291d018e000f944e0be3b0000017e0f0566909778554b5032, 0x10004033f01269ed4b2a2962f01a15376d2c35bc8930004762a44552c40658adca6ea88000c74d09ec000017e0efd2ec542306580fc45052f058b3256243b6a048697aed94694474529d705411be66dd9268000fc0418dd, 0x21c7a22fc0196a289dad31778ce08485679c00172d500beed40000a5b00529cacd00201849b216bed96968900fb17cb933823b4c588893000ef1df9096700016c2cd01000403296544c85a2890642000052d80294e476acd, 0x2174e4f43c634efceb157269869c004c6407328761f2516b75f98005dcb74773ef0000056c2a2634a580a5391dab3404006962f01a15376d2c35bcbeb0003b40a09321625805445584b6166808002019afb576cb4b44807d, 0x140197622e1da42c4b1e878ccb47fc54634de5b4b8ca98fbd8f2723a03b954c524be72c763fb333055ebca9ac63b00018c6c2f085c4150014b2322057f600085c5408417c3b8a234ef8ccc8ec4bf14a391d07e60029bd4c, 0x6d2741c6467a98c7921a6d7b63b0003ce7d60056c2a2634a587681412642c4b00aa73115392c259a0222a0065d8cb5173796d2e32a631e7defce5a9a71d919d21a7f7b7339360ec000b616680888ab094b00154424c0a539, 0x8cf4dd6e46450a24c000017e0f04043bf05259d0fa5d8a84600f9964d02090dbb6963041d1090a6e0e57d21e060666371a70003b40a093216258052d859a0222280100cf394b31a544fac7636512117e98ae545d131bcc52, 0xd81afa1f79c0022a2dd7de741b2d2d0fa0ca2933509c9ec002d859a0054b31a5455d9340005b0b3449a1f014005f83eb18eefc7600001405076ad859a0222a44500224c858961d8fc1f58c74f64619c1a7436658774b1, 0x651499a84e4f6000762d859a24cb5155014019f5c17212f38193eb0003b16c2cd12687c050ed8a91140080624690de1178308fadedc374d810a744b54fefac001781214dde72dc11026942bde9ce585f58009f0238b0961, 0x454050002d859a0200301401424d0f9552d43b13427ba1a42e3ebeb23afcc4820001400000bbf82e31db03f300042e103458bed95f58001269a0762d859a5a8aaa1f0140529c8ed8a80184b27b7d719ce80ee79cd969687d, 0x98c5f19c5315ca09832a7b758000bd0357589ec002d86cb17e96c0101521966c45a7242e10321287038a410eaac3b0002d86cb17e9687d12002a432cd8a91140091d54450c0a1482135593105621c48e17ad912600000b98, 0x7595310f856360425dac1975800036d31808e620c800976c6844bd68080000548b8b8b616680890c2fc030936983b1b2c5fa5a1f4480017588491540726a178981098d531a65ba353d00a0251875800004006698005b1102, 0x120d94052cd011150033ac0a6b96a841e3d0b6a469d096e10c3c5387580016c52d8021f44836559a0040341e6b7009ab96a4553482741e0000040316743e159ab9ec83c00049ad86cb17e96c010fa240052cd0100040348b, 0x7505742b3c30000296c2cd0034b44807d1263b1f84b152c86c0a3ac2123b000008002b81fa36975800049ad86cb17c4852d014b3404445002018763ac52cc6990a68962b8203d3133656d3dae509c3b0000ec126b6296c01, 0xcc5925bce2baeb02b3f4858da6160008a91156c2cd0024755142c2bafc484b161dab66433a851a43aab14828717e56a548580016680177efcc84d2d0fafc616000014b6166c54002fc258d40436ed9e190962c92d6c9a7, 0x338cd25517c8d128c0a4a9ace8485fb628d00022a44579301c7dc805b91912a21995b0ddfda3b952001543c91c210dbac071f74b57bca3000aa166808792004033692aaf5db104317ebdda28fb8d0001e180a5b0b362a001, 0x4c435225a548c8c827a5314c121e16000786b616680100c02caebbf6be87c05800858f0d6c2cd8a8004032920acf3891c685b2d6c8719c016be405800002f26588172bb1516c2cd010018918ed550b66433a851aedaa03ac, 0x6d24247023b7ef2a40000a90cb612a11d59a0222280633922e5abb5a632b643cef9dca70f1d1e9460016c9532a6001b23668051a8004458a8b7005bc30152196c2cd002019e735f6a8269258ee8152de011e858b22e5ac6a, 0x2a728e0b8178590b0002d859a021e180623ad140500179d1a8aec0777d20070ca35c0da5ebb8c63d28c003c31d80296c2cd0111522280100c4240591d68afac9ac2c2ba05e03c808d454e51ae03372a562c748e69ae6a800, 0x72028764458a94dd6e3c579321966808002019e735f5dafac4441749687daa55b7474c60145f58a95139cad90e78e518001d80296c2cd00cf0e6ac2c0160520b95d79d0b0004d57863b16c2cd0111500080623ad15f5935, 0x3c6d4da80088a02800ad8858a8966808634b80cdb694d0a58764868a801a58bf96854dc1cb5351ac6e104ad4a9080000ec014b6166c5488a006163c9a6e0e56e3c5946fc0639a711092e0308276d2f1d14208580016c42c, 0x90cb616680823a019a2c07900950d40fb00205e2a4455f0ffa98a6295b21cfb3eb0003b00548d8b07410f000014b61668088a9114008061d90b18d2a24d0b81b499b840fc1a2beb26a54da9ac5718575311b563c87876000, 0x4c1942fc873970725a9554d134d7055c946000054865b0b340411d00cd1603c804a86a07d95d1d9116762e54e74c59acad90e66e779e36d70b0000ec12c02a2a44500d1a8f448b96b0821000006017e9fcec4c50800000a, 0x336b818d4f29df2b4de14a9ee8744b000916b72434d39dee7261cf44c4a8555c914ec52a6294a001192962859e937d51cf4000d31b10f89e4001b5b579a73bc1b8af52ce70813a69aa0016c00a90d504760964a8b34043e1, 0x6d707269aa100130e6faa343a0008e80a5b0b340400612cbb54b31a5c0da5c657269857ca50007d602a432d859a0208e80668b01e4025488b1507dadc3511f4008172baf2476096841506164a3917068f449309c185154d5, 0x8a92b664d3129492d542f70e11918ca1d0bd1f50e80000cb61668085ca02a4325495b1162a25f5b912d0f0ec508a16339d01dc7e954a1d5f14fe0d5419461942faa10e1268d831928e8740025450a7a233a1d834f8413065, 0xa3c52a98c873c67d9b5a623371917028563519de70ee12c0022a00a90c875468965393ba77c455b097d6e2548964750f0ec59a0200314a5db32d8d28e5c119ccda85a311913114a00002a432d84a897e25acd01047403345, 0x6bebb5e72f32aa5a81cd3913505ead40a09d00a691e30005e42411f23e000032cd010b96434ef9dca728f4520cb22cf436b336b818d2ed6a94e4a500023a8787600a90cb61668088a91140325f4a8b710ea8d9df3b94e096, 0x152196c2cd0111140334512d2022fc07a625288fcd3a600dc5e85e79ce714b096000b622280a1d88796680800cd1640407294b964334c0bd3254f52f23e78d8d2685c066da9d41a3cdae291e80cb22c8f8005b0b3400806, 0xa62b940548617ed329687d1208787644552cc693411f5c0da4cdbe31c25294f1e38a49ee8f54123e0024300100c13832c08917504f436b3c600263006996a60f9d1e6d7148f406591652800090a5ae4c2f11f0004750f0ec, 0x77a7a0191bc2b8385f391f001114e84678e490d368527b6158b78005b025a96c016cb17e9891daa0019668085ca02a430bf698878764452aa66db13572047a0a548b2de194754528e4740a500000c4756c2cd010259b2c5f, 0x126000054865b0b340400623a259b2d2d1201f6008bf8bf4c57291f80ec8509311aa0529a8b62a72b826341e2f8cd04b00000c4756c2cd010259b2c5fa62b9696c010fa2410f0ec0140048fd50294b80b7c5209c19430c8b, 0xaec645763695c0de51711f000258052d859a02000c8012647d4b31a5452c5703c0a6e0e5b4b1b68424c002cd00c47dafbf343e47c002cd0022403e814212efc2b11f000258052d859af24aec07642848b939821202e34093, 0x34e658774648cea144b000016fc000bc3962a5849800014b6166c5488a0044b0936cb12d2fadc78a645e495d962a580581421202c00006294d7df9a1f3220000429663447d70107a98c79b4d5b7ba7bca5000634a5804006, 0x16fc049bc912c2429b8398beb71dc3c5322529df9a7230658774648cea14050005664262a31e82ee7c292fa5dc0a50f996718c69cc320a626440009379202df821e1d80296c2cd8a911400b6589697d6e3c529431c8c3f3, 0x1bb2f6a03f99013d96625d31cb69aa896126402bb00800cbb1a7a2e80cde5b48c70009746ecbd126402a0083598fc223ac3a72da5773dd68410c4b0007e000463bbf4ba24c002cd5a447005800002b6222c5459a0287621e, 0x3223b0002d98c70e0708156b32c8c79910004d09abbd31e002714f64654b48e0ec0000286ecbda8020df800190031c3ebc07ec31c004809ec0292e801106fc06ecbda80fe56618e5b4d544b0c7a7263c6380001400441bf0, 0x13e0c698d0009c0a8a0591cd846d0da000238da1b400037441cb86821b4fb0001c28b9ee9c26d3521849e30010d5ac8e134e0027b0110220006380a4ba00441bf01bb2f6a03f9a223b1b2c478aca688e01c0fb1b0d93a3, 0x8c04700e2a833242e2f44d34e78dbcb697ba10cfb0da964fee374779d298534c8e1b40012e8dd97a20d6600112705408b696aa259f820a9ee6d0d7d90624fb46d4ea9d69b87a87b606368000da9ce9a8c69fe91cee93f0da, 0x1b0bb9a30c70000286ecbd00220df85407f224c802cc00c974638ec31d0556d0116aa022bb0961b54e52faee5d8c343037980cda44b00001400441bf01bb2f6a03f94bab30498ec82a044c72da6aa258040c72014462b29a, 0x18e000804bd1bb2ecf4101002a598d3d63334e5fc8da90d506c25861d90cdc88e186a911bf4291d8001e010721213a1ab2590e03d7757d30a10a310ec000e78920da0000058d2967f2f00838067150251bd76a68d556d18e, 0x111a2a9d2002fe48380800cb857610b43f0f577109408638f92a8333018d39c935e000963f534e00000b1a52cfe5e0107010019eb0c7a726648f9002032ee5e9e81ba3b170aec21687e1eaee2130d4c70423ef18a33a7f, 0x541b04b000a174448e23288e071e4c1747f1c22bc665ff1416ca7118d1809aa1469e0e22f4794fc3680000152cc69e03f918f4dc1c91f2004065dcbdb01156231e81ba74abf06d8ae6bc6d1e33c231c003e10ca0987f9e3, 0xa681b2209d76fcd98118da00002a8880b21305c4b00800201a5ec602ea4d5a28da0002598f00a1bb2f4008837e1501fc893201446bb10918f11e2b29a8c04721f0cd03e5321fb696fa38421c336186c90507d9ee368d737e, 0x5e03740041701511e2b01ca2247005896002369e495d7f23758d19d3ca571b31043a701c6d0004644258f2d93af1c02d91631f10a1a01a6200106e8000154440590982e4722b44712c004033c1b1ac686681f2982361f8da, 0x67a5723637780e374005112388ca7cc34a4511c0e1d70b7664c7c6038242c8200088f4448e2322133e61a22e1c3488b544203905d8f48047f1c10307d5b231a301356ee375b48dd000ddc14a7c0a0795f891d724e0e9d96d, 0x45c674c136e74b178eb85d6b6c3d8c40798d20526a4e9963680000aa2202c8491c88e020008da1baf058d3f687b06c3e8949006a2b593461e368000da0154440590963c4722b44712c005e495d7f30d06ec4263467470904, 0x1ba00118a126ece48ce9591c2d5dacac223e000054478ac0722b806a2202c4b00845cb948e29607b1782eb0f80e4d27948161a234608c05112bc6e8000154440590982e4722b44712c020008061b4a59e0bc92bb0d1fb22a, 0x79cc68c100023a09e28531898b94b68001b4474055110164260bb1e88f1580e11c12c020008067925761a22a1c28b972d318ae3748fc072691f4d41d3902c34e088d828a20ced4857b2e1f18a236131930b6937d221c3130, 0x25a36c0f9bd19b5d9030009c32564b4ae538818004171b44746e9820154440590923915a238960100040313411aa223010b3ed17a201c111f0d19ea2ea90b94e080098c935274cb3ec00005511016258040060bcd305f15f, 0x1ba47484b1e0024d0e088d8fa6a0e9a065106b8d94f78691087096a45cc348241419ab94a6531a9028a639082080006e8da23a02a8880b2124722b44712c020008068fb200d41d38b72049a08d578a200d56b5cb4c55ea06, 0x45c3357281f07b1785105d61e4d04699a5104b63015b216704000dd1b4474055110164260bb1e23915a23896010004824243821f44791f208000d41d361e712b5ba143f5d8f29c1000018055110160204b4478ac4706d16d, 0x3ed05c6e90452cf388e93411aa20984ae40cd309790295ed8a98a1f5cabd030104000474604ef95f26298c4c5ca81800130182d309800000c02a8880b82e2586e90452cf38044478ac4706d16d23a4240087d11f0d22122a, 0x9772f62d9e80fa6396caa86e23740000102ef054b31a20e3680000aa224722b4470162580400163d05c848da23a374e09a83a6411879c445d5ac623a136487e349e5188000e0c7d00c02a8880b01025a23c56238368b6c81, 0x43f21cf28c0388d32b90c0000310054478ac0728891c0162580087d11e15a349913ca410000c401511e2b01ca224700580123a3758d19d782f24ae9910acea06e80023a3686245601544405896002fd8aebc152c40080b25, 0x8fa6a240b0f3ec1805eb136995c8600000154440580812c019a291c88e004821a861e8b8603707926c9e0bf6634300000060154440580812d11e2b11c2dad1400a2e8995ac3037011f1f4d44813647da34b1a33b541abd31, 0x8c042c6200120854dafc6343f2c9d1a653aeb148200001515a238dd18001a8880b0102588e16d268235444602612b90334c25f32e5785e2054c4d43625ca87c3031f2080000551123915a2380b12c0200334518092d6dc01, 0x40d1c0d11342982346d0008ac0056caa874631885c6040c0006e8c018802a8891c8ad11c058960100040316d26823544460216410a61c17466896c9040015311b9c10003746000a8ad11c035110160204b11c2da4d046a88, 0x870f5cf2aa86d32ca324555c11cd31952868f811da1986e310000c45b2310001ef0630e1773a01880000551101600623c56238070620dd180369e4c071f6644e9c0a84e054600001ba3006200a88f1580e001208369e09c1, 0x2f8376a85410a74c629b24206002714f9462d65ba99baad4606e80018002a8880b010258030c468ad9400bc92ba1580b81c8e0b65319e52dae01fa3691b400000bc92ba1580b8c00154440589601001a038fb3514b5648c4, 0x12c020030c468ad951f8da90c2fc81ad93db18e93cb21c2411288dd1880005f9ed4a27a8820000154440580812c0186234518036a430bf698d951fd2d2baf25090010ac05cf28c66ece01d62966d2d45b13d798c40c70843, 0x6ca022430bf698d882017c4c851e36c70996a286e8000154440580812c019a28c42baf24600011b438693bd73423680000aa2202caebc9424258040066e0e41ba99b52cda5ab99da68e325b9101b4000aebc918002a8880b, 0x96410a86c7396affcea03d7eef80700dd00031000bc92ba1580b8c001544405896010019a2a126cb4b46d1e56ece014b3696b6d45ebb8ca683865bb701bb1fe38264911124a38c16983680000aa2202c4b0061814b5a8cc6, 0xac794600da80f4b46238c1bb4d1440c66b73626e10329d18e33a821ba001445341f701caebc95b87de1a467952a0a3990300031005511016258008177925742b1e5718f5cec8c01b501e969a89011f47dcbd96e539ff53f, 0x7925742b1e51b501cd44808fa310600081bada57019394c5708e10b3ed028df5636f481897ce09269546e80038c5b5f62060000251416d00002a9a4b7a2202c4b00800d125a6cb51449848e0000154440589600205de495d, 0x7f4738000c080f4b4d44801f6575e480aa2202c4b008002019703e007ab96be3ffad6a214010b6c92f63a1ce3a87fc8e0001b4005e495d0ac05c6000aa2202c4b00800c7946e8e12a4f5d703691ba0000551101625800817, 0x9003ec620017925742b00aa2202c4b36934268231c3896a384ec91c33a81abe3679b14c41ed8150453cf0c673c75919a91c0011186000aa2202c4b57c94c4908ab35ac853ca7800376005441bd5012f63a1ce3a88180012c, 0x7184425b8a9a6916a6c46750490e31c7348440d0c3e01880006052d0154440589633a7666c28840cb6a319d90000280094f5b560631a063b20014445a29f1ccdc9d47ee53c001bb504fde3b1d429e0006e8c01b501e969a8, 0x7e8a59b4b167e2369ba8e1870b655440a18cf6a9ca5f60a8b8274868a112128d562872146d00079301c7dd2d5930e1544b28c915639a194770dc6d000002f24ae85618002a8880b12c3106d4071f74b46e91cab6f5c709d9, 0xa2202c709bb40cf9a230dd41d1d08e0002a08406e800868f54cd8da0000040b95d79202a8880b12c0202b0c423a3698d19d3ca48d6cc638703840acb21f6849bab70b1e66c62000188474008172baf246000aa2202c043d6, 0x18101c7d952a5a470eca068e91cd402af9b11d80a00041c6e4ea3d840c0025ec5a510764003987e2c688e0000154440580179257462109454c680309633ad5c6d0e163c301b4b7e6ef01c7d95202847239a0e1c14ac0a000, 0x7fe86085a19000bc1c0a18000474ba9002bae6115210000dddb4bf17004748e0002ba02a8880b79200462109454c780b89600cc68ceb571b43840a1726a47940a000028005e495d015444058c42128a98d00612c675ab8da, 0x93044e594f74ce6d25c4958325f1272f81e21c03800090c66c96c8b92ad36a417c49cbe07887043a0000a00aa2202c70bc92ba018600010103118f1092385484b01780f4b47d9d9420b81b4be32d06a11535725b22c1eaf8, 0x23901c7d9523514b4eca104334d02007069b160511b04c21000000aa2202c4b15d00205c0a006180021e48c463c4247091c2a501e3e9a8a5a3ececa105c0da5c616890c8aa794ef4334d10e84073f2012a10b2a64d962c63, 0x958d341e86d1fe1c00000a80e3ecec8c0a5b2028880b792310848012ba101eab6977d4e46d014454c780b89601001a432104a9505c61ef2d13ca6983715f0343800002802a8880b1884258f00102e575e48c012c020030e1, 0x15444058017925740b8c463c42515014080ef9ea8daa72da438377704c1d0691d0a410863ba596ad3686b4a8c4d94c2814000301e480aa2202c621092ba004203bea723680a22a12d01c7d90b8fb20296bff0e1298e5a41, 0x26d18c62000370425acb75366fdd1db0b6f05e09b0b90a8bd49b0009d68147a4e76061189b000a334a4230460005c90939060ca581eb3888914e98c57890980620007acce14b07000002a8880b12c0198d19d6ae100000c0, 0xa68f5dd1ada22118e384b729a10c9b0c4000a58acb8a6ec548000c0a5a1f405511016020483756e066db4972425005b281412c0040307023ae4183382188a581ed3163cd5c51457890f5e9a14d4c13325ad0d086e8dd0ad9, 0x18e41e5dcbda98c78c71b43b2e28765395d86d000534a6e0e6bf2dcb00bb0369993c7134ec8000e0fd29b9a78aa724da0000283000551101602000b65a5a2403ec016eadc1091726d266c200701884769cbf8704549d5909, 0x12c019a291d028300009b443e851f9a9620040483cbb97a63a9a1d9a6e0e6bf4465b91557086d3a4e6cf1c573c27640000aa2202c0409600cd148e8c0002e28765395c27640011d02830005511016258008066becac80101, 0x50116224a6743a66636c4e4c2840003f743213d0e8000f8ced0c8008c72ca98d8188ca08e94672e87e2369997eecf027a1000005005511016258008061887658d3ce41b05c620006bf5d50fb4577e4750680001544405808, 0x43efcde74171100050824b1dc5d054c462e80000a00aa2202c4b0066be87df98c033ad529caeda62f3a0b88800292c773ef96e2a633c5550490ce91777845d0cc9863080c1fbce796a6e8ba00033b18cd11bb96407d08288, 0x1340500551101625800c384963ba5b8a9a6936233a82486f6cdd00002802a8880b12c019afa1f7e6f3a0b89a180004ceb54a7242d76d312e897e9bc618703ba33a82486f6cba00001544405896028300ceb54a72bb40335f, 0xfa241b28c40154440580196f1611f90b26b2c9df463212b6a139e70003100a0c001544405896010019e735f43e555f991d2e8b81bc9baa6e0e6769e75da03e9883d90e95097cac6989345ec5d8a73294428b9705d000417, 0x1b4d5d0e80023a5d06052d8021f4480c402802a8880b12c004f3d34510d6c741358cea0921c637b6b64d0b1e212e31150da0808400011d180241b280aa2202c4b00800201a230e88e115d6e5318691417284e1d00006052d, 0x36003c272e5a6214e3090b46e001081741814b43e8906ca3100a00aa2202c4b001a68a20fb8e88c71c09aa8201f1f10e90943cf08d11782c4f611400003c588b10000908f10f0002e83029687d12002a8880b12c0040322a, 0x670425152100005d06052d0fa241b28c4015444058014208a11ba2a77c36a9c90b081331080001814b60087d6ca050055110162580090946ee8cf2d392173311b80023a30296c01120d9405511016258040065b4440fc470, 0x71805421aee618d9698ccc04e5a46348620809c000c402830005511016004ba365a5a2403ea1043e15884a2877c3690ed392161029a4cc080001143bc52c8a0003d6778565140002e83029687d12005005511016005083bf, 0x43a0003e337420000055110161014b008634475bcb693823100a0c0002a4a1a3be1b4f8e9c90b04ec7863458999125b2a6431c5d00004063402a8880b52d5d8620c001001a9a22578d218b84d3a82d606300023a0506000a, 0x7fe8f298d345105a4f1c463c245596974000c6805511016a588ed76382050008068b1126c0a4919a990d131e82e5a013a3c0001018d00aa2202d4b576028019760086f23104b001216d4ccd92dad63364581f2988426c548, 0x4c31b50e800b035fa6c531a90030060001800e42031a01544405a9623b5d80a006120bb29b8c412d4d1444461555fac053133278cf0c4d4e48740000aa2202c20296010c688eb796d35d80a0c012c018ba090a6e0e57621d, 0xa2202c0400123a705bcd766d25d10ec34336251d09baa7242ccc8c65dd16224a648da6382131e2d025000174080c6805511016a588ed76010de462014180258008061214dc1ca1d0189246699baacd4c859998b112627264, 0x7800508398e18825804537072bad770c66d2de4801019772f45557e5b9522be9af3c6e6cf08c7000c96adbdd08631800040634a586000aa2202c0089418ef0219bd9a98c7a9bb697bb56d648940001018d2961880506000a, 0x64a63863b796d356c632d95dce8e9c8c6000004202960154440589421231e1ab1a7acc94603c002841cc70c412c018801017143b25dcbda7242cccaf6a90bb8fb8428cf1893f8c70001018d00aa2202c4a10952cc94008c0, 0x6f22586209418ebb0271686a642ce39cb268665ffd317d521e5624d2e8000cd92d6fd5ae280ec83524cb40004a89364b8ec0014e6259546a666c96c5014413829ae518e0000551101625084840634a580a0c001000483bc0, 0x382424009af7d55f14414c8b1124d12613e46bc001741281018d00aa2202d4b0c623b5d80a006010258600c46f231d7604e2d0d4c859c738242400aea8a65302f9a27de6bc0004063402a8880b52c3188ed7600c05060008, 0x3ce8dcd7800080c6805511016a586311daec021bc8941880506009600c31d7604e2d0d4c859c726872e4317435f136272722e8000ba0c41281018d00aa2202d4b0c623b5d80a0060102586037918ebb0271686a642ce3934, 0x4e13a9cae52e74c4138001805d2968c623a0506204052d004c14c66341f405511016021bcb69120f8db29c1128258031c799809c27534510b96c35318ae72c755516982b45f827000599f21cb0005d0200c623a7044a0c4, 0x7aeda4d0ba33cb4e43811d700b8085d4d45d331729bf51111a428401281c00011da6318512d99196d305f03798cac628d451280009492e0800006000aa2202c4b00800c310202961283188e9746ca240d7d345103a09a9c7, 0x52c31800001015444058272d40506052d0fa240381094504758f4016ca3844b00800c56c56ae5a6214e2bc481446c1300c4000c79173e13d8b2d748ad00030296c010fa241b280aa2202c1396a1c20504b00800201a93856, 0x202a8880b04e5a80a0c0a5a1f4480702128a08eb6512c020032e537f4c4b489490d5045fa513d42500054d90a1004a0940000040551101609cb50141814b43e8900e04251411d802d9470896010018ad8ad5cb4c4b9bae, 0x4e5a80a0c0a5a1f4480702128a08eb6512c020031352611562348847e99e5b8bf0003000553418d4e44a09400002a9a001a2202c1396a0283029687d1201c084a2823a258040061288ba4354117f611a65860bc2500010b, 0xa2202c1396a0294b43e8900e042514365128a20858c61280000080aa2202c1396a0283029687d1201c084a2823ac7a00b651c2258040061282fe308c6a634e572ae92b67b04a0009991858d5312b43180009400202a8880b, 0x8724985d8002568445f80063ce54d08880529de2f85210814eaa531972fc6020826b6d1d7c884000140f2b477e24744a000015444058271c23004b0080034b44807d8021c18f109128d488e1723ca1c0000c01894e40080a, 0x1280018f1a89ecda5ea8e11100a5ca9a1129114425395aa6556b46517e9b1ca242176c2c4200063c6a27b3697aa385ca9a110912c2e995188210004451db1945fa6c82ce523ba421767f893ceb188000b28bb2c74828bb96, 0x162581396a00c0503835f6346d0e0b2b1c2300040017c6da57022e5d94e4013a38706840100010831011802004000d408480ec7a7b3697aa384b5088052d54d09a08a91b4280940ba4753b9b00a414ddc8c4000ef1f8959, 0x7fecea988033c200c0048080ebb1a310b38e00c309998aeffe9880300002a8880b04e5a80a0706563844b0066bec68da00818000a9b83961ab81b4b7d220bb1f08a238276400b5368c66d9b2dd19b5226c14c10800005511, 0xe0d7d8d1b4382765958e118002000802a6e0e57630d7c2529703696fac7801ba32168f1ffa88a622a8f080200002a8880b04e5a80a0706563844b0066bec68da00818000a9b83961ab81b4b7d294bb1f09d922021085c58, 0x758b80079686d263da9b7d216440e3bff8b07869888400002a8880b0044244b0272d40180a0706bec68da1c13b2cac708c0010005d1d39216bb1173e109ceb05100f38ed3699134a62ffc018000154440589604e5a803014]
private def sub_c_0_5 : List Nat := [0x6346d0ecb2ba68a21b5d84b0c2f4c10030001c0055110162581396a00c051afb1a3b2cac708c00020088480310912caa3e38706840100000602a8880b004424380272d4258030146bec68da1d9656384600085d88b9f084e, 0x3b2300008845d94e4c3ba31080000100aa2202c4b0272d40180a0706bec68da1c13b2cac708c0010005173e190cb81b4b7d63ce8c85999a831f626b7e0072362c5564c913a1c5371080003800aa2202c1396a12c0180a35f, 0x124bb11704e5c003cb436931ed4dbe90b3324422c467510a08bb89200002a8880b2121c01396a12c0180a35f6346d0ec8e118002000d3989655063b53870b80492da7162480000aa2202c4b0272d40180a0706bec68da1c1, 0x402a8880b12c09cb50060281c1afb1a368704ecb2b1c230004001212249d1d392166657622e7c213a432e089a71db49344a8f7627487aad4c54457c12400001070015444058272d4258030146bec68da1d965638460008, 0x382765958c0010005a98aa5d8d19172ee5c041cdd19ba6e334a600cb000300008412402a8880b12c09cb50060281c1afb1a368704ecb2b1c2300009a8897088c39548706e96d2d93054d14438b2e761a4353153d35855000, 0x100000150b56c0be710066a6bb2b5803000018055110160204b0c002809c7096a0e0d7d95b1a3b26d0010840194e4859995d91f514a2e6fb21970110a82dfa2c003004000420920154440589604e5a8030140e0d7d8d1b4, 0x576fc801a1f9c4006bd4bd3160288e90077e028000080055ea5ed0b56c7ec07abb7e400caaa1f3140fe710066f2a5aa000a652bb698c5790f2e02b92f95cd307100a00000595a1f77eca60b80a00000817ce2634675aa083, 0x62a47405cbc200fcdd121f21c050060006592dc0a00000542d5b1d758f2265a9d5018000012bb7e542d5b03f9c4b1cfd98a00687c0548c90802c4da967e6fc298aed0140000150b49e0bd5d80123a50e133aa21c02c00002, 0x212c7a85ab680ac74380000040bc00ba381459c1380000542d5b0065773881c82f896f2eb5bf200275c0657a842020699103f07625a85367cda5c640623a03000002a16ad8032bb9c40bde59d7ad6fc81fac700321006053, 0xa85ab600caee7102f7975adf903f5ca288298920000095dbf2a16ad817ce20020180544b072f2c0602763d05c84c216aa0a50f8701082ddc600a00000a85ab6002476af3bc108000012bb7e53881782782ed550f967, 0x4c030000002a16ad8032bb9c4f2417bcbad6006b2a407e40fdc634263cfc1ebae51c214c538a225a300000017920095dd650ac48d4b31a2c82a800002a16ad8032bb9c40bde5d6b7e40fdf82e512414e98cb58af12130096, 0x1060006031a00542d5b006577389e482f7975ac00d65480fc81fac77ab5362319a03e6f5793157e014e988a296b15e242601880000150b56c0195dce27920bde5d6b003595203f207e301b4b097e214e98bf01452d62bc48, 0x4aeeb2bf27920067150b56c9004191d154425152c77aafc6a6b1a88c6680f9bd5e424800002576f267150b56c006b2a407e42585510945420c4180000c00a85ab6577389e482f796004600c425a249f808310486ddb409, 0x7150cc1ec832f8f1db124412a0dc1b80000c00a85ab6577389e482f79624896d657e40052008323a2a884a2aad6a498d096af4bc4ce8146cc2580000205eb1d5d8019092244b19c6042580011d1052f25c9433390984b000, 0x2128a84b16452c0524236a49e942afcca488050000010140095d88323a258b229600d42d5b4e27920bde589225b595f92401544251556b80f1fabd0d35e20517805306f20c7097ca70f1c4aa4402800007c7f1a42540011d, 0x9c4018f78c0814310000313aebe962a651800000150b02912c052b6002f404a895000aeeb2ba0a16b02712c7594628fd909463022463d5ad64b57b4890da2540000a80e0095dd65792fca85ab69c4b1c00a4090420c8e8aa, 0x1140028d51c2bc3a00017926438800001014f24012bbaca2542b2c77e542d5b03f02912cc548494d2300589b52c15d4902f9c4018553f0a62bd2792181cf2b8f40a296aed46300000542c0a44b002029e4abbacaa495b02f, 0x98d5884a80000542d5b0148966282bca657602a03c7e002f26b2a927e40fc17ce258e01a4248c01626d4b0950ac310550c67e14c4aaaf462aec1c0d6b2f8935db4934b8308712559c0855bd8e61143a0d1bd2ae0bcdb682d, 0x474010140ae22abd4ae57602ab2bc9002bc685ab689662a534078fcfc81fce258e019d84dc2f8935271f393121c73d316b4ffcce8c20000080a0571155ea5750b56d12cc54a657602a03c7e7e40fd638e79304bd26b9a, 0x15595e4801114bc6bd50b56c0522598a0af01e3f3f207e0be710061842a884c3645429cf856b25aa597b4f206e15c0008a00434c4a8140af5ea572bb015595e48015e2fca85ab607e0188e8c26d2555a64f228ec69c60c2, 0x6e0dc000017920095dd65524029f950b56c0fc17ce200c90225ca6314b846056b3f205132814000b152fd379a405000002576fca85ab605f38800806014f26b2a9202912c2b8c01887e484a6586d3b2b580a000254012bb, 0xaca849491920282a884c36ad6b862589212c4b4b22df52c71641037908da927a5078f32922014000004012bb7e538ab2bc9014a48c950b00cad81f82f0282a884c36ad6b86258962c8a598f11c1c224896adf10684978af0, 0xd2124600b68a26df82967e615c00002576fc81ba1f0280be710276ab05c138000280095dbf2a16ad817ce2002019a98038960301387063d05c84c2116ed54420297180dc0000a004aedf950b56c0fc17ce258e004033c9, 0x100000a00a004aedf950b56c0fc1b96a0af5ea5e8011275008039000200001057af52f55dbf205e05000d0b56d3880300a07e09c062e1ad656c84b4541a4000080000542d5b01404e030fdabb7e40dcb521f0140fe712c7, 0x4aee85ac79c4ad9f903f014050008393f662801a1f0112124600b68a26df82967e600400002576fc80a50b0020e401a1f9c55ea5e80823a401f980800000abd4bd0280228580107200c052bb7e4ad81fce200cd16bb540, 0x180022a44522cf244808f5aa018d9008a1cb589a013212028580290160015f0a37880280044522d4b6362d50074380400088a00d392c22680680180088ab5401d0e00c00222c5f1db15a328020060014326c8f400800006, 0x3387a1bec5852c4d41fbc80ae0001f90c6c0d1ea603f000d7da2d7507e00000cbc5122ba5cabb58e316234843d04eec0c884a00dc0010c17ad15a605e04e00000cbc5131662d2bb02800000cbc5132a253ab101a0027b00d, 0x9782b8060701060fc380000031165e2898a8b70574b90dabb4021356a87a22c4493a020c000019782ba5c86d5daa24062bba16b1c62c468b40e64219c3d093ec0a509113289d827aaaf388b05e0fe8c5c31ab0e00004d088, 0x3a020c000019782b8062c706e26da652206e001689b869815c000010280365e0ae0182204d0277620dc2bc07106a59c3b7d04e0000080c9782b80681404e0de22a898a8b725cbb11dc15c592d5a6ef21c987052c15c00001, 0x195d88b027108df4d09be6aadf29c9700835bc492ec37e34441800003248454974fa14432c931240015f0a37982280000d2be032bb0141c358dce37c4426a4cfa311b4d60420000031165e28915d2e4369247127a229458, 0x15c0dc0602768eec5a2a8988b15042ac15b94de872d50e00000081401b2f05700c0bd01c3829670e57c2b837106ec5a65220fede41b8000031165e2898a8b709a13510601a9b81480e1c14b3875362b80685e9721b4afae8, 0x3f41c00000104e0503e80ca4623d18a929c40345f4bc5122ba5c86d622848b939352cbc1b15506a24082bb4c7f0ec470a2e6a40a2be539746e84f60370000065e0ae9721b40602706eb88382bba175a01cd5504e00000cbc, 0x5120340a02717c1f447ce2a46a4918c458a8b701b85e80e4d09a85769801915176762ba441d391086fe290920c263c138000026fe24c523d01850e239124000e816f8b02100022a77ce8470c020e1028290830011c239538, 0x4eb2702fa6a6820a5978fa31a24c0002019220c000018a91148b554a794ee2f9346caac96e2d5a1cb5960ac28caa0e320375531c485803824424b500a6aea6dc385e000c7aa650b014aa00ac3806e0000080c9732f0368ae, 0x9c1270870d627e260064b98b24e0ce4c812a25a80501a07414553410bf41e61226838e641709c680d3aac02e000078df1c67102a80001e36207800096154258000099fa2a8000099f8258000099f42540045c8df1dcce1e8, 0x5c15cdc12f5cb21c270570003b62a2c14e555057289248e2591d7c5b921632a524d8a1a49ce94fa0ba4d25353b1c624aa93d12d25528b05c001294934b4a6076c650c69b09a22e8a8b05392c24c91c5298930ba95588922, 0x719485a838e3191548930000062a44522d5122fadc26a210dfc52124196450a29e2270001169ec1f5151768a80c6011fa2b642e38c586ca5bdde9bf8a418449800003152228838034b63ec800112056a9f62694385eab2, 0x342de5d1a2e2174396ead53a0d96290930000062a1160113d83e8934628a974d50a98c79d8b875cacd9b49a10cee8d173e12160a0512dd6cad3554c5f43819c000018a91148b4f60fa8c5151761262709a3655b8b54142d6, 0x5b919484d3350602a3254c53665aa93200ce000008675a31522291604f3d83e9b8212b942b04e1262a9b2d44108b709a8930000042b5448a4211df8b7108000ac0897ac2dc002d5014b58550008a91148b55052ce1d9b369, 0x84f1d0709c93a8f80e71b90100008b05e0ae19c021a89ec1f44995b454efa010ce1c34e20531e0a4ba42b8003513d918c5488a424dc0565ca2a9d184e8970093dcd22d424c000018a91148b0270ce24e96c805aa4d16b2b2, 0x366bb9a9bf70846662e46231a19c0054c43ea6dafd520bc00000bd47e12c42b8009ecaca4013401600000916016021ea3f0962020000018a91148b0270ae576038fba5b1b0042b25b8b5484d335ac2c258c656d268541c0a, 0x9a211932ef174134000012164582b80804e634b0c5c1446644233c2689a92195791c210003537470085b8009cc24c498009d139d57093000e1ebb11688b1508482701015d6885e1546e1edbc22f10dc4d0e16f2da46399b, 0x4862dc000015a245a58857011152228272121785504d79c268770671084d485adc6a95129e44b5da134004678b090c420007850dcbc06700045a22c5421209c040575a2178551b8962e1ebb0673a824c5bd39216bb1f784e, 0x4600120115b1240000082722d2c49a9348be2deaa0060161342b808180c7a0ba225d2d829c85270e63e395763a024a2e199462270490000aef0833978134d80c60932c2635ec45c332d54adc02180000ea08445874275c49, 0x893170f91e80ee8105b8000031162a0925b95114480b09a4582b80804f5310f85e53643118ac11a35481444b5db4f1aa10b3326fe2e1f23c7139313fe0ee8104e0000161348b05701009c9a0068be24aa605e536432a9190, 0x84df5b4c1116e00000a625b8a24f18c618e324000015123b256a8c9e12464fa7a18e0016130d9da3fc63000002a0ca8a856c33a84f8b8116f60620000031162a2dc513170f91e80ee810610000031162a2dc5128c468999, 0x842df78b73a119e2c0844daa14612423325e1b08b414227c0fcf71273a4e70c4124000471ca188000950a1142000008576c0e1ebb4547de2dd764455b951258827892308cc8c48c898954aa88ce2106047163c324f41b0, 0x2a0c509ff16e0015f9e6142001213d88166944e0000031ce3a28355f3a84900022d2c4058088a809c2689c12505c770c010842dd195b8041340009c01613404116124d54adc021240004e4458a82496e00b09a45a58808, 0xaa46e4ae3d82f0ea4670ce000004ab9164634f17b0a11807be1ba0e7aa6e0274874a8935d80ce00038507437192001fbbd71c06e470be016e00222c545b88c42b9538d4270bc20e77c4245b856180270000a357cf4c60000, 0x3de108d834d18c3fc711e39d898a78c6478ca0eb1cce98c3a069800a5288c740001d838aa0cd51c40024b97c39a229ac5701c400000827aa4d5e9e19c5ec6c02fc832f8934e6b6295ae9a77d701a60008b0b76d268464be0, 0x8a8b70494b104e7504e1d39011f4d405719cc78698e140c839bea427b06844596034ad744e000002134ae80b22c4251531e80e0200b8fb88b1516e09296209cea09c3a642cd41579011f5188577aa369b48e083ef6069b7d, 0x1f64d04e0044443384d083814d7e015752d5348adae509c1340000622c15c05bce5a256d1840219c0014b53b5da2700000b8a91148b027962134aec071f6b704909ca981594d8d340c1340004d80e4580400b2ba05c7dc45, 0x1ce7d68c0e500000622c545b951141a6c0c71917daa91b23d633c589d27a072c5c6a0934710003983646c800002b716ad0e5acb05c6c65216a0e38c6455234c00134a6e0186700000202c0445488a4582b84d52d4ee99adc, 0x8a8020670d3072b72a2289a66f25610ed4e5298634ec90e950978e21cb190740ee3a0ffa248c23d0a14cca4d9d520c7505f0c53387100064ccf0b00ea00119e2c2851d000000d448a8aa62c1e88b89365528c9e12453d4c4, 0x9e125a629cd1cf478930000031162a2dca88a2699a831d0aa4771d07fd124612853333a87510223819032c1a1d937e56aa39baa5535cf0246001763352aa470004874a89364cd9351d282552765473008100000242c26c45, 0x9782080038d5b9160744644c4b16764f504c31e27127000aa4fd0eea7e3940000109b1162a00819c34c1cadca88a2699bc901642c711238c898954cec8b0498329e304d21d2a0e51c400000a625b8a262741a1d831e56a8c, 0x22c389c68e524e4a9312c59d93d41344e1d831d5ecad92ca30638000031507295388ab72a253304f19141ccf55e4aa0bc27804d4d62a1faec350c3552230f08b8b2009e4a80000104effa9fb46aed548413ce254000410ae, 0x9baa5535cf018400000c458a8b72a21531ca38a323fea7ea0c1840299f339d081a3fc619d23561743880000188b1516e53304e9880d4026ab530cb29baa420990354a783880000109b1162a00819c34c1cadca88a25e480b, 0x2181fd608d11c442e248c24c4aa4934671d0408ccb350ca78e439e84a893655593519282780080011723c27f20400000c451a31256090c8a8b72a2289a67191ff2831d0a14611fa9d4665159021d41943241a1d937e56aa3, 0x40404d577389639579193b568c8422c26e78a4c0fe31c538ce00142d27ac058f5d5d08051961964c9bf4a031c000017a802c268009c4aee99d3bafc02c0000122d1162a008016135e48ce5b94cd44d441a60e463ad1, 0x9193b64925709a33a914f602093250ca58fd3c5330491a6f84899dd8af2d98acf77434f0341ae7930260a22747c684928e27c6516a917d76434c00517a34414710005701a0340002a083069800092540b60490013d808010, 0x91914aa4a894a0d9d07c9a3d014628886956d40a488600000685a4f57724a4ca5053b14a78c469229e8828000272948100058eaee9124c94928678be162a3a00003ea78388000015a202285ac790893c17ce257645813957, 0x8963887440858f21065cf124c40882c522181fd18d6b4a154053d7435683e4d3609126c0389673ab4e0938002524dc930000020228583905e45968c4b1c43a2042c79093895d8271370edf80cb2041febaa313564146956b, 0x9ba218000015a202285ac790893c17ce257645869c4b0723887440810d4cdea36724ec541356b9432243fa313d0670d5d8170c28d2811e99434c0053d1470005180000202017abb9c434c433d4a66d9e23296a160e48b2d1, 0x62a34df0c893d0671a6abd19c001173e192e34c00364812fc06700000202285ac790893c17ce257645813ad11a71563253351221a460ce9db4887449202293250ca5a7895c248dd4de77611ba13a8f26b2c0b7b0388d2a5c, 0x90893e49257092d4de4c078fc338714824a12649db151a6f84be48993660016b641bc0b4000013c47a0ce3b433e0b5a002d000004042bb9c421817ac5092d4e03c7eacaf2685a5758f21127916896970ab84d93d3c46753c, 0x9a3f84d82d0000044300805f3888b40819c3a29e0ce000005638de1374cc7402fa16c542757c9a43a0000017a82b84dc8c1ba3a0001b81bb2906f0002f21208d0dd000006093647a833800001010aec17ce210cb1685ac7, 0x17ad307f00058f3895dd0b56c55e464bc0172118f417580424ba8c7137488b50e16bee76a937d052685aa8c7000aec6e8cb18e4086e800943294ee8e80000064649e4fa338000860100be712c7a16aed6282d19cf241cb53, 0x2af2306e89b1d05a9760e149e0bc138c70bc3f9d1c9904a941f7add73a440638000020216382d9c542c1cbc910c1348b48457655e460dd1363a0b52ec04d22470a4f05e09c639b70bce1dd18253b0bb96e8884a0df665572, 0x92495c16ce2072f244304d22caecabc8c1ba26c7416a5d809a4dc89104fc06a902778468c4927000229b1d70234000b855d1fcf71be4ca240408001704423f8001cc1aa3540000101138a8583979221826ac722d21016abb, 0x4e2b8413f01ab232bb16481240a9e0dd1bc1398a8d500124a4243b7782288d0e13110d671a4455aac65f8dd000004042c705a3a0434849c542d5d9167920e4ab84d9183744d96a5d831c2712718e0000080858f42e4224f, 0x90893e4925719c31c168e805eaec8b0de21226c7096a8141398a8dd0d038ab2a274b8f5e719a1012e748100001252c048000022180402f9c4b1e85aec62b12c710dd0000046380858e0b47450b90893e4925710c0bd5d916, 0x1d031c81116a1721127c924ae3395dd652343851502f04ec56aa53c0d10260a22747c3e40494573a5f4929a1654229f1851aa4edc7c800a16b0163c087aa26c968052340027150b57632e789059d912c8280000202163d0b, 0x1365a84555d146da4b80e118f3888b0279955852834c1f0179afb876faf718f1470ce2102f000ae0d309011e9943e400001010b1e85c8449f2492b8ce18e0b47408605e4144db152d43886ea5c1f338c6e8000020216382d, 0x91325cc299c3d11e2c08584a0d0078d5d05a000042c7a1721127c924ae338168e810d3895d8271aa4086e82692e0144d96a1f22282f0feaa4d7e0397c8fc1780000858e0b474102a17211278861ab2492b8ce1ba098028f9, 0x5a02017ac7a161784d98a45d12c1cb151c41780000105a2180402f9c4b1e85abba774cdea00b62b5f01cd6b7961780000101142d63c8449e0be712bb92495c168ce0bca5a9dd337a802e23455af8d9e78a6662b1981326f, 0x9109406e8000020215d82d026179d882f9c4459ce8dd104fc1bea9b2c841cd0b551ba000042bb05a04c2f3b173b5d44302f22cbc1c3b7d11068574c0a0a43740000158f42eaa53c9193786a80000312e5315791831c00001, 0x49e0be710d51bb230572895e1119b3b87277149284ca9112524d0fe3d0960e045d19d1452b4c21ba0000080805a3555d8130bcec5638de10d21017ce2a173b53a03988cb15448cb2e715c6e89a1c30edf82e90ee6c0f4449, 0x9a417800001a760218884d05a0000080857742d63ce205e218168130bd5d4638dd52d4edea00b5e00e6b5bcb010000042bba16b1e7102d18e04c4302f1ba8bab5c4c9a4eb5e48dd000004042bb05a04c2f57510d42d63c84, 0x58f389654468aac541f926ad0f202f0000035ad17533a76f51c485e88b150122dc078000123898a0090001cc0408056207c5bd484a812b57eae0b30354e4340ef36c5fa7a43303c1db17c014654120920982400142c17839, 0x10cc7884a9b778d84c68660002a992886000b504410c5ae1f000387105091068660000069dd337a8e241685e89742e22c544e40b96e48590e9482f0000020b5ea533a760f02f4458a80916e05e000005ea533a76a58042bb, 0x9031cd8f0dd7087d84c1065366f99137c0a558e990d0000e12929a11ba001779060233a6bb2715d83fd170d0000b069bb6518c318000010bc021c9bc988ab0476c5409912c2e9a88cb1727b08f4d819a3b87caecfc06c907, 0x20c4084c0002055314d9020002a99131e0a43e1c253237d58dbe1020000c46e8f8000d903e1d39ec378000010bd1140439305c19988d3c18c3b62a0821a0340000017e14f1e4ac25831953606b1b24886852311e21a3e9b2, 0xd648868098aa4d5c6f1061f91cda288f0cc001abbc92e260d910de15548c813608e23b86f0006c842e869d368ad227b3b1aead1dab8886b8b5c8100063d05e1235b11e3e0d90de000489e48dea4623e3e9b29031ccfb098, 0x2ae0e42f0000cc17804445a16b286a898072319d8b157208b84c00088b38804392134385a3bcd7e0318000019c4aecfd9578902600006657742d63ce218e198000010bc02013c458a83b5c9ac15840b833311a7831a32a6c, 0x52c19a91c010fb54118a125e02144c0e118ec7a053d734219800352a71028290c7000b1dbabbe33613a69098000ec4dc3f81c2d4a9c40a0a42140008507ed14aebb1aceb18330000020202f066130b1e400068bee4c47d37, 0x63c149bed323420b40016708431cccb4a5beec4638006aad4e010c7000260708c73363fe0604e130001c03d937031c001c263c149c15323422600007c07f5484280000217a872d558eace2a0088966a01cd398be389c98ae, 0x88a13417ce257602013866aa42083e03f68ef2033000762d144dd220f80017307caecfc083d8a0aad19aad4c536198000010bc02013ac7a1d15159ad50ccc4416d54a78e4de489010a209f857620f629760553c6260639c2, 0x4ae33817ce25760201384d0cc0380824c943294744f10ca26d70b0e09242168881a781a1d5cf744ee1cc407ca483f9e538023c6ac1080e0002ac32ba0acac143e4f72110edc811d102001678810f8000074f601c0000082d, 0x63d060413f05cc41deebcf6aa6842f00000209c16c45a160381c85e90893e4925719caedd8cf118d11a9984d00000416c4505f42c0744b0723882f48449f2492b8ce57693250cf10cac54138000020b42f445a1721127c92, 0x300958098130000d87b3300260028580c02129009ca101d24832a5703a89c06000a2e4f00700000202016c4557742e7100e07209c2685e52cf501fb45acb598040000021341382d88b42c0703905f3895d80813631870d4c, 0x622d0b7a94ee99d7c0172112783c9240852b91e19c28c2702d0008484cb5f04e00000d3388c02222bd418a43a425814a12209dd0b0160e69dd7c52c93e7111daca8484caf00792492b81d19c19427497936b7db5058, 0x52cf528580b072022998c521c9424413b04e6ad27ccaa775f017b5f79c1250f95513505c5eb2f41a0b57e04b043122691dd912b7c2c48f4ea95a4f4c44ae084000014e8998108a38af1986557228287943031728300bc021, 0xa169d1334928ae95c0ea7d9c689c1080e8b40840051726208400001a6602222bd418a43a425814a1222b244627742d27cca0160e62ad3b52d3888e81304e6ac10ad12181fc43b6005a87c6fb2778e12c0980000321222ce2, 0xcb19a44c974de670c2c780b0d0078d5d0180000080888b42e4224f7a802e99c4618a43ac0a509104ec060130734eebe02f04209e494c4a9a96016cd21cc89cee844936030000a52660b400445a1695c670270000062ac46, 0x8c2671284af8a2d0078d5d0260000082fa1712c1c8e288d155334578cc6145727d4df1e06285821c672c0a504ad221a04c52275467b81300000622d0b90893c04296a774cdea00b88d156be0c521d6052800c07924813a66, 0x51324862c46a9a43a695814a1222621dd4b12264f49b4ea09c0000188b42c1cc4b90893c1781389009d44c9288d536b5cd202600000c4505f42e258391c40324224f0104762606509d24a44c9787695e4d813512404a2173, 0x90942e25c614a12be2b82705a9e80ea570260308ea4c922a42322955333744f0735a348a1d83600000685a4f05f38a492741a511962a89289185284889887752c44e93695816800003116858398972112782f011120138ae, 0x120028e1ac07800000c45a160224244b04e0b40ea570260e40602f9c4a24a24bc8ae5ce309e24a12201b4f14cc89e3200e5069bd384e09c68154f89e54f33a374cf1cb2cc908f22f027ccc35e3000d800001512020a2445, 0x3840958f2e30260000411d5a362a1d8e8092e940980000203222d0b90893e7100823b12c1c81304e0b52b81d06d11a2acf14cc08513c578cc358571419c631407009a492e40a19c30a41c49b4917227c45b946f05b41e3df, 0x10209c0016477e0840000823a26a0bbcf03a0000080802651222ce201255c17cb69703940a000003116710092af232768089784000602f23b11a2acf14cd2d872cb821d0986291610441c09ae10ca13a50c3b87a385d2d32, 0x5e4747281d5f47e41811096609c411b9338d51e4d65812459a4b7813e0740000188a0be710e50180208e81401255e4626603abe8293cf2ce7e4184b32201863226f40a04ca04f19db2f08002122cb85a4d8a1af286529b7, 0x4985c90932f0c21c5943273280b40024c20f6297d0730c209c003ae2e6f241100000311404814044020099449c455e464844cd1914181d8b133d282709100740000188b38804957918051334644de814098082812f08000c, 0x58f3895d95791802e85ac08120da9e04e5ec02c0050b58138963c097ad0ee9e19c5ed225f083600000622abbacaf241780c9c4024ab80802640685c8449f23276c9203a9ea4894453b2bc0a2908c8a652ba959ba9701153c, 0x23b116422bba1738817a4f0180240981403a55c809449193b6492574f52454ecaf5211914ca959ba9703c89e0454f013882338bb64480b4c03965980900000622abb03a9300480c010475e4d6505a458b223110402c05800, 0x246308060004c0a2a4b8130000063280958f5129980823af24aecb122cc21bc09f08cd2e670ec4c00300000101002563c545b8406a253356447691b65962b55e488fa1c462361b21249d2262c203e0686dca901600000808, 0x58f1516e28997951009a549249ea48a628c89ad37ce93720300600000220804ac78a8b7144cbca88a7948464506a65029b9018d956ac655ac04c00001012b1e2a2dc011190a0283202aca76b9f8ca03176d3c6a804e3750d, 0x6e409c16afa8601dc2902f600058d0822000b412402f000b3c240b605a001678eb04e000fecf36e408800111a6a076701b6040000d353d71e074000014f49726e8133f8dc80a000040730780130000040480b9db4396a882, 0x8c8a0c0e9b69c0a7d2b46e0400000080958f1516e2899786e40413f28803257cad51d1614e8e73eb47805b9f9db4396ad444c519141a6b4df33c0a49f04008813aac03b374db4e053e95a370140004a49e827000e7c114dd, 0x9d6a5c060004d20762749649c0800000958f1513126f8c80740000101002563c545b85114480c95f2b54745853a39cfad1e016e7e76cbc27e6e40a4914f409e4949f224ab0104dd9c66d80ea831ea1ed7d8140000053d2a5, 0x34b55e488f212b59df9b21600a4060006083fcb50140000040400958f1516e144a88a269980b9db4396a80c970aa4e80e53f43ba24d0d600be99a20401800000808012b1e2a2dc288a24064ad95ea394ec5802824c104e9, 0xef10da514d04400004ac70104769188f962080000010129ce7a80823ab1e2a2dca66acac554458b48db29640342188481a0000040400958f1516e14420351144d335644740648e1a27427aa738b00519a50d58b48db2cb1, 0x288a262e0274e69880ec498c91b97d1404d60c03b8424091de9f921216c289104603a0027644e0ca09c0000101047404ac78a8b7299ab201962883a8997851080c8e3a13d539cb88b00529e01a2174363ec4e0413b1f081b, 0x5b94cd5900cb14512a228989322286a4e1cb2e010cec0ca3b24bc9695aa70058000020880580823a02563c545b94cd5900cb1441c80a629e2be82906164ab8410916042000008220160208e80958f1516e533564032c5107, 0x8a80208eab25b94cd44d4420251005c4b0ba1316acb1a1cb59e4ac24e51be3291889ca0e322a932d2e034a6065e0529e00b00002004ac78a8b70a200c03a02ce801a8b143405800002074048220173b6872d501047563c54, 0x2fc626288f10180000080958eb540350e05c07400124164b5623485094cc80d00000202563c5c8b06a27b00b8a80208ec5f9792e243c8e4be130800694a53d56ac855ad4ce37cb102882a9e19c9eed04e400c00000404ac7, 0x4200000be19ec5aa9128915d5526b4921a67893ec5108b4d8bf8c1ae12fd6f97b23208400001012b1e2e4583513d80580caa82b944c8503494e440d19eac8c0ec4ba6f4e4a40249a5248b53e11a6964f127d4f727022c93, 0xa1cb569bc884a7239448aeaa934563c5c26b3d80411d338084cdd7404c08a49ca09ad24a4b9e23e71469b0c1ae10c0cba385beb448609910e574108000029f53ac9d04400000c8891d3da6916a4f6809f08219269f53ac9d, 0x2d49ecaebe303c6faba3fc7c26e16f80c000005448aeaa802563c5c010474cdd7404c0896fc93aea6e26b3fc1155741680000202c04d0e5ab4de4728915c4d67b2c7010474108a62ba84ac7c026e30be0b82700000405809, 0x104754b38704041ec53018d4b7c32d746d2554dab536245758f3e36941081700000202563c5c0171609a9a89ed1500411d0189c939a62a1d23a442d5aa82b929c4ba6f4e413a9670ea888002020f6291a80d8d40b6690e1]
private def sub_c_0_6 : List Nat := [0xa6e38aa24544c49ce2e45826b3d80411d05c1105358f2ba84817000002388ce02f0780fda0888088002a20ae6020fc000360c20f0001858c40c02153806c002ba13a2aa0bc0000b0129ca872d5a6f3c563c544c49ce2e4f6, 0x1a33d52c9e24fac8db784e0270b6718b509a0000080c012b1e2e1a89ec02e2a00823a9c939a62a1cb5625d37a7317ea20e215c0ba0119b0926702257452c0f08383f088001b8c2f82e12400001012b1e2f8ae0169ca872d5, 0x58f1508e8aa0aecbc8496aa770303300023a4019c0570000200ecbc2000256ad0e584b0563bc92ba05c2b9724240a8150005e8d5c1502a0000069e19c65ed041485e0000040580958e01a2fd4429155057485034e2599492, 0x6c80a8004f6012b1c0411d14d63caea1205400005c5826a025639a89ed1500411d8b80302204d4be1316a81da1cb5a5e4b8582b0a379000d29802f02a0cd53014a1f708e943e9b85be030000010100765e100012b56872c2, 0x2129898907900002563806010a888000d4672e48eb879eca5ac5454342111eed637b8eceaed58352495093580cc000fd2d996f2f9a08520611994327e99c1100000b26b3d804ac78a80208e81a4c41260102a52ce1c1058a, 0x160922a3532ba5ec3c81e37cf81fe3dc371589ac07c4e652242b2308a94c2c34003c0028749211525d6aa7d4b2788273e108b0745e045001222ba24e21ef847487c00000404ac7a891500411d7c6386b1cd27c10e8269b5, 0x49c09a4b859a6d3be69bb303c00000b870104754b107012b1cd402001808c2e8381c402e2c1359ec1980f21f424d54ae81e00000404ac7018174030085446a08000d4672e48eb879eca5ac50208b00e011d448be2b8150e2, 0xa8917c5702a1c402c120069ec0208e99b9eb221991dc49c67017cc604c08a4b8599ad4da498b1ab0139fe07900000404ac735116006038046176a245f15c0a87100b0480180411d52ca88804b901a8cc0f19b9eb22199574, 0x546703c81e1c402c121359ec0208e8be15f5605e9977f8b45e715d2f6849baaf07c213811493a601142c24e1e211400001012b1e2f8aea88388059dc9103453984d64722a693e10f80000081e012b1cd44580180e01185d, 0xba0e07154401717c5702400d16040a5349d4d82c8d392f348328590000043c81e012b1c0605d8be2baa20060460e0714583513da440d14e6134a44d21a65a82c36268157440800002025639a88b00301c0230bb5122f8ae, 0x104742287f2aabc02c8be15ed4cbdbc709d349f08229274c24b85849c3c40f000002025639a88b00301c0230bb5122f8ae0543880582400c6702285967c3453988108a002234856469445748610200000879012b1c06023, 0x8b8020069008a83b8fd2a93513d8058068bf5129bd39aa82b90e30105e0901e02703c0000080958f1600605d00d5100f4c649d2226527329003000001012b1cd44580180e01185da8917c5702a0f21f0ce01e1c402c124f6, 0x4024b2188270000040f00958f150061d0910a3a2480b4a60208ea5f5aa0768748e95ab053944c0b52157f53315f589d981e0000256380c3a12222480b8a931945a4e03c97d6ac6f5ac07800001012b1c061d09111266324e, 0x8a00000d5415cb1ea230130a0f02903c0000050e2c74fc4863d0f24d609d120a013e2ea7503c0001e021d3806c0000080958f17eaa0aea88c050e00b00d4de2e0360a41de3127e2431e87926b04e8905009f1753a817800, 0xee1625a27f03c0000080958f17c57006a720200610e35115041c016c80780000101602563c54018aa4e81fa1dd1264425303c01a2fd44a6f4e6aa0ae603214179dc06c0f02c0770854e00600099b33822858000ab95847a, 0x12a2581e4023361659186591525e4e27f4ed42849ce5a01406815048c541a84d0803c0016890ca440c9b30590010aacaad10780000080958e6a0035390174dc0400c21c5122f8ae055150fbc728cf5508e849804b640f03f, 0x40580958f1500411d3513d80610e2880792f84c5ab438592c24e4f504142a7f24244300c0000040400c28843804ac73513227b00b8a84740345fa6f4e6aa0ae0480a8fbc678e40793114890a12a492908a49653ed86, 0x7a80300a4f6023288e993f3c648835847284f24d93ab6660780a00011d3e0ab01e0000040480b58e2ba2fa5f5ab43a2a2d68ca9b1612c10112f080134104f500611d02913138ce927e48835847284f24fa0866384261e814, 0x3e8c704343d212164000010294f00480b58e2ba2fa5f5ab43a2a2d68ca9b1390089784009a0820193d808ca227e48831847284f24d931c6660781e00000202405ac715d17d2fad5a1d1516b4654d89c9610089784009a082, 0x1420208753c1b3439362725832f0801347a8474411070185682cc4c45c18e474872447412913f97006c49c732281a410496a1ada1a33561ee06c000010780529e009016b1c5745f4beb56872c10112f0800827a80322a11d, 0x762e100a0000022080401421d4f00600958e06caea2d0162ba2fa5f5ab43a2a2d68ca9b13913497913031c8e90e488e825227f2e248c732289692dcc898d3944acff12c1640000107802c04ac715d17d2fc545aab5a32814, 0x23a06eba96a43e55570b05a465743ebbf3a66c884c080360000080803b2f0800095ab439612c1028476c7af0a7806c0000101802c04ac78a80208ebd415c20a2f9344beb56872d65820529e03c036575fcd230b2ccd70b69, 0x3b2f08027258202c031340280308e81b9ec04008ca201c4fc9106b08e1ec1a2f65e050a9181e7926c88c3333066e4db3bf63edfd8f0522da3758500e000ae15f8340680000401d97840004ad5a1cb096080b58e0189a00c, 0x8a522268a5349c32260ca04ac0400000c01602563c54010b540301da1cb589a4bc4e51953600e89818e439224a44fe42c911273a6399444b4a4e6448e98c254e80968b13fd2dce501c000008095ab43963c545ad19536008, 0x404ac70160392fd448bf2029b8140180223d1412445083207a0751dc0890e03714a8682a0220000080958e02c0725fa880513984a0360000580ea6e97c04ac70207427ac589a5434088000020256380b01c97ea245f, 0x9a80fc5e81d0000044980958e02c0725f8bf552a20148a8020012868cd1ea75a6d03b2224c90e4fe52128cd69569883a5869a81845e83f03c0027580b01c97c04ac78f424e404c88bea5d4a4aa98c2544b4ff9c13653a81d, 0xa8917e4053756a050060084da3d00e9410f49f9724ba8b948c3ec012005c90923181c15da890e98d1264424e03a0000081e9d424c04ac70160392fc5faa95100a4540111980ec8821c9fc924992909466b2620e92aec3061, 0x12b1c0580e4bf5100a1248bf552405378a40a99950d0e8d2ce78c18940f00000958e02c0725f900ad40a00c01148e00aa281c0780000958e02c0725f8be0300409303b1e8a087a2440740000103d3a84980958e02c0725f, 0xaa80300411d078d2c30af81101699d15d138bb483b870780000080958e02c0725fa892029b8140554342d0001e63d2678590000040f00958e02c0725fa891500a1f702317c06008282a1a678f45c81903d03c0ae0000081b, 0xa891500a1f724917e9b83c08c0cc310f20b51713f8228cf33e6f8454ec96c6e49d6e6b9c4e83c0000040d80958e02c0725fa891500a1f78bf5500605a33314830af86742202d00000207804ac70160392fd448a8050fbc5f, 0x3c06c0ec80a6ead48e83c27e4e067cb98cf33c1501aa1a115310498041696f8650c5346314db53e9da6f83c0000040f00b01d4dc04ac756a0500600823ab46910998185744e05a0000040580e4be020870578cc07804ac7, 0x58e02c0725fa892029bab50280322a00823a438fb81e0af1982c83c5c84e0830cf5df19cae82a035434b92121329887d2df092148133e1342d5dbab8736ac480f00000204404ac70160392fd448a80500410e3ee1642bc66, 0x3a29f5b9ae713a11400001012b1c0580e4bf512400140180208ed58ac40f1d981f52c270a317b08a000964030780000080958e02c0725fa892029b8148a80208e9243ee06e2c488054cc8e7c4a85c2c4150000020440e809, 0x44448209e0766b9cd683300002563c5c0540740580e4bf17c060082004fc2f2e4696188c28220c21c64984900000404ac70160392fd444a72153950d8bf5500a00c010304738b108a0366493f9acb91a5c920f411819a59, 0x6b0034004629b61dd4f9e00bc0d4c48350005e81abbb06a00004ac70160392fc80a6ead40411d5a22004cbfc35210400001012b1c0580e4bf5100f4584a72153945c0221641545f0180208eae46961c83d04606618a4bc8f, 0x660f02c1b530a801fe0521928ec06800a321bc198000020500f4580172212980958e0392fc5faa95129b01190a9ad3902a6691702c81d9014dd5a80c010124068332824e08310d8cc1056f8260cb3441a8625de574bda12, 0x44803400001012b1c0580e4bf51242a728bf346498c80455bc133e18380cc0000102807a2c00b91094c04ac701c97e2fd54a894da2a4854c40a99a45c03b2029bab501047406d230fb005512312e484980b386a2d8a6355d, 0x99e0094319e924964e8a7d6de2760eae741c03400001012b1c0f02a8b14359a45c0221640e80b01c97e2fd54a892000a00c8a80224425339f2153126b08b4d80685146aa882f0330c3198c294150c192312e499e0c20091b, 0x4e40aa2fd549014dd5a80823a0419a02152ca881058a20e8d41682f0cc04000001012b1c0580e4bf17e9bab59ea9cd3684d99f3494319e41c3c81980000207a2c01103a0256380b01c97ea245f56a03468cf54e69b4a404d, 0xcb3c4104020428904409a1070069c2df0c2771a099c01a0016f1da0420000080958e02c0725fa8916129c854e52026445fa6e0ba8107c49c08a6348f12a9584b4e5a014041000000202563c540160392fd4491094e42a62, 0x14643a82000000404ac70160392fd4403c034e844991094e42c5faa80522a2a91dcc04fd5370200bc309dc30b4e02c0420200000081e0540440e80958e02c0725f8bf552a2480a6f1522c05901a0ce4425390a98935810, 0x44809c5c00d00000404ac73a002c0725f8bf198c2a867cb36e502750400000080958f1700580e4bf51242a728a8a3a2fd54028aa4773013a0194308228cc6143246251731a4bc8f9aca80f002098727c09a596e481c71813, 0x9000311234b34a1f58401300000404ac70160392fc5faa95100a4d692f1469b0e408a0400000102207404ac70160392fc5faa95100a45403c0a806aa93a07e877449910c0529c854d6042869cf8b804e688200ee1482c121, 0x6806f8d4d517ce04000001012b1e2a00d5b202c0725fa6f17eaa014a888fd6db0106d4362e0ed0f06163105f0448719a0088cc5048701103b2015a80c910cca42a6b02124e7886402633207adf0fa0400000958e02c0725f, 0x404ac70160392fc5f8a802006adb5b28fd0e10e021162249d001a000008080160392f80958e0351fc5f5b71516ca1c21d5500a54460210c3c53706c3b64050d8b8cd0c2c620be0880827329121426c974a724e28cca, 0x5ed629c38110000040680958e02c0725f8bf552a2480a6ead40a00c0104748b407544c708c2ed1a81f591a310200000080958e02c0725f8bf5524053756a0500600823a0348b40726aa897695a0fa4380dc5209cef11500d, 0x2e484809d235ec201608d1218ccc0d95821cd6ec7c020100024693a67d510ac01b0000040580ea6e04004ac756a84806a5f8bf5500a0085448c5780130000040680958e02c0725f8bf552402b50280300411d2ba1f44e2ed, 0x7ed2c2cac0ca9a02c0031e82e6547685068e475f88942b287db000b0000196ac1763cd29c232e8cd1c16caa85ad1ae26c5088e9a538c7900c0029f4250120000080823a0256380b018050072b54bf4de2fd44aa803408011, 0x9800c058003513da0bb1e0160100180300000c3f9556fcd4c0180032a00c2800c3bee86baa1f6c05654b3f16f2474018000a1488b50e1128d7c8e95952cdf40600063d05dc200b0fe554140ed6fca69a3b5f23a56480a96, 0x8ad1942e00297c00800023a720100300309800c0015801a224b74ba01a000b51557b20348e80d0013e294d1aa2e5ac7eb7901a0000242423a08d8f34a2134e54b53b0163e0eaaf474a87c060000474e40235b2b85c8033c9, 0x20000c1dbd68ca130070028ae00c0000950f4fa584d70474e56a8b289a424068048484008ebc9006da44a04c00515c030030000180746500c00004a8150d1e807000a1705d8f23f8d67119883800c0016a80f4c0cba26c4f, 0x164132268283aa1b006800012a1e9f4b09ae4258f00b72a13070c3301a0020bb1e0134f94383b8d602c71023a72cc405800062b6580c70076534058009614f804a879ae08e9cad5165134060048484758f34a2131ac05959, 0x60318eaa0e25034363dc61504030000090094fa1211d046c79a528796135c84d395aa2ca2680c0067540840c1c200c0031e0474e4048041ba8a406b77792040002d982f4f804a8796135c84d8d84847406839070b5598c6d, 0x5c60c02f842820bb10a0140004740495d50f4fa584d76c0d52a616743e665afb4a59cef008ae35da2703b830aa94c8098000134fa9c84c01804232c5701c0440000f4c000a26c4f200b05af8100014f943a3f8d60c56cb31, 0x2ba8521211d046c79a5109a72e954b10003a1b01404c00515c0301e00047404a87a7d2c26b8132b3628aead516561cccb4a89a05008b59036424140cda9a1b00fb7e7fa074002326b34b87091d86a06c0000950f4fa584d7, 0x6944740195d03ca580988700c1300180001208c0f37e50f4fa584d700800caea148484758f34a2134e56a8b203a018263bc050334ac81f7b2ff6a681e00002543d3e96135d0a42402115c0300600002543d3e96135c02003, 0x9aed82a621f68ed7c8eace74aef0ea84c8d60422ba3f01d194080000074fa58287a72b54590230120100d84c00c0323781e0000269f4b050eb545944d8a09822bc6601c9a63c80600008e9c809008a1e9f4b09aec7884c24, 0x8df4b82600e20115c010020000269f4b050e0e41c2d5015196378b209803a2844d8ae980110000134fa582875aa2ca2698100c70a378156631ac100000460240253e6c0042a634a02000011809a7d2c143d395aa2ca26804, 0x50f4e56a8b2046024023250401300d802792d80010000074fa58287a72b545900900806de480231cb655446b0040029f00950f2c26b80452c5656a11da7200a929673840080053e6c0a5804a8796135c11d3900808805465, 0x50f4fa584d752c565ee91d6fad15d88100000269f4b050eb545944d30201925c6f00600011d390120129f4b0004a5a9d810792574b935b5e80c018c6f0040000480450f4fa584d703cf24081595a80088e80200000e9f4b0, 0x2543d3e96135c864171342200136702ed514b159020f749a13523a5503837d87000c77d4c1dd33e2c243504f6c0d800960038b980300002543d3e96135c025390460084409a82e4300184c020835e495d7ae00800009, 0x5be33c101428ae838a6ce64ff20e5a2932f87addb8230002204d0092baf25bbc179605c88eba8220a1e9f4d7762848860cf50450a31c7a3acdc1074e64fc8be4182049ca4cbe4cb6c42f410000148fa010000502a0a6781e, 0x2ba849bb8e22e4bc1d8b4523aea08802565e07a31c7a3ad140320236863e8b09609cc08c00009a7d3e543cb09ae4304409a82e458080026a8f24aeb77762d90b934523aea0262db220389092f004acbc0f4633acdc23d026, 0x21905c4d08899f19d4080e8f515e240f50f6ac17d9355c808d708650c2b7c13d0da98c1cae8106a808c003431f4584b04e604e000bc9390460000d82303600004cf950f4fa584d72182204d41722c0400104c6c8d516dbc9, 0x5b6b85a291d05cf24ae972424ea1ab82504cce96fd0d1c4cbc0f02019f1ea241220c8080002e1012a1e9f4b09aed7c1521f5ba0b41700038f1c83082d000b85aa2ed139436aa2df3c60a8000099010040dadb50f4fa584d7, 0x4874dded820000a1e5853e013202008209b006e0389c9ae4320b89a110f748eb7daed531762dd05a0b80000990100543d3e96135c86417134220080207635d56335f04000004c80802a1e9f4b09ae4304409a82e0401181b, 0x8f93a8c20c064c15017000012080774705b74964040150f4fa584d721905c4d08852c564083dd22c4761c37da6e5362a82300002640401036b6d43d3e96135c864170460808b4079b11601747103c565afaed43f551df969, 0xa7c06c4e00950f2c26b90c82e268443b1aead7cacbdd6fa474178000400264040150f4fa584d721905c173c92bb01d63172762441a2ba823a0b8000090403ba31a819010040dadb50f4fa584d721905dafaed43f55230a82, 0x2684400950f4fa584d75026ee7552b41c0b800417134221eeb36a7608c0000950f4fa584d721905e404010360801182e9b00cda282a23af24aeac62e4441d4020000a1e5853e0132020082305d3626bbb105eb1819800, 0x22006d708207925750935704d5ac12adf675435b3a5f5aa45c595106e14481182e066cbeaa4b857a3be4bc95a4b4528b023000a08679422440e819800012575e489a110a1e9f4b09ae0ba318274960ea32be60f63827582e, 0x5c2d14b521faa8474599e35be665838258183fc2702300002543d3e96135c8608813505c0801ba98ec570b4523aea088023138d7d7682a2d55516e8258183fc2702300002543d3e96135c8608813505c0854c762d148eba8, 0x4008c9a44603655e5853e9b1154e902a0124580b89c1354c84401e220df40b01600105c44281376a0a7501605cf440b000a7a699c702e0012e224a670540000d80950f4fa584d721905c4d08802008d6309c05ed51afaed, 0x486289e10f73093981b000036080119342af4f80491602e2725809a50f11a2a9d2a640c018b679b03b8f90353320d40028704008c9a44603655e5853e9b1154e902a0124580bc1711119c0f2434fef09fbce62c00d400287, 0x7ba4740b37d14518ea603502c0029f01b01208c8b01713905c4d08850f2c26ba1f06c475eebbf2b20d80000950f4fa584d743e06c1002326855c8b01713826a234553a54c818cd80540bc8641702d5da319591dcefe33835, 0x9ae4320b8356fa565afbbf43e05800417134220771103f118e36b7d3326edfbb3909e0d40000950f19d9d2822ee66417800036080119342af4f80491602e2725809a50f11a2a9d2a640be6b90c82e220188366bebb0ac9e3, 0x2f05889f023000adc7d054046001d12962b2f740d800012a1e9f4b09ae4320b89a11006c1191602e2700b11d7ba565afbbf43e0580001b04008c9a157a7c0248b0171392c04d28788d154e9532111361b382a02c0bc8857e, 0x374f943ad5165204d447d9ae029d18ef4960c4c8c6363e820ddcf70fcfdd9c84f06a0025808813505c048169f205c1036580274c0d91da7ca1d6a8b29031f66bb7da98029d18ef4960c4c89108c6689042817dca0a68023, 0x8032063ecf902f05c442813771963a8ef32275d040289ee8ec3f3f7078002a611d6cb00640c7d9f205e0b89a11118e39a4b1601fa7ba087244d22ac5a32c7505a4372f00d8001599602204d41701205a7c817040d96009d3, 0xad62c01424b8c6a063aa3b56efdcb00350012c04409a82e0240b4f902e081b2c013a606e40c7d50e08c1a8365026ec1e4658eb02877a08a653dcde07e974fdcea0230012c004a87a7d35c8615906a87dab82002cd956a8b2, 0x2c00095a1a06c0001a823a76a5a5808813505c048169f205c1036580274c0d91d350a041e465062c7d8654c06a00011d3b52c0800b365013004e9c813511f67c81750f4fa584d721905c4d088814e8d0421f9eed5d8e07e, 0x43e59ea60161601f63ec8090274cd701b7573dc8ea085d302812820001650fd01700002543d3e96135c4409a82e430100169f2d96008178fa6a24082352d4ec1ac638e692c050b08ca87c3f0366aec727bd6b4100a21ba3b, 0x9ee6b81b000a7d09047cf69f21f518a1263d2c143c4223f6554b53bad6bc01a800464d64118bf0460005d942484c2c11800012a1e9f4b09ae87d6a8b25dac727c8202120a2b5a2e7570d0e988f04000004cf950f4fa584d7, 0x8ab168cb1d41690dcbc01b00002543d3e96135d0fd4c5aa2c80b35f59c0a1de0cd65a474cb00f68f1563598f07800004a87a7d2c26ba1fa9919631ad5164058848287783348e9968aad1235c7126a08c6eb4706a2463ec80, 0xfa0d85801b0014fa583540040800000950f4fa584d743e59ea62d516405810554a7606c8b4f968eb8dc235f6a84756719974b136378693ab4c80d8000414ecb3d4c01318e5828706c2c01e07d90074e399b2036475c9134, 0xa64b64182e3a72130144655020d81b000012a1e9f4b09ae59c0da962b3531be91d7ba426c521f8cb18d6a8b205033436196ad7155a247126ae101b1b211ebb0010388800f00043317ee51210bb6160d8000090366a0104f9, 0x12a1e9f4b09ae4248e836aa802d6a8b289a10408ae35ec17c058008660a02084100135ea6a34646104005540134f943d7c017198071414fcd241747711802c0041763c10405c4b0160000483b3891ac20800012e5658457, 0x220001c04c8de0180300023a02543d3e96135e0b8132b362884b1e2ce02dcab66856b6632803098b8da300b00004caca9623a0a4b3bdd012a1e9f4b09ae87c804bab14574ccb4a01603c3ba605c71369c8b25aa02c0034a, 0x2543d3e96135cb380b792574b91161f701deb9d38e716884c2677c7510724201600004a87a7d2c26ba1f2cf5316a8b202c06d4b1596fa476c53dd2120f08b4f970802c032e3023136378140160025853ea506644e374, 0x7080d89acd821711847c263511ce2d11d3a80f0aa98432a2d1d226e03e0d10c9b9aec8429d8340000a1d0a6e3b67fc1e0002128a81444288c4d22847a4e20d8003c92ba2c18f1097090d07dc073a71ce2d42641c7512101b, 0x5c604626c6f0280d00000b02c026318178e31969f4b050eb54594d7036028848349b40d8140233641f41ab6023aa58acd8a8821b01c0025691340d800a7d2c143ad51640266ba14b0e1f4d903600135c84b1e5aa2c80dc65, 0x5a8476c531e212e101a00606c0180053e9600d9c504c088d981b0001c4a1c804ba2b2024d0ad93f4104220440012c143a962005ce5d00e99ea0867a7f284d267409f0820000ed3906c00004cf922d4fa582875aa2c80b4d7, 0x8df43403000012a1e9f4b09ae3840b4f96c05654b1165a8476c52d5164074112ee0851be868117026e18781100047404cf922d1969f4b050eb54590169aedc1d89b803a0d00184c03a000aca96012a1e9f4b09af3e48b016, 0x5e818403000012a1e9f4b09ae2c9b852202cc3d173e104b4416faf8a25436aa06b0dc2b28a12204f25467abd02200004cf922c0580bc71a7d2c143ad516535db02962b2b508ed8a00cf7470811708ec5b80225dcc3c21381, 0x23a402064b0a692f40d8001c2f86082f663d55171d320a4044005948df1c68680b00005804c6302f1c68b465a7d2c143ad516535c0581b22d3e4033c92bb61eb3b8463cec5b85221c2041abb5b0221300145001c38a2baf0, 0x5a58029a7c685ada963cb1ac0bc7150eb54590099ae45a7cad46cc4740150d01762a26811036075771c208402c0010982ec7814b69426074000092baf24c9a87a7d2c26b81b6fc6e2cab704c406c0015952c64dbb37e, 0x3cada6359c987e476bb02863c05e38c655aa2c80882306b1f6399b203a0e0088008caa0671287a7d2c26bcf91bae10f2b697e2475833800d64e09101d00005a58029a7cd6d4b00950f35db342403a00a8691da4404626811, 0x23a385bb414216018000098c6018058169600a69f1a16b6a5a359c93caa1e6bb6902f1c632ad516402884c3f23b5d81401126b36085c46078cf53708f8e9168ea00a00002631806016a1e9f4b09ae0a40510902c685ada96, 0x8b099c088008704261a0282d402c00465550055e495d870c788483b8683ee0388d8fb1d4ca8e041cda69580a00005804c6300cb655446b00c00004c6302ca1e9f4b09ae05e38806052da4d0b5b3caa580580a792575eb193, 0x151955401547e0589a08d01604414155b1a69005800012a1e9f4b09aeb54590065031940aaa80148fc9a08d0160440b109476adcbc160572f78d90290fa6380880050e01940c650128fc9a446a7d2c23acea11ea0a6c449, 0x75eccc8e829a76df41180034d4f5c28220000a0d215503a0000b46b016a1c04d3e96135d6a8b200ca0405465554055b358d0040a04e532aa8bb57c2e22b21808eaecb1405c0003772a044002870134fa584d75aa2c803281, 0x22ec4c300230000240b46b00ca0632815550a1e9f4b09aeb545900a0160440b82302e0000b46b016a1c04d3e96135d6a8b200ca04054655500551f88f351204e99b28ea07446d2662618187d75270334111bb34a588703f1, 0xa1a6640b80a0011ed16a8202e0000b00989b1b40a011000a584e35b792574b901000001940c6502d1ad54015a7d2c143ad51640266b80a0160440bace21208c47a0d31c0401480a000424dc46535074cd947561ee8e54d4c, 0x16405a6bae35f15318f3b1aa94ed7730f3c6f24aec4dacedc08e8e145c45db4bdd3774ad9c83a022000032818cb4fa582875aa2c80b0099af1ad1f815550aa8051169f2131b3010a655517111d820c781dbc95da566c5011, 0x1c0839f30230014fa582875aa2ca6bad932318e1c2aa5032c870b016b35509a1358f71854101700001940c6502c0241c05d0180540000a00ca06328160120442600c6620e0088000133e48b00650319405031a7d2c143ad5, 0x50eb545901601335cd401589b1b5989d502ef2447802880d90c72ce43f0c80a80002201940c650140c40b00950f4fa584d702ec788482302e00143d3e96135d6a8b25b216e31916268a061a08d2d43841415d80e6563ab69, 0x96135c059c4a98ec4882ee5ba23e869b28eaae91dbd103a088eb9bb1c108dc011d01600008a8726802e2a80b000054088065031940503102c02543c7d66205de488f5dd530e21340171541180002201940c65014b669f4b0, 0x160000400100c0280001601201940c6501402c0300001805c0580002a044032818ca02818ad9a7d2c143ad516405804cd779202e404508e023c0e2ee43e0a16704e5d8028003c9046054088065031940503102c02543d3e, 0xaf94edcf80902cb22990176292492e4e3548d9ce8c4603a04a6c02a50519d33c99522918f743003a0018f4173deaa1ca81d0007b52a28f89554e698170000596caa88d6054000080034f80880001402d5a80c00002000809, 0x7c66ed9cbe60d483a3c3704d6074002870264025d11d0134fa584d72b3628aebb163d531772e104438421370164b55c09998c4b7c329e301f5f53f466044002083dd04a8a5b2199044001438064be236584556cb12cabd3e, 0x62c047133fa775516cc7001f2c26b9169f2712973b12200884cae10cab7e86c618cea081180000c05804a87a7d2c26bc4b4bed96be2c888d154abb6773f4ed545320620761c11672b4b9d89100452e1414ea8cf43514c5d, 0x14fa0bb6052c02543cb09ae426c68315dc0348b0041b0e84141d701a0000481647f1ae9f287062c047133fa76b66584d73886aa9754c870088138e10680016cc63388ec5bab906d24749b43304e0000481647f1ae9f287, 0x501a25a0ea0d4192668734de070001cc1860a00000902c8fe35d3e50e0c5808e267eb662acb09ae0d07d80d5dd0e0b380d0014eeaa2d98c645a9f10982f20071407216036c6c6105259d414673f11b4cca317c6d7cac80d, 0x240ac635020340680002c02543d3e96135c0ec8047f1ad6c8316034ec7133f0460343ea310386a8b943804e384068000132003ed3e02c8fd43c6b062c06aa2d98e007007c5500c3ec9ac615044123e4ea8cf248fc259, 0x6a95548001d0000269f0169613e5b300650ed9d2fbbd38e18429030a6e38806cd72e559c0e29620000cb9cba99c6353f0c08f84a05d27f6931608801c00159c8ea122e4d81782ce0fe265d2cf11972159a97e78ec9c2581c, 0xd6e9c17221609c00298a7c059a391d01201a582876ce97e405370266a54b1592e6f713ed63986e554602300001a9f4b050e0267cb67a6e0352f8166cd35c1801c2bad500ea9697400cb9cce4fc6363d47c33046c0e000, 0x500d0004b0a7ca1c1f323050002334578e12026b8273427e9f3ccf050bd0184ce3fc614624537cd434bc034424ddd8f3b17ae2667caf070209c0011626b01e133a44580d00021f2e44589ac077af11a2a9094c465866828, 0xa6f552334d730b2e80e95dace0d48014118809e7b8e145e5087a349762265ba83403a0000353e960a1db3d370131c00b36634315c0755402b19a6bd672005041382e1c2ec44cb750680d4004b06c866c96b708a001678c4c, 0x66a12c0e800a7c05a5836600ca1db3d374be388b92f40600266bd6723a8480700f0c2749c4af090ab384cb3274a32c0e80000d4fa582876cf4dc06a5f8ae074074ce01c00004c7002b15c0753e02d2c1b31fa99e01943b67, 0x2b2684fd3410820700000602c02543d3e96135cb956772ac4c8e8e1a723897a2962b264ec503404e0029f01600d2c1438099f2d9e9ba5f1c45c97a3609af59c8ea126cc074e3bbd0c27497848559c1fc4c97e74a32de3b27, 0x50ed9e9ba5f1c4059b30099aed50ae97242559d7a11d06086167231132e940e0cb01c03dc4cf16652140700000d4fa582870133e5b3d374be38a4000d02cd98e3bbd7120718094d3a4d1e42a51520c524929846608c0e827]
private def sub_c_0_7 : List Nat := [0x1b35d4b159a5c00cb991d20133ac54ba30a9f8c6b8105003c294f1042384e139522133cff0f241c0600c8959fe2580180000d4fa582876ce97c04c7a2b2a5a6bd3702d4b88ed8a6c80d1b8193042574cc02100001a9f4b0, 0x960a1c04cf96cf4dd2f8e2602d9a6bd6703a4754b159b14d900c31e762536381d6384dc0708180005669f00950f2c26b81600cd9e9bd674be38806b6604e684fd3410820600053e02d2c1b303001201943b674bf20264537, 0x5f00900c15d6a95554b15923b629b201903b1c1ca80f3a43840d3236e0014328180012c004a87a7d35c0b36600cd9e9ba5f1c4c054b15923b629b201901a684fd3410820740031e762536381d6384dc0708190014f80b006, 0x52c565e037623a0380000602c02543d3e96135c01cf96cb4b44787d462388b92122a4bc1abb5b5e80940180000c05804a87a7d2c26bb67a6e0394b003a5c061c50030000700353e960a1c04cf96cf4dd2f8e202cd9a6bb01, 0x72e6e00e8002a08800e00096002543d3e9af3e40352d0fa8c40b46b6cb1c0e959529a5c9cab5b1c264dac99b032000aca9601a00c04b527c6440d0a298c74340f45803000003003a7205804a87a7d2c26bcf9a5a23c3ec0e, 0x1c30e084a2823ad3065c4937e07a262919320840028702d1ac048066cb1c0e944690a064204b0a7d35e7cd2d0fa8c6ca81d870425eac3433607400006a5a1f404cf902d1ad43d3e96135cb381c6b67954b19378066c8ec34, 0x9ae8c40b46b2d43861c02388d5f8ab9d2a774c812000012c79ca80602d4f92f8fb8e0271af8522b2bb9f18290460000b46b01a01804a87a7d2c26bcf96cb4b43ec7046203ce944690b65528a905302f80c8fb26a1000e96a, 0x6859dad9e552c64deb11d6ec0d61a10995263a754071f6abe3a02400001804d3e960a1cd999bb2a748daa6b8e097ebe21939c13c1a800012a1e9f4b09ae8c40b46b8704251502388d5f8ab9d2a774c81a000012a1e9f4b0, 0x90a3843081c520b854c1b84670e80800050e05a5853e048458b935b0420266bd672012e8083668d6a0406c46afc55ce94bea64a080f0e19d4538c98e0626109a54cea1a1a99e0340000840b46b50202543d3e96135d18824, 0x2ba6644e46d049118ab9d2a6459c212ee02000004c6d00d4fa582874bf1c0c094d3a470e269240942a24bc49932079458240000840b46b00c02543d3e96135c121162e559c081e523b6281a25f9011c0d500f29a74a08313, 0x9af3e518d9500d4b5b28161c40a01284e5d28aa1438a6a20640000602c02543d3e96135e358103514e625b661c51c27c87d0320740794d3a48c60396a1c20a2cac383d813974c280200000b46b01a0269f4b050e085b3010, 0x1e74943c85520a600c9c3a734b45f4464a32c29f4d79f28c6cab1380e1000e9b8212139a6438646474b3d3b7acefcac81d00002543d3e96135d1880d02c8a91411d5d2d32aa0cb8c26fc0f44c5232640e80096002543d3e, 0x3870eaa53b31d54e30c072fc0b00f2123b0a44e001d0000414080d00c02543d3e96135e7cb654631c00794d3a5216caa905300669c9c303a0941832399d55230a8203d1f2751d80f4cd59e0e0032000048066cb1c0a6810, 0x96135c3081d22c8ceb3a1272a4747081c042b383f8d211428eae81c00001943c464be0269f4b09ae0a191d39a76b861d1b80420000480650f1192fc7001e18429485520536400190200340b53e96135d18c38b2a0a191967, 0xc05804d3e5dc6380e8240004595a9a8a7312e03c7003a0740041701e076c6c2b7420840e80063d05c07852878ba4fc1d50a6b2ceba74153228108000908e80e80050f2140480688c97e3829053053407c804a20640b53e, 0x66b01df0a0e8b43b0123d623a750d83d80d4928120002b26ed9e06a9065f0e6bb7048001f19bb7cccf02302300007a5c01d00006408006012a1e9f4b09af1192fc808e05340e02722d01d188242ce87e1c02303a07000116, 0x3312d2f9575020366c02a50407a75267048384f20279530ce1a035048000523e204e00006a81020070e901900c0263844b4be55d43cb0a7d3601501e3f133a36a67220a0a7557ca76d9c0b4d787042621023052da5773d5, 0xa1a0a88802c22c8c540a829d55f29dca98670d01a8340007e933c6372aa05410e13c933a750271c08599e0460580000800d0387480c8060131c225a5f2ae0748831322c09012000012a1e9f4b09ae8c40301c3a51c2be53b, 0x504a2d49cd006a00163a6b4c518c1a00001a02543d3e96135c0e0103a40640347089697cab81d3f0d9e36d0d054440161164ce0d1ea8272127921c02700002543d3e96135c0681c0207480c8068e112d2f95703a7e1b3c6d, 0xa1a0a81628222d3a9188272d4386a6a0e87008c84b6966a094f1b570560d4aca783a29701b3d69c737c8e81254c6c1d386a178cf1739a5024001378645f6cf04603600097c07c874a925d26c4d4c49cc1a4638db23a4cc78, 0x8ce0793f8cf2853389104703800006806012a1e318125031566725f03206400554a763883550d8c2a0a3e33c376310e58190000414080d00c05804a87a7d2c26b81903874a3844b4bf5f0abb67a76074881f84cf1b667024, 0x326da40e5958186e084ae16e0138da80f1fec4abea628e00600000950f4fa584d7030384c981c336dc00e00000602543d3e96135c0c0e1326dfa8680e02ca5a971009745648ed8a01a01a9cbb1196b8c18025892bd80c9fa, 0xb363861d01bac69366301b0000580c46b020aa4aca96012a1e9f4b09ae03a9711db1401801d394c56540d04a3371263399366a0cc0e00001318c08010000a1c07009a7d2c26b81652d4b8804ba2b2476c50060074e40c0e1, 0x3804a87a7d2c26b81652d4b88ea122b2f580c0100371ace901c5524025d0060074e41356b89b4351cc588cf5f4198356e13c41180002d1ace915952c02543d3e96135ec500e00c00e9caf65c2bb2aa1b89e321e2bd32, 0x460000e0160311ac082a901c02543d3e96135d4b52e23a565eb2122012e8031d203608c123701c34c9f1d7d04f1c80d80052c05804a87a7d2c26bb6934264e358e17c305286c4d4c4068138003713c49dc0c0d801df0824, 0x5654b00950f4fa584d701c05a9711db14400032127ac0623581003806e230234bf2000c00001c01801d39012a1e9f4b09af11a42d954be945464509209e18a32dad6e24bf2e1aa86e25f4574f2a427229846c5fd19bca, 0x3c09a24adfa1a068005395c670c12b350300000a00e02c02543d3e96135cae813aaa04c0000e00c00e9c816012a1e9f4b09aea58acd2e23a402c54ba030574cc822694b8c210140601de9939589b1aebeaa94c51c80d014, 0x23b63cb935b01a01801d398c604a2aa5f8e085e8681b2207e0ec2e39680640c0250febd80c00003d1600d8009614f804a879ae05009a1202c03ab391db1e5c9ad80d00c00e9c9d63373d6318128aa97e380187624404cae1, 0xaced6c8ed8f03406286c4d04c7540e34a76204c0030561e66c0e00002d2c00a53e0265c9ad8183f468404a879ae03ab380d00c00e9c81b67519e2c03019e488a104708d3380c0000352c29f00950f35c0a01342405807567, 0x2d2c29f0060074e4070137922729bc5588c748abd322ced6cf28099ae3856990097415421a040294341557e03719d3f8cf99c488358180011b5a5262763135879e3028000070060074e40b00950f4fa584d702804cb9212, 0x22118d40a8299d3a87506a9744009fb606920a44602e034001438060274de2ac463a403801d392af2c004d3e9ae059e489c0aa8100a50d054666bf5322ce10c70b5b3cab4c804ba030aa631a8150533a7506a1d406000287, 0x50f4de2ac463a455e58009a7d35c4e2040294341557e03406e338cf2441ae6727f0f52ea749006c15310fb496be3300a00002c01801d3901c04de48550300c543d378ab118e91579600269f4d71388100a50d054666bf1fa, 0x140440c57c2a94debf01c00002000cb00340000400150e060000080020580a00001c458098000100040180e0000180b00950f4fa584d70074e4070137922700a3475a9530acb600060000b0060074e4070137921540c031, 0x3c24118b23af9202038225cb5d5d89b89e2bc1df00f52c56470b7d4ee08c000080260688eb8a7440880000a01c0680580c030004088130115f2404079b071c0e23103cc8d7b4f1004b95c501e000a4918bce03c0000700b, 0x1887d153bf2120ac000110300680700a00336085b651c408c0000a0300380580802204c0657c90101c0f090462c8c1180421671e78ae523a0918e21f454efc8481e00002009a962b2f581200001c0280c0110260200600b, 0x180440702b1f71540901ea7702485d8180e012aa1090acea21a8e134240c163350580000c00101002c0980c21311a2a9d28b4036b201d8cf1cd1e8b70580000580101118c0901200004c060080568a19c1090ac0ac00013, 0x2e642c0d8847b60c00000c01604c0d0114628a86d357058000070180340440080802602c0681ea77551eb02b1f701e234558b4748092dc3ee074164733720ba1a02b0000300d20e1c2f9a991a105c0000081803404c05808, 0x140600d0130160200601101c0b0848566b66e08ea31a77550fb9a10603ee03c468ab4b4199d29b0de65c1030660000501101c0680c01301602296d429b1604a7833000050060110140680700101002c0980da77551e7365, 0x300280d00101003805a3103c0ac1816a6ae0369dd548c6040094554be3ec9a973036010ec1bf066000060130220500501a01c02c0c0010108c69dd540584242b35b06604a2aa5f1f65cc180043f11b65a01906000000814, 0x1604c0623101a07aaa02b0600ccfb8361f701e23455a5a74a6c01d1091cd2120e0560000a00a0340380080801604c0880c2d4d5c8e80da77551e73652e6010859bf8b006c424673ba32d210a241c9fc498360000440980c, 0x160680881803d4ec15959048476bb231326da5f1967784425df4341b4012ca9bf4e60c00000a030068008130160200601101c7dc1200d1f701e23455a5a74a6c4b803a21239a4241c64c8181d0000280880e03006800808, 0x1607a9dd5401a08c15c630200480dc553f097e36cb42e60640201e000004058130180440a01a0300200f554056074fb8242b20369dc5803621233a422f00c070a0e7c624cd0a7f416dc69948a3a40ac000010100300980e, 0x7ee584b04e6066001b49a16f34c870830000a1e5853e0073608b016012638fbc588ce0540db602b2bb84e0069af4dd2f82d7b6bb121d8a0560000501a0300380880c03c2426c039792cd48e07f046000050180340040400e, 0x20cfdc3b1c9060330e74f1276bb1370073c60ac000ba2501d81b00002c02543d3e96135c4e58c63c0adb38330660000191602c0258f18e02aa1e9f4b09aeec5b0159139362234552ae748a702a03719cbb999060fd121bc2, 0x6ce6662aa4788c4586608b5d8738f1a704dc01c764f1060df470d86ac754dcb90a00e00019816a7cd80acaee012a1e584d713963001cd822c638158153ef11a2a9576ce06e33c583a4988bba043326c13fce699c0d9e1160, 0x88d154abb67054811411b08db3a8cc8ea0d533818ac8a6401c000165dc0ac2900950f4fa584d72120cdb015913963001cd822c01a33c588e4a092fc638aa55cbb81548e810669b003e9fe734ce06c01db087620c01c0025f, 0x1d925d019cdaa605400417062bb90f82922c424f7b1e11ac42769d702aa212f10b62eba62c1f83615201e86d1fe0540041763c0c4ebae37424580a800a7c27143cb000736003016012bb81982b0a401cfbc638e0a052fd7c, 0x9b0458031994634de2a96902b18d2399619a0180053e13801ea60292cedf4acaedaa92c14380602c0266bd8c6be00c8b3543328c69bc5588c74a994d80545a5670875026ed4133c8ce13d339f87ee6fcd81e30d53380a817, 0x7922401cd379b008eb2467b02a08bb80623a00e2aaec79d634ac9097e869ce481500115231a88006a0a6c4670060000500c1200e5e487f2aabb004800012a1e9f4b09ae0584e58c00f530149676fa565aface5db551aa003, 0xa45634df8d18694ddb3d81ac866633be95040580000aa5a1f40a80001004c060110280040c00b0340380501e7920e69b8909b160411d648cea08bb80623a0240aad1b1a250048000340380580a0020500880801804c0c01e, 0x2c08001039715362259c71c40a172cf102e0000700102802005818034044060130125766c09c02cbb1e72f643f636c6100aa84265d4be31c7de33a7f1266111dbc202c0000701401804c0501a022060058089b0024aead1, 0x38d51b340852c56412b795d2ec40480001c0600501a00204406013028020058092ba0566c016004082258396cca58ac8e277ae280bad10ff48a04309868085d89d6536638010000340600700a01604c008080220240a95d, 0x26911a2a8a73a40190245d8da7c80b000016020011c78ae1840b000018028070140100080c01a02202c3fad1a440ca6c57c38e024022f805a184fbc700120000c00a0160380d0130100080a0110195f2404070feb4691032, 0x8da7e0018000180080700a02804c088180020200d00b00805804d3baa878c3fad1a440ca6c1347fd11ac08a73a401803c4d05259d2382fa651b4fc0070000300501101c04c0080803406005809a775503fad1a440ca6c016, 0x12000060180340440080a0feb469103201201c4bb671c54dc038000180080700a0300680880101002c04d3baa878c3fad1a440ca6c00400f2023096980f4dc0300d88800cfbc670369fe3b8070000200d00102202c08003, 0x7925747dc0701b11a2a9a8901168e9012afc55cfb81da7678c0dc730121381a9150120000580c0260b10702e484380dc9d47e20240000a0180440981401cb443fd2206401c8e80910e7c47d8070000200600723aa58acd8a, 0x16021b3804afd1566c4463a48e6c08160ca025e745d89a91c1a4638f0a08c686a64c05c0001101801c0a00e0300040d0020160200500979ca5a6c1c726912e234552ae454f183502c00007018022004058080140080d4d8, 0x40680881400202c0bd374be025e72969b0e05b30221c45cd7483f77a5340e00000e00806014034044070010100600980b0120582758d79c5662336700805ccc80623a250d381f36a3340b80001801c0a00201c0440c01a, 0xa6e0700344d007124048030000600881a4e61280480001c028010180340440080801605832817a6e0700344401b360019f78ce06d3fc770060000880c00e0500580e0020200200979c6640302423a0180001801c03005007, 0xb2b1189a9c709c36870a2a45149c2b0673ee2100180002e03a0381700000c0552d02e0000181502a0000180a1200580000801c0180581838e03e281358e0b7007800006029b2806000044070180340080500b9b005832817, 0xc0680c011007656b5c4626a5200499b932071232448e5619228030000280381103406007008016018010150260580644626a71c2722ab2b5aca408a1475740e00001c0200300201601c0600a0060540b81302c0600d011, 0x14054098160188a80e00001e0082700a00003c01065012000078039e20140000a034060070060040300b00802a04c0b80b00e0462314890b6549ad6b04c71d8a04e4548a08e80300a336480f93282280180001403803802, 0x144034fb8108e07e030c6d878ba402019006000088070020340400601604c0b0020060508e9c70cb3c4514588cf1c80d82d1089fce947a48424c3226f13ec0c0680002c0040400d01a0000501502e070040160268a00e000, 0x60000181502c04c2b01b0000300400e02e02c0a8160264251522823a00c85ba177c06c018000180200880202c0180a0ad1c206c0001701804c01807030068010060280440700b002054040162128a91411d63c71c32cf1, 0x60108580d3ee042381103f0186368195d20040001602e0300501300656c0180003005006007022068040010040580301503605c09803746388130255d354180bb129ca581214d024288069738cc09cc2a2c7ee24de1160, 0x40e11d002000038050120380e018034018078020160040a80802c050088a2]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7
private def subTree_s : CTree := (.leaf 11 11 2047 63 3609 93 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 480904 486176 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 486176 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 486176 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
