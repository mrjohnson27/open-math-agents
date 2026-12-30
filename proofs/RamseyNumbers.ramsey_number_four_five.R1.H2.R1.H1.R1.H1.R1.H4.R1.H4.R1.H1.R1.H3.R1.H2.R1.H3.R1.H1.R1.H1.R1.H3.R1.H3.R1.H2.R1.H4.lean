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
private def cube_s : List (Nat × Bool) := [(57, true), (29, false), (30, true), (71, true), (43, true), (85, true), (113, true), (99, false), (100, true), (127, true), (34, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 486176) = true := by decide
private def sub_pt_0 : List Nat := [0x6e14b0007604b0006e04b0003e04b, 0x7a24b0006e24b0005e24b0003e24b, 0x23063000130630000b06300007063, 0x45063000150630000d06300043063, 0x2c0630001c0630005106300019063, 0x5806300038063000640630004c063, 0x1001b38b1c00f28b1005318b0007e263, 0x39671000494710003547101800f38b, 0x498710004d67100049671000416710, 0x4da7100049a7100039a710004d8710, 0x4de7100049e710004dc7100049c710, 0x566710005e4710004e0710004a0710, 0x4d681000496810004d481000494810, 0x49a8100039a810004d881000498810, 0x49e810004dc8100049c810004da810, 0x5e4810004e0810004a0810004de810, 0x5d6910005d4910005e681000566810, 0x5de910005dc910005da910005d8910, 0x5e691000566910005e4910005e0910, 0x49ea10005daa10004daa100049aa10, 0x49cb10005e6a10005e4a10004dea10, 0x4e0b10004a0b10005dcb10004dcb10, 0x4dec100049ec10005e6b10005e4b10, 0x5e0c10004e0c10004a0c10005dec10, 0x4dcd100049cd10005e6c10005e4c10, 0x5e6d10005e4d10005e0d10005dcd10, 0x5e6e10005e4e10004dee100049ee10, 0x5e7010005e5010005e6f10005e4f10, 0x5d46180055461800454618005e9310, 0x558618004586180055661800456618, 0x5da6180055a6180045a618005d8618, 0x45e618005dc6180055c6180045c618, 0x56061800460618005de6180055e618, 0x59481800454818005a861800568618, 0x4d881800458818004d681800456818, 0x45c818004da8180045a81800598818, 0x460818004de8180045e818004dc818, 0x56881800566818005a4818004e0818, 0x5d49180059491800454918005aa818, 0x458918005d69180059691800456918, 0x45a9180039a918005d891800598918, 0x59c9180045c918005da9180059a918, 0x5de9180059e9180045e918005dc918, 0x5a8918005e0918005a091800460918, 0x55aa180045aa18005aa918005e8918, 0x59ea180045ea18005daa180059aa18, 0x45cb18005aaa1800566a18005dea18, 0x5dcb180059cb180055cb18004dcb18, 0x5e0b18005a0b18004e0b1800460b18, 0x45ec18005aab18005e6b1800566b18, 0x460c18005dec180059ec18004dec18, 0x5e0c18005a0c1800560c18004e0c18, 0x45cd18005aac18005e6c1800566c18, 0x4e0d1800460d18005dcd180055cd18, 0x5e6d1800566d18005e0d18005a0d18, 0x5dee180059ee180045ee18005aad18, 0x566f18005aae18005e6e1800566e18, 0x5e701800567018005aaf18005e6f18, 0x45452000354520005ab418005ab018, 0x418520005165200045652000514520, 0x51a5200045a5200051852000458520, 0x4605200051e5200051c5200045c520, 0x594720005e8520005a852000520520, 0x598720004187200059672000396720, 0x5a4720005a07200059c7200059a720, 0x5d49200059492000454920005aa720, 0x458920005d69200059692000456920, 0x59a9200045a920005d892000598920, 0x5dc9200059c9200045c920005da920, 0x460920005de9200059e9200045e920, 0x5a89200056892000526920005a0920, 0x59aa200051aa200045aa20005e8920, 0x5dea200059ea200045ea20005daa20, 0x51cb200045cb20005e8a20005a8a20, 0x5a0b2000460b20005dcb200059cb20, 0x51ec200045ec20005e8b20005a8b20, 0x520c2000460c20005dec200059ec20, 0x5e8c20005a8c20005e0c20005a0c20, 0x5dcd200059cd200051cd200045cd20, 0x5e8d20005a8d20005e0d2000460d20, 0x5e8e20005a8e200059ee200045ee20, 0x5e9020005a9020005e8f20005a8f20, 0x49462800454628005e932000569320, 0x498628004586280049662800456628, 0x45c6280055a6280049a6280045a628, 0x49e6280045e6280055c6280049c628, 0x5e6628005e4628004a062800460628, 0x514828004948280045482800568628, 0x458828005168280049682800456828, 0x49a8280045a8280051882800498828, 0x51c8280049c8280045c8280051a828, 0x4a0828004608280051e8280045e828, 0x45aa28005e882800526828005a4828, 0x49ea280045ea280051aa280049aa28, 0x49cb280045cb2800568a280051ea28, 0x4a0b2800460b280055cb280051cb28, 0x45ec2800568b2800560b2800520b28, 0x460c280055ec280051ec280049ec28, 0x568c2800560c2800520c28004a0c28, 0x45ee2800460d280049cd280045cd28, 0x496730005547300049473000568e28, 0x49a730005587300049873000556730, 0x5607300055c7300049c7300055a730, 0x45aa30005aa73000566730005a4730, 0x45ea30005daa300055aa300049aa30, 0x45cb3000568a30005e4a300049ea30, 0x5dcb300055cb300051cb300049cb30, 0x5e4b3000560b30004a0b3000460b30, 0x460c300055ec300049ec3000568b30, 0x568c30005e4c3000560c30004a0c30, 0x460d30005dcd300055cd300045cd30, 0x45ee3000568d30005e4d30004a0d30, 0x5e8e3000568e30005e4e300049ee30, 0x49aa38005e933000569330005e4f30, 0x5a4a380049ea380059aa380055aa38, 0x4dcb380049cb38005aaa3800566a38, 0x4e0b38004a0b380059cb380055cb38, 0x566b38005a4b38005a0b3800560b38, 0x55ec38004dec380049ec38005aab38, 0x560c38004e0c38004a0c380059ec38, 0x5aac3800566c38005a4c38005a0c38, 0x59cd380055cd38004dcd380049cd38, 0x5a0d3800560d38004e0d38004a0d38, 0x4dee38005aad3800566d38005a4d38, 0x5aae3800566e38005a4e380059ee38, 0x5a5038005aaf3800566f38005a4f38, 0x45aa40005ab438005ab03800567038, 0x45ea400051aa40004daa400049aa40, 0x566a40005a4a400051ea400049ea40, 0x4dcb400049cb400045cb40005a8a40, 0x4a0b4000460b400059cb400051cb40, 0x526b40005a4b4000520b40004e0b40, 0x4dec400049ec400045ec40005a8b40, 0x520c40004e0c40004a0c4000460c40, 0x45cd40005a8c4000526c40005a4c40, 0x526d400051cd40004dcd400049cd40, 0x51ee40004dee400045ee40005a8d40, 0x5a4f40005a8e4000526e40005a4e40, 0x5ab0400056704000527040005a5040, 0x59aa480045aa48005ab44000569340, 0x45cb480059ea480045ea48005daa48, 0x5a0b4800460b48005dcb480059cb48, 0x5a0c4800460c480059ec480045ec48, 0x5dcd480059cd480045cd48005e0c48, 0x5dee480059ee480045ee4800460d48, 0x566d50005e4d50005a4d50005e9348, 0x5e8d50005a8d5000568d50005e6d50, 0x566f50005e4f50005a4f50005aad50, 0x5e8f50005a8f5000568f50005e6f50, 0x5a4e58005ab45000569350005aaf50, 0x5e6e5800566e5800526e58005e4e58, 0x5aae58005e8e58005a8e5800568e58, 0x56705800527058005e5058005a5058, 0x5e9058005a905800569058005e7058, 0x5ab458005e935800569358005ab058, 0x566f6000526f60005e4f60005a4f60, 0x5e8f60005a8f6000568f60005e6f60, 0x527060005e5060005a5060005aaf60, 0x5a906000569060005e706000567060, 0x5e936000569360005ab060005e9060, 0x526e68005e4e68005a4e68005ab460, 0x5a8e6800568e68005e6e6800566e68, 0x5e5068005a5068005aae68005e8e68, 0x569068005e70680056706800527068, 0x569368005ab068005e9068005a9068, 0x5e4f70005a4f70005ab468005e9368, 0x568f70005e6f7000566f7000526f70, 0x569370005aaf70005e8f70005a8f70, 0x5e937800569378005ab470005e9370, 0x5ab480005e938000569380005ab478, 0xa1462010b1062010a9062010a106201, 0xb1882010a9882010a1882010b146201, 0xac8830109c883010bda22010b4e2201, 0x9a0c4010920c4010b9ca301099ca301, 0xac8c40109c8c4010ba0c4010aa0c401, 0xb4d04010ac904010a49040109c90401, 0xba4e5010a24e50109a4e5010bd50401, 0xaa5060109a506010b4d250109c92501, 0xac906010a49060109c906010b250601, 0x9c926010bd906010bd506010b4d0601, 0xbd526010b4d26010ac926010a492601, 0xbd627010ba507010a25070109a50701, 0x628831105a8831109c928010bda2701, 0x6ac8311062c83110828831107288311, 0x7b483110730831106b0831107ac8311, 0x628a31105a8a311083c831108388311, 0x6aca311062ca3110828a3110728a311, 0x7b4a3110730a31106b0a31107aca311, 0x73143110a2d4311062d43110838a311, 0xa4143110a394311083943110a314311, 0xa3d63110a3563110a31631106b16311, 0xa41c3110a3da3110a3983110a358311, 0x728c4110628c41105a8c4110a41e311, 0x7acc41106acc411062cc4110828c411, 0x83cc4110838c4110730c41106b0c411, 0xab14411073144110aad4411062d4411, 0x6b164110ac144110ab9441108394411, 0xab584110abd64110ab564110ab16411, 0xac1e4110ac1c4110abda4110ab98411, 0xab14511073145110b2d4511062d4511, 0xb3945110ab94511083945110b314511, 0xb3165110ab1651106b165110b414511, 0xb3d65110b3565110ab5651107b56511, 0xb3985110ab985110b3585110ab58511, 0xa2d4611062d46110ac1e5110b41c511, 0xb3146110a314611073146110b2d4611, 0xb4146110b3946110a39461108394611, 0x7b566110b3166110a31661106b16611, 0xa3986110b3586110b3d66110b356611, 0xa41c6110b3da6110a3da6110b398611, 0x92d4419062d44190b41e6110b41c611, 0x9394419083944190931441907314419, 0x7b564190931641906b1641909414419, 0x939841909358419093d641909356419, 0x628e51905a8e5190941c419093da419, 0x6ace519062ce5190828e5190728e519, 0x838e5190730e51906b0e51907ace519, 0x6b165190839451907314519062d4519, 0x73147190a2d4719062d471907b56519, 0xa4147190a394719083947190a314719, 0xa3d67190a3567190a31671906b16719, 0xa41c7190a3da7190a3987190a358719, 0x72906210629062105a906210a41e719, 0x7ad062106ad0621062d062108290621, 0x839062107b506210731062106b10621, 0x731462109ad4621062d4621083d0621, 0x9c1462109b946210839462109b14621, 0x9bd662109b5662109b1662106b16621, 0x9c1e62109c1c62109b9862109b58621, 0xab14821073148210aad4821062d4821, 0x6b168210ac148210ab9482108394821, 0xabd68210ab5682107b568210ab16821, 0xac1c8210abda8210ab988210ab58821, 0x72927290629272905a927290ac1e821, 0x6b1272906ad2729062d272908292729, 0x62d4729083d27290839272907312729, 0x83947290bb14729073147290bad4729, 0xbb567290bb167290bc147290bb94729, 0xbc1c7290bb987290bb587290bbd6729, 0x731492909ad4929062d49290bc1e729, 0x9b94929083949290ab1492909b14929, 0x6b169290ac1492909c149290ab94929, 0x9b5692907b569290ab1692909b16929, 0xab5892909b5892909bd69290ab56929, 0xac1c92909c1c9290ab9892909b98929, 0x72928310629283105a9283109c1e929, 0x6b1283106ad2831062d283108292831, 0x83d28310839283107b5283107312831, 0xb314831073148310b2d4831062d4831, 0xb4148310b394831083948310bb14831, 0x7b568310bb1683106b168310bc14831, 0xa2d493109ad49310bb988310b398831, 0x9b949310839493109b1493107314931, 0x6b169310a41493109c149310a394931, 0x9b5693107b569310a31693109b16931, 0x9b989310a35893109b5893109bd6931, 0xa41c93109c1c93109bda9310a398931, 0x629283905a928390a41e93109c1e931, 0x6b12839062d28390829283907292839, 0xbad4839062d48390839283907312839, 0xbb94839083948390bb1483907314839, 0xbb1683906b168390bc148390a414839, 0xbbda8390bb988390bb588390bb56839, 0xa2d4939062d49390bc1e8390bc1c839, 0xa394939083949390a31493907314939, 0x7b569390a31693906b169390a414939, 0xa3989390a3589390a3d69390a356939, 0x62d49410a41e9390a41c9390a3da939, 0x83949410ab14941073149410aad4941, 0xab1694106b169410ac149410ab94941, 0xab989410ab589410abd69410ab56941, 0x410820ac1e9410ac1c9410abda941, 0x61082000590820005108200049082, 0x5b882000538820004b88200069082, 0x648820005c082000540820004c082, 0x521020004a102000421020006e082, 0x4b9020006a102000621020005a102, 0x541020004c1020005b90200053902, 0x6e1020006d902000649020005c102, 0x5b202000532020004b20200043202, 0x53a020004ba020006b20200063202, 0x4c2020006ba0200063a020005ba02, 0x6da0200064a020005c20200054202, 0x5bb0200053b020004bb020006e202, 0x543020004c3020006bb0200063b02, 0x6e3020006db0200064b020005c302, 0x6db8200064b82000543820004c382, 0x5190a0004990a0004190a0006e382, 0x4c10a0006990a0006190a0005990a, 0x6d90a0006490a0005c10a0005410a, 0x5298a0004a98a0004298a0006e10a, 0x4c18a0006a98a0006298a0005a98a, 0x6d98a0006498a0005c18a0005418a, 0x5c28a0005428a0004c28a0006e18a, 0x4c38a0006e28a0006da8a00064a8a, 0x6e38a0006db8a00064b8a0005438a, 0x639920005b992000539920004b992, 0x649920005c192000541920004c192, 0x542120004c2120006e1920006d992, 0x6e2120006da1200064a120005c212, 0x64b920005c392000543920004c392, 0x5ba9a00053a9a0006e3920006db92, 0x64a9a0005c29a0005429a0004c29a, 0x5439a0004c39a0006e29a0006da9a, 0x6e39a0006db9a00064b9a0005c39a, 0x5c322000543220004c32200053b22, 0x4c3a20006e3220006db2200064b22, 0x6dba200064ba20005c3a2000543a2, 0x6bb2a00053b2a0004bb2a0006e3a2, 0x64b2a0005c32a0005432a0004c32a, 0x543aa0004c3aa0006e32a0006db2a, 0x6e3aa0006dbaa00064baa0005c3aa, 0x64bb20005c3b2000543b20004c3b2, 0x9b4000009a40006e3b20006dbb2, 0xa1c000009fc000009e4000009cc, 0xa6c00000a5c00000a4400000a2c, 0x10140000100400000ffc00000ff4, 0x10340000102c000010240000101c, 0x105c000010540000104c00001044, 0x10940000108c0000108400001074, 0x10bc000010b4000010ac000010a4, 0x10e4000010dc000010d4000010c4, 0x111c000011140000110c00001104, 0x113c000011340000112c00001124, 0x1cd00001164000011540000114c, 0x15d0000023d000000f5000000ee, 0x3250000031e0000038d000002ad, 0x116000003fd]
private def sub_c_0_0 : List Nat := [0x5a4aac0002f3f6b5d622c35ac5ccb98005b0b64fd9fb00147838aab560ab95488610c00158ab20e21c400515a3cac55880005f46d6c2d80000be8dad95b20015951ca2c0bc17800a3d455592b20014268550a0014252b51f, 0x33a1016501b33e46ca4ad458071d172cb5940028b2b256213025040084b695e000a394796cad85620bd595160e34768a2b033e6755e2af0601056a84c096b5cb9ad4556101651c7596ab91701b58006c0051c5b2b60ce99f, 0x10c0028dd159ce2180051ea38b656c516564ac55819d33e2180dab9590b308d8402e6b382504c5a0b44e381b00147817ab2a2c7ec432b0036525652d7094aac8dad645a8b96001b000b628b51ea38b6558ab25785cc212b0, 0x55e1044c0305aab595f245080b5c428000e2ab95488510a0004351ca2d3bc4300010d4768a4ee10c0004351aa333b44300010d4568dcec10c0004351aa333ac4300010d45e8c4ea10c0004351da293a44300010d45e8c4e8, 0x5ac0740e800a3c0bd6b8b0162ab55b1712b6b3c4c0000e2b60432b105eaca8b2d9a38410828855693c15503055cb542584c588b5c202b757eaf8ce95b45cb51669c60960028e2d90e2b61589fb56545817aa920a41042ab9, 0xa2cac95881d20a4116b9730801095e885234218002b15b0b1d6a83033cabc4280003607425800a381c44302fa2cac958ad95b07ee8d51720a411572a910aaa95a0309e012c210415aeafd5c84a09867ce32d05a6b084c2c3, 0x56cabccfad333c571610b1000ac9589fb5b2b6038d1e03a4142608545a1056b2af5544705899f592ab04c8fa55a2640011a236214a4800036b616c9052360004c2b15641308d000130af0580000362184c000a38b616c82f, 0x160b05560000374716c904556000e3a455b06795480045c46d5ca450005c4a4a2d45c000e311a58471c0015b2925c4b91c60002c4fdad62e2000589fb58656c0004b16006c4c1495620bc8dad95b04688e11d574b044c841, 0xa300684b2cf03400122ad85b267d6500058e0bd5b2c8000ab02595b1f6b1c0022e55646d5fac4000afa8f2ad580000ad81b0963e95f00056e46d552bd00071d58ad8060adc002a9556ab95dab4000ab02594a55c0011711b, 0x5a8b54002d838e7356a000a12b456900057ab2c5d2d1001429672d0000b2d661c757ab35670005b07ee84a56174736861d818a9a9b5acd000af5600ea5980004b2ae556acd65800568af5602c4590915650b003425800519, 0x1747353f9e31a2db674000a12b456a51f5b4ae2738005709b15c00009606d572a933aae0002d9a380bd5951e5b0ac4fd905208ae15d84233ab5c262d3238b0d6b0fa2e4ab56103055431c7536b33a0016cad83b2b6800509, 0xb2d661c757b3a2778009da792770005b2b60f21e400142568ad4a3f3ad40cec9da001661fb6db3b0002bd58034e758005a142674c814a092245cea000af4e3acc59742966d09a1d2352447f9d143e748005b07ee84a56, 0x91925d44a5991f4840051ba4148691d1b00148a4749552e9664bd230009624ba9852f2fa910004bc97e4ad21000a794ecbea40001442829e123e8aa5fa360012ca829234540029e5312ea780009e202c0580003612c9692d, 0x99933e945279ed4a4004f29e94a0004bf506a0a625270013025fcc15292fc0051c5b27ca9300054333267d1b506a2678521a4923a4dd154bf4940025e4b124692000544a76664d052f48690800a4297e47a895072ea90800, 0xa634c8002a1a54bfa988000e2b317f2fe000ac958862a60001642cb1a54bc002b25621b2970004fe344f1b76a5a001661fb6ecdd8002d838e78cf180057ab2c688d100096e8652c00142a85d2b000b21658e2a5400005c63, 0x3e74dc0052599a02e935279ed4a23251fa531e63dd2a4af4ae3e465a5910696d328869829b4a9514a1649d360014cd4353491724d2ca9b51526e9ad36000939234bba6a0024844948f4d00029a53f26699800a5d4be98280, 0xa8400038acc5ef504002c057a2eea0000a38b64e653f0011264b24ea7c00140a7f90f4f4002d838e7b8f700057ab2c6d8db000524b8a1aa78002284424bf4ec0044189e9729d000096ab0975390009ad35488a700016c1c7, 0x8d32b6a1543a89516a30005b2b60e75470014ed4a48c4d697e20d3d8992662fa80a794f93c2598bd1a697285a554fe28cada80936a0c82a8550ea2545a8c000178b08255140051c5b278aa2000a2cac82954300145962031, 0xa314644054a00006c25937a92001661fb6eeddc001c73e07c0002bd581522a40005b0b64fd8ea8ed42ce70bb4aedbea4000a774e94027f50d2a54a48c50b14550c5f4f09729552ea7951933c769b151ea024da7d50655259, 0xa1d1da734daa909352a9f09892aa6fcd96ef526a554b154e76a620e483079f054da9c00122ad83395340002f16107a0f000a3a905208002e2839070003f62c616d4c00046d1739d73a0028c51d1542a800518a3424aa5800, 0xaa0934f848e905311bba55a922ac64cd9a9899887b9d6a5546a3000a3146844d510014528e90f21e001658c9192001602c61562ac001c6234af9632c6000b015ed4faa00016c2d93f63a8e70bb4aedbea78009192a536267, 0x5009fd434a9528a1628d464df532a72a84f899e5524d8a545664261517246a30008ed36126a739555380044c93293539c82a980029dd3a4fea01434a950b1446d9ee528a862fa784b94aa87d3c9194e53454653753a4f44c, 0x56000234c4a4b27640022e29246c2126c33a0016c2d93b21082100005eac96c9fba3cac56c0425ae130e72c157267d5801d23a52961ad61f45c956ac20606795519d1761080027c4cf2aa46296a980029d53b54317d3c25c, 0x4b951a45a6fa991d94dd2aa5c676a3d4049b5065f4aa4ab52558539aa71264c24e5600029dd3c5009fea725962b1a6a9542a87516a980056271c12d52000adc8db1562a0028b2b20b35380045f9187654824e9b32626ba62, 0x37c6f8002453446880051e594d0da1800a2cac833d55000ad28e196aa80012ca619915300053aa76972a348b4dea6d50c5f4f0a013fd4c8ecac221c514d8a6a461d9520a5a6ccbe49d25e6ba625600029d53b54317d3c280, 0x62ec5c0051425e4bc0004b2b63c879000893261275580014ed2e48b4dea6d50c5fa554ba9e2804ff230eca9052ca4a9fcd9535144ced404ab5066d543a849f2a2d52a9921a48554aaad0cd11beaad55c000b07cb558002b4, 0xa1d10e6d548a8f50126a55a6f5066fcd9521562a7259aa71a656d491e44bd27543a84c5e5d545ab3556aa32e68654aa4000ab4ad0a915200071aad11a58b56800098a2cac82555a0014795f32e65c0015885cab20015b91b, 0x89924d26a968871464629a4d099a6cab00014ea9da5ca8d22d37a9b54317d3c2805615223b2a84f899e2e48c3b291d494909b35314d2b0000ac29d53b4b951a45a6f536a862fa78a554b93fa8096b43e9e557a729a136267, 0xa321d6ae0005954628cd1748ab615f51eab4d083a94d32acb1ad978ab60028f2ca67f55c005160a0140002bd596390720005b071cfb1f600097150c498d2966a98004d0a4a465480014ea9da5ca8d22d37a9b54317d3fab0, 0x90323136266927365231f61c8a6a5d45149d5026d5414f957aaf0009272793fc819169be9e280a875092354597529e48552aa8142a7557ab7572ae9952b0d86af000ab4ad0ac158000b612299532a0028bd1929b57400518, 0xa6f08212561abc0004c236ac2000fd8b1849090001fb16308210000580b184d89b000b30fdb6bac0001602bd18e31c00481536a862fd5f522a6a6d4514ab57c0045f9b2aa1334da3b34d6af800a7f17e45a6f5009fe54d48, 0x558510a2000a774e94027f5429722fa78a8d22d4da6f56120654d48aa757a3b44c55099c63ada9b27d87255f560001661fb6e957c002a18bf4ed2e48b4dea013fca9a912054dd2aa5d4feaf55f9269b063ada33b5822889b, 0xa992462528348f2b66445c4ed5880053ba749fe408c75611ae2f2788be97d404a95132314ea9e4dea8a45d46aa6a3eaf4daa9c9a624c9150691e56cc88b89dab10000e2b317dd5e000ac958868aa6001642cb1b95180004b, 0x44f5900011b45ce8ab1800590b2c630c60014ea9dab08bc9e22fc6b54497d4027f9032a544c8c53ca76b144c91d11132a64a2b36a56cc84ed588002b08d74ea9dc5e4f117d2fa804ff2a544c8c53aa7a40aa2ac4995324da, 0x97ca94fb8e6abf59c002bd580398730005b2b60fb9f7001469032060005c50fa1f0012314ec8e3de375b9d66000b30fdb736e60015eac01ba374002d95b07bcf78005b071cec1d8000ac95885a0b4001650b059f59400171, 0xb00650ca00123aafafcad2776b549782f2e4d819904ed06b5800a3cb29a0b4100145a8e02704e0016c245332664002b43606c0002b25621bab50005b2774ee800a38b64fad690001c5662fc5f8000fb8e6abf5a0004d9, 0x9853d90356791ca7ab456b15632ab6082adb5b885adf73954887c178046644100055246a01402000ab04c10b216000fd8b18555b8005693bb3760b8b7393582b68005b0724e4800a302dc5b80059020841000590b2c72d6c, 0x3a8002b456e8055a61c4dd8740028d222870001170b2875008002c64748e80022e1650e08480057ab01630b21640028a51d2122ac0053b4f117d5127f2894f2a4d63ac95953285a18d14678d284be76132566512a514b21f, 0xa79132220c64cb526b18828752394b5159192b54f4da5269da6408200152539c8c528a5a614f640ce74559094750e8ea56bade8f11dce68740028ea3b4760016323c478000fd8b185f5bc005693ef37601438ad6000e39d4, 0xaea0012f25892f5d00026d5312b6b980054497eb826f53d36ab8a96a2aa4e6454c517246b900097d2f144d46aa757ab8800918a254a29697d2f2b556c5f95c000562a754ed5845e4f117e35aa28f73c69425f2889fd404b5, 0x5611793c45f8d6a8a28c7b9e34a12f9445012d69e0c60b4996b929d918a254a2969852aa7b549ac70e90321f3b0992b3d7392f5d2a657595b1e2a1d44aed05c439c981f59c00518a3421c438000e2b3179d760009712cc68, 0x9ec81ab3c8b1055ceb556c92f35aba54e360985314685f91e2a1d77af0cd1f79bf45ef6cdf800a3a8bd1780048a6fcdf800552469f7bef0001c59a3340002616409faf00015a1a6aee0028c51a1215c800082ac54ee9d27f, 0xa9d5b4002b138e0b0160001548eaafc0b3bb5e8002da1fce76bc800af031c84b9d4743fab5d6ead60016c81b1fc3f80053aa76ac22f2788bf1ad5127f2894f14025f53b23144d6252d2aaa4d63ac95950fc7b9e34a14a4c2, 0x4be5129e28053b23144a9452d22e614aa9ed3dea4cf9ac75c90321f37f5aebcd68adb37c854fb7395eabdb9510ed2da78cd37e001658cd19a0028a13daf60028a11eaf40000dac6214428005689bf5eab7569ada0b24bafc, 0xbc5841a834000cc9c97b708117d6d00097e46294916a254b4bead95aab855fa9ce724bc9082f5ac1399968f5ac0051e594d1da3800568716b580038e76dce000ace20ab153ba749fd5845e4f117e35aa28a31ee78d28, 0xa2945c7756d000aa48d3fd7fa0028ea394720028a51d2184300053b4fea8a28cf1a5097ca253c50123144a9452d30a554f6a9358eb220643f596bcd6baf1572b6c1aaa5512b84adaf95ac005165641aebe00056e46d8cd70, 0xabd0f039887073591f241aaa95fc002ca7c8f90002b12920e41c80048aaf4398730008b85943c878001590980881100051c5b275ceb800af1546ae0c72124311cb9d7fb5b6bebceafc000e311a79cf3800517a3255ebe800, 0x794f20b757d2a65a1ef153001569621682d0001229532a6000ad9712dc5b8000b2794f28002c647f6040051d4696000051d48490800517a34584b08004bedcd6d1d790d2455145196b4eebcd4921917084d4348e112b0d76, 0xa76ac22f2788be97ca227f5012d69e47b8d73c6942a2ac420ab39bfad69bd4f4de916a50f70dbafcdcd6d1d7893246bf953ac681a664f6506a0a6208200058645a949bd2d6a490c1e517123cbea2b3310343c485602c0bce, 0x9fe8799d7bd14537a87919588002da33a6fe85c8ba1af78002943dc36db99bf00020a9d53b5611793c45f4be9fe87a809032a4cea89a171464650d5389bd4f48baa751947d5e9b353934d3e9b45b8004f188e54c0053a, 0xb2d5e8e7afe0016c1c73f35ac00082a754ed5845e4f117d2fd3c5009fe45d675b46762d9bf952a26a9d46abd53a24c9148f59c0048b28917a40c4349aa50f70db51d231b9a9e3af4fa48cbe51ea0e6cccc53881ab1d67, 0x5009feb3c8c51361254d2850f18eb1a06ace000a2289952a5143a9698558e7b206b080004153aa76ac22f2788be97d3fa6f53d59c2d265b073654e2a58a35c4cea4d90359c0056bafe99221d47a8160ac18005987edb8582, 0xa81580ebc9150733103587916a3947cd99caa7099d88b12f780011b45ce92c4800a3482ec4000a284cc998008be97c2d265b075c66ca55b0e001269ef1bb10db9adab0c00144a969556140053aa76ac22f2788be97ca253c, 0x887501ef547ac05b80016e1054ee9d27f5611793c45f4bf58a21a4d2a6f79404b5a7875ebcd4921961484c8c0889bd4f571b0f4f9ef000a7759ea4882a74ac22f2788be97ca227f5012d687d859189bd4f586954f7a21d47, 0x2a71793c45f4fea025ad3c88751ea024dac123a415494e72314a28792758d32d833a90ea72d82a50f7866c63acf5cac334d8740000dac620f618001fb163096b3800a3147456bde00020a9d53b5611793c45f4be9fcb7562, 0x2dc00245c99a8d54e9f55ea9d61c0016e1054ea9dab08bc9e22fa5f2889fe87a8087561e85c51a1aa1e4626f53ca7245c9951d4fa6ca59b151a26ba4e8740013128f90762800547a80936b048e90476139c93918a52c3800, 0x9ae93a9f0002dc3184153aa76ac22f2788be97d4027f9032a463a899189be4caa5b0f4fa34259b1600139d3590561c002c81810e800082a754ed5845e4f117d2fa7fa1ea00b743a9032a544c8c4df61e869d8a1751ea0560, 0x10454cb75788755469f0c7886426a3d40218282bcb4d84161841000a31474500a000162cb70c6a754ed5845e4f117d2fd3e918a514b493a7c002c596e18c20a9d53b5611793c45f5009bd4f48b932a3952d3e9b2966c5468, 0x111629c5c4b313a2ea764c51e2c70009e311a230009592192cd8d00111629d3bb180029da5f8be9f134478b160012b96e9d2921282b0a7c00126a55978ac0004458a6208b7000a754ed3fa80a792d55845e4f117ca225f, 0x130902c80002e284508800abb2cec78002c35b5bf4b30015e2a890973a43259000a2945c788f100053cb2cb12ca002ad2b42a059400517a3253ca78002ca592589640012c659cb24ff2c400517a34590b2000ab4b10b2965, 0xf61ec002c058c286c90002ca592c8c2c7ba66e1e5910009156c19b336000fd8b18590b000446b01641fc586345644003ef70e422c3000b0c4208400021041a3e9080014528e90620c0004c2ac210420002ae552e1dc3800, 0x2200016c81b20366800596b27312cc57a10ed2ecc800b2f5e9cbd980014509cd970007bc6eb75b2c001661fb6eadd4001652c9646c9593b2958dc119bb2addac8800a314643ed95000ab09e594000d49c687bb260015ea45, 0x2c859478cb273b63d03211aca6c2c8d99141671c687b332d82ce95297f644001510f4d82ce800a314643d07a00145e8c9512a2002ce4c4b3167443d9c001662bd5425b76740059a22166ece0003f62c615d9b00006d63110, 0x13b572c359fb4264c39b5cb440016c24532664c0014bb411e6d0800569568a65a000145e8c94b2960005059eb3e002ccd9c7b567800518a3422ece000a314643bd990014628e89d13a0012fd8da8875e2325999b53a40d39, 0x21c0005a1c96e3698002bd1682d00009db00f02d216a2f6d94438727b169400518a321c839000a2e5ecbd800a2f468b516a00145e8c954b480028b51c03e07c00514a2e3b076000b4264dd9da3000b1c17bb376600223551, 0x2b65c4b0160000b2ca488c1180022dda396b68a23441b0ce1ec01081d8ecc0fda8b32281f8bc0b496a0004816bf696d32e82c369c1b39db500015894906c0d8005a721969c0010e21b2dad3800036b188690d000ab04c10e, 0x73b1ee2658e42275eb2da83616440045388a97d2cccda9d2069cc5ba712d6c658da3e95d2544188d1ee2645cb1c75ea2591b4568ed455d360d7c46599aad6a843d425cf63400160b536a80051aa2f5696215e2bf1ead4800, 0x8d0966d600003612c92925000ecea2964b560001b530aa5516d40001382684dc7db220028c51d134268002c81302704e000b1b20629c458b7526c8d1f9d2922c5a50560ac00058d8a71152fa5999b4e62dd388825ba9e257, 0x696dfaccdae000ac82b056000a013fc5ba8710e87d0ba1b1196d0c78a32d69e45e5b642ab6b5b2c1681cc38b2183c83f19b755548efaeb6dc336d680038e77cef80057a9143f07e000ab954b8b7160008da2e730e6000449, 0x56cc89910002c9e13c20008b8594338660029d2804fe2092bc5b54310e87d0ba1b6b2a1d3f88d145514cf5b431c92cb5a78512d68565bb655c5da0aeed6eb2dae2f6586d78f263f03ea95ad000b1101daf001574b0d6d, 0xa1b6b29fdad1376c5cc205aca1d1c59ab70efbc855ad000914d59ab000b203a0740005c502a050009fe28aa25012d69e2a1a92430794332c0e9de1552322cc1e25b0b620015909808f6c0001c6234f11e2000a3caf998330, 0x288a86b1db1ac9596d99261db515e2552b615c2da00009656c768ed00012d5612624c001c5db2350819cabd62156cc005193506a0002b4999340e15b200056cb896cb620029d27fa1f4f1401445422092b925a1710e28c5b, 0x642c840027f5431ad514518f73c5404b5a785103989a10f6d2a490c1e5172043d724d54aaa5997172b43edb5af8bbc3e800ab4ad0aadb5000b0163519a30b668e2b4160b28b88a85441f6664d03e470a04acf44e1f4002a2, 0x65e2a6d8c3cb70001640981522a400451aa4c859c17aaa92b6be5b565f6dc002b765ecbc0015b2f45e80051e594ce19c000a86a8ad0577643596a905fac8d721e0cdb696c17b5b6000b01630a8b680015885f0be0028f2be, 0x2584b00051e594cf19e000ab4ad0ad15a00043150c6b5451ee78d288bc511c5db7b7017edd2dd62365499cf60316e80057cb613321e206350dea078feb7400228aa16425eadc57cb61332dcda4b70000593d2b72000a22dd, 0x543611034cc9ed456604c45076100053a1056b43eaa18d6a8a3dcf1a509fd404b58bc9e29e144a924307945c24d50edb38bb756dedc1606b817c66ade5d44ce7115a6784b00c595b486a174b020ac4b0004f60300600001b, 0x208769067896c2b0ae980f50add8005436b635aa2a749fca253c25958eb2565b622083ec7b9e2a025adb2b6c6b1034adb70d34930ed20d171e2544b6151574d42b74000505997b4df8855b8000ad0e15b6000a88a2563, 0x6d4582dc35babb6e8002a1b5b1ad5147b9e34a29d53c5009fca212cac7612dd5729993d80c25802f3e27d4fe9fb3f096000b74a86d6c6b5454e93f944a784b2b1db11041f63dcf15012d6bcdbb69ae2edc5a0ab9575addba, 0x8a31ee78a8096a5104107d2591a2d6258af831add5492183ca2e126b7642ab68fe6b6ea8bd14baa4e2d97db50fa0004b2ab6996ec002a12596b063468af94e8415ad0fb1ad5147b9e34a13fa8096b4f0a2584ae15e6a940f, 0xb756f56d1d71fcf284e844b76b6c0f92c0016f5d5578b7a001d535f08842accadb7af6f2de80056426021dbc001574b0d6d6f56e8004513276dc9601faf91a0960008a264ea95b765e07edac682580029d27f5436b635aa2, 0xacc088556d7556f800526af96d56ebad1536fc0047b9e31ae345ac4b149ada8c675b6eeb0d6d7556f8002a15b475e40d85393246dea475071a2c2800775068b45bd000b1c17bba774000411268a264e3dcf1a745e8b012c, 0x5451443e993288209405498b8499c58f296a4323dcf1a784b2df5b703f6f2345ac4b16d4633c4b77586b6bbe2580029d27f5436b635aa28a21f4c9944104a02a4c5c24ce2c794b52191ee78d3cb0b6f80fdbf999654d42dd, 0xff6e1a689a10f6cc3f8005901fc3f800a749fd50dad8d6a8a2887d3271ee78a8096b4f0a2082a924307945c24ce2c9609a10f6e9ebd99b6f615d535f13a4b00045132620a9d5b7aa807e204ad4b36dc0053a4fea86d6c6b, 0x77e9963c23cb6e07e202769c46b4c43d95e2254d60005965244a895001464d69ad000c899c9882b538adb800a2e620c400038c469dfbbf0013c5b30877ad572aeb5fb66000b8a2444800125289953614004f1288a85c59ac, 0x8f71ae78d285451443e99325958ec25b1ac95e6b287f24c3b48345c7896d2d8561ae017ec2d5291902d37a9d4a4890504deb668e4d640210e31d7481f8d16b2b885a0fa002465154dea794ed71ae20023dcf17ac6c2ae9ac, 0x8f7236942709ef37a7ccfb9fb3f1b90000fb201442a251220a9d1d7a9c1fe5512c3c8344d6224000b30fdb7235800228d8525800165acc5901fc3f800562ac8388625003497d07f000a862f1441054e93fa80a789e25adad, 0x4da64c0f9c86716b6d9db7acb6f8002c44516dc002b436f6cc0002f161072d6800a38720e40002925c510220000b64e95840012014428997ca86905228d1332622a28bd27642c979fc9ba555442583453c9ac8c0b692ba4a, 0x90a9b93d52fa615a52726d90078d3c9ac9b31816d5844e03992549291688146dbeb5a806dbdbfacb046d9d727c8db039a01000b1109dbf000b1100a010016b4f541e6f2256d68005987edbcb7900071cf51ea0009bab4a4e, 0x7c843d17b9f7df5b47f192b40e9a1c800a38ad0c919200046d1739f73e001170b2872f9000451902929b90005421f64028951148291468998a8a2f082a7489242c976e49b65507f4dc16900c514952065eadaad089000497, 0x1a26b2df8003c6344d65be001432dbdb700110e87279a2118143c8da229c245db700114630279b5a0003ec80512a862f082a74a89444c4a4148a34224af031863c46aa3571b92798c095d2547b91b0e53822091689000446, 0x8bc1f6402894491ad2ba4ba176b543db718eb6adf5bfa1e1fce1d0da9d2703e80054333ca2530a5e1fcd6044a9c158f1c858a3512aa3453861f8d42e37f4438e1800162fe9fd00048a70ce1800a3cb29a2b450012aa549e4, 0x14e83e8c75b56f8412578a2980e1c8049716d265bf96a494d608c1408902210aac2b6e1609b3cf0ce0d1ff84e000b89ff3fe0016c1e73ce000fd8b184e89000530a5e1fcd654e0ad2157f544aa81f9a29c300020a9d2a1, 0x14e96d0c7b7d43e4007d10495d25d0b8a3435301c38b72d5264aa84f50e2cdaca894dcd60a04490b2b09c30012004124ba741f463adab7c95e28a6038716d264aa24b09ea95bfb8109c002b7236c42e00005b206c805bf, 0x8f09a672dc49ec05e7c4fab8b708004fd9f971400572b2ad10d3b38a8407ee1be342f7100014942e85c0002f16105ae1800494932a1cc36713d8d3d9568970800071688d100024534e69c0045c952932e08009592152cc27, 0x4ed53264490b8f720004a98a6a0ee38004c14de35dc600114ae0a60495146e08003582811242cac37100007d84e70e3dcf1a514e96d0c7b7d20041552a89552292608a292ae0d2f0fe16aa7056892bfa7f52a8bc77d3d5c2, 0x92a54940498a565ac49921555700a68767fee5545326721ebbac20c3c5cadcb00056cb8969b94001170b28770ec002c81302985300029288d11800546390fb55fb9200025aac2805000001b5b2408810008d71852e269, 0x4997229310299a5a9032238d0e8ea29937aef84831a871670c0016010f509e22db20ce8c000824952a4a024c52b2d52e48bb92a6d11cdfb97730ffba3b9a4bd118002368b9d0dcd00046d173a3746002a29937c3558d85cc, 0xab4616e1000552469fa3f400025955b536a60015b91b630e8c0051c5b27b4f6800a348710e00099b3dae3cc14460016d0c70fa20a9d480b7c70e3dcf184f708d652f1192d6e20a0b328902210aac3706e345187892a54a95, 0x4c11acdd8005584a895000a7470d3fa8096b4f04124a9525012bdc1a93734ffa4ca8a64e3db7b20cf5c505ca52b3c56d0c740c872e63e198330aae9a8aaa7b5afaec746299d590aac2d4dfa25c9169beacc9765370ae3000, 0xa937354acb55b431cddd9929ed7eaed6d6a555a60cc2aaa88583d6537c53c0017144288400518a3423aab00010495e3dd3a3869fe9e2804952a4a05c1a93734ffa4ca8a64dbd906aad3c6e33e33506edc690a254fbeb1a5c, 0x498a556d0c7a8a53c2d044a9d22e484494df726aac977466eeacd6eabe72c8b0ac155380a7800590260560ac00006d6311622c0015b91b63472c0051c3966ec0007da7470d3fa8010495e3dcf1a5092a54a4c4474f0a05c1, 0x4de95d4027f5b431cdfc8b4b917a35a654c89826ca548b91e1399bb97971800296a2aa4e56cc84ec6ec000824af4e8e1a804fe92ae0ca9a92500a7d52a88e8e53d5529e0004153a3869fe9e2804952a4a0257b83526e69ff, 0x9189bd295c69537222f46b4f0982e5dcca8d54eaf05aa9d12648a8348f31e56c5c8f09d8a780091922d324d94a9172e6273b9800245cbc4cb4563c4c795a9dae600051e99645dcb0009714348bb900004114f91894a9d1c3, 0x8bd1aed6278a7f50ee0552ab217ee62fcb9d53abf8e892f36527dcc000b21658e81d000038acc6037380056c1932f9b50b8b98001600b8170000dfca952aa1aa3553b5957923d4e9237180053a386a013f8c70fa2092b94f, 0xba09666687b69a21c5c47b0f600093d97ba2d49c187b0f60028a141ba20028a12724e0024ba6dad2d4eb710aba00016594912624c00044a9d25eb4d5fadc2aae7800a74a013fc5b10571a45a6f91893254a96955526e4926, 0xa171462dd0d4c171a45a6fb93231264a952d7314dcdf97d73c3dd5f5f80b03d800a7470d3fd0f29f42e868c75b4a022ddc69169be460824992a54b4514c17314dcbeb9337e9553c24d2aaa4b983ff3122307d1263245554a, 0x8f74a27b4f79f270c0049d4de94e4047b494a514b52889730a7b4f79fd3e5c1dc50017167db8300070d37c80b7c92a219c300157ee782c5f870c0027f4df10e4624a29e00240c8d4e02e000082a7431d6d1c34fea028794f, 0x4dea9151c809309294a296a1712e614bea1971a4847c5074a266cf79f37300049d91925d2529452d12e615c68f94a27b4f79f37300024c49f2fae30009016f925443b8a000e19d793b71646497494a514b44b9853f927383, 0x4f293e3b8c454e1c2e744b000b20620c40014e83d8b810453e4024a8869c0e1dc53af12e4c4df536a92b524f8bc9e63baa71d01c2e71c3000ac9588700e00003d87d1054e8e194f901715251d78977327f3833860024edcc, 0x61c0004153ab9849aa1dc64da93a295cf2056b58945ea5d740002b7236c49890005b2b60fa5cf0014ea3e5289ed3de7cb839fd3fd2cd01a0741683d084c49863bc784f293a2f4da5377300053a4e13766fa9b5495aa2f5ac, 0xa2c1782f0000e2b31803000011de6ba6261c002a743aaf142e8644688620a9d126a86c3ab692aba517ad6a7933773e6bb8b8d6988c95a09cae9ae9dd4136d3c4d800a284aeea000a30306e9800a5d4dd895d2000adc8db0e, 0xa1870e2587d3c63461d37688c9c14a29698509ee809b93026c0053a1041ec5c14f9001f613a4a52d10d4a4c2a17432231e31a270e1d376897741381d74b33344dc7ca513de7ccfbba6c393ca908bd31e972fe6001784d800, 0xb8a75e4c5ccba1719bb26d49c37e29093000b006f8df0015e2a8c0261c002d6449a54965bb46aa6e70c0053a0f62e04114f90092a218d13c742e8607d3870e9bb09bb591269ba598d426c0053a0f62e04114f90092a21d0b, 0xa7520049c8b52920688d10a1d42d2bc7b1a278d4acc34411183edbeaf10eaa8d5c6ed0e6d652e136bfa0b8363cc000e39e61360003d87d1054e85c14f90109d2529452d42e21cc2a1878c68a7088c26eb60939be2a8e1b0e, 0x1054ea2348b528a5640c8da2330cf18d1a2143a85a574a51ee944f69ef3e4f31d71fd25a24b0e70737936c5253f611bb0a9a550e86a42c8bc806554b6896431a91e600006c2593f8960028c0d41a800224cfe61c0004107b, 0x99b3da8aa83988be8000930f61f44153a90109cf30c64b816a8650b4ae92a35c8191a78c68dbe4a4804ebd8492525dbb05b5f839a6f0de99aa0e912823cc0028c0de1bc0028b05b0b600038acc5f48040007d84f2004987b, 0x91875c7f1d4b09262434915f53529157f9b251836b170da0028b2b20da1b4002cc3f6de2910001530ea175728784311db15ac616e914d462e51a6a000096ab0a314600037ae8ae1a44000fd8b185d0b8002bd58038e1d000, 0xca000955d46237320f202870e65010002e280901000a2cb101f5cc000c5ee641e741621d00002368b9d03a00014596203cb9800123a838d1350001ef1badcca300028a51a5e4da9b2a4ca280003612ca29450009942d0c6, 0x96b4f04987d18c9702d45e8d69e13286d37e514a34c29789ce2e4aa24c9526a4d99232e6bfd6b4b35d6b4cc7a86808368004053d901000495231294df9ef3e67dba025575101065abc3585a34f404001640d61ac00159065, 0x26000240c8b1b67ba21a4a9189492bc7b9e26feaf1d71fd54c1cc968932198bc1a0b6809d00004af512aa45c24d50d9c073b40b6d73d6d4040026f4df4e69522e1450002083dd3a3cc9fe21c81495231292578f73c694280]
private def sub_c_0_1 : List Nat := [0x22375400552a88c862e543ba40028c0c8190000ad986ba0000ad9792f20007b930b98f3abc9611ee0028a51d22b7300004b2b63dc7b8009169fe409bf1fc36cf74434952329e280abce82a9839260c560d55274000025930, 0xa924307945c21291cb0dbd795748bd06d0009fe9e47b9e23dcebc491fd5e4b08c879c8c8553bf6d374055000ab45d6e8000a3a8c9190008f6a013fcb5a785e6e83bf20c269a58a0190d52e95bdbab031d616819000156098, 0x5885c07b8002e2525150c8000b1c17bb6154002d445c88b6ac3d86d3c76fea212d62b21aa70930001b53607b00020a9d07b1267993fa80a7920621cb54ae92a3dc8c9e294836c8b3dc36ca2d7e37e75e24c86922e80220aa, 0x70eac0003b65ced6c0fd7e0011f629d910e421cf33a0b4ced80052f454e800008c1a32d4505997ae8a8000932e1130f30005a111629a5c8bc994b81700016acb79df2e0002e18aa1903dca2ce22de0028bd1a2de5140055a, 0x61ce0ec6800a7114e2dc81a7d17222d8ba3f106c6d4956175958000aa5512dec86a9d7580048862b4e6de8008b72069f5388a717222d8ba3f130ebd8da9363aa74418fb3c69ccb5560590b2cb273b63d08d653615fad08ed, 0x3261cdadd7e0011063ecf18b914e22dd8350f8eecdaa10f64abf34bbb4422bf0000b4111dfbefabb768003827ba452ec8005582608a1140011063ec45b0ce1c220ecafd76000165b32d7eeb8004be9ae66cf64b205e7c4fa, 0x1417780045303f508f35dd00116e40d3e8fb3c620d3c73a58622cb596517229da13261ccf35425ce111df908bb176c5043c81b764cdddc0016c2edddb00045054addbb60029e27fa932d5a5cb2bb0002ebd7eafc002bf5a1, 0xbc0f61bdba06a5786d257aa5cc92f1563b284ee625de00006c9d93b000a15454c2bc40028f2be648c90000729e2b4ac8d80788fd2d25e100111aefd80bc0001f7bbfabb77c005de5cf77800441a78112ed5862106a2ec5d9, 0xafc000e382504a00158b635de09412800a3f1069e5aa1dae1dcbdd8350452c8bd8bbc0022dc81a7d1f678d1f8834f1cea06bb977ad50ed6f77700045b9034fa3ecf18834f1cea062c31165acb28b914eeeddeb2221c5a5df, 0x8790b2ec99bbb2000b2d99766d94e48b46eb7700047d8a764439087168799d03753927980045b9034fa8fc4c8831f678c5c8a71165ad3c964e74b0a06afd770b2d99b4777aeeb65b2221eefde07b1786d2595a5cc9012d84, 0x9f13e9c1cf8001546ae09d7ad790001652c9779bdda7bc6000b29647af7780008cb32deeee00088316e40d3e96b774f35d92c96701b2e8bb20022dc81a7d104f347d9e314e22cb5964e74b0a06bb8b9c223bf210d2eed8a0, 0x9e34a25ad7ebb3686d50ed70f572ee34bb222d2f33753935f8005e3bc96ea22c538b94ead422a5d616aa70440ad3f9f7cf83513ea955315df526f2ae3bcc0028a5171eb7940046b716fd089cfa00006d631132260027b017, 0x780b9cbd9e6000e1eedadb3510b02b5d9bce0028fc418fb3c6d517a1db6e9c3bca3516002242c64f6a00fadbbb3644154fabb8001589c70540a80033b60840aec800a3cb299db3b000add93b2700116e40a4aa3f1069f47d, 0x1f45c956ac2060aa85d8ea1d2dc2ee000a1295528499afc00229c458b962e9f000a3e95e262b00011169cc534bf16e9c4b59034fa3ec5cb173c69451f8829295858d89321aa257eb4f52478da2b47772ee9e6bce422f05da, 0x5ac3e8b90fb55ab095b03033c7e5552bb1d42ec0d37056639c20000036260258b0292ac4fd91b5b2b62849ce4ac7eaee11c23ab0516a0408305557a2c33eb25160005b212c0d949a3c4696c2b12367ecfd50939c95961ad6, 0xac817ab13f6b656c50939c9588281d080218262bc1322155b22d40810515ad655eaaa0a91c23a67c4b9f95a6ae95a95c0800028e5165b2aca8f02f562b60fd81d20a412849ce4acafd5c84033eb5d6084c23a52842ac3, 0x5ba0ea66350444699f037d3803e201bbc08e10c001495620c84b89900145aad2c45562596eb5d07457da809700146a8c2c658046954ab41202a201ccc9a0708430001600bca4ab158cb004c2b282703a0e83215011d6e841, 0x97a39c004749ac938430005b0af56004b5994768c01b58c2c4fdad92e256d650b058945955896a34ad28cd17a284695482f58e261595094ad17ca1aa253a2ece737010625056c2520e8ce179f108289cb62cf10c2660b043, 0x552468e3519a2f4768a4d93394252b45f9be5b01d4cc98c88816af815a57023c037a67007c3e070a454af80057a71d59516596b2166071a14b3684a568c439e3fce823b2b6578611a4bd4ae0004fea025791d00142524249, 0x48ab628bd1da28af4e3ab1564b2d642cc0e3364ce50a59b4252b2dd2bee647c11834d18873c7f9d0476578621a4bd4af800130aca8b11a38d4668b8470d6f7de9ccc2a8698002455b05c4adac4a354728b2cc0e34604c2b2, 0x7628d0babab2ea0015589649ca5da81f900006c25aae5525c4ad8b0594ad28d51958c50dccb9344e5b1679c2998888e01157c090c8a800552468e3519a2f4768a4037a67007c3e070a4548a800a294768c11815ad3cd3000, 0x2eb10a464973d2a24e9af191f2f4b62364910aa3fc8b3e276d0d4112ea0028e1fb5994624b9d36d630678c473d20000d84b130b605851c2e256d5589605eb1e8ed5a28697d2f4a091f26944a403ab2ea081e950658e66350, 0xa28aa48d1c6a3345d5a55a9b337c2022c9c936a648433394252b45f286a894e8bb39c57c29c6234c4547c1f99ac5d601bd32a855666115000b2d662bda2cb195951c2b6260589fb5b271cb894905aa76852cda1295921847, 0x808b2724da99210cce5094ad17ca1aa222a2a0aa155732e4d1389059f332681c21200028bd1da28468e30f8230f4caa8002e256e8ed14234aa68cd17569568b639923100caa155998550002d957ab002581b48ab6158ab2, 0x5b34668e516552ab8a4ab12862a1c99158127ca664c63800b5863857280f4540002e22c16551aa32a8913acfb64888e038522a0028ed142e256c8c1558685b05400009606d22ad858cb01572a92e346a8c0b0594ad26ccdf, 0x55625a8e2c4a2c70016c5f230f82034051240f5809e94bc6aa4f234256305ab3083a60ce039540014768a0b15882c1652b15654252b45f544a754b915230f820322859e7123115c0a6454002c4a2ce158603c22a0000d84b, 0x2da249ea83d6027a52f49e4684ac60b565c274c19c072a800165acc38eaf522ad8a2d47163519552ab8a4ab14860b66c99ca1295a2fa9d9bf429669c022a551c2b946180f48a800a322c48d2a9a3452558acc0e34768a518, 0x8f4530aa8515f07a52f49e4684ac60b563a701dd316325600166071a3b4528c2ab12d4716251605b17d809e94bd2791a12b182d59709d306701caa800a2f4688d1c6292ac566071a3b4528c2ab12d471625162303e016c5f, 0x3489b4ef3e01248881e2136030446094c904978e9374078001632d91627ed1fa883d10b4a600059671d5ed16a2f4648d1c6ab4ad158acc0e34768a51855625a8e1712b6461ec8f805b4252b45fa14b34aa3e010055cd23d5, 0xa2d46a8c07107c2517c03e000af56004b48ab616301b55caa68ed14a334728d5165881c68c2d93f6b326c8404593266d50939d37d2b45f9c810cce09020e48c5424353a21816943176455c99187b24ad271f552f1ea274f1, 0xb656c2c0036b1158ab257a71d662cb236525175094ad17e6ca2c9b410264d2153a21a6fce4087429668bb39c0f01f0538c4242462885132f52447f9273a287842a1c0f00051a5b02c017a5e4bf27a4d20b3ab04048000, 0xa30b6284a56b522b41902da14b345d9ce07c9792fc9e934304ea84707c000add172347184c2b26b65f4bfb227a611c2380057ab016cd1c5b14685802f53b37e848bb39c95a461e9510a25271f59892f63d1fc3d68020e03e, 0x2b8a5eba49349aa0a5d83c000b01659c757a06e8e516292ac5660719b28b26d0409c94252b45f9bf429668bb992a755104310c0b41e0325f00fa3115c1cea5eba49349aa0a5d83c000b65602cb59871d5ed16a38ac4a4d1d, 0x8c532c738438fe474238005b0b64fd8ea3e8a8871b6f0860015e9c7598b2e6cd0a59b4252b2a054318873c7f9d143c8ed0e8849981f000580b2d661c757aac5594d9a14b36848bb4ad17d164da078a8150c6299614c73a9d, 0xe2ac5594d9078aa26d5091767392b03e8a011c360e25ee14c4824850d2f41f000596b30e3abd236525175094ad1413dd0a59b1fe45d0f5009be874454cd230212909274d6254694b2240002cb59871d5eac0a14b3684a56, 0x91743d37d0e4cc10a464935214d634a975052ec23800596b30e3abd580b656c11b2928ba849ce1773641e2a84ad14023cdaa14b344824891b2f53329508523139c8290f4d54044a8d31152c847000b656c2bd580b2d642cc, 0x78aa1534da07d32423a9d0d892073c8d97b189332899180f0002bd38eb316591b2928ba852cda1295a3fce8a1f4393304291924d4406c000b2d661c757a46ca4a2e9b20f1532a807d3266d50a59b4252b4504f611c73c7f, 0x7c0015e9c7598b2c1e50a59b4252b03e8ff22e7450fa1c99a2127d4df14c362a108e0f80027855132423800236525172a8078a9e84a564912365ea6652b1082148c4fb14e22aa1992a764751598c9894649107c00284cd9, 0x4ef224480009af2ed4606c000b2d661c757a46ca4a2ea14b363fce8a1f43a4583ca1295a210424df24e4624d5252f42380057a71d662cb2365251703ca14b3684a5607c39e3fc8b9d143e8726688410937c93918935494bd, 0x6343880045894c939464d715a001602b1564af4e3acc5960f81e50a59b4245da560a639e3fce8a1f43823a5d4d89a249c9b91e9343609099024a57c895069b6538a8000ac5592cb590b3038a800c43497a892000a3253a6d, 0x8849753649e9362b53b8619af3866424e4db1ea414879e4248694f41c419c3406698122e7b05163848ca0b516362501d3a40ce001601c757ab3038acb590aac4b2b103646d5bd0949b429668bb5fa3706d48b6a214491920, 0x57b4252b2688849f629d0a59b26456a4e1c49662e8ad0009f5314451c40022549649c2b4002c059871d5e84b558b2d642b256206e8a2ab12cade8d5185894591711b1500f81e14854f37e852cda122ed2b48f9351154927d, 0x4c4a324847e1cea553bc918a697c210005b2b6165acc38e46ca4a2e57ab001e50a59b4245d9ce4aca9c1f0a80ce9a2210474fa92229c8d97a1b15084252523056a6f90e9cd3e48e99210e8acc84c4a324883e000b2d661c7, 0x13e2f03a9367f2d3ca80f5224f25e918315a0015904ba3826156517036b668a2b72b68b88d971292b128b0615004e243a813c4c60888f32024e58c8672cce891303a98c2a0002c6580eb1b10a10ce00165acc38eaf6852cd, 0xe2b2e8e2c057ab18589fb036b6555896236add64098a33461562a956956a8bd1da28468e30b22b69752fcd025d42526cc1a14b364f0bb39c95a4847e51ea546e0680c22a17e8d2144342439e21a708883a30856405aab18, 0x5902628d519a3046954ab4a28b2a8f1495621a06e29551f4264724da14b364cc9e1767392b061150bf4690a21a121cf10d384441d1842b202c617013613e2f0448757f2d3cd9141684e001e8a8000b60e384b562aca8b2cc, 0x4ac9752f92e8a7340568591511fe74092500188694a70a2db4f119667e5359632830a2a0002cb59871d5ed0991c93660d0a59aa54544a694ea0140c871500016c1c756545966071597471602bd58c2c4fd81b5b246d5baac, 0x146a8cd1896b14c6013c69a284458777b41dc002b2a2c0bd8c0350c3049d09fe1a60014026f8a7231448ad000b61602ac0974595e9c7564b2d642b13f6b316cd1c568b2a8cd1757d47aad50991c936852cd9332785d9ce, 0x9821516ac11f6ad88214a57267d5f8fa55a5c9610305546795d81a566370342a493612962cc092329c111e21a63cc808770c2144a83ac6c42840d000a2f45158d1e9329be43c4193cab5fcb8e1423b96e2ee0a261996051, 0x36b1a84c8e49b42966c9993c2ece725615110856c7f90ea546e0685024de48ca70b27897d8d313e2243a9202224061481a0340028f2b15b07ec17d1ca2f4516cab2a2c076464994df21c9bc7f8829248e2c32e6af082ad6, 0x236ac68d1712b6b2a8f518a3345c4948e884bcd0d26f1821d6462f85104fd448669604dd8c3a10b8238b4b4210055d7801d000b61601c757ab2d5884b56545a8e2cc0e246c5814945cb115bac8a354668c098558b64589fb, 0x4ac10a3a01a10c9394ecd745810264cd5532068002c0562af4e3acc596aca8b03ea129581e0428e938a852cd93d37c5dc8e93293646a469832ec0d0531cf1fe484e81241640ea5d4bf2bc0d000292b3038ab209606d5ba2e, 0xa12958364bb458a30434d553aa6664842000ac5592cb590b3038a800c43497e830000af4e3acc5974252b4e933b42966c7f9273a126d358e8a30484bb03a00165acc38eaf6852cda1206a5ea4d49124c0d0000360f81e509, 0x92699926d350d91a53681d94f32541caf3e6386a783e0009394ba6d89c074002cc38eaf565ac8562ac81e5094ad3a4ced0a59a0f80d48f936075240e751ea546e06888a0c24384249d1d025090502068004748b09dc25000, 0x5981c54a8dc0d0bfc1e000a1295a7499d07806a2fc5054e9f41f26808e92073cbd8a6a494348c3b361e472469223892ccc6034001661c75b0b2d5eac0a129580d45f0791413eaa79d2676852cd91f26e22c891ce9f140847, 0x8a611c002d95b0b0158acc38eaf5642cb2e2525595160354252b4e933b42966c991ca944372a491d4f64f0bb39c91a5dca74dd2a41e47f9208682c83eab60f8002b45942c16226e364694e2acf7ca80c1f000596b2158ab2, 0xa7b17c0d49e17723a4ca511ca0fa3d46908ea0ae3a7d4e24e23147f90e7654da984b2a0c35a7c25d33e6ec849873983084c6301397b8bc698d589103e00006e8a2ab12d4616412027a4e5a60c1180d3c2600097729d4c26e, 0x8ff21cf104c1121d46038e5ee6dc1904e59e34d0c91e72a11c002ab12c06da63562461300025f8bf1a5332684b2a0e6cc8a53011c002c038eaf565ac855812d59516236add58acc0e346155896a2942966d094ad3a4cec50, 0x92c925374a90980016c2c038eaf559516596ab025ad9a3946a8cd18590aa5572cc0e2ad158aca2362c0a4a2e56eb128a5094ad1a63d03ea14b367499d8a14f40d49e176738eca984b21ac9704792d10261ca94a239538938, 0x3f6b3038d1ca2d4252b053492bce61cf6178dbd7b8290c4002314534fa170002cb59871d5eac0a14b3684a568a14f62fa664d118a6525108722e65a494f92a643a800a200165acc38eaf6852cda1295a254404d118928c8b, 0xa12b456a5455014be76053000ac9588530a2001589490640c80024d08e0fa9a84c000b656c2c0596b30e3abd56545a852cda1295a7499d8a14f62f81a93c2ece747a8d33ca7a0470981642885c4a218a45847000ac559518, 0x9ca5b96aad28a7115d98532ca1883358f15532573b5b04210c2b2eaa821a1ef572b681ac1080045c2ca1f06b0014628d0940d0001602bd08610c0052e0cc198002a1a55504330002b6628310008a117d3c0590000c828d1f, 0xa1291ae3c934902240052e5434aa3486e4b3102aa544100214005260eed1440000569470cd07700010e56d260dd092da075000b30fdb6f0dc0022853c2dcb4a2985304219a67c6499b4a293cf60420022853c0b317d3e549, 0x4354aa20752116b9a5b5bb32280cab8660c112a75bb8fc2152338d7f124eeaa48952084002b43422140045b5601662845f4f85b96aad28a7116a95440eb32695085aa022e9bcad0ea00222d7c4b22263f554a8820045800, 0x5888b8a48b023634c4f8009092ad2c89400116d58450a925b96aad293d2d69e021aa2276ae08b11cecea90755d0420193950420029788e11c00068d9f96a238001652c83c5bf08b00116d58450a79524b72d55a527a22cb5, 0x1292b42c84399208400164b394f17709406a2ec005165880d41a8008b6ac0b757e5ab1424f45388b52410c7f4912a42383e50d54d270949775104f889767652669651422a0d4021000ab954b8e150001572a9724284002b7, 0x4a030674a661a400284a504a3364608000434e23fc4111230000509490926548890014e25ac5b88b14d2fd393cc9b1584508be5b9342665a4b569f57e09920a49c8e4f8085245aa95211d43553a8c93a5ddd01122eea2d44, 0xa936fc770f50007ec58c221dc0028a1221d4001561211ca0004b2ab6a038c000df1ac381bb82c1c400038acc5fe380000de1be382700df000b20700e000113a2ea761b800253cbb4da34c00021a7097c4145fa129a044c8b, 0x50638a270fa1c7510840e51ea0b0700c96b8b88c405e1f60b00051e57cc947d800ab20b1713771940b0005aa2963b071d72b2adf07d00051251069a47aaaa0cf6c7a1b933a30a9d1c438c840e51d43d5d19cbab23a8005a7, 0x25955b57202002534ba4da3a80029d974a5d36cad1c400284a504a337c0d2d20a21996a8c14cd17d2ea891d47bc6ea938c33994ed2105891e5d2974db2b4160008bf1854ea892891d0164ba52e9b62702c0011ea30d55, 0xa12b496a8514a09443301a9360b082247506a322e82c00034d4b1048a117d37a7c9751854ba6d0872b4820001a6374f7a96288974714cf8c2a4c8226f94c9b53b4d7208000754baa934f2b4a6dac6ddeb90c969a40472904, 0x22aa2488c9b53c4725d4685300b00024f48f2e88e0008871452e915000a6d50c9b8a09bc8390700041c88c518b2a69368d3974a588380049a9546991100150d270669755014b4511a6a688380048f35141aa18d24100026c, 0x592be444834baa542ccba8bc9b542ca71a400010d3896a34a444834d922416249aa6a56a32868831308245e0b2a3c8aa5d20e95469a8e9b2a7ab9cba0580024cc9b53d5aab60e020e0013648b8ff24c1644c20841e2f059, 0x952a154a0db3dd178754ba0b35269e56949c0752eb778f3346eb4b273a32a0d35240c47acc0d2001468fe11e00034a9c8211120b257a95a8c3aa5d549ad293936c5994f501429ee8bcddc2c8ca4bb760808e520e00010889, 0x95f4e2878d24d920621c88a1d51ea0255a1410eac107540a1e2f0ea4f021931261996348004508be9f1344cb20e000164afa712786948b926446849150b31794d0d352d2e92726d8b2348004bf0592bc10cb511234a9c907, 0x4f9360910000592bc6050f0434e2852d25aa226870439169b12e9074a326c908000592bc60021a712d46927354b140699154baa1ea3d409113a6ac4a6a7311aa7544222230504b21dc422de2db1a40012bd479d84440002c, 0xaee93ecbb8b97c3949e00012caadaa9390000bc5841b26e00240a4da8151e2f44694d5108888c1412c877108b784b96dd4e93124127a8e9b32f94792e0016462f5ac8924aea75bc5b64b8004538c49e8958008a117c2ca6f, 0x1804892ea9c25d3a491000a71118694bf0592bc6002196aa808aa5d544a7240c889a2a1d26d3991c4baa4a6fa79759cec8b96458508a061b67bab29373364f0eb9b06c1676eb8f371a4b800514a2e3cc7980097f1264c139, 0x129e2ca4729800257c5ea6e9f265a9223916639d440de4dc9e83b27e5043114a0014795f3312820016382f7764fc002b12920ec1d8002d44f2d8ccd27a002ad2c42d64f0005165641bc3780057ab2c7092e000348164af, 0x110d3648e0592be2845f4f83002ccd82431794d537a795269c44604320e4dd6cad40f24814a5145325dd4449e4de3493d29a4fca8165b8408ac79542940028f2be65855000516a380881100005e2c20c150000b110394d, 0x8931d0ab95c00098930ccb2ae00153a67996554000d2242488164af1800869c4b58a117c2cd3c4f917a6c12ea6ea6aa84434d899a4714aa7241d3428a9b329e5dd4449e4de24c6927a534aa13faca22cd814a000b1112954, 0xa704855148891ca822f1552b893e5f543a73346234bf1812d643490a8836cf716ba934f1cecb24228189cd6526f65c72d77336e2c91000a8151cb30a01dd66cb496b0002611896900095c8895faa459800071598bd4af800, 0x54517a40c8849b238aa95ca8648aa71d72d96feeb0d20012229cd40a8e3025a96c2cc230504b21dcb6c8416c0012229c8c096b5269e5bd96417db516b19a5b000071598be0b5800294454164af4bb205268d204248943cba, 0xa792c2e7d52aa8488b9557bcb574b994a0c45c8002c705eef0b9800a9d55eae9b0356528b60f1076c28b9000160fb8b6000a3caf99414a001470ef12200122257cb0912980908000592bc60021a7034890c46294a808aa5d, 0xe621990c2ea0025848250491a349720000b2578c00434e25acbf1a52c090aa2b9f0ea9cc508be166a853c4d142621c468bc9b13348251529e99cd997693e3cc498d31ce944f62e44dc9e95440c4feb288b3603480054e, 0xa6f092c001833467cd08005a5644ce19e2b267c00517a32564ac80038c469e319e000aa48d3f63380028ea37334001502a130d340c558032c001170b286a628001492e2898c3000bbf430ec40774c584c28005b206c7e0fc, 0x8a09f2725490592be2f53725d5429e02196b1e62c9aaa881b89b8fc27a0edcc13fa836a8315bc33cd9def1b2001646a00872ea690d50003483b0d200024b5007e1a1348002c8cf110e1c96950b30b4a0cb4508be9fd3c451, 0xa8e30010cb5a8693a6bd8a997394b91b2a789e2595825b6f788456736e00244539a8151c604b52cc230504b25b64207a8eebac6c80051c5b27e0b90001a40b2578c00434e02cc5e2e46c923a4695324d428d20003002cc5f, 0x4baa8a2f547a81206444b049b4e6474934ab5614754e36e7093c1c4364282de1c51a40012bd478b03baa21c500095c88c58a88710004b08e962a65ce54ec5ca2c58219af7aec56721070800488a9d20547255a720b258540, 0x1a44b53644391151ea004396041d5045e2aa572a19b219a3a0b35d8997524840c315d759b556736e348002d93ac6dc002c058c2b85700058030c61800b045ac171b2000ac4e382e05c0029c4460592bc6002196a34950115, 0x5947e230c0a79526eb39d26e8186900018143e9c02c95e34883c4c2b899e2faa05451ac160008c31d9510592b8002852d25ab43821a5d8a51862845f4f841c00021a7034a848899169412881a1a4000164af1800869c446, 0x96a70a9e13727a8189fb9d1e27080053805947e230c096add8460a026f0b103580212708004af05947e9c44c4d9118604b58d714a6892e5414dc691076ec2305013785881ac01091a4002440c0b7f758838004d922096d38, 0x88d1ee940c0042a16f14f638554883caaa695392c5bd98e985314763be3846689538a738e900005e2c20e9ce0004f41d98604b4b478cb538a00165acc38eaf4708e1000b60fd9f31c2a81bc0e10009b096d3805947e230c0, 0x9fc7480053805947e230c00432d4839df955489238cd12b5fc744bf39d3949edd31ae5ccbf98831eda0ed800a2e63cc7800a2e5fcbf800a3035c6b80089912635c684b07580002ca3f4e22626c9032bc6928a87573d51488, 0xac82784f00150ee91e6b427a4005540495119c1e600145a8e0240480022347ba5113266cf84b0c38ef000903219252589012b12f1db0000b28fd388989b240caf1a4a2a1d5cf54511a3dd283a5178eb1db3853367c258, 0x432d624c86a867a4f31641e35ddced654227080002ca3f4e22626c91110e40c461800865acaf1a4a8ae7c3a514749342678ed3993c0c83b6778e155220e77e551ce27a5ccbf9883d275a24de2a9c63d93b2e2f413d8e8d2, 0x922be8fa0000e2d20f9800a326d0da0005009fec2d713e400285c43a1a7bc004768e6984f580005947e9c44c4d9220e154e1a49646055288d1ee9458d8874aa1d0bcb592b5011d20014605e0bc0000b28fd388989b0968c0, 0x23e47c00257888a013fdc750492a4748c4e67e400106134d34fc000a3146441883000c029102e3ea002be45e96b6d49e563704a8a1d165b32b8c2fb0012b5fe729b43e67d0fa0009e34a0411a7716f98930876ca5ed11a4a, 0xa4c95e225494f0a8a1d1f512b5fc66ce55c67e08fbde10617dec9f334e7fc005264af112a4a78a789feb1aa28747d44ad7f19b395ef0833f047decc113267f0002578895269e27f10ed34931f99229288f9ffb9a47c0004b, 0x7161ccc9b4db5cd6eb91d4030ed0ac91f0011ae2f12620d1e1e2276b69388fa8833e60022f27f4af112a4c6b3ff5c02fd264f0c2cf99a77164988347878840c8cdb4a4447c4abd923e0000dac62324640001b5b240c81800, 0x4af1acf95260db112a2549af91793c2659e34a1404b5a787d0fe154acb6d8ffd700be47ec90cd6002a6b93ad7880608309a310e2ed71936b6ed0ea11f0011793fd0f3de95e35c44a887f2935494f13c69428096b4f08f9f3, 0x41a7fc000828d16b06326b0b49fe879ef3e55d62006da4d1e678d2850047c8a12a3e6fd0399f4b77794931f94472452511f0001ccc994bb76ea0831f40004184d5bb3e60004111f1da52dc591f0002086326b0b49fe879ef, 0x5686b8d70008b695e264784c27c8000828f2a013fcb5a7943e2f5ac8d09953c0c64d616aba9efaf949836c404ae7ca22549a8847edb5b5aca550fe114255034f99f4140f107696072adecff9658680951dd9598a47c00149, 0x40b594d81f4780594793066fd5490340d1340005010c04ad2cb2d516fc7d00027f500988f9126a9d3c5c3d5c3506c0d75653e826ade2db1340014027f96b4f1f99f44ae815cc4332187d00044c4c31da732787bc7d4fa000, 0x10447d50d2ea5497224a5999b175311f224c2687189c10e1c8baa578981b530d399cce1cd69a8360e29be565266829ca89a0002093fa804c47c89325999b53a78cb5a7845095102bca268a58726baba4c9dbc8861ee26175, 0x4b35492fd1f88d1ee9458d8989b0eb1eb13513a971df13955066d2223e5ec9536423e000ad98125400221d1f88cc9c0e17a688c76d25bc780efec011f00145ead51956856d2281c038002975311380023ccf15009fe5ad3c, 0x9111ec109261812d6a91c24b353ade8f13a447ee7cad3d27584d1811396443908774047c000e320514a308dc3020001651fa7113136107181548694888871181092696b53adeda71e247ea1b21b436a8bd5ba64e47c0054e, 0x6968185043c81b73d018003e4b6d010008927f0fe00089875d2cc7b88c7584d52ea5474a591f21c66048a376858280fe000b221c843ba0bc76e9af9f20000d84653ca6274800446aa3572d108b3840006902ca3f4e22626c, 0x8584f69e40d434002219c288c7c9015db08880d0255d40e829c3a13426001069936b884c002d2b2350039c7b9e221d05a0d001574b0bd6416002ae961b436a9eb5ba21082800161abb67d038006beea85020400059078b9d, 0xaeedec43ddb40647c0047b88c88ac887210ee1dd01a89f54ba9522504b7951100044689666a250016444387244a89400225a5e8a91280060978ed202544a002c88870e48aaf1b0404b6d511800bb686ad38a0696888003ad, 0x42498ebc4990d50d3b4c73f959508d79b4e3c484a220881dd6da034260023db3b0e480c00543aef6d99d9fc0000b28fd388989b2440d24bf11a3dd28b1b10c9682124c3025a91f3847f2a1a13b08888b21651e2e7508d65, 0x8f6cee7895e3516e893b87604895130000b408c1a2222a05911280058e0bddba22000ac4a4834068001589c704608c00517a34578af00005947e9c44c4d92225a92d88c3488fc6ba5c300e94b28c299e291074bf1ee9458d, 0x7e48ac002ae552e25140005a142e28d2c44e0028626a426001f7b8715647c0053805947e2302124c3025ac4c8f64b53652891034ac691f8d714a30d2ea5474883cb24267c9135438923712c907000b76f2a265d2898005a1, 0xa1d548f1aeb96b16e2cd4e2eb51241c89a789b2214804988cc0022aa1ed7cf1a3300142e86213a1a76118d0f4ff6f918800a17430ec44f44e8b43c35f32e8c4002455b065ccb80057a9143c0780008a115da745a0015491a, 0xb1b6b12cd2a3a54dd1f9aa40a38eb2914bca6c0fa21a81a22d031f40012d4baa3f0016351b48346e00266cf65072fd1b0008f31183908723f792dd233468002f1a3188342e24a333288cc0051c568650ca00045578d19b5f, 0x534a6eb2c9b4a69b65d1be5071746e0e351939893914b293652026635f574d59b1538efccd29c0002c60229c000914d89b1000914d79af000ab954b8f4800029c02ca3f11810d438f34a224dbc20e95c8ac5124c3025ad39, 0x278acc5034d55e002a4dbf21b0b15980081af109e13c000b60e89d100088aeb8f1704abc00114bcaf115680006c2329e2fe5540001602190693083a578869b244d438b36f08ac51a7147e231261814a8e928647f22ed5205, 0x444590fa000a2cb101983300145cc698d0000841651f3e920d4e4d497f50e341074af10d364898f36f08ac51a71118930c096aaa91fdaa40a47ab2db655ae2cd1aafb01641df961abaf6d5780088cf109e97b77e275579d1, 0x5394babe4685380029c02ca3e084931074af6f2a1a348b312621a6c88c300fa552a8955244b45a9c6a2aba9c000084fa48309f4e01651fa87126de1074af1462329c9a92fd5787e1522f06b3f4b42f10bd98d5d80cc11150, 0x99f4a61d4d056c00165949122244002af074150149372c96729e03627edd8bd8bc5d6ad400516a380a414800a2c1502a000a2cb101d03a0011a09703b05438c9bde52c84fd57800a700b28fc4604350e3cd2820e95c8aa37]
private def sub_c_0_2 : List Nat := [0x2c8f695f800157601e253726e4fd0308b360654a82bc0011189e97bb497949bbbf3a2276c05d77bae0ad3abb000ad83f0a71784b9fa5a17885eef2ab926e746ebbdd70569d5d0002c9671b2ab90014628e8a714e00048d72, 0x88c586aed6d306e1c45bc20e8d98502bc00056cc19830000b083a5722b10e28d38a3f118109261812d6de5438931651a29c961346a22b5574aa91fdaa40b5955dabc77e81d60b66538002ae9612c85955fd8fb4eb0400165, 0x468b6d74ac20894b829052000b0e57aa0aa0484189372c80d8462e80a4002a90310620016201b56e2c018831000b616cd1c565458179053c44022cb103980c429414062000689e326e5901b2e85860009e83b5d2b0800443, 0x5947e231074ae0849323fb54148bdbbf156276f2da440b59621a6c8a23025aadb5ba112449005774babe38b8d15dc82800aa56fee010000041c16205acb6a92bc51a7147e2302124c3025aabc77e27455d807894ddd453f, 0x6f87300002c20e95c109261800dae05a796b670b24434d947e9c2e877ec751a044a7f225d390020a0014e02c20e95e28d38a3f118109261808fed5205aca1489e97bb49795dfd8020a1d1fa304a6f4b89bcb00620c400538, 0x5380b083a578869b08a82124d47c6053896a0c4b259c06caaae01cc0a4af2d0ac520a60c1880056ec8162800b4f1188fde4b74655759e2b7f2c244856578001afbaa13a7880053805947e2302124c4f4bdda4bca416d0daa, 0xaa569c78ae87bb664e600005841d2bc434d8084930c006608aa7150912400290005380b083a578869b228d38a3f118109261800c43f0a71784b9fa5a17885ece63bf47e2ad02d650e95dd6dc490880cc114892a040018800, 0xd36d38f13c4d70e8d3f26e38ebe2c9000a70161074af10d3602124c3025ad52201702584891e21598eabc001796d253805947e2317b27a41d2bc438a2084930c096a29c5e12e5cee2c29449a7f5ddadd653a36be08b98, 0x59078b985920001082c24d47c9eda4bca732d0daa6f873000031b22a70604b5398592ce0365d0730005e5b494e01651f88c5ec9e831b22a7083a578871441092696a7316eabc593664503dd705602d80f17544dce89cc, 0xa3f118109261812d6d0daab74b2566da759eb4ce8ad6444ea89389d088b6d6b800a6e66dc5ad60004fd0d5db5a60025a82105849883a57b54b269c51f88d686dd29c8869b060100961226a9330294159678007317001b2cd, 0x5841d2bc43180bcea931f58aaf0c1abc0000b083a5722b10e28d38a3f11810926180b4ce8ae12c35b4c1ac506cbc20589d088b6d7980006d548a82f0000889d553913a1116dae100073018d915380b083a5722b10e28d38, 0x5ea49dc3b4bab8bdc0038869b6557a8005ae73018d915380b083a578871469c51f88c084934b5578590b28f159363d02d655e6b9c29449a7f5ddad9953a2e1dae9270fc4b9c5abc0015444ed5c57ebcc002d73980c6c8a9c, 0xaca1d2ef99f334af00029c05841d2bd38a3f118109261812d418d91398b5d5e5a71417001b2f82cad985e365b5c73000107058300109264aeb3502d65b800da9c51f88d63d7bd7789214973d51ab82f1bf34d24ebe000446, 0x334816b2874b6cbe88f91435afcd7d000af81d2db3045f400223540b22498ba96040b77eb28742c00012b926a3f69c505c059b54902b6c6ed5956ba780e96d82f9f567220d7c000a8058043abc8f8b5c00446b2221d02c6e, 0x8f204a9faf85f576d7ddb55d2b3ed52d3592730002aa8a34dd7ddaa592b350d2b3aa4d157a5995f60016140d7bb548b2d995d0bec001cca700b28fc4620e95c8acd146f4a0094cfa54302972aa99aa701092696b644b023f, 0x8a117e294614f8b3c0053699f49405cc446f3da8fd288c8a700052a0173127b5288c91ed2bd2b8cb4de96441a5b4ca54c83398a1436c9346e000161074ae45628d38a3f118109261812d54e1cc99f33668d2aa6e8de97528, 0x4a48dc004809189d17f80052ca52612fb000c3a20a59a6520d7d0008f71e5232f80008de954cd0172fe7b5288c91ed25a57a571969bd2c8834b69948339896648a37000a729b52501747d67c649874a27b2cf0014268fa4d, 0x4994de964419174b69929c3988d80044153923137a9c00120149a898b7116a806d898a700048088493149800a6d33e92ccd016a7167a375f14a27b4f8986be97da5c90723d4da985fe84e95a4d8c2a2d49cd59ae98e2fcd6, 0x6160016409815e2bc002c81a0340002672ab3618400099532d7d301000aa1162fa000b42774ef90f2b92f2cf0008da68cd046f13e20d2c5380028fad25aa10d1b8000174969b4cfa548dd1b286a511923351f4af4ae3e465, 0x92001590600c000284ce94a09566f50a9d53bd4e2d55a4b428f8d015e3a2764d8617384ee22c9aa1a04186b22490ac4b102063e0ac3af2b00028a5171f03e0002a923501588000a2947489112000b60ee1dc0013624ca61, 0x634f74d49c1150c7097958000ab954b906380015a1c13820015a1a935200089242b125158c978320d9d8d000a2e640c8000ab45e0bc00038c469eab190015c853d957bac60002c8130288510005b2b60fd1fa000ac84c049, 0xc622906b7bb620a2da435022d98367382c80005d00c6919971c100145831863001459590610c20028f84aa133a5282559bd42a754ef5393ba5a2d55a4b40ac1b22d760a6c30b9c2180249033f5354afcc81441e2ce318, 0x64a00025aac2704e00012da12b4273ce94a122d2450a9d53bd4e4ee968b556951f8a0979679868a4199502556033798404a2b1272424969241853ba6e48c57e714be1441e2ce0d051ec60b5d829b0124819fa990c6990158, 0x93927a2389e25b07dd51082c6539bd163000ad2ad14e29c000ad9712c658c002c65802784f0003c5792dd10867e001965aa9e23b0f15ba662002d032c658002d094ba3f1e996000a348550a80015e1a035b280009f533ccb, 0xa3f1d1234be51f361164c89c537830c9c968b499416b640124512390d65158c978308ba190000a2e610c20009cf3aa7745245942a77a9c968b55692d0a3e5aec104936e1ad0ab202ca1e0cb963640001ae32cb54da998b3f, 0x5393b96aad2a3e979679868a41995025564ac066f2778e9389234be51f51aa9cd8458c80890a76905aec1049206c69900001a01a17158927cd20002ac27c4f8004e79d53bd684844ef3ba295099d29552848b92c9b924492, 0x5a4b428fc508be4e13da7d151328d98780ccc704a1160c2ff44e8445e445c005cc22c4580011622f3808b0005582608b917000914d99b300142688a4869800273cea9deb42425099d29424b26e0c322d244922b04e096d0a, 0x5aab48541653666e03c197638d708b32c7facd0223340008de84ad04a122d244e7902d328550ea213ba5a2d55a547cb0d6daba22c8ba5e8844e0541b33701e0cbb1c6b8459963fd6681108b80048a6e0dc000abb5b684a50, 0x13a111793340014256825091692273c8169942a875105aab4a8fc42270cd0558fe6af08051045210b719a00056426022845000d41aa9656ae0015491a7f2d54001c6234f25a8000a3f10a84ad04a122d2448169942a87510, 0x5a4ce050b6f65979481597144d75a90d46e80008d2a9800dbc0036b2241e050b6d00045054db05c6dac0011746f4256825091692273c8169942a875105a547d9a5394bd1422f9384f69f4544ca3661e0330946381848b3fd, 0x5393b96951f9392124b0614dcc822fa7b4fa99e6d2558a51e11ba4999530e4a06622ecd2ae1a86dadd0b28786eebac9ed720acbbd900009cf3aa774525aab48b287832ec856e36ab54422c24096ee00277452a153bd4e2d5, 0x6dedd1bb98c0c4de1b3daab41778d3108700000593d46f0000ad98c3180008d1c67a2ddc005b5b49331ba000a30330660005a12116951f46e9792c45f9569ed3e866994db4001582704b684ad09cf3a52848b49142a754ef, 0x75ca71b074d596d521180ee3c002d25b8422854ef538b41c48a81426a1c70005aab48b29975d0daad532cbc8e240051f8be9f51bd0a9dea72774b45aab4851078b38c6037541204e01c28004f62803c4ca9ca198665b0, 0x4fb329b68006405609c4e79d53be7751f95cb3d1ba586db17e348614f69f6653856d6c718e0009cf3aa779589dd2b9b686159ec80eb93825b42674a505aab496851f5b84221210271d27ea72dfaf0e3c541b3638ff48b31c, 0x2d6c6824b480013be774b45aab4a8fb282d618024adc0d64210ad8871363dc8392b54e240035b74c275c900005e2c2083900001017d4d8080000202a60800000d8400800024595761725147b8e00139e7551f46e97a2fa7b, 0x3706d1743896586e0000b17eee24005099d29426f2d0916922854ea9dea716aad2a3f27e4a28f493361c491214ed34843480c05ac57868acf62481b4800142a754ef53829c892d0a133a52848baa751947ad2a3eb89a413e, 0x9bc75c9c50a9dea716ab483705ac578e80d0ca0624d8224909b55893b840eb79b8000c82a71585a547d8e0666dac95684e7a133a52848b4913aa774524ab17d5030171d3889c12d9df2d16a860092b716f908af0e3c54165, 0x640c703336d8a4c952ac5f9bc6195030171d1d2714d6081320dc0a20f1670683181506c8b5d82353360249037bac68ac0002b0b4a8fb1c0ccdb592ce79d33a9392d0a1294245a486413ba292558bea8180b8e9ad38a3a186, 0x63520d44cd4922c68002a18bd1ad5144fb5a41c4106db0b1322248c9229954ea9e4a5352474bd9b46ed8d0002b139e754ee5a547d2f2cf960198dc00025b425684e79d294245a48a153aa77a9c9dd2d16aad2a3e5609c272, 0x157645fc34f46044e412b3024000899129a244c002c64608c0003876f4c081a36d001464de1bc000c95beb0507ed20002b12920fc1f80055caa5c63250014dd5052d640002684d1b9ec700031a95ea895046b63400083aa1, 0x2fc16c002b10d41a80051e594d09a1000568694d280046d34268d3354533645c9950aa5e5db8900134268aa2874c7005daa01f19c088128c947e3cc7bb4318ea1d50a574b220b2059b10ed39334c0d20d68833686f1b691f, 0x9a134695d2c6390e9512378834b621a60a6691ea180ba6924d4514c9774d527c9ba9d4e42dd5caba6c16dd65b236bc829750d40011b4d09a2c721d2a246f4ae96441a5b10d3054370f5dcd2d656856bc2d86a592b158fb1d, 0x887144d59cc87573d36115a3f4e2eda1a56754a44c82a72a29c3ca9299686aa2c5aae5582b2e92fc001229562ac0003082406a4dcba800ab9574caba66b76448280046d34268aa299aa5c0585bab9575702ec1e616c00236, 0x58b55c461560a4d7624d3f0a4000bf0c00420b0931074aeb36d3cb559310e289ab3990eae7a6c22b47e9c21a56754890c82a72a29c3ca9299686aa2e858b55c461560a4d7624d3f34a0006002105849883a5759b69e5aac9, 0xb9e454109261812d56497e34a44d6e8522acdd1a10520016d6d22e0684002684cd540b800036327e282d821a2ac000bf4b50420b0931074aeb2621c513567321d5cf4d947c60538aa440090c82a72a29c3ca9299686aa2e8, 0x34b6da66da45d2d769753f8d014800052b540b083a57887144d59cc87573d36115a7147e2302124c3025a97e5d2d769fc498b2696aa552200486abd4e34a0009f96426ead41d4cd34a001ba3422fc000161074af144e643a, 0x8da684d1a574b18e43a5448de20d2d88698299d3f48f50e6680b0d551aa9a852992ed27a979374e42d84420ae1ebbd65b5e5516497558a60ddfd910a4ba2ccd9c2d816c0002c20e95e289cc87573c8ad1f0a56a902d65, 0x9a1345514cd8748dd8e00f8ce0440947b8c71e6a1a4c48e95e95d2c8834b621a6071216d40530a5f202e01a55fc3c69a2c50a860d8e80f00154d4ad460d469400071598bf43500046d34668237a574b22085b5272313785b, 0xa34801000005888750e8001416710f2b5000a1a5a93727a8789fc3b1e3756e6a1e0005250f21e00004e8627fa1b43c62800a1804c2d813000af5658c50b6002862133b1436df50f0260027b0130240025fcc250404400236, 0xb78336e9d8f77ed2c55a1e0008da68cd054533405d289ed2fd414f846f4ad4e0c561c9624131c8754b6aa811a8ca541845348f166a248e53e05c095e256adda9e54926e879cc21d473736eaa005fa05c0022e1650f57e800, 0x31c638002366393466843a5454ad4e52d0174a00901843cddace0cc26e4f49fac931021db3a1e0008da68cd054533405d289ed2fd414f846f4ad4e0c561c962414536390ea96818a795253c1377304f41d08727eba4fa965, 0x910a89300598989329c48c5269510f2b50011124da7343c0011b4d19a0a8a6680ba513d808d4652b2feaaa820253e21d2376394ad4e0c5a5a0c1874534b091e41459a8805e2f21eb54b249f93d31c5d49baeeb3805c0055a, 0xa8c34af125b9034b540c5a01e0011b4d09a2a8a66c3a46ec700580fa513da5f811aaaa56a30174ae778695e24b720696c5a3c8a0675b7601e0011b4d19a08dd511de874c722f44fa5a0c0692b50b431aaf0d200114e41caf, 0x2f3da944678c91ee3ca57a874ad4e52ca5b10d305331a52a65ea80a614bd27dc06ed2eedfa82904348002369a334145285926348004c3bc405c002369a1345514cd8748dd8e00b01f1922852802f3daa84bf02277aaaa95, 0x254645227180022326b4d527dc480090110925ab50008de27a8054573e1d52f6ed4b5454814c0a0a344ac48d512220d200002d1b4d09a28dd514cd01e34a31d289ed2fe6228201e00007a369a1345514cd8748dd8e00b, 0xa5b2a54052f6ed29eaa544a61205303b753f265389f61c8a8e7048f974e0e7f3bba9d55eae55d294d86e13bc000654115577760025ecbb49eedc0052fa60a01d13a40002a6d82fe74400295a2718b13dd0800afea9a9138f, 0x39cef01d468778001512378bd13c2cdcf8754b640a60952a0297b7694f512222574f477dc7c779cae31d0d305fd30dd257c8d14fdde3b76dd3e54fd919ef26611d284e27d8cd45683c5810a2140005250a21400173e1d2a2, 0x27a0ea7c9738d13dcbf8f931f4fea1d28736dbae0456b556445a8f177eda04ea14000b005a8b500046d1739b7360002595b1f23e40043ab9ea891bc5e89f4b654a80a5edd8efb8c0b3205304a7a891112bba1a60bf93d12b, 0x71f1de72b8ca60bfa6180f39cef09e83a9f25ce344f72fe63ea1d286d17022b0f1778001512378bd13c2cdcf8754b5454814c12a54052f6ec34a53d4488895d3d1df71f1de72b8c56ae25d0a4ba60bfa6180fa44850e73bc, 0x9029822f0599872a540530a5e9e97f3763be34a53d4488895d25ab5712e31c7ce542974def0d7778e92be40e8d04f69fbae8463e2c8b9b6bb6a8690005448de2f44f0b373e1d52d90298254a80a5edda53d4488895d3d1df, 0xb9e45410926a3e3025aa145d3686d52c959a096d3d995a6cdaa902100008416126bb641d2bc513990eae7c434d84569c51f88c3025ad2eaf91a29fb5db436aadd2c959a55959d529125282b21400173e1d2a246f13e96a8a, 0x4f15261739878c21ce60002282a5a6bc6001119c6059a5a03e9fd43398aa90a4b57789e2175dbb00580e60006ecbfaa93bc000a02982fe4280002ca4cb601960742e8460c09ea78b22a4c109cc000148161074af144e643a, 0x1526df9ac7a20022f44f19ae3e72b8c0b34b407ba18ef130e61ce27a5cc7c39bb54816b2bc90751a29fd776bb645d45e039800296a1404b2d4c43c900113e96ba1898f7a2f0cd9a92fc6b9cc8f31a2d657c554851de489, 0xaa0ac23c26a523201e30008bce3e72c4f0b203c66bde3995415847b8889a8ec05b9e2f45e946289b1e02d0d97a6ef13c42e78cf50f9552398000890a75c6f50005b00cb0baaf2917a6001600d91b20012648c4a49526cbd2, 0x9aa2645e89e165585224f0e3dc600f7376a902d657ab5f2d8468a7f5ddb7591750fd2d23d50009aa263898bd13c2cd2d554ef297cb5141665e9c2caa551244d39b5950ebbb3670e6adea80001e44ac034f2c0f4c00477, 0xa5aaa9de52f96af95e993f78954ade31f7ca0012ebe5a44a9df28004bb4886426639d3949e9882e6f940044f8bd4893c2937194b64080f9a929dea8f8230d909eda4bcb039d25b096aaa9de599266e09ea800a294748c118, 0x40ef321da1c2d12fdea80038c469e63cc001178e62a71d1488e60008bce3dc644fa5b2042c80f9ca7329127878ca4d352b0898f54e713d2e63e1cddaa40b595f283a8d14febbb6eb22ea2f01cc0009a9c4c4f8bd4893c059, 0x7ab5404800088b20e442934989824625443cf54002378bca3e27a7ab9f0e95152d515205303894d54d245bd5a789bc4857c0744dc480008bd13c2ca4c54f1a263a4723898a5d49b120240004b56ed6705042cb61602c0937, 0x49c4700057c0744ddf90004de94e4cbee0007bd355507a51e231172af931df2800b9f0e95123789f4b5454814c11782ca7a54e7d44845b88aac1328900008de2f28f89e9eae7c3a5454b68785949824149c8c4df22ee59ef, 0x31a2400045ead713cefd2da1e164fabe588cac226477496471bb52f1192d44b8a0858fb80052d96a03c895b0b004dcb013d074abcab53fa86b244b89700117ab5c4f0b2ac23bc4c3bea029e3ee7e51a263a472385ca5d4da, 0x9327b0001ef4d47602dd507a51e06c9ec6e2364002d93d87b0002378bd0eae7aa251513e96c814c0348e656b3be0b82c80f120fb93c3c66eca4d2652f118e253510796aac05042cb01605e989740f66c7c9ed3d4bc65fbcc, 0x1f0d2d91074b48ce4fa00056e46d89b130012d407d43b788d1e21f45767d00021a81ab24c413db54c89e1dbc7a60022300f225602c09605badb1a6d4339569e24c7584c74de3000a3874ce98005b2728e500052723137a53, 0xb2a2a40a601a4730efd6b120334743764f0366261f449647048000b9f0e95123789f4b62f28a902980691cc3be24066b765012d6b58e89ca20def53c05c16407c46561132e9c774967b1e33d3b4ee62d5205aca7d189dd4, 0x1edd94053ca9225df93988d08169fd43acadb189d77b23751c3bf43507300043ab9ea88ef8d2ad616696a374c110c6cd5023800221c814952208386d9184ad2a2529b236400280a5edd869000b9f0e95123789f4b687c5e, 0x4208400052d3be34a9c50f3df5ac2ca784e6f96464a949486800481b8a92939c8c3e80022345ead7396279df0b34b6412b08991dce652f118336c94b512e86a06ac93104f6d53677896444b80088d17ab5c4f3be0b82cd2d, 0xaa0ac083a657aa7bc005cf874a891bc4fa5b178ef8d296a2428785901e4724748212e7be9c1d4aa0f563d8c69e27d10d376140f4e1658012e001e9d2f4954e2403d300023068d9278d204ec3d300089205a1078c000a4971, 0x8348704b80012f73e1d2a246f13e96c5e3be34a5ad6b05c2402c80f91d2094f9ef74316e23493898a3cf525303b2a6624dd9aea52c54ba61d125c1d439f2c4e7bd288e07309988c731068fe9cc000b10fe9fd000a8ae7c3a, 0xa44256bfce57bc35e1706a7444ace704f27a0e8f317398f684399895d07bc0055a312624002a71d1488e6000120a891bc5e89e166e7c3aa5a03cef8d212e73130443903222a824a4ca41e464800da9be9e13791772cf54c4, 0x642b71b735daca592d3bde27a84484c0eb0063c005cf874a8a96a608861651bb8faa07306ca803b74be9847b9e3205254e5719488f7bdeba7312170d77487389e83a2e731cbf98f312da0c780034b0eae7a8a5fcdda611df, 0x9589b6a24d71a4dda5a88c1410b2d813727a5ccab1892ac002be03a39c7bc0043ab9ea891bc5e12ee3ce64e571824227859a5a03d304439035412547b9e236540530a5e348edc80a8863d33a638f075aa19e6b421ccc9d77, 0x71e16696a374c03646c8001b310d2b8d90002411bc4f8bca8ae7c3a01e25dc638f399394c7c8e904a7cf79564f1526910cd7bd0b8895b03fa844e721a4db0e26e8970008b85943f4340004b2ab6b0844002c64867f40052d, 0x3ea335ef42e22436641156a92e5dea34db5421c2fd918f71e4c7d3f622ea47c243000b4a3dc79a8150e3e18f0012394f9fd43444ae7c3a27a09479156422a5e1c4dd2ac0024748253e7f536a1a9bb0e0ab00087573d511cc, 0xaacc4c1c00012caadacb13001459620380700028c9b93720000d94228400227c5e6236fc7893369ee66c8887b54e9e3dc79a7ec4400397704dd1b20f85cad3c2f88761e63d8880087573d5138f399395c62aa46e03d40278, 0x284869a7b0f615644c7cf110e1c9031a8334f58a10002368b9d2b090010eae7aa246f13c4bc5e12090dde52f1b320a470caa5b2d6cc8a019ae3ce64e5718aa8079ce622450a142c566f76a954495949d4b9b9b2ec25c0838, 0x7794bc66cb51b36664748253e0e09eb641f0508892e569e17d0d1316130e26ea974db2b01c0000364c498800b2203c8930f61463e788870e5601031a87ac868003bca5b4be5ad9914003e162b3aa5512562979bb0e184916, 0x1d0dd9b1ce52ca3c8c4142788c8ac8dbc6d918a2281f134558005aab42deca100027b5acef82e54573e1d1121b23344a8e86ed3948e3de2ac4c4001f55e2b947c8d900025c485cf874a891bc4fa5b17807b8c71e73272a43, 0x12a3a272bde106f7dba363792594a13c4645646de36c88a07c4d15600173e1d2a246f13e96c5e07077c694b512e240079312ac7d53c3bc8582809880001e8de2f44f12025c1c13127b73e1d2a2a5a77c694b5ad60b9550cd, 0x1b2b9553da49cae089983800003c8956b874a8955059b9f4b51ba783ea3347411c905525cbb4db5421ec8c7b4ae815d0c77acb7803a11c0008de27c5e07077ee7c3a5443484baaa2624de96cb5ad60ba06da7140dd93c1f5, 0x1bb30898800952a2a554be4e64700024c9529294528574310e49a601b200248a4c95292942ba192025c0046b8bd13c1c05924c2400000f46f0eae7aa28bd13e9689012eaa81c02e3bf5ac694b52625588911c778336cc9f5, 0xb328ad21800ad6e3d0d0009fd3e25fc8a9ee93e7cb839bf3814f956000c684812e20f1ee78d2824cf54078971b32024625423891eaac4944e3182d25b4a557a40cdf1684c6ddcf724e55a7ccfb2620006bdd469e55800546, 0x8a52d220d095a2b528fc7f9e25787614bb74596cccec6136107f36c17eb6da590c270d422e04449320d84800b3259620d095a93c4af0ec2976e9afd51ab82745fb7a80ed5c9490c3f0c240001b2524a4002c017e2fc00592, 0x1d852edd4b48a511184b1190875d898ab2524b6b0551ab82fe07b57b38431a6b09000c4ea8d5c6f4c4c005095a2b516db6a06767207b130012d220d095a31fedd33806a185bdc5c1e243124b509062ac4e8445b6c4400444, 0x2976ea26a499872a64a9746b3668f682894ee8c30ba2000ac4e38280500016382f770d64005172e85d00055c13ad5dac000a12b456a51f9d8daaa8d5c81ec450db130005c50da1b000b29f131100110684ad15a947e7895e, 0x5700028b9772ee001640cb1960023fc41a1292240d1f6aed40d89651e2cde58cb50c2ee00007166ecdc00441a12b5168d1f9e25787614bb74d62b047f7454e56d8446a0594b237b74a0028fd095a8b45244815713c4af0ec, 0x89a92654c8f4a29ba4b361000c09898fe66a0028f2ca66ac4c0047f883425243099db20568ad4a3f3c4af0ec2976e95c313b24d62b03a5a92ee055adb08913524cc395325647974196945acc993db29d374db9765dcfbb61, 0x1d93c4f25bf90339ddc3a274b53ac9313ab9581a5d39744000ca82266aee0004b1969511848008ff10684a485a2b527895e1d852edd3099db2055c19566a08a42361088d5ec910d5b81841ad459529255c000a1292240ce7, 0x2bc3b23fc41a1347d6a2d1490ae1849e6908e8a294449ce75dd2bb8a9c0cdc8494492ae0005605b64b5dc0008834256a4f12bc3b0a5dbaaa35704e8bf6b101dbd0a02184a4fc3a500052d5c1e69091fe20d09490b456a51f, 0x79200086549b7f0b1e480003612ca1943001654d42dd6f449ddc0005a113c2a8349e25787614bb754a2ae09d17ade96e927024062e9dd45ec161929b4450432df8f1754e88002b10b0160002cb17a2f4002b10aa1540014b, 0x6f4b78d685864ae880010cb7e3c5d510c000b40a58ec450f89f10005a052c764f1a500480c599368d2eea32560a161f10008b4ee18233b24e44af2943204f2584bd5b24435a5bdf0010b1d6d492ca8a1ea8007928a1a5d99, 0x296578764f1a500480c3e221a8ed141b47be6710a85872ac16ea3e200090edd22b2ca6d0f15bf7be85618395156f88003d96fa461ef800570b422785506916a7895e1d852edd528744f7c090187c44cedf8f1218d7c558cc, 0x48114f245791120e22a5b48f2be52a867440016830428640959a282cb64627bd561279121a272bb6e52dc81168a2942b526d130879b3a000574bd33a2ba00038b3a674000ada452ba574000ab24ef59821a87ca0001a2d0, 0x58c29452800a302cc59800234719e7bcf000b422bc4f00c86eb29b091120e22a5b48f2be52a8600c0015c2d08b513e7895e1d852edd0340b4155d15917c4f95bd55c350c119d912bca50c813d8ae4acd1416567564977b5f, 0x45059627cf12bd6e98130d72b5701aadb96315ec8a436bed4cf222700c115f11bf4d52045a2946d1740ba4c000c0027895e1d852edd1bf94f741b454616730cdf8009e25787614bb75296e836879e2cc528a6988f88002c0, 0x94b741b43f79847b452bab7ec00278d289ec2cc6a12769afdc004f12bc3b0a5dba7dd741b40dba8d2a661845148f21fb000a31474520a40013c4af0ec2976ea538db528da2601747dc000b2d92b32ea984be5000b407614b, 0x674cec030002ca59115be1817646ae0ab5b6fe4003a2570b422d44f9e25787614bb754a114006156f95fb55c17af58fc127024060da5d464adf58283f00c002788ab570b407614b450595d145a2bd6e9afaeb3cc7922bbf6, 0x2976eac9208156f9514549b7e89104000b253c4af0ec2976ea943025b764515a437ca048d45807b0820001494105a8003a2570b422d44f9e25787614bb754a0035bf21afe5d51e2156275812dbb2290c091a8b00f60b503b, 0xb7da99e60c20d49bd2a4b8a8644376502740001c73a06fc002b85a116a27cf12bc3b0a5dba74401aa896a420821e8a287ec5956fadb6be798f245737e89e52be2ba0115b40b416720661a5b48f2b6e38060013c4af0ec, 0x2bc3b0a5dba901108bb17a494da10449216755661b2a0003b27894b00cae011b35ab8b6ec89945a07628650b89e6fe2d15eb745a9081d0a92436404424565d8bd24a2cada104492167556619d0000add9520800056cbb176, 0xa744dc9ebf6000b428650b654dd92d3f60014a848937744002788ec2960195c02366b570ca2d089e6fcec45a2bcb6ce833a5bed4dca8353a0002c8ad0a1942e2794ba936fc86a2b2caca92d2b36ed6d2950a79a2ce8004f1, 0x1bafd8002b85a03b0a5a282ca018e80fe9e208d9ad5c3287628650b8b457add3f68af21a3f281ba0ca9b426b7ee2d226cc348eca8002b800c08e7895e1d852edd335ab8bacca2d089e6fcec45a3cc1841aba26c6fd940c88, 0x1fd3c47614b57008d9ad5c3287616815eb754a1141655d6ca9fb0357ee0480c1b4ba8fe592b0507eca80037b6fa6d1fc80024ed35cbd727ee001680ec2968a0b2c5a9e257add45790d1f940dd090ada135bf789a91e61cc4, 0x552e455c00038c8acb29d00007188d3c138c002788ec2960195c02366b570ca2d089e6fcec45a2bd6e8e80ab655526df90d674bc9fb4b18af1fa428f1ba0969b43c8566dd8518a30001841aba26ec619509377ec000031d0, 0x1c2ca8002bd5803a4748008a117d3e156000c684853725c41e5ac7b9e34a098c508bf12aa195648f20e54817514a16555494f91d8ae21a54e32220ce544e3182d576b221cc43a431467411dbd93686f1142b8af44c4002ae, 0x782e0dfccc45f6376463fd44e96c6305a90c51aaf544800a2c31cc78000023dcf144c80c399a866b000004419169bdfe8009ef3e5fc80050ae464649749493dd0cdf916a69e08004a8cea6fb91000a8d52cde674000749fa, 0x80091e24c4044e96d3b3d29111cd328970012bd8d0902631865827c65455883c83801126202274ed00e39a65800001e94a9495231292549b300c0031a95e24254a859064c630cb04f841cab09724d3449747b9e34a2a1cfe, 0x914fe54924f7073826cd68674ce80024c80724546247507175e08008981b641a86a684c40031a20f1ee78d2895e24098cd1961184ab097900a4e54a4a5f6e85fcb0e892e0de089700041e57b1a1204c6584612ac25d3e32a, 0x6741b532c4480699240b7290123248a544e73525f4da376ce800483910f053233a00025d8d1078f73c69413144e97241c885267602db3a4c90023b4442ac9324625443c4c4002644d31da0000046cf062fc4a2093fa5fc91, 0x9ef22a7ca97530e0e701f90011793c236a92a04b92768fc7e656c3ab9ea881c5222103b066aad422c68004458a74e89880020ec684b9318bd13c485ad0b2ce95806d9073512649112e0018d1318bd13c2c890b5b1ac4b907, 0x3f3216a2276b893229331a00025e229078a61b62625c8bc9963c46b8b916cb74809187e5292734c9236471bb634001409078f73c69416e8b714e229310db1312e46b8bc2693c2659fd1e18d1f998f321511f90008da939f9, 0xbba7e6ae97b6261ccc9b5d6340028f2be63c7e40010796a25cb745b8a71162e06d8989706346b8bcc695143ab9e868fcc8090a92aa2481b887604b80012f11483c530db1312e45e4cb1e2358c68b85ba5ab1a258dc8ec264]
private def sub_c_0_3 : List Nat := [0x634e84838820da970934448d71781c26580699240b729012312a2739b5238dd9bb0008d9d089720e5ba22c5cb1c1b6a72594b91ae2f2658f0c6a56a76990991534816e531cddc8c53b2398d0008d64c63dcf187573c1c0ec, 0x62301843add0fa002263130ac08ca84060001b6bc95080a00222c780fa9962607d0014f2a1d4203ef06a2d7ca892b60200023aa0222c5c134ce9e0800a8407ed45453c76feb833a0011a04d51b506a26924f09188798f000, 0x9df43e8751fa12b454052f884d3536444904934903a3b9a0dc1b800036480900000705129e563ac803eb91078f6c7a0207da4d5f11187d00088d6ea23000512b180f8f73c50345eacb5c883cc895b5113b07daeee2cd4405, 0x2a7439a6add40d39c32d76ac0158110040fa0004ed5c11c194004efa12b5028832b515c2852cea1f43a8fad1ac60ea674adae414eaa54406f11629c5c0ac676abc9e905570caa0649b58254d390cae558a12006e002852ce, 0x5a117e3fa7c4902263c4a9903115495489ce9ce47515990a31314915a2000838380fb13d6847f49022654c8188aa2673c8c53aa7a4cc8e4a14566ccc84c4a324887d0005108383801f43e9e563ae41f68551f5a0b496a837, 0x8a095e8fb1ea870118f0008d71a2934040011412bd2d7794bc83c8052692a54b1e00003c890a7622b758a000b231ee788870e5602f25ba9f578ed21a823ef59080340fecd51535f5df5498880089f17ad6ad400041e27d1f, 0x20ef06a19d613501241c883ea990743d263c000078a78a147e2f2d44aec518f31154e3a03830062200007c50a3eb512bc7b9e360053aaa225189d231188b1719d1d6b1d01135c85a5aef2a23d3622000078a7bb6c4588800, 0xb191aa350015c25686180c002d38a208adadde0008a117c2e31e00003c890a7070aa988a804ff14687b1ea1547d682d2a1d5067385106f116a4c82888132bf3110000e188a7f8a24754000f14eaa88945e0b29e12bb14, 0xa4d4256847f490b56a24879cf61274c814a09553927b3b937a642422455b934267b87360641dc0012ae27ad001e4481c061270ef2033d49dd4f43c4b446ad5450d9c350e5c0521c47c6e5ee4060014751f23e0013c40500a, 0xa821b819051a4cc7a55c063b917277549a892d5a6d45b38770005095a11fd242d501e44a22d613b95141ac109035c273d4990e770002182c8b480791214f3b93dcb6b38d357793427b626080000964d09a0002e28610c000, 0x80c1daa8b586ab5b43cb0daca0810cc0b61a00162219432001640790f200122abd0ec1d800560aec0820300001e44853caf9074f53dd849945213434fac031188800096ab0a414800003c890a7070c4627d1f5a4b562845f, 0x6ed054002d93d07a00022452761241ab04cb0480044f8bd01095d4382000068d2f95ec44001dcb6003c890a707113e84d1f5a0b496ac508bec7a3f86e49214524526956c44309384fad36650a24f720673a6693d21ec0544, 0x2a0000801502d4a27bcf90200000b4fb02c00170b66414b840036a5e6b85ae20a82c0028fa5780917ac22b0888994ec48349891e5fa3eb367a2472759350560a8008d711226c8e4a83aa6a2478d10114bcd75193295143a, 0x62229e6527a95f4b4f1c1002b6443988741b3eaf25e3350d7c1033502a000ee5b0070c348ec50a3eb512b80f14f17a6527a95f4b6081e31d11ee78d80256c448934d69f69e0941582c64dc597e350b84b20f178c041c3dd4, 0x4c664180b4aacda9edd5c82c0016c9f13e200138c9a4a47d8723793ec00153aa699504800257b08ac2221d8a88dca40c80b2ca3935c8e92a9b523cba972a8d2a49a02c000079dcb600e18691d8a147d6a2578f73c6c045e, 0x622474890a782cac136372903659474c247c099bad9b16969da682600072413199060ff05a55c6d4098002a9234ff1fe000b609e657d7fad704a8fa578f73c6c031123a9a90826b6e5206cb28e9848f8fb4bc3e27f6141c9, 0x8bcb5095a5702b5ad3cd7f71f2be934108094c25601604c79ad0873326d797434d69e3c00a80001f47d2bc7b9e3602d831123a448538264486b2d3d5caa2d35fe026001644390877acff0005b04f32bc07d1f4af1ee78d80, 0xa4d2b56a25780950e0854203f6c2d4570b4e71ea22244bc735581c70009ad0839039a0013cc448b89793d4808f0dc9349c7000b2d661c757a2e85d0005b07ee849cd174959b80ba00003c890a7070772d830d23ac462851f, 0xa88dc9e9c8002c9ae2681600003ebfaa6ad62e81c2d44af1ee78d8089e054891c762809ad831104c0001c57f54d5ac5d44f4f349a56ad44ae03c890a762809aa91e6b421ccc9b5e5d0d35a78f004c002bfaa6ad62ea27a79, 0x8894c13d1c90747bd0bd6321369cee00001e8fac044f22429dea5a7b7e71ecdb8b3921cdb71c90016d4dc9a804afe0b29c7000b692f3729000980000fafea9ab58ba070b512bc7b9e360227a79a4d01256826b08ac2221d8, 0x4d74bd3d44d3b895aa1b143b80012bab0888761b9481900841359fb95b512cb49591c91c712560000e8f7a17ac6426d39fb00005807d7f54d5ac5d0385a895e3dcf1b0113d3c81522475a341d86e52064028e4bc41d08011, 0x9f578dba2ef4ac0001c57f54d5ac5d2d44af13d8a0168f73c53c81501edca40c8051c97883ab08894c297a6b7a9136dfd43b2d1a2611c93920000b00fafea9ab58ba070b512bc7b9e360227a7902a448132b03b0dca40107, 0x42262566000afea9ab58ba5a895e27a794c8ac0eb25e18f50cd61e695b2152c2560001ccc9b6e3920000b038afea9ab58ba5a895e27a7902a03c53b14392991581d64bd50e4012b4ac4b29792c00113ea101fb50dbac8873, 0x3ac2693248802c00007d7f54d5ac5d0385a895e3dcf1b0113d3c81522429c0b1dc2596c095b1195e9e8e4b8b2fc958b9b72900979584444207ee56acca88d8c0b000312b326430dafeb3000096556d69868001f23e0784e2, 0x8d1011c59643f6dd17781600003c39bfc7166a0ee000a8151ec117e0009e6bfaa6ad62e94011d05820a41c885129924626f53aa7a45c9951e9a66d12c0015fd5356b17513d3c8385a803c8925702ca029e11db60c51e0d43, 0xba89587c800aa3571bd256000b496851fa12b3c162661252063fa4828e0000d84b28e4b00001501e4485383854d5aebf8ba89eb513c816259109c4a5e0596029852f4f45fa3dc4c4d484135c4d3b8d3449582b4f50cc9909, 0x69a264002d2a3eb56b044201e44853ddb5bb5da57c060449f420c4a27a266b235d28f6804c800594fa0a380057a9144208400005a2f2d55a547c0a80f22429da7b6e174520960f9a4d3923c35e302146d55a05ba51ca9c06, 0x3fac42b7d699b6266be9476323e0e0000552ab9c9947001464e00990000587c8e99c91796850aa120541c09959e99a74c81a1c9412450f0320640006801e44853ad234c21074d1f88454d3ddd31321463c27d96b17066549, 0x2a03c890a71f23a4424e434c064e02509d2c6673c42a7b112a4b4d1992d5400d08ff1e073a5103200284a505a147c0aa5e59e0b2222cc1a11e128d2f1cf1fd8c8005aab4a8f80f22429da6938b7f3b1660009c844a6c29d, 0x8b9525a6d70b25666d43551426a18c80001f47ca9d80884b55692d0a12448538f95004e23fb4d491206739d5889582ae5516ab67c3ccb161359605a196320016c1d53aa0000791214f69c5134d1f20000b45e5a4b428fd09, 0x816865ad00001e448538168bcb480c9fa9c869aa6ad0a3f4240a83888454ec03199dd3be9ec7f9cf3a5282729b1230fea8852ac42551b31f24e1aa8a1350c640000fa3e54ec04425aab496811214ec6657cb5b6176c19051, 0xac051c000168bcb55692d0a3f4240a80f224064fd54d6329796782c93d1107cd805994be3fa48902755ad55d350415b81472704309b4558f001828819000ab09b136001574d43e5142dc00052f6aed54b0a070f32c584d65, 0xb00756bf01a5aa29d160ba9c8210340d034c70128dc38c40caed9c0001179684eea134be3fa4890339e4f2d5a3e7eaa69d59c8d683b55d350415b81476a16a89c5bf2185922ac0b297620b8be63aa000b8a092e2002a3d40, 0x5994be3fa4890339e4f57eb00068ea9c055099a724425fe6993ea8852a882474c33fa0751f2fd9bb0ee1c16d2c886020b503e25fdd781d00145e8d16d2da0000791202a0580cc5e5a43e5662d09dd42697c7f49120673c9e, 0x8bc0657d51fa120566c2509d206a73aa491ca22462cf058074e01d5000b496851fa1203c890a790f5fa414ef50006926a710832653753597638d411c000116253a460820000b45e5a43e40cad55a147e8481501e44853cee, 0xb42774ef90e0640001507005a2f5095a0b480c9d553a95674ce703a82428ddb95f3ba77c8702c0016851fa1363229c454bf231444933e2921048009272094aa819527c4000168bd4240c9d54ab3a67381d38007400016, 0x27122da6a489021e1aa8a1350754002d0a3e0e00b46002a07673a5e9d31092848b49120677272918a214acaa03a0016aad25a147c0a80f22429c1c01995f2d4165db8840c828a0988aa764ca6f90e252a4d4469b516ce01d, 0x11a00104b7032a8240000f5a07564f580032b480e8f902a448538385004e243b4d412dc0caa18000d5daaa070f32c6b2d6443358d04800888700e00005a40747cad0a3e0e00b46002a03c890a79ce9791ace988454d28280, 0xb007016652f8fe92240a1841310adfa2c632d41ab9651e26a0829958ab6a8a5c0b7c65c40e800903600b0a0758260e51a3e86ebe8b3b1900145e8d1672ce000593d05f40029796411b671a8565963576d9b554580016008d, 0x3aa0013f9e36ecdb151193b5a860000f98f73c4079a8717684c9b5c20b3b0b237221320108209000bcd5fa10068804ea80001ebbed238bb4264dae1c0001500888f90000e00b46002a03c8951f5a0b496a81d1f27564f019, 0x1e4487cc7b8993c6c01d5b221cc43a0d3b9790870345d6754001652c9779bd90e21c0000781d07005a3044f5014bc7cc7b9e36022f27a9956c18a44c7794c00a91214e700b22f33aaf18d4209046e2c3fa184bf01226d43, 0xb7f11241257a8151d5aa4d10459a408414d4d5e34370a87508645c33aa0029fd2f1249eaa15436b570ec10686e0002b59df8ee445ad00051146d4120934b2ee5d48b546d5c002974dd26d0480003b13e97d305000e00b460, 0x2d1800aa7a5014be655b03aa9791a86d8852012ba4a510a258a494a4148e478c75b51a264244b7c6b2b754395a76a3c4974c27540051c3b4768000984889100001d89f4c00b0388bc9ea6552f6d73954046002a754f19df, 0x46a4ac0b0389947540aa5e23aa4e41a653ad50d8a4805112aa579e301e44853d264b00e89bc85488866d25657175ddc78001a278c9bb632c8910000154bc7540ec4fb601b58a48388aa26a1cd48d14911a80003b13e2f038, 0x7005a300154bc8d52b99d8849fc8ec880da8d4000154bc7540ec4f8bc0e00b46001f1ee78d2846a4ae57cca23b10a40293494a2261c839553dd32cf93ace3e6426261ce0dc9a5449f25d1a8009bf3813ab9300007627c5e, 0x9d85acc9c10716dd0d413f57eebc001d503b13c1c0168c038a5791d71e388005403c634488b8f0007540e83802d1812b96ea8f5011ac4f02a03c890a710576e41c89b7950d44cd41eb1a27834d936344710e20007540ec4f, 0x62278c740704cb20d49a103b8d36d3baf7a10420a9505e0591743aa414ebc0000f14e4481c01d89ec440b4601c51ee78d8046b1308ec5e25675665265906a4d081dc69b69e579e3430e2dba1a827eafde80008f73c4ee00f, 0x8891eceac5e07005a3000f22429da6da76751a2021c7430e2ce3800b602a678d28a4f3d91f58038e71c0044f3c6346a1d4203ecead4164380ce80000f03a38a3dcf1b008d6261d589f1781c0168c04485392b8252be6511d, 0x75f6c18a1c720ecea9e54978358eb854340d5484d4882a07600a800885202c2b3a0003880ec4f75f6c18a47b9e34a0ea83802d1800791214e344e3d910e621ef1b8b6e80960254303f798e380003b13c688e275f6c18a235, 0x5a143a73a7c5ab4f083cc895b5102981d11322e49c904a09bc60a515192325ea96134002a2c78b541bdd98fb0c407400526a4e1bab90bc1a958e1e127b2e281a90160000e00791202a05a3001d89e7551a8e28f7132224f1, 0x9a89325fc8c9ee9492a26f9f337d0f48b9f6960eb8c78d12b6a1d4480a7c81a2de4057504d000a7841e5ad1f5a0b496ac5f2a69f00b4c895a26aa20531820753108990722d4926f918058002d08f022460c8b1820028550f, 0xac6a26b321cb9a058000380fab440781502d1793c10713511436a5989931e56a654ed1e00b0000fa0e16880f02a05a2f0594f041e0189a98e9652c4834992312a21e1340023dcf1a5117a9e10707003c37a621d162a41c88, 0x4a88780b0005431102d9d852717c821568ec9915387d9b287a4dd68134001432a15361f65cc6949e1f4002835312e43e80063441cddc83527112a4c880b67611b3a112f1ee2f44f9a89929e27897e05abd1081d849956c5f, 0xb1c17bb938e0023dcf12fe621111e91c400278c5f5132314ea9e9c136a7d86f1d05ac399e66787c8ac8ec1f63040052a5434b84d4032081f66ccda54b5a04d00054e1bc743001340018d10737720d49c8802c2692648c, 0x6ee4405b3b0c6883c835268d9d089796b1ee78d2802c962004ad9909863b09a89f3523427897f50dfc8c124c931e948c51e1bd2a3914a49be5ccfb1c43eed55a12f45e6dd1c70567540b00056ecc8ea800a2d4701582b, 0xe07acfe565436304a854494b29d379469780580048350641e35aa18a5184ab24c918a4d2a21e4e75254352e12f2d4740cc1347adb99fcaca86c60950a8929480a6fb352f06d00058883c608005903684d0009b33693482b, 0x6261ccc9b5d2f20023d8061c4000fa1562b83680046b120a88480006346ee440164b71ac482a202c000ddc880b67618d107906a4dd089702d1ae29461a54a86972864f85592648c4a894939a1e05700130cc89c6a0c6d300, 0x12096e40a8a12e962474448f73c6945e29ed2206354ea6ea80973a120f2d46d179a8715ea21bbbae7549b9f42a86c2b29fc0004dcb521c7d505ccc9f4000592ce35f3aa000b0d5dada5ec4593f3760023dcf11c47e6ae97b, 0x27edd8c6d3c57d2962b82748eee952800a3caf995abe0011ecb259c5d60da2bd433f228d8a000a88a94b259c06abad6880026e4f4b543827e22cb28ab7b50091caa5000995c617339c4f51a80090123139a0f00005a57c53, 0xa51206f14f6888a2a4729f52f374fe1945a2c50972a050aa96df90763564accb32aa4c55938ab038fe939c8c1b2558ae2a50011ee2bb2ba86420fc942664001159c6296cac0047b5d754a2bd433f228d8d0008a6a94b259c, 0x2b91a6a1979aec65039b132f20023dcf1a5005a57c5312096e40de29ecfe545488a6ea809709720e9622248e52ea7e6ecfb3f883c6cc508be55a3b1d446a188bfaa53f80025a8168a625e578904b7222a70c64b11ee78d37, 0x8a117cab4694e6a423b5434ca320715769cb366c887310e2e51ad5f476775ec9bbbae754d69f41b4000e35de46a001640b9172000fe47b9e34a00b4af8a62412dc81bc53d94548818c25ea75375404b9d090791c83c6c956, 0x74241cbc8da9782e46cc809189508e1dd8ec9853e4c71720010d2657a4774000c62ad1a63b5434cb5da6d0b95495a97e0b900025cbc9d73f91ee78d2802d2be298904b7206f14f691031aa7537540e8483cb553e83c6d0d9, 0xa1141c5c800120a80ae4690b298523cd549f4226fd07706470bc8008bb3fa7fd0123847000505a0647000293120a814d26f29f2322f95c8d2a41492619b335d278da0007f00b4af8a62412dc81514a144bc88a9d4dd5012e, 0x50a31a9bcb58f73c6474bc97c75d37a471c5296a21bb3aafc89bb2427a3880001695f14c4825b902a16445375404b9d089720f1ee78d2851578a7b3f93f82e62245a95436a5e29f2f2364eec8c8ec7adc8a6148ee0e6a91c, 0x95f14c482a04b722240d4e18c2e6584612ac499254804f8caa01a624cb1cea18e228c75cca335b421ccfcadbada058000168a72bc4825b910e85500b9961184ab10790292a4027c65500d328974c51cea1cc791895107cd1, 0x26f5499c303b7e784005a1326d6cee8008833c6c887310e7c88f97935a385ef8681c20016c9e12f200220d3ca932d6aed6d3776b9c39000e64700006d54320cab286498ff6460e200114e2286d1720004b9078f73c5d0816, 0x54131e20d3ca9275e5a8e13ba7d1a11a85216e0f0a061c2000fe1655215b493b4dae42f1b2d956f96a9480003f8595a5d51ab82f1bd366b54a40001fc5ea49cfe000696e1aae1fc000cec1dbf20a8786a92f23e800046599, 0x96b1ee78d494f94f2710e113b572a88c318f67dfe11c73a49c7080069ad3c9991c0011ae57aa002d1304bc614c29f263c41a794dc974d13af1ee788e12007c9f92261c20023dcf102d34635cafa6e472260978c29853e4e2, 0x3c20008aa939012a5439cc00120149a969523880001689825e30a618d710483a7ca7838a578e125ca829bb2aa8655a639eb8eb00c741cc3ea5e5f90e100118635caf1c2a80931561c200235caf25d3440b44c12f18530c41, 0x2092fc608005901f03e0005902d85b00002d1304bc614c31acebc4120f2d63dcf11c310a402931c449a41ca901e1b5254af886730975373c231d34cd78eb71aa1a6d2012b0dd9d53e4fc9130e1000a154d48b44e9292948c, 0x1b43680010702d1305cc4112f1ee788e11832bc4826054520542c8b1c4364a7c80182000ab15c1c40012c0b93af2d51b06d907221498c74c15269e4ada89014b0a0618375eb1d6522849eca43c140d485b07c696e0493556, 0xaa6a56a31d6abd50c199503cd550f48731e2776c781600005a261071b52bc36c8818e2e641a9318225cebc41b929be46289b8317c2c90452517a3b07d4d33643e80002d1304b8c18a4960838b988224130481514a165548b, 0xb421ccc9b4b6b83c47080002ae1cd438b7e840ac8c2c69769c6d0005261b6418c1000a8a1d5cfa5a25c0025e900a4d444aa0fa0023dcf196a41c4b816883130eb8b91831492c0da8a32be5686d907221498c7a781f645a86, 0x2b89aee45344e0a6eacd4e9bec5c97b4d3f021c391f2bc8708004f12a1544b09f2444d2c7895c0008da5b4839549ac70d2aa5cdd9551e883438a458b820853c0059652c4100022011edd4710005965244788f000b50e10da, 0x9f6e466994f0011122e0168b49fc60c7b9e314a5b0971a278d1b25e25b1409326c29e70870a104d6054ae2f02c8888bd9e1642f12de1e90016aad0dba3c20013f8c14bd1409312d4d878c68cf1a554b94309c6ecaaac2102, 0x9a078cdd9e93d20022f27912f340f18d14ff4b470d72178708f48009949e9129372c80d9759c200005a2d1e31a29fe290978b92da2247b9e34a11b0c14bc9b096c5024c53ce145e9a805470a6397efe4f4d843a90b21723b, 0x554c7cf487e1796f1a5bc0b4e5700007210eb4ac8ab63d2f62ca87e0ef3383f00014f6d2689e90011122945c02d1693f87d12e53e681e31a32da3dcf18bc3853ccca4cb20d49a103d36120815c5e0591113213c238400097, 0x179572a8bfc69a570001e31a33c4b20f13e82745e55caa2ff152aa500078c68c0b69b69d528009e27c9a59f4001340f18d19e2586ae97b3c222cae1f470e9ac632262b80013fdbe44c0003935c32664a351f40013c4ae2f0, 0x1c22ac9392d1fc891135a7179572a8b4d7f8384004448a51700b45a4fe1f44b94f9a078c68cb68f73c47095ca5b5c8f4d95178e8a16164b4e4fda5de510e1c9be0e100025e681e31a33c6c202aa4c408ae2a53c4d7ed389d, 0x549100006bb2ad09223c30ee3de642440011263a26154a00163238470000390039d8570000fc32464c0080324c00c00442172498a780002d1122d4528b89fc3ec501c24987080002d14a2d09729f340f18d14ff1123dcf1, 0x1d977d64000210276ae58677e00d60bb358c002d6c608ec9f96180002c3854094f8f63b0841e49d73c4934504bd1ae30aa1540968c32679a2572efa3854b50d225e0488002688161c31853f46b8f63b0842447b021d61b3b, 0x5431122fa7c5ea0016ca7f4f117d502a195ebd4004428a09696c800788fd2d22d10011ee788161c2790762818a04985cc45a729ad634530f68d84bac39d6b22f0d2aa5cdd8e958476c2e2e448b1370687107b00111ac8872, 0x15365556ab37041ec002368f63b0844f1bb578168d2aa5c5c174ae72f6bf0005328f63b17ad42a8607cb80938985c000532542bd626449b1c7ac930595ea0029925c88abd4932f5000b657aa7f8ed1ce4426a4b712a57a61, 0x35853c0047b1d84200b0e13c8a067894f25a91229c4546c97d3587b58d1ae97170649690bda0377eb9c2207b000058708975871ec761083c93ad40cf18a049a29c451728da9ca6b58c1ed7e003b46da8b2165b094b6b952a, 0x796478000b279abf0005299a0b18001e49d6a04b745388a97e4014f51092a4748d4ea9100007b898316958161c279275a818a049a29c454d69724014f84f1ae2f24a12e9e532c8d8f09d53b48e990965414924060002d9d8, 0x4c679275a253f3042a19c28d11623a13d074908e100095e4fd3c989994bc4742420005ed60a0d6cc61c0009758c79275a81b2135144cbf23c4124729d1d43a8004f1b013ac5c48d7c89d6ab11e2cf37905de45f8909b4187, 0xf71300b0e150231695a0348849a2126b9068413547b9d6790ae0971d842278c5e58c9e5688a7b003aa6528f30e894e11f9bc950e341fd0232391f11e208478002753fb009004dd52e7f40045e02c9e66507089838540c42, 0x542708fe800262b669d09ca5520dbb2934986fd0811e2a00d4e10008af2992391e00005870a810f713e209315b24983d80002c3854087b89880c8f46b542b66299260f60010187b898316958161c2a052212623cb648f000, 0x9d67602d9ac63400098ad9179544633769066fc1524c2a0bf88f03562e0009887b01e058709e49d6a063dcf1542968c3293906168632015f8fd89bcb16286ed8a00089e9097e0008b510675a0337e908001e45026b101800, 0xa876f239b323a16ead3b3a696cc8005aa89f106c88878f7152a052ba59432302648dc67d1d9c64565959d0000e464db51bf3a8ed1990000f603c0b0e13c93ad40c7b9e29ac2d2fc402fd8ddcb165400295a27427430f2281, 0x8ae436c9544450595af8233b06fd758357ece8940b639104f69d13721a0000b0e18c29f898b1a502b643d80f3c93ae3dcf12f6785954834984793b4e32fecc9923420aaca8004f1adb5756db020e4d08004f13c203cbdd6d, 0x1c279275a818f6ca91290db5568451d43b7915ef1b325d66fdfb32a000889af8c66640000b0e13c88958a1316353ad40c7b3f350ede10d0e4775b29bf2c8dd9d110d0001ec0b0e19d68b486965674d948680088313e2d235, 0x1c279275a818f73c58a317384ca9bb572b2ae88b213fbca5ec86daab42df0868008f73c40b0e15033acf207b01ec518b9c26544c4dfd26054bf25626b420540b2035664bfab697b3c21f9a5b1fb4f6f0e332a0004c43d816, 0x4b520ca824c2c8479990352f67857f31f0fd656de34b62969c8680038c594b222b32669dc9344b1f5258a0003c93ad409c24b480ceb82390a805fb1c2000dd8f4ba25665909f97b44ad7d759d71fc0d5a99c20001ec07816, 0xa5b4a9d116406c4fcbda255d6708000bcaa231a41c45526969bb1bf0545415511e0001ec078161c279275a818f73c4989fd21a3198bc834b4a4c8680021a4c470b1a02ca056c87b01e79275c7b9e2708df82a5f84b535a10, 0x30c80cdf82326e8041b10d0011ee788161c2a06759e40f603c8691e3846fcfea0338400135c454211ee788161c2a06759e40f603c8691e6346fc151f25e0541b509c5fc590c99e9b2accaecd6d2f6786de34b78169cfe800, 0x62ec80001ee1b6dd58b8003c8a06759fd20922e612707f3261c1a4f726c50000b891b2493aa479bd30dc1bf93fa00275a8188520101a84494b6a458b83840009732023c0003d80f02c384f24eb5031ee7890d23c70950a5a, 0xbb36aade5e064000086c4c8821ec078161c279275c7b9e34a150aa030d14d619c24bc4b5364614fcc80eba613e4da8fa4e332769c9ab87aba6a0d6b5f714590b29137ba7080001b26a4d4004413c93ad40b0e8927f58a284, 0x3514ba9535f6ec596ecdbcbc6fc6f05aa64000086c4c1c205a75a0325a1ee3dcf13c9104f934bb4e70807a8170f574d435f2c85947881035ac804883b40cdda05dd9b0066ade3f36400008687b01e058709e426ef8dee82a, 0x64000222c53a5d7204d9d28343899000002c385409c28a04362091e5871303d80f3c93ae3dcf1a50c80ebb0e8927f58a24a62ec50001c202c38486c4123cb0e2607b01e79275a818f73c5019f26d44b5a5da7326e1d9055d, 0x21b1300b0e19d67096d26c406708000161c2a04e145021b1048f2c38981ec079e49d71ee78d2862914e228b9a554e5bb320170a6d871d7b1d538f936a40407ce10003c93ad40904494c5e45cc2536fe5c9b8353600245b20, 0x4410e4e10000f603c0b0e13c93ad40c7b9e243620c4c23cb0ce109d179572a88c77f8a6c968fe6284340044101f10a400b9526891254c3b4e2e1a6c8b24f65d1039f628002a8d5c13b61ad09936b8590b2af36fd69d4d800, 0x11ee78d51ab8275fe07b01e2f086c6b070b52278161c279275a813844b52f29b6ec31a0258488abc0a85432c8ba19920a38400063c7b9e3546ae09d0f6436358385a913c0b0e150310a400b952692a41cc317031a459d6, 0x179572a8bfc3851306344564150ede404430b46f25aa384000e144c18d1140b0e150320d49c7b9e3546ae09d7f81ec078bc21b1ac1c2d489e79275ae1046c5189da1640000c39f962800007af02a0b70b25a7664b84bdae1, 0x5c20000b0e19d67903d90d8d60e16a1c264113007c7b9e2caacab74350d8d89ac144ae040001501ee2dfa14324f64559b4b6540022647b9e3684391936d4d7011ac13f2c800010d8d61ec0ac4f8bc03c0b0e19d71ee7889d, 0x2c8fc911dbc70cb450c000b55686f1cfa6c6dd1c30000e48610c000a8607ea1445b50c8135a017020002d023068e41900008987083d90d8d60e16a44f01e058709e49d71ee78b20702409c5d95350c4c118340b480cf92e1, 0x43165595223b4288c0044c02c386759e48f73c43d90d8d670a0200f43165595072070b50c9b6a0475c80ab5c2c8595609f926f036de2adb4ee091180021b0123446b0f605627c5e01e058709e49d71ee96943430e2dba363, 0x1e058709e49d6a052258e6ed6ecf9d950e53e9220008987080b10d89f1793cc6b0f60541c2d401e384f24eb502b85c0c044471152226b4cadda162038f15c8ea23c0d70b86422300070886c6b0f603c0b0e19d71ee78c04, 0x655655ba1a86c6c4cb2023068168a82e10001c8c9b6a5b608d568008f73c5118ab3844363587b02a0e16a00f02c384f24eb8089110c572b2acaad0872326d2dae5a72c90352200021b0123dcf14462ae261c20f71ac1c2d4, 0x2c8ba1010003841ec86c6b070b522780f02c384f24eb5031ee78c4c4462ad2238155ab848138bb2add0d43136da08c1a05ab5421ca83662c888c0047b02c386759e40f6436358385a870a264f14462ad40c4f488e055680f, 0x4f21ee358385a803c70ceb5031ee78d28a5a97a21480172a4c60a0349486241cca5b475d32b0e3fa7f4002233841ec86c6b070b522780f02c384f24eb5031ee78c04b0880cf912d4bcda8c981f1b48090826b44a541781e1, 0x5a547d3907d8484216db4b08969c793776a05ec708004bca224607d0011403e87b0011ee788161c33acf207b01e436358385a8054e12234047f6b9595655684391936b8da8b20fe81ad2ed3816000809119c202c43627c5e, 0xa12b4274a5091692240cee8a475e49282a3e9c83ec69a15439a65109092707f29c5aab4ab90a71c219a12175210bc96e044b4e3c9a83212c3576d55a06f4384002d03af2707f50a9cf42674a5091692240d0e6994414e2d5, 0x1c36129336aac11a5344ca0cc250f3024b40bc97435b08953960c9c1c200273d095a13a52848b4912068fcee8a49c83ec5f4f68de8550e6994414e2d55a41b853d951c3091b556021065c96a6869732ad3d2a6de384004e7, 0x2ce0e4fec0f411270b11fe000b12ad1622c4001b540faa27f4001493fc7080027b32e79891024b40ba0c60f20c4285af374188de272bde21a00273d095a13a52848b4912068fcee8a49c83ec5f4f68de8550e6994416aad2, 0xa820aa55c5f4f68de644693d040ac24c396ca72d805621a7f9ae3bab55681d298d2cf741bbc1a92569c1aa02a98d359c10836af6638a3b21a0015a1b536a0016221640400284ad09d294245a489872056aad22c86320d1c2, 0x91692240cee8a51711b85149320e5507b4e41f62fa7b1c35e05f86eb0949a6410d9949a06206f2910816f1081880000b4e7a12b4274a5091692240d0aa1cd32884ee8a4b568fad28b89265507b4e41f428c831c22fc37526, 0x5fa940ff000ab88d85e09d3b35042b314627680f40000328de578e195347e212d0a1311444c8b8ff24d282514df26e460d351291d4146921a0028fc425a14252448b8ff24d37a96918384000165aab496851fa1339e74a50, 0x3d07f944c8e41e7a000016a1347d690c45a12780c90746f2bcf4551ab838654c448855265aad551123107d1553d266704ad4a09bea247f1cf54e3e89f147755ae5ab5e622cff1c23fc002852cea133c455d6d4008e4c23ce]
private def sub_c_0_4 : List Nat := [0x95e8d96849e17841c70ca988947cf40320a31f4ff2898be559494783d00000ca3795e38654d1f8855256aad25a123107c9991c9be8ac7f95b54ea209fb564ec7634d3fc0000b0c40328de579071c32a56849e888b4a8fd09, 0xa3f10aa4ad55a4b4284a3795e8d8869e83fd23107c9991c94137aa4a2b1fe568e7a8d54ea255e13e1589dd7006b516b1daa0644f6b92e906a0016851fa12a254ac5f2ac76645a924a11e123a511a7368ff00002c3100ca37, 0x111123d7792034e4d9b0a9cc4c9d80002d47c6244406b184ab01920f1093e0e1952b55692d0a1323107c994a09bd522998fe87873c531289d89dcc651f366b5d7fb0439c00453b8e9664893b0000586201920e38654c44, 0xa932a625dcd4435949d8cf8c28dc86caf3fc33c0051f4f83123a0ba2e433c002c019e310000165a147e848c403311083c42a92386548358c29f0ab0e7512a54f89408a722e3f8514a29429e5cd4435949dc744eca2e53835, 0xa1414467cee9de0643c45296d1fd4e4e746e1ec5059c4933a641caa4e41f62fb180dd506931028d2e013415380c2783d80013d572a8d9f13c0000b05106ab428fd0996a41c44d9c88522e3fa504a29be74c8c9cf11070c93, 0x5a48de9356395a4f6a2545b540c9d9ae95e70186600006a0583dc5c9dd2d6ccc5346d64ace318a3f6316aad28be558374618f173e9310254e52256ce4a88332a2b0d0640740e800b1d14e2558b19e0001a8165aab496851f, 0x4f6d23821ce0003dc5303a5101a8168b93ba5ad9946d64ace318a3f632a4ad51991853e0c41745c8bc90361b516be077b540c9c132427a3300007b8a6074a203502d172774b5b328dac959c6311f678d1fb195269f2d5, 0xd66a04cc38938f80d703500147e2fc50a153bd4e4ee968b55690781416718c06ea820a814cae8d28dc8138003a0000b51f5a4b541a87bb1914e22c5c8fa33d1b4eeb255265ad99b38c600e94419839daedaab403b1bd816, 0x46f42a77a9c9dd2d01a8a9ae565435b6f4760d4002d2a3e1991bc50a153bd4e4ee968b556806ea83498815b09900d5b787b6e8591bb835000dbdba3771e4620c60a86f06a08c00ab126e520a1c7b81ec005a74768e4540a1, 0x9601980e8009cf3a8dc51f8bf4267495802c955282679b0a9c0ece61901026f12da153bd4e4ee968b55692d046f3281a96536665cda35cb54cb03d963b08db2b95957cc0740023b472f65f010887176c3587b000b4a8f866, 0x5aab483e9435092a99a13822e6a2ae0a1ac05943c197b083f9b2b6c6976a99657214e421ec07b000b4284ce94a122e754ef9dcb556951f8a52b92a8665081025845f4fb328975370dc0d4004e79d53be772d2a3e5600ecae, 0x9deb4a7703546e1ee2f8cc0cc250839535aacd09c3850c35716e36bac0422c242406a002254694b041c002954f6a366527d02d2a92aa919b0330004e7a3e076214e99d49ca46035a12b412848b490a564a153a153bd4e4ee, 0x2d2aa29a5509d17d46a919b0138002a14bf2ba462895112a8270005621381a8005a142673ce94a122e754eea3e07621272918a543dc5f51a0d40b4aa4aaa466c01d001425684e79d294245a4803b3aa8fc424e52314ac94, 0x5a122d4684e4fa1ed48a7b9ca9214ac9463c764194ef9dcb552a9f78a48de91d4c9912124b9724dd70ca28aa1985e08380058e0bdde8cc0013623c2550f600284ad09cf3a52848b4913aa8fc424e52314ac9403a14677cee, 0x97c45c0025852f2588b80009d425684e79d294245a489d547e21272918a564a01d0a33bd6aad28bec793da8d4fa1ed4890797c43585a59a99318975370dc41c0048492e9b886800a3f17e73ce99d51093948ca129400e851, 0x17f74c8411c198002a3a5728f0804e93b001425684e79d294245a489d547e21272918a564a4ef20ea104a4ee95d46c3ea3709c074288325ab5326444a92e4353b97297d396e19f728a2a86617819800245c8c52a9608b90d, 0x2a6074194b45aab4ab057813c2fea8c0769a420ac0004f63a4fd0ba29000273ce99d547e21272918b4284a5091641d424ef09d3ba5707d22f2aca1a3752a54c0e851968b55694c84ef396650cc8f09565f10d3af5809d89e, 0xa2b4284ce79d294245cea9df3ba8fc424e52314a84e20ea125707d22f2ac6627b290560ebc4a92e434284be4aa39a3c27798c1c0745ce09c00083ce79d53ba77ce9a3f1093948c5a14252848b5092b8a184e2709214ac94, 0x5686f46600057a91440881001251344784aa91a5f4aa4dc2fc0004ea3e97a2fa679cf3a6754504e407428b1ea129416849625b22c1aa48a153bd4e2d55a41b8548df17f090845bb0a00f261c941a89a07007b51a2a40001d, 0xbc5841415200273d095a13a52848b49124a4b4ea9df2102701d06a144194ee5ab47d1ba5e8a117d3927b4ce2a6934699901405fa8c0791e03d8811cc91864347b86330168df05a0028f2ca69437c00516a380b416800, 0x5b14a5725520ea854345f92899d340bf9b51a54c02d00142673ce94a13aa7702d8a4954204ef95cb4245a489252102701d06a144192d5a3f2c18431e8c4185500cc4ee0aa3a4c8100918b2b2e6606388380030ca84548cc, 0xa9d40d235019553fc309389facb88b9642ca632c7a082900027880a01841c8b80b9eb3de7e4f922e00278cf322e0027880d20e0027880c0180015b91b62c2fc0004e03a14684ad09cf3a52848b4913aa77ceea3f2124b492, 0x653b96aad2a3f1892cd3b4bf1a62fa7b4cf3963c07baf6955468c89bd36ae182e1b02529752a1be1ba9b8d800046d5bb1b1be00261d7b4e565c79948974141374aa240e66b934f1b020c700df102360002cb1b036000494, 0x5393ba5a2d5a3f30e4a54e17e3cecb8d84d098a2fce24bcb3cc32a04be332bdc520552c12a8409916246f87742a181a296532ec9a079621b0002854e79d53bd4e5095a13a52848b49130c2712d03a0d416c94a9c2fecb851, 0x71d362644749c5354280492064cc9f0ba1a030da90400001246fde5225745942e6102379862f12b212400060092200d99b46203808b049000ab954b941c0000169d709c4b5685099cf3a52848b03a0d42883249142a754ef, 0x25a0d5244b488b6aea2d4e1762fee80f397e1240004e03a1468f8408a117d3427d88a100000d85a142673ce94a122d47d4605a1389681d0a20c92450a9d53bd4e4ee968b568fa5e59e619500cc8a4a8415255960c226f040, 0x4e52ad2acda0929ba5d2460c28dd3dcc8064b543d8c8b864881aad2ba0549a19650f0d702800005b39e754ee9de361685099d29424581d0a21023128695c9611bd1f09cb3e2845f4f7322558325aa99c3d8c8b8648a34d46, 0x8a117e34cab4e49ed33ce58f01ed2a8c89bd36ae19ea0924e030a6e97540d235019ff3f48b85065c59454164b1f571b001d00147e73cea09c361685099d29424581d0a21023128659e0b6774ef95c96234c5f4cf1e14ac50, 0x7761252fc620949a0248005a00764f2d5720d64b08490000740cad2a3e0b4288920800000b5095a022645a504a2068168005aab428fd099cf3a6752509dd3be4581d0641441a84e25a0b4eb8d852b5182046250d2b967a58, 0x5a547d4052f9d8106aa04e000b400ec44afc06a41019a1212629c450981294f0490012264125f49b23254a890940028481d88920926ad0afc06a438199d4b4a8f8925014c297a7106510a28041917265371a5a6b2ee4b1ed, 0x3e32304080049b2a456c994ab4d4408009dc0b622c53a3e0b16850902c92240ca99cea56bf48c41e0694f03e0f60028fcee05b6302800003a0656850988920a43d7e0341002484e8a71142604a53c1240050949a0740cad5, 0x9cea2470ca907c00168016a153ba87d0e9cf5fa8f82c1c20b622c531022241f0d307c00168016a153ba87d0e9cf5fa8f82c1c20b622c530a02052303e3e283c44800a3f63222d0a9df43e874e7a1297c40c9390523924273, 0x5bed4ea70ad001188448a90540a6634ad4ee2240003a0772b6632771120028f83e5011080e8199d51412ead55a54be7654495a374274a789aa0ac5c6d0f600284d1f5a13b81685005914e2287b9171fd2826f07d3a6461d9, 0x64d53a420bba889b53ba509d935a5ea74176002424964da2ec002b765a2e8001650920f80e8199d4b424f2d55a547c49280a614bc194428a13b17725db7e1ee499a592b4e52fcd02562245687b0015c2f29435decc05e544, 0x5082185fc6d10c00255c8452e98a6b0bf00118a84ad08fe9228529c0920f80e8195a547d775469863505dc42a929cc2e3a3b2ed36bd47dafc0684310d4c42ec002d08febbaa301d033425240ba0920fa752d55a547d34183, 0xb93584280064cd402208600118a8fb1e03b23a84ad08fe9228529c0920f80ccea93c2ec2286190929ea726257c586ae97b6822192ea683071d2dc88559829ec010830ef5ad5085001189684844c547d8f47f88483d3985c, 0x91d4256807b8fe92024819a3ec7a3108589b256bf29551e34d07a8c0849b5274588e8170360005a0076bf0199d41b0212660840023101d91d4256807b8fe920b284907c0667551f10a28acccb10c29b53b8ba10c60e21273, 0x5dcd70fed4611ecb0cacc31761e887a0e7b611c001510f4bb83d000160fa45d80003b23a84ad08fe9228529c0920f80ccea93d1364ad7ea8ca55430d341ea0e558614dabb85d4dd144328c1b506b1601b4b773202140001d, 0x2ca1ec3608503a0656aad25a147d2f8479082512cd2a95a1ba9b8470000740cceaa3e5943d86c10a97e2fa665a0126c5d7e91d4263fa4808e93a6ba68a775241f49e5aab4aa2061b666d44f8baaca60d0cdaf64c218220a2, 0xaf44823e8670014256807b8fe920b284907c0764f0195ab47e4706c10b4eea4a7308e83d4aa209862eea2061b669b44fd6592e43d0cd4e876af85155d0f4d042380003a0656aad25a147e420944b2a86954ad0dd4dc5d800, 0x8e891a36a375052b436000a3ec780e81994f3aa210414bb1b656a8210a00284ad08fe9228529c0920f80e8199d547c308ba0cf69c9c08688460c3600009351284a4807c0740cad55a427ecd1100ceeb2a30a298765c6a34d, 0x74b287b08e1b226d095a11fd2450a5381241f49e032b4a8f86796329ecca468f42fc84120194e8c22da56a061cbd8a778019c001251d91e86500012caada70bf0014256847f4900740cd1f0d9212538bb8c49884285c, 0x5a011c2047f49092661d0a5385942483e93cb55695440c36ce760baaca28acc9834323ba2ab5045f6021dc3c43819c001650920f80e8195aab428fd090f71fd240470d9136bf01a0cf69c9c0f5b7e1051826e7592ecf6847, 0xa823b486800812f603b8e00000740ccea5a1278bd9835f56e51f0d80001b28529c07c0740ccea5a12796607b2f660edc8d3000b400ec9e5a4d41ac0ab6961ec0003e5aab4a8f938b7f3b036000a3f1400e8199d51092ed09, 0x952115d18d80004f6b910d074ddd7a0451a600284ad008e1023fa4849330e8529c0a25942483e03a0667549e5aab4a8fc428a097433cb195b664af8451a64206c3506b1601b2b68b54cb06a0e027a435bb8670000ecc32c2, 0xb2e866b856327b5c886b77144da97936c040458005095a11fd2450a5385940e8195aab4a58c8495b66469916878521e05aa6583808b000b484f95cdaa658f60a4000ab45f09f0009860740cad208a361795970a95c08b000, 0x6b061ed532cbc81e8004c308a3617707a21e23ded87a0014256847f4914294e16507c0740cad20c36cdd1d6521f65d0cd6327a4350e3777b62883d1480014256847f49130e8529c2ca0f80e8195aab488b5440c36cdd1d65, 0xf423c510455b81e80016507cb5447d990f32c584d6574e866d540811e0028529c5a00764f2d20f65ed483c065823c000490cf52684ad008e1023fa4849330e8529c0a25941f01d0333aa4f1160ec2f04ed512912c6cc87a, 0xa12b40238408fe92124cc3a14a702896507c0740cad20f44204787bb321e658d650c2865d1c3c21e8721d87a0014294e2d003b279695090f75b4bdb4b5202f04eb2c30e1ec000a208ab704780009219ea48470801441f2d2, 0x7b066cac000a14a70b2ad003b2796aad2a3e3603d90822cddc9eda42f6d61b2daa658f60a4000a6ea82121160014256847f4914294e03e03a0656ad990f32c584d650c2865d190fb2f0ece121c810e5c840d800012433d49, 0xa14a716801d93cb4a849875d0d40228d80000f8510d81a600024867a93425680470811fd242499874294e0512ca0f80e8199d52796aad2a3e1e8a40a208a23d772e8210352d532c22d790ac0d3957511b536c3a21e800409, 0x920f96801d93d42a8496508e1442047f53892124cc30cf5243d0a7b0034c6c2cc2c6420238005a00764f50a5396005383e5aab4ad532cbc882da80457a8bc8a4022041211b65442c60016aad25a0daa03d44067210a4000, 0x93cb549ede5b485ec50bd8b0058da805108aef1ea0a90545f0000470921b28529c0f44201f2d003b2796aad26ccd70bdd446cae4a42358044115930d8000b400ec9e5a47f1a6b2cbcad983d0005a00764f56daba2a033800, 0x6585f2f21b308ad4055d80150fc4d407a0014256847f4914294e06c03a065d19aeb2e6cc002ef0d8b55692d05d66b9b55449088442a1ae000b55692d0320089b6484a886b8002eb5de080c80006596aa8529c0d80f96801d, 0x5a4b42d532c3700cca4484041511b6148000590b2be1370001c10a10766d4003181b0116cbba3366002b9595704360000470921b033d0a538b400ec9e0f42f06a3680f4000238490d819e8529c07cb400ec9e0f4360845aa, 0x6f6420ec8005a00764f0a86aa2acde80003a0642483e08e1b28529ca12b423fa480f4590d986793cb55693a321f65c73b4d5c6420da9a83722a055b3d291545ed9c27ad01d960206ba6cc002d55a4521d335d040520002d5, 0xec6557636a6b7512d5484067539c81e800011c3384907c0740ccea5a12796aad208a185ac1bd908bb0ca833a9cd6dc85aa366000238490d819c1f01d0333a96849e5aab483d164366115799bd32ad6ed532c3b21e8003d7, 0x4f91e1040004ee9da3c1fe0016a9963d63ee0002486c5a11fe84a480f530ea3249366bb8b2047a14a700ec9e3d02a0938d85a4d34842e31ce2ac33aec2907a8002d08ff4252407a987519248470921b03381d0333a96aad2, 0x93cb556950aa131fd4e2480ce1ea61a49a8c6cdd1aee34a590f40a815649c6c0e769ab8c841b53d5544fbb5d7247443b82a0408455f1203fc8226320e51f1e03d0005aab4a8fcc699083abfd8241c002b59729908380027d, 0x3d07aa3e9a50835f80d48e92aaf938a4ea9d258f40005a4b4284c7a4911fe4989249b50e3e9ea000b49685098f522e3fa504e22480d5438fa7a0002d003b2796900f696fdcfe56d572cb0d98000921b02383e03a066752d0, 0x9d51412ecada601016849e3d07a90b570250b7da982236600025928250002be02941c858000a94104f50700058e0bddaa0800101dd31613d40008404907c1e94051f5aab4a765448b024819530080b400ec9e032cb07620b, 0x5aab490b5701ec4a0a208b9a0d985e1e800012cad8f61ec00024ad55a547c1f07a5013b2a20920654c02006c5a00764f1b3156b7da9844066089c81b300011c2486ca3e0f96907a1240c96aa809d9512589b32111080e819, 0x9d4b424f2d55a419cdeb5832ad6ed532c3b26cc000470920f80e8199d4b556951f0d81e8200925014c0194428a13b12ed449632b4d98763d01e8002d003b2796909daa27a1961f721003cfe1e8000b400ec9eaa20667525d, 0xa3e6cc9c0f58a11548425d45f0ece121c87960089355350415be32c38400284ad0a5f1fd2450a5382880e8199d527a8fd9c3664e078c428a0974f4350b010f09e9866ee7a00001d0333a96849e2f6c64c1db93d00000e819, 0x3e6d867f57e034e0d374dd0a20009c1e89621840ead55a147ed532c66e14626d7e0349b8659324300cc113900a20004b2ab6ac860002ac2644c80003ea3e6cce1138884708005095a11fd2401d03328e8529c07d3aa4f2d5, 0x96218684c7f49006651d0a5393a96aad22c88b05d32610c2aec001c0a26f5d199535165dadb6f6156a99603b7e2df084051000b400ec9e07c28a97b58a131fd240193d128e58d0a538b556951f2703d62ad287f2145ad822, 0x5aa3d684c7f4914294e49e0327a2519c28aa634b222c2e88bdd95806ee26d4259b0a20000e8199d4b428fd090920f82387aa5e28a3fa483d12c4309c22c81445d0673064e221047000b400ec9e0920f83d0a2a5ed60239e8, 0x8e0740cad0a131fe43a4807c1443d1e896328c308f37461e8005095a11fd2401d90e066cc8d39461e80001d5a121c1f5098fe9200cad5a3e4e07a851b321e658ca38ab594b3a2f4330ec28800a3e0756848707c4e2285bf, 0x6410645c994dc6969ac969871e9dd97410d4ec95c629aa9dc5d000720130b0886000b1c17bb10980016801d8895f80d48203342629c450981294f04a0000740cad0a121e82052f02c0fa29c45afc06a4104c094a783d000, 0x8b032e26d7e0349c645c994906969ac951a60028fa808840740ccea8a09756aad29d824819530080b424f53ba733409588915abcda9adfa9c32c0004003a066752d093cb556951fa131124157e034934250925014c027271, 0xbaa9d21da125fa2b02403c090001590980901200051a4248480001d033425680d38fe9225396890e1b28529c5a547e61c951e6635235cd8f42fcb2174210d99e00a72640000ead55a4b428fd090802e81f06c5014c276544, 0xafc0682387a1a721c1f0198ff4252406c090176539522d1212752d252a0f17fd6c9322b26e4b849c3cc5f9cb03606c0001b24606c0054aa962b0d8b407d80cc560000e2d18560005641742e80094e5a258ba31e730e5c1a5, 0x90e1b01f5098fe9200cad55a5136bf01a0375113709f9763ccb44c3bab0ecb207b6b83ac0d8005a0076bf01a08e1e869c8707d4263fa480333a96951f264a540daff5489d24cc50388a752ea9e49cc042128f0360016801d, 0x2e91e8240005a00764f0abadad401e0000f4075680471a721c3603ea131fd2450a5380656951f03692661c8f1e659cc6a517477364c8610ba5925387b07872c732e41a8d9ae81748f406c002ac2480f00007a03ab40238d3, 0x3341c9f98ac000b402387a1a71fe84a4809130ea301d03329ca9168037212a74870d93aae6964078c1da907613e0002381d0334256807a1a71fd244a72a45a00dc84a9d21c364ea93cb4a8f8f3b9a5901e3070ed575b2dd0, 0x1a721c3603ea131fd2450a5392780cd1f9082ee5396809130d24a9563d18947a629c227eeac3b2c81ec840eb1591ea3ed7e0349197fc8e49c1080d800159695df1612f6f0053b6610e1c9eb0ac001572ae9a835aef9b2d80, 0x1e72fee80eb17e1e80003e03769c23ad003b2796aad2a896cdae32c1d67f02400009656c7a04200011c0e8195aab49685090f434e3fc874900f83601ba88185d18f397f30cb45d58765903db5c1d606c0001b0f407568047, 0x65e510c1cd06ca2f024000a3e0c8af8bb000590238f397e548b401bb4eb400ec9e5aab4a855098fea7243a4807d30c22a49a8d754d2a1baca1224207a5d00c84faf9a9c088430480000740ccea5a12783b09daa2f6c4f800, 0x8851406ed444ba2141b94406e000238f30840740cad0a3f42661cc44903846ec7f0580c070800baa442620bb00011c79cbf03769c0e8199d4b424f2d55a547cb20480802ea9e036885142760bb4bb5125687a31c859b3570, 0x3b279695aa1d6d2dfb88500011c79cbf2d05485d89f1c2b401bc7fa8c06c0ec8707c1157c819a1292251a4909169e4f2d55a52103d54e04513426120b5c1e80004808e1080dda703a066752d2a3e1005d03e124a0018053, 0x5a419dad9957d42a1030ab24efedc10990f4000238f397e5a0a90bb13e1200dda703a066752d093cb556950a06ea724387aa88da8ca8856b8595f50a840c49c6c0e7ac6d74e883700011c79cbf2d05485d89f09006ed3ad0, 0xa131fe43a4807ce8c2283700006ed38475a00764f2d55a5428210f397e5a0a904817627c7083792720a475464920f91d0450601a97ca9c4e62165b87a2cad7174544065212a702210c0c00050a53827c0e8199d4b424f2d5, 0x37a654d435b6decb024336094001588640900000e819061664f4047000288504b506e0001683e0940c00001d03206c180a21412d40d80003769c2381d032b428483006e2e81f045746b89240dd9260c00001bb4e0740cad0, 0xaca8660610fb9a4e07ac5545e11c0001d0320c2978476134256847f49006ea9cc305121c1bad5a3e708b204a2703d428c5545eeb0250005a00764f50a0320c297a9c06f21c239c24596004ecb10c206e3f8359d4b5569067, 0x90e1b03d908a14a700ccea93cb483b09daa2d605e1f72f6d98288002ca11c0ead090e1b03d9080320c16aad2962c26d9b5cacb6a90cc080940000e81906006d6aad0a3f4241bd2f8ff21d245530500e661847962c2425079, 0x90e1b2a9cc30c81ec84035a14a716907ab54cb0b188527a435bb86400011c0ead090e1b03d908a14a723f81906006d6abd81c0562d24ad6ee184242ef10a00023ad003b279692b96cc5ec3d0008777348786400011c0ead0, 0x1a62494004906b3b036493a8813865c4d078000b28470360740ccea5aab496851fa154263fa9c90e0f124035aa60a0364c3094144320d46a43cc87bac5f4da2a21839095dab00220780002881d0334256847f49006c1c847, 0x1a8bd1b6020064002a70330440bc2480005e2c20c82f0000740c830078116d396508e06e752d093cb556951f0802494003206b10a284ec9269742744489b62e9ccd02562b44483200011c0e81906006d6aad25a147c1e040, 0xa14a70190199d52783b09daa22f0541f75e849d740482c8285f51b90780002381d0320c00dad093cb556950aa125941e5a708a0ca3fa9c90e9201ad530500e447ae8986422d532cbc8bc824c84a896cdb556543373479b62, 0x9d52796aaf26d4654540ab24e128b20d81cebd0a404a000b400ec9ea14a701904790e1b054127156b480dc7f06ab70840676cb6a9961632f87dcd7206b2af602500008eb480ead090e1b00dc7f06ab708450949154e61839, 0x60b424f2d2a14a724386c0ce0e4228613666f5ac4b12c86a0322b90f75c853daa658421ec03200006d6847f0720a2a983503b21c23ad2078bc825049a892101c80008eb480ead090e1b00dc7f06ab70840320cf4294e019, 0xb110601b00005a584afa8095ea384303400284d1f5a0b496a81d03206c180470641004928006b10a284ec91724d2827103511226d8ba880e63683c5112980c800a2c1341e00019f4bd404589d95101c80006411c0e819, 0x89278e2ec4e2455523ccf15009de311ce0368087b973bcb690bd8e7b4ec61eed807b44243b194065502a38fa6b60c800019bcb1263ccf18989b0f5c4212a498e48e306177ec8832000cb2d55e503a0c00013d01edf2d201d, 0xba64701900054e3a2c10400008087bbb46bc5ec7386812a3ca7214a4c20e4001384ee739010f72e7794738350000662ec4e245551704793c606940277065188e72d94043dc93173bca39ed3b181c7644398877ae0c800019, 0x4d451c25000542a82578470000662d4b4a8e51eae09daa22f2cfb6c0720000c83ba5c0aa271758bab823ccf1aa95109103288316a5a055a8095ea3ad98d296a2503596050c7d03939c101314893ae984a393b9c82785e108, 0xa8151d409648272d2d559c6b8134000198d2a822ec4e2e40e6a00168ec9deb5cca0720000cc5d8d296a251d32e4b655011d89c5d5704799e20e6a4a8108e9de654cbad650e3b0faac751c2516462aec2b683900095cec05b, 0x7238c5e8a781b69c5104d5d6144001652c97947384d0001cc4381d0720000cc5d89cb816cc695404741c84d4043dc9b9384ee0d665173b67796b2d6309ca053dce68b45f834035000b111484e000a808e9ce4ee05823937, 0x86464c9e9863a1779ea97aa6f6e43d00001f3c627c416341cc439d0bbd6e8bd067b010c89e9867ab6e69b86c000ea9e51d80ce000b2219657596d98640000641ac4e8ba95c0b2778c4498baae08f33c4e72021ee5cef297b, 0x62a2140012772e8183d800157601cac322d41e8004eb1453c627c416344e2dfad90d81e9e31d82132050824a9001b0005bf01f13e20b1a13b6003d5aa3a0718c98f18420429b9bf3350f0ee93d2fef0c3d00089f1058d408, 0x24e44959b155033ac50835000a80975376ec284000199e36443988710a2784f800bc843add35f13c00278d2f89f1058d4eb1441cc43a433a177a58b091d8784308640d81e84280001e1e842baa0461e80007a860ea83d9d8, 0xb1158ed3c0d8176005400003312620c5d89c1453ba80a5e2847ccca8987aeb59ce2e63dc4f80026e4fcb20510000641903ba5c0aa271758bab823ccf10aa0d52b8164ef188930512e51d8ea56b9944b95025b1a51684f8e3, 0x242495310e339d7947b9731740000cd914682b4000198d51a0970350000669702a0760c81ac411500589bd404af51c4653c9d80c8000195c027ef2c49883176274799e29dd4052f1423e66544c3ae984f5ce6ad69e4e7202, 0x640000cc5d89cb82958358d54b1504418934b6348bba884885d2778c4738930f71c65cef28ba000a80508d2a784dc5d8000320a819035a571aa964415414b634c498bb13a972e0076058928ad55f510910ba15a0022e816, 0x19e00063a6c0fe32c000198834c278d910e421ef207f4d9132ab925aba438a50ba0001542a44915a0000cd2e0540ee3ccf15c113a2e832a560d63552c541106348ad4ef4bc6946217555091126b221c8439ce23e808d43e3, 0x1a710697a800ec386ae87f77e6c455d801e8d2ed38e10002c6008f400006469cf13f847ed38e17e244af00e61d600278da12bc47dbe1a81cc000d41a999a3840001946c03e684d1544778928fc08634c0001925718a39a77, 0x240002ae1946d4440001a43e4434005912116f16e2f2b4f5704ed51178afdb1ae80603ac000198834bd405308931e4f1c59887146aa5445411405d0cb89955c3b2f219e496de0e10ec0000cc41a5f3c4758e1b4238400019, 0x16a9963d82c60000cc465eed2ed0d6d6ca520000199e3574ca55c6be59220c4c90443488120394dc452924b4f036135802640000cc419e248cfa3bf1564900001965834e2303052048c000a414a29a620a50004947e4ec, 0xb2a29d5b1635d0d96b697bb1ed4da5adf7894f01154e2f863a2292b8c46f40fd4210c708002803671cc92a778b06f40027a35d1ce26a774c5100d98004f51da39a774c3100d7000a8649a2c18e000a86953662f64fa6697c, 0x1da3b23d47ba7e72d759d36a62ac93bef422b8cd403aaf80a5f18a9a7950caf94800008aa70336bf581c81e305950c491d3000064768ec8f51ee9fdaa2c35b6c7a0a6a6b7e9e04404457cc7390396001b2b662f672400019, 0x4188580048c41e9be4ca0c00072c204cb9ca7a0f40002c8620f4567418320f4000814ea6d520c000065ef23c6bc778f4000b55684a13d7210778002a6aff608e58000321662f12ea6e1b8e1000033118a4108384726d532c, 0x43061ab83d4250381a99dd044380002df42c49c1dd634300016f9275c6c2acaa16000066588d388c10ce12a08bc7a0efcec6d4a013f82c42cae8e8a183d0001b61df6dc3a04ad7f39d3949e9882e68600027f90d205439d7, 0x8982acebb531c0000699482c8380f41448a07093fa1b1c00000c8d388d2b6be57042c51093c506a6a001102cac086c000d8422b8ebe1e8000064844461a6520b258f3d0474afc428a13b22c18e3c750a364532572b62f089, 0x7ee3800001988c34ca4164b1f2c4840e01f800c0b47b898a00763bfbc02ad68b535be2701988b350fc50d92631c2487000003205895c628ec7a13099e9c26210d8001308f4f4000032422230d3290592c78e01da495adbbf, 0x72f5c9a6d915a550295b98468a04f250c42653d11800b553aec94b5b3277a8f9d9b4052e3d21e00110896d39927254d2a1b00006469c465b82fda5d42ada49db2b4d658adacab7c2900000c8d388c520b20e05b82fda5d42, 0x7131796a2794ba66e383f447760116237b108e40022e1650c51b80045c2ca1b22c001105501968c16b5f7a7e9c86b51d99c4520000b53f01ee5dbdd722cad3569540730792a2b63a86b59892d40548940021eb540586500f, 0xb00e8621c207de6552200002d14657d400cc8f4002368c719257aa0474001409e48a110a2a8f9810e2695a13452b515117199e5c400408473046b91712e2001c49862e2b512ea37157601fa19b350d8c459710014ad09c41, 0x1280000b53f2dd50cb8cb5059108a9a3a48917a27a788de5acefd67476f7a1997e2d60020423bacf5ac172492d750228a502d600221a2cb1103ce89958226e2b93634a0000340837b29240002c2a605823a3d25d4dc8b550, 0xb5916e352a1a549fc689e3a6edd8b880002d022ef2d51f94fea3c799e3792dd23146647c40800b540590f223a7f6811290824a3b0b5d0a5a13b816c53a8b5104a50f1021d6874e70ea00016c458a6b4284c7f128921434a9, 0x29a00285d378a29fc09aa1a555f068afe3c7124e19cf29abc009800ba8d3c340836fa9200044988242119ad639f144f14eb4660028e1cf39e0008459102ceb49fddb44b6f1198002e25b862a57a56894004492dd1152ba59, 0xa921423ccf11f45347d000a92058a6a3389eb658d25729a0000b0c5a5695dc7c420588cc0054902d104a6a5771f1081614d001106d3dbf102422dd00fb228ccb28f16312d4084eb490e1cd437c7160ece291e62404ede453]
private def sub_c_0_5 : List Nat := [0xb5405840d912103ea9fd45a865352ba5f96b145d08f1398b5a20ad31f400275a5063495620a5f00047928b120769540011b45ce692880001ee2d6a595336db128000b7f526214ec0593aca6800b541d6d3dbf10242007d91, 0x3a3289296ea863f0840f543c3b09eda41cef603aa8196a0b1221538bd13ec02788411bcda3e612b620d93d6a806562187500005a284428aae24161e41030447ca395b28a43a8000eb524280fab4214000075a92142dfda7, 0xada49ddfaebb543b47647a8f63f0e9c7e5f086d4053c05a140005aa0a04f43ad1f5a4b567702d29b14ea2a1e446e5d1b544b40422d20947b16a1b582d000142d5016b42074928ec0ea8da31c649a0a803a80002d6a8285a1, 0x6ca724bd8a77801d4000191a711870165290420283535bf538198220eaba1b29c92f629de217c25c474c7445257188ded4203e218280000336a8768ec8f51ec7e3906d5582a19e30582483a800032380b294821034e230ab, 0x6e2079770f32cedfc28000a32680700001c0dc452bacb36108a91686fe1080051c3ca3800001988c78575b5f0451263f5d06d0295d63c83db600183ad320352624c2a8c250000192101d4768ec9d91ec7e07500006469c46, 0x88c586b6d5d2f6785c3b665d0d70c91938920d4e784203d2fc0f00003264a3c8d41c0dc40f2ee1e659dbf81e00006469c46962142d3d49b7e3c43a8945d0d94e4b5c2c35b6ae97b14e07dc3bad8f3126271cf0852fc6a0e0, 0x88d794bd82d6ca1d4000191a71183a81e1285ec1836503c001d6b6314e250000190ea34e2301e6cabadafdaa6580c011190892adacab7c24ee1cca842ba0da0528d47587b6624c2a8c07800492920a518b8420000643a8d3, 0x9945a00011e12f1aca900003248c761208f6520000191a71194053c4fe05a5a8751f56a996290210494760ca2d63e8000190a151069c4603ca02a4d3c4fe05a5a8751f56a996081520420408006cad72d70fc1f40000c8d3, 0xe104a684e30c31058d0dc8f73c4be57214e2f0d02b38588f035c2e28a75081a0325ab7c2a8dfbcade0bd3c3b22421a59a000147e398e88f74983f2fc8da4b49334b12c4d8d000012caada8896000dd97f02a2f8000a91ae, 0x88315d8d2768e732a684124ca6812d480368928dea8491aa4d2946d3cb3592c011727422493f9a0ce0e82500a046800026e4ed358f28005a14324a50b4946f4004eb18eb69019b400147d3f1688ae9da39ceb50279050cca, 0xaf88792f51b900a24d000046c9f8f22819d6e9296ab38595c85e0d44781ac6403f85c75081a031be4b6cbb5243c00227c5e8d69e93c8979946f4002819d747cd053213915c309a00013ad409e41429f86e51f8f73c694168, 0x3a81acd658825a9b1ceadf902dc8b221942a1558bb5facb286b855db6765ec986b0008793b473a8837293016a5e6b8690a1b6932a0942c3f48f21722300113a2025843c0006e51f8f73c5409a08bd13e359bd808758a9527, 0x8592027b23eb00842cd9093328648d565b6688c002a9234ff88d0006349daa24d0825388358a7225601bb21a144312911f53a840c1dbc6b12590a2baa2f6835053670d60013b4e2a88186282b38582891e37685c2445ed6b, 0x6351412d92ea6e2850d0a218938e165804525ecbfa0d414d9d1480090292a4053842151030b76b24424b23aa79408cbd3be63b6f11480002d140d047b9e34a06e21e4b149aa22768931cd8d2230d696c50c81144a15255e2, 0x3ba9980046d24cceede1d07e36a8bd1654e69d0004d065e4f6f2da46f89cc0047b9e25ecbf9e1786c92de26800151030bc62c8865d55652f76cd978f4038998000a72256017f5701443109abc612c59106baa4720013b544, 0xa5f3c4152141781faddb4b4c24d44b22900114111c6d24d3440b1a08f73c46e4418aec6830d444ed1cd14c120d7388df82a0ee8e5335a71455c0be12717a1f9a586b00005830c418a11b4934d18f73c53309d3349a13a072, 0x3ca002214806e45e40047b1b805a281a0447346369260d74c2979ae4524ba9b8a15fd510bc9ef880e30f586b0014be284f18a332934aa81d27e9b948025a8a6910914736545e2b3697644398877b08a40012e14f3411c800, 0x4fc9a5540e93f5144e71794b48a624da10e464d308966bd3887c2290011ee7892d4b5125c39d73d6986ae2179c5621cedbf26a7c84b229000b6552a230001ad5001688315d6ca5a4ec681499798e7002094ca4cb23d2a1e5, 0x8925e4a785b14489055d803e70f0b2219657596d98260001ad5047b02c796981ae9949f934aa81d27e911c519025e49312d4b48a6249eb4c2a3a45a713e0a64fb379a9c3918acdf26a2dc4b0b70001acc32a08f6058d74ca, 0x3f18413081000064285441a711840da71f452174365392d72b697b14e07da5adf8924209002278805a262f535c7ac131ac14318a0946124d17d2f06b0003700b47b9e21ad501869a02dc0146d8c46801321e4b0978d9d44, 0x16e27050881630498be46d8d8978c30fa8782dc0027f0ff6fa40442046a11252b09162e16d0fa0000663d8ec02ca00845447882705088124d1b4ff12b8c51b2709e833c564ce0033ba822c20b70000644e4428a13b0afa5e, 0x1f8a013fb6a058521df8ab5be088225800085ac5b8000329fd40446af23f96d2065bf2204104426e475df99b2c65ac0001924a422d532c1d8328b59480000646986b09a594b2446b1e4202854402d1ee262801d8efec03c4, 0x88c4205bda7a92c60900168f71307616bb00204931a07882705097c8db1b12f1861f50f0408002ca5909eda47ba6800001988514040a5e8d62040044677f574b0bda2d60000c9080d6594b2050a8834e2358f09a2dc90125, 0x7547e8001bf6d42286305b93ee4179daa6b87d800149596228450003361de3646aa867c0000191a7118788102c8596d3b182d7600cd1a07bb036193c30ee0a8c4c5d16f508f28005baba6f28b7000064359652c8142a20d3, 0xb422791ca290006fe2491f3288e4004ec8f33c604229b54ac224b5c3aebcdb52290006fd19bc6a5e275b52290007da209fa43d611118162dc95d11800a64a02368f944600220c4c5603e4b728043c0022336a53627579d6d, 0xa64a01328926383e6ca926bb3685ae1642cac6114800a5f4c17a2650000587ca574fe8f51c800b7950e3ccf1453104dfb6a83e275148008f33c5148161f295d3f82c89411c9d9cf8d28a4004799e2a0276126452591ae5aa, 0x917309f003d51152cb6a005da944198f9a691b4070005625241e83d0008f8dcbf84d0001b3b4f1e099800019630f76068770542dcf80f94526040fa390008a6209bf6d43182dc9f13abcdd535c4148a4002234534dc15239, 0x63111878810a92270be186472448d30a14cc1a04180e7084d40a0f98d96f1793120540f5aed3f01c000718ad07a0000c8168ec4dabfcca0280000cc4602020c34580582448c30a12ca6a15fa6801d2880a2fb5088c84ccc3, 0x132052de1fe2571cc0fa236d8038005491422dc1536c326051a7b8a1060500001926a3e00a47607e050003675d44f43802e07e7381f800032b0e288990000645089c1f31b2de2f26240a81eb6ca7e0f4000191a6590b2da7, 0x89910678d5caba6509910d01c2049201400006469c460d63c4081642cb69d8c549102142a217c30c03ad532c7c66a1c3927490038000191a61acb2165b4ec6028544a925f0c30a1139118788101027951c91201d6901e816, 0x2405248fc82aaf684822b52ca5b4a517b306d8cbe0a707e000593c52f80005c50e9174428896d0000649011fb424909909d178efcbdac16c652400019882039a593200006455d6d77e490000198833c4391a423e0fc00019, 0x89e89d16de32928c59299cb744627880d01a001229b62920012c2619961d800019a571e678c418934c14052f0ec286685138d9146d6c731d60fd2c0cb2af438b6d10a2522d382719340fc0001989828628c41a573c40a03f, 0x2af644845bc5b6d0893ae74a36a81f800032cad159891e2136d08726ce55c002bd19c338000198ae9de95a9c8f33c5009385bf5b493aeb2c8595c10d835155c3b44a24c461a69490016444387201a46000441a174302da64, 0x326247884d2e6d90cf0af15e0000c9c6b4e2816faebada79400019b54cb07600d36c00278d912116f16db4224eb9d28daa2920000cd2b8f33c41fb1a74231509d2ca192d14e4578d91802da642eb1cca4d9c1441e067318, 0x15b4302d83ba5c0aa2b97507f14e961498c06d8f28f109a594b22648e72c109ba102c80053d9536aea0be0fc2920000cc799e249ef2912b765f12c482aaead6ae98c2945f000019400718e48a0400000b20af26e48900000, 0x1d6baeae09daa2efcfb9b50000669703b0540c85683f8a74ae3c8c54274b2864603b05243918c2920016944163516a95d916740347e1262a7080be18c00084e21227a5865a3045f4f65f000019a563154e31a9691e678832, 0x36a47a2cc4396a5d45d88cb324dea24b0242982ab9ab3605b0a48003ca5d48f12e177552a24b0242982abd5d3566c17596c2c82ec0017525d5704ed5118e2385dd54a8955cf280003310629cd08a2c44f19370a25901b17b, 0x6b6592d53e33ca0000c9e3a6047465a582f24b58adbf8a55012bd478b079639a770ec794001df08072e651e500006624c412920c81512e5415400b44c35c348f59df7187bcd58000320c856d2e0540ee3ccf107e52620c49, 0x720c2d98e733d69c8cb1869e5a0000192920c856d2e077104d591d3ca05a57b8f3560000cc41622476249e51f3130d7258997148131e500006620d3062247624c799e2796262b0a8151e2c1c4aa955eae55d352650eeaeb, 0x24d2c5118bf0e621ef25babc6bacb40009e369c788942f60c1df5a54460000ca794fd1d90000003278cd5d2e23a8ce981495b295d88cd00642b4154799e26b8b44624f23ac934733d71da201721d27bd010f709c5ceb2de5, 0x4b49ae40b721a44118b8a79850b06a5a75f2c551192d09f255190004d64b626a230013c6c887310f7903fa5a1a429ecabd84000000c9aba5c47519d30292b652bb119a00c85682a8f33c4f19688888026527a8e66cd3b8eb, 0x6225a100233a60b652bcf113b5445e05b2f2969195a7b7e426294444726ba6521a8e6489011ef244000eda6a4c121656a584720018aa2324e499a6a32000b652ba339e2801190bc0b6dd8bca5a40000119d305b21fd7926a, 0x5f218e530cf24d78edd2eb2440000cc790760a8190ad2926ae9711d9a0c44b42004674c16ca572441fd7926a405512df8bf62a6391192200095d19c528888e52c12d19f6ec932020000663c83b0540c8569493574b88ecd0, 0x35696e4082a25ca82a8016500b652552fa600c856d2e8f33c6c887310e2d2f22f90c729867926bc76e975a000008da68cf69a1788b40000326aca483215b4ba3ccf123ac456ca33a605a0915910e621ef207f4d5205b90b4, 0x3c377921cb16121843207a0d81e800019356524190ad0551e678d282444b95025b23d542408162d0a1698280a5e3496ca4a9009ad00232b7f14a2228a47296101498534a7e5e1220009b94bc9a978a69010000325249111e, 0xa5110627a00b1ee48ec1bf9025a18c2026baf76d2200000c608935d1ce808004f188313cb52003a080839200000ad89ec4189e740e31932cad76c79bf724808004f1b543b218395156800004f1a5f10627ceb1456aad08ec, 0xf4740e31932c859500138b7e1b07a8f1447021011a724d2c40913d56c6181dd803fcba5ae8f4a841de2e86c00059278d286344e2df8f51e2808095808430f29ba23000f18ec10990284125480404000e31652c8740c9cf1, 0x9e22883642cb00426ce21994359517879b36468cc8f5000dd85e8a7566c56b69275d758cb208500006678d282d116aa20a150a28a7586c85960084d9c433286b2a2f0f366c8d1990f40023dcf1a514be27c416353ac51085, 0x5bf5b493aeb2c8595c10850000656ca578b551278d282d092a4025a0f53adbb0bd14f65559adfada49d759642cae083d000033201352104b41ea78d282d116aa20851441b07ac2c3dd602cd90945f6725107a0000662d544, 0xfa0000c9228ae524d5ad94af16aa203ba5c0a8ba83215b1e678ceb14334042a5a900804a7a8418d2364a0f54a49d5498268db18a3b07dae8a48740709781a6e70e40d20028b0690d20024a44d5263d40037617a29ecaab3, 0x8bea013ec5a8f09f0720002c35b5ce8850005a2684814b61f4000190774b8151228ae5d4d59490642b63ccf15b295e2d5440f41a640a6a3b096e4014f9a0288362240fb600b259c858eb651a8431a8bde78690010f1e3580, 0x1f64697c4189f3ac511d80466fc7ab1573a186a896a96315d6dc0db3207c5391228439dae8f50013ae97c413b02164082321003e27b1a1442ac938fe212840b507bac76a9501f9b7839226a4aa7483e36c8e5143d400450, 0x14be20c4f9d628ac890801e3d4f740bb002adceb954b76aa1e13d56cb0ade5428ae7fa39a649c63e0680c48f03d400591446d9c7c0f80016448409644600007c4f882c6a75d512c25a8eea287cb60206c3ca6e7b800108, 0x64f572a88bc18c071fe1f86d864d3a232494bfe4649a4a48c8000194e896a2f9564c71d93a000162fc13a00003315e2d5448f33c4361081ea03cb259c432042b2879451684c9bb22f6c75d85bc3b07fa313151a1751119ee, 0x24515cba9490642b62d1eea8818c318000773c4319d80b696d6fd6d24ed7eb19640c60000cc5a0540ee78c8162a49d191642cb58dc10d850a6a0dd33d57018e5fd7ab30d3443863000914dd1ba0013c58a927ada2ae40aeb, 0xae16f0810e48da511190009e202404800032c26aa59c3bc39d8c35d3dc0000cc799e21298ad6d15720526d474af500dd1f8aa0db12d544895082411d73740005e92e5d758cb21ba0000663ccf1a514b8d587d0d24e01d82a, 0x71afe087dd598843c000615b24e0119bf62aecab6927b48c75855bca5cc786605c8c550a3a27748a0008444189eb649c228b428c9d502337ec76de0e4004332a123200042220c4f5b24e1145a1adb574bdb067641569bb1f, 0x356524190ad8f33c69407d0c75012bd47094c5455927374288f710fac64b9505500c60000cd9c21f2d08780088313d6c9389d62898d164b38236588098a959430864a516cc84012451684c9a32095205269a248aeaab6d5d, 0x9e29145e92e5bf342b69275d6360b2a45000066a3d40aa0db1501979a08c9ae8ec284914005e51ce8c8000191441e2ce58f3bc6e9eedb5410d75d40bdb78b9cdd0002267a5c135db6a6e8000190d24e01dd2e05448a2b975, 0xab8c1aab92d4b1128348000320ee9702a24515cba9ab2920c856c799e21a49c0635032d22d540a8e6e9229644a465d3a55c17ac1aabd5025a3f95013b9a07e093863000b7d75d6d4e80000ccf16d8d705e8ec3c2bad29000, 0x3dc2f4a1d500d20000cc572eb5012bd470d2b6540c799e369c790bd657542de25aaed12aae258aae6e8001e925d036681976302f4000195b2a065a4799e2592ce25232e1a6d3b2bb78bc97455c658ccc348000331e678a74, 0x24a1643480002d5f01483aa8095ea382c8854f13c1373be72ec10409ca1a0f78630000641d82aa5c0c856949356488318160d211e57d5025c0c80001902c95d6cd47a8114e2b9758f2a065a4b00873403493732e6e9228a0, 0xa889d8694753d35ad5342c85c8f05f0000320ca27c5e8d15f0958290751e67881695f2d431d2b8b310cba86996133ea21373765904653c398dd8568bd5d618c0001989f1a0628548922f4002bd17c2b40001989f1781c2a2, 0x641945e89e18d3d52fa611a2be12b0520ea3ccf10b295c92d2b5a8e862cc4301e0e05ec4919732c5f0adaa82eaabd5c1c2bcade0ad0014bd405301d6348569e9b2b0b0b1da7248b7c568000320ca27a808d15f014c5e, 0x4bd58cfdc44b4f6fec040d1740000c8328bd13c31a7aa5ea023457c0520e856a571f277ce70951905f8568000322b41945e89e18d3d2808d15f295ad47431662191517a1a465c4256b20265c829272393b28d4a69b66b0ad, 0x640b1bd15a0000c83289f17a3457c2560a41d4799e218d4027a15b1aceb09058d04a6556b4c8738bca173fe2e85f1e987969dced6324e18c0027aa5edd8efd22aff396653de7490b85f0000535f01d4caad67390b943, 0x535f0958634fe344f1a7915ae3e95ad48ea3145e89789333c0d9370a25901b17b5d63aea88be03600095d304f43ae6597239c85c7b81b09c5ced217b17cbacb284d1e232e58a76036001653ed1960000cd5c13a7dddf8be, 0x18a0c919d2b13a9fea3d404ae12a9c488903128a3d7549a75e5781a91c70943a0f09c0000c8c5a571e67881646612aa3d404ae9fc84c819100b2a8a4d105128a3caf03475ce128791c83c190000331e6788328bd13e3403a, 0x25648ad644322a5255ac952e40012ec80526a24959490009e53d4772440000dd3107e0fc000c5a56e3c25257213109080e1000590460365de32c000198a68945e80046c03c69cd09a2690348630000582704e0000663ccf1, 0x2fd2d87c875b228d1641ab0015249c4b62fc0000cc799e35704ed511785c8b2165582bcc5f5a73f0df8939720000663ccf113b546ae3fc1791240daef27b794bdae317d69c840eb75438cebc4c43c52aa4b7617a0fe2f2d4, 0x6d1240dc799e369c4a13dbca5ee069e214f600eb9940eb5445f3fc2116f16e8750000641b53027a4dc0b0bd8926ac3aa7fa932244125924a580718750000649e93702d1e5bb0f95436b244875b228d1640750000640b479, 0x3dc7ecf09746d035800019789646de3656847ec00019210329e21ee0000663ccf127a5ecdd0ca1f8d96088873740027897bbca4f4183976ca21cdd00003206e3ccf1ab8276a88bc7f8095b65e51f8d34d58000334c00b0bd, 0x74429c6c3c424f645a59ff0008593a1653740000c81b8f33c6ae09daa22f0b93fca600d86b36c02c59579ac11f82f6d38be2844fcd5800b236f05b93f0000669801617a0da3ccf10ea6acdd13f6c74a853dac9073506b4bf, 0x88a5c52e1710000640d8163ac33e98a1600006507da73571e678875128bacbd875000064d581b8f33c4dd53006c3580b16509a2f6c79ff2103287e3bf751601078000320580dc799e2508ff93f248d2d1a5403fe0000c942, 0x4ee9c66ca520000663ccf10365c8dd0f19623c900964b4e5958c3761d69140b1d619f4c522800032422c88f917a0f48ac5e2449140001989206c0b1d68989de98a614bd32d0f0000328587c8bd22a33c911718bc5c400532, 0x8d0b509e25db5446c1f8002368b9cb11b00006462a452e51e67881b3743c900964b4e5958c3761e294a988a130d1a8da83f07e0000cb186ec456588c58f33c62f4685a89e52edb72dac5e45a704a52d81693c2d760129000, 0xd2178000192ca06e3ccf1bca136d38f16306825b58005a5ac8413f2e40000c8c50371e67897237569c1faeb1285ec1f8000331e67881b18a5c8dd5a72c8594790f1630dd900cb12e2878758f907e49c8942181a3f103186, 0x8e63c8788f996b1d53c85e0000646281b8f33c41fd3006c0585e8d62ca5c82f0cab1f572a88bc17cdf8fc12707e0000c96502c06e3ccf10bd63cff9081943f1dfba8b003280001902c3c8788f99632d8c485e7ec9d96a141, 0xc34c4509861507942f00018a1d41f96407e0000c8c53560fd078750bc1fe984799e23c4084b11e4596d3b186ec5c4758ca1acefec040d30c681e203f0016a9965de1ac0000ccf12f6b04bfd80334f0c761e11940000c816, 0x15169cdd55c178c19719271500000c85e2ca5901fd2b0371e678af36306e8793761f28052d26a4209ae3446b4bd112268eb1ac4f2c0015212498ae0ad1d546c54000032594b203fa5606d07da71e43c58c3761f32c40b1d6, 0x13a4f09e00077c578a5bd62780000c81b8f33c4dd2ebb4e5ec4a0ea0000669803602c8cea3d404ae1293fb6c910ad8411371500000c83fa565902f0a8a6005919d47a8095c2527f6d92215b08226e178000192ca06e3ccf1, 0x78800c7e52a25cf600b44c3d76b443d3013e1ad2c3300060004a1e22f61d40001904408e2485e0000640dc799e20fe9585e0ea2a07555c13b5445e3fc04adb2f297ba8eb8c0b5a75004f0840eb3806ce3153107e00278d5c, 0x178d7eb697b3e8420763b27883f29512e02c4756c9263671880180004ab8ef28eb0000663ccf107e1783ada7037124198036be2f85e1f804b794018000331263ccf107e1783ada70375b4bdb6356c2f053d953e8420763b2, 0x34b35144cf09732ea4d2a32b80000c81b8f33c571927286dfa35d5c4b46b0a580003231695a801f206e3ccf117829ecab18b4ec28939f42103b1e252a5b2498d9c621d60000c83f0bc06e3ccf10eb69c018c5a562a1ea0eb, 0x1f275a262a130c27d2c4528c20984f80003200cb296407e1780dc799e23141a05aa56540542801f23ac6914bb4e3c579cb13589a92d45e8d11ac2c2a228697904c4d2b86ad78ae51e02a00044f8bc9eabfcca3560000cd1b, 0x142a84c35ad8d5146304730ae3c0a595c286b8ed3c0b81b600780009c8504c49889625700001b4fc3a6412f15166265345849652c000764b09853bce42832c4c40f00014582b857000066249d68987ac50dad1d60000cc49, 0x371e6789ac3e49757a11bb796a9e21ab000064b201b8f33c571da71e2bce05cb10206b2c01713dc7c8a593f7885c4000196596a869c46716920d43872960000c8a80065901fc4906617aa71505003484f8eba6006e3ccf1, 0xa60a004fab617829d8c1acb4e36093b7e3e8420763c47514a8970141f86b9361eb994e753c8140000640196407e2a2248330bd538a8280a605963ccf11a427c758f08bc5c4939122887b8959abab8bcdbf5a713e0000cad4, 0x35ca881fc009954c84fc681500012f51b900a244f800212840bc83f000064192801c34bc01bc637f0100a0000331e67883f0bc00cb201409b69c791a0b0102de303389200c00019006594b203f0bd1e6788a88920cea7150, 0x33124eb9cf8991a235547a808a4b88002c8afe059941e00000c81b1971e678aef04b4c2a90161a473e345378d551ea02291a4000f140b2c2348000198f33c6c00a70360ca98280a5e85177bd41e32c4708143c751222452, 0x3200e3ccf15e65940d97136b1456a46ab5a9fc3bc731d6e08868f12412c4083124a2698c4daa33c0f6de5308a68941e80003206cd5816a60a010a07f36a700eb1b50014c8f29c000113a2ea1e36a0000cd47a807e8d5800, 0x5445255ab459886a5340f00000646b3bf1d60000cc799e360160af32cb124890a703600c782060660f4cdd3770517a341d61e23c8e79ab3594ac75a1422a976db96d94479d1f59b07a0000c81b17b2d816bbf2104fc75800, 0x3206c538cb1511263ccf1b003496083daa478dea0f11e52c65a8ebb22996de21619e3c2990f00000645381b1962a23ccf1b011246903daa4f50792fe1e2042df9e32ca44a2f4681003c2a3d406ba3b0a58f000114621915, 0x2a80000c9b0aca8142cc691051ccaa4b0352550002764c532cd4800032ad89743c34c0000c964196f015b5952c63c0000198f33c40d8a7b00448658a81e03469781617b2d50394977f6a99622a150002c8908b78b74a4800, 0x2a90f2289864ae702282802a80000cc494ae0b0a399435611ea846939e700000198f33c4f73c423ecb0d58000322a0d34799e26a00dd375415422cc438676a9e01657ba818aa52f42855000194036550a82f0a89225a2a60, 0x892058544799e26acd30d2156274e04518674ded53c02ca3c445a06067035835521a40000cc498f33c4f28d25823ac690000323465aa0777f6a99622a3ca0000c8a88f33c4d4154788fd1961540000663ccf1ab9124541a6, 0x8656a843bc4780478b2af32e2c61eeb6a3581de2745d8d4626a39b56cef0c0b44c0ae2b90a25e2825500001915006c690163ad4c14052f34cbf950186878348000a8036550d58d234d4c14052f5fca80c343c1a40000ccb5, 0x260000ca7f1a26d5c7ab63c71240d91e30c5c63046ab5a852930138e6542582624fd32c09800032ad80d8163ac850c31b50000655b0d14fe06ccd8778d11a8c338f428058d580003206c540f01a4344f18034ff1263ccf1, 0x363c0098d209d4c297a142a8bbcc30d678804c0001909d4be3ccf10370cad53c4780bccaa15400031695a1454096a1e0fa2a80000cab6b2ac60b1965780348000190362a0784799e2348689e3006551031ab026f11fa32c, 0x3560000cc791a34bc4603796a058275990c6c60781712e20000cd2f1a32d6cc8371181380b0bd8f33c40ddaa6583b0aa3e301e524d412770e5c4005aa6588a8aa000a5e0585e8d106e06c098d21e00009f9081a40000c8a8, 0x5b310a7645e4c678cefa7ab0760ab3ce57bc758000191f351d2bb5d38070000468389162be080aa8700000198d10123580313f6fe221b5000066c8c791d803d964f10360585e84eb7852624af424f549c39a8328f7598965, 0x1e32c4080cfa64510da94b3ca2a0000198bc422c8c799e231695a57380710f09e500110931a6a4d7502a3b8f903222c1a4da5e248eb27a9cb6f1ad370b047104a8c290570c96daa3e6d6ceb9c4000b2c610c2000b4297a80, 0x9e21c843d40bc978edd2314687ac0001903632cb8c799e36a9960ec01e2a2d3942520e5cb2d91224bbc12963a6066c0b1aba802a00018a4a2448d58000331e47600f65806c659719e22a009d915206ae9828042899577dbc, 0x349502f0d2b30a6140001902c06c658bd1a47e07e1258f33c5b335d2cb63dc905e3f46eaa91204fe0b2251cf8d11a4239ff0000644ebbf4663182da7f9107e8000198f33c4f5b6669a59493b4bab9545bf1f80000640b479, 0x8c09ee2faa130d340c558042c000760ed8f550e3ec7ca8083c0046a4ff6fad6a018bc824001cf37f1250080031e1f843cf1b221caf22d2a81040152424ff4be980fa5fc7fc0001903632e3ccf102c2f4691f81f87fc39087, 0x5a5645fa2d62267fc002d2b2263c391ffa567c006dcfa6f34627bf44fe31489de0884b587680d0007fcc78879e3644395e45a51b2305434131062780d37e9087e12641e7a90b00d000b4a858879e364509c4250113d13d2c, 0x31449ed3a0672a8780052b5a5646e7d379a313e2f46b4fe78c6292b885118931ffb421d0393c4acb1e6c05af77e586b6a092368580020a582586c88728f31ee31c7ca7f5dcbdbb2aca7444440741200160088110000cdd37, 0xb60f01e00014aca9c202f85f0002b76468b8002d25a80aa95d914ff4c0f1dad18b10a231266244488112743c47eae1a8b7cceccaad72366290321e000b4ad087263e878b221e00111ac8c798f71f232925a7eaf189408, 0x46ac17f5841f51ac0680001ab4ac8d2b42d342364605a80a90f44137ec6a8645a4c8632d08740e48bab2c798dd6be9f97c24cc488918a2d501d1a00a01965d0e438ba2e788510b9400340019a7865fcc5945761028f0234, 0x4ff4be981e35debf8f91642ca6192d0ec7c71303ba5e8a518636b241b950d0b000054b4a3d87e0e5644dfc418994be985843aebbe36c49bc750c763241f40016959101b50039c7b9e221c3f5e45f89fe97d300fe89a21020, 0x24b140de9863144340053737b34228bd442d69cde8004fe78c77216000a869bc508a29fcde80001ab4ac8c7b0e41f8de82a1f485a20c5a4b4a06759e48a0bf822a35bbc78876dba1f4001691bd1f40aac8c7b0e57903f00d, 0x314ad8c5000a8118169441b5a78ec8da10e51e4c7c6ea7ec7d171642ca62e0419eb4e66ac7bbf316002a05378c16b4151e34feb4ac890db421ca3c98f8dd4fd171ea469600868000554de9852fa80b4ac8de421b1e69f89e, 0x63f60160bbf316001695405a973e6899bb227fdfa0fc24af50775a73160016900d1f550295a138834c297a7fb234dc154d0b5a434c598a7de6a0caa3740cf60deddf2271b87625121a000d6d887cc6f4002d2b2265ac02fe, 0x1f550295a138829fe97d303c64362f2d44f49e6e799b9cb344c58298d14fd049ff7e8496f05801dd140763ef4bb154d6a37476f66c40ee000b496a591b42f12c03bf2c28251ba09000b4aa02d4b9f346c898bb421c9e218f, 0xb4ac8daa10f1e63dd40b5f4ae28c7cacb73e9b8749a313de20c5bc03b8002d2b22035c48eeb5421e3cc7ba816be95c7caca84c3a44121b6b6e7d379a2f12f000d000b487d46e21a00169591bbe67ccd0fa00003569591, 0x35694415014be9818b88c3bac8c519a15023d87e1d847c871a85df3e81518b0003b96959131714668540bc11ede207e054bbd7f1642cb778c33e3b4f58c3b9028a518636b241b950cc58005a5646e7d379a2f12f018b, 0xbbcef8ff800a614bec8cf1bc8438f9190316000068ee5a564623153b421cc394518871e63ddcfa6e7469fcd17887aac0153000b4a20a8001b644c5dcfa6e66cffcd18d6fd07e125a8054e28153000456219533a360210153, 0xa4d32a684ad4c879a40a26bc23b2dd18b316002a0073b9f49a569e62054c297a80b22b4a3dcf1bc8834c58ec24c7fd134428a169ed325eae0080fca26000b4a3dd9174c87ac21f944c000390879e2b4ac8ddf3d408d0f000, 0x9e3601133d830c8d139db908a8980001c2f48d11a000162fd51a0008f73c6c00ab21c0aa9bde40ee6a256b7a0c28401a16a5de1fc5145a45b0c83c88daca898002d201a54dd0d408f61fa788731dd13e2f46b8204ad3d5cf, 0xfc3b0875ba44c2d177b114691685a0005a4e86a047b0e7646980450c316a2ba34166f885a000b233c443872bc889df75d06d02d059d469862cc003e5b248ad1a0005a4034a9ba10e63bac8d408f63b08718ba6f3401507e]
private def sub_c_0_6 : List Nat := [0x5be49aa185a5b20053e45744c004004748be9d8a1c6144c0000fa808b114221530a5eb4800802046b653545e8d69e92f2a2889512d34819289e45b04f9941a94480100054cc59bf0554dc068ee5a4e8439d91a811ee78de4, 0x1dc1cec8de4bbd69c515705be4081a4528c31b4dc23c24c6a1e1ad97b0188c345f46a002980453a08d0000b43174de6815337e0a8068ee5a4e8439d91a811ee78de40fc834f51ffb4e28822d705de40893de38a518636b24, 0x16456900d1dc54dd0d400e71ee7887e3174dc154d0168006c023446a439e02ef144004002d201a54dd0d408f73c4c5d379a0006c00b40541fac8a35780bbc51235000b48069537435023dcf13174de68001b002ac5a02a, 0x77e3156cd2b4ae2d0000198f33c40d89d69621ea018a1680000c81ba60f51e24799e363d4000d0fc4947e1205b2e48f1bbf0bc8604e80d000066294618da0989344c5b21f8000195011e40d9a40031499246d00663aa200d, 0x3632cc2d30428bbd7194401b644840d217e33c130000331e678965b1e49ca21430374c1ea280788a80068b48a51863689904d1316ca5a900a4d2513a9864394834b1c1571c680d0001c84390e21c0002593a2740000c8b4, 0x17e0000c9718f33c69401b1962a01323601e0498e4d09a2a884ba1402c4947e0693541b85400003609ad38131a42fc0b0bd04c0000c826b4e04ec8b661e32c47901b1a44229821419f4c8a21b58bc998e027aaff1dc5f800, 0x3000000b0bf874476579e371e00c1ad2630a0000c81617a2a05f8a78f33c45e1717887bac893a6ca7eeb685eb7654ca9800032f12de5919e2d95741fb2c3539781530002fc5e1642cac62d38d869649c9d00046d34268c3a, 0x3c6490fa185000065405308f33c40db8fa815c1a592730a001400cf8d91612b8cf0002a0a9d2a25c614a98000325c4541859600585f81b23b2bd199e371f124018358c16b4e7a7e8e732c37a622825711118030a002ad180, 0x8a02d0000192a74c85412e19f4c23ccf117e2f0b881b63f6f009da73746142f185000064540bf2a74c00db1fa644b867dbc02769d404799e22f0b898524a3f0d22d98a0da8359e36615c0a19850000663ccf130b4ae288c5, 0x2769d404799e2590b28d801b1409313a21c034000198f33c40dd912116f09d31f3140000cc62366614000191505c63ccf130a2d2c89082742d0000198f33c4540bf30a590b2b18b4e36093d8f25c54d405302e22d006925, 0x3d551a280d00151d2b8aa396600bfce31680000cc6b89a9603f00003254d405301502feca8a78f33c45e171a642d0c298a02769c0698b6cb5b5a59260fcb6621450898978068000e421dec18b000064540bf2e254e9818a, 0x6f849cf9971b224e9481e1036bac2f54e6bf114f1dbf500cc21d1438a2cbe2817a0fc0000c8a817f65453c799e22f0b881b2a74c14000d8bd1a1e227ab22420c513a256d96b69f3696966d387e6b42d0915ad7431661d06b, 0x2c1383187e0000663ccf10365c4540bf17829eca80d2c76a9960ec3c36454837c27449cf987eb78db4ca35faa478edfb366615521d1438b2cbcae80d0001fa9801617a1f8000198f2034540bf14f654b1cf11796a87632c, 0x8bc9e89594469a3c4081b53ca52d331c0aff1dc540000320355b4790361f81323601ec72684d124ca882ca148bc058d20a80fc0008413d30cd99ae8598a117c7e0628ec679b38ae1500000c81b01aad865c791a34bc78037, 0x96a0585e84eb336f0a493f89249ed532c5b6ee02f54e66cbc00980003206d5b0cb8f33c5030132116445401617a13ade14927f1257a127b54cb1bd256328b6d7854e1500000cab62116463ccf10374c1402144cabbcc35bc, 0x8bc4ac0680002c2f43f00003206c06ab61971e67887eb54cb0760a801f4c103013b4ee54939492a87ad480130000640d80d56c32e3c8ec01e04ed39422cabbc688371500000c8132116463ccf1036ad9030cb15034697865, 0x8b31612b8cf00031695a573882f40001925661467c5e5402d0002369a1345510ae0004f6788bf1785ec098266ca3b0180a80002fc5384d34169c1300017f65453d9131604c000190360355b0130fd4c297a14150098c3236, 0x1694c8dac5e8d02f624dac07a96034d1b5a8a24d2a8392729926b5707a0000cc4901b692d3d2f50033c7816407a0f40000db4969c0d965340d141edbf07a0000c80d8f33c4bd9e200673c780000376fc67b4519e000f1d54, 0x8a511071aa235c27e6503f80000c00019064a0070d2f5b310a0226a42000c849e30060000cc799e25ec0d8cf2103b1df8cf000064183bf27e33c004f177d6945e8001d80c05a0000334bd4000d8f33c40da141ecb8c5717b, 0xb000c80001901b1e67897bbca00c3f01b15034971da717a590b904e06400278d2846d3426886312e1a43e81400006406c799e206d4052f1508501e8f615c5257197bb4e2d05e964341600678c51c205001d2b3c76fc93039, 0x2f76909e81b150348679fab00d94c583d0000663c80d0074c00b0141695481b0c509c8ce95da74ff51ea004d06ed70190000320363c80302c0505a0320060000c8030fc0349ec799e3690190d11180de5a84eb32c61ee8cf, 0x6314dea803200000d1b29c9a22fc5752b01a050002578d35429300d00000e9803d01a3465a8030000641e83201b1e401d3002c052d207e06c4f678d99140c61ee8cfb00034000198f200e980160281f81b00d0645c85a4f1, 0x276da90809d80e579ae3922ca592c783f0000640b540a8e0c83c0039d72d2ce0a06304c620c4f8f33c40d80d4b450ca4b2b276358789bf6ba1341e80003205801c4189f1e678d2896ae8423837b39664254889034e8b44af, 0x641e001ceb9696705031826205a20c4f03751d2bd4007b2c150866aa16f02722b6580f4002d08f33c6279bf7255b4b0d5da6f15e5a08b38d69c5035caa80904003f8d4138001bf9e295c9d83f4b55523488007e00278d47, 0x95f2c0f22819d618c8887e000b4285a27a18a042d83d0c60016836a35951d09d0b07a0000c8030653ae5a0a0b381e098c5788313e3ccf1036c601ed2ba594323005b19c99239957b22420a4dbc24ebd8f9adb0ae0c800019, 0x12ecc8068008ae092a23308b55412bd268d225c0001900713e208164aeb66a05470280c898c578f33c40d80d30c11d2d2818952c0a1949276178df9943aedb0ba997aae0340001902d50001c4189f540069bfa6e1f806800, 0x4a69512c02b0dec004189a12edceda877394d74ae1e12e8da015800a3cb29a489700142d13d2c4f7180270000320580a0320064c620c4f8f33c40dd474af500252d901b4e950866911542de28137e13ad532c1d80c0f0de3, 0x26315e3c81b32e090f02f4b786d84b8af12e0000ccf16567245009700006401c4101b4ae8644fa59181324730b676235213634e840b0140644c63ccf10374e950c83912a4d41a864d213a5fca89c917d259259192448c272, 0x561c8c600d0000640680389f10695d2c8d4c6815cb0a4d4302d9d89680580a0322631e67881b12eda8dd8fc66575cea8f109a508fc0d20560000c80d00713e20d2ba591a98d02b96149a864604c91cc2dcb47420580a032, 0x150ad8099318ae0d693175056cb0c53a81f84e8e3365b4f5b5a582b00006401c4f01b4a8974af56d1e40b0140642a0289978ae5d63059514e4c40db36b786d916ba81f80ac000190064c620c4f8f203695a13a59432301d8, 0x14f6569502b0bc6fcec175a18bca95dbca8eea0b180d00006401c4f01b4a8974af02c05053c799e22f15b0130651043f02ba8e95db55603c89ad2d4898d296096d263e70901580003200e2780da540580a0a78f33c45e032, 0x7a95415025aae04ee25078502178ca1d7aae0ac0001901a00e27c414aeb649c0148ae1863ccf103645a121864b50249dc4ab54178ebba8bca5ec26d70294a041580003200e2bc4189f1e6788162620501900d56c04c540bc, 0xc31e40dae36d979439087750bbc765e30a20000c8038af510068618f206c53bd46d969c438648100d40001900715ea244189f1e678d2846d3403e8a15020c80001900715c0686188313e3ccf10360512bad92700ac53912, 0x89f1e67881b75a4f6f2da42f62d206bb011a178ec5659021e43d30a2701440001901e00e2b80d0c31e678b6c1784e9b50ea0bc0d40001901a00e2bc79057168365440640d428ab6151655d41630560000cc21b4e00e2b80d, 0x40000c8038831e6789e12f419c4f80003200e2d4eb01a28a2bd448831e6788f54055244d00003203415d9121000e2bc5aa880d45144f8f33c42896481a3d4c32b312e0000c82bb2242001c57a880d67580d14403c30c41, 0xa8e422c885e450595f2bb013a2aed514772a84042800b42ec0eeaf30bc0000c82b21003ec88038ae03430c4189f1e67881b8b55101a8a29d625c53d802245240109a2c8236b287913ed749eda42f6ec02f1d8902c283d549, 0xb39664ef318464d744280003203401c4f8820092bad92700ac8400fb2315c30c799e35114083506e214b210f0a36002880021003e75c4f882c68250850466fd8a8ab24e424b540dac629d5055010a00275c4f882c6825085, 0x5ca0d40001921003ed25e5b2200e2bc5aa880363ccf1710d36d98f5aca2341580003200e2b80d0c310627c799e206c15d9121003c012575b24e028cb410a0d56e554b787f196097bca2a171802000d750452a12e0000c8a2, 0xa20000c90801f64401c5a8ae03430c4f8f206ef2da46096f0ff02b1514a8974eb8c55c06813612c0ac0001900715c06c5a03642007de5b48c12de1fe8e764430c4f0575241ac628f14c46213569e0ac0000d0363a038136, 0x1a18627c799e206ec890801e0ac28870a9227c539122927fa398358c51e2988c426ad3c1580003313c4d3d530c27c003ad81a5904d0000320ac8400fb2200e2bc5aa880363ccf15208a07adb311b5943800001f69ec9290, 0x36b8e279fe8e62bc742a73eaa84a1c6d15e0000c8038ae0362d1fe8e71e67882b0d80c830da7036b8c939652c8f5220c4f8c51e150d314f88f2711f5ba620cdd3f30686a1bf0af000065158942ca0d40001900715e2d544, 0x9c4fccd682e00006401c5a8af10627ad944c9f2094760c40000cc790060acb2a2d1d80362d06c06406e2b861a880d6d3bd488313d718af24cb651327d4f818a3b4e6786f79b22f105c0b80001900715c068618b40ac365a7, 0xae00b80001901a00e2d06c06406e2b861b4ef523ccf13fd18a39aa73d1389e197f15e0000c80d0071681586c06406e2b861a880d6d3bd488313e3ccf12c85951682e1796569512e1b06e8938346fc188931fe8c51cd539e8, 0xb7825a368c4a620ac0001900715c068618f206c01193a8f1681586c0640baf28b415074171da70040000c8038b40341586c06515ea206188313e3ccf10360d6d3bd405cd8d5b0131796569512e52058db28af24cb6431281, 0x8b515c068618f206c3602e5de59515a2db4e3b1ea2e32051846e23c4ec1dde1bf38e656671ce254c0b80001900715c068618f206ef28b45c6742d382e00006401c5a8ae03430c4f03764484070303526930778c2ced3b135, 0xa4c0ac0001900713c15d2a17f65453c7956c04e2d5378ae03430c419e206c36163150742d385105c9d8ff46124c4096cd705020b80001900713e9bc738bb04a934748da4981700003200e2d00d0561b0170320560000c803, 0x1b3c436392064da8c389d0640000cc790561c9960038af16aa244f8826fc068619e206c5f8bc14f4a9adb6a2f6288364eb34c5918fdbc3fd1b62ed2605c0000c8038b40362bc4f0360ac5fd95a540b8845d9b787fa36c5d, 0xa4c7f81a82b00006401c418b515ea24738c20d406c799e213236961adb5751b17b6ce144bf86c020d70458350003e111ce22581440004c6b631826000188309b50350000640102b3260ba3c87265800e2bc5aa8913e209bf, 0x951e6788140c200a9b81bae049d8a83473a866b2db3205796a2540a8e6fc5159c21e1900809d2107cca3a284b417a2f9562fe98ca0c730ae0b80001900713e2080237e0362bc7903716815b2c0e464c1703221003cc08d2, 0x89f104011bf8ae0343081b28e96a34880aa9665b50320000640680389f10415a575b24e025540a8e0500153737f15c30c799e206ea2281ae049ef2b15068e74b202e6d4bbc5e02e000064068038af13e2082b4aeb6540938, 0x13b5445e59f5e81441fdbc004000df85105418678a57a8e17840165aa8da9ae0352bc1440045d8d29dd50c620bc00278d440c695ea3ad96d44e01a95e6b8130b2964b1e144000c6aa2e401a80003200c174b40575012bd47, 0x24e0b8000190071040152ba1816cec44fa591818d45a4260363ccf1b221c84391836c6307e01405600285d0c3b09a84305a0ff13e9d52c8d80500001900715c0686188313e3ccf1036008158144af5016c93805d2d01955c, 0xa5684e2b80d0c206c171385fcad6404a85080b8000190071062780263516817125a574302da9c8ae03430c799e206d71b4b24e0b8000190071040152ba1816cec44f6351694e2138ae03430c799e206d6cd602703f171b4b, 0x2100c9191de450d9c691898d8cc29d52745e3808d3dc50c88247aff05c0000c9080071040152ba1913e964604c8c6a2d4b44260363c93856b20254482440a5534cc49c88bc99bdc3783819283200006401c4189e0098d45a, 0x7431e67881b62449edd876904ad49c34b11e1e2ce3dd0360000c82b0071040152ba1816cec44f635169099251f95801900003200e20802a5743227d2c8c099239c6a6352d14e21374315c068618f206c170a20f167067157, 0x6406ede1b601a2a09d3c06cb5b6d3b4b0040000c8030054ad4e02b05d65453ab688313d8d4b474203451078b38f74068000320c801c4f0560ba95002a56a72ca8a756c0362bc41a194b2302648e69dc2dc6a63516a5a213, 0x5f092ca348c76e9c8158009e206c0d80003311dc481b0013c40610722f3f406c478f4e267f2d03af278068009e347e2347b3b095e2400d00012cad8ef0060000cc799e200e27c410054ae9650c5391802d82b05c29e9546c, 0x6a8378158000320080b53f6b8d96b68039e20362301b4ae49695c7c742316a1a0389eba01200705691e52a86a8d2c0170320060000cd2b18b13e9605a0ab2258912906400001247499296af55305c0000c80202c95e3e4aa, 0x4f64a933cd08fd32a721c94b0ad853cc86501bd7502e0000080b53f6b895c159e3aa516d745430560000c80202d4fdae1256976fc07a57a5713e20931a5884ea1ae85b60902d05500f20c5bb1248e9325fc8c1a965dc8930, 0xadad95960305200ac0000203205a9fb5c0060acb702ea86ba2a944f88208cec1bfaecb6e8625a2114aea842417e29c018000040640b53f6b8d94b701bac150c162e83c67901244f88201c3326b4b52c241c898be10d23a63, 0xa60f01e23a822d69d6c82a0d75c1981020a2000ad97d0960000101906407ea154303600e27c4105cb65901082709d0e304507e0000c803124ba0170452107181900003203e20c4f5b24e1a581b24e0ada693a05c001a580f, 0x6550ea101f6b80fd401e3885140571c914e1448434bb4f6fc2f45e5b212c1900003212c8ad30a64a8095889b72cc0c1a5e9031324124d0960013d1df2de1780000203200c1fa808a02b80d9c914ed962104b06407dae1e3, 0x6b878c2f45ea6412c155376391452bc7b8db3c4815263935c2568a7b4f6feaa4440a218800365393574bdd958756e40e0f44bc5e43fbfa5b41104305100114c660a91220ec1f84b0014bed42805fc0fc0000203200db281b, 0x9e20324ec7c25e848b154373cb6ecb8556241d8000026ca724bd97fa54ed23602aa868b83b0005a09fcf183d3b143285a57a8f3b01e800033106981e303c1c0000192c83c6d71426b618c0000203200e982805d150ea101f, 0x12c0000c802a7ed2c9c5a701e0f627ad94af4ad8d213a594315ac8029f18254482440a54f02645089a6620f49c80710a9330ed6a9960304a304dbe902054564d7b45282db430543b861d800002a574b109b4b1e203db2876, 0x7a0000cb2c8f62a227c5a3c827d989bf1500000cb4bb4e4e07887001e1da3d8a889f168f20af060cc44d1bf0ec0000c8028f73c407b656b85ecc901f135764150af00000a981e312cd717401f1500000ccf166278411aeb, 0xa8570c3b00003200a9fba11f295d6cc428bd13d3d1df4c672db84e50e0000010196963c49c5a701e1c03b595b48d9ad50a8a7e0f627ad94af4ad8d213a594315ac808c053e544824c8781422699c88560982a0eebfa56061, 0xa7f69c07c518864ba9baa0392bf8375aa65878454b875d66a07a1b156b2014997665cda0240a5916f313884491e308000020321c220d3088d4fe2f27a3be85c3b1665d0b5221daa65904db699b7cc6bcd6ce515000001543, 0xa656e41c0a900114621a6019e0019c2e8658310000190040f5a58f127169c07d3f0e11069801e0d62a2990c24ae59a28543a84a80664622562244013695a9de70a15733794a1b30184000010196964e038441a654c035c46, 0x13c6952a1392dd9989bf1520000f09612c000010966b8ba00f8960000640147b9e316a29444a60312a1d4219e07c288510000669834b27169c078513c22a575b200a20000c938b4e03d9603070e6a1be1432051405497a, 0x6da1d83006300006415da701ed94e4d6d56c29d8c03d07a0000c8026963c49c5a701e0f46147b9e2146df896a6018627c415b228454875a8628ce48afb2a0f4000758da1d40001995ae863dcf147349a268754d6760bc875, 0xc695e78c7c0ea0000101905c95e27c41a574b2303a1a7f430ec36a3c065d3221363403c3182bb4e4e15ac809512094222052a9a6624e42660f6d532c060784bb3256d06bc421593782946a36e238f70151272048557f141, 0x1e8a2bbd65b5e2a49ede54a22a400019005181740450c34fc07b6656d4a98c0d44a2856cbc132020a88124645d208c126964532c300a90000640135c06418a208030ea420e35a708ab7d74320a841d400019612d2edfc5a, 0x8c07805493825e3095ac80526b6e542200b415424c8f16ec481405d1a837acbae407a0000cae808a1862794e2c403c9c13356b2025448250842a563fa7b44f80e2156cc8b95b0a70547be070607bcb786100003200a27d43, 0x9e21151a10801ed2ce4dbf56c29eca8af00a0000c80206418a208036b8c243ad4324cba1a5adb0c24e2df82300a0f4cb8050000080cb6501e0f67880a01841e2338993a06e3da57a7f4add0c488f8d7062a03a8713d7452c, 0x9045d8d78842b26f1102696dab78853f814a9051f36875c5881509b05ec4824d3a252bca6586000a0000c8026ca00c02d6d9e202406c460371ee9fa5724ad71d083d32e00c0000203200c1906289e0169f99203f1ee2d2e8, 0xac240280003203d965aa56d655be032000064018ed9e20262347b00a95c62d2b05e0000101905c95c31cf18f950e20d2b4272748380a89f4b2303a1a7f430ec36a3c065d8d00fb54cb018228b4e4e099ab5900a4da44a8, 0x9005eae824a5f4da052860000064010031da03c179270642aeb682bb7f69d9625700b4c0f1c515ac1242ecbfba0919974c498554c300002e8da1e40a40ba0000c80f24ecb2d524807b1ba3857f092001a7b6e1fe0f400003, 0x8894c0f183c97e174ba5806d16e46a0384c0bbc1d9db0a3550288000320092bc5a3c71122917a659741b40a55f49286ec8065c9b01e1db3cc0f00001900400c7682f0576fc9c5a7ada2ac3047b8b514a2205d3c64b467cbf, 0x2ecda1970a57901103ac8bb929c5ce4df38e5dc2880052a0a1ac875000064010ed01e6a2219e148cad525cbf22a6c65305daa96007a0630000662d45288878c67862000064018ed05e0aedf9e127169c078304ae5ea2d452, 0x150e0c7e914939371da2f126ce3ada148000011e38a310c3100f19f73c1c2a28752081283b48ca295ab7c94e6c4895541e818c000190063b41782bb7e7849c5a76581469586200b4c0f18c55d710dc39950c720936480, 0x6601d4521121525dae848094c454d8d541e80140036879029454800032cb2d537c7160ec520000320092b9e38866547680f3514c0f0d800882903ac8022a6c6560f4aa81d400257a563169824b2ec9319748f0ea9c645875, 0x83e2743180003313e209bf0c00000c8031da03c1802f05769c9c1e100ada84a01ea6113e209bf00a0017581e0460780001900400c7682f3c20ac9c5a701e0c1965aab7e18028c7b4ae01695c7ca6078c62aeb886e1cd4063, 0x6d6a093b6d3fa650ca9a82365b687206209440ded129c94d13f4aa12200007d378c11468482a1234a853d9517914db506362449c814b04fd3903ab5c2c8595ee875001426d55a16da654de91b0ea0029bdbca871a900b6a, 0x2c1d47ca574fe3ca9e23d6b814ed516e8116f02980002d4de8982aa134ae28dad18a9fe234ec24a1d4488638a62bce90750000587cd4588b14ea11c35422bc000168a29fe7612501f426958c588d182d68b75e8c4ad55a1, 0x1b72a45780003200815da700678407b2c15649c548325ad74024cbf0ba244000190040aed3d2b01e00c1832cb54da84a06018a14e2f2505a849ccd9d170e46e2196d220818dea7f4f279c214e39cb741463ba084002d3d37, 0x856fed39e1a5603c185523c631575c5b8a350c488af6d02a422483242932a30219172024626f0420000101902c95e2dd431da03c18176ba12fc7996715e0cea74832420864048c7fae449854673cd52a58af0012409cd46, 0x494ea41a4750d2943f000064d3c48800032008028164af4ac018ed01f6a815842b7e08627c41263432965438c024493b124a20ec108000329925b32cb54db56d9af0b4c96449334d339048800032008018ed0560140b257, 0xb7e144310ab0781765f8050000080c8031da03d965aa00a0592bd2b0433c48380901b119c4c7c6d4e8462a03a8665e27a28a5969c99c60690780420910fcada953189608548141300a0000c80289f50c0b36e0544097a07e, 0x34a9b92ec8f104224958510000080c82f01e0c1961434bc0ca412ef48c2923f4909146a0d2a6e70f23e9c83c00114a2225e05e00001019a7e07c0b45a1240840000203200c76805a7e07c0b47b1460be982803c20aed3896, 0x35a0f0000190045baa195faa4090038070000080c8050360aedf821006784078306596a817138a60248f1c428a0baea19d36400bc1e3300a286dc39a814851095c5e112a80170000040662145022b4c12324d8fd24245481, 0x6596aadf82105d2d80383c3c614423c5e3be9e0201cbb053944a883266df417000004064b75430b270a2f23d0a2000010192dd50c10c41079582bb0230780000101988313cb754303696935c5f91298d3393425b391a436d, 0x2c60ac000190040140d80301e0c0f082bb4e0b8f10940c00caa4cec03d4fe9801603c0000c80200a06c019e105769c171e201e0c04a060b5408676280a789fcb70428100b028d43035018a21490640c80001900a06c15803, 0x780000c80200a5baa18320060788402b1d91ee9fd523c6bd016406078000010190060788402b1d91ee9f8056596a89036a6d81814027f0a25b816047a8717a0327805d1bdef2490640017a2f60be0b80001956c2fc53d95, 0x50150c698420551793d1df0ed1c8643700780000102b5de4f6f2da42f6b8cb1da7b002a4c6dd097e1080001900513e20860055580e6a5aa87504200000040640181e2100ac7647ba7e014b754307913e20860055582a0a5a, 0xa87582bb023006000010198f74fc371e30ba11c1645e3bedb83f4424f01f8000190051ee9fc6facef783f00000406437092a863322f27a3be1d9b70950ba0000c80206400c0f1080563b23dd3f00a06ed503c080248eb552, 0x5034a02a87d5d213402800032590b2c4f882b647900503763dad8606ba1b8268ae03c0000c80288313ed51421d91ee9f8400dc3312d543ac15d8118050000080c803b540140f1081d91ee9f82b0640f03707e89f1046625a, 0x1601ea3bfb4e586ae97b57ed98190000060140f0920423c8a6cec00e0840000503c06cb2964b1ed6d738231a6135aeae904008400002a7e07c0b09203c00001019036594b244f882b647958f00a07a9f81f0431ed73866, 0xbc1762f532a6e0a96c9868c40ca1e5a73d163c2686e43158dad90804449de1c346a6624a2ce10420029bc6c69a40a36a575b310a2312872ad2ea886e0000641903c2100c8004d0226f509b34f7321a270ce40de3a46f83c, 0xa654dcc3462256f8cd40773712b53bce1b101b8841fc07969e1e03c000064b29647c66a1ebbef3d16021a06e0000080cd432dc0793d1df0ec25464582064000010190060140f01b2ca59010d43a845bad42808a13b0571e3, 0xc09957382003c0000c8032ca5900281e0436a99606e1241bc7927f284144840ec08f1793c1b28de1f802800492f783f00003d3b0afd520de0000101903c06ea196eb50a02284ec3c61741945e0540f16c86e0002b8b2964, 0xfd69c7692524c41ec78168f68d29401809a1b80fb385cebd0378558822040c00003317a27bc42576c0378000061340292502c590b2d8f24c3b5c935d0c0a000f0215fc6e971b202862062906e000064153c48216c010800, 0x1e2024078100d020dbedd46da6a1f1a0627ab6edd4b11e42dd6138b0fd4fc0b0890c21f80001989edb4f33388d6211bb1021120000cc5ea9250e358f9b5a46ccaa5d7a22100035b6ba0803f000004064028032ca591ebde3, 0x9485d86ba2f438d821dbdc3321f80044322a6c6560f4aa825400019030420078032ca591bd8f1012040340836fb751b69a80fc245f1a069623c80b47b146185328890762240032c60829048800032008019652c80608437b, 0xc01da315328bc40dad4780300000101f61278c7fcb50ec4d8448000320080c10801e00cb29646f63c4048100d020dbedd4b752c4795a700adb4d43e340c1f8489121134fd2b91b32ada984d523c75117a4560742555ac80, 0x244746218890000080c80f2ca591bd8f10120407901fa877509b462a651783f076b10f84d419571646c812578d61f8001036b51e03f000004064019652c80608400f6f63c8788090201a041b7d0fd50c0f889a8ada9b6136, 0x6594b237b030016a2b6c0fcd3c8108937e0383189600169e9b82a2714c2994ec63947c4b0f924b4ae360c588c18d32b12b2b7948133068a594318009d947e2947b8893c6c236a13a2f1122144bc258000198bd1ad2bad4, 0x70e850815883500a6293904ae1584a87f0ec0019003539a1fc1a800004064019652c8dec7881fa86060028963c72d454c5e3bedb83f08969e4083f0000043c65a81fa876a0048f213812c151bf5fc0f05480000407ea1da8, 0x6127d9b603c000008019652c8dec788091e407ea1da80fcda8f1cb506a1d84e04b054bf81e03c0000080c87ea8600cb29646f63c40481f6d478e5a835963512dd35b01e040795a70300162f14b3be4ad3d127224511b7076, 0x6dc1d807b7b1e20f47f80902049da436d35a1d8001652c842076bd76ba83ad384d46c1d800002032014019652c950c0f83c2103b492bd702d1eed3a349e21b91b31c41c0f00000203207ea18032ca591bdda71e20f227c41, 0xb4f3c6c7b9203c1d80003c006594b237b1e32c43f5450c2bd1790960fc001b536c04025800019006594b237b1e20265880f00a0601e076b7ec24f302496c9952baf2054b501045e3364adf185640ce403f000032594b236c, 0x780617a2f212c7992b87e6dc0f47f927690db4d687e000065849e38a315a589e66f76fc04dbab4e03c148205ac66c939127c6db44aab59488bd0e43b7b879ece87e0000641e01800a00cb29640ec1f8840ed24af5c0b47b, 0x3501d80001901f1ee7882a8d64092438b6da6a0298000320f00c005006594b207624c03dbd8f19620243f06104805a5acb66d4db12b8600a697e2f12705cb6c4b02e0000640287624c03c019652c8dec788090212c4795e3, 0x2c14c840ed24cf5d1a5a75e8bc99c0760ab17a2786f2561351b018000066208810ec0000cc7b9e2058b296401edeed38f21e32c4081e60c2bd029b760ec448a1c0d8d66182980003203cb29646f63c40801d490999b6891, 0x724f46aecb30a60000cc7b9e2058b29640c36a258c4105c18078b92b1e0f0002d02631ee78c5a89e83a9d52a89a219ae9d83ae4f41736ca887924302e00028a759c690c592a241105c0000101900a00cb29640300f01753f, 0x24a4980b47b9e20f0298351a71303b06e0fd14878a0eb08041c90ca078002d4093a5ea004e45e4f51e0b79b73be7a9b509d0fc0000c8350fc6fe9920e06a0022f44f4f4750b787e0000663dcf1006594b244105d168301cd, 0x61f81ad435e4b70118f17240406507e0000080cc7b9e203cc932c006594b244c248d2ed38f18105ac085bf0c5600370ca8a4ea0eed840fc000bd89db00d94d006e00003c019647eed2c298000040640c19265801401908, 0x18a0d695d431a4bc96e0960aa08c2d5a71e36fcf1c5e8d6241ad8108889e82c0158785fcbd8fb074d9c74cc84c224d353d291e95127c9712a000d3b72903288d122f12624c000b17fe24c0001900405a9847b9e203cc932c, 0xa8634979096b7e78c31452152b081535dbca0f4344137323fc57800004064d3d77aca3c6d3c7b01e594b209002b0f049d644d83d24024a9466e517a1c7b82a4000190040601e07e02d4c14047b9e203cc932c00a00cb2964, 0x2d4c0c9005006594788af126da9b60feb08226291320fc0000101996369c0b2808f6649965bf3c61882f4528bd1da9920e8c573e93277127321348930000640103c01f1ee788031e20404ac4c0301f80b53050064996005]
private def sub_c_0_7 : List Nat := [0x6ba4f6f283d0d104dcc8ff0c6001b60630c6002958031e224c62cb11e569c075bf0c2fd83a89500006627c41968c68498000040641e01832400e3dcf10a769c7887e6132d227c416d8c691487e0000080c8958980601e07e, 0x3c677e21c5612a744cdb5b5825fcbdd806cef743457f7362be514a35f625400009ada0410e0e0af62bc578002c3575bf8af000d75b713d0d104c4a8000040143f2570063c44983c01e02408018324cb04acb60c678e28d37, 0x8865b4821e71122bed5c93a863487f2db12c18c000e2834a56a337515e0000c8020306480183c00a1f92bda71e43c431c5e5a8255b636a2c90201c09396203d9606111350c692f212c2240000212603c04810324cb0b2964, 0xb4b9c1e000032008028032c80619619207803c3f257a5618da684d69614dcc35d1fb3c6233892051f062a0395d50c150b70300000c80200a1f92bd2b07803c0c19265800cb25a71e43c4498c50c71796a095810da9b61d1, 0x32062a15aa006594b204d6baba41544f0780341058f5ce0f000002032062a15aa00a00cb29646d4d6ea958f5b93c492c7b0780000c8022ca59005a3601f344570d324a49a66c7ba5004a7c0f19fd63d2c03c89a02c000c6, 0x7084d87f9ce03c001aeae905418c0000203200c1e0f1012062a15aa00b1782981e2f6b06b6ae9b00081e22db21014c002e703c0800b0b724a078000f1012042d3b6c6bb54adf9df27a6817a4b66dd6c13d06839c14c00002, 0xc4e86d7b87acb5dc0f00003242078b093c76fe588f24af1acf344415214c000030783c40f3090c0db00f00000400c1e0f1012040795a703150ad50050a6b083186ebcb690bdae703c08db60ebaa56fc8409c96c0f434083, 0xa6000010190060140c5aaa8402c0f53f8f73c40b1922ca59026d8f3f8ba57390824c1bd1a0556701d81e0000320080c542b540140183c1e20240801e6d4d6d84dbf3c65ed60d6daba5fc31d806cf179e20e83be42055053, 0x2cb69d8c549102142a25aa65852c9391270e6a1eea06108acd7f0da0531ae340f9a7e46db51950d00000c80200659402818b555080581ea7e6480b03c1e32c430b385e8bc8f30f2b4f1ee789642104983b0550461bde306e, 0x6d80803f00003234c8944624f52559afe1b40a635c68a7f509b52f20402100001988c34c35964b4e448b2927102e1cd43dd40c0398c5490a1510422b35fc36814c6b8d03e69f91b6d46543f00003203869c460d63c408164, 0x8d74fea136a5e40803f00003234ef2912789178a19448d64aede15f5e42dd02d65aef126340541080000c80e0d034ef291278911893c5e0d6590b2da76302042854470e6a1ee87e10850ca246b2576f1790b70751a29fb6a, 0x5e42dc4b53f8931a02a0290000643f0d32251189380e8bc1acb2165b4ec62a48810a151159afe05240a3446ba7e3e5b55ad3a266c8dbdd40c0a4000190fc34c8906801c1acb2165b4ec62a48810a1510422b35fc0a481468, 0x678c149a8290000080c85300659402818b555080581ea7e6480b03c1e32c430b383cc3cad3c7b9e31062600e052e2cd43871563f896a2401c0000c86801d1786986b2c8596d3b18102142a25e5224f10149432891ac95dbc, 0x63169c6c026b2a29e7893ab1e49c840ec5bef1011855634d6cee81f66c0380000203200cb296400a062d554201607a9f99202d1ee7883cb4e3c878cb102079830af25e8ce02980e0aa08e2f3c60b01b814959106d9c02800, 0x93a0a5ad96201c0016847b8f34fe3e3904af4e463147052000010196594fc84125788ea00db1a37f63cee81e0000080c8032ca590028bf63169c1359514ead9f1daaa84bc96e336210155e20180000640100517e00cb2964, 0x17ec62d382614e0382281603d4fc1493ab1e420a435b788ea0df80e0000640681b40695dd082900005909d38a573ad409e4a804440f000004064019652c80145fb18b4e0985380e8f74fc0c32c03cd2d6e13aa8750806b89, 0xb4f6555b00e2753c40dc7b4af4ae3e0c5a8713d1408fa555dcb600e0000080700517e00cb296463169c6c02614e4201581e02d14822902030ea0c900e000064011087894fc92ba80366fec7b5b03c00001019006594b2005, 0x17e29c13318b4e360074462744201581802c1143b452204ea0c901f67000c0001900403a208050060985f8a788c4e88402b7894a89711d2ca5918c5a71b16569f920751548151020ecd140c000032008019652c80145fb18, 0x97ef20c681e0000662606225b109fd1a703c0000c9e38a316c2f45ea6412e9b81800006402908007118698bcaa3570b21655e769da6b7e24e03800019007118698bcaa2276ae0be3ee5ed60b6600a00001019006590b2805, 0x8bd1da990c38c4d3c9b01e0000080c8d300711aae09d00a0385e108bcad36d3c41aa2f6a9e036b484f6a137cb7e078f181fa8695cb70320ba2a015532a6e202314ad26c9dda7ce1ba607800019005118bd81e4ae86d23230, 0x40640f00388c34c5e005210039b35e569b1040b44ca60a0063ae8a875080fb5cb7e78c0c5548a476c7244205e0980000203200e230d31780148400e6cd795a6da7aa2276ae4417b40d974543a8407dae01803c05a2605e, 0x95cce8260000644905d0640aa2f01e0000080c80e00a42001c461a62f220b66bcad340f026a7ed72dfd523c755174543a840612b96e0641754045e0554ca9bc6295a4d814b4f18774e720180012084024daa810414800, 0x316a99637a24e48ed39e10600385e09d8836fea91e35de29003c438a231ccdc82092919184bf7905d0038000040640700388c34c5e00521006018441aa4bbcf1923b7f4fed3daaaa22752b81e00e06a9e08221322413007, 0x600385e44100ecfdb18fe5ac0687ca57270476a4c8910401c00019004061964461a601484003ab9546d537a24e0c0070bc00ed8d6b53f24769e20c514a09452a82a0ea61aa183f0340000c802a7f1186980521000eae551, 0xad55425d0038000bf17801c0001900711a208d3ab8276a88bc00a42007018b54cb0f09236f569c93a4802001c0b44c50031c968fe884890861e30c4f28bd005000066230d300a42001d5caa2062d532c6f449c91da7, 0x5e603807810bca49db325665804000016a6000c028c60b727d7980e3c6d34085bf888040000020060146305b93ebcd40530020cb0c92e806b50c080000060146305b93ebce8652b13b5704501d6f56e9b312d795108bd010, 0x93e276ae08a2103b00c44d035508070922c85952537e9004b40f000004f581a9920340000154324c2480c0000320080b5308f600c028c60b727c4ed5c114bcc070102103b1eb2e832550c1a81000005a9800300a3182dc9f, 0x18c16e4f80702005a9847b13b570455435b969d79ae86587dd9881e0460a400108b78cd40f00000400c0285b3c72040b53018d27c085a703c03da688f24f50ea101f62ac80080000320080b280a611ec028030b7432958c6, 0x52cceae029000b9d99d5d05200001016a6000c028c60b727c14810a840396e2f3b4e040000020060146305b93e01c080165014c04ed5c1151341919203ede96e12d1fd69d120100000d5c832c1fcde81900003200801805, 0x8f628e269065d0594b258f60cccc7f19374c060000195e67180800003200a3d8160060146305b93e276ae08aa60040840ec03006aa100e12459579da706402c2680b0000080180518c16e4f8075e81bc318553240a419000, 0x2c00c028c60b727c059088f63b008045b4f13c0389dab822aa100e5e8060b21655821549337e3f20a4968fe3250800c000004066a100b89e00c028c60b727c03d0ca56274072f45e6156d38180300017944118c16e4fd5c, 0x520d999601a00003c0180518c16e4f807ab8228b21655e769da6b7e24e0600001900402e2d44f0060146305b93f1ee9401600e276ae08a2103b0085a708a061eb19280e1801736c6bb50c931e45d01983e84d0200000c802, 0x3ccb0c935c0160000c80b8b40400d5bfb4e0623d80300a3182dc9f13b57045029ada4f1d502303c3fa2681e0000640101001e02e2780300a3182dc9f00f5712b5aaa842dd810550520000c00f0060146305b93e01da6de5, 0x140185ba194ac05a57020318f19d69100a4000190060146305b93e01db350ca5602d2b89d01e068c3da777c0789c0705b2e3e2781e0000640116e90691cb4cbf7906340f0000054fc0800000406405c5a0200600d5bf, 0xa56d700f1080520b81904908aba00703f10c182a80cc01c0000f108016041ae02906569c028030b743295a5718c0f24183f08239574024203296a30490000092384100000aa183f000064b703c000064e30320000662782e, 0x4661c1c78180014f13f9090300000ca0a01c000028030b74329580b4ae0406349f13a03960818210e48038603ac7e8038000060146305b93e03979da701604003d0ca57541ae8ae09a01c0000b02000c028c60b727c03d0c, 0xa000018051143182dc9fa195704ed2b01695c03daa6587dc071b821003c0d37a24f69c0c02e5b24e2a483c9072224483f0825a47f09197ecc8dc9977f000c0000300a2286305b93e276ae0073ee4200d5a701743295818, 0x304e00d35b0461817388507e0791b20e0300000154203c0000c9de03400001ceb00e95e5a59c0201e01703c07e19a580439a0c60058230c15daa825a0300012b81005d581ada5ab555402000b0000662d007001648504b4, 0x9683c403d2b4274302d8103b158092d2c53800ece206068945f19272041dd6db3007e7c01204b5424e2560500000649884b000064a104900000e75cb400e95c0da0703022aae59e052000170039d601d2bad996967008078, 0x32d202e8000073ac03829a5684e8605b020762b012505d4b2300ce4c81e25a59c538c6103b5bb54cb0248307ae3c5021e06dc142cf1a835ef8c299339c89a6410544612fe1ba1c0a0000012460a80000cb250a60001702a, 0xa4284f18f80fc8380a0073ac03d2b4274302d8103b15809282ea59180670789696714e3186b76a996049060f5c78933408175a79e035e6f1b759f7f00a88116a14a8c0b4b307c72a2550240ee26c9c373958a102f000, 0xc2c242802e04676030315902ec9d697e0f407c53ac20de0000101f03e0000cc540dc00103d9f0d1274b106b000065c48680013c40d85e4ae188000198f617800019742140000039d72d014d2b4261424e85e2c453acf029, 0x2c34a030832024420bd86f0ee9ac3c3b2054c7c1f81e10c1ac0007503ec098f8550f0000191080c20b91240ba92866b28790e0c183a8760aac818f81e0ee000015770ec000011920ea0000ca280e00000486ea5004a58cb5, 0x6592ce4b10dd2d65a3090c28669407775419eb28120461800e17a0f2c741f81e03e33107097a5d796d23446144e03f000b3843d848770001ac3786b001574a706893a1bc0002905c00c35cb10121ba5acb4612b06b680e, 0x35a08c2ab3911e210000193ba23c000191c82240025a8be559318831080000cc761060000c86c0d8000148500061292b88018084084d9c21ec24408004ae04017560046182bb03f03c3318f550a54200000290a01883582e, 0x704e5df2daa03c08d738840000baf2912878f769b965b32eb5848840000a428062ab8204038160061b08400f0d60b96c93810861950077ac70f0890770002116c86202c00c3610801e6a2ae0898be5581fa7d10739abb058, 0x2f4b9c1f81e03e33107097a5d795a230a27019c000770521403155c10201c0b0842716fd010840000a428062ab8204038160061b08400f0d6211031093b023df2870108000148500c55704080702c00c3610801e6a035884, 0xdc04025257b3842508034ac15d83003f03c3318f550a5422400050a936fd6ca021080003380300f2d040d9f1141dc000290a01883582e0075704081600e1b08400f3501dc42164b3823658b09aca185d50670f208c3001c, 0x10819c35834034f94ec3150f76a80f2e70340000d3065ce1ec0f01a000426059d8114000170290fc1dc420670a018835803b3367c0d55106822440ae71140581f81f2101300786010a22400019400228000290a00b80185e, 0x6120b8d302927a818c303b0ce018119d80c0c5559806000c243740f02007d7480600c002d501e58419c0043c81b4dc148000521403107e112c2445551034068000770522265a8031021b0840500c41ba940129621841707e, 0xe01683a8767201dc005b90384216c9791e85e8d40d20f07343b8000040642e05c00151ea0257a82172a105c0011422fd41b78e402e53a0b80000cab60d60000c8640c8002588039693ae5a8610120140d06ea5004ac00ab, 0xdc190841640c20240d528025600558936120b89e86b30c0ec33bad37f4dc2e5b90381dd3507ea92b647a17a3503483c0716401700007167c1c40002ea6f5c0381020ea1da36b900f61f800019a741ec0010805c1dc9c315, 0x210590308090354a00958015627449b0905c1dc4d537b72070388700f15252bad9038001bd1a86f81e081078000b29f38780001d4478760de735903060e352438800bca5ec0e88f0ee00001cb49d72d6588064335943c805, 0x15624c3702e0b8070119d80c12058a87aa92070000039693ae5acb100c866b287900a1b8321082c818404d280240685589d1260b80e5aa03cb6c2a8b763f654bdb3611e0700005c0072d275cb59620190cd650f201437064, 0x12000018050340ba588090dd2d18489313a2ae944eb0252d6c006100c590321080385a9080342c2b6c1f81e03e1704784c0ef5804f97a0554dd97806000184171d80c12058a87aa92170004b10072d275cb50c20140d009, 0xa0b80e10801e1c2c05bf052070000194860700000300a0683109d00d672cc80905c2000c25a0300012b8100815400c0000060140d06213a01accd9c05c5a9081611000604781600e1b08400f0e1602df8290240005fb18, 0xb380b80c01600e1b00e0292106181d9d97c203edfd8035103c205d903e0a40001979210000062007666ce07511f03ec7dbf05200001ceb0c42ac4ed99b380141701c65823c37d8f1176fc190292116000781c0013aeccd9c, 0xde589f0c0f6587805bb6e05407000003b33672d501e6b618d1917bbca41da79330240000180500d672cc8090340b83109d0240a6d501e0ce070038104ae200058630cc968bdd5063802c000120060140d06215627403599, 0x63401c0856024a070558ce0249916d8340b415607b955ec2dd9637a7706bd9b0530484ce70ce40ae9a642c892700900000319c04accd9c9e241e4ec7c07e071adb2c0924cc2e9af05242885ca00380000cb6d052000018ce, 0x5c02e95850634a7286213a5801c2dc6002033ab01250240701203f0971f23601436c1ed960497204e0b548056af8e54286441311179b97b802c000190280500000300a06817006b396640480b0a14ad4e50c42616e96460, 0x7f5d802800006014030050000680300b01a08c4e8ab0256a80f2e75b61bcb09081160c8030000167628652b0060140d00d1562743002300c0b80c01600e1b08400f5b76001f81f1982155981200000c02806b396640481a, 0xc0280b1a34bc16576034000018050174bc0b0101a20b028c4208e05066a78364060000198bc0500000300a02e978161a20f22da570240000cc410160000cc4600c00001805a5e31468816a574e0252579100f06305a, 0x294ba580cf059208190240000641903200112648a460640000c8d90580000cad60480004652f1a28fc0e00000601405d2f1a32d6cc8160202306980603495c92c515b62aeb69275ce246d532c35066d9988eaa481a0881a, 0x174bc68cb500c81c0b1258b710c0d037119664048101a6b741235b20a0804735d40d6900ebdd0ed76cb601d00000c0280b1a20dc4652f96b6640481624ab75cc45b8a2040698066580b4488243501484703340d0441e8cd, 0x8a206acc8371a60190381dbca448938246580f4d41957ba431d5206aa4cd81d83896015a418402d32fe1ba1c03a0000ccd40800000cb8707a0000d00300a02c688371194be5ad99012058080d36b62ddae82004800001805, 0x92074000b07d61240000300a02e978d196b6641b88c1a64f6d23dd080000018050174bc68cb5b320dc460d300ccb01c03d350655eea1c876f70ccd9d0700000c9e1070000018050163444652f02c495cc4b55920722dc43, 0x480f56d0200444f519040bb64dedfc899054e525832012000028d300c2aec003d0801bc1204400000ad783800000c0280ba5e058928d18b710c0d4b5b322306980603807455d8008920cb484197e0e0200240df6e8b0876, 0x900a4d4a8b9926048000192c002400003b220140000300a0180581207e026a8865006000018050174bc0b0184ae02404800006014058d1a5f16e2181a06e2325ad99012058080d300c4940edaa0702deb287608881c82b5b, 0xec0f4121a808f4dc9721a8e0668d6bf30640000cad10480000cad70440014053c4fe8fc0e8000060142800b00d16e21cb524a042ae55113a7dc5f0095834f01b5c058b69cc1ba7030ad6dfcaa0340000c8120300000b2b5, 0xa002c0345b8871465a80f020062402b5952a5255493200b68201ac0385501bd9cb3211024d801dd0840c000032aec248000325ac22000032304200000060142800b00d16e28cb524a03e9e01d0136a8438880442aec0565, 0x17602000019a681100000276e100000058a24940781a06406018c3ab9e1a62d9cc0a002c03010b00071d45aa2a8b36049c507a0000180500c49407d801560409eda481262c44022aca8683b47007a668d6bf303800001805, 0xbc6d8c0c0005825edb181a0000145382b750024bd818000065df8090000140192501e1425ac5188716c0300b0340c8e60180629b034dcf0594ce1d03d0122301b2aa142272e003bb7f226410080a82d54506a0801202254e, 0x1c0000280301e040058d13c6060071240580243a2c12c25eeb2ba707169d04b950540d98f80e000066ef82c00001407daa65803af181abc86a1af89132a3f48911b7b081807000032fbc0d00000a03c0c01a0136a996030, 0x72b69c1e8000060140852b18b4310982e126762964604c8060c602a6581d0cd5650620e0bf98828aec2051e00640000c99e0620000cc6e0540000c918030000028030214ac070c5a1884c171d8a59180c632c0e87aab2888, 0x6402c07d8002012044022acb6b43b11e0480880000500678c07d801560f40a0400889e49ec09091786380480000145599a45885ec440f23674424000032f1022000032b502000000a78c0791e4aa6aef286b40c0ec65c08, 0xa49407810a560880500c01a018340c505d4b23018c0e95941c1ab2d40ed0e43880ec4acbdd173c42885ca00140000292501e040070abb000c805822b54cb01e8480926a011000032fd02480003247c240000060149280e, 0x350108489127b01241d80d00000c0280824a02a3e4f10e421c875babc803005d2f4ff4c09101423c2723600a0000651880c0000140192501e0400400a0971f0689e39e21c843dabb75792f1da80560c0f936332002000003, 0x7a12dcdb9927a1ac222efb016c0048013045cc258002664667304b000016f29120880f4000050160180784835008819049224088000197160c80000501e4b9505375540ee04b7c2240880000300a01807872b75790240bd, 0x7804b95053703801800019bc012c000050a002e985c0b4ea02978068871440781086659006c56044cb1d3ac5b7e12c972a0a6eaa81dc09b00024f51835b4ad64102200001401964b4ee9c05d30a5e018078144f477d0bc0a, 0xa17843cf10e57900b00f21d6e80600b0914be981a801a022d3dc001478d2a9ab13d794359906c6030000192a4028000199f40200000300a49407808014142288060174c2e05a70456a8438888f915ab28f10ec0b025824, 0x62088ad00c000064ce0220000656400c00000c02d2b00c0582f0720183b09301c0454bc62a80098144678528da270030000331ac290000331302880002d4bd4000a0811b04e04c0000b8058076340880001946807000003, 0xc028064ae05940530a5e270958838da178438730c41440600f21c120069a8b4e130891437b01ac1da140a60000c84c0980018783bb221cea03038f659678887b75791be2eb3501548f84c00000c028ec0183e91c4e1, 0x60140325702ca029852f1381cc3105e10f7929412b8db1882987d0a83b02b4e14ee8e626a6b0b41fc298000060144399f3d177856056000014018064ae05940530a5e1cc3105e10f790875ba5d608c2d1f289a7991c854, 0x1567dc0a80000a00c0325702d4c2978730c417843de40a64980790eb74bac1c8420aa0ec24054350448c58530000647305400000c028064ae1781c81621c03c438730c4c7c2a83b09012cd43d80720000180f0737941c800, 0x10f790893d40aa0ed3a1642cae09999a80ae0000c9d00a80000180500c95c2f08702c1ce97d300a60500a8ec24c4ad1b5e1048834ffbbc0a60000180500c95c290730c417843de402c03c875ba010055759a804812014834, 0xa0192b8160e61780386c1460700582e10e188b285a068154dc3363501680000300a15c030734ae1780b0070d828c2a5a70380b831087bc86e99983b350f602d00000a00c030734ae1780b0070d828c2a5a703802c17062, 0x1d84980520e97e0440b85400e16aa3295b2479140b75014000011c80b4000030624ae17a9405305c02c2ba360fa14c0000300a01839a570bc0580386c146152d381c0160b831087bc815c2d2740aac7c9eda47b015c00003, 0x20000180500c95c0b0730c417a9405301415e99530a5e21ef201724c43add0395d605c00016a5e17a9446225620c2b4e102efe67dcd24e29c26f8170012fd4628b98805c0000300a17843a3601e2ba68cd06393da668ad, 0xa00c39087bc20901620b18a7fe95bbca800580300000a00c030624ae1cc0b05ea5021c2980a0af4be9800115a054765e1048834ffbbc002000028030a60192b8730c417a9400a0ae78c0b52fa6405c7682b06043800b63, 0x2880c2d383958abad3f9e36be080e8ae32db6dc299e76ea080002bd1aa14c00003b4e1141b48372e2d872b520720000c882060000d004db4e05c00005a56316c00a7b607a804ac12c25ec12a373a20540000504812c05000, 0xb4eef1b584d06d5481c82d4452247f0170000159601bb55792ef2160850cc1b01700000c028010281640d8060bc042a052b0811f06280a0e95941c0150884f4bd99181205c102167840540000500206e958c501227492059, 0x35066d0301a3702ac12b6307478d08915aa9109bf53c02e00002d2b18a05596001028164a201bb016c1b581a0be6a19c83235a3b237c7054c08000005006cb00ddaabc80502c9440604f45a17bb4817824810a816c23e017, 0x5003b2215ba01a0bd75dbf0467880680000a00c0ab2c00206ed55e40560502c94402e0582f052a60a00762e388443abe25e4e8844288233cc7c80b8000060140081502e0ad965aa028164a201b0215029584018a08024958, 0x86602844074aca054000050060040d8151a34bc0b03c2a9500030170a0220055650e80180008c1a315a198a002e000018050020502c815b5405ed380d0215010b11586710a9e015000016d532cb4f7780081bbc80582f530, 0x233d90e0110014febb8431f40c000544a932be5a82d07c05823aa243f33e2f1374f0744cdb822cb664d4c74a7eec1ae1612f63ba078250000584106d4aee862d817040000f624c02e00002803a814ac6288c1a34bc1b954, 0x2e8314a9f12800469a5cd29929d10dcaa8e91eaa9edacb139d19b037c876a924026e2aeb69d1757081180110015101f446a9314e57ca99020b40b2953e25029a5cd44359412c5f2ac165494e48bd32e9b9370611e634d28, 0x2d20408ba1094044004a907c08229a9395f2040b01118e9801824c04a674a60110000fa235498a72a640a952814d2e68258be559494cb04a00149c8c7fb51aa9d5ea9d12648a470600001f44695208229a93a932be40816, 0x5009ea7030682080a8bb757d1e6b68e070e048004ebab8651018300011264ba4e04e0001f2814660480b2b5901108f245317289647493a7e94d272754416ae4bcbb834816a702004f595a09b004a0028e2b43300800003e, 0x19209c002b213011812800746bb2acd566532e0c2020000a56a35530255781981200112648a4702400016816022a05c7a33a56094091b4a1c2e28848ba220440003e50204a61c4602d10892ab5900792474934a69d51041a, 0x2c354645cb588b20c5b07c14cb9de604f156e8d20552329725110200400001f44690711549a819032d6a481618eb681314ca88540b0a22024ff645d3491972419940b9b72810025aaaf325fcbb15770813d56024001a9369, 0x6a566464b7e32957ca839c04e0024187caac9025f994aaabc1d182600111855825ada094003cc77e8c012800b9b11a5ac4590605aa89610660817604f04b5d9e65910e82ada922ab3221e3d23aa7e39ec024478808000033, 0xac40440003e02c01227c4163495c25442902a040200007c05808c8388aa4d40c81008e842500400004641c45526a065ad4905a0f80b44602405d061f1008a54a03fd917736e5221aca0801282604e276ae58648068c02000, 0xb00126d21a83366e1b181200000c02d40a56314200100284ac2c81b07a02839074aca0e0022164fe78d3cc554131c0c8a3b0228b0a28110002c9e381100000d51540a56316219158854f1404b0008a1d060c702201000019, 0x2166a004054405408daa01c45402442bcb4f14001d96052002000006014008060220ad965aa0284ac0a859a801015152b18a0400da7f3c71092e96db6e4118bc932aa04903158b00068071a837a3b23780e00001420237, 0xbc1485680ea5f4c14027a0e421ca1dad8857912f0514d4842408081d97841220b3fe7a4fcda704687971da6174799088040000140185e10e1c80081b010044d40ab052020000193b8044000191200380000300a0500312b, 0x42d1541523b35a08804000006014020010360582f52fa60a00390875b310a2805105e6195025e1331853380601a3b0260482246a1ec0060000141604b470f621a5a47865147bce200c0000280300206c0a05900c4ac02016, 0xa80040d0c7ca563140d8598a04341553c5009fc3a4b58a35948b038b010cc04a3b2fe0c40680000a01808004002cb0044505009fc068080000652200d00000c02b2cb55502958c502006cc32a05426588edad3571440d1a4, 0x5c02d6c810a814ac0350c4274b22f9d82f8a84440088d95943a0060000659d0080000642700600000c0280103601003010a814ac628083431f006aa05436b62891d21a0a90b4550e88eeb28310705fccb00900800001805, 0xbc80b805ad95024e0c32a0026021ec5a43500241a055370bbc040000060140080602c178390070d828c0e01b10f7901700b5b24e13a3332ca0240011201158c2a9644e8020000085c644c04000a5d4a88a2e301000002803, 0xc0582f0072701c84386cbc828c0e0082ac20c068584e86e8049642ca0ecd43e3008000018050020100301605c02d6c8088be9f4039569cc178360a30e4cf07d95901a00001805002010030160bc1c80386c1460700d887, 0x3801872020000074f101e0000080331e038000010060100400946c03d8e20f41c0340000103c0240000103e0200000107e010000010360111b0ae9a319266b1ea513da5f841505310008000060140081b0080b805ad9, 0x2c048760b421d6e80982e00e1b1758450c2050011e43c42503000200000859802000009f10140016a297aeb0260000481001e044068050020100401606a07017054b4e2893a1ba09a086972080240000800f012016f2011, 0x60040200f0200380100b00c83c051a400e1449580c106008000192e001c0000401003c028100120440100bb50e82dd5e35d60180000e00600aa052b18b430170064b649630018004000080040120200281101c00c0780d, 0x800005809008022d40030000080780d3500080000100c040078050900080000d00c040010050060380080b01e0100400941e028061a400f1344346d41d610008000337680600000c02c05800004024040046400180000d, 0x412400800002008028062c60100000101a44800800006018010011480040000601a0140780300e0440204200600006806004040048050060100380a096f609e86b076bbc030000160400280974001c0000101204002de3, 0x400200c1d80100000408005]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7
private def subTree_s : CTree := (.leaf 11 11 2047 63 3930 83 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
