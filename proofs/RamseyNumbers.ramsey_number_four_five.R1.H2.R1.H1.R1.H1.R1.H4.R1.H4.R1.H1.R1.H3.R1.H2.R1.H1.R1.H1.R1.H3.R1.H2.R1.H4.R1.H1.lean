import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[0,3,5,1,6,2,4],[0,3,6,1,5,4,2]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true), (141, true), (136, false), (134, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x7a14b0006e04b0005e04b0003e04b, 0x640630004c0630002c0630001c063, 0x1005318b000680630005806300038063, 0x1802718b1005918b1006518b1002d18b, 0x1c01b18b1c02718b1c01718b1806518b, 0xc05928b0c02d28b0c01728b1c02d18b, 0x1c01728b1404b28b1401b28b1400f28b, 0x1002d38b1c02b28b1c01b28b1c02728b, 0x1802d38b1805338b1800f38b1006938b, 0x1405348b1400f48b1807138b1805938b, 0x3d47101405948b1403548b1402d48b, 0x594710005547100051471000494710, 0x4d67100049671000416710005d4710, 0x498710005967100055671000516710, 0x4da710005987100055871000518710, 0x49e7100059c7100055c7100049c710, 0x4e0710004a07100051e710004de710, 0x5a4710005a07100056071000520710, 0x568710005e671000526710005e4710, 0x51481000494810003d4810005aa710, 0x396810005d48100059481000554810, 0x516810004d68100049681000416810, 0x418810003d88100059681000556810, 0x598810005588100051881000498810, 0x49e8100049c810004da8100049a810, 0x5de8100055e8100051e810004de810, 0x5e4810005a481000520810004a0810, 0x5aa81000568810005e681000526810, 0x5549100051491000494910003d4910, 0x49691000416910005d491000594910, 0x5969100055691000516910004d6910, 0x5589100051891000498910005d6910, 0x59c9100049c910005da91000598910, 0x4a09100051e910004de9100049e910, 0x5e4910005a4910005a091000520910, 0x5aa91000568910005e691000526910, 0x59aa100055aa100051aa100049aa10, 0x55ea100051ea100049ea10005daa10, 0x5e4a10005a4a10005dea100059ea10, 0x4dcb100049cb10005aaa1000568a10, 0x4a0b100059cb100055cb100051cb10, 0x5a0b1000560b1000520b10004e0b10, 0x5e6b1000526b10005e4b10005a4b10, 0x4dec100049ec10005aab1000568b10, 0x5dec100059ec100055ec100051ec10, 0x560c1000520c10004e0c10004a0c10, 0x526c10005e4c10005a4c10005e0c10, 0x49cd10005aac1000568c10005e6c10, 0x59cd100055cd100051cd10004dcd10, 0x5a0d1000520d10004e0d10004a0d10, 0x5e6d1000526d10005e4d10005a4d10, 0x4dee100049ee10005aad1000568d10, 0x5e4e10005a4e10005dee100051ee10, 0x5aae1000568e10005e6e1000526e10, 0x5e6f1000526f10005e4f10005a4f10, 0x527010005e5010005a501000568f10, 0x569310005ed21000569010005e7010, 0x418618003d86180045661800454618, 0x55861800518618004d861800458618, 0x49a6180045a618005d861800598618, 0x5da6180059a6180055a618004da618, 0x55c618004dc6180049c6180045c618, 0x59e6180045e618005dc6180059c618, 0x5e4618005a461800460618005de618, 0x568618005e66180056661800526618, 0x45681800454818005ec618005aa618, 0x4d88180049881800458818003d8818, 0x5d8818005988180055881800518818, 0x45c818004da8180049a8180045a818, 0x51e8180045e8180059c8180049c818, 0x526818005e4818005a481800460818, 0x5aa81800568818005e681800566818, 0x3d89180045691800454918005ec818, 0x518918004d89180049891800458918, 0x39a918005d89180059891800558918, 0x45c918004da9180049a9180045a918, 0x5de9180051e9180049e9180045e918, 0x526918005e4918005a491800460918, 0x5aa91800568918005e691800566918, 0x59ea180045ea180045aa18005ec918, 0x49cb180045cb18005eca18005dea18, 0x49ec180045ec1800460b180051cb18, 0x520c18004a0c1800460c180051ec18, 0x526c18005e4c18005a4c18005a0c18, 0x45cd18005aac1800568c18005e6c18, 0x568d1800560d1800460d180049cd18, 0x55ee18004dee180045ee18005aad18, 0x566e1800526e18005e4e180059ee18, 0x568f18005e6f1800526f18005e6e18, 0x45452000569318005ed218005aaf18, 0x4d8520004985200045852000456520, 0x45a520005985200055852000518520, 0x55c5200049c5200045c5200055a520, 0x55e5200051e5200049e5200045e520, 0x526520005e4520005a452000460520, 0x5aa52000568520005e652000566520, 0x498720004587200045672000454720, 0x45a7200055872000518720004d8720, 0x45e7200049c7200045c7200049a720, 0x5a4720004607200051e7200049e720, 0x5e67200056672000526720005e4720, 0x45692000454920005aa72000568720, 0x4d89200049892000458920003d8920, 0x49a9200045a9200055892000518920, 0x45e9200051c9200049c9200045c920, 0x5a4920004609200051e9200049e920, 0x5e69200056692000526920005e4920, 0x49aa200045aa20005aa92000568920, 0x568a200045ea20005daa200051aa20, 0x4a0b2000460b200049cb200045cb20, 0x566b2000526b20005e4b2000520b20, 0x49ec200045ec2000568b20005e6b20, 0x560c20004e0c20004a0c2000460c20, 0x566c2000526c20005e4c20005a4c20, 0x49cd200045cd2000568c20005e6c20, 0x568d20005e4d20005a4d2000460d20, 0x55ee20004dee200049ee200045ee20, 0x5a4f2000566e20005e4e20005a4e20, 0x5ed220005aaf2000568f20005e4f20, 0x458628004566280045462800569320, 0x5d862800598628004d862800498628, 0x59a6280051a6280045a6280039a628, 0x45e6280055c6280049c6280045c628, 0x5a462800520628004606280051e628, 0x5e66280056662800526628005e4628, 0x454828005ec628005aa62800568628, 0x49882800458828003d882800456828, 0x5988280055882800518828004d8828, 0x45c8280049a8280045a828005d8828, 0x5a4828004608280045e8280049c828, 0x5e68280056682800526828005e4828, 0x45aa28005ec828005aa82800568828, 0x45ea28005daa280059aa280051aa28, 0x568a28005e4a280059ea280051ea28, 0x55cb280051cb280049cb280045cb28, 0x526b28005a0b28004a0b2800460b28, 0x49ec280045ec28005aab2800566b28, 0x4a0c2800460c280051ec28004dec28, 0x5e4c28005a4c2800520c28004e0c28, 0x5aac2800568c28005e6c2800526c28, 0x460d280051cd280049cd280045cd28, 0x526d28005e4d28005a4d28004e0d28, 0x49ee280045ee28005aad2800568d28, 0x5e4f28005e4e28005a4e280059ee28, 0x5aaf2800568f2800566f2800526f28, 0x45473000569328005ed22800567028, 0x49873000458730003d873000456730, 0x5987300055873000518730004d8730, 0x49a7300045a7300039a730005d8730, 0x45e7300051c7300045c730005da730, 0x460730005de7300051e7300049e730, 0x56673000526730005e4730005a4730, 0x5ec730005aa73000568730005e6730, 0x45ea30005daa300051aa300045aa30, 0x5eca3000568a30005dea300051ea30, 0x51cb30004dcb300049cb300045cb30, 0x5a4b30004a0b3000460b300055cb30, 0x5aab30005e6b3000566b3000526b30, 0x51ec30004dec300049ec300045ec30, 0x520c30004e0c30004a0c3000460c30, 0x5e4c30005a4c30005a0c3000560c30, 0x5aac3000568c30005e6c3000526c30, 0x460d300051cd300049cd300045cd30, 0x5e4d3000560d30004e0d30004a0d30, 0x51ee30004dee300049ee300045ee30, 0x566e30005a4e30005dee300059ee30, 0x566f3000526f30005a4f30005aae30, 0x5ecf30005aaf3000568f30005e6f30, 0x45aa3800569330005ed23000567030, 0x51ea380045ea380051aa380049aa38, 0x5aaa3800568a38005dea380059ea38, 0x4dcb380049cb380045cb38005eca38, 0x526b38005a4b3800460b380055cb38, 0x5aab3800568b38005e6b3800566b38, 0x51ec38004dec380049ec380045ec38, 0x520c38004e0c38004a0c3800460c38, 0x5e4c38005a4c38005a0c3800560c38, 0x5aac3800568c38005e6c3800526c38, 0x4a0d3800460d380049cd380045cd38, 0x4dee380049ee380045ee38005ecd38, 0x5e6e3800566e380055ee380051ee38, 0x566f3800526f38005e4f38005a4f38, 0x5ed238005aaf3800568f38005e6f38, 0x51aa400049aa400045aa4000569338, 0x51ea400049ea400045ea40005daa40, 0x5e4a40005a4a40005dea400059ea40, 0x55cb400045cb40005eca4000568a40, 0x526b40005e4b40005a4b4000460b40, 0x5aab4000568b40005e6b4000566b40, 0x4dec400049ec400045ec40005ecb40, 0x4a0c4000460c40005dec400051ec40, 0x5a4c40005e0c4000520c40004e0c40, 0x568c40005e6c4000526c40005e4c40, 0x460d400049cd400045cd40005aac40, 0x59ee40004dee400045ee40005e4d40, 0x568f4000526f40005e4f40005a4f40, 0x5e7040005e5040005a5040005aaf40, 0x45aa4800569340005ed240005ab040, 0x59ea480051ea480045ea480051aa48, 0x5eca48005aaa4800568a48005dea48, 0x51cb48004dcb480049cb480045cb48, 0x526b48005a4b4800460b480055cb48, 0x45ec4800568b48005e6b4800566b48, 0x55ec480051ec48004dec480049ec48, 0x4e0c48004a0c4800460c480059ec48, 0x5a4c48005a0c4800560c4800520c48, 0x568c48005e6c4800526c48005e4c48, 0x460d480049cd480045cd48005aac48, 0x59ee480051ee480045ee48004e0d48, 0x5e4f48005a4f4800568e48005dee48, 0x568f48005e6f4800566f4800526f48, 0x5e4d50005a4d5000569348005aaf48, 0x5a4f50005ecd50005aad5000568d50, 0x5ecf50005aaf5000568f50005e4f50, 0x526e58005e4e58005a4e58005ed250, 0x5aae5800568e58005e6e5800566e58, 0x527058005e5058005a5058005ece58, 0x5ab05800569058005e705800567058, 0x5a4f6000569358005ed258005ed058, 0x5e6f6000566f6000526f60005e4f60, 0x5a5060005ecf60005aaf6000568f60, 0x5e70600056706000527060005e5060, 0x569360005ed260005ab06000569060, 0x566e6800526e68005e4e68005a4e68, 0x5a5068005aae6800568e68005e6e68, 0x569068005e706800527068005e5068, 0x569368005ed268005ed068005ab068, 0x566f7000526f70005e4f70005a4f70, 0x5ed270005aaf7000568f70005e6f70, 0x5ed28000569378005ed27800569370, 0xb1062010a9062010990620100569380, 0xb1462010a946201099462010b906201, 0xb1882010a988201099882010b946201, 0xaca22010a4a220109ca22010b988201, 0xbd622010bd222010b5222010b4e2201, 0xbd483010bd083010b5083010b4c8301, 0xa9ca3010a1ca301099ca301091ca301, 0xa48a30109c8a3010b9ca3010b1ca301, 0x9c8e3010bd0a3010b50a3010ac8a301, 0xb50e3010b4ce3010ac8e3010a48e301, 0xa20c40109a0c4010bd4e3010bd0e301, 0xb50c4010ba0c4010b20c4010aa0c401, 0xbd104010b5104010b4d04010bd0c401, 0xa24e50109a4e5010924e5010bd50401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb50e5010b4ce5010ac8e5010a48e501, 0xa49250109c925010bd4e5010bd0e501, 0xbd125010b5125010b4d25010ac92501, 0xa25060109a50601092506010bd52501, 0x9c906010ba506010b2506010aa50601, 0xb5106010b4d06010ac906010a490601, 0xa49260109c926010bd506010bd10601, 0xbd126010b5126010b4d26010ac92601, 0xa25070109a50701092507010bd52601, 0x9c907010ba507010b2507010aa50701, 0xb5107010b4d07010ac907010a490701, 0xa49270109c927010bd507010bd10701, 0xbd127010b5127010b4d27010ac92701, 0xac928010a49280109c928010bd52701, 0xbd528010bd128010b5128010b4d2801, 0x8288311072883110628831105a88311, 0x7b483110730831107ac8311062c8311, 0x728a3110628a31105a8a311083c8311, 0x7aca31106aca311062ca3110828a311, 0x838a31107b4a3110730a31106b0a311, 0x9b143110731431109ad4311083ca311, 0x6b1631109c143110ab943110ab14311, 0xbbd63110abd631109bd631107b56311, 0xb41c3110ac1c3110bb983110b398311, 0x628c41105a8c4110ac1e31109c1e311, 0x6acc411062cc4110828c4110728c411, 0x730c41106b0c4110b2cc41107acc411, 0x62d4411083cc4110838c41107b4c411, 0x9c144110839441109b1441107314411, 0xbb164110b3164110ab1641106b16411, 0xbb584110bb564110b35641107b56411, 0xb41c4110ac1c4110abda4110b398411, 0x9b1451107314511062d451109c1e411, 0xb3165110ab1651106b1651108394511, 0xab585110bbd651107b565110bb16511, 0xabda5110bb985110b3985110ab98511, 0x62d46110ac1e5110b41c5110ac1c511, 0x839461109b146110731461109ad4611, 0xbb166110b3166110ab1661106b16611, 0xb3986110bb586110ab5861109bd6611, 0x9c1e6110b41c6110ac1c6110bb98611, 0xaad441909ad4419062d44190ac1e611, 0x9b14419073144190bad44190b2d4419, 0xab944190a394419083944190ab14419, 0xb4144190ac144190a41441909c14419, 0x9bd641907b5641906b164190bc14419, 0xbbd64190b3d64190abd64190a3d6419, 0x5a8e5190bc1e4190b41e4190ab58419, 0x62ce5190828e5190728e5190628e519, 0x730e51906b0e51907ace51906ace519, 0x62d4519083ce5190838e51907b4e519, 0xbad45190b2d451909ad4519092d4519, 0x839451909b145190931451907314519, 0xab945190a39451909b9451909394519, 0x6b165190a49451909c1451909414519, 0xabd651909bd6519093d651907b56519, 0xac1e5190a41e51909c1e5190941e519, 0x731471909ad4719092d4719062d4719, 0x83947190ab1471909b1471909314719, 0x6b167190941471909b9471909394719, 0x9bd67190a35671907b567190bb16719, 0xb3987190bbd67190abd67190a3d6719, 0x9c1e7190ac1c7190a41c7190bb98719, 0x629062105a906210bc1e7190ac1e719, 0x6ad0621062d06210829062107290621, 0x7b506210731062106b1062107ad0621, 0x9ad4621062d4621083d062108390621, 0x9b14621073146210bad46210b2d4621, 0xa39462109b94621083946210ab14621, 0xbc146210b4146210b3946210ab94621, 0xbbd66210b35662107b5662106b16621, 0x9ad4821062d48210bc1e6210b41e621, 0xab1482109b14821073148210bad4821, 0xb41482109c148210ab9482108394821, 0x7b568210bb168210b31682106b16821, 0xa3988210bbd68210b3d682109bd6821, 0xac1c8210a41c8210b3da8210bb98821, 0xa41e82109c1e8210bd1c8210b41c821, 0x5a927290bc1e8210b41e8210ac1e821, 0x9a92729082927290729272906292729, 0x6b1272907ad272906ad2729062d2729, 0x935272907b527290931272907312729, 0x7314729062d4729083d272908392729, 0x9414729083947290ab1472909314729, 0x7b567290b3167290a31672906b16729, 0xbb987290b3987290abd672909bd6729, 0x92d4929062d49290941e7290ac1c729, 0x9314929073149290bad492909ad4929, 0x9394929083949290ab1492909b14929, 0xb41492909c149290a39492909b94929, 0x7b569290bb169290a31692906b16929, 0xabd69290a3d692909bd69290a356929, 0xa3da9290bb989290ab989290bbd6929, 0xbc1e92909c1e9290941e9290b41c929, 0x72928310629283105a928310a49e929, 0x7ad283106ad2831062d283108292831, 0x839283107b528310731283106b12831, 0x931483107314831062d4831083d2831, 0x9c94831083948310ab1483109b14831, 0x7b568310a31683106b168310ac94831, 0x93da8310a4988310ab5883109bd6831, 0xbad493109ad4931092d4931062d4931, 0xab1493109b149310931493107314931, 0xa39493109b949310939493108394931, 0x9c14931094149310b3949310ab94931, 0xb31693106b169310bc149310b414931, 0x9b569310935693107b569310bb16931, 0xa3d6931093d69310b3569310a356931, 0xbb989310b3989310bb589310bbd6931, 0xb3da9310a3da93109bda931093da931, 0x9c1e9310941e9310b41c9310a41c931, 0xa4a09310bc1e9310ac1e9310a41e931, 0x8292839072928390629283905a92839, 0x7ad283906ad2839062d283909292839, 0x839283907b528390731283906b12839, 0x9ad4839092d4839062d4839083d2839, 0xab1483909b148390931483907314839, 0xab948390a3948390939483908394839, 0xa49483909c9483909c1483909414839, 0x7b568390bb168390b31683906b16839, 0xa3d683909bd683909b5683909356839, 0xbb988390b3988390bb588390bbd6839, 0xb51a8390b3da8390abda8390b518839, 0x9c1e8390941e8390ac1c8390a41c839, 0xbc1e8390b41e8390ac1e8390a41e839, 0x9b1493907314939062d49390a4a0839, 0xb41493909c1493909b9493908394939, 0xb31693906b1693909c949390bc14939, 0xabd69390a3569390935693907b56939, 0xb5169390ac969390bbd69390b3d6939, 0xb3989390ab989390b3589390ab58939, 0xa41e9390bc1c9390ac989390bb98939, 0x9b14941062d49410bc1e9390b41e939, 0x6b169410ab94941083949410ab14941, 0xa35694107b569410bb169410b316941, 0xb5169410abd69410a3d694109bd6941, 0xb3da9410bb989410b3989410ab58941, 0xb41c9410ac1c9410a49a94109c9a941, 0xa4a09410bc1e9410b41e9410ac1e941, 0x61082000590820004908200041082, 0x5c082000540820004c08200069082, 0x521020004a1020004210200064882, 0x4c1020006a102000621020005a102, 0x65102000649020005c10200054102, 0x532020004b202000432020006d902, 0x4c2020006b202000632020005b202, 0x6520200064a020005c20200054202, 0x5c302000543020004c3020006da02, 0x6db020006d3020006530200064b02, 0x6990a0006190a0005990a0004190a, 0x4298a0006d10a0006510a0005410a, 0x6298a0005a98a0005298a0004a98a, 0x6498a0005c18a0005418a0006a98a, 0x5c28a0005428a0004c28a0006d18a, 0x4b9920006da8a0006d28a0006528a, 0x4c1920006b992000639920005b992, 0x5c2120006d992000649920005c192, 0x4c3920006da120006d21200065212, 0x6539200064b920005c39200054392, 0x5ba9a0004ba9a0006db920006d392, 0x5429a0004c29a0006ba9a00063a9a, 0x6da9a0006d29a00064a9a0005c29a, 0x64b9a0005c39a0005439a0004c39a, 0x543220006db9a0006d39a0006539a, 0x6db220006d322000653220005c322, 0x64ba20005c3a2000543a20004c3a2, 0x5bb2a0006dba20006d3a2000653a2, 0x5432a0004c32a0006bb2a00063b2a, 0x6d32a0006532a00064b2a0005c32a, 0x5c3aa000543aa0004c3aa0006db2a, 0x6dbaa0006d3aa000653aa00064baa, 0x64bb20005c3b2000543b20004c3b2, 0x40006dbb20006d3b2000653b2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xd4000000c4000000b40000009c, 0x101400000ffc000000f4000000ec, 0x1044000010340000102c00001024, 0x10640000105c000010540000104c, 0x108c000010840000107c00001074, 0x10bc000010ac000010a400001094, 0x111c00001114000010e4000010d4, 0x113c000011340000112c00001124, 0x12240000121c000012140000114c, 0x12440000123c000012340000122c, 0x126c000012640000125c0000124c, 0x133c000013340000132400001274, 0x138c0000137c0000135c00001344, 0xee0000015d000013b4000013a4, 0x1d5000003fd0000023d0000031d, 0x435000004460000046d]
private def sub_c_0_0 : List Nat := [0xd17a28006c7d11a2745689001b1f44689d1200363e88d1000368ed4daa003643a61c6eb0268480d61c1ff6d4001b45d4070da6003693a7da0ea0003a61c6e9c006c874ce9dd40e474c003643acda4003686d1001b21d4ed0, 0xdb20034668ddada38856d7941b60006cad167ef6b800d8fa2c8510a001b2b45ecd3f3b58006c7d17b348468e001b1f45ecf20fa34006cad17b3cfc68c001a2764e8ed160036568ad13a3744800d95a2b44e8cd1200365689, 0xd147a4f4800d11b2f67997dc0003446cb343b7c006cbd9ac876f0002284c07ad56dba00363e8a1ea3d4006c7d964c098000d8fa2c8a114001b1f6592524a0036d6db941b70006cad147836d800d8fa2874eda001a2f66aeb, 0xd9260f74000d11b28b56e7001a20e09c1001a334694629528373000d8e528a5000d8fb34a3146001a3346edadb728372800dc5b8e4b6e4001b2b456cf3bdb8c0068ad93b3d246e2001a2b66a6ddc2003456c94ac958006ca, 0xd93b3f456c74903964a6ee001b2766aaedda000a19141ea4c372d56dd800363ecd28650c0018adbfbab75800a33679026ea001b2b45a04408003446c9314628006cad93b3f65e882d0604cbd11dd2003446cb33466800688, 0xa9fbd0006c7d97b3c916f3001b1f456cf1cbbc8006e8dce66b74ef0905bc4006e8dce66b748fe28c5288cee694135b71ef0001b1f4591923200363e8a1fc3f8006e7dd066b75ee92864507a930dd967a6aeeddc7bbb77800, 0xd9a77f7d000d15b2766a49df2003446cbd9a6637c000d8fb2f66923dee003456c949692c006e2deb352a799adec003446c9d9e6077a800d149f53e800d93a2367e8bd945a8c1d96a227e0c1800d15a2f67ecbd8e39483922, 0xaadc04004df9c7b8780000383bbf7f800dcfba0cd6e9dd7bbf78ef2d1bbcf7a1834fbbf66b6fedde00345ecd5dbbf8006e2dedb6b6da4bdf753b7cefcdf52637e800d8fa2b668e6df80037bef89a7be77d498df60036568a, 0xcfc0033de7e72d9ec00686015a5c00685d33a18006cfd9ba174c685001b3f66e97d0a00343682d0400341685731a08006e5d19a36506e624a42b6eeffe026dcdac82e04003446cd36a6d400688d9a6dcdb8009bfc0370edf, 0x6e5c17830006a8d5f09705000dd9b8f03c05b01ab603c17abc006ced57837826adc17abf058006bbab382000c0fac9b5b5cc07875abb8dc41b00006b2d7f81f60607001b3b01602001b3b05f03001a0742398d300033fe7b, 0x6dd92f016106bb8a9c0646c8c001c4b74c8d9180036d6e184383000d9d84308000d9d85f0b800cf59f5cb67c0019fb3e67a72f9e800682cfda61cce70d06e5dcc67dd5fc1b0cb566afacb08e146d99c0003927279270d36c, 0x3bf250ef800d11b2b67968c9c0034668ddb7b6a0de4d0019332764d6f99300065ecbf975c666200197b3165e0019873138bcc40034f646ce00032367ac8c0033f682ce19cb43e7c72ce6738e17d02e3dc8e1b6abc1b25379, 0xdc193b6ded7dcf9c4fce7244fc1a89c9726bc1c006c7d964d49a800d93b3559706001b2913a27001a2364ecd304608006cdd97b1e4a5102479c80068bd9bb2b441f92d335cfc800c9dbd4efe71001b2763ecdd15b29248e6, 0xe1a0036b90a837c300068cd1b06f73f07825c2c006dbdafb9f706f5c9d9c4fce7230535f83e97e11c2776ed93d3c2a4b7070003d4984dbaac66b850009af36f6cf09001b837ae4e3145cb6fd12e10003446ca2e45c8006f5, 0x44f44f8325cb455477f70e001a2b64a5c4b80028feedb4b48102332001b2d9912300039b46ef29a9b6b6da4b4fa4224c4d6305bfa69922001be77e6fa930420006cdd15a2f67ecbd8e48c840e61ca41c9154e1cc00343009, 0x98120b7af12000608dac94e21c440014628720b88000dc7a326a70f001b6b6da4b4fb25771e8c9adbfa79da2305c38006efde5a3779922c9dbd78724b57bbd091d13b3081c91000d95a2d03a07001b255eabd00165891b32, 0xaa96712c716001a2b64a584b000365ecf634c680068bd9eb8971000dc5c3723227295c4f8a18fe2a003446c931e63c006e2de5b8e4bf1400048b77f0ee1e77f88cd7d1db663d49424a52b76f06e25302ab0f5e260036f930, 0x1b21d33aa75638dd5800e1649726e8dd19c3373f07871b88ef9f9e2bc5cc143b9ae0cb8ce97dd9bb76cc963d25ca6df15001b9d13f18e32003716f2dc725ca314a8f5c600068dd19b88efeeece5a3b7bf16e2e0017131a, 0x5f6003656cd43a87400688d95b34b4969001b2b66a1943200359ea3d6bc6c006b2d67acc00610c02dd852622e3400367622c44001d30a414800346e8cdc477cfce97c8dbb38b982ddb35e4b6d93d25ca6df17000eac530a6, 0xdf4bef8ef1fdbdc8390cf39a7ba3715a2e3a003276e0a6fc84006cbd9ac9b900002d3b5b8f19a9e7bd770595e3e0036b6fab3554925f1e000bec8ceede0d27b8e11426147491d56b3c92f8e8004ac3d4f4c9ee3800345afb, 0x349c7c00688d96690d2000d16bd97b000e3a864b4ed6df5c8b8ff23ddbb8279cd3dcfba3716e3a41c74005e733448e79ef5b31657837230008750c969dadbeb6f720e433ce69ee7dd066b71519b45bb79100043a864b4ed6, 0x34e69c0068a522a44006c72b45680018c4b136792000d11b24c618c0008750c969dadbeb8eed7214bdb916f7dbdc8390cd3dc5bcb71c958f5ba38e8002d3b5b7d71f4d153a69ee0e44003456cf4d09a000169dadbea6cd54, 0xe50003452794f2000b4ed6df5c7571724d19a350ea19dae4297dca52284c0ad727e404d491f1fa667b18d49fb39c1b93800d95a28f61ec001c9a9ba5c63568793800ab095948f259bd564d272600063cd3da0e4a003446cb, 0x2d3b5b7d21de3ba3571727e51bdf6f720e43ca66c9bf3f31eb6d71d001a20df9bf0008778eae2e4fca36f219d19c829bb1ae425a76b6fae489a13c9ec5227e68f1c1dcfba0cd25ca33398c5729001b5b7d71f4f3548fc99a, 0xdb5b6e3d143e21294b972a001c77276f5dc19c739182e5335f6d6db49725794800c9db838eef5ce5c1b76ed9dfd6a79393524730376729000b8b46da0260d0ad0aa74b1302ac8fee4e00364ecf54ea9c006cb684d0800219, 0x1b291da3b001b1ca39470011e8da9818fe3d524000d11b3f64e8a30292271981001c7777922e53c4f716fcd1dbdf8872b36a746a74df5c49e66cf2c001a20e89d1000a9d8d59ca2e81b95800d95a2d0320600060b7ccdf, 0xdfd35891000dfbbcf716dadb692f7d9089a65a4c1498b3466b95f0d36a50e3ff2c001c7777922e53c4d53ee2e55cb36e4d45c49209294a28fbb24d23b9507b903f2de54000ba9ec9bdcb400688d945d4ba800d95a28f71ee, 0xe3bcaa50146287295021e92e537778a5c4fa7b8c0c97e5c00371e8cc9c8526b25c1fc7bb779142b5ca64ff2a000a9d675a9e5200364ace59c0024118a2e527b77800d95b3d0a214001c7777922e53c4f7172ad19c3f9627d, 0x6312c4dee64003976f3d1bbcb979eee63b650254edf1b7b904d3e43cc4000fe4b87bb8e72fe5dbcf46ef2244bd97df1daa1ca76f342e6168491f310014beb4edbe60003456cd4e5cbc006c7d9e4fc9f800244bec856d7, 0xdebb8289f31000628b96dfa3bcb800688d945e4bc800244bef976f2d1bbcc9ff31c9c8526b25c1fc7bb8e49fe66b3b94c9e4084880011426154399800e5c4fc736f3d1bbc8912f65f7c7798f32e5b5464d720247be798731, 0xd43a800069ed41a8b50000e3a488bc98f34e6dce0f2ee63c63806dadb69f79a735e6db723f94324400346ef39a75477f736001cd72768cdc734e6fe8edfdb6aa8c7ade7cd40064edc69f797cdfe6a0036d24b211cd00064e, 0xd340017168dd19c322b169e510477bf1d001ba092f0dc8dbaca51c1904453856a20019338af0b24b93746e8ce190e3711df3f315853717295c6b8de9be1bc4cbc98fe29a7400122d41a1b4de9dd3600342e9bd360035069f, 0x35e00365b40680000c4253a01360c61a4df36739c800d15b2529a53001a236498831000364ecf549ce000686d35a734f25c1fdcbcf728c92f591538fb3d927f9b800d8fa287d8fb001a294628c001a2f67ade5bc00342e9a, 0x60c0036568b404808006c7d1644488800e73cf28073a2e067f7cefaa2dce400688d9667ccf800d11b28b8170001ce4c61a4b397bf7cb40e77cf000724b69c1b9d1753496868f207e76002804d935e9a269f3a001a23679af, 0x1de00363ecb25a4b40068cd1bce0c42533bf3639f000d35a734f73922280983308e7bce164acbb53ce4006c9596b2c006c9592b240073ae49cf26cd54349cf4000fb3d92779e000df3bf37d499e7400345b0861000345b06, 0x305443a0800634c62f7f40001b2f67b186300034369ad39a7b7173854f6d0c16f9e73b7b905a1634692b8cd9523cf4007395bdcfb9ff3d2e079a804d8319be6da739001b2b451e63cc000968efb3754f7cf3f001b1f450ef, 0x5daac9572eb643681570005c4b7b4668de87c1965f44e8a003462e2b68a9cc62583bfd066cef8e880039be86d35a734f73d3bfd077c742e49d0c00720df1d0ad0cd9349d08002914d1b7b905a1ae2c6ba1000d0dce7a0169, 0xe4b6812e4d6dc7bb9768009f26dce09cd9ec42a3d48a27ccb0006c7d9e4f89f000d10734e6800d1ba31716e5ddd2537aaa75d663d2e558dc2a466fcde37ebb4005a0b429598d2b2adabac006cb658ac8006c9d17b3765b26, 0x54eb8b4d69cd3dd1ecfd1767cd00ba9ec4774de6f1eee9000365b3e67c00346e8c928a9d59131a5f26911f47001b2911a23001b1f65931262003276f5dc1443a3000db3a6b4e69edfdb5b476f8dbdc81572edbd5b819618a, 0xb41b8b9c1239ad74d3ef2fdd137fa4000e8cb2d2e5169add2b7774b001b2b67a10e940019f3186817aba4800d35a734f68dd18b8ba449431e69d53da1635d1fa4000d1ba317149454fce3a431a63167fa4000d1ba324a738, 0xe9d6a5966f5e9c00346ae2b42a9cc62589813787f74e00048da074ce9ba3372d7b4ca79b9853ddc1b9e6ff4c001a2b67a654ca002d4ef5dc535ba680068048d3ea8caf7d300069ad39a7ba3748e92cb0da98adbfc97a5da9, 0x233bb5672c9b6845d0349fea000363e8b22e45c002ded35a734f745d1db6576f48e9e0034d69cd3dd20c16f9ddbc1ba71a738273792edf684cb1716e5b433b52c28cab3d20005a9659bd596000d35a734f74cb41b7c98342, 0xd0da6b4e69e23281fa86fe611d4553f522605517130ab2fbcf7031892f66f71f4adf1cea69f53001a2d8530a001b1caa154001a1a4f4c04328c47313e933d48006ca4628c4005b422e81a4ff51001a1b4d69cd3cc237f207, 0x287303a9800d0da6b4e69e611bfb7aee254f34f46e8c5c5cdf9cedee415c58d318b3fd4800750d0da6b4e69e40e4678e308dfdd455398c4b1d48a1954ea6453aa5234328c64cf51001a1b71e8cc9dd2a6af3a36b367aa000, 0xea2003a8686d35a734f207ea9d2918d23ea80034369ad39a788cf50ea7d477c982dfc81faa2e222e81a4f98c96322d0c9afa4734f71f54001d477c982ea1a1b4d69cd3dbf903f39e49b7b9051db9a8ed8d318a37d50000e6, 0xde64ff99c9e4328ed18cb1ea00034369ad39a788cf50ea3ce3aa7534a662103f1c611bfa6049722856b71e8cc9c853a54d59626d77d4d8eaa0034313e2a9303aa000ea1a1b4d69cd3c81c8cf1cea260b7cf52ea84f8aa4c0, 0xe41b7ba8f55ddb6808ca0793ea9d5cda5ea20017b2e2eab6c6d1738eaa0017b20622fbe37bee8496ae66bc9adf5d54006c9572ae400706597d47a880057abdad8f51001a1b4d69cd3c81c8cf1cea1d479c753ea9d577968d, 0x215bee4dcb0dc5b8d64acb43287691d23001c836f5eadc1be2799c13353e6cf18aeaa0034d69cd3dc836f6f8deeb898511740cbdba8911404c2258dea433b82799c1dcfba0cd4f9a3262ba88005ec8188bb0a5c5a6b4e69e, 0xeacc6959204eaf4cecc6e3c9c60669ee1eac000e89cb60cc2a80757001a20e59cb0017aad0b1aeac00279cfd35fd5400751d35a734f720dbcb7983308bd4c6a91ab957b68691800e40c1b6f2de6117ab70202223bdfaaed7, 0xdefb5c852fb9412550caa7e71296da114ddbc1ad075800148fa8ef8defba125ab9eada37ac4fda00428d9c7aeac003446cf3666cc001af3111eada10adf335fac000d35a734f2bd57292f74523ea3c836f6f8eabb5d7dda1, 0xd39a7bac925db56d2ceef933f35e801bfeb200346ef7eb32e6da738eb20034668de41b7b7c6f7ddbc1bacda0b3c4650399a92f1eb7af59001c1b76e8cd1bc836f1144092968ea27eb20034668dead48fa8e9ad39a7b906de, 0xb2bbd553f38dfb6d17b6fd001a6b4e69edefbe36f720ea348fab758eb3ce164acb311736806f3dc06fe3d75521548c0073bdf36c76b90a211d6400756a47d477c758e7dd66d898c4b1be66cf58001be291f3eeb1d5ba8e9a, 0xe97d47a6516e980036ced6d1c60b7ceed55ccb36ff25b41d33a6000e70b26d4f51001c18c7f4be960034d69cd3cb7ba7efeea148f836fde9e0037ee8c5c5d02882a7e716d37e800dfac698c72bbde8197b517b44ae77e800, 0xd35a734f73db68623ac740b2bcf4006f8e41402d09a4eb00034369ad39a78c16f9e73d0ba1000d0da6b4e69ee0cb2cc7f2de656d088a0260d277a4931a37d580069ad39a7ba66fee9800176ed9dada3b4d69cd3dd23a4a02, 0x685d00006ed4ad66f6f720ab1d0800686d35a734f756e7aa9d6718ce656a4db9cd60d4039e800eada1b4d69cd3dcf488a0260dd03a89753d9cb79d4d936fcf400686d35a734f111404c1ba4f51a3727498f40001d5ba1686, 0x60cc227cef5dc1657ac000d0c6bce5cf9eac00343749e8566c88a0293bd0800686defbe36f72098d26af513e2a855b7d21943bb82544d3dc7d08006c72ac55800686d35a734f73d615d2503751e53d03a174d2f269f92d1e, 0x5133e6771d1bd4003452895120034369ad39a7b9eb0a22e81ba4f40e0cb2cc7f4254e6312c756eb3d6a458ef223cfe776dee41b86ac73d0005a77c74beb40037e6f7b37d67ac800d0dd62ca9b5397b82774d64cbd64002de, 0xdb3d26f5740e85b852b291513c976f342afd7a800686d35a734f73ddb37aba01a7e9357eac6e2de5b8d34265dbcd08efd7ee84003a698a4ad377a0000d0da6b4e69ee7bb67a4ed6d1c63fad74beadb7b905eaab1b8370a91, 0xe93d4794f3dddbd03a149f429d351dca8e520007313e98dd3400117263686eaf20e84003431432a856a63740001a1b4d69cd3d7a92e0fe3ddc7397da9debb8a6a9b52e472ce8cd393da38aa15a917cf400686d35a734f73d, 0xa4779d846fd305c8c00523d35a734f7395c4c297b5e7611c8f704f3383ba0cd4f9315b7ecf5e7001d54cd5e7bd8c62f3800bd5ca52e0fee5e7b9466d92288118330aac92792c6ed5936d39e800d0da6b4e69ebd47b87f25c, 0x1aaf5660b6f9c0f820a0c33b4053ba7da5d54006ced57aac0065e6edd0b0be84d03a63a6b88c3798da874f001985c4b84cbfd3400660cc2e05c6663cc2003416876eda63a1000e47b58b4de7e460034d69cd3dd3fa673d, 0xe3a388710001c5c687100014d93359f1bd6ba6f14e97e47bac7170a82638800114e15c280074fc05c0f2f6b2141d57687566a2e9f31ed2eb238b0de8370a388003ab1c438800661702e2f2ef59001acb2f351cc797da8756, 0xddd44175e29001c836f5715d60032670b24b93746e8ce19c54716f5dc19c7749833f315b3952f14dc68c10320efc6e6b8555d7c37232ae1c4001712b9d376874bf17685b6575aeb0019338af0b24b93746e8ce19a77746a2, 0xeac1c839000eac3d07a001c2c92e4dd1ba338670dc8c52a0ea1d2f3bff76414e9fbd7836ed981d680064edebb83149f9d3b4437c74f001c23706f5c9c7e66bf09ce54436ca56d1bb7acbe9d001b837ae4edf9beb70f2f, 0xe19bd770671e0fba4c19f98ad9ca979829afd6faee01e37a6f4bf08dd9bb784c963d315800078eb80cdfb75d000e9819833000e982b75c000e983c0780006083d75b0b0fe3ad8007561602c0000720d61df5b000eac1a835, 0x1bb4c168dd1877e4b1e92e4812ab413dbd54b4709f823d7c003a613e27c0065e6ece19cce10c899835934f716e1331e1a6a2e0f0ce44001a07af75e001a0b41b99ebc0034668d2950760a179dd80032670b24b93746e8c, 0xc8985f42698d0ede7a6b88c3791731b50c0382b6ef60dc50e373ee8e3bbac4fc131c400346e8ce1993785925dba77faff60ec2958f4c96ec0002ab6dfdbd36f8f6e7dd147fb0800dbba3346ed940954a0e6f7df027e08f60, 0xec5bd7706e9306af7a7cc0ddbd3c00122eb5c5746e8ce1993785925dba52b51438dc5d80eff618760cb76cc0ec4003879f99bf35f7768eec200371ee22d26df88f6000193385925c9ba374670c1c5d6a2b6ecd2fc8f2f75e, 0xc99d8ea94d70f01eb7451a7b80cd0dd1fec80034668dd1db5bae0589280cc1abfdec6003661732e6003661b636c00300ea3ec40033566bcd2e57ad000eb59ab35000cdd9b5ca75a001c2ca5125c9ba374670c245b77ad715, 0x6ca29fb36d26b0b87476d60abd724a032067486e1ab95c2000552e2c9954a6bf240f1ba0dfd1aa000cfb3ae1b72b84003a6093d9c003a61542a8006cec13d980066fcdce5737000c1f86dbc765001b30e61cc001a37461df, 0x1b33496900013666f6fed1e003665b9d23a240068bd936e7485b9001a2f64e89d1f6e40068dd1877fb10a4eb5c3571686cbd9ab261b62e7d9303f1bc21889be6126a391731e2a398df9c5f65cdd9bf36360c68e4dc6e75, 0xdf01dc3c724ec7c1a8fa1a43bd928d607e3784256b7cc24d472295598d22cc48f6001b30c4989001a3346c97b4281fb1800d1ba30efe4cd37d88522e2d1db5bb1c94e366081903392f486619eed13a3f48268d273987b0f6, 0xd19a37082e195adf309351c8a5566348b31255400622c46dd9708000f486dee21b001933858e2d05d3f86c56dd9c574671dd37d8bad09f8ae290a3ae2d0d97b3514a24b93746f0c3beb8609c45dd060ce09bf6343daa96f7, 0xd05d3f86e9bec515b85eece2bc77268f6dc50e374125d1ba338659a0f01df7c6f737fd684fc6a54f15c521475c5a1b2f66a2947b24d21a43b4690de07e37842569556f904f09351c8a73245d002254d1f131a5255290d800, 0xe1b1587b6e2871ba385eece2a4974df62e3ba374670cb341e28d21b37eb88e0ef89b3cbe6f207eb427e3526e7c5bdd538a428fa1b2f14ac20b86569556f904f09351c8a73245d0022455400682e5e1e9385944e0003260e2, 0x6355df8d87a06b010aa800c9838b4174fe1b9362b0f6dc50e0dfee8e17bb38af1dd37d8bad09f8d4a9f4645714851d7166a24ba378659adefbe03b8784373677d72f4dd2693871baee5558d23cb1e5540064cc9a38b4174f, 0xc8b98f1537e7179bb37e6c6c0e371a0320001601abfd436003260e2d05d3f86e4d8ac3db7143837fc2f76715e3ba6fb175a13f1a953e8c8ae290a3ae229449746f0c2aa60b7c83206754a6c8770f07b1e749f3d481cf75a1, 0xe1649471682e9fc35711478ada6f76715e3bd6bb109f8ae3db712a78711ab741c12aba3b6b055eb80ca4d515e5a1dc3c25cb42f898d1eaa69c6c2c07a81638800762eb81545275ad0d97819033b8686f03f1bc20df309351, 0xb3e5c0f31313493724d1ec4e00016f6863d43db386feea1d138323c0003db4f68d2abcf4f5000d0da6b4e69eea097165f06dfdbcb46ef31cc4fc9f4c654e632caef8dbdc8245d7135fb8669955001a6b4e0f6001a332664d, 0xd1ba1b4d69cd3d2539c2a74e0d0096da198c4c68d000e7bd176cae24b915b6f720e4d2b400686db3b5b4768cd35a734f7065969713833e630d0096d589327a51a5378ac0036523446800346e8cdada3a4a2a7e70b896f516, 0xc999130bd77cc39833738c24598f4c350c37650006ce708d3f12d77001a187b670e708f3a2cad54eb88f5740a35c829a5a11fc7b898c9fab08f0002144772a2ac00095bcf7a2ed95c5c9f936eddbd46a9a000dada397168c, 0xdada3a8bc9a263800000a40ee1e03d6000ee001d58b716e0034668ddd90ea5071d36fd9000227dafb6f22ee7c9b1eb8c6fce0dd878e8008f537f7e64d001bcb46ef49a866b228008290e87f43a001a0baf594b280033165e, 0xd1da336b494debbba0d0e2c988f2ca6feec81574dea30aa0005be8dd1da336b49447998b2f2a7d67ad7ae0580ef80111ca00aa4942a800d67ad42c75c54fb5b590b70aa29341077a5f4558d0397f0c66eaabdb92a942a800, 0xc3e0032f67eed1921c1392ca9da40037ce079f9c7b71cf9a03b4000cbd9f9c6351ca7d55b7602b920032370d36e6d641077001a3346e4cd1db5b776e5929bd42af0dc8db67816e7dae9209294ae03b74db9b59041540068d, 0xd19a372612521452b6eeff0efc00b941c172b78e5cfdc2a0005be7ed6598ae4e54cc7921b8b566a0dfbb4e15c37b485c8b9001837018a2ed2003b4e64cc59eb3f654cc6dc5cbb8b70b9233ee676a8e4f30e1fc900036761f, 0xdb737f240000aba3346e4c835855712a74796534df62e36a9795d9ce8f85400662cbdac83d0785bf6d1532a5808a9400662cbdac9702df816b7c0068dd1906b266e5dc5bd786e46ec985650248dcf85400646e1bb8b7a8e2, 0xdf50dc2a8e2d19db386e46433c78856d78f5297741c12603d61d51917262a1cf6d0005a77d6e2deba35712a7ed7c5ace569565db0006dbe689e525edadadc7d712f69a7cb371c95ed6000cd1258f5da800169df5b8b7aee7, 0x191b86e4cd1bbd7b56e21c5a30856d78f5297741c11eb4661d18a1730e45c800433920b4a1dee1dc00068cd1bdbe52ca8295dc0006f5ed5b887aedd4969f76d6eb8f5398e0f6f00191aca76e00193346ef5c2a5a7b56e2, 0xde4a970a800dc5b8e4aaa5001bd74668dc99854b4e48173a187b7384339c3b810a8f5297741549882e4006152d3bd7716fa86e1572676dedc2e786ae254fa6fb171b54a2e40076e2d3bd7716fa86f9310cede245dc05c8b9, 0x939a30b97733354bfba7750169e57131aaa9dd800710383dd4002315bdcf98c518ee8000a1c7f94a5cbb9800db5b6d25908c2bdb7b8c98dca60b76cd3939b64b94d5ee40012b1e9939dc4006d62d286669e8dd19297b6800, 0x11ffbb9b5ef00023fe4d3145cb716e392dddc006f5ee5b8b46969c91db26ff6d215a8bbb000ee5dd873772001dcb7be8edb5b6d25908c2bdb7bb5153351ffb99b5d1934fbb000ee5bdf476dadb692c84615eda60b76cd3, 0x8f5a3b7bcd35c5366aa1a4ef40002ae8cc99b885cefcdefddb86ae254fc5bb659ce60ac85c800defbf3716f5d19a34a1f72eedde798552e5642b6be4694bde3ba972eec0034668d33449524779001de0a1a489291e8c1248, 0xdb7cd13ca7d497b6bbdf35ef9bcb46ef3e6d5477aefe5f768bbe80092bbd77147ad1dbde69ae29b3550d277c001b6f9a279497b68b4ef8931d1a8ae8e1ccacaaa2e25edc3b9677b001b6f9a2794fbb68bc98f36fcc78c736, 0xdfdcb0006dbe689e53ea4bdb5df4c1706e6bc3bbe207de5a3779d51e1c003bd6dbe689e525edae63df8b4982df12628ae8e1ccacaaa2e25edc3b9670e001cc76df344f29f76d718e6d1eb476f79a6b8a6cd54349df80077a, 0x9b3b5952800db692f8719add26fce0f344f29f76d735e59dad52f7a5c5b966ce8eef600269cd6dfdde8001693054579a800db7cd13ca7d497b6b871a7247ba79a982ef7c380072cef91eb71e8cd1d34f9a800de5a3669cd6, 0x79c9490d5204a40010ee8dd1877e89abd972494851833f3df0002e22d3c938b59ce3eac934569ef600346e8c3bf253396f7e2dc3800686e1a02952aa5001b6b6da4b4fa9e79a70e382668dfee9ef7bdf7c72c54bde9716e5, 0x1a334690adaf2563d6e8efc003265e7b2848bbe800d1ba30efe4cd0dc374baa5eb59897169bec5c6f87169e49def7bf20ef9b820889f0f01e96fdb44a442b6bc958f5ba16f8002d27e6b16e7dd06fe6cd004d0730c4c39, 0xd1b930b4a19efb9190ef80f0242b6bca592a50f742bd8f525f98935f02000b4e8dd1877f8f19a24b35f6da4b92be040021d4325a746e8c3bfbdf6f720e43dabbf77f497b6a5cf800008750ce8cd1bb74fcca8dce52a52f7f, 0xc158073f67a172db970e7ccfba01c6f05c1387f60705001d9b012df6c4ddb13609001b3b04e256c4b7c0067ecf4db9ab67dd00e585c800d19a372605517277d6ff819299cb7b943dc1dcbbcd52215b5d24515dd01540068c, 0xde5e080068cd1bb6d25eda92bd60006fddada37461df5c5def8fa79e1c0034668d929c3b476fd000eac5e0bc001a1b4d69cd3d48f476d6db3bfba62ed5bdd22f3800d35a734f523bce5a4c11b736dd637ed23001841be612, 0x8d3e10e7c8a9da3c478800def98b683a76f981d7087af0798f1538b6d798213469f0873e454ed1e3e14006cc39e73c0039d74a40fc2000d9d1a634800d9d09a13000cc5979c6660708df5a961af06001d585e0bc0026fc7a, 0xeac568ad001b58b4f24bcf98ada2524a40037bf24bcf98b2f0bcda0df25cee807335fc105e366fe26ca681f7e15a8e63c54e2f300f1b702c60b0a9c561801dc001e2001d30a9152001d58b11620037bed074e1e9b5c26, 0x3160010ca1ccde8700062ad197d60078a7a3016eeacaa408650e66f594001d584cf14003c4ae0beb7d4003ab0dfe24003a7da5e1c3840cf10001d306bf0e001d3ed209be1602f86000e9824785000df303ae115be0f15469, 0xda0e9f6937cd19a34efefddac5a7876f7eb03c49290a3f3b9f7418337fba66cc114d01e04fa528d2d4570663c54df83df86f10b2a00319f163c4006e9d19a37c53f97a301574be4439072906dd3179aa1ca57f160036618b, 0xdad923b60780f7e1bc4400072a9955bd180b7750e41c59531096533a32c64c5be48729592be6a2580036d10adbba5f3766fdd99b0520a771ae4f3aaca001b8953ae2d19bf3476f7e2d673b6730564948005e7cc5979710bc, 0xcea4b0000a9bcf98b2f351cc6e2f1a37ec5427f7aaa774fb4b4668ded44b10e14759526a0e23bd2f9bb37eeccd829053b8d7279d496000d19a365047adce870000a9bcf98b2f351cc6e2f1a37ec5427f716f574fb4b4668d, 0xe9845f8d000eac7278c000e9f6978509affbc5800a2bc7b8faf6e600034668d24aacbb54a0df088e8ba570002a6f3e62cbcd4731b8bc68dfb1509fdc5bd5d3ed2d1a4b0b49b68270e47ae97cdd9bfb266c14829dc6b93, 0x439030a3acaeb926a09975399402ee000bb8c6ba3ddc000179d3ed2f138a8568a95c5a328bd9c3d888fae730a5fe2fc7039f21772faf91bb80018c319cbde44003a7da5e3c48407f20001d588ff1e003c66d0121e360678e, 0xc544b17005ebb9beb6b169ed9e4ada76a0f01ecdfaa6beb4026c98939e9e6023a5ac5e454856e2580037d1f9db45a76b4f3d1ab8a3d728defe48005e7cbcb81d3ed2f122a7316637178d1bf62a13eb8b46a57bb9be03c07b, 0xbdea99feb092590052aa55000e95f38f1258003661a91e20007168cd1b9302ae10c03829be612e0a3c77aa522590460d1690aa00326055e0a38b08601c14df3090f14a5b8b7aaa7bcf98b2f2e2179b41d3ed2d1b1a5a8e63, 0x1be4c164cc218070537c1780cef3e12da197b313a7153b4a34b51cc78a8568364aa1e03dc0515a001c5e2b6a2e9f696d6c99bd7b56e2e51dac8505e0c15a7c131add09558f090be8954006e2ad2e9ef178d81de46bdddd, 0xc99a5eca7234aa00153ae2c99a342a982debdab716f986e38b466d6c902b7bee86d2f9a952f5acc48774df069bfd8b8dea437e70419835d4d3661d6a81f67b05b8a4d5327f551352339d2975a1434c6a99d69686c8a020ad, 0x8d2d4731e2a6fce2c1b6340acb2aa941c8261e0b9bce15a001d30590acff82b000c989549169beb5d8948290001acf266f50aa60856a1c215b9553ae2d1bdab716f986e0cf5ade706bdb89169bec80caa90780f501148000, 0x15bc3723290dca8726f90a6122b4006a2dcec24006edd1a60b7af6adc5be724219ee042a3d76ddd04c28ca9000193346855305bd7b56e2df30dc7168c15bb950e10a52184300e0a6f82f01989fbcf84b6865ecc4e9c54ed2, 0xadc003ac68cd1bc37236ede0d1a770707a5c4948514adbb30234800a5c50c984a0a248669700094b3010c9469414b800646e0dc37ac6f9305a37b577eeffc4f7f979687c6234800305be66fb430001577c982d1b9337aee2, 0xeac3f87f00193346f078d3d62b7697d37d8aca19a24b772f1000c9dbd7706713f32833968e30535eee000d1bc1f70758df260b461833f335e0d52febb6500068de0fb83ac6f9305a3376f08e152590c9e9941c2492983, 0xc98154c10adbc5dfb46f6a8d3d60916dd4ab8070575fc900032605515b1a571758df26087168cd1bb83839b3bc44282f4a092bb581ccd97f09a03fd69beba5f76a19dbd44af1000dc1be78321dbe9cc6fa800e4048eb4df4, 0xc982b634e9b30578bbf68d823da971758df3a335114add925d03a1d3dc5e7857326340cbb1d52e41c2800182d1ba30efe4ca2260ccc52f9afc5fadf5dd378078df0a001b3765e889bf5a4cc198001a3346c7a92bba351000, 0x68735c8505e92bdcc1cf5be1afe1712680ff55297b1aebe0037947ae15a18052bde30877ad800dc7bc8a1a1994bc28006e7daf35f2400054bdc8a1de2000154c164c15bd62f1648d2fc1b856e7e32d0c568000ab9234bf06, 0xbba1840068ed19a35fedc51625120e4133985ce803b17aa18489233846184003a60c2184006f7d1c511debb128b81fc8d3dbde80ca2000defa3b7c982d19a37ac648ebe66b7455292a42baf800305be747758c91bdf4668d]
private def sub_c_0_1 : List Nat := [0x14f9bb1a675cd8e341a800d2e157830ad28dc3747182df2b8b260e2ebfb89a19bf9b23ed539ec93e877469c18742de1bf5ad37d884f833dee66aa92fbad2c6b43662cbd9a82f6e80c20d703f1bf22a9b0837cc24d458f2ab, 0x2140d4a1ca52e5dd609e464ab8070509f06a000710add1c1577cef7c99d7f713433355482f5693050df46e86e1ba5fad65ecc4b898d69b383d8a1d0a40c2fe01ae07e377cb0837c17984b683516ace9c54e63c55b49bf38b, 0x1c4154c16f915ba3b7b835debb8383f580c354ab4d2f215c2b86ae24d1c7c1a800eb1a334699a24a1fe6bc950bc0e5fc0610002b747055df260b265e2c900d41a8000abbe4c164c1c42b7afee286fbdf4768cd1ad0ccd552, 0xd2eb8b922b2e0cbec91da12240037a9431c5c232325582f8070509f22400376946e0dd4c71000defbd456f0ee1a2c40064edee398a1f4694a86456800defa3b46e71dc1a32a9569a5e42b8570d5c49a38f855001a3346e4c, 0xdad365345f5ad3a5f6f219a664480064c163bd6349b35c460b46e71d1866892ca0dad36430a688777d74ba55e10a4700e0a88027c30800d1b9c77ae4cd1c154cd125163770c106187644858800c98494cd68ed1b9c48970d, 0xec5d761d839407acb8d84f0a0a99fedcd55e1840032264902d530007561402800074c13c27800c20df05e612da0e9f6909e13a51703ae16d7e0f1520300051301609c4588dbb145001b3b03144000eac4e89d0006ccc16e0, 0x1621864a6d62d2c9384219f0380705705bceb8b871b3407b7a6cd3352266a2043b13e1840068dd1925386e97e1dc83be3240002c746e71dc1bd41ae8cc9860a34ae20c3ba7741129414bc8556e9afa1b4be6aeb5a6f83720, 0xe7b482987681f7c800035c982c611e10c0382b82e075c2df2f3922c25a0ba17836cf8aaee80005c14039bf8846001d58730e6003590b11620002802e09e0b5fe8b1000e981682d000eac1702e0000d74668dc99bd770671, 0xbebbb7c0f16e0bc28002192d3beb4668da4125b741433f3dfafa8004325a430e8cd1b9337bedeed54ceeef7ebe5b7776c96be40036b035c99e03c0e70d05d7b080f6c88df3a165ec2fa134c612711d370de2a6cf81c2809d, 0xe13c14006eddf393030df2ef3a3346ee2bbb5a4cc6f7dbdba2506ea2157d400061d199337d219be5c2b82eedbebb8b8fb433357c8006e2deb5a76df72a664c38f800dadbe81ae4cef7c17c08b1e0a002f96d6df4187265dd, 0xdf3bb6faf05a5fc2b74495214c277ff23d05d792ae5ec898430be84d30df3a174dc37849c462a6cf81c2809d0e7b482987681f7d4006f9ef3a3346b4349042aa9717d1c48a34f0a001a3346ef7dbddfb6eeea92dba0f4972, 0x6bf9bfaf800d0d98b2f75abead4731b7ecddd970bf1f0000b82809dda40c429c01bea00030e8cc997cbbcdf5e0bb8aeed2fdbd5b6999e9be4003bce8cd1a77e4a51fd1dbdf7455249042b82800c98186f977906ba3346982, 0xcd99a7b2b94eca001d58921240034365eeb4d47c1ae1ee0003356b2e37db1be703c04d73b7000d0d97b3576b6a2e0b06f6c001a1b3175acd598f1537e6bf9bfb5800d0d98bad66a06a2c70837cc25c7f03ae1f0798f1537e, 0x417e53ca800d90eadd30e37521b836f7bf26f31e6f9409300c4640f8206b7ca00079af3200c0232be50006c81c8eb03686ef03e4c003abf03e44006c81c8eb04688e81fe04003abef7df4006c81c8eb02504b803dec00703, 0x40e7bb9969bec5a1b3165eeb59a81ae10406df309770cc78abb5b7e71781f3766fcc01404909dc2f9b3697656c0e9c29e34da0e4fbef917eef3d1ac5a8c00cfcaa4541700c78dc681f0415887368d7391a800d9d73ae7000, 0xd0dc374bf5acc5a6faff6ec208d5be612ee198fb5b7ec0f9b82809dc2fb4bb285368dc3b7bb240e61da07835000874b4e8cd1bc1922c97d44529a3000d19a34a370643b25d22800e1ab8b4bf5fd19a37266e6dfbc1a4b979, 0xdcfb5c30f7946bb8aee998b9c00030e8c46bbf7b0e4668c8d4001b7df05a688711de6d1800061ef2609a1f0a9afc5d57235001be8fc861001a3346e4c06aa976d758deb776f17729404c0b4a19ed54cc1a80006b93030df2, 0xeb5a1a1dc11407774006fe5f735ee7000c99a341aee7dafb6f83861b9dc374bf5fdfa89f83182687c601a800c980d773ed7db618746f07d19de6e76f9df9b84efeee343776e7000d97a22b6ce33426840064c06bb6f46f07, 0xcdd9b1b0634c2fd97b5e07ec40d7474a0ed452aee833eb96b5fb0a4ebb0504eed274e2ab685f2eccd62c2d2fbba0013431a0ed61533d7e9da682c2800d98680d0000dc7a3b6b75c0afbb8198347f97c80064ce1ba5f4df6e, 0xe15552d12f6bba0015cb1ab3945d0370a001bcb719dfe1a9a34be4c305c1ae7719e307b8bcddd9ae4297b4a09bdbdcd2554bba0034be4c305c1b8c179e33bcb719dfb9da1b3170dd37dbb0837cc25dc331b8beb4dfb37e2a, 0xeb7934b4ef836f3587f25c3dd25d0a75fd1d8024c2b9f2c002a731aaa96712c75f001cbf7d6fc8f5280dbe8ce1f3597df5b001933796e33bf7776b1693f392085495eb7774006f2dc677f86a6806b932eec94ce5a3b7bb1a, 0xa5f66390799000beee70613059cbcc000dc1cc6fa797dfcbeead731001b837cefae5fd1b90551dfc81d7df31b44af798800d2e0d7265dd9a8befcb6f3f2e69efa4d6e5f77400598aa2973cb800e1b3517b6975f7b5c85343, 0xa5e6639072faa3d6c002b2247687cd0009a8bdb6b90a687d6f26969df1d7f47600940853ad800d2fc341ae4cbbb93b70731de59c783f98f324297b61557b66390123e454beee800c9db8398ef2ce3e6383861bb99c892f06, 0x8ffd4c004d45f7e6cda9b79c73587a9e94ac3f92e1ee93de6c004d45f642a6fe4ddc3cbf799a1aa248fcd80006b93386e97bbbbd7712a7eb77740075bdf45a66ff5b001d6c9f8e6de73517b2fbdae429a1c9a9308515ef9a, 0xdc1cc7ccef2215b5d7dc9557b4bacc6ede41d4e97000dc1bd7a3595dadd4c0079bdc5bcb71f603bfc63832bdec242b6be15e3000379760dc5d4f8c10a43a5e789f18001d4f269b58ff38c7af53001b8bb047a28dd4ca198a, 0xe0f772ee0001ebccfce800dc1bd72752ec8dbcb83f180c377339125ddb4bfcdedef38003706f5c9d44acba04f3600379707ce29a0d9e4e214bdb8c1829b3a3b6b4a0e3000338ee0deb93ba9e72df1b5a6cf18001c63276f5, 0xe1a6d4a1c7ff400001ae4cbbb4bb2379cdc153c92ddc27e399591b3e11bd7380f6cc5d7b41644d08e112ae016c58d315e0ac2060b7ceede1335fcda91dbde7819f5cb335719fa8aafde7c006f93050ee0b0bc167b43cf000, 0x367bd7276701ed98baf682c89a11c2255c02d8b1a62bc20cc95cc9af408ef4eee14e70560b0bc167b43d0000c9849705601e3427c3c4220fe80c1cc6c8b2f41399ef7e09cc0024b2d3be3a370fa21bccefc94d1d54892f0a, 0x82c2f059ed0f42003266d72152949fef85ed47e4d1ec9b29ce0a85e0fe0e5fc7a00019301adddf39b82976460c353c92ddc1cc4ffcff53dbde6fd02ce44726bcf80006be7fa9e4cbbb4bb2379cdc153c92ddc27e39830f9d, 0xdae42aeeee006be73ced2ec8c6cf7ae4ece03db3175ed05913423844ab805b1634c5782b0875315bbe36f79b4acb3aa856ddb28125293ff41bebd0f1a13e1e21105e0fe80df221e8d9164f7bdc3de0005221e8b28780043b, 0xeefe08a1c6c0017741ae4ca5d9c07b662ebda0b226847099192ae016c58d315e0ac2193b7aee0e106cfce79df3e42b6baf63dfbe776f9bdbdc8a97d4ed1d2809ff9e06627fae417b321783f8bcda1e343040e3de0032679f, 0x370003b947ae01bcbd10001ccae49fa14935e80006fa2d337fcf800ef050c7ac7a2d26d5244e3dc7e7800125215bd3878619a9b8b771dfd1dbdea9777001bb5a1ee2de5b8e36125215b764b1729ec81236000687bcb7c982, 0x5655436cd9c4e70542f07f072fe0dc000c980d6ee9ef8d9ddfcf645dae39b7979f9314bb232f6de7e752ae01ce03dbaf682f4538f7c1b8dc35a7afed99f2bfb8d41e0fe0e5fc1b800182b00f1a13f11e0ba03e34003661b8, 0x30466b74730e34000f7ee9c2a9cf6ccd51ebdc6ee800c2a42374cd3df7cd5398002e462b6fd193de0001ae4cbbb4bb38682c8dd792a8f63df1b3bbf9ede5bcc7313fc8be7fceed75ed2615cfa09348ecdc1b5dbf37e99ee1, 0x4adb8548eeab4bb7a8af30067d71fb55c67ea2abdf300006e3266e706a66b745dd215ba722b09e34c68916824ab843a137ce47979c462a6cf81f0514737f0460b2031241cc170978db169e85843cfcc0003ab12e25c006f8, 0xf4706a1c89fe600004e82eda5e8018fa30001cc3b408f400037caa7573d7f46ef3b456576b90adf7bec006fadf9be64a4b9d1842ad175f0000d7261b8335b9f745dd21553f74e456124892ae0ac03c8f311efd1db5b6ccd5, 0xaa041c006cad97a23456cfd17b1cb419792a39483d4e1ca00326035371b9ccd6e8bba42b74e4561248b41255c21d09be723cbce2315367c0f84baf644c2fa13a6e98c3782b009473df53f9855adf7be77e6fadc3d7e4d214, 0xe0dcc00064c371b9ccd6e8dd20d6ee90ac8ac27986e2dc69a19910732e0010c969dadbe883ee7dd0668dfee99b2b8a69ee2dc7482d16ed20e0010c969dadbe8fcedadb692fc964edebb80d9c951cb4826cef2d1bb792b30a, 0xcbd9ab74c829f24550189213a1cf6907660f69819aafecf05a2d520bc625d19a326455348a800dc5bcb719df60fe92b13e74cec1c003a60d9e90006f783505019878148fda6191522a0007f25c3ddc53a6800dac876d1497, 0x7e81d95780032fa5f261b8335b8b796e33bfba373e1521554b906f72940d79851fe0dc5103f0de9a9a0df9c1e35a3d0351163451f43662eb5a6fb76106f984bb86636fd9bb3638bcdf8a9b063471b85fb2e6070fdaf03f62, 0x295cc28ff06e1a66a88b1a28e9a38d1dfe9ba1b3175ad37dbb0837cc25dc331b7ecdd9b1c5e6fc54d831a38dc2fd97b5e07ec4704dfe5edd354b7bf2022a7327748b4ce99957c1a8280cc3c0a498763c780f000027439ed2, 0xedd841be612ee198dbf66ec2fd95bb38bcc0e1fb5e07ec46e0dfee7335ba374835dc5bcb71a68c2bc6885147295cc28f8f0d1c45608c1613a25f696781343c000033eb96988a80032fa5f261b8dd1b9f71ee206bbcb0a90a, 0xdd1ba7229c14ce8534df6237fa3b6b6fede135b97a5c3dd16bae115ab969a4c515a4a51f7c1894a927e7725822a00109a117c0abc006e9a23bce4a9df21452aad730dfd47e6b7063dd25d3380032fa1b3175ac99c374be9b, 0xd1db5a0f498eba45400092c99a6fb11c1dd066b73a6722a42884273d1db5a0f498eb80cfaebf6ad2c8b7987355f2f610d3d25c454003a6118c880064cdce66b741c14ce24b74e45b2c1cc3b2af22b56baf9150019337399a, 0x27f9160b2fb84335a0c8fe97a0021d42186f0477e4bd00029053e758420037c73540600078197d0d98bad64ce1ba5f4df6ec20df309770cc6dfb37617ecbdaf03f62cbc6e37419adce0d50189dda4457d1ef621442139d69, 0xdce66b746e906a4297b1084e71a3476d6931d7419569875bcc19000c986e37399add080c8a8f032fa1b3175ae1ba5f4df6ec20df309770cc6dfb37e6ecd8e2f15360c68e4dc6e2bec4704dfee906a2f3683a7167b4a5e8e6, 0x7178a9b0634726e376b6fede135b97c6813fd705246aab99d54529714fb49d38ca7491ca619d554320a7c8f85d8e6dcff94300fadd011622c003661d53aa003661dc986001d30ca1940008a8f0c9865f86e97d37d88dc1c1, 0xedd841be612ee198dbf66ecd8e2f37e2a6c18d1c6e17ec46e0e0ee7335ba374835065916a7c3a63445aad6f9df8a8797d9ae35c820889f1481e23558f4dc0c8006fadf9be52c0fb3d926950800c987077399add1ba722c3a, 0x6fd9bb37e17cd83c08acbd064a9ea6c3ab4c4288446814978c19000dd24297da739ada3bae25c9736b419de30019334df62dce66b746e922d56b7dda6001bcf2290a5f6423cbdf4a9a0008a8f032fa1b3175ac99c374be9b, 0x9b26e0006d643b657906dea6e65c00169305be3a3115001b6925edb1e193b7ac951e00036daa5497b6aee99ac2b78bb947a2283d4dacd51e00001ae4c371b9ccd6e8dd265f4370dd2fd6b3169b383d8bb76106f984bb8663, 0xdad25376f06981698006868f5bcb4693e9145c0c41cde75cb269a5c1fc7bb6cf1c9ab2f4006862a9228d7c7ade5a3779f9d8d000152a4bdb7b6b0a8f0de7e77b9115deb93bb88e6e69d4e4c6dedac866a8197c8c9e4d9b0a, 0xca3941bdc68001a18047083971ea4513e0100023468697a01fd164edea6be4513e1df9c783ced92a92c0400000a02003e9e1ec01c00685d3201402800d0d69a5e95435f22a5e800d0d2f7276f535f2289f1111de55b38cd8, 0xc05a033e5e3be9a1611e1dc3074915500956be5731faa80c75fdc0f5544ce4ee99001b30e91d20010de0941c17428368685000e985d0ba0019fb3d3716aba02fa000722db707de300194327b7cb4c000888ef9b12f40064c, 0x6380036761cc38003466b2d80515abe0d72b8770c1d245540255af95ca7eaa031c7f50395493393ac700068c846d5a1bc12839837018a2177b4b7800074c2ec5d800cf59f803a1d9fb34f464a58d19323fb7ced0dc6d3703, 0xe98440880019472937cca20034300828639bbc77200fa3b7e47f3145cb724d328da3254207e8b9eb3f23443a72d6f4fd92d2979f4bd8d19337bb18d33949b6b7bd0193dcbe7dde1ac98e617c38dd9c6e18c3ee49abe0d, 0x9d5029d02e7f0ff600ad6062b737849dda4e760078f268c1608685001b30c8ef00012a30c22aa752ac449338334e8003ab1122240068c951859145389522220a6993f413aa01a52650669c000a017bcd2e99001b30d29a5, 0xcfae59aa36cd01839c9efb0019f9cbe7dcf5acb0c61c724e3706e1f6af87c006cea734e4006ce9552a80067acfc01e69e8c9505e50ecfd94b1a32647f6d8def3ee52ca2e5fb4703c05a0342de3be94e0e95005f2bdd731fa, 0xe6b400170970a0bdcfd2e57fb0016a833060ace5549d87b0f9ce0fc1f8003661909540033d67edc934f464a892d85dbb2299554e70fb56c1b80f7db92c17870a21d2a00b939a82e7f13389c2290010de0e09fe6a0033f36e, 0xe7d2964b4a89fb360f720743a5e51a289e8b9fb3d31cae2d02cdf06d0b69b27e526dcdb73ee804523f3596c028b4e0a23573a5cd706d0072a7e827540a743f00067e6dd9f6cde7a9a7a31ab6abc1bbef82393a70513071d2, 0x1a187b6701f865c7e00035fb837ae4edefa3b7e6861c5d190cb1c32e65c006865bdcfa6c265512a3114d9bae2d018e000dbccfacda29001a18041431cdbdf476fcef11ffb918a2e5b7ce5e4c8d001ca34bddc934f462de, 0xa700667000d0c3db383186814de4e8002d26d65071087c0037c1822d3d1b430f6ce06dcdaef2d1bbcccba5c1fdcbcf754ee39b666ab1c001bcb46ef39cd35b70efea9c65c006861ed9c37b8e61f85a4da9b7e2060ba30fc, 0xe0780af1b6d71ee47296676f39a3826aba71076090b716e0037c1822d3d1a734e3dcb1a14036ee06e3f014c48ff4e303d749d06ec44c802b73192502cafd064d3538001b3a4048000133828538000f9044c1405c27769031, 0xad7a14006cead75ac006ce90b214006ce95d2b80067e6e39e9ab357d64517076c071b8729d0006e306a1cc12a722ef697696adac970d39001076090b5a72001d30b516a000b4ef8305d1a71ee58d19334667acfce5db7680, 0x785de3d100023c4e9fdf78001b21d30e375813424090117017b80002c0572574c683309516aba2ecf579a800d985d8bb000cfcdc701e0bc1ae4b7c1822d3d1a734e38ff9eb03e18501abeba4e8c2e6fa4096095d214f11aa, 0x759ea0727a973dea0006c874c38dd61dd324651ceba523cf34378707f100047adc4c813602be6117ea4003cf7c665130ba5f50003643a675238dcd3cff4be988f13a7cfe9c003a273440fd3000d98e75d097b322f53d2800, 0x1b23663a6d15b2871bac5b8645ceba5206979f1be83544e835fab7fefe9f5bf0324240833d076a084fabe1042003643a6f54eb0723a90901ac45bfaf560002486c7f7ea8006c879fea1d48e4096eb3d400074db21e78e3, 0x7a8ff1fa17b0d67d5ffbe109a4e5da06b001b21d30e3759eb0c926180efe026a640deff9f586bf5a001d30e3f4aff08186b7d6ffd327ac001b21d30211c6eb2023f609864835c057efe95ff8902724e9f33b44c87d5fa7ab, 0xd90e9871bacf506a8ee86b78a1bc383f881c130c908b120ffe02adc0d6001d36c8d9838dd60e473dea0d50210d6f40c97a5f58f509d3a57c05ec3580074c08471fab117eb5d286b328f3c35800d91b31d30e3758e94ca1ac, 0xda0e9f69770120ffdfcbd1416e79e791df45e9cc8e91000eac35991000e9b646ccf506a8ee8e3758391cf06bf53e948f13a7cf03c3791cf57040c89397a96e5debbe0981ac005b9d99a4480692d276e40039d79a47bd5800, 0x1b33446cb03e07c003e67f4993d8000738e82557ae7adebc006cc2f5eb80040677e4f3d6800757e4fd600062ee9f6978c0e1a45cd40e7f4477c7f8577ced202fa8417027d3fa9000e9b497a8001b30d4937118e7749000, 0xdbea400317f53b43c67acda4f3c3720b768f448efadf5e4f09040ef64eb7d9bad000eae073cb11e6b5d1fb3000eb7d93ad000f19d690575a0036878cda5ec6553fb806c8bd9000da1e33692dc806c89f3fb04c807dd27b1, 0xf69a47dc3e6f680036878574ee69d13f9f6c4e7d13b4f4e990f9ba57ddedc8f3a1f70003661dc2fc831e57b7000f3e01fb523c831d0fb6001009323c77ce3c7da800f19eb3d4ed274e1bbca402de1ec601c0f645ed0003ab, 0xf4406dd2b9d207e88006ccd11b240d81b000fe7c67acda5019d386ef2900a61ef0738ffbdc810278ef808000d8fa2c08010000efdde11af72001d6bf9f68feb48f8cf59b49d386ef2900a61ef073900c9e13677ded0003ad, 0x74c39046f93f02eb3d10e311c6b9d03fb7cc12c8d3fcf680036640575a6a1effa2000f45fca0d75a001d6fb4f45b536878cf59b483779480530d6e3a4807ed56e000f68eb5fc810da0e89cd3a7f0fb49ff78f12101a03939, 0x1b23663a4754ea4723d4764f3cbd08df27e05ebbfcf7865bd113935cef9f311a754001d1b9b79a408903ebf78001d30e373b6e481bce7e422fdd800d98e9b641dc78fed1d48e3758e77d313a3ba6ade64100dfee8006c8, 0x77de07dd7b4f77e04006c8756e99df3b41c8eb071ba02ccf0825baa7ef00c36a0b11903de641035beec0039a73c5f7dd000d99b21d33be768600ee3c7f75eedd4ba01c8599d63c2096ea9fbc030da82c4640f799040d6f81, 0x756771e3bb4f02e6de6bb01c81bfd33a97981c1f3090351014c8400324ffd05bb279e1afbc06b001b31d36c8756ed0ee3c7301e04c83d276a6b9fcfbb092eb1ce8e40dfe99e61ddf02001fdbc227beec006cc756ed0c01dc, 0xf49fd20ff540036a6d0f19b48473b0ecf2a92ef81804e91ce3ea242415e13b0000e9bd5781001b30c825d748974006d4da1e336908e7f2ffbd24027ce991d206b9864e5e6bbc760468c07af760001d5fb4760003646cc, 0x69cec3da6d0734e9fc3939da4ff048407f7606e013c2f544e9e981b001b41d3ba573be9bdd800760fe7c66d274e23bda7677fdee7d213973eefbdd91af680036639c740770c03cdf76001fcc027a7ea907ba02424f1e17b4, 0x4808d3bef7a001fbbfff78f29fe4c3f77e33693a711de91f3bfbf60990d406b80af389e7ae741ef0006cc3506a0002dc7eefe40dfbc794ffa61fbbf19b48477a4804f9de6fb035c06c006cc7fef28c87bc000b71fbbf9, 0xf8300bd5121743f00006f04bce97e08007687d9f9aa37d0b737825e74bf00004027844856e0005b806fde7bf036003dfed074e1c3697bf000fdfc66d274e23bdf7677f6f4d07ba0240485e17bf000ff3deba041c821eb7be, 0xf19eb36939b79e1ba0111d24082ddffaf760001d3ed4da41c1fcc02121ea9d091e242efdd8000036775fbfbf354fe5e2bb0f69b41d3f87da4ff0487c077e0849cc02785ea89d3d3042001d5821042001e97c020afcd51be8, 0x323ec0be3a52fcf80d60f18060840001b3ba08408010000ec0083a7f0fb53690707fdbc3d5bcd73aefc90810000ec36878cf59b49cd86eecf00d913e7f80043ca264986e9008000da1eb1e791d24082ddffaff80001d86d0, 0x758391d4fabf55b50247b77a9f08006c8756e75d0bac1c8fedf3fa53e85f9d17ab000eadf30e481c1bdff402236ec5d8209f56f4c8f13a81aec00039e48fee9efbc53edeac004027b4825d8000020e9f6978cd22febc281b, 0xf8bf19fcfc4001e336804d4c0f97c789080ff180078cda01c3c4c0d801dc3e2800f19b43c789081b01f6a7c4000041d3ed2f19a45fd7857f3e3c10bb0804e77e13a11e3f0c108007ecf3904fc3000eaf646cc74ce85ce97b, 0xf1e6a9e8fc7d22003e23cf417f1c003f77c7b4bc66d0f8897fe3870f12f10c93ca986e95cefa6f88001f1bf7da5f112faddf19b41fcf8f121035f9f87da9029e97c54c2a88fbbea7b47dbe380074afd078fc5000fddf1fc4, 0xed3687aff19f25d1faf00006f48bf7354041ffba7043dc36978981c0840001003677748ed0f19eb3693a3736f3fe47c973930fca79523bebfd6e910004f082be6f92001fcbd1417f2000010036e9f6978cd220858bc0e, 0x7d701010ba07547d0f9be1f94001fa3f54c4084003ab11a06c0001b3ba04348bf77fe0876878cda423bd7c09eceff202fa47ce993d83a403a040006ccd11b2c0e81d001b43c639b746ffdfbfaff924e5d03b23ec7cdf5faf, 0x7db00837fca0000436878cda4fb0ca9ddf94659e57acf521b9fc401f62fb0003ff801ea7e5000da1e33693a3737f29fffa9800989f6105738efe6191df28fb0006d0f19b4931ba47cd30e551a8806f39fb7ac03623bd77a4, 0x2067cdcf7cc000777e5bb2414f64bf20c79bf2c0011c766f04be77879ff2c0039a238ecd057a7f97e9c003abf97f2c003a6d90ea471bac744e68812a3f94131303cfef0f048e1387c9f2c003a6d90ea471bac734f0bd311e, 0x322043683a7f0fb4bc5070819e3603407354e6bdd9381e2f02087c2022044006c7d1604408800020fb1d3ed2f19e2826bfa7ff003c6f897cbe9ceefcb322829e83b335447201bbfde1f05d2b9d79afbc9ea0cf98f84c8800, 0x1ebb693a7da02380dbdd7d8074fbbf3f9a001cfbe1272fb000191020047c67acf53b49e7c0674e1b9f6195746e6fe5cc3351e57ca3dd241eb9d0011000e91ce105f96001e7ed2803d9e01bfd645ee60811d416e7df6000, 0x7ee043693a7da006c0eb9b73e654bfbd003a00008bf7da4e9f6808e322074903e5821f2fd23fc819d9cd43d3f54074000117efb49d3ed011c06cc8810738e81df96778065410ba34c4409e1fcd3ec839f9c1003be920601d, 0x64408ed4da1e3369010f5806c473f87a1023b3c047f8c5a083e741a991cfba4240658d43a0746fcd042a37a8f0cbe01d000644080117ee077c678ada1e1c383fc819e36039aa735eec9c6f01e2f01fdbc124204400011, 0x4c698be5cc39545ffd601b7f8fcd8b1a879af38907ae740044004c379efde01f956446a1f0bf22045fc00191023b536878cda4075e7bf7f521b9fc401ecf00d914107ce82d323e17484080fbf203a001e7bf73e8831f3902, 0x366abdd81d0013139ac913ba6b6428112c2b1969bc2322003661ba2fe0033f67cd00dc73ee7a6d94eb06e03c178c5c03f8988a0357889789cd6489dd35a76a2a811036936b581d000040c8811da9b43c66d203a655d1b9b, 0xa0e644dd1aa03a003674e737400367573322000b4ef8305d1b3f4d5d1938f72e4c8d19f34067acfadb327b71ca54e69d6850a0fe04be03c178c706efb288e4a7347f70007733d07b82e071ab5b2ff8593f5721106453fd6b, 0xa0e6b5698008350e6090a0175b40ed0008d19333d67eca4db5bdb75d0193dcbb78cfb88a9d6fbc1a2dc00169df060ba34d59c7b963464cd1939b3d67e16f9f33ee806d8dc727e52a734eb06b92d0a0b8283f803b85dbb27f, 0xdcb1a32668ccf59fa9b81d16edf3b4371b4dc0f01680cf978ced412e09aae9c61805c1404eed206214e0081d0005a77c182e8d35671ee58d0b4e9c61805c1404eed206214e00c1200139a6ae196f2a070c4e9aea0b8283f8, 0x2b92ba6322e45aaf1d9bd97a04ed6301103a000c14c42d3be3a34e3dcb1a32668c8ff9eb3f37ced0dc6d3703c05a00ed67cbc708f03e185013a0ddc802b7319252aa5795f98ebfb810b98d34dc3b4000b4ef8305d1a6ace3, 0x1f80237c1822d3d1b430f6ce06dcdac7fec04507a9302a938e6ace6dcba316f25c1fdcbcf728cc991a1a343ee713124c970463276a9efe03a76b2936d6f7a0327b97a739f611d3ac0f83701b92c30a0357ce8c2e6fa40960, 0xc8dd792ae445646cc9fa3bc21807423627098af1a01d82b0585e0b3da03f00060ac020cfae3f6a42cfd1954003a003430f6ce03f004169305be0da9b7e8cc723ff6003a4507ace69aa973462de5c5d43a1d1a0100033d67e, 0x6cd8b01a800d0fa0dba8350019301a832db6a979a24bdb5856ee8f0de7e77b91b8ddbe6f6f54e1f89f491efeaa20c80064c065b6f9a24bdb58541a8f0de6a97cef72371bb7cdedea9d2710c915deb938735dd33402331682, 0x8ff201b2481001b3b036b6d692000065ec2fa1340b7fcbb981c247f001ae308c550019c34b8f68240034b9da4aa003380fc1ec76800662cbc0cb4175e06ae65bcb88d098a9c23746d18ac7e000ebc0cba168706b80b4c385, 0x730511a7f66c34d85cc00082598b2f682ebd85f42698709a1f30b886cf86f31e2a6a0de8a262b6c5120001b914c2acddb648906e4006ce891120003ab1562ac00607c182864880075628450800824957410b184781f06455, 0xc2fa134c384d0f985c461bcc6d40a209f6c582b15b749ce00301412cc59792ae82ebce19cce60d0ee2dbc663c58d45cc619c94e0a2400082598b2f255d05d782c0a1a086e70144870ce6730687716de31664a7306e400363, 0x73398343b8b6cd98f17b516f14e781d73001aaf0cf04a7200273c12cc59792ae82ebd85f4247fd30281c2687cc2e230de636a13a700b74c5d92682538001b4451d0400027db160ac56dd2748004ab24609662cbda0baf448, 0xe03c08dae824ab04a40e5ecc506a0e49137339e9c38673398343b8b6cd98f17b516f14e7819b9001a37466d6d1db736c4a024bb776cededbf4be6dee03d295b70c96dc937f816824ab04b2f66290306a0e49137339e9c386, 0xed5d4005380a75cc006d2f194e0003a8da227a488004ab246246bec0f1564044800104b31682cbce1b3038bcc6e6743a556c8d9b03e2f6a2de29cf0392200346e8cdada3b6e6d89404976eed9ae7558f4a5692db9299ef5, 0x82598baf6847099870de82cbda1dc46636a11fd2ace9141805ba649c5741274800891a630bc12cc5d7b42384cc386f4165ed0ee2331b504ab1ff0668d9ce51209adf6c414315b746f584afac913075ceba87381f70400538, 0x3075ceba87381f91000448d31a1e09662ebda11c26d8d1b70674c13c89aaf5660b6d0deb15dc10011234c61782598baf6847099870da558ff83028504ae7913c8e440002ac2be077ee143bee44000ea04ed040011234c617, 0x935800a3ef88f57040068dd19b5b476dcdb128092edd373ba37fee9dd680faf6824ab04b2f66289185f4247fd30e1306687cc2e230de636a170608e44d02511b162b6e8deb091b9001aaf5660b6d0deb15e81000142fad04, 0xef355b6edc13720036c68edadb9773e00dbe4c2e0cdbd0600346f07d1db5b72ee7c01e7b461e94adb864b6e49bf707230772957040068de0fb9f476d6dcba3386e97b83250c1343e0dc6700000447c1f73ed6d1db8953b43, 0xc3e7b6ee834088d771343d0b9191194754f26929235001a3346a272952a342800db7b9f4668d3be8d51a800d0755a6dedfd060036e9e94adb8772552b83a0c006f8dbd37eab6e1b820034668dd1db5b6c6d9db86e783e83, 0xd59c5c0065ecfcd5b2a351e0a003038a6143863810005bc72e7eed8001b7c98482d0a000dce8dd0681030edd46ba338bb43e0bddb42d3390306a0e4e79d200273ce99ce00030ededbf54b7cee1ddd38f42800373a3773edb, 0x5dbd216f111405d27a5f51a2dce8c16ede9ccb392edf658003266516f6de1bae50c44df35960d6a3cd400668cf0e235b800d9da8f03606001aafaaeace2fad716eb816badf59e22c48d9716800d6a2904feb3c2dad40036b, 0xcf1889b1e7b001809b860fc58cb3b361a712da734523000d49ac619710e273bb2c0019bf0169ad38cb1b8651cf7a7b4fea1c0d48d76e8edadb677f74ce90b7976800cdfa6b4e602cffa7b4fea1c0dadf9ad23d1db5b7f6d9, 0xc1b865bd72500180b592e18ab2033d800c62e45ca65dcc148f1ab5b289ac9a7b51c1d86b06e196f548c0037e70397691800c62bb72ee606fae2e91eb7c6b9eca234fecd869b4aed001809b5766c70d4b06e19c42dddc4359, 0x2d84ae5074c000eaf643a61c8eb03606e815d2c006cea634c4006cc33666c006cc3ac758002e25bda3346c97e70a9ecf93134927e6f1ece920034333e681683a4000c04d8b3db51c1b865b7b68c7fd080060ec34d8b3db51, 0xd1980b4fea1c0d79f28e4c6b78c77aee254f67d8d13134937948f3c9ba3bceb50f9213b3a627b1dd382b5c7a9405b0f24a2a644ea70000d9d28a51000d9d38270000dada3b4668dc6380a6fd6d336cbac0531e967d3d3532]
private def sub_c_0_2 : List Nat := [0x2c2cba3f4a49a54f5166f03c9472b60f19480034369ad39a7b6cc56a35bb7939a726bd236b68e5c5a37a4a34e5b50098cb12a93039c4e09c00034369ad39a7a2b6d9a35bb7a472726a69fa4a34d1bc4b7c982dada39712de, 0xc62e45ade356fd380f728c92fbd77173854f67d8d13134927cf623b9b92a0b80f594937ce350f92138ba64a4001b30e31c6001a3346ca893f809bb27e50129112d3366accdf84a4001a3346c97dc5bd76b68e72380a57531, 0x1b5b4768cd1ae46484f02c23ba574a044b380006e2deba330ce796af80a6fd6d38ccba87d315d490adfd2d55934800686d1b15a8d6edd35a734f6d9e4e69c9af12e91be4c168e5c4b7b4669fd4381af3e4cc05945bde50, 0x4548a09bcaf26e0034368d8ad46b76e9ad39a7b6cf2734e4d789748df260b6b2e25bda330cb91cf2d5f4fea1c0d808f728c92fce153d9f6344c4d249f3d88ee540f59a49fa704c3a1cbb9f15681102160ccd2000e9842885, 0x4695018d1313492c66f0ef2a8961342919813777af3839675a87c905d541adfcaa558ab667dc22b04dec027b9bf5b51419bf12fdb697a426e00318e029bf5b4cdb3565d00df2404b0097d14000d19a375932e6954f602c09, 0x26fb7b902ae928a9f9325c3dd6858d131a6f2691d93700148f436d9dada39712ded1ae230ce02d35a734f69fd4381af3f35c62e473cb576a4d47266516f7941bb35bc6adfa2b51a305be776f48e4e4d4d3f1294934ba4f2d, 0x951b8f4664e9a7208db22800148f4369ad39a789bdea4b83f8f7729db24510230661527b76ace5936d09b800a47a1b4d69cd3da37462de5c44df9bf43e0cb2cc7db43189626f137000b8b4668da47a1b4d69cd3da3b6b6d9, 0x5f0bf17f31fb6d7e605abb5b0ceaefabb001625f10690c90662b00074c1903200074c1a4348009253c48334a0005574369ad39a7ba82cbe0dbf903919ea534f276e0ce5ccd0cca84f6000b4ef836dd1a7322a001b847a9e9, 0xe0cc21abde7c9980b28b7bca0d6f1ab7e7288a93defcdf59c67318a2e5b7ce5f573a275a8055022e8198d31891726a4859b1de963904f2694aecd4078a9363a08c16131b48fbb22a988a800550c04df318c565089d2add8e, 0x83b0966c09836db4a210d435e003431af39720ba018c829066210981a9b48d780074c3506a000d6410c228690d56c13d8007561a8350007561142280074c10c21800d0da6b4e69ed3fa870311940fbfba818f2aa8a12e2cb, 0xd35a734f69fd4381af3f35c62e473cb5b729c97a1137dfcc23a8706596554d7e8c5c56d15398c4b077fa0cd9df04dc00686d35a734f69fd438188ca07dfdd40c795545097165f066108ab716e34d0994efd6422e8193d9af, 0x611d43832cb2abd10d7f20df0970c7db4e76633709dfa01b8ce5ce6450002cdd956306bc00631c04bb5ca391a479ff4369ad39a7b4fea1c0cd6f1f5e7c999479ab7bcf0e230c937c1cd4b1c137000e230cb51cf780a91e86, 0x22e81a411b59a7bf37d49a0820037f3082abd43832cbe8881d3d9afdefb7b90041c9db824a537432104006fe611d43832cb2abd10d7ef731e81c8ce318288a08ba0684a263693a7da035832db6083d024d424432104006fe, 0xdeaa3397f45dada39712dec33c81a01a7a3567cc16ed6344c4d249f3d88ee7749e2e055063c14832263693a7da035843465a629086380014c1960f8c7000eac638650004677f308ea0557832cb31fd1020ef5dc4a9eda740, 0x3492c66f0efea8a477acdd3965545306587810400619c630520c898da4e9f680d610d1dac029c2aa00256f3de8bb676b68e5c5a33468fe3dd25d538c7e4f68776b1a262d0a9bc9a47631c004ade7ba37460fe3dd25d53f38, 0x26f9af18e027221079af23cbb981c5e3573185b32b4f713d9b0d36108200318b9126f9af3c388d0f86732e796a3acb03c808aa515a9660083cf746ae2e8ba3b6b6d995a31e9a7206804d4d3d1ae93cb4c16f9dda8d2a0131, 0x2aa8ab3461bd6edc325e516efc8f3038965831c20800cd780b9af23cbb981c2a2ac14511bab63c588a8006b2aeed4706e196ee8a800602c2d997593886a39d306e216dedddaab59d6fd9863b696d18fcaa800d9d89463800, 0x1c0b82e2dc0598b2f5c971998329b8bcac5570b8b64f68a85fe19704e0f24955000ea3688bf17e00316e0216cddd1527b000ea3b4a2a001809b8137723928aa8006fee5718b8f0824dc00041cfc10400137cd78c701041, 0x245bb3a7f02e0b8b701155cc7951c5e60cabac53de176ffd655da2a170b630caed17000368ba81b0bb40037c6e59256c0007502e05c00017a2f3252bb0014e05e8bd0018b7016ab16c9ed15619d6028b5727b000ea0510a2, 0xd562e1963617f2cb0003a80e8d84003a80a2cb0003a805e2e0000b816308f038a15dacb04f8ab6d6d87040a1000ea1a5361001e304eed0c0e27850e205da34da500074c34c69800d64bb4a209f6580035961d5da0033165e, 0xcfd9eb014808aa0c9be36ed739f73e6bb6d9a029d369c1baf5c932c00198b2f122cfd9eb4668d14307058c23c0ecb3014808aa0c9be36ed739f73e6bb6d9a029d369c1baf5c90a1000bb4a2b926af835b480084781c55f17, 0x9501dcbccd7905c4f42efca67b632f66214304458c23c0ecb1b5f17d56e63066185dad9311783ca98a9b88a100181f2f662659c5f55b6bcfcd730bf03c38dbfc1e63ca98a9bf385724ddf34398001acb03e236c8dbc00607, 0x8add7b412558251232f662c2fa123fe9870983343e61c37249c4663948d4322681288d8b15b746f58485080082304e73ca4001bf248492001a3b7bd529200037fefaeff158006dd46a6e74668d0c3e7b41a049d248b7367e, 0xd1be7bb9edc8f45a51a800d19a34509253348d7cf6dbbc52823d16914200346ef5bb9d611a800373a3450ee0dea45738f5830735c50800d19a351a8a1db492fb9758bc528101f6fc8c9e4838a10008d746edd143ba375a03, 0xc2edffacabbc428a9c9ad82aa00316e622ab98dc5b50cc0513588a44f788a69000e712be624cf000550ab48295e00050ed72148d774108c2a668f7a03373dc87ac56c8c7053ece68ac001711bf4f33662b000143b5c8568c, 0xc2ba37464953347bd01922383dd73f4a0edaa407a930adb33f2f6622aa2c611e07658e61b5f17c1986176eab6c988bc1e54c54dc4aa800d19a378643a8230e781155e0a55400155cc598dc5e60d639572a65ec5b80a6927b, 0xe983f07e000e981c038000e982e85d0002876b90a373a3346a35dd0669019ef92b854844562ab919711bf9b2a453def72875a640c1386f39caa800d19a3650219eda4c299c818230e673a7b00115850ed72148d774108, 0x14242b6be8dd185577ac95dd00233175ed08e1330e1bd0597b43b88cc6d423ff58ce3c208a9430aa8d61dc179ce9ec00235c03841b12bbc560ec300817f48d4006d1102204006d10c0180006d10760ec0005d0701f9fb235, 0xd1bd4ea76f9520000bc98f34f44d3d80014242b6be8dd185577ac95dd00233165eeb19c784115dc06e7af682c8d121711b3c2fa123fe989b2e1343a91cc2e230de636a09ee5021994a4c299a35877102739b90011234c617, 0xddb734984963d28126ea90001b837af2026aa415def2d1ab63a9da9df3b66a7290001a37796e0deb93b76a56ea7c8175d133dcb600064edebb813df0892e874f7746ddb3008a0f59baaec00135e41b837ae4edfc81f8a497, 0xdeb938194951cbba70ae8d3340232f6622aba0baf035732de5c4684c54e11ba368c560d4006e0dea48f7f7972aa0037a8e51ca0034668d14242b6b955deb254dca9057a2840064edebb813df0852144d03a1d3dd66346e72, 0x103f2977801f8003706f5c9dbb41aef7dbde6e8968dadc8678390a9400d4006f9dc1bd727035db4494856f43067e783d2f06a0037a835dd092c040fc2454b87146906a00376ef922bbd41aed7db7c1f2468ddb36941a800, 0xcd2e5056800d0d97b35137eb398c5680022bb837a8353b58a456eda24a42b4e98306a000ed035dc1bd7270fcd1bd6383e7292a2b50ef7c57b25c9a8ad0007681aef5ea66e07e731de43f0006f706bb837ae4e9739cb7424b, 0xa5fc8386ee95739cb83671f304566bf995c5a6fb775acd5a1819617c459b9caf5915b98d5835ef063f316635d57835c8eac2ab71194c3bf58bc5fced006ce9f691b90002ec5f6d22aa001d58be17c003675cf1f800056e6c, 0xebb81b1db65c16a52e32e90b2f91e26d210e6c4da0ca8a421c003ab10e21c00686cbd9a9c12b0cde2b5b79da6a2ac000686cbdd6b357837059bced0ad56000355e19d58d94ed00006ba5f27125dc042952ef53061877a707, 0xd98688d10003720d552925215bd338915d2f93b7aee030618783d2fe419cb835133ddc34d9f995c45e74794add2ae7b1f989ae154a3e9bd0d98b2f75acd40cb31b7e7179bb37f03cd8df3b5e2ac0eac5b062bc69e85c9b6c, 0xda0fdc3c98b000fe602aec34536cc580006bc3552925215bd338915d2f93b7aee030618783d2fe419cb835133dc6cfccae22f3a3d344d7d0d98bad1b956198c43b7eadb9bb37f036f98a958b257f2bb26d98b34501443800, 0xb9bc3738915a267b8d9f995c45e747a68295ba55cf639ae154a3e9bd0d98bad03256198dbf38bcdd9bf30703cd9d95c3b7cc54d8192e2bc69e85c9b6c689d7703365ceb9e5ba358af37414aac33160d95aa63da4f95d3af1, 0xd1e9a043dcd31785f1166e72b987ac8ad728e1331b236bd868d88fc3698b31ab75722d173b358af574530887001b3ab79b4000df306b516a5ac970e1a7086c400035d2f93892ee0214a977a9830c3bd383d2fe419cb83087, 0x22400386af6d2ebef6baa5dc1bd72768d6499c64aca0e0cae48979a2240037af31e303f000035e1ba5f4df6e367a1b3165eeb4a9735115dc1bd72703224a428a5183de8187cce71e0f9c9716e9a5fc195cf20a27d8cf7179, 0x5968a4030005c4b39a159c5620010ea19dbdc829b9b9000a412e706dc1bcb46f53dbcbafcda5610e003706f506ba5d5288722462ccd18306a0037addcf33a34c580054ba5f86ef5c9db5d7daf61f9a34894950aaaf55cf9a, 0xc31999a8b847138915d800cbce332037ccc1988d8e0d6fab61a961cc0ebb4a2b5c5f60032f6416a2b6000662cbd90731b7c717c0f206616ff99dc2b87c44aec002cbe0cc237f72068166d5880000fc180293092cac4032de, 0x43a8676b1b9b2a01b90d124ac9738427b26b2a08a4dd562aef3165e065c0f0164fc80dedc6386ca4c8f21e226f2dd1c28c7cd0d7782633d56d5dc867664a00381e02cc2d7b1638171797591800cc59795db8c5f7981c1383, 0xc9c21f3921d433b58dcd9500dc86892564b9c213d9359504526eab1cc5978192bb64adf328b76c82ded96617c44e317db88c84e0dc261a6a5aaf82631720dc33cb25000dd5bc6226580001a80500ea437af06dc193843e72, 0x37365403512e429589aca822937558e6264ab6327b7b64790f07b5000c00359662064df328ad86f6d172134f5b000355b44b4cdf381e02e09864ed37a18ed140064cca583701b7bc09839b03440000d402807521bd7836e0, 0x5200002b879068fdcc5800d19a376b68e225c1e5052f24a4480068ed19b5b46c94e0db94c11dfed55a697f1922400346f07dea28552e97d1844a4a98bdd00d400032c9dbd77003500a01f8427b521c192e087ce5b590ca1d, 0xeba5130098b64b149bf4566bcd731662e6f6c940066ccd2e522b000d0d98b2f75acd59bb37e17cd8e09bee347278cdb2b4f73171a290007500d9cc000750165a78005201f1fd03764a0036883706e0036887c0f80036885a, 0xcdb9bdcace9000e98578af001303ad611c03842820976b4dab55e6cc1dab38bf04a7334b17e3e3b4da1b86769c0003688999a400343662eb59ab15e2e6fad73364c00011a45fe11c2541240800da22ea34800d0d98bad66a, 0x9c02b4a266ecd8df5ad62b9c000240cc09c02be78d1ca08daf03ce00014128e51c000ea28e51c001e3368607d65ad35c614d6c27b0451c001d6b356abd59c5f03897c76d69b566c9d383b1f395a73349c89da6d19da78800, 0x168000034e0d19bd74bee04f7c34d99155c5a1b3165eeb59ab010ad2882f45866ecdf83f18e17cd8e0a78d73196df5ad66370f43e619b289c2c00052389d138003a7da5e329180075632c65800a7026a78800d0d98bad481, 0x8350ee0b4e01606cb0be6cecb4b55837d89cd8278e63cc18cdc3b867259e058000d0d98bad617cd9d955837d89d3c731e60c68e1dc9e33cf2d9696800cdf9adca44e001a1b3175acd59b9ae37e6bd8d7178b43640029c0b4, 0x64935e4b9123dda3d340b0d7daccd871bd473b75b594d7013c282a6adaa2d4556706a003661b036000050e97debb8152e8dce20d48511524a60e6b912b9c18783855649ba55ef0d57251cd98065c5a1b3165eeb59ab46325, 0x9e0001af7ed19a34ef8a1e1ab8952e97f0537ee7761295d35347069bd25cbc8b0001af8398558161c8003a60e4154000a1e1ba5f4dae2d0d98b2f2a5eb59ab4668ddc1bd48a806ce3c1cd9a7b06a4948514add2154c1abd, 0xdd91eb8eee83838561d04f001a1b3165ecd4298526aace86c145f65560d4331a8b00185f39b8f516001c7b5c6ff8c4d8000d7c0d746f6a143c35712a5d2fa305884f0a077fbf07264860da1cd7b9c2c3a6a68224692acf20, 0xcbdd6b350a651651300ea56d6d705aea7c119b311ea86a313b54e33d54e4b3a28b00029b43662eb429311e22ed8ac331b8b6fd9bb81e6c16cd685fe2b5160001a8a1e1ba5f4de86cc5d6b46f1bd47a93536a8d5213e08a8b, 0xdd07070ac3a516293112b0cc6e2dbf66ecdfc0f360b66b58af1a0bf726e37152a657a001d442154c00145e86cc5d6b35144c03a945aea7c45aa1580a5d5398e34eaa6fd3031de6f15ce4b19a8b000ea3688ae15c00343662, 0x5c044fbef917ee44c006ce8f71ec00538f49590002975154ca391d53d720aac8f83d6002a4b9fab2002a4c728e4003c654900148dd25320014e06552d0014e055421001a341ac1109e28786e97d37a1b3175ad191eb8ec1b, 0xc66e373ab65eccd6296f036ef97b30386c47dab86ae254ba5e1c46add0704f59137c41e394515df3c1819d52dfd70d53f3292e7b889800143c34dfc21eb5a1b3137ecddc0dc5e6006ab8b2f68deb9592819cf39340245c7b, 0x56198dc5b7ecdd9bf81e6c6b58d1c9b8dc66d7d5342116d8bf8a913dc5d35341df39f35c585ceec3d70c670606770c8980037e707479cf001a3050f5ad1a0d60889f8ae13f11686cc4ac331b7ecddd95c5e6c6b58d337b93, 0xa738231ac5272340d700000ae0d2e2503000ea053c52001a5f83686cc5d6b31b7ecdd9bf0be6c14b148572903d60df19dc7726b80006d11507ac000a1d2e0d55eeece1a51ca510ad1b04427ae2d0d98952f5acd5a3052622, 0x1ab9da2bc6a6b11fa712961f536609ed62e759eb4000d19a3700ca129f59c003ab1aa3540004f2880d450f0d5c5a1b3165e54bd6b4be6ad19a377174d4d077ce7cd716173bb098ce0cb815838c70585f11660cdfe0dc5b5e, 0x1f253a6cc13dac5ce50d6e001b30e29c5001b4469d6c00028786835d2fa6c27e8d822af776113516a94852e08706ff8ae01288b8b43662cbdd6b3568c560e31c1617c4598337b5c709e0dc5b5e18f4e704635c5f149c89c6, 0x5c10e38a944d0d98b2f75acd5a32b4663716dfb3066ecdf85f3676514ae19c3d6c8af1aab7633724e4f1a6773d75a0000a1eb5a341ac1109e5134beec14b5b3869bf214b8300ae2d18d81b2e2bc68715c9e796b13863ea95, 0x8a58d46a8797231a937d77b20c6abc000d9d5e2bb800289d6b43608adf98d58783c455bc00686cc597bad66a716dfb3066ecdee330be6cc66295c33927278d33b9ebade0001a8a1e1ba5f4d84fd1b0455eeec226a2d5290a, 0x70ed96b63600f715e3562bc688f5389c5726e36c93e5ceb9e58d6d31bc1a5ac53c78d5e54bbe222600368f8daf2003688de1bc001d30de1bc001d407b0f6001b5e07d2fc8397f0d543a1b2f66acc6ac1c1351c2f9be9cb5e, 0xa780029c0ac57a00355e0bd5bac11e80009e0d746f6a143c374be9b5c5a1b312a5eb5a3208abd21451f7611328980545f155c10e3741bf3835a37cefa3bea8797d1554f37b9049a40f5bebc38b6fd9833766fc2f9b3b28a5, 0xb1200291c74af40029c0bbad0000279446d781f0091306a28743662cbdd6b4bb8b6fd9833766f719ac70bf03cd9d95b062bc68dedc6e2fc7625d1ef1fa08af69e6a2e3b4f000035d1bda850aa5e1a428a3e440c22c210175, 0xdc4a9e1182e9bed0dfc72f93406d11d2fe415dd37981ada758d11a3e96f30d1800c5f5a1bdefadac7e6b19bf38d365342949c55e9501f90015a1bd835143c35712a5d2fa363d21ce3bba0df9c6df5b5b0ace29b2a595057a, 0x9c53b3979f9000a53d75638c4418b9d7a9043e87d000a4718a31000a46e82b1800a469bd4a000748e708326f00028786ae254ba5f4668d34677f7e8b09af73a1df06a06630d1800c2e1401ae8ded428552f5ad2f9ab86e8c, 0x840186bb800a782874366356185c27944cd5979c166f6bd8d73138ccc1889c20c77239d9ac36bc0e44f00e2f6db8ec4bb756f713828035e1ab8952f5ad2fa36b40d5b12428a51473f268f739bf38271a0b4198fcb82b38fa, 0x37fbea0b43d1f74f000504a3924703b5cc2edbdb2374c4d4700004fc0251089835143a1b2f2a5cd5c3746b6bc0f4f331ab070585f37b5ec5f8d5bdb6d9818ec4b9f915d5de3d21c37fbea0b43d1f67e40010a28f058ba9bf, 0xd18513009f9c114729e0506a398f19b8b6fcd5b3066ec2fc0fb2b8670fc7eb9e783bfdfbbef919e3911fbc7a9af5dc2b9f90000d450e86cc4a973570dd1b81c55b5cc2f9b3b2ab06ded9227663c66e15c96789e35de3d21c, 0xcc4df856b5ec6ae4731ab054a184d19a3001a1b3165eeb54f33737e15b98f56351d5764000686cc5d6b0be6c560df62735ac678d1c9d3c00181e9e455d6d154006bed694f00011309e0d746f6a143a1b3165e54bd6b3570d, 0xa3eacee88000a00cee3efda2a0b83c079803d2ee8000efaf320081005d724c1873b9e002a4dc9b92001fc3e432a989d1dc90014e3b3dc7000e51d88fa78f592ca3fd7f96dadf80075612adb000a701baca0001439bbad686, 0xe1ba32e82b38b4acc005c7b28aceefdb6ba2fdd07de27a6acc0053811d788005947f16f439f4ba5f77193bd381a83eef800a70c8aee000f19b480d88e8116f400594d0d97b355638c448519dd1b7b49959ab30016d8173ff, 0xcc59b9bf0ad6bd8d731ab0cc213f1138418ee473b358cd4d7317b73728354898503f20d746f6ae1ab8952e97ad16248514a28e68f73ee837e704e347e29f6fee3dcf567beb6b4d94d13894b2a0af4acc004c0d0d97849050, 0xb9f214e401700148e2a5d100148dce15e000e52619ce8fd22ca8c8539173cac958ac774646fae2bcee1db81702e003446ca02e05c005238697440054973773c006cc39c73800035143c3746c7a21451cd19a3000287ad686, 0x295208af971b9e74079800a47f2ce8000a92e8cb880039074242c8d2be57c000f32b31b6e7d59df45c62d0f300057a99092d19a36458f32b30f2acef9df477e2d02e47349a930007290644b8172bd744e61d69171f8ac951, 0x90a544b0c2c2ae00291c318580034668d82d0f04bef93bea9c174c92be000898a1e1b9ab370ad6b8d7b1784f5678405e9a337f0584be97383ba373b95d0d97bad6626fd98da8e0d5619844903554ba369915ea4c73079c2c, 0xac7188b3159294546428f300013c1a8a1eb5a3346a1c94c868ac800143c345e9a337f22f4b9c1eb5a1b3166e6fc2b5af63572398d5866109f889c26766e79a9cae5e6a38369cb5c72835449035d1a55cac9582be3c8b89c8, 0x72b979a8e0d1aa7e41ae8d29451c0b8f314805c000a1d2e44f3566e15ad71af62f09eacf080bd34670773f5ad0d989bf635cc6ac330e2270831dc8e766b0dcdcae5e6a3835ca0d53f20d7468f398673a3f157b9f564e4180, 0x18f9d9b9b585678405e9a3dcfba0df9c102e8730a908dad3647d9571e7388524c33ad7440b80052ca82bd1570002874b913cd59b856b5c6bd8bc27ab3c202f4d19c1e1a6ffad686cc4dfb1ae635619871138418ee473b358, 0x2f85fb2d732b277fbf15f306c923d0b09afc18a518c34844bb1f2002e00039d7581e57c000f305d004ac800a700c4798003f244c27835143c3571686cc4a97ad697cd59bb308d56fc2b5ca35ecc6d7317e35560e4711384, 0x9f156c816122605e82035d0d98952f5ae1ba35bf0ad8acd7b31e61a738bf1aab0712e4463e769a4dce600a9aef1e90e1bfdf505a1e8fb390003688a91520033535f6d79bc5696100044c1ae8ded428786ae254ba5f46050, 0x704df5ad663cc18af1a6b170f205c9a3decc869ac4d2cf2acceff7e85935fb0c3b7300cc2b017000ea02b0560000d450aa5d2fc37739bf383a88a5147aef0662942c0000b8184005660036883006000368852434000509f9, 0x594df965000750b2965000da3e2cfc800751e38e4000d7d1548980016308e2a8b100028786835e1ca9d2bae2d194bfa3e00b3813c00035143a1b3165e54bd6b3568cd1a13c899f98aa142c8017a087233766fc2fc0f36765, 0xe1c13f95e0054ec6a8b9ece35a5f7368cd1b2801aa57ddc6df4daa5eb46da410b18350521c0a4227640b0f1bc44b28528b6c042c4000a1e1ba5f4dd902c3c6c5275ce1ca9c1ae86cc597bad0a98a4d3f121c83f2d46ece63, 0xcd405f7c1822d3c38278b1c0da8fb11b684781db5b5cc1185fb2d1cae63cebabfb02e00050f0dd2fa6c58ea302e5a77c182e1c13f95e0054ec6a8b9ece35b9b466ee36e0d552e8d8350521c28b36c000508172d3be386982, 0xc2fd95b5e08c2205c58d1c36c91400573defbf01a8a154bc37712521e6d0dfd99aaeb5a4db000143a5ca368edefbf01af0d5c4a974668de1c60b83245e499224ba07f3524a9790a635256aa6e84d193458800143c374be9b, 0x8470de0a70c4ae5878da8b14988958663716dfb3766fe079b05b35ac68e4dc6aa602e002c856fd4695c000a1d2e0d552817e1a2c5296e2686704c1146df9a375f607226511b5a4586f052b7a4500044f5f1441439ab03b5c, 0x640d74366254bd6b46ef83045a4dbf0e874a9d2904f635cae8be003d9c6a1c0b5c44ac331b8b6fd9bb37f03cd82f1b0469c567b000035143c374be9bd0d98952f5ad19a340befcdee51858ee24a4d0cc119a38324ab4a45, 0x3ca003468a1d2e0d4e0c3adcfc374d817edc0cb4366254bd6b4609f14988958663716dfb3766fe079b1be35ac578d0e2b6c726a985e52da6457a354575323e4b8c72826794ba2452e8002a4c6048a00050f0dd2fa6c0bf6e, 0x9c453d4b0fa9b32876b28b00028786e97d360d61baa59be5d30368d3830e8cd6e72c381c0b832d0d98bad68c8a42b8f2e17cd9d955837d89d5b331e60c56e1e34f0be191aa2bc90adc91400686cc597bad66ea72df9a8e63, 0x86f37f739c18745d30324514aa2f1114a16b06d22800143c374be9bc0da341aaa59be7061d1bf335b9e1b817edc0c971686cc5d6b3568c14aaf70be22cdd9846ab8416adf9ca0c7e17c3235635c59241c8b7b38d9d9ac47e, 0xe5fa6c0bf6e065a1b312a5eb59a958663716dfb3062bc699bb37b878d2db3367651af0e235457726704ba1c5ceb9e46f3589113aca70f994304cb9a8b000ea06b8d7000eac6b8d700028786e97d3605fb703206aa974668d, 0x2e90e0ba000df5be74366254bd6b0be22cdc2d5bf0ad8715e37451559400050e9706a7b122efadf9d9346c112c381e2928bc2f9b8f28ad516003469ec06a9177e41115c2874befaec914b86e8c3bea9f7ca1c28f2691194a, 0x39e9140068dd19c33858a1eb427c0b83206aa978686188bbf4ea973066579d894e48a00050f0ddf060b871ec00028786e97d3605fb703206aa974668d3d89177cefcdf477e08f6a439d915394793488d45aca14b808a20bc, 0x3d873e3d245dd85d000174dc42c41a9ecefda36088a1e1ba5f4d817edda19700a448b88b31ab048a00050f5ad0d989bf66fcdd9b1c5b60c68e4f15817064db381e8cd1a5d3711dfe1a9a34bf4d5c427d530bce2b15d22f1a, 0x1a3346c118345a5650004af5bf038a414d88d2b80006a2874bf0dd18a2cc11693d894b7776451600050e9706bbb152e8d48bb8a1d64d382a2c000a1d2e0d78e8b1d4491400035143c3571697d19a34ba6e2e9a9a0ef8b1, 0xb21821a8e63c54df9be66ee07154000a102f0c70397406aa9786efcdee2c5296e284660a6fd693349480016151785f81ab06f98aa18800cd59b9ae0ad51600050f0dd2fa6c0bf6e06a5d145a57595bf058a52dc460a1b974, 0xc578d1c3b6ccf18edac472ecd82e468002e82840bc31c0e1401aaa5d2fa3346d04e3e2f2b99df1627b0aff6aefc60d9243b9ae44baec720000d450f0d5c4a9746d778f4870dfefadad3660b0fb8c000218e07d0d98b2f75a, 0x711241bd9c6c45299ac4e26eb348abd6fade0029c56eade0029309ac375b8003a71adb4293000d9d84e53000c7b9ddb44900002840bf0dd2fa6fb74558620cb43662cbdd6b3566ecdf85f81e6cecae09be3766fad8331e60, 0x6fd98f2f6078ac2b4f2b8812fa6fb74559200c9af62c6f6e5335395cc26c6534d26a382c492a58db5bce7cd951fbf8b8d0c394a3c0070d4d10c7038978aa0cb43662cbdd6b3537e15b159ca35ecc6795cae61c6b8b1581b1, 0x4a5180ba0a102f0c74375acc581c4bc8d6fd98f2f45615a795c470dd2fa6fb74559200c9af62c6f6e5335395cc26c6534d20a00d57168cd1a68cdf9c151fbe4efaa1e5ea9c174deb71bf947800d2e707869bf863a1bad662, 0x3bfdfa167619aee601985651e001d414528a003c66d013a27b039456d65140025214205f86e97d37dba2ac31c0e5d019686cc597bad66a8c025e46b7e15b159ca35ecc6795cae61c6b8b0d8b88920dee534d251e2d05a000, 0x2b257ceff7e64860f830b09af738c61a4225687900b000028737617d0d9ab2f66f70598fad662cd8df73038702fc374be9bedd155b0634e06df246b9286381cba097eca2d12905006aa974668d28b82ca27666b086b3cab3, 0x12f4138f8a51627b122d7751e00019686cc5d68aae6ecdfc0f360bc6fad8234e2b2aa00218e07065a1b3165eeb4df856c566bd98f163512ab82caa80006ba352976a2e82840bc31c0e14386ae254ba5f4666ec2fd9547d73, 0x6d985fb297486381c2803554ba3346aa6ae6564aff7df2277cf6324ed5df81998391b35c3c112224003675d291a00050f5ad0d98b3637d89c05f86e97d37dba2ab60c560cb1a36cc2eac3306b1e070c70397454b81b1da3d, 0x2840bc31c0e5d30be8656198fad662cd8df730387e06ddbb2c4ee1ba5f4df6e8aad831a37c51f1cb05f666b19e04b9128c1be0c11693d813e11912000a3c50e6c89dd6b436626fa05f86e97d37dba2ab60c68e4f15832, 0x5c518029097dfd7148900086ed627138bc58dcdbecd35c53654b2a00a4e9c6a4740a4001c5ed289fe30e76d078c1482900014205f86e97d37dba2a97486381c28617e079b3b2b7c89cd8147c72c17d98890b136c869598b1, 0xdf2d0eb49bf38d388897558a455cc5cd92240000b832143d6b436621639b9bf0ad6bd8b01aaa5dc4d0ce370d37fa5f836f986381cba02e54fa6fb76635618885ae613cae271ab91cecdedca66a72b978d8ca671094849050, 0x5c4a974668d149d56295892ae528a7cd91f5b5a509b60000d746a52ed42840bc31c0e5d211ee2065d6b436621639b9bf0ad6bd8b1bdb94cd4e572f661cc66c6536353cae2558391cecd6386e97d37dbb110b56a3155712a5, 0x9bfb9cdf9c138d1fa711b68c01484bcd21a5bf8abdc539e97069000a703486900002e0c850f5ad0d98858e6e6fc2b5af62c6f6e5335395cbd987319b194d8d618e073cae2558391cecd6386e97d37dbb110b56a294a2a835, 0xcd4e572f1b194c141710979a56e0d1efe3833794780014205e18e072e80bb86aa7dc40cbad686cc42c73737e15ad7b1637b7299a9cae5ecc398cd8ca6c6a795c4ab07239d9ac697d37dbb110b57109484905006ab8952e8d, 0xe5e870a514793488d47c60149d56291a338271a3f4ecace3e869000143c35538d2df44492903543851e4d175d2fcbd5081786381cba02e065a6fb7686eb598858e6e6fd98d5862216b984569e5712d7b1ab91ced8b1bdb94, 0x9485081786381cba4231a5be0c116909e348000a1e1aa9f71017065d6b436621639b9bf0ad6bd8b1bdb94cd4e572f661cc66c65363586381cf2b89560e473b358d2fa6fb76226ea2d5a8a528aa5d01aaa5d1a448696fa, 0x48a52929035efda33469df02e0cbad686cc42c73737e15ad7b1637b7299a9cae5ecc398cd8ca6c6b0c7039e5712ac1c8e766b1c374df6ec44dd45a974124b8952c94ec3b590eee737e704e34979b31f92e2689d8148db052, 0xa5c1a4b9ee2f29481af7e3be05c1975ad0d98858e6e6fc2b5af62c6f6e5335395cbd987319b194d8d618e073cae2558391cecd6386e9bedd889ba8b56a3154ba2e254a293aac525c068ce31cf9d855c89000143a5c691ec, 0x54bd6b3568cd1a2c737395cc2df856b946bd98cf2e35c58ac0d8b88712e45bde2294d9d85a8d23be7b122f7eed45282970692e81cbc9eee6444a3043b12f348df983b8b432db073b9204029000143a5f460d2d1a7b12294a, 0x7299a9cae5e363299ac38e1680d746a52ed5c374be9bedd154aa8522e8141712a51aa68ec4ee7dd06fce09c629451e3f41929e25edfe3bba1beb6b56f9b2148002522e82840bc31c0e14386e97d37db8190355c5a1b3165e]
private def sub_c_0_3 : List Nat := [0x728d7b319e572b9871ae2c5606c5c4b916f729b3b0529a4869599dfefd0b3b0cd7730d3dfc8b11a50381a800da2ea0480d2000ea3c78b1000287ad686cc42c1bf45615ad7b1ab91cc6ac33081786381cf2b89cec0cb1637b, 0xe37983113840a4000cd017307bd827800d7c0d41a800e37a8cb0d9006a000508172e90c703a5206bbe0c11693d813e1181700094850817e1ba5f4df6e8aa5d218e070a00c81ae86cc597952f5acd5a33468b4160df856c56, 0x1422c05a414ec42945a9c5ad8d3e354e152ea65f50de9f85d0c1800da3e1cba000df5b5a69912001052088a4168002824f114b0645800054a668856f4925b9f74203dd3c36bbc119e341050800d0d98b2f66ac2e31d45b7f, 0x169d885a84f63405c891838d5be550f2f4e34579007bb2460c0068601466b73ee8407ba669efe54a42b7a492e1a51ca51bf383a6f3175aecd81158663716dfb30634cdd9bf58b87e079b3b2b8d7278ccb0b6547b81f3ae79, 0x4d1cc28fca18ae77f8317339fc5103cfc9f2c3050800eb5a1b3100ae1ba6c292b0cc6dfb3766cecdd9781b8bcc1ac737e347278cd1e961c0ee1db2e79142528e099add1b9f74aa5215bd0df94716105052d6c71b9d649203, 0x1600034300ae1ba6c292b0cc798bad37ecddd95a866ce06e2f30387d639bd5299a215bd249147295b9f74203dd26fce0817c09d9b1a38d7278ccb0b6547b81f3ae791422c05a414ec42945a9c56e95b23e94e307b8b71f4d, 0x6a0285ad360289d8a2ae33c10e4b3c0b54af0520cd1c9e228400686cbc02b86e9b0a598958663717981c3387cd5d69bf66fcdd9b050b60c66e4b3c7656a0d6b042a533442b7a492dcfba101ee9aef046788b016a001d4098, 0xcc19bcc1b923460034365ecd4e31bfe63c2fd95c33879e39e0c1800d0d97bad66a56185f11137f07ab3558b5000a94cd10ade9c34a3e8601452b746e7dd26fce0e9bcc597bad66a0a4ac331b8b6fd9833766f70ce1f36765, 0xc202f400147215b6892c92aef064521ec0005873566ecdf9b1c93936c18f4db00006ba1b3175a4ae2d731e336fd9ba9e6088286c6489b1001a1b2f75acd495e0c9a3cc6ac30be2226fe0f566ab36200343662eb59a9c5b7e, 0x13ee5269f7a9c5d714a0fa39cec67727151af89478000661e28af1e4e200374a03225be797d159ac1e43c6fee973d529000dc5b8d345f23bf3667a86848a0029c0680d0000856da24b248aacc017a2a669577438002b40bd, 0x13ed61ca01738c915294e251e55d4780002fc34df99add1b9f74a0354a42b7a686015a6ce094a28e284d89b615b159af75acc4dfb1ae61cc6587039e5712d95c8e766b00d7111ec9242d26962c38c9163f14f6a582db921c, 0x54c55c006ce9f6a98001c63938415000072930ceb5d152c0038699adcfba101e86015a6c1a9c137fba4a514754a42b7a0a13626d856f5acc4dfa2b35ec5998f30b52c16587039e5712d971ab91cecdca49622168870f64d2, 0xeb5989bf6638ad985a960b2c381cf2b896cad7b1ab91cecdc9ac035c458b1ca49240605c4f9ec1482d26921c51ea5922a522aea810e000c4534fbd6fe0afd715355c540a363f4e29dca50e72a0000a84abcd39c5bf82baa0, 0x8fd300a78ae51e2f5706e2dc7cc28fca1e0c0d07d71478e81eca30c438003675ae6180023f394224b807d4ec9c5cbd700009432c90a2e00014e06b28f001a180570dd36704df99add1b9f7494a28ea94856f41426c4db0ad, 0xa3f287830341f5c51e3a07b28c3170000d0c02b86e9b3826fccd6e8dcfba4a514754a42b7a0a136258703c924060d73175a02e6d856c566bcdf9ca6613cb8b31ae636a4e25b2b8e72382f116766b0dc90e762c76719bab71, 0xdd1b9f7494a28ea94856f41426c4b0e073cae25b2b91cecdcdac035c44e39ca49240605d478bd5c07b0522968fc914aba529a7de9504e2eb853d4a0fa39cec67727151af887d00017b889ca76238cdd63f14f5c1b8b71f30, 0xc7d9e31de746c655c00686015c374d9c137e66b746e7dd2528a3aa5215bd0509b12c381f3175a15b159af37ecc27971ae63712d95c8e761f514a0a4199a43e80075ad0d989bf0ad8acd7b16635cc398c0570dd36704df99a, 0x38b4c8af0f952ea554cef17c4fa8e65dc344bb122df722c003c66d20dde9122a45001b3ab0245001a1b2f66acdf9b9c166ccd397dbe9cccc13b9471cc001a180575ae1bbe550f2f4dd45790078b1e7b00041483225ce7000, 0xe6147ceff0606673f8a06640f6b6b275cf23df6a94030f0198003ab0cc1980075a13f9bb36686cc4df737b60c68e3715e6acbce0b31e17e1aa9427b1a335bd373ee8407ba4df80a383a6c1a8172251a8f64d3ef5d708b37b, 0x2e68167c9a2001a180570dd36704df99add1b9f7494a28ea94856f41426c50e0facdd85f3565ecdee0b31f5acc59b1bee6070fd95b06346b19e4b0e0771ae18ab9ce8a5c0c5b365c0c291bba0306a05c4b916dc5b8fa6a68, 0x37e66b746e7dd2528a3aa5215bd0509b14383eb37617cd597b37b82cc7d6b3166c6fb981c3f656c18d1ac6792c381dc6b862ae73a2970316cd97030a413eddc1a81722db8b71f30a3e77e2bf06067c5103dadeb95483c3ce, 0x428abe69f7adfdd70f725cb5b27c19a714b1495f12543131043300002fd7f97efe9ac8140002e1e673cf6000a71e80e7800dc5b8f9851fe0c0cf8a207b5b593ae1cc7cf3e5361d5a647300053860e73000686015c374d9c1, 0xb20318000a154a668856f409fc34a3e8601452b73ee8407ba4df9c1d360d73165eeb59a80b9b12c381d0e0facdd9bf0be6cecae09beb60cc79831a38670ed61c6e792aed97031ce149148630663441ceba9cc2247b133a05, 0xeb5a1b3137dcd8354c4e07cbdc350a211424f72a19a27bec9cd8800a47170d1000d0d98bad23246d188c4800d0d98bad4d2922318b0e0712f8f47d6636fd9bb37e6c6c03e800161d0d97b35382c32e22480fa00115704113, 0x22516ae39cc40af590e6f94651b5291e83d000291c6f4a40037cab89a6ffd77232001ea502d64398fde8acc965247d08a1c0014e108a11000e9f683f97cb040473e37ee98108800f19b4825f677f8814005380967300066a, 0x3ca355af2b071124316635c44dcdcb0bdc77168c49b14cea9c173d07f08cd1cc623d1022ee3ce2b1be6369e726e0037102eef5021e828dbb879df81e700147e8a82e54fc81e84c9bc88e56655998c560ac000ab3ea774a03, 0x33442b7a492dd1b9f74a030cd04786d77d0c02b4d83526e2d731e333464dc00017335ba373ee94064495290ade924833411e1b5dc5084f63451f4300a383a6c1ae62cbdd6b35161c0e24839897307981beb8bcd93a731937, 0x54a42827c92de8284335778223e89b9582c22d731e33346198006e2dc677f86a68d0c02ba6b1acc597bad66ac0e24839897307981beb8bcd93a731b9515ad79a8e19c58e205e958b2361390158001b8d331df8da560002a5, 0x86e5544b983cc0df7364e93642b4d880006ba1b3165eeb59ab868b58ab98f19b8b6fd9833766fc2f4f1c938770c513b16781430dc9b9a33120021ec161f64dc000ab57b8ef17b6d142000cd6e7dd080f74e86015c374d835, 0xe1ba6cdf98936258703c98383de92e0fedfc0d73165e54bd6b3560215b81b3766f36dd73ae833c2f9b3b2b82ad2df5b0663de7983b363470ee19c6b58cf255dbb897169052d68b654e45ae1af616c000b0e07d0d98bad41e, 0x930707bd25c3dc3fb7f2a53622d82b98b068af6b4ef39408508b63e1b58efae0337f82d8005381b4368003a61b4368000db12f05052b0c54f7124f91722c001d58db1b60037399add1ba5018662118540b9124e7a3b4300a, 0x7a0b4497800d9d308f4000a9319cf38002c381f3570d3cae3db2b0c54f7124f917362000b0f5ac7d8edcb38ec7b9bb37b60cd855c0075c066ff08b000d0c02b86e9b37e66b746e7dd280c33108c2a05d39e8e31258703912, 0xec455cd8e17cd915897b656fa6db1ae79cc0e1c8b000e1bbce50214bc406d8d161c0fa1b3165eeb59ab0bf03cd915bb2ab06ca2962737d6c06db31c1483279f30634c56abcf66b16b07165853d47b1f5a092f4305768f1e8, 0xa8addd09cb0a7a4bd8c92e340ec4bd832c254f90c0b6000575bd9c5afaa50f8c931f645e7750f51c914bd800d985ecae800a9319097800e1ba389b989d0c02bbd25c3dc3fb7f112cc5d682b98b068af6b4bf7de72810a116, 0xcc6680ba73d1dba501e152252634300a382423bd0fedfdc34dfe9b06b98b2f2a5eb59a8c4961c0e2d89b916c042b70366ecde6da10f5ceba0cf0be6cecae0ab4bf66fad8331ef363577330766c698ae96ca070ed610a679, 0xc2ed95c3e7925e0034300ae1ba6f73ee833405c33273d1dba501e152252605b056ec40d4a21c1211de92e0fedfca973545518c95e8e414de7bd2a6d695eca9d9292e0000cc8b607b20e602b0560000cfae21b22c00373ee8, 0x2f6001d43b03d0000c5b9d3ce000c5ba5362001d3ed03160033735e31200097e86cc5d6b0be6c8add95b2b7d36d8d315b966b07173acfc6e85ec00686cbd9a897e63c6aac1c1617cded7897800d0d98bad38b6fd983371b6, 0x6fa3e7300f9000e33588f9001a1b3165eeb59a9a8d04cc6e2dbf634c579bb37c6938b85f367651af09e353589c31f47c8d7001b47c2a13001a18056fecc5d69a78ae730fe5ff0b11a45d0bde6e312dfb161c636279fd81e8, 0x6fce38ed4522af8b064852828739bd9c64243e87dd7c3632c29eaa2b063c8d04411ae003688f21e4001d3ed2f16faa03bd2f147dcfb3a17683c8790001e83cb318f2001b44648c9000e98648c9001a1b3165eeb5c0f3623d, 0x9c05562a8f20002db73ee80cc6680ba73d1dba501e152252634300a382423bd0fee1a6ff4d835cc597952f5acd4158a276225c585a78ae7304bcbde077f284c588d20f6f49fd5692e9bcd8d4a01ae3e5bfe6e72a794c4e60, 0xd15a2f651683f0778b51e03f73507a0000cca974300ae1a05e6a75bdaea9d5cd4df2c35c0006654ba180570d02fbd47e79916c0034300ae1ba6c1a817dcfba0cd1bfdd280c33108c2a9cc8968e16c35e0f43726e3c833000, 0x5ede0a6cef73495507d8001afb8f7106654bc340bef83045a7bbd10ddda3b850f4c2a3d000223db7b5f738f4f2591524686015c74c16f81f6c6959672b35bdb477471e8000c16f8a2ea9e881df973a3ad17161f600367e88, 0x1b8f476d60adbb82b0000cc2d86bef21e83ef4747ad0c02b86e9b06aa96bb92e8223c8ab8000cca946bee2de5b8c7a1df8764b80014adb405f73a27eef3538a7061f80005b0d7dc5bcb719dfe1a9a07a06654a05e7990a, 0x6f676a294c086b1e0aa8f23ad2082a0f70a40026ec400a81500018bf083c8000b6d0c02b86e9b06b98bad0fa1e4149586636fd9b89716a1534f3b31611f381e820520000d4a27622d05847ce07a085a80066a8aa31a8e168, 0x8225844b955e37380c1e606fb9b2749b215a3dc00686015c374d8b61ae3ecab856ec40d4a26e3d1db5b777060cdbc87a47a295c50bc94754bb88efdce4d1d373175acd4148b51685179b9ca98915c4bf03b7e7238b2821e5, 0xe1ba6c1ae62eb455c2b144ec414a0a2572c22b897c52c0e7970be6cecadf6b6634c56d6234c458ae754b9c7d1f253829000763b6892c92de805f87861a5dc374d8f7943a8c7c800d0d98bad70ddb405fbbef9067642bbc3b, 0x1d6b4366256198dbf66eecb9b3378a58284bdb29b69e2284631d03ab2082a0f80a8002a4c7918c002a4c36142000a20abc0f154636336ad9e050856001a18050b61afb8c7de8edadbbb83066de43d23d14ae285e4850fc, 0xcdbc87a47a295c50bcf0d28ea97711dfb9c9a3a6e9b06a05fb1054aee4ba088af0ac5845ae33cc668c2a000c0f8ec4b8560005134300ae0d98b2f75a0ae0d15e8ab618ac331b8b6fd9833738770dc0c2b0541782f717854, 0x18cd6005000a716146300002fa18050b61afb8b718661e8a97791dfb9c3ef6b68eed51e8850fcdddc1850f0dd360d42a0562c214abbc112b02d400598a5fc80508008ab6408985600014b4300a16c35f718fbd1db5b77706, 0x305cd89183500005f4370dcd5d68052a5cbd98b4d8350cc2d86b8f4dc5bcb719dfb9c3ef476d6ed51eb7710a2943f3837142f21482a0562c381c7b8a116bd77ae421be4fdad68ad1699bb37e17cd9d95c137d6b598fb3634, 0x59d6942b00001405f7ceed9a76976c85600042892c9202e0281ae46dc5b8d34107ddd1b373ee8664150000171e002bcf6e7dd066aee8520004881ad2edcfba0cd6e9bba42984ef406a0036d6db4963c0dc27dbbbcd30a887, 0x6b9188512528fb76490549a953f73ee83de1583aca40ac00209682cbd1234c68771198f31617ebda11c2661c36d412ac7fc181cfd19ec05da04a22df0cc0c203875001b443a86600005c8900a06b919992140ad68a4d6d9, 0x8ff918296f3de43989ff9dee5914856d70a9ba15cc6cf3f2691dc2246a660d0ee10ac0002900ade405f79f9dee59176b90a1cc422eef6d3352623605400005c780522144942a0569a9be0c1169dcfba28a85200005c7800a, 0xcc386da82558ff9285e944c021d41c07ec562bb1503a1010141d000750200400007500e81d000ebd04a24662c2fa134c374709a1f00e81cc3d5b0d87500005c05035825a0b2f448d31a1dc4663cc585faf6847099870db50, 0xe12200000170140d7232919ce15ba9ef9ab5b6776f9b825a0b2f448d31a1dc4663cc585faf6847099870db504ab1ff250bddebb81b1033eb98aed55998d2cfeae57e51420000412d0597a24698d0ee2331e62c2fd7b42384, 0x2e0281ace70adb837479cf3bc2209682cbd1234c68771198f31617ebda11c2661c36d412ac7fc9591892ab282e8d45e83a6c58ac5f83b1038a9fd0800f01ec5083a001b47c40a100005c050359ce15bce70822bd4c406f9, 0x7099870db504ab1ff250bd9ced8b15c6990218040a1e7f548509860001b800bee9a9fb5c4000002e0281ace70adb837479c07553c1ded7074003276e002e0281ae46a9ebd81dedee454bc1d800dc00280bf9bada9581d800, 0xdafdc624684ebd04b4165ed31a1dc4663cc585dc2661c36d412ac7fc9466b8441717a37b276f5c19b7bcdd50dda8128f8602898043ae810ba1fb15d04b321f22ca137a487c30000825a0b2f448d31a1dc4663cc585faf684, 0xd31a1dc4663cc585faf6847099870db504ab1ff2519a9ce15b846e0f3a4960b8bdc8cacb276f5daebd884060ea7c8872eeda41e6d1d81d6e8177158ae5200df153fa0be7200e80075017c2f8000144940b8359ce15b7079d, 0x75b6b6da4b4f3ba70a84f03a0740001766441c2780002e0281ace70adb832303af39c602783a0000e80b80a06b39c2b115dea200cd01d0bfa76d16e1db356c1d00001405f7ceedab56976c85f00005c05035825a0b2f448, 0xd0597a24698d0ee2331e62c2fd7b42384cc386da82558ff92b6d6db4963c13cf3407439a1ec1517a13db4634c561582f800da22cc2b000c558cc2784f000ea05904f00005f6d2a53357741d00002e0281ae469ce15b7ae4e, 0xdf99c60a93f17b05827b68c698ac2b07500017c0b80a06b918d991503b04b4165e891a6343b88cc798b0bf5ed08e1330e1b6a09563fe4a8770f45e84f6d18d3158560ea00373ee8335ba43000002e0281ae463664540ec12, 0xd0597a24698d0ee2331e62c2fd7b42384cc386da82558ff9283aaa15230ef848bddae0ed1ac951cc4dc27b68c698ac2b03b00005c05035c8c6cc8a81d825a0b2f448d31a1dc4663cc585faf6847099870db504ab1ff25075, 0x89197b31617d091ff4c384d0f985c461bcc6d400e83b0a415379ef21cc92f744d4f3e42b6bc1e46a660d0ee103a000050170be1801df9c0760002fee002e0ec85125a9e0ec000600be05c05035c8c6cf84115c9dbd40ec12, 0x6f6cb15db8c5f6e232137670785f07352d57c1318b906e19e41a800cc597819703c0593f2037b71994991e43c1ed415db866f3889ba38518f9a1aef04c67aadabb90cec0d40000a8d0074000170140740500006bd7b41412, 0x7804f60840860217f293f0b4c54cfabb97c28243a8007f2152023d07cb0420405f7e07d5eebe14121800018bf8217c003a8da21342b000751e282a00003a01829000015930278000140741a83b0000cb2f0356f99456c641, 0xd578935636516a0000e80ad7c26e823451680036889b136001d309b1360036746b16600141a887e22c8006cc3082b4006d11022040077027aed44080001401c400000140143e00003a13c055797f2152023d00acf948590d, 0x638396410fe26a4669a0e500001f7c169305d1802b1cec06dcda9141eb39a6aa5c1ca394000e5ea039400745a343940004f38abdc6336ca1c35c006cc380318006cc3842f4000b4c442d45b50416800303e7b6de2d800622, 0x103001e81feaf3010040adc2a17729651b4d808e2bc61647d9ee9f07e0a8c823a27de2cc9d3bf3262d17e0bd6e835f3d1ea1cbcf7950f4e8b2555ae8e1711f07b8005c48f1146fde8bb587a00000e6dc029b5df05a4c1746, 0xaf2152003d08081803a9e71ef30f7815d782f7523b9e7b6470d63ca0ea000c5ba11ee0001d84f014075fc8567f55e430054800f943a8081eeded809c6c9feede6b02326ffc3a80003a13c0507c076200290540acfe89ebc0, 0xa58082e80815b854598b45f82f5ba0d7cf47a872f3de543d3a2c9556ba385c47c1f4001510f87e23e4001f620ced47c0007f55e4f38f7986575e33dd79c7db783d876af0523b9e7b60540a800d8fb2c0a815000fe42b3fa, 0x2f263cd3f2e2460004007c077b8797b0860d57c9100000bb8403f2fdfdb6489d5f22a0036cefedada3b716e3dddbb7835a92260003e0523306877090a0000ec3e0f620e000598fbdc63f0006ce8b03ec0004f0141f01d880, 0x6b86c6c42ed3ac4bc0015eac773cc012f00013c0501d7fa435de92e6f653b293c0608b21ff12e0000280e84f7fa435deda6c9f9498114f7f8f056312e0000ee9ed9be95ce24a1250000742785e0ba0e41c3fd0720004007c, 0xc4e51d605eaea05280067acfcdb5bde80a74e5f3e947001b380100200062fd593f00193327e506f9948a79517784dc0007c0140742792e7edb7dbde52ca2b1f81e027fcc118290e768efbd414e25f5e6070b10e702703fb0, 0x36b0441cb18010fd89712fb4d93f292c56584ddfe302218c0dd93bcf504fe07bfb0e781d7094b2943ce4a155e94dae9ee032ae563901472fb4d3a82fd31f2149f800a9316cac000a93128ab800d9d2ecaa80009e0741d802, 0x273d2dfbbcd23a584006cc3b05600052389655c005381983300000a03a13f2937bc9f81d70abe2959eb3f1476dadbb55e0dc07a033ef176beda640631d7bae465ebad7832c0003bbd5d40a500001413c0e87c076200296f3, 0x7b65ce00bc73e8ed9ec93d48ef02acbdd23e6b9e69610014e3c09730014e0b516a000e9f687a90dddf4b500035130cb096a7b6f5fd65e27fefede9a0f2c2001239687b8fdc0d96a0014e3ca9680006a261d597ba6b89e3bf, 0xddd25269aa7dc3d02734a82e43300003b01413c0eb7bc9eb101cc490119eb3f36d12edbb3ee311998d5b51573452a8ac7ae82c58484c072f740162de20c4fdc310007a6fefd517b0006a2554c3b8e586db16ab7b029f1f4b, 0x3a25288ca0761063d65abe1994031174a42845dbb51b840ae84be740c400301e0b3060000508009e1483e03bde704439b7bc9ec60a2062bd4c68a511940e63d65abe19988ba52145faafe8d95754e188006ceb4855c001ea, 0x893bce08edf22b949bd862426611a2e0dc0660c33094288feb15ed36c161d3a278ac2624006d11282500001d28a32f15184000ea0498cb000028400520f80ec0e84fca4def279b53960e624ef3822c60658623062e6f531a, 0x9a84fcc4b7cb4dc0f0137b5866615f6226de66a825c7aea73dfddb658f651fbbfff69efc9f800d5676b8219a00183ccc19800193381e4f6bcdef029980000ec3e0800a413c0e80a9a9e7da190adf9cbf70ce327e6d4e5839, 0xf79ed0d18007f3e32db7a9da4fddd3fb4357ebcd1800a70680d080074db207186c752fec259a0001933279986f66240003b1001f02900a09e074856f3df9b86719b58225cb6f98ae5e48e6b207f3ed0d8c1152444979051d, 0xc04b857eabf17255c6621454fd2a941b20000ec3e04f03abf0e59b56df412b21b26ecbf55f8b97ee747c8d005eebe73a1b200013c0501dac842f279896f6c02ba95fca4684b990d609ea5ffbbd346b20d9000b6dea4d1bf7, 0x22a48892f20a3b3500413f5f9888d96ab68b891cce230c5ab1b28620000ec2787c0a4077799b58221cd7e62201042f0137c5faafcab82e7f0435de862426198ba3fa0c40004004f03a1483e03b5f988965a0723248cda9b2, 0xc2ebf9f1b953af634b8aa3136003674f437e0000560222bbf0ab9552186d80000a03a60cc4b7c3660035f02e05b0109f80074c244488000762003e05209e0740510ade7bf370ce336b044b96df315cbc91cd640fe7da1b18, 0x761483e08003a13f7e494e94b2f011b61736d90a2287f1012942f95fcaf95d6743800029c09c138001d309c1380004007c0141480e972dbe62903d1d36bb879791568ad644d9b3c05945be60d36d6d8b52c657efe0dfdbd, 0xa41f0406e19c65cb6f98ae5e48e6b207f3ed0c856f3631bf08a92224bc828ecd407272cda808823124316be0aa2444907327f2504dd04138700e0a1445045e1009612f9603100074c2584b0008d0625be0b9c0782ce0800, 0xc44af97e3f63b00004007c03a13cb96df31481f9051d36502dfb2fe57d88e82079f53028ec000dc7d2a69f3a3abcfc3987ac0e75c0000700bb8797d713aa00005107de7af82a87327e26e820ab139c6ce0ea03840000503b, 0xe9475e4c8ef2a90fcec0783c06cad1abec44dbc4950457a2af1ce36a5a7940001dd5660f8bb7cc0fc0c4919ae098db1161e18a302121e0000e98600c0000e98628c50002003e01d09e5cb6f98a40fc828e9d8306df38199a, 0x1715e5fca12da7038f6000751e25090000e7410175dc25d022e39ec000074056ab68a6cf8be073f67b0181b300007405073f467b0173450cd01cfd8001001480503b0f813cb96df31481f9051d5960e48c9cb36bbcc04494, 0x40e464919b5e5e4577e6f336451dfb0cc428afba5528c44a9d5f9b63b00001d80a1001f027972dbe62903f20a3bcbc8aefc010708f29b33647b1fb1d857c1cf1136f3840004007c2e5b7cc5207e41474d91ecc0e2ac3d361, 0xdbe62903f20a3a6d7799440f0761a29d73cb88970afd57e1cc173f7808b12de8300cd01c1800009eaf97e3f63ca000400520140ec0e84fc04b2c8aefc9286d8ebac557f013112be3ae0004000a03a1483e04f07780b28acb, 0x315bcc04720385474186be0e64fc4d9c0a0826c0003b0141f0290809a80e61c72fdc338c91cd640e48b6f9723144577e10a631bcda1f9f0104979051d0c4708186be0aa1cc9f89b381410310001001f00501d09f80b28972, 0x4a7ce165c3f92852ba567e12849455f176d7aaca38cbca58cdb88940000ec0eb18c0e1cc495f0a827f8928000762002781d015cbd6594acfdce3011b6ca2df1b737b28f8c5a2e030782b84a62b1280001d87c10081f6f972, 0xec3e01d01413c2967ecf5b867190a630e5db7680e07808c4b6d19674fdd92512b5d7165864ee4940053812a254006ce9c8494006cc3b232c005009164244d8000f82001d84f0140741c9cbe5e4577e318de60204dd9b, 0x3a4db340616a74d51a29d70001f02908007613c0501d0c53501cc38e5fb86719239ac464911cb3146d48aefc215bcda18084a7ce165f542959eb3f09b3a44973ee7c6d9a02d364fa74d14c1b5436cda5628737f0f40ff1c0, 0x1600002780a3f8fd8f28b0b8e73dbda2cc9ef4d7ede28142c00000a03b94b28b71c046273a36f58073ce780001413cecb7bca3c0f0119a334000055a6c9e60d5f9b63b200027864574fd8ec0000f813c0e80a3a39eb3ee7c, 0xa519d0ec21b000dd9b26023d800280416212764000520f9b86719d124a4940003b1de79b9d1cf0000281d8800f85cb6f98a40f474f29cb36a4577e6f33af400849fa9350583882c3b152b3999a1619d5cce7412f81f3db6f, 0x2473590391924472f6f9723146d48aefc214c61a1f9f010252249c0b37c828e9e516073c92d003b2424fd49a3b086f116be1222484be581280005b21b12486c000520f80741d8b624672cda897cfd8c8e88cc4287b28074a, 0x1254104bd48c65770ff1ec81efe33a594b6c101fe071000e982004000013c0501d57cbf09792ec9eb14ec10c3faec8ec000d9d6bcec00000b1a01aa3100e8d3a51542ad2a0580000140ec3e05210018a6a039871cbf70ce3, 0x9a80e61c10a1281543172fdc338c91cd640e464911cb2e4628da915df8c6379b43f3e0228009b2127e87795416126a1fc9e38166c389d9060708388000760284007c03a15770f2f22bbf18c6f30e20b0ec6223342d8d9073, 0x7218b97720b3694ce043f0c40003e0521000ec2780a03b35397ee19c648e6b0398704284a0550e27473d1d2c2cbf30e67e0c472c042cb57c760e792f25d0fc92da605cb033ee7cc0f8634035c6d2188000800a40ec3e00a, 0x3146d48aefc214c6379b439a8020a56efe5d9e88a154e4026ecd9d24a7ce21f9253af9f73e2fc6d9a02d353a68a60f06b5436d8c5c9daa07819909de0078000050520f82001df2fdc338c91cd640e488e5915214c61a1cd4, 0x12e4bc173f87a07f8978000140ec3e04f03a5108aefc9286dba54992a81c44a3f69821e0a442044c859e83dfb6d5e497800d986344a000b694a0fd0710001483e08007613c0e80a87018b97ee19c648e6b207232488e5edf, 0x5f225c215b0334001d5842084002801093b30645218d0002002903b0f813c0501ddc338ce583c59673e1f90a630189a1dd38707bf979239ac488c56f3f3f350041d124b9eb3f1d7cfb9f0e92fc6d9a02d353a68a60db4873, 0x61445d036f73b1268c62583856a8348648861900030aea07ab7d2199a69a37274031870ad50690c910cec000086102219c20007ab7698a59cb27a01b2e7a8f0e01c0001bf5712dedad6d0e0000233d424118f3640000e82c, 0x31e81c8c9ea2b46ca121722b40007a95a2a9d022118c39722cad000453bf37b9d8b368580031833f36132a89ae2760000f4e7bbf984750596193712a79a76d37e6fa22e81a4d0640003d39ef50596970c7b08dfc701141af, 0x6da86f112e16ec1cf3c2f912f02cec8784360000504f0a41f04003bc05945b6b2c2894017b98d08066b3f6780c81a867a1b000e98678cf0003d0ad73d08bd40350000861143486a7fa114000f4e7bbf9847504b8b2d58a16, 0x12e878003756c78150e0000f80ec4909b2a9aacf071731b8c84b8e10001f01d89b2a985b110b616b410528cf12e36a120e11c19e07000075638070000a7038470800a00424ecc1914a2940000a09e076802f7c0451328b2c, 0xc30d704a800c2fc0f28b786db9e10f00007620280109597064c684318b6d50e00009e382802f721224870d0412a7660c98d1563171b09500013c2907c1000ec4902c08025c6d5a3cfd96c3209519e8710f06a12a00313e78, 0x1483e0800779eb03f17d5686db206ac2e301ae21e9235b31021b0003046865743c0000501d09f81f8beabc30d7381e516f8cb0c2678c4f3c50d8000a41f04003b09e02a802f74363804ae07438100cd67e0c833c3521e, 0x1c225d11d48b178ca8252d3fc9d4608d0cb76283479108400303aed6b886c0007c03b9e95398a36a30111a1b5f210868dab084001d58d11a200049097cb088c000520f82001de7a54e628da99ab5486c4965818a300ad21f, 0x6f61a303c805dbae4616ba0d0001d58c21840001d81d6301cc49097a907fa05bf8b6c84c64d79bbc1a00000a0a41f04003b03bbf08a9b539648d0e67aeaec6950ef31362c2801fa59673cb931843e10cad042c3886c39892, 0x6f7947297036f39a33cb9043c0002907c1000ec0ea23c0f9e82195a1c3860f661743d5b109866bc0610000d11859607080003a1483e080077809be67a634b2f0e5aa0865683422343cbb4c2395c1a1a00000a03a13f01651, 0x3488ca08c1613221457ed010dd2e87cc338d12c4c800eb82920c885066fd9190005c401c9af2000ba3346ade1cad039ca70dadbfb8322792ea9f9c59f44e001a01a7e407b91a72da8089c0061b6a6e2f0265fd0dc8f26468, 0x466003aa51243c8ed190009172c4b821e000ddb116170659459637b6f80d40380500daaf06e0368bc10a26316dce41b867ecf2394f53886cf9731f36ac578f50f38b6b7964e0064e0dd439ef455c5a3b6cf2726a69d13931, 0xda41444c02fb8c0bc0000734e4d402aaedada3b836f906a0182809213a0b919ed27f0e9c44ed083206c4ba350ae0d1fba3500180b7168c0a108c173f8b8acd40dd69a5f5ae989e246a001199cb2e12be0fa3300122e1e0ef, 0xe7a018e0745db3c9d139a4262c68d3935e90abb6b68ed19be4f50e56f8dadb3e316e19e44c6d274e2ef68086a621450f0ef95e552c01cbddf3b8f72915391d82880044a8ed214610a20008b0a6c0d065b58abc55b41c43a7, 0x7563346680019f95c686d074e34f6960e13c3080000506a0cb289473d439403007e0dd439ef45d1d0477ced6381b67939a744e4c4d223312581c32c166ed85dbe0c2360e5428b5cc5410420800065944a380506a01f83750, 0x26269119892082bb70386582cb89bdb7c0a38a9c40cdcd1b49ca3a7c1cd4b15b6222d22d0f1cb477cb629c543dd19a329800a2003693a7ea1cf4e0745db3c9cd39353d43be57954397bbe19c349dc7b948c768ee4148b000]
private def sub_c_0_4 : List Nat := [0x6d5b4315e046a786daf63110dd2e87cc338d12d1c800cb991db6a3900185dc46797218c760676cb4d89a960444a0032bb906e19673cb8822c00002835065944a39ea1ca01803f06ea1cf7a2e8e823be76b1c0db3c9cd3a27, 0x6a01f83750e7a018e0745db3c9d139a426269f6b68e5c5be4f50e56ed88b0bb2c6f6df208c1646624b03eb4d6dae420aedd7baec6105122cdb512e2a472dadc86310a20031537b6da8e4428afcf2d9f0389d12fb4b1f3a7, 0x1b826801b526af968018004738d5af086000e9f680bbc0edaf1537b6da21467ec0472895ca0036a59684374ba1f30ce31d68a2214006ce00600c00225c368e40004e05814c18dc844a0031e6796da45800032ca2264a3805, 0xda41641b5be05e0001965113251c028351ca018039c0e0dd439ee8ce8ba3b6b6d9e4e4d4f51a7e2489d8d1313488c953ae2df23db50376c2ecb1be235c0e0be0b23308214576e066d78a9c40cdda4e9f6811610b8c065086, 0xd407a872b76c4585dbe706ea1cf7a2e8c5c4b7b476d6db3c9c9a9a744fc498d1313488cb712a7e7000e1d41a14829b036076a38a9ae82f06db49d3ed015940f1f36e0060005385906d7081b000c0edb5b863b6ad40f683a7, 0x9a7ced341170a2214004432eb094288006ed88b0b832658dedbe1445bf8c5b737008349b6978c13db4020800c360bc1b38808200315367c7cdab15e3d6a6d5f2e0360019a33cb9005e0000300500e0d41965113251ce00f6, 0x5da34c4f60e154001bb617064cb1be34a10db48a263174e2a84fb6e6e1b431f0d51acbb5a8e2a6cf9a33cb90134001a50a0da5b41d38860003d39eefe611d412e2cb562858c7a072322177d6e154233221ee33a339842800, 0x180280706a0cb289471ca5687a73ddfcc23a825c596ac50b11931e7aa0a2076ed85dbdb7c6dc2a817b88c54daf0389213bb49d3ed01a02b37d4d3e769a08b85105e00066214e95178560006bd49b1f6d26b9e304eed0, 0x758f88463fb09212dfe05100186c7a73ddfcc23a825c596ac50b11931e7ab1104582881f0bb511258a9b5b5dcd02a81b0acdf534f9da6822e1441b0001e9cf7a80452b4464c79ea82825c1b63b0c833c1b00018f811b40aa, 0xda42f0028351ca01c030f4e7bbf9847504b8b2d58a1645263d03919ca20cb7d6e154233371a14e947567373a8b4c698c0763a272fab8efaaf532c9c4922e8b9161e438d52e5955b927eb17e20120014432000757b21d30e4, 0x2b42682082f10bbf98425c596ac50b22940e7030bb7b6f9e305e0d5da435b0d836c0fad176ebd19e308606bbd73ad8324d33b1cef716e3ddc9a132d9b61481acba198dac683b54cb2679143520b14b0128b288100bc0078c, 0xc1cbb4698030000180280706a0cb2889928e39401b76c443d39ef5008a2148c98f3d5050ad041658df017ed074fb484e898c0f9e5b5b88c540bc00032ca2cb04c8036ed8880294706a01c030f4e7bd402291931e7aa0a0e5, 0xc4ed6278e771bc00c0001d01581c70e183d8bf801e17b60e3060854cb2ff817803000ea03382f000ddb116170659459637b06a01c0280613251c729ea0063d39e919ea063c22c142b41044282faddb4bc609dda181c4f35c, 0xf82001defc22a6d4b91cb24646503b1859774c4ae7a54fd5f7989b160550f7d003f5b7cc52fc438108db0680063146015a0060000504f03a1483e08007780b28b7b6585117e67a54e81c8ca23c12610cd65800709035678, 0xc4d0ee9f2f24735958c383de81c8c9222e46d48aefcde7e7e6a00825f4004d9fa1614a04ae7a63400f110b60e624817af912e76419078817528fe0030001f01d89b2a8510f00a5a080c80001dce98c8f602f00002827852, 0x60003e1d11299e8338000a40ec3e6e19c672cda90a63002020d0024a75c32000100075039192127e81b5fa3fc4357f2f996e1040004f3f4424859fc5ef2d41b0001001481d87c01407427ee19c672c1e2cb39f0fc85318, 0x72b94b0f1470c8000849fa84a16c005000b64260c83c0000283e0521000ec27ee19c6188f7f2f2473588c9223966d48aefc215bcda1f9f9a80221c03c59673e1f803d7c154488731244fe4a74a0e21917e3f60ce87020223, 0x140742907c09e2001d90a631bcda1cd401045797ee19c66d4c5172dbe72c911239ac465038623de00c2f05d0b90503903c3a39eb3f0af3a416c322ed0e6f91fc40bd326979051d59673eda5574b400c0000a09e0770e768, 0xec4004f596af821867a4a16eda05b000200291198710502e06a0001f00508007681c8cf9d3ab279588680000281d87c10014b804e36386dc728f50ee4647f4d60c40002907c0764298c0039bfbe0dad7b9c6a2401800, 0x9e0740567ecf481c8c9d20b6bf30b1d772edbb40602312d542d8000f80ec4001d2e462a4f2cbcfc16c2a8727ecbe433db40b60003e03b09e0773d1d22e52a3a518a93d9fb0b0645da1cc4b85b7ec49a6082e7f0ef48685b, 0x9f9ea802f75979f88c8080b811421c3fd8c87062ec512f6d70389ac31b07b46c4d8594b61b6d361a030f845001afb5f89a0010920c8cf1320004003b09e14b3d5005ee02084e7e233858322ed12e7390e05c87e26000080, 0xa42000503b03a13e6a0622466d66ff2f9ac1ab3f67a40e46491115df872f6f97231400da1f9f01127a542cb563d28e79d5e75cfc2dd00212be57b8721302642e04587f8887009516c1c44bd253b20c0180000762000e80a, 0x1f0278800779e8da9cb1367498c207dbe5c8c56160c8bf17687308a19c2dd1d5976d26310908a0004004f03a0ef3f67ae40ccecdc0be70be64a5efe9449258a152ecf702d80009e075fb5aa24c0b9fc3bd21a1140007c, 0x7ed1055d091125494208410001484003b0f80740567ecf4188919b59bfcbe6b2072444577e1cb006d0fcfcd40101a8181142a9e744db1808baf82a87327f253a573a597cb82d9d772edbb40602312d541800009ebf02d85b, 0x9e077798081362c165d281df40084a07233af82aea3082bf0f298d0e54944b90d5fc7fa5b8410002001d84f03baf83985563081c8c808082114393f80ba0da1fd251222495e6580820000eafe5f39d02280009faf97b896, 0xf80ec0504f03abf379808df8454da9cb1362c165d281df40084a07233cbc919e57ed494219c20790fc216020ab0299d40b5f216c1e0001000750391921abf8ff4b70b60004010940e464862fd5f07f65b0550002001d80a, 0x57c4b90fe0236cb141e0001000ec3e00a09e0777e11536a5c8e592323281d6589be7e2557e500de610b011b6ca21559c85b0b8ce8321ccefaf4d0084200062fe206400103dfc2012216d87b85c00007484af90b616c00080, 0x12a248178973b20c83c02f0002001d81dc442d839acb01026f9f8efa0081c8c83987e2544904505efe15e0390002003e03b01413c0eef3011bf08a9b539626c582cba51cfc77d0040e464919725f80f03f43f12a87021525, 0xe7a0bf3d0bd1ae0c00005220e1f04000a07613c044d4f3ed0c0186236a628b96df39648e6fefc22bcbc914d623281c346f30d40c3502a13a3d5ca5500136b2d030ef161cfe942a70820f3110b60e60e6928360b702c3f43f, 0xdda877390390000740190a0a019b038c7c4c7b01b00009e1f0568323de0c80000a09e1481d8800f8f9d80e51c04627295a65f82f5ba0d7cf47ab9ef2ae20ba07a745df3b59574a1afabbc190000762003e04f6e8bf3466e3, 0x78c1502b0157f55e60005d7baf38fb0f9de0f61da8817ce7f92396620ac05cf3db7af94b28f784c16985960279464c7d12a1f82d1ba0300640db716f2ec0994efced2e0620cfd18af6af81cb280e781c19000dbdc82e6d13, 0x7613c0ee51c0462729008d1bbc87313e3d4c70894b0cf59f8b80c66e322f401410820002787c076200042fc6e80c05e8d7cf47ab9ef45d1db5a5003000013c0e90b21aef5e06f027af4c1e00003a0282903b09e1f0404c3, 0xea056003fa0645741e0080b671ad36520640000504f7f21502b3fa800f943a8150645741e1fc986f1abc85d6f794b288b2c040c05a04183610b718b30aaffc8e11e7810409e85b000ea3e3055001b3a140420000283e052, 0x98679c2e0f27d64788e4107804f433000da3dc02e0000140ec27b7bca380b291b17f55e42e80838af18590f87ba7f02083016906c216e31e42cc2d80001407427da6c9f949813017fef34c983c0000ec2780a7cafe42a056, 0x4c40c8005380b616c0076774fb4025b2211d00c2d8000655910896af520f008cc37960c800538f280f00001d7cafe42a0567f50003a8150646c7dd83c0b6435d9bc020c199cf20a7fefad30032000349093f90a95e450bc6, 0x7a612425bfc0d80000504f076c02d3652c9ec58ba77df2219de783c986718af008234431de6f02e7006015dc0d0fb9f6a620d400299294544ed9f79f40d0003bef917ee19c003f97ca0c8ba316423040b57a90b604600bc4, 0xd98ea55106c1c8eb024bfb76c230471064def8dfbba00945e9ecbce7b6080c82477e0f01cfbdd276080006c874cead5106c0a2391d60494c812dffbf711a239f07b97d891debbd4410124003abd90e98723ac0d81b9f108c, 0xcce1b11fc620e20029c0d40d80018b1747ef78bda3fb7ce125e69ab78612a990204c87dcfa3d70a2000ba5e22e66b8cb3d2f726009cd590940018b3e72e85ce61d322bc0808d15d76212400523040080006c874ceaf456ca, 0xe0c97165ab11e885a506fae76bdc2288c0001f01d880e7a143a2e07d1db582c41e0ea0000501d09e574fe300b4d94b27b162e81773d67e28e2dd7b8c66dadbb06e80cfbbedc93930e2bf05ed0f0e40000501dc9f85b11376, 0xc9f4c94a068040f05ed9f721a7f0ae8080e47a87288cd19b8f9e88ddfcbf3a80919a6aff7e277c451f90b8920004230acd31220000503b0f8148400e5e7a6ff7f08d0000282907c076200278e53d41760d875dfcc217e750, 0x1ca7aadb3b33fc731e0919dfcbfba818fe0da1642c861e81115fc141221cc95dcba327bc4b044001b8b7a9e94093544b000a922544a80073e4ede891f7ca9804a80003a0283e08009e0ec29174f52686f13e3bb8732db300, 0x899eb3f14716ebddb6b6e307a033e96569876c4c6f836f7c687efe08800246501d1c2600001d0a41f04000a0776d9d99fe398f04d09c0089cf656e8c1e9d14466d655db6495f27a5e89d8d0440000280e8800761483e1c0, 0x13a000e62647fe268004027f7789fbbe34c064cb889900130de3bcd35cfebd81968041a80000a09e074400322e8c018b5a6c9f948357a90a2686db1ccbc5009f1a602e2fb8c98929866b8cb4077a46b4c055912af05e0103, 0x1a4fe82b213162190557b03d079c7bbc21584e5cf0aa0005f8fa3a2158000320d27f4159098b136330de51ac7ce294ca3d33d1edde139e2722a8000d213c46ddf3bc2722940018bf8427800564f521a9e33ca13216c4d3e7, 0xca444f9ecf9bbb35857edf4a03f8f725cb11c705d800cfd9ea3464cb4cdf1b8b6ce07a033eb9115e0036b68ed1ba32500ac000349fd056426f9858fb08047a0f38f7784824561f7f86ec5cf3de024048006c7d9604809000, 0xf82002781ddfc0c82209d0246c455302c9edef290d27f415909be6163008f40f7784827dbfc37acec5cf0f12164e6040087bc66cfb23078a2b39eddd1779eb3f18f388bdd5e371b8c2ec0004f076148050800f9b677f37b, 0x381c9c610000a40ec3e04f1000280e92339a6dcd398f2f3b677f1b1c9edef296023122c42e913e7a4566ae7acfc95944f1c5eedb1b8da91fd9f7402adaa2aa865b45b433b9b0b1d180fd060800e06a4d3e0b31800000503b, 0xeb9a380937b154f9c52af2c582940004f03a028290127cf81cd8cc36f7948550d27f415909be6cf59f9b6371cfba0065d066a6b35c5b45c6cd471bdbe15cb663e89e14a328b33bc14a000c5fb61940002903b0f82036cefe, 0x7613c0e8bb0641104e8aa60580978607dada38091b198793dbde52312349fd056426f985885d31e69cdb9cd183a37462de0a10686167a5ee29478c0479c7f0560fb216435053be7be54cf83ae7e1a44c925f7442940004f, 0x6f79482ee8dd18140608f119af59d890b8368c117bdf1820000e84f604174fe15d1f6f81050cd0000282781d605809786070a1a3327b7bca4176023ce3f82b07d90b21a829df3df2a67c1d73f0d226492fba218200005080, 0xf82002781d0a40c82209d0246c6618aa60593dbde52c04624693fa0ac84df30b1dfdb645d8a518244f9ecf99ad9eb3f18a4b8bddb8da9d00ab5554fcb8c3345280009e029bdb7aca43340000a09e075816025e181e61e4f, 0x88274091b1154c0b27b7bca5808693fa0ac84df30b10bb008f40f7784827dbfc37acec45db9e1e23048593981097c043de3368c2eea500603f05a0d000062fe28c1001b445d8bb000e99063d4090f49fd20f1760000503b, 0x74c18c318003171d4650000246c6618aa1a4fe82b2137cd43866d0db8cb67dc1ab8063286a8f17782788d89e00062c960d50000ec2907c101cf584750e0cb2c6a228b68a9c6a00009ebf17b8451a80000e80a07613c3e032, 0x35900c650000142002781d0a41f01de7a0641104e8123622a98164f6f794b3f371d0032db667d5ee2bfb46023137d2618d27cc1744f11940ec217e2fee39c530b622cced998a62c7dca206556c0c799a6ab8a3974184f000, 0x8fb8b790b4ec10528115628d3120890b1532e823800da211c238000142001d84f03a0c82209d154c0b27b7bca59f9b8e80cf4db33eaf715fda301189be8294091b11a4fe82b2137ccc217e2feb6988b33ad9629ee3dabe7, 0xe296a4a36ed9162785e8b4a49044fe0a98372e8858470000ec044ed1ce2780001d0141f01d8800a413f3d032088274091b1154c0b27b7bca59f9b8e80196db17be023137d052cc31a4fe90989ee0c971658caa1d359ba2c2, 0x36f9eb3f2f76e3403400cb13c0000501d0762003e05209e2941904413a048d8cc3154c0b27b7bca5808c48d27f484c2e8d01a99eb3f5f408ebddb63712f263cdb9cdd0032e8150061044583202ea3cea69cd9dc5bcb71a65, 0xe6df8803595e5a4c168c68dce24cef845a8e21f52f98e4a06e0001ac142b99591ae000280178d1411a2a1a5663580068667d274680000a41f04003b1e9d178375019a0004003b5bc63c4f745ea02780003b10013c0e9cd, 0xa62371a20de1c2370004007b0382e3c017b283c708007faf55040e000005c02c6806a6d40368d00e6df884af2d260b46346e7126518a341a03973f6f8c054c5b767dc62aa6635d526731dd9a381bc0000b80536b1a00368d, 0xc51a01afb67a0e6f8b8dcf3a05606f564b29d2dfea05bb807e553d3f5407c00171b9e74261bf8037df5e6c01a1ec46000de1bc00291fb11bc001fc01b02f1a01a8e5cfd9e8b4ef8c99a332937b6dba00a3e4f72f80f05e31, 0x2882904fe161b80000bc6800c01746c138723d46b00002e01f7c46806a018c168c00ad1b9c2de36ba34dbf1095e5a64ca31468342cdefedb23973f67ac981421182e7f03580d8d7383809be651172db85b8dc6db80f06e7d, 0x3783e9d17bb38a318e52939bcb91733c4796a8cba3e52122c605916001b4484909000e9c9678dda43c5fdfb0de1b50383fe821e2bc7c07212003674461f40033f67a6acd57400f2001c0f010a01bc0033d755c04df306efb, 0x690c74f38f7816577ae5302440000b807d1b1a0031b700a6d47ac821fc0d472e7eec007e1d64cd185a78841a1ac371ab680cf82e46f147ca593c5fe02331c0f7c18268dce16f4af9328c51a0d0b37bfb6ce7a6bb149a7d08, 0xda3403f6003e35b4616936fc420d0351cb0eb260dc172378ba6f8304d1b9c2de95f26518a341a166fae0b122db87011473303cb3f35624b00155aa8bb0c6d97d30ad54beb49e125800368f8624a001fc40f55131aea934, 0x27e0000b80536b1a00368d00fd800f8d6d185a4dbf108340d472c3ac983705c8dedf0609a34afe719eb3f4994628d0682deb37808a39986ada0079122162458ba12caf2357d83fa802fec2b2a86917609780002e014dac68, 0x9328c51a0d0b37b673d1221624bcacbe27ec49450c00556aa2ec31b65f74eb4a4c25e002bc9091abeee851413baf34ac800da2504a080074fb4838789f604fde6401324044a0800756e9b640e375824047bcc81c774383cd, 0x2f4001ab46806bce32640b7c4fd858a1314300155aa8bb0c6d97dd3ad2930ba80022c05c02ee100e6de34006d1bd800fc3ac980d472e8c2d26d78841a1ac3705ce0228e6607965215fda33f356d0037b7c18268dce16f4af, 0x468343709162eb5e5ab680c0451ccc12f5cd8cf3d64f6d8b7acd9703cc2c4bd3fd427003d53d25203df1a0ce474f8478b48363756ab8401283f60c040001b45d40ce19c00058b56556aa1fcdd8da6c6d97bfa7cd74eb4a50, 0x68dce16f4af9328c51a0d0b365c0f3175af2101fc3e481caad546d5521757d53d2c68d20d2a3a7c1372951ed0800000b80536b1a00368d00fd800f8d6d185a4dbf108340d472c3ac983705c8dedf0609a367e95fce24ca31, 0xac84de88fd55502478b4836279efc5fe20cd491d1eb9463f4004c6baa4cc993bd1fa0000bc6806a3973f00736e0140368dec007e1d64cd185a4daf108343586e356d002e7011473304bd73116c67b873d64f6d837b7c182, 0x1ef4c0ae92f00005c029b58d001b46807ec007c6b68c2d26df8841a06a3961d64c1b82e46f0402e99f9ab680c0451ccc12f5cc45b198f59044d770e7ac9edb37c18268dce16f4af9328c51a0d0b37bfabcc0e7f4f985897a, 0xda37b001f8759301a8e5d185a4daf108343586e0b9c0451ccc0f21bd94b278bfcfcd5b406f8304d1b9c2de95f26518a341a166c2075c2e83f4963f87c903955aa81a576e635d525f0242fbf1546a1c598400004d18e9e7, 0xc046607931b65f5aa9857ba5e784670006a201770e4cc9edb3290bf00fbfa34035e716047e8c052137b1a0c6196339c592c180000c5c50258002c0dd7556fe4693fa4263026f0cb36279fd81e81fa0008b01700e6dc02c68, 0x1b4442084000ea02304600005f7c18200b1a00368d00fd834634636e0d472e7acfc6d7884af2d3ce24c9e62e08c51a0d05bd66c0fc1a8759306b0dc17251c6f356d019f07ac821fc45b198400b0849726b56a38d8606e1, 0xd185a4dbf108340d472c3ac983705c8de08084b7c18268d9eb3f4afe71264f31704628d0682deb3651dab680cf83d6410fe22d8cc2c2e4d6ad471b0c0162fe49aa56ca5da327efe24a285fd0cebfade9bc846ccd47442046, 0xcf82e7011473303cb3d64f6d837b7c18268dce16f4af9328c51a0d0b365c0f30f59043f88b6336a21002c2125c9ad71b0c0162fe423056af2f49fd290c688d91d4a1f51041f0faa0800000b80536b1a00368d00fd800f8d6, 0x1a2b638e91d593c6000095d214f11aaad621000392df0608b4f4690539b03e18501abdb3d749d0cd4df52f90e582574853c46aab584600005e340351cb9f8039b700a01b46f6003f0eb2668c2d26d78841a1ac371ab680, 0x9cc3a34604605c141fc084ccf41dc0e356b65ff0b27eae4cce97dd30632891722d3c4f66b5ac669c044188002a2541cec897820c4188007f1b6b2637bc9f1a074746501abd9abc4a5f74c421512a0301e0d6b58cd3808884, 0x1d1a33290b76dadef4064f72f9f69d60dc07bef0594406306a0ec3914827f0b031000e4b6d64c6f793e346f83045a7a34e606385dbb27fc30644dd02e0a0fe2839aa062001cbe31288e4b6d64c6f793db6c68df0608b4f46, 0xae8d44748005002245358119c001d3ed2df0608b4f469cc22b336336f4d742c9bca102280008accc228002821142a2bb5826a4228003a7da4360698464fc222b908400199332b7908c0033d67edb51a3266f83045a7a34e6, 0x34c29c0037cc05c0f55ad3e082280037cc05c0f7c1822d3d1a734e38350761c8a0da0e9c5d6d21f4210456abd59c1053e19108001d3ed26f980b81ef83045a7a34e6114a01bc8891d2f9319f896ba6f28408a000a00448ce, 0x84174e0c9762eeaf15d3d50b000044b3583374cd324aaae2240067acfdbe2a99822d3d1a734e31d120b6d468c99a329b8316f9da1b8da6e0780b4067cbc6d544208abeb81f0c3645015d27433537774e4295b98c92abf4dc, 0x28f94b28f686e216381e02c31a02d02806c99f2f1ce8377214adcc6554b4008874da41d829bfb0a600303eb2cf59fb7c1822d3d1a414e66f9da1b8f03c05863402806c99f2746223769fa4295b98c0b044be47e016199888, 0x6db83701e7dd00e49b4e18501abdb3ce8c2e6fa439602b928a42cc62f80b154858b40225f83d0666af2e9801000b4967810324f41d9bd87aa4a1235d37b2b182c000d9c0040080084781f3d67edf0608b4f469051a3264e6, 0x9d530e2838a71799f1b0a60580038135174fb486c553ccd869400a619cd4ac0da0c68c6d8f03e0b567dfcdf8550ba7b85c00580033d67edf0608b4f469cc3a2416da8d193346423d6581c29eab003c5f0167bca2df1b727e, 0xb26f28403d000299400d313ee9f81356aa78cc0235115016867581c6d86a84dfcb40c6e61f8d6400f6abd9f74af392da377a60f4003a607a0f4000a0da0e9f690bae04d5a71b5d1b18cda88c3058a09ba0a8c2d8d04fb52, 0x200062b85c59140de853000291d3f02df028f1a0c407f5fdc5e2c8a06f41f80074fb484478db400fdfd070f0efa94428150efcefdb1e07e0030b6221a60f733e666cc2a3166347140f4003a7da5be2a9b79cd0d9b1603d, 0x19eb3f6f8aa6608b4c99e8d38f6d468c993987468c14e0060d41d873c086e35617251f40703c0593f2967c72d78dc78a0722d57683a7175b487d02c07a9f85237407f999bc8a6cd014ebfe36111e35a8dfcc661c0de508, 0x580f73383f6e82a3116346cce2b1602c00060b7c169e8dc081e8a0da0e9f690ba71f9986c0d308c9f81f83f000283683a7da4e3f816f83045a7a303dccc3601f83f000a02673c47c96818db1ebaa0456803d0014dc4202c, 0x1acb038a6e2f88ca20a407e0033d67e8d1930a3e52ca3da1b8f03d019f2f1df5c0f8605303d0019eb3f468c99be0c1169e8d39a71e8c8350761cf021b8b91ab0b928fa0381e02c9f94b3e396bc6e3c503916abb405d0fa, 0xc99aac18c23d6581f8be02cf720328b7c6ddae5b6e0dc079f74035f6d38635ea806cf3a0df4872b90b4328c5d780fc006da8d1be0c1169e8da329b831ed022818800db51a37c1822d3d1b4603dd560fe11d37063da04503d, 0xcf59fb7c1822d3d1a730e8905b6a3464c07a0fca3e52ca3da1b8f03c05a033e5e36aae46fae07c30dad403796c98ce74622377214adc2d127b4a178462c19a01e80074c37c2300007b9eb3f6f83045a7a34e61d120b6d468, 0xc07a01afe18500dd9b3ce8c2e6fa439602b928a42cc6833094be18e1285d9ea8010019eb3f6f83045a7a34828d193273147ca5947b4371e0780b4067cbc77d703e18500d92741bb90a56e6341984a6384a1762eef541f800, 0xbeebdc18800e0692a6315b1ce10816000d0c3db381b7d19be0c1169e8dc479c760e20b78044e39cdb687425ce5e7b94664c8d1208981549325c118c9daa7bf93867ecf40041604e07a0ff5583184781f8be02ca2df1b6e0d, 0xa01cdbe8d36bd80204e61fda141a8e50ef9333d6f8305a31a37385bdc42579699328c51a0d0b37b64008c6e5f9f80fc3a8343586e356d019f0a3e5215fda05c8dec9e2ff011982e0798cddd3af60b26e57e5c8b99a4159, 0xc40bc6806a394039b700a01b46f6003f0eb2668c2d26d78841a1ac3705ce4fdf0609a37385bd2be4ca31468342cded9080004e2e0228e6607967e6ada006f67a5c8b98910b124a286003cb30c676e983d00005e34006, 0x5bd3732636cca42fc03d9bdfd41a8737409d8581f89f19ee2e0c5d6afe4912cdd507e003688c809c002e9d7b0580b0000178d00d56f4dcc9f930e2e5217f66f468ad058fd859f5c2e8a76eb5067163241f84600062e3983f, 0x8759306b0dc17251c6f67e6ada033d64f6d99f16f59bdb2100008c69cc3f83b83107a11a67e5217fcbe6e02c38b808cc0f2166a6d4e83f2e9b4f6a8a13902c42719e252f49f9aab78aed0fb02c001b47c804e00005e34035, 0xe219ea4c9e64688c4b80d0b37b677f01f8350e86b0dc17393c6f36c081398009c518c0c41ecdc0589e9f117478d4394101f001a340b80536b1a00300736fc40c168c68c0d77c76095fce0b4c993cc5c118a341a007e0d0e5, 0xc9edef2967e6e3a0065b6c5ee2bfb46023137d16f4c31a4fe82b3e60babf17f622c4799c0fb66629cfa814027dc3281ba88df20b0160003171c01600002f1a01aade00c01f26005d19a377c1822d26d7b034636e39657f38, 0x6f7948091b198629423e8d5bc27866e7acfd7d17bb6c6e3a006582ca1cdd05a616c442d80ff3ea05400e597095fc439d2ca9b27ae1d447e9a9a431cdd182fc14902c0000282781d076294238cdcf40c82209d0246c455302, 0x81e4f2ee15e8072a819000f23df4194c307af3019000a47ec81e800796740d6971064000190440580deb206aefa19de5e91b926b4b8dcf3a00b0000b11a50381b8000140742783b0f814840044064274588aa60580b27989, 0x38e1002273d19a2b0200000f80ec290803d44657ef5090a63c2200001407427e52cf59f85b9475eedb46360dd01beda603f5f8bf71104000020287dff34e0fc00523f800f40077d064045e5bcc9860c800791efbeb41940e, 0x8c001d5fca0b00001bc00802495320d50a6000ca19280211c00037363eede6141022170c940008c0000504f03a0ec4007c059593bef910cef3d05d5923a0c98003d24169b2795e77e7f661caa79900dde011b9377085808, 0x58100ba0466039481b8547a27ff28e02b4c175e33cb02264bddba2734f292f91d23cf902c0f7de0987e1bbe1e242dfa808510674c3030bba2d346e8c83611c0003708d30de33cb02211dd139a794474298544befb42c261, 0x986714f3808236439df05a0000282783b058100ba04660394ad30370a8f4423cc338a6c4f3fbb01046c2990e77c84dfd3ffaf21647cbeb08e001d40590b20016ea5f324fe5e27890b20008f20b73c14c0000a09e0ec0e87c, 0x796044328f1812653d839a794fd48e853f90a21df0f721608c183d51681d07da18d7cdbf1102300007405602312d145ab590e80036568b04608c001e7f7614cd50640ca0000504f076100ba0478001590982c08cc07295a6, 0x770eecae847000848af53262e834185593a0480b8bca326fddffde27cefed32040000848af31741aeb6ac93c3a0482069717946ac1800001413c1605d0805d01b84660394b28da6c0411dfc4004261582e1257a2f98ff85a, 0x7f6f9dd182b4c8fcc3b000d15b241582b001b43c6011021011e7195746e6fe593cf5ce803b000da1e336925df02f882e8000140ec2781d05808d09564080c132931738c0208590d0b4168003b308f6d94a3f77cf7882d000, 0xf48fedf38884c86a1d2076001b43c66d211c045a77ac021e45fdbe74c8e91f9cc332cf35d1b9b23e98951939766f0dd917c1100036878cda5d9e5540874865531ba31080036878cda423808b4ef580402ebfc8081dbd2195, 0xd11b280b0160000b011a1262e57ab20400b4f1d4a08423f73ef105b7ee221e1193110000160234255902d3c762ef2849088000ebdd9db67ee0403b1957ff73c9008400148c3b076001b43c66d2022043d634e11c1d8423fc, 0xdfc224000203ee22000084d2021000689108000d43ce2c21680002c04684ab2317a645782d3c7110fec0b09a2340580002c0468498b95eac81002d3c75282108fd59b9f4c8101f72e6685fdbb14c8f5c0b1f4786058006cc, 0x7862273d0b7118bddb68c65f82f68788e0000282781d02d30c16023609949bde4f4255933d67e16e51d7bb6d18cdbb06e80cfbbedc939311588b1250f6ecc573308c00070c5ee2211400046089d18224000800f80ec6a73d, 0x760740504f05808d09317342fdc0d973216022b2016986f1d8265223558d043ce7a86a0443f311cf80ff1f2112f0f3d0b7118bddb68c65f82f68788c0000741d80a09e020160234255900b4c378ec132937bc9ec5cfa22e, 0x76c4f44700062e84ae39cc0b6ef1fb892036835f0093001525f60920000b011a12ac805a61bc71196e42dbb611c0004202c04684ab2016986f1d8b973342fedfb81b118fffd8076350f3adce9375e7c48fbe0ab283446000, 0xb9ef08d72607e22380008e05808d0956402d30de3b172e6685fd89a7d6250fa09e000238160234255900b4c378ec5c833e67d64f4fa1733422504e800a46ea84a00005808d0956402d30de3b17040f982d7aeac623849bfb, 0x78ec5cb99a17f62304e893763ebab1920b9f564cb3d73e85f5e188c00148fdf09d0000b011a12ac805a61bc762e2382d40df61789fd88e000238160234255900b4c378ec5fd71f1ac62744f5dcbc416dfbbe381b6d9e091f, 0x3e8435ed8083f9eb83908902c001fbfc474fb402586b644fede992141ee8035800f88e9d37bf7da16dbc640ae9627883120736e7c35a0d300659ec06b001b43c63a0410839e739f95447de009e000238160234255900b4c3, 0x7ef6d9f18670b777011bd27bd2a8fa40477af644aa4704600261d63bc4fdedb0670b64f411a1179a6b811800ac6482e7d5978465906bd80460002783b03a0b011816424c5e61d6478e238465dcbc416dfbbe30d76d9db3c1, 0x57e1a7116be430c7846069001b3a9d88c0000282787c1000ec296171ca2279eefeea0b2d8425c563c190b18f2327a834b7562456a0a48918e2193641e2241a4000ac19a224006cc2d61c80004f03a0291622fca40b0005e2]
private def sub_c_0_5 : List Nat := [0xa43977f08c19b3cc460000f82001d84f014074291ea233bf98475031fc1965db130f949bde4f57e5424288c0001f02908007613c050e5ac8080ae86741af3508bf70101c84488de7a81f7f750122ac4c3e52306deeb464f, 0x146290006cebd028c000520761f38009ee1f417712655bdb64efd6213e00279cf6db22780001d0400b2b215d0ce835e6bf702c1a49408c11c1a4000521001f00503be7b2b7460cd1e9b58612ae44f4bd8d08e0000ec05080, 0xa1f720c78a700013c0501d0a59fb3d3e3292291bd9476db69b27e80306a18a836e48724b7a4b38f65a4528000140743e04f0a59fb3d067ca5946d32c815edc7010ed3de80f406dd925bd06d09f18d0586f0ab82781c39850, 0x7778ab2208ac646811d320b7770342947ef6d9e086741b0084c869cf40801615d02c294040c614f94b28da659177501e8c5bc2b05473e6316745a800d9d4d45400009e0280e880cfd9e9bdb6db4d93f400b76dd9f586adb, 0x28edb6d364fc1a60f400b76ddbedc934c4879f586b93be21c790312a97999bb0b90000741d80a09f78ab2208ac646811d320b7770342947ef6d9e086741b0084c869cf48441015d16a4a19e008ca4318538b500013c0507c, 0x5819d06a110b62660115dbc4fdedb294783770343e302c1a73d67e16bbf9840b9ca5946d32c8678dc70136c4062974067d010422ee8da53a31b9f43db620d05280001413c4001ddfc81f3f67a05959033a0d422821bdd68, 0xcfd9e833de2ca5946d32c815edc70118967a7bd01e801b42d4a48eddbb24b7a09f18d0586f0ab82781eba8501462d40007cbbba37460b516a003674a716a00363e8a01a034000800140743e04f0775910456323408e99020, 0x50cdbb7db924878c73e94461ad35c986cc3799d363206ed57b0be8d5bce005c8acacd7c544a8c5d62d40001d100148a494c96c5e6428b90001f03661c51ee0631635433085b51a20d80003623f8c41b00000a03a1f027852, 0x9e0ec3e0521003940408915bcf448efe1720000504f03a0ec4007cbc4fdedb05bac8822b191a046a51e0be3a64a8aee0a57e00341002c0ce83601260422264ae8687bc05b3d67e16adeeb41476db69b27b45c1a60f400b7, 0xf82001d80a0a4076b2208ac646811d32040576f13f7b6c16d4a3c1bb81a1ef2a27c619c0b20d804265e6a60058296023f001a2d4f50e517223075f3d11c3347a12ad1dbe6d364f8f62f01a2b5174034005498dc2e80000a, 0x90a2d40000ab4c54d643c21780002907c1000ec2780a3803956f0cd1e9bfb6c8a5e0c23ba422cb3b94ad3153590f085a80002e01e340355bdcfb7f005db3b5b9c0e2e0dbb40368cd1bc9cd393544fa158d1313488c852800, 0xcfc5273d15dca42ddbdd6845851db6e4f68b834c1e8050cdbb7db92c639f4a23930e21b30de674d8c80a610a18c2f6498bf0001f04003b09e0280e8523d43945af3d233bf9847509e663f832cbb622f32937bc9e540c2abf, 0xd15b241502a0000280e84f0a41f01015dbc4fdedb05b78358df192816b9eb3f14917edf2d3153178dc70137b1db73de168092464c520da4801c830f0f18708055abd06981ed9eee03fb67808a4001b3a7b8c30000280e84f, 0xdc7d2aa7b1817f2c077911aaa31000052dc7a30b491217e0003e4a59408645e00003a1f01d80802cdf05ab3cbba80f462de159cf85459d6302d40000a09f69856ac8805ef45a800bc4f8dfb85bbb8845f8920054f0815000, 0xe95b8f2956883d2c0968c5190bac648c5001a2f656cdd15b3f64a103f077aa7249b2b459520c900060c55b1ec0e3200007c076200291562a84f8469bf0ee3140003b1001f027f3d14f9e8630a70001f01dedd925bd05e68c, 0x6dccbf01983c0f9f595b0dbe20340000a1001f01de520115900b0a740fbf9840c5191be77e6fae5fb87774a0ab7bcd022ebb2a342cdf3814e0001dd62ab4994640001001f371d5ae5fb8462efc18a0000504f1001f01d8bf, 0x1b2f66e8a01202d90a6d64c9cab88090000ec0504f03b5910456323408e990202bb7882dddc0d0f79512947ef6d9f186702c035e80a40101c81513cb9ef08c98b5ca4deeb464f50c31053e8dd182b044c1bcf59f8a3850, 0x7ef6d806bd841a8442d899ac646811d320400b14a3c1bb81a1ef3e36f75a0a3b6db4d93da2e0d307a005ba866dcb9f18e7d288c35c9b4dbe21b37bef8c374063db204d8318a8009012003268e69bfc3404f0027c72e45009, 0x76b7b4656441158c8d023a64080ae867bc4fdedb00d7b0835e6a110b7008165dc0d0f780b009ca5946d3602312cf454318aeb7b37bef8595cf805d9d9fe61c04800a701f40580001413c0e85219b9fb3d68dac819d045e2, 0x4c0846b191a0474c81002c528f06ee0687bc05b46e8c013a3b6b0ac016deeb45a6c9ea18a84a230651c7a6f9068ad45d0090000282903b5bda32f1652ca369b0118967a3b454318aeb555650ef3cc94c1a49901600005052, 0x82637815000076200050520f900b7f6d9227cf405e52ca3698578c367a61cf7dbc9aa958058000f82001d84f03a02b7f73d226deca3da6c9f5794300b0000282781d0a41f04003bbc4fddf185bac819d045b601af6106c02, 0x2c035ec20d0590084ca1179a9800480b054deed364f50c1f4a38691490105c8090000ec4007ce7a230520000f814840183abc6ff797600fa0000507c0a578b29651b4d808c48c367a61c51ddd4067bf79d751db24b6ec11, 0x1a0000507c0a42001d84f1cbcf77f308ea13cf832cb15b6c405800bc4fdedb5640ce16eee208ac646811868528f79e0809ab247c9e2110120000504f03b5910456323408e990202bb789fbdb60b6a51e0ddc0d0f79f1867, 0x28edb727983d00db9a667d2b0c34b282a1300b18e0090001484068edfd1ecdbd0f058002f8d01df00a80000a09e0eed315338a020118000141f01d8800a4074f50e50163347a68ee0d1ec6103434e4d5654850a181e431ec, 0x3e20348f93c4220340005af5d58c9ede27c6fdc2dddcb9ef08d72607e20340004f0140741dde27ef6d9f1d640ce16eee016012f39ed8683e930c2d4aa76cf660386b20691c4ca1179b5644a9ad7800373d67e0479485bb7b, 0xc1a8b894149df7454a22ba2ff32c3e80009e0740537b28f698c186b00148d2e869000578e81207dc034005e27ee16eb200981a0354a3ca058024005b678219c4c91fb9ef08c982c001789fbdb60ce16c2d7aeac64f5db3c1, 0x1182383e80001413c1d81d0a41f30165138c8b804128133a377a09e49bbac4c8000f81484003b8f7a3a79ed85bdc427e9cd132000400520f80281d81d09e3973f67a6386d4dbf102d260b7c3b66f6718359476db69b27808, 0x25a67c4141816a0029c0821040001d87c5bcb279f5bcdb229c000520f82001dade380334460f4db32b452f48b3a2300007c0760280ee8dde67a835e52ca2cf0518a400013c0503b03aed9bd9c60fb93c0422e2a04a04c86b, 0xc04626f13f71db24b6e8c58235d45188ccf59f9b60c62939f60b0db11800005052c04626f10de15704f03d750a028c628000a40282781d07794ad3651bc4fdc2d808186b784667acfc2bdb61496e229f3ee80b3b6e86d8cb, 0xab2f09239f37a0fb9073d80d2fc43ee52ca36996433cc04290466f83046d472a03b342bcb76d91876f000a560580000503b0f994ad365198657a9906716a5b8f788cbbab785673eb6367776b3edd42300000a0f81482781d, 0x1413c1db3cca47189580816a002023d080e1a506bf07dca8c46000bc503661bf7b6cf8c3385bbb88442020e7b2f61ef15d3e6f39f88690fa0000e80a0a40ec3e3c7987789fbdb67c616eee3b67820b0aebca79cf6c06dcf, 0xf80ec0e8e5c041af29189c9e6d58e1b795fc40b4982df1a316f01f68d81f9c0ab933068f32344635d46852faaa8c117a507b03240000a1001481d87c1cb948579b76386d4c16f8b3480f7f6d92dd3e6de0014ac0040001d, 0x9ecd4c0f802002000400520f80281d8e5c041af27b1c36a6df88169df1789fbdb60b6004648a363032a9e9e6e9480aaaca01da004000800a41f01d80a03a3970106bca593d8e76036a8c11796e7b0189280ca00002829080, 0x9e0ecbf602133944a81c6010328004027dc9806480007613c0e80a0f814872e7ecf46d77c564012f1e6195e02c0b09ede281a036ac87db9f4c85a801ca2db9bd9c60d651db6e7d68ba0186b54698512f897f5ddb671ae2b, 0x1865b8f7ddd1da526496dd82c3141a0000760742dade14f676dd12d33e20a0c44d2305241a500989a381a0000a41f04003b38002c668f45bdbfb6c8a5e0d677a40cf00013c050806f61af2780b19a8bb7f08e19c0000501d, 0xac805833bf77c76d804bc79865781613d81a036e7d590fa2305a801192101073b37b2f78ae97e79c328520ceca56981a3d85860040000a09e1480e87cca569b28cc32bd4caf13f70ce33f3d67e15edb1b8e7dd0036c65834, 0xab2004005e22d4f3eee40301330e5503c2d15648efad0120002dfa9803788b53cfbb8578343ed0124f49e55978482d313ee012000b53cf807018348097de0240015ef52fb551bf17ddecc9020bab20240000a09e16ef15dc, 0x282904f0f99470105757b3cef7072dbd51efba040800000ec16df924a1ea7c0680000501d09e0eed364fca4540e3008058002083e141603400564bb97882d8012d5ea5e7c01012047e43c479898a61be50d0f2d0580d, 0x762003e057e7bbf984750e0cb2ed88570001483e0800767016f0cd1e9bfb6c8a5e0d677a40570000282781d0f80edbde51c05c0f2915dcf59f857b6c6e39f7400db2c432c1a05757a102f72dedbdcfafbd9d61667e80040, 0xa649914a15ef53eb207c0379f0189b3bc7625740693cb9f565df1ad48ef1070bbb058ded9c040ca5be0c116936ac70db8e558f66a8af6815fbfb6c96ea0f7dc0414cd0a1000004f014075bde5258e1002000008015c20000, 0x7ae6a0fa4047e0f0c3efa27e2988100007ef4c8af264040268443d27ae7d1e187d422482e7d592fa208005490fa1f40013c356e6c3e800ac8005fdbe73425cc0b4c3a641002489a0920002780a1000ec0e8520f8fedf3cc3, 0x26f949172031889386280007613c0e80a0f8394da982df0dece2e5258e2becd505db22d40004f07666c9300814e002a4fcd134002e7d592fa25000001343591088510a2001ea094f5d58c460007ee06d51264040222b1bd2, 0xcf59f8579486d99f46d8cadbe74efb834db2af67f8340000282907c0779482b8af13d4156f6d9e7d3f6ce99f1940000507c09e0741d80838b69b27e5245c31128857bba51f462de1594db9f318b3a3240000a03a2d6d364f, 0x68f5dea20806800000973343ee5fbd647ce7d1e18940684e41a00003a0282787cac8005f39f4786250b99a1f72fec413f70ce1240b2110222748f92075f58de020841c269e73b114e3146494f26f94b289c558fc0f01057, 0xf813c0ebe73e8fec4d00838b69b27e5245c31128857bba4233d67e0d62b1b6b6e4f9a02b2b1018a0002781d0141483e03b29e4df291c5590a1c2b8cade9b77878af3145cb6fee492d7dda1f38db2c1ad889a000004d0973, 0x2e61444ed64092f9dfd8820ce080463f70360581a0763e8f0c4a11f240659d7d632e2821e705a762fcc538c5df0608da8e519253c9be5238ab2057d9aa0bb641a00007613c0500838b69b27e5245c80c622511920001d80a, 0x158db5b727cd01595880340000ec2780a192020e2da6c9f948b62031889446780007613c0507c1ca6d4c16f829e4df291c55902becd505db23240054918a314006d274e6a0d73ce736820903a018a0001d84f0141f0009a1, 0xab2f849e0200000ec0507c09e076b20012e668424be77f620833820118fdc0d8160a22741a0937c046906d63ab2249f0a0823eefc250c579c1d8b8bf314eebd51bc319e268041c5b4d93f2916c1889442bddd2119eb3f06b, 0xae32b7a6dde1e2bcc5172dbfb924b5f7687ce025051001b65835b10940001d84f03a028041c52db69b278c4ca4a181a000d99a236581e03c00024d64002fedf39a12e619dfb81b104080460347ccfac2d1f4f5cf82b1a47, 0x9e074050521000ec3e3e70685f0411c52db69b27e5250d24b7a6dd8f61ac476fe6106c8668c8dbfd5f70d561040000501d100149f3851b4d93f2928645b24b7a47b0d623b7f4f319a2080004f0141481d87c6f7949640ec, 0x1d815c656f4dbbc3c5798a2e5b7f72496beed0f9c04a1040001d85210013c0507c7ce0d0416f83046d58e1b71cbc433d148118dece2e525902becd505db20d00000a03a13f3f67ab4d93f2936e0d6db73ecc8d00b6c46000, 0x2e24749d9d0064ef3d69a824029d325637e44081a0e0776208041c530d69b27e5250c71e496f412415e3d86b0020003e0803046d4db88c1240003e03b10014a67cb9118000410c91040002780a0a40ec3e14f26f948e2ac8, 0x349fc854af2285e34c3f76f39ee85f3e691cbebd97d6f350606a00130c0097479884835410092000009741540481bb170400001d84f01407429016ac8004b99a17cefec24820f53eb01e40f79900de7a0bd220440f559, 0xca46c4493ff23ce79de3bf414830b6106766f845c86a3e79eb3f06b28efbc6336dc1aceb406fb3de208b21441142320b033126001d4082104001d58dd104000693f90a95e450bc698679cd885c0d5eb8f8bd8102f852386a, 0xc024c2a89a0cce78b606a7deceaee89d5bc2b09873edd56c7768930001f029108c2b777b6e8c940274001051f2ed5f0bdd48c2680000a0760743e04f0025d1fc8567f55e430054800f96619e7f76020e2e4f38e1248dda6, 0x3a00661fbb010717279c70926c4ba093424f104d0560b9027d8093000005091e73625d1fd400af215202c097a29787c8537e2fad5189a00013c0501d0761f0041c5c9e00661fbb3ce6c44917402cf95fc8540ad001fd579, 0x7a6f845ca5ef999eb3f1477dedb5b760d675a033eefb3de275c988a2296ec466ed19200000974800feabccc3362080f3fc379cf87d70f9f98f60333eb414e78648000026c410212134f104d000426159df0c500013c0503b, 0x41eec041c5c9e71cf397409246c498c57f55e44d3f90a8325ff8557d64187cbb5772f85230490000281d81d09e1f000cc3f76020e2e4f38e124f391b362080498c5134f95fc8541925d1fd5790c169b2901623ce790616c, 0x28edb5b760dd019f77db9311426864a0b676f94357cc7de3240007c0025d00b1ef13a2308a6edb763240004f0760280e80838b69b2964f00330cd897402c191f5b3a50c3104d00073cf6c9d09300013c0503b03a006619b1, 0x2d30ce29b1b4d93f290200923250985c24bea0cdbb10ae1cb3d67e28e275b6b6ec1a45098680cfb7d9c98490000ec0501d09e12400cc3362080041c5b4d94b27fbb3ce5d1fd579103eb9e73dd1263e4b6247172f733d67e, 0xf60e89e53f50a6a236e8ca1076212b6e152767a6ced9106000278520f820041e1617add342d0e23220c003a610620c0018b8643280000a09e07400974ca2718d8fbb04071dfcbcb4243240003b01413c0e87c12402000974, 0x2284c39f59eb63bb44e80001413c0eb7bca41c9eb23045ef7c678000760282781d0f80200085619393dbde528d3808c4f030b85d1e301624afe5e899b42415c2340e7979eb3f0afbe8194088c66d8dc478e7dd0102587194, 0xd11b240c8190000ec2780a0f8004ba04978c248040164261582e0c9c9edef290831620dd090cfc2a274cf3c55102476c8acab63d7b88920001483e03b21024848e8c5bc2f39f5622a926cf30910000ec3e092bba2756f0ac, 0x5444187c3b57ba7dc393e113a2459da867de1240003b01413c0e8086f7948590910e4f74fb22f7b034c0007cc2a2476c8acab63d7b8891000004ba3fa1a55e602bf9425001e5811033eedd139a795bc12f91d0b02f0006cc, 0xc05a00cc539e08d55bd379c3d99ab609d0013e67b0bd1240000504f0025d2000adb4d93f291c6363eec835b930af01ffbbc2382440003b01413c040012e805824bc6124feabc8d2178152002127ca34ed364fca4718d89e7, 0x2e99eb3f76815e319b667d61f4388cb1391199e48b79a72350000800a413c3e00a002def28e0216994a34816dadbfb6caf01590783ae071242be8217213a34c4900031718c69800cfd9ea3464cd568aad337ced0dc5bdf03, 0x3121d4449191b122136075001b3aae8d800013c3e0521000ec0537bca3808c480838a006348162381085a0bd6e82486a075232c23a8685910ac536320112320ea892000028278800a407400b7bca38085a37417bc0f291c5, 0x79c00492c050a9010ba400424f940a8916f794701703ca42c8c39c58d2fe839016362f34830f8f86f01f08920c8ffc9d0550842d05eb740eb9eb3f76815e319b6371d00c3a8711962722333c916f34e43a80001420029602, 0x9e0040404915b0142a4042e8496002127ca055fd3ce1227143a95d1122486d1ac10300cf80557de1d4003d38206508d91e77836800054745e9d30092000004ba064794ffcd61947a62240003b01413c4005203a020248ad, 0x362150c34c338c57464e521ef93d280c433cf143a9f63e0ed1f87c9208eb8110007be829cf3de23c4e9f38750000ec278080922b5e70720025d092c057f4152004040eaf184d066f5ce79ec0220440036568b0440880003b, 0x102b4ba0163ce3de619c62ba325e5e52c9e619283d51888bc4d00007613c050012e8fe82b3e60102b40b0b10406c6618c9c9e940678c41220001d81d09e0280404915a004ba01679c1c8110b11a42a81b820808f99fd212, 0x756f1fd33a91c6eb02409027e1bde6fba3ba5f4d59032cef79f918020ceb824000d90eadd33c71c6eb1fc8700def306d84880a22e073e635499206c01416474c93b2090002001927fe82c8ebb21b60001d84f01407400856, 0x7a28482309a236ec4390c44a169b27e5238c6c7dda6430a1201100031612024000d90eadd604811f03837bfe80446ddf3bc272479fb848001b21d5ba6d98eb07240980af47491a977cef1d28482064789d3e3090001d36c8, 0x98646cf386f0001483e03b287a3b7befcb349cd01e15ddba33b6c9ca5fdd037800076028278012e8fe82b2137cc0204d250b4d93f291c6363eed321850901240003b01413c040012e8058248ad0455e4cdbe67f415848bf9, 0x25d05e3f9986715091e7f7793c23053338190458000a41f01d880d1dbdf7e59a30438b714d35bd7b1a033e33e7626c28c1060001d84f045a3b7b8080025d00b3fa42615892bf97a266d0949208c126cd06f3041c841bb1, 0x5c81bc0007c0a46d4c517294bb93464d31220002780a03a006bc85c2e8058393ce7ba2b44188b0a9001093e511f30ce33c6ca47d917bd81200002780a0035e4393dd0b85d0d89e7f763e5e306638ae7b2796c11e0002780a, 0x12033c48c822f263cdb8bde282d269c1bd18088003a817c240000800a41f01d84f044518a1e8edf8020009740de172bc890123208bc98f36e7345ef1497b34f462de19bcfa52e7acfc8c46349ba002b571c05c441505b400, 0x98671864e52e0780b2789015e33e0f0419603dc6574a2ba27437886f6e3ec430000b884f6abce762357d47b07f61bc0003b0f80280e88009e148040012e808b7e68e286518378b11a4081fd1b142615a619c619394b0164f, 0x1233137cf2ce6c69c24800e5e2477f1ee1fc9737109ae39b676fd50122003716f5db33567c979e38268006e2deb34ea76f81220002907c09e0741d80a045bcb46ef3f3ac70891ea27c398040012e82c4690207f46c509856, 0x49f7a44d00007613c050010935e42e086044020ba016178fe5e8cc338a848459b13cf69b27846de814c7ce527d6a184580009e0ec3e0521002181131c27c39b796f3d1a0200097402cfe82b1257f2f44cda12de8126cb738, 0x6f6a1327bef3382d80000a09f30ce33c6ca5698590b60000ec0504f002126bc886044020ba016de826a619c678d94ad30b21340001d87c09e0740b022de82180097409217045854800849f29eade7a34041e711e106ee947, 0x73cf6c8e7787822680003b09e0284d0860025d02485c116152002127cb5e41100836279fdd88ff983e4208666f6e7b2786a338fbc3500007613c0509a10c004ba0490b822c2a400424f96bc8220102d8d89e7f7623fe6041, 0xcfa501dabc0f5c461e34dc53e0880003b09e020391c62ba1047b8b60000ec2780a03a2180097409217045854800849f2d79045bcb4680802c2d8354c338cf1b296513ecf6123a2f7ae105300f77443604d1940d4000ae97e, 0xc9f202a400424828303b32501a80004f15a615de0490001f02903b09e0280e8012e80201168dde43989f1ea63844b3d67e18c2182485caf222c2a400424f94353dd0e52c0f317040522c5b1e7082deca3b6dc9ed174036e, 0x4244f523c107c2f75048860000282781d0025d1fd37bc9f6981101640615f3d67e0d651db6b6e29383701e80df6208a242e730218575b210c003ae34f3902180004f014074009b1040494f38226f793ca8b9ef765d09599c, 0xd01beca48822890b83c34f15d7b43500001413c00fbb04479ca7b7bc9e54424b9e2d86c41017424a1a8433f97a3f21090f97fefae000590d40002780a02c088009b13ce3ba49174040495fd37bc9e545cf05410d001e03b3, 0x78c6c4107bb3ce84c2b05c4c8fe5e89e842450432bcb10c0000504f03a004d8820f7679c1117402cdeca78eeb4d93ca8b9e2d812435579336f99fd492406419098560aeec5fcbd11939eb3f06b28feb923b6d6dd83701bba, 0x45010946ddde9248a908fca380b81a033de15f3d67e18cdb1b894991e2f85f0000a5239b5b5d15d81e42411a082f80000a0a42001d87cdbbbd0729c011dbf9841b219a320b9757dc3b92ad8b6000ffdde11c11600000974, 0x74290222a4005b894991f239b58aec0f0460b097194000290800761f36eef438023b7f1b219a5c86c6e41920000507c09e07435652b4c714430bc003eecba0548006c4f3bc620cf01fd5790403e5eedb911664c59016, 0x6d82cc657601920000504f0f82002901d0d594ad31c510c2f000fbb2e8152001b13cef18833c07f55e4100f97bb6e445993544fc5300b202c08a02128dbbbd24908fca380864e7acfdda06336c195d803b8d829807f0c0c9, 0xde854a0008f1f2dc4a48c911c46503f50ab0b065c0be0000740504f0f8148400c90d594ad31c510c2f000fbb2e8152001b13cef18833c07f55e4100f97bb6e445993544fc53001616408a02128de924b28e021219e86a0c6, 0x2e81ab295a638a219fd579040f187cbddb722f02a40011e848833c0165eec110168084a04599316cf373f0be1160002780a03a2001d87c17c1ab295a60025d0e2bc6362080433faaf22c80b1e720c2f02a3c0045010946dd, 0x1b007c0001d0f814840371c040800b0dbdf05a7b05441b0dac0fe0703e0000501d6e20050960231224010016195bf37be8e9b37cd3536b1b02cf038501b60000b492de880c650c9000ffddf91c17c0000504f03a004f39b1, 0x44e6640f80001413c0e86aca4dc4009e7362080ba5a638af18433faaf23e4833b53eef85513f1178152003c017c981f793a73c84bdd99379a22c5688f1659470102202d9eb400c66d99f1a5b0e1924a1e820a48207f46ef2, 0xdfdb678372734e89d9b9a46634380f80009e0742907c1000281d86aca5698e2886178007dd97436279de31060a9001e00be32622c11152040fe847d79165947010166e25240f8e538002c5b0cd1e9a3b7f6d9e0cad793c8e, 0x9ba7b8038000142002907c0763979e91940fbf98475019063f8325c597bf37d6e1199b8e7355beae1a80004f0a41f04000a076004ba01636208035652b4c715e30867f42f2bc8541650004788b03f9f8e000b16c3347a2e2, 0xa41f0279c03d407ce3652b4d30c110012e83347a2e2dfdb65576f9e0dc9cd393544fa158d13100fb8953d6933622dfd05624a4a59b3309a222c0008034ecdd98d0e1160034601700e9ef83005ddba36d051226a5c8f4c97, 0x14a0000503b09e07ce3652b4c004ba4c378c0587288b51023dfd2500ae66c5903733c849e288b00002827da6af23485908f0000282907c1000ece00e502c1a96f0cd1e8b8845efedb3c185298c349d22cf88b0002000503b, 0x78ca2047bfa0ac294788b2812fd7d808f00013c0501d03e294789c6ca569800974986f19440221da2c41b8207e884875bc575c7285900001413c0e8012e807e61bc638d94ad3283510088768b21620ddf82121d6f15d71ca, 0x320648c80005f8aebd77ba7d8648007b2f4d051ac79e320004c30025d0323ca3582c8004c30025d1f2a1214afd4789251790002a0a5000004ba4c378ca89f8d791e2febd80568122940004f01407ce3652b4c004ba4c3, 0x4241800abc61902486d7c3124000528012e930de30f124afe85e0548002c86409235826a01994134000788c9238269cf3d9414268003c07824f4648001a4849f28920a95e7780c80aa2687bbd97a6828d6081126fbcf80c8, 0x6d99f463651c04626fa703002240ba4c378c0880b3fa1795e42a4004241800a8927fef2844855326577e197e7ba2b5cf1f62c6ed5ec1532548be496f4dba80cf78fc91c515aec84190000528019862f02a174134feabcc00, 0x1901582e1257f2f460499b4247da496f4797038089ca328b65d139a7947cc8ebde18ad24a714812fbe0c159c994bc4640000a523a47b6b15d81e08c1612e25c0000a09e1f00e85203e2685288f11671b2967e6e3a02d367a, 0x236479cd3bc3281d400056424f9df77b50de5747b8753e0fc151ba27de6b03780003e004ba09a191040230c8000119090460000280e84f03e2685288f11671b2967e6e3a02d367a6d99f463651c04004ba4c378c0880b30e, 0x9e074110012e80580fcc338cf1b29651b4c2404588f1902c4690aa06e081fd2124261586786f0ea3dcaefc3f6eec4cd8c173c53b7a11c1a8eb87e1ca546f140f80000207cba4c378c320588d21540dc103fa0de159099e8, 0x3a3c400a132baec45385c2e930de301f04405814bb3810061d714eb4d93c6065258c18649057cf59f8359476da52306e80df6209219448401e054f5cbda0a40000a0763942b857001a2365018030003456c90520a40000a, 0x1e284caebb114f30c0f82202c0a5d101c328775ef40875c53ad364fca4b1441857cf59f8359476da521b760dc07a033eefb104910a2075841b58b4a229fc0a4000012e80583d8aeeb97b43a800d99a236581c0380000504f, 0x74fe37c3ed27f5e27c784d7f20a4000019862f02e2132e80487b9e8236479cd3bc328048000012e930c5e05c81c849fc812426f18aefc3177eddeb0c173c47014bc53ec7d5ef8120000282781d002e78ba05c81c848090c1, 0x44498009947445d00b5a6c9e303292c692415f3d67e0d651db6948c1b80f406fb1045103a88b69e2b83c5ed0ea000c5c301160026181f0025d00b17f5dedaa7f07500062fd284d0000a76878cf5206f693f764468014800, 0x25d261bc603e0880b0bc426170090b114a26a02bf97a3f22048290a67d9cf04d7963ddef11d3284e0629260eadee3494eca5945dd22f5118087d0b6925bd36e8b4cf59f8a5b6c290dc43be801960604b8120000282781d, 0x1413c0e87c0a420000b9e2e81582a400424155fd4c378c07c110166f71a47692aca594787861925bd117e021f82d85a67acfcdd1b637106d9f740760ddc32cb1ab591c060000010241502b09209c0480000a0f813c0e852, 0x2e8ffd0985cf601200a8000025d261812154f28590157f30250919479604009000014004ba012154294594c3794191e30220a815a003fa7fe22509579326577db8607bae78d50153ec4e1d73d820a062d364fca45440a800, 0x18aec5f340ef5c824830657b2ee9e21521d64a007e52e1f24b7a37bc9eb142be7acfc1aca3b6d6dc52701ce5d01b8bb00823bf0ba6bb4f05200363e8a01e03c00001362083dd9e72e8fea005790b23e5f5818000004f39b1, 0x6dadb8a4e0dc073e3406fbace20a1739815dd72d9018000004091b104079cba3f97a28482981503017014fb002a0000504f03a1f029080002048d88207a279dfc8530c90249d39e48fee80aa1223607c1117402c84c2e086, 0x5d00db9f4fdb3a67c26800d1db59794a1053d701b000317174148000141482781d0020542a1740acfea000123ce6c6bc8201f2199cf2477a0089d992878cf63d77bb3268480f816b4d93f292c61dc20c2b861cf59f835947, 0x7345f5e29f678cee1ee40049e0181d64cb4c7140300000d1a00beda54a3c0dc615de6398c179d82bdcb8408782f39c0300000cdf026808c2a0d40baa51e1dcb79f9d00c00301006db44349400506a66375a0313da37462de, 0xad001090557f55e4091e72366c41001f0440587cbc60ccfadcf247418f61e83b3f5c4a00c37b8d394b28a30c046240370fde9b745b0afbe80db41a0495234c318180005d1d8a137f434abcbdd1ee479cf7c80a891dec20b, 0x78cdef2928816d9eb3f371d00c382aaa27dedb33eb4b0444f5e0149ca3808c4df4dbbbd24901f0c3c3ca9469f7664f41a0406d7ce5a6f82ec3281d00003b80b81b5d56b2b3771451660d80004f0140742907c02a004ba054, 0x3b9fb3d01603e18787e02312004ba0540ad001090550440da5a176483238c11b5ec01dda30621661346b8360018625594c09a0000e80a09e1483e0160025d00a8567f4048f39b10415e5eea097c220515854800849f2fae, 0xca3808c48220020542a05602479cba3fa362082bcbdd412f849ebc0ca454a002127ca207d73c65108ae34855544fbc9d39ef7664c0f816925bd36e8b6cf59fbb45f46d8dc4a4e7d075b641b1723d336c1b0000142002907c]
private def sub_c_0_6 : List Nat := [0x3bf588028000f80ed836d9dc2a26b10170001483e0800760e80b01f0c33da6dade00a95b70a89dc936ab134339a5c3474af932014000178d00d402e8cd1ab279c49600a0003e01f02c5c9021e99b60e80000a09e0743e37b, 0x3960d66fced4ca05c000520f80ec0b01f02e4507acdb39650c30f0fdf277f777381b073d6f4da06a0003e0520760e80b01fe1e014da98a397b924b0d89bfce16f1cf9b405c0007c0a40ec0b01fe1e0176cb0602f38cc0a65, 0x36a62b6fed8b3db640c00009e0280e80102479cd88202e80542b3faaf2f7504be10a900109055103eb9e32a27de4e9cf13d780f940f8226f794b28a8806c4a1e820a02fa377902f02e0003e05207607c0b0172283d66d9b5, 0x7b24ad16ef4dba2d80294736a62a7c6e4db1c076c8350000282781d0a40ec3e01500204bdd9932e81502b400424155fd579362080f381f0440580c3dd412f8440fae78ca89f7817b4d93f292c66763b82bef4dba51c02cf8, 0xf90f67c50360000280a8012e81502b400424155fd5790246c4101e704569b27e522a2e781aa09418f75f58f906a0000504f03a0ec2907c002048f3822c9f69b2915173c6c47703a030057dd9932e81502b40042407c0b3d3, 0x73c829d98227a04a0d8bbf20cf19ec7ae040831fd13d7c246c0b37b8d394918006075bd36e8b600a2bf6fd4700c0000097402a1502b400424feabc812362080f38550300d40b8f90ccfadcf20c06c05c003a806c0d800247, 0x2c048d89e704046c0a8540acfea0021202effc8f39e778efd0520c20c4f5ec3d0766f65e33e13004a0035a6ca43b9626f4dba15c0294736a62b6fcf8b3db636c8050000742780a0f80040a8542e815a000177fe048f391e, 0x4be018000013900140000100a0040017400a11803012134fe5e68540acfea001e7f7664c9ebc017c014000050025d0588d21540dc103e67f46c437812000004ba00508cf9e0802000c0000504f03a1481d87c03e08800974, 0x2118fc9c87f405800001dabb4c0a9097ed0337804e8041500a800003b57699c87a5ea87bfa6242018091f67e46b0bdef0328ff1df91e02a00081fcc77e98130bda02400000ed3391b55f53e578aa885884e356fc9f9c06, 0xd00d2c0b820ec080c3b8b35744d4a68b4bcaaf81000001413c0c65216c2bf3d6f492427cc38c603f22c100000765c0c419fa3007c0003b25a3bc88d55030000278520761f36eef436a628b96ebdc82b66a701db1b640b800, 0x30e715e400f50eee5158c41737750181fcf59f96f0ac18cbe6800200000040501d0f81484004fca380b29090b4deec0b6d379a775e61c8daa64e0305480ef48869282a6ee515fae790a8c75ef4dba2db3d67e6d8dc4a4e7d, 0x85ce60570789917515d0360000ec040492d80881a8000761f2ee90840607d6f0ace7d3625ec9b3cc088000010141f01d84f03a058508d5dabb4dfc909f76f34c99c880c4e9df906f50ef3dd1dd798f95e9652b4c0800419b, 0x40501d09e05b69bf9142427ddbcd327ea0e46d580c4e9de39e3baf302a0d5040ded9ce4f06a4347749206c2d82ba2e45ab11ec8200000040501d09edef27da6da67236ae7acfc1aca3b6d6dc52706e03d01bec41144, 0x7d1bd05b0170519eb3f0af6d99f5a4a4106e0eb6f046df3bb6a95bcdb20dc0059aa2bb58230000761f3756ed4acb26ab04a074000278ad5741844fef830545c1b800d15b24140280000742780a45b93dbda2bca4ee4a9836, 0x4a74602a8000021f02781d0141481d9efca5b57699c80a901e496f4dba2d81d67acfc1aca3ede67cdb5a2e0dc0611b40398df2e4a1357b90686839a65a9e1240001d0020282787c06cf310537b21f948a9bb9f5cf2151a87, 0xc1a3371f4a9a72677f6d9597d442b0000141f02781d0767bf29533a6d4444b1474781800007c1002fcdc8560000ec4007c0ad4577d21943a2fc2a8d00aa0004007c077be776f060aac61a033eb9b5a7710560000eebd9e6, 0xc1b80f7121a84c358510560001483e08007618f71113ddc55d0c86ba32700318000a41f0f7a0322534e8fed912d3568ca560c6000290800f80ed01e8cdc7d2a69d18dfdb6565f510c4000290800f80ef6f6f7406c6096856, 0x10013c3e03b015b8797efa0abb7b906f703e7bd01860a3fbbb79f3830339a8c0c62f263c452314042c04dd1d05b5188a83e1ac0b4003a807c0f8000520f82001d84f03a02b6f6f73df9482b0620c1bcc318f40d651caab45, 0xf814827855dbdc837b81f3de80c16ef9ddbc195751997a812d011940ec238a09be00318168001001f01d80a0abb7b906d37f215816b183aa1837182d0001483e03bdc21576f1ef05ba3371f4a9ab461022c9a320b400052, 0xea03355f02f08bb89140450001484003b0f9b4dfca033de07c24855dee0b73d1ea0c023b7f30836426caa02d0001f0290800767a8e898c34815b9ef50365c1965f400c00002907c0140ec400cd1e889f830c20ac0004003b, 0xd00dbb06e7ddf6e4ca25870f1b861d849001be37b84911c188248000a42001d87c3d470066f5005fc1965ee2dc7d024a4964321880000a09e0772967e0d651db72f9c076ddcc6f98761240004f0761483e08015b9e8476fe, 0xdc61969b3180cc0001dee24ca77ebd86500014a1c02f43418c0000a09e0743e0520762b6d3652df01245b017e1e278a3f00a6cb7932b18aaa1240000a10013c0e87cdbdbe01c0adb4d94b278456daae824efe11d9f835947, 0x142002787c07605b6aed3390f49cf0a1212f37dd3f9f7664ddf8547660d8eebcc414354833bc80d01df2837b4d93f290ee05a2b41c0490cc51c728b611dd4022efe611c192e2cb562ae90b06205a0000e80a076d1431ef2, 0x6d994afa0af0c3c3c84816defbe19432ac580da7f878521b6557004c69417b0eee6bad4c91f2f06f3ac020006f4dd334622714d9b1603700062e260360000ec290800f81a87a0cd0acd0f7f6d9684c6b7100700e0000081d, 0x3baf3203fa87caf481699b256ce83fe52e0780b279892a643ddcfae790a8d43f0f0c201f3d67e15edb196b71cfa90402544378daf03837dc5bc93289f3bf3b4e580400014859cd40a00dc000010140743e08009e14803e7a, 0x274e79de3bf20c081d9a0a008020cd8ad06a08b279fe2dedee34bc8ca4a8d43ef405a10b710b81b0d150d004001b3a5f02d0000042900a09e0743e03b02db4dfc854040ecc508d5daa427ddbcd3267220313a77e41bdd39e, 0xf9b4f6a84e0a8ff856864390f49be5a6121808e2bae23854811200107bd36e84205bb88da3613660e00007c9792e77682d001b449f8200000041d84f03a0280b6d5da6721e90a17f2f94848d5f50153ddbcd326776033cc, 0x9992bcc5045000028760eeca41240000101413c0e87cda7b54270547fc2b432038ca4def27b0210615f7a6dd0319eb3f1476dadbb06e80cfae4c2295173c5b02a83adbc0e00003b0f80b666738ddb310228000020282781d, 0xf80ec40052b4d94b27bfe15a20c2be7acfcdb8a3e7d68ad5045045d1bbcc9f31cb502479c72c989be42280003a0282787c0af9ead36526dba00a3e0dcfd93db767d72620c22914261678c56ed118114000521000ec3e045, 0xbcc0886e4f75c803d73b84143f0331b40c6d85a286600007405602313b8d360a868ad843300000213c0501ddaa1382a6d3390f49f91f6768418323fe3362b41c0490441c8f1e4f2d8e788e3b808a7f81c0000020740504f, 0x3cc5c37c9829da1a800468c98891133b80de0000080a1001483e651c0401f290afe1fbd00b6d3daa1382a4027fdbc0d89c8f7617df13cd039019308171503f04fb61366609a306a0000041d81d014023699c87e41936abd2, 0x74c3643a80000213c0e80a07605b69ed509c151ff402de06c7dd85f7c4fa8103cd038774e44064c20e1e93f23eced00404920c19803e7ecf41840c4920c8dee34b6cca59f4a93715aeebb407ae770829cf1630d41be58c9a, 0x36217df51c87a5eedf13cd03901930bf23eced0101dd070020249060cd24b7a007e1e1873d67e0d569b27e5258adb8359476db9f5a2e800ead514f9440efbba4a10ae701298c5d3b82198006f90671c43b800da21d43a800, 0x80e4a035000f7679de68043570400e0000020ec05016da7b54e43d20081382a3fe805bc02f9b1f76f35f13ea040070eefa880c985f91f67680e0040662564a7290040000042781d0140ec3e05202db4f6a84e0a8ffa016f0, 0x1d62070165160621bb0cd755c1fc0004f15a5b01d0860002003e052defbcbb06e3dc4ca303a6b8f8ad510c941020001d84f0f802b6f6f7de5b88040adc2b2e41696cdda45327d9e4001fc0001d09e0ec3519b0101d4003c0, 0x8be2280001d07613c0507f112a1c75e52010ded6264fc2a5b03f80007613c3e6e2de5b8cefa65af6c619f19f10e2b6e55cbdda2240003b0f8148406e2de5b8d32f603bf3b44380003a028290800f9b8b796e33bfd836f07f, 0xaa2b44500001413c0ee51c05948485a62142cc3187316981dba0c7c4c7b0458000020282781ddabb4ce47aa7a5945be30358cdec2be7acfc1aca3b6d6dd83701e80cfbbec4129e4885103bdd4b342b9112f51142280018b, 0x3a02b6f720df1b4ce46d57a47d9f9602c9eca1bdc69c0f94943a301162cc56d043ded144608f0001f005052da7808c4f03922bab55f17e0981e7d073db27566988c0000040501d09fb57699c87a422b27b7bca4a1d1808b, 0x7f21536a9c87a47d9f901cf5501c90bc0270e7923bd9050fa050875f74efc0787f115b7847e516f8c0d6337b0af9eb3f06b28edb5b7345c1ba033eefb104a79c9944bc01dcc52565920f8254399aa8681f0000022002787c, 0x661fc000520f80ef75eea13dbb564ad45bd6c6ced47dac4b518c990ee0003e00a09e0741dededf1bdf28b0358c0d42b8eecf59f80c0866dadb8a4861d019f52215843c1280000101413c0e83b0f81480a9e7f7601be66d3, 0x940004488b0940000084f0140ec2907c03beb82a13873c91dec828d2da574a084f98fa37bef8dbc12b81e02c9e6259437b8d271703e520108c08687749fbd01b81716dc3c30ee213d7d3771df0ff0ec1b800d19a3650bb1, 0x58c0d5bd8571063bb3d67e0d651c448556dadb8a4e032d9a01a1882ba90b8570280000042780a03a1483e03b0a9b4ce46d57a47d9f9407270e7923bd9c0593dbd9c5ca40211810d09493d01eeb03e1184f2b65bd4fe7eed6, 0x2e40f8003a806e0dc003ab06e0dc003b17aa46c263fe06e0000080a09e074296d5da67200a9e77a5eec031f6f98fc80e121142fe42a075f5501de013873c91decbbf355a58143e807cf21e27aed2ba5042037095945be303, 0x2d37666353fe70daa5d07f0000741d808116437716f2dc6994309df0981dc0003baf74bd8c04c0001f02785203a029cf6d36f769b27ac606a3ac86ef4dba156490572d81aca3f0f9f0d150d42607c8a8250000a41f209c1c, 0x10044f71ef2dc41515ac070e7657391b911e000278b4922dd04108a0000280eb4518f41303e263d82080000101413c0e83bca3808c4e52b4db549c3bfda6720626f40312485b67acfd7d1b60c66e25273ee8012ed256c982, 0x2074050520f9b57699c87a47d9f93f90a901cd51217804e1cf24706feb9e43fd1421d7d53d9f74efc25652ca369848287461c0f011890ee1fc8684108422b55b45e2fab3822eac0e23c39d69f3bb864256ddbe1280007c, 0x6f6e7d73c801e12b7bede0fedeed364f58c0d47590d0ae0601d67acfc51cb62242933e030cb15bc798b84da0500004001d0141483e6dee41be1fce52ca224143f03c04ca040e0716614282073d56757824d3bd7b643f800, 0x48ef67dd3bf6f769b27ac606a3b888057de80eb3d06b28e5b1a2e0d9f1bed0d14484c1e01b8000021f00504f03a1481ded5da67200a9e77a5eec031f6f98fc80e121142fe42a075f5501de013873c91decfba77e6a8143fd, 0x12169b7c6ab68a1d29ceace08d65a9b7956a8870f02915c1e2296346d99eb1de302b4215bf3851a399c148000021f00505209e0776f6f71420a3d46d5da67200a9e77a5eec031f6f98fc80e1217f21503afaa80ef009c39e, 0x65581c1484a50e93de43c404407cf7fae38a4344f0360afa37462de0f17d27eca1dac0a40004f03a1484007cc0422b7c0b3dc5bcb71a6b3be109e43c438a437b0cd755c1280000a03a13c2907c1000ef16651c0462781e52, 0x3dfeb8e290d13cec41b05710611b46e8c5bc0cefa4fd943b581b000002028278520f80ec0e8a1051ea36aed3390054f3bd2f76018fb7cc7e407090bf90a81d603bc0270efdcf1aaf55bdf7c037ca5946d3090461808c4b28, 0xdc7d81360873bed14e69cb33f0ed35f100cbafb03a209421e02300003afeb6986a0a8fe5da12906e0000501dca380b2928749ef101110d08c80d5b03606c0000504f0a41f01d81dca3808c4e5212169943a4f790f101101f, 0x33f0ef880658fa1e9486079ae9ac86be908c0001d80103a02909e52544f8abc80806efe9dabe8b4ca2328e023122405884e0a8065da15275deb9dc20a7c8118850b30c6d85a28460000040e80a0761f029080544f8b716f2, 0x7728ac2aede074435f4a6bc0e86dae620ad88f9ca0d3102001e03ae0321fc0000a0761f04005203a00509aa27c55e5fd3b5ca569944651c046244800806e119e885480ef00a93b9f5c22f716f2dc7d81360873bed14e69cb, 0xcf59fb9c36c6e33134070669021648aea36753c4280003a02829080426d16440b826af6af2ad610a0000507c3ef94ad328854594701189dc5bc936081044802496dd05a2040000a09e1f00e80168b94701703ca4242d3152, 0x76b5e7d411e3eefe9cf0463362b4e287f1022cc5a0bd6e8214a93b4772150c9a2b80e80cf7855e41b784634518f41303e263d82040000a0f80ec2781d10194ad3651c042d1ba213af2fe9da989044802496f4dba0602b82d, 0xe60b6039520a8ed04880009e0280e8800f994ad3651c042d1ba08204480cf78552a5c836f3b40a864e0388c122000009c81a484b69bd18001504280000213c4007c01407728e02ca4242d3213f4c011511061f0a21f13e8, 0x1626b09d1aa362f31df8f90a6165f58920000740504fca569b28e02168dd041090426215f306315af48488910000282787c03b94701652b4c2d1ba082923aaf8be0731224109be624218d751c50fe24500492de9b76a79fb, 0x1676985a37410524755eac008f99e93f2da68c09d2033de155cf7bae41b7994a47118fe5e805411800000d793904f5096d3816248490007c4fd82f8b14250002a4091250284d053032f31e5cc3124000c5fc713400109400, 0xca426cc5172a596b057ed9eae26c0007c0a402a7d6d922934e421d5de626c0003b0a41f0dab1c9f52108a09a0000280e84fca4243288b3b4d8085a37410484c02091124f984606315a2300004f03a0284007cca380b29090, 0x1676985a37410524755f17c0fc0f826aca7262509804124f99e97aa7e5b4c908635d48c09d19b15a7145efba7c50303fa5e16213994b367e61501700f13426f6f9309f52136c9979a7cbc3f8000141f01de51c05c0f55f04, 0x7f2ed05884e652fcc0c80f75c7140408706e67ebd8190000740504f00220728e02ca4242d3213f4c010598b46e82084607f10af9bd56d30c666df140c4bc139ed0540fe0000e80a09e0043e052101e984088cca380b29090, 0x442ca42633611954d835ac9f46280c8000a40ec3e080227b8b796e33bfd83a6b1867c762cab0860dbb7835a91180000504f07794701652b4c2d1ba082923aaf8be07d59b8b796e33be994c4a13f4c215f33f2da64857508f, 0x81d5e44900000207769921390fe43505410a000428921040000504f1000ec2907c0ffb8b796e33be99440e51c0462781e52b4c84fd3004168dd041491d574e78beace0981c0c8927ccf49f96d35d48c09d11311ee7bdd3f9, 0x6a56303500009e0ec460a110a66c0408c0000040e80a1000ec2907cca3809b5e07e06d77716f2dc677d32989ca42c46904e124fcdf9054da69acd5b45a72ba99b11311954d835ac9f462846000124848fc9c87f42480040b, 0x141f04003b09e07728819ca42403fef2103e99098827e44e8216e2dc677d32f4d008f9890e02313c0ed308910a1a8460b1d58fcf55a6bd7d81dae2b4c30d931137418eba889d9563154d845eacf59f9b6371d018cd8ea6a, 0x2a79de97bb00c7dbe63f2038485fc8540ebeaa03bc0270e7923bd977e6ab29651b4c2411860206c1a9fe8770982cc5a08a17baaf8be070e75a797ee1adb39b6f8360000ec3e6e2de5b8d328653bec619f04ca6686426000, 0xdaaf4bdd8063edf31f901c243ea850bf90a901de013873ceffdd2477b21d4147a80520d9bdda6c9eb181a8ee2201542b883de9b74b606b28fc3e7c3454350981f22a0500000501d00213c400520f80a450828f51b57699c8, 0x5393d628362d8154110ee0ca0002903b0103b888089e1e18441ef468642a4a318e7174c1b00009e02800ed3391b55bdb39c9ef8a0633b5442c4274067e4fcc13829001a2b6482704e0000087c09e1480e80a02a79f699c8, 0x40501ddaa054f3ed3390f4bdd8063edf31f901c243ea8140b17e67d5f013a77e1382a3fe0cb948352870ca0000084f0140776a8153cfb4ce43d2f76018fb7cc7e407090faa0502c5f99f57c04e9dfb9e09c151ff37b, 0xda6721e97bb00c7dbe63f2038487d5028162fccfabe0274efc270547fd94b28da61208c143f03c041fc0cb29dc5bcb71f4d823ab0216ab4d7afb03a1b6b8ad30c4946c82990ce2211915dba04dad83d6c704d001b3a1588c, 0x5393c4d2841dcf881afa802a0003e03b09e07405052daa485df84e6f793d62da6dbdbddcf6d31185b0041100afbd03594768b80e7c21a0f70984d0000440e88808c000004050800a413c0e87c0cbb7b906f8defb540a9e7, 0x9e020cdfbb3ce013d411e06ae7826800003b4ce46d5050150270a12123c7d53e105000000bfede1009ed7aa0500000504f003b57699c87a4054f3fbb00df30fb3f2039ea8140b109c6adf98543eaff9f013a73c19426b7b, 0xf1426c0000109e0ef6aed33905ec4d19b01104042885000005fb3e20be2680000a0020ec2781d6f793c0a828f7679f699c8daaa19420ee7c4fa00419b09a5ed288223c85b1f0b9e1621388f40f0a81998116608a1940003b, 0xd95a2c120240000ec0085209e074056d505079c4284e0a82c7699c82f62685399b01026d6237bc9e545cf07eb4dea8883e000fc3d1694768b48831ee20c60000081dda67236abfe13615094407136001d409b136001debfe, 0x606fa0228000020ec0501df7793c041c73cfb4ce46d579a071e64100c901981066326114b30630000280084f077b57699c82f626832b7bc9e054147bb3cef48cd8082a2e78428b10c60701006480c09130be07e47dc12000, 0xc81980000101413c0e8656f793c0a8283cfb4ce46d52f60902294f2a2e7831faa242f85df8b158cf804622d08a002080660c60002780a076004046d5da6720bdb7bc9e054147bb00c79c31faa242f840904e0a8ff82285f, 0xa41f37a37bc9f69b6f6f8defb4ce46d509c15162bfe0ae21b3d67e28edb5b7345c1b80f4067d0f6e4e08de04346284f07b0000076aed3390013d51217a4a8c091b11e2f8a060b109cfcc2a1f67b4fd82f85f0000109d11e, 0xf6285fc99310a61403e7a0d651da2e0d9f1bed0d14484c1e0428000f80282904f03bb54f39216f793ca8bbff77b4c8839e0f6fe4c98a1de969b6f6f711815cb667a0d651da2e0d9f1bed0d14484c1e04280000213c0e80a, 0x13c0537bc9e79c02303daa484333bf73deec4287b09a2842680009e0283e00102a0a0f3ede08a199cf7bb00c17c020656f793c323e86764004283510c0000505209e074f39216f793ed36f7f77b5769951220e79dfef4, 0x5394701652df1bdde90b109c150c93fe768204a90497e4fcdd707f032ca7d76f2dc7047563b80f1aad35ebec0f2851004d0000076aed3818268273da0a81140007cdbc0541406508a218268290520000084f052ce5fb029, 0x7e5114d504a68a1d04eaea57c5283d0000f81481da033de07f806e2de5b8d329df9da2140000109e0ef6aed3391ea8228283ce4841b99b0101ec0000a00207429015dabb4ce40283ce013d5045f50484333bf73deec0305f, 0xf44bbb0cd755c1e8000800f80ec0085203a02827ed5da67200404d7f215203ef80539484801505079fdd8060be0103d88bdc7bcb711df8761eb03887397d35e95a6f54117d4121780549dca2b10a199dfe51c0462440819, 0x5394ad33d2010135fc85480ef00a93b9f5c1e9442877e4f20d504d0000ec0e80a09e004290800f9b57699c87a40a7295a602a0a0f3804f54117d4008242135fc854780549dca2b80e1efdd8060bfbe045885dc5bcb719df, 0xdefbd36e81816d2133d67e396748a4c8b0fe0000504f07614b295a638a2b43f81903fb8b796e34cb044efcef15c0640000a03b699442877e4fcde41aa0f4000050010760740aed5da6720141e7009ea822fa8243eec0305f, 0x9a7143d07bf54117d4189e062436f720df1bdde404a209aada2bb9d59c11753596a61cb0f0197fa1fc43041084064000010141f0296abd59b4c58bf9391b543988fbd67576ccd310c0000e87f21a1fc000520f80ec0eef8, 0x65181c0c881762ff43904a167bc82115221a2db3d67e6d8319b894912e0640008a0a1aac437040940004007c03a0282780105394701328c0ecab16015051eecd51e70084876aed3162fe42a3c00ccefcc99c800d9482fda6, 0xc0fc5c0c80001413c0eda638a54886ef416d9eb3f36c18cdc4a48970fe0004007c0140042781d02a0a0f3804243b57698b17f2151e006677feecc99c800c0a72905fb4c134e287a0f7ea822fa8ca380b81890dbdc837c6f7, 0xa8649ff3b475c20407bc80320004007c03a0280084fda67200a828f7601814e523ce17ed304d38a1e80207bdabea822fa8242199dfe51c05c0c486dee41be37b8b17f2150c9bc0032fc840bb17fa1c83f841084228256ab, 0x653ab35588a167113796e34d61e35f60794288014800002054147bb00c79f6aed3390f48b380f73cfcdf21f7414f8007800820f87d50410000282780105394ad3015051eec031e7da67236a8040be19890bbf09a7140cc07, 0xc79fd51210240a5f43bf23c1080001d0140042783b0a40640a854769b4dfc8b1daa720bda617fc979f400fd2c0a3dd9921340a728e02ca4242d36f8dee018f3bd275deb8e2e95011a501b84910818ddc11e73c119f93f3, 0xc90184d25e01e984253aef5da574a0840c60e012008ca40dc0e000002054146d3391b540c97b0821382101c80c9841484a0320000081505079f699c82424180e3f209400000ed5da67200c97b02a104270547fc978147bb, 0xdaa054141e703848769bfe391ea9ed25ef76018093e823cefdcf01908c091620360520002780a03a714cd8adb4d93c1ae5245a3b82a8200000041d80ada6fe458bfed2c055da028f76018f3ed5390f49e6804038fec101dd, 0xa807090ed37fc723d53da4bc018093e823cefcc939e08afe458e96768065e93e001eebbd7695d282101000805212412652ca22401b8891222cc0780000213c0aed5da67200e7aa7b4ff80c8283ce091620360480000084f, 0x419483508150efcc0780000213c056d30a8ff80a8283cfeec030197680736a9c8f54115ed121024979f411e77e03c100ad336e79bd865c9e154b60200000ec278080921a96233906c080000010760280e815051eef6a9e7, 0x1218080907a0d4ec5fea2b0ee130598b41142f755f17c0e1ceb4f2fdc35b6736df00c0000504f076076d37ae38aee4041520240000080a03a0640a828f76018f3ed3391b542a3fe7f22c40e7aa242f680925e7d0479df80f, 0x73cefc3a99300cdec32da6c9e0d488492de9b7409007e1e51da2cf8434b281f22a008000b61850aa0480000a03a004278800a41f36aed339003c270a102a0a0f38410084843abc00cceffd47bb00c17e038197a594b28da6, 0xcc7c1cd3bf7e66b013bf2024000c58120240036978cda0e85e77857f41c3c3be2819f07c7bd37b824d23812000005f100f000005ff0060000043e04f03a028296d3391b540a8283cfeec0c80f09c285fc84100819bd4121, 0x36330c1401209c285fcbe502a7dbd50f7032a8d303c802201000001745b57699c87a46c4141f67e46b1f397bde0651fe11e242efc0c8000024240a8000086c4146d5da6015e905400cfe7780b18045efd50f11ee03c09121, 0xa8010090b10b95e44d40902b30cf3fbb104070000040242c4028547f2849e5811324e89cd3ca4be4742c0150000100abfa8000150900500084c0a819424054000017fa064000013f205400001124048006d3daa015e9004, 0xa43e82100003a240208000146241c00009ea0c1b80003a8bc1b0000156981a8000159441480001594814000002fa413800008071fd2137cc048588050a8f45fc81636279fddfb054414c240200b2090000017d008000005, 0x7eaa8c1382806a0dc14e02070f45cd1f33ecf789c3ca23a3147fbba06c10453842115aac22f1755b81c3990ade5b8c260390840001c846dee1224a039000203830480002003e1b908c0004007c0720e40000a03ad1422800, 0x744f440e3fa24a3c7d83f53e6f98fb3de053809cd13854609de511d18a3fddd02806c29c1a8370841182ab28c0e1047d82e0e74442080003a61823000008071f30121620142a3f942409261815796044ca3a27f449478fb0, 0x8048588050a8f44124c302afe5093cb022651cd3a2038fe8928f1f60fd4f9be63ecf789c2a304ef288e8c51feee81403614e108232030538093b2f1092124000529a612400004024092618151620142a3f9424f2c08994, 0x9e7182100009edec2080004930c0a8040242c4028547f2849e5811328e69d13d1038fe8928f1f60fd4f9be63ecf789c2a304ef288e8c51feee8538280520d41b60206e1082305565181c20a18d561275603600010771e8c, 0x23af78138c527029c7fbba06c104210460921287530310b2480c0070c39eb3f04d09d2c4298580b3368028000768082c8000765c02c0000767982980003a8982700009e5202680003ab14250000760202480001593c23000, 0x606036000075168240000060501c00000502816000013d4d9402405400004802066e381200013eb4005000010028040000480b0b100a151fcbd1424071f33fa24a092618f179605408fb0328fd5d139a7947d9519f3, 0x9b5642711d0644801e95e77e65a61caa2e2f1de60537789880881404eeec06014001b1f4500c01800363ecb028050000017ec14c00004b280f0253d308171c27000009650b420b094f4c205c709a00002594bb80241b04a, 0x7844d9303b7202f101381e544fd40f000d95a2c13026000f2de51dd0a80000215e3a0480b8bcb794774270003512abd504d0000100b01cbb8fede9c0d7bc83c1e80009e8b01200000806c20846b6cf3dfba2e0487f7d4d94, 0xde81943302d0e7b8ab806a001526148660001f36e865000075b706400013c6306300013db685f000074279470b8000278ad0b20000e9500b00000201502c06c0e5dc7f6f4df1bf70321369915e09d73eac85404c485ef3c1, 0xa09890bde7b0f089b263326edc8082c0b01242c8830af9eb3f06b0b817c31864c07a033eb1068e0a979e070d46b5e49e4de81943302d0a01cf7154f04c0000201402a0580d81cbb8fede9a010ae1704184106a015fa9e4, 0x2bd4c80a01502c06c0e5dc7a60902084645c079f1bf7b9f56506bb304d035e51363ba64ddbbc201c404163c901c00363e8a01c038000040280540b01b039771e98240821191701eab2835eabb3b9e57a993fb402f8dfb835, 0x81af8c25bd341e7d1ef04b0000100a816036072ee3fb7c6fdc90bc12ce404165cf5b8980133e55446b5e486a000005f50260000100a01502c06c0e5dc7a60902084645c079fb95e01c47ce81207665c5e503032603800004, 0x11e5016039771fdbe37ee1042303500b73c2a1dd326f0837151092724c2bc90aea8c3867a0b9bd306cbf0cc1d77155e0a15cc0107700007427efb0ea0000ea850e000002016039771fda940966a037000f19b48373f7, 0x21a1dc0000a07613c008086f793c110c430a2b581bfc0100008082c7920b00004904461435000008578e813c2e3024c98140000100d84108c0500a816039771e9bfb0488b90083d3514c8af00e26cedc350773a04f1f280e, 0x8c0d402bb3058edcaea46792f60380080ee2d80bef40cb9eb3f06b0b81e02f864c1ba033ee310eae49a63935aa510366670f41ec3f881bcc1e80008034e2040008031e1fc000529041ec0001d2981e80000a16e1e00001d, 0xcfc1ac2e0780be19306e80cfb8c43ab9269890dc9a9a2881b3338821021ec4308ab260200008026a228000801fc2180008610352c408001005e44300003add841000d95a2c128250000100a816036072ee3fb7a6f8c07041, 0x2973eac8543ba64e04bc277c0204a0080000102084601c06c0abf70d454437016039771fdbd37c61e812bb72ba021e4826546020000040361b80b01cbb8fede9be301c1042303500a575233c90e0020880b602fbd032e7a, 0x761f0f507b000ec5db86a0b01e80004904416435000008578e8120276f941280000806c0e5dc7ee0580b83d02973de119302e00002016036072ee3d37c67d04a1d0276fd40b80000857a9901b02a072ee3f702d035e5136, 0xf40e04108c0d45b492de99eb3f06b0be19043680cfbbe045b1068f7c4460000f82000503b0a413c0eed9dfdb5b476526f793cdab1c36e3967c947d182b0c195094422c000528f62180004106bbcf7907bae017040800]
private def sub_c_0_7 : List Nat := [0x17a2740001d5f226c0006011c23d7f8900fe25c8bafa926268000901221204909312f6d1538970002003e0520768a04b800101bf849800076201840920000ec402cb1220001df501200004011911e000208460b01dc4608c, 0x2cf040e5dc7f61042320d1181246206a084f544d67e13e190460000081240b01cbb8f4c2084606a0173d67e0d61703c67ccfa18c4de3108b83740354726d1dc91440d81c41566713a24c5608213c27c0005254c2780004f, 0x78205de9a0fa640382084606a015f2bf550c2044601903c1a8ae89fcf59f83585c0f017c3263108b8374067d0eae4da3b112881b30daea4d80bc2c08b03c00020835cf41ac3182ad1c22c4308b0002d84d09f0000100a83d, 0x14200002016039771fdaea5449b01300362218c4e82aa1624c15000de422c460a1118000291bf1420003e080226230000800a41f3b008b000104232860e0f244080000806c0abe37ee5780b01cbb8fec04121784982ac83d, 0x4c0078d688113f9eb3f06b0b81e02f86408b8374067d0eae49a6393054078000042898c42f816039771fd9217a683df184108c014ae86c0e386f33aea1042304082a0060b05102a00018c4e89e11f24c5094014400029485, 0x57e2843d0000080580d81cbb8fec90bd37c60382084606a5744089fcf59f83585c0f017c32045c1ba033e875724d31c982a0540000201502c06c0e5dc7a61042300e2bcfec041217820f49b07a2ba05e993e37ee0d6e7bc2, 0x2e0620cfd1b14c0003185913080c528000080580e5dc7f6f4d07805083be0c1169be37697a4213442840001d2922680008d0ac23c0008e11a24c6687f0001a8208460d63383d87a0ee268138420e02143d00011c23c4807f, 0x6982656a89900017c47899d002640000401c1a847e7e134d50a205f036f8cf98260820580e5dc7a67d1fa9ad058fdc230356aec4706e031422943808104e2643b8990002944c1783a82985488714a0002907ce002a40003b, 0x36072ee3fb7a6f8dfb80e0834c8af00841e485e081704b73eac81e48e7ccfa3d87ea6b41602a7aa1a43d07f13217022808000038208460ff9fb3d0641322640000401c1ff3ee7e0d206df19f30397700b3d33e8fd42fe80, 0xcfae4da61586220fc498925fb85d4c58703c0aaf78170000ec3e33e0540003e6de03c00027a8402e0000201b02a059fbbe3039771e9bfb0106a026faa81a12c1e81941f58c90bc112a7ccb8bf532c4ede10080000100a816, 0x5614dde027350031f91f47760d0be01711c1100600000806c045b67efea6ca4c379804404bcf2d15640803c23a6b4b8fad954ef1e3bfb4c814cd43f22760ac1380c3e8eec1a01706410423035cf59f82e0780be19306e80, 0x1b21d5ecc7521b7bdf9380d005fdbcf1c8ed89eb9c740efcee3cc01c82cc03cd01c00364e88d98e7ded11d034f340700000806c045b67ef653d4bcf01c104234c378e5a01e3ccab20440811d276024d6fad7f65c655264, 0x749402700013ccd80c0000100d84108c022db3cf7ef650065322bc039fdbe7b8e99029c0626cef00b84208012486008000010b403cab24740b800009652ee05b0121282980f0d082c34bc77ba038ae80e00148c0700e, 0x13d9682b00014b8782a000012e381b0125aadb01cbb8031fdbd30921341395e766f0523921ab3035e501401c000023f7f53651fd80901c04661bcc0120000201b0a7770060a709209ddedb679efddde59402e43020017, 0x6a0140d80802f71c073cf2d56d9f181c07b770060a7350fede98492bc09dd9bc1242544883ca76e0501215d48d73eac9dd10201c3082acf59f83585c0f00ac2f86408b83740631cfa1d5c9a432881b2a161bdee50a51008, 0x75e0814a1217e8f29519717ea6ac0980000805caf00e79f789fddbdf58ec809bb8056ebd4a1217941f6048210260000e96d05600363ecb02604c0004f0e405c001270181240a0000085aadb5bd810072ee00e00001020846, 0x301981682e05981e622b70580001df3805800366688d920680d000008022e380e76459eacd3279f789e9bfbf58107d50760d20808082c7c8a50443c27be98d06826056000025c701cf3ef13fb7a6134af7ac027ea83b069, 0x580000204108c022e380e79eec80a5e27f6f4c2695ef581243504202659c1582c812f083e9217940ac00004b9f71ef13d37f61a9008490b210adefac010068161e4102085e187d0580000204106a15c2e6031060177a065, 0x79f789e9bfb402091d904108c0aca882c0b0136995bd05a0d4029d0272045fabaf3c8a88210070c3a573d67e0d61734a05f0c9834426800ea0c96d144a53be4c10338760d00000a0de0c800001d2c0b400004bc5025e1139, 0xdf260819c3b04800002008b8e039d904108c0ac2c15179f6f416034b9e069d7842bc4f4dfda010481369902d06a014f22a200e1874ae7acfc1ac2e6940be19306884d001d4192da2894a77c9820670ec1f80000971c0400e, 0x3040ce1d83400013d5d032000012e380801cf3dd904108c0aca882c0b1789fdbd309b6f7d602d06a0141220106973c0d3af0840fc109ab786f287520f00e185ebe7acfc1ac2e0690be19306e95d001d74a2da28821019529, 0xdf260819c3b07e000025c7010039e7de27a6ec820846056160a8dbd0584e6e781a75e575fdfac09a6ade520f7ae1a416e95d28211dc024084051e18ea10b5641a80516c1873d67e0d61702f8320c98374007548651294ef9, 0xb8e020073cfbc4f4dd904108c0ac2c151b7a0b09cdcf034ebcaebfbf58134d5bca41ef5c3482dd2ba50423b8a6498c13024084051e18ea10b5641a805c1a60c3fe7acfc17c190750c9a00a267d486c441fd29b6fb5822000, 0x29789fddbdf584e6e781a356ebde18421d42141a0440b812847093124bfc48097090198488680dabe837e780c41c81a00003aaf0390000761f10b06f0000756006d0000ec402b10d00004025c0cc0001d80a1ca12800004, 0xcf59f83585c0be0c83260dd019f43a9440c56df476d6a5290eac965997085b51a205a00188b10796188000850942385b093124bfc480970cc2443406d5f41bf3c0620e41100000404971c0400e79eec82084605654416058, 0x8761303ce062881133d05c0eb8340a00020fa80220000a4d0c1900000971c0400e79f789e9bb2082118158582a20d008baf2bafec26d32b7a0b010aa205ba574a084771eb0443d74c6f9412042028080750852bc0d402844, 0x80440801a27973c0d000008022e380e79feb2f13fb7a6050123d77fe83c0a000a461741200000971c0400e79f789e9bfbb7beb1d904108c0d40284da64050159510b00b012034022085d7aa20840807502ddf26081903f, 0xbc4091ffbfb7a683eb192101e8b802aa2534fd0168420b218e95cf0068da8d10340001f10c834000010c16f9b8e02007014013789e9fac082118028498760b4383af7865f81680003a3ac1680000302c160000f9bb415800, 0xd81c5fa61bcce0b57505913b4ac2605d0c419ad286805a0000eafe0d0000294f90cc0003e0960c40003e2040ba0003e1720980000206b08211b3d0350b98343a9440679f83267d0bfa01c982b305be4045c701c05004fac, 0x9a0a9c168000761f11904c0001f1a10340001f04003be7a0cc000040d61042367a06a173068752880cf3f05fd00e483267d7278c422878056022e380e028027d65e2048ffdfdbd341f58c9097b05803d170050694c82d1f1, 0x13789fd85d0160cd7f8970d0be84de780160001d8800f81487a05d000010045c701c05004dbdbc4090bdbfb7a7eb1ffa0fac60682084645c6081584805a1805c89011c0cc93e8c19a15b476d6184cb8920346342299a04c, 0x179fb3d05fd01eb0165e2048ffc312da0d6104230350b98343a944c061901697b7f6f4d07d6303448517005240c42acdb748fa3b6b2f47b949cd115d0b3085d78499962681680000868fdf8620000101680805971c07014, 0xbc4f4d173fbb7beb01a8050485edffa0fac64840d00bcf59f83585c0f017c3263108b8374067d0eae4dc914405a0d89e07dab2f0d239f47b8fd0ae86c0e21c1d7e1bcce405750821182881780b000012e380801c05004dbd, 0x621b3473b810c404378000ba234368001180bc358000821181ae062898e8220750b983433000008578e813c7ca17c003af08e11c00004bc5eb04a17e3a05c4d59dd7eaf954a04e23eebc1680000810423014b8e02007009, 0xf58251e184108d789e99f47e81c00286f07f9f03686f000010045c701c05004fac128f0c20846bc4f4cfa3f40e01af46d5948f8c5fdbff41e02c2695e2f64d91703500a0fc36e7a0b81e33e845c1ad51c9aea5ca00b0ddb7, 0xe260dab607156dad3a8ba0e200002008b8e0380a009f59789fdbd3016134bd85f128f0c208463e8fd0385bd7ffed16d15e2420683222e0de1080605975e1a83fa030aa4044d67adef2303187100001033008b8e0380a009, 0x128f0cfa1f37e81c03906f0840302cbaf0d41fd0185520226b3d6f791818c378000081042307006a014c1b56c0e2adb5a751741c80000401171c07014013788bdbfb7a602c26fac0821181a8050bf5644a3c33e87cdfa070, 0x9a57bd606f0d2080fa3f4546fd4b89ab7944843904108c1c03b06445c1080605975e1a83fa030aa4044d67adef23031871000010208460c971c0400e028026f13fb7a602c2695e45d6f7d617b7fe06890871f7e4816d559, 0x45d6f7d603500a1bc348203e8fd0382a30e47c8b8bf504d8c4331ab79483fdfbdf5b44d8388490d60ff4686dcf41703c67ccfa11706b935caba9aa5b700586f470310d8219dc058004000025c70100380a009bc4fede980b, 0xdc6120489df0890ec3c8580000ecd78440001103de8c0ba3341fe8edada8e5083f0000103004af581fc4788d24e491710980b00001d8800f8148e00450019f340031000010208460c971c0400e028026f13fb7a602c2695e, 0xb89a0332fa9e41ac00080076734dbee24ca77e6c066000203a685c0000102084601171c07014013789e9a2e0c8008188b97f602c2682d0b01283d95ef58f2907bc33e8fd0f93df26c1c0028422ba0fc1982f126248486e2, 0x94114300b91341604f80c0d7a302e8cd0ac1201968edac3081a31adc422826002000010045c701c05004facbc4f4dfd80b09a0b5e184108c7d1fa0700c800818a2e2bcf289085813e030038600f60cc17893124bfc4bee3, 0x124bfc4bee30b89a0332fa9e401c0006008a12b4605d19a15824032d1db5861124068c6b7108a09806800004b8e02007014013789fdbd3016134af7ac05af2890bc33e8fd0f920f7be4dade81a08e1042307045c19001031, 0x7e81c0f93df26c00b3f07b09401c2115d07e0cc4682f126248486e2dc6120489df0890ec3c8020000102084602971c0400e013789e9a2e0059f85c8600f7eb1fd80b09a0b5e19f47e81c0af3ca24227c060070340cc17893, 0x82700580000a01c1c00800001701007000008148050000100400200bea40b00101c0080000400414eee0087f103edb594002014000017f80040000401010423005b8e0380a009f59789fdbd3016134af02d786f28fa20f, 0x6080d400004a640d0000042bc0cc000050640c8006ceb4e0c8000010520bdff831f7e0a4000043460c40001a05e0bc0001d58e0bc000280520a40004f5860a40001a06a0a0000020500680000402c05800004b2805000008, 0x9098c253d73e81200000448a128000041101200000102c5edff841278108220450921a823041000068b7046000012ac845000012e78440000a0878420000a00d33d0820001c26304c0fc000040d20e00001a06a0d40001d, 0x64f942084a000013da0310000500b00e002f4e040290640c41a84d9540d9ff84141e1201480000958c240000660d00a01601c0060403206a0c41f97b7fe1042f84209011022849c2a11818800028059e9c0801c085f2aa2, 0x161280580081efec17016094000027a905c0000581402c03a043d30020b81482c7c81342500b000128270440a8133df83205e12800028034c14260000660d1fb8010941301fbcb062128000040ec130003f77fe0c417a62, 0x10b8866000014518640000a03006000013d9c060000012db05d000013a585b0001582d81c0b80242b000012f3c048000085a82e00000816c2d80000806c0d8000161582c02c0380b8058000097882c0000097702b000, 0x60002c8460da1577181eada1bc385190da0003e2560e00003e1e90de000028a80da0003683704c0dc0002806e0dc00028034a20368000d20643586c0000cc2a04c08417c2486a08a118358000cc11034869000010e8069, 0x7943fc213b109205c1c82202e0000d06f0de0000eb3c0de00204bf54c01b0000090ba159fd85b0280f4d40600680cc321360d21b01a85f08a0dc01bb177a0183b84902e0e411003000068c38390001b401ee2de5b8c44839, 0xe4000279c50e40000d8567f605004be37a600cfa06c0de190198170e1035e513c0e205c000041281c40006906606c0485d0acfec908427821243502508c114380000121740c8690660d02b3fb028f8c3203500c980c9826, 0x2ba02c000050d81b0006ceb981b00001405c040033cc986101e584c02000002040080000020081e61900000439816c00004b8e05c0001b0acfede980902816df18033e81b03786402e1c8d404981a83c2104800600014072, 0x5e1b0378a7022035d8bcc2ba02c006cea281dc0000800857c3b000009df43a800009e443980000819c3380001035c32000010012b985b00002c0d8730ac00c0b85b02c19029bcf05c0500a81005e1b0378a7022035d8bcc, 0x881a66187235004824c0605c0f0200090000a05a8400000a02883c0000688702e0000101e012000170080147ce054173cc78930c20262068f2d5104c04c0340000bd181402d8640ce1cc3a8120ec1dc2b00909405c29810, 0x503b40a00000a048090000a430c090005d2020088110000680881100007408811001aadbe703c0529b826193b4de863811000021750080000a00d2c80200000209501a0002b05c0280540484a02e14c0800d0226b437866, 0x1400f000005e060b80005259407c0003908c0540c00000e2900b800012fddf181601c17530066326f282b3fb066485e080d7a683c1a01c41af60080110241180a80c0200002b883cf59f831a0303e0880a09a03122c0a800, 0x25fbbe34c0198c981601c1742b3fb066f2890bc101a040260427ca1243783908c08808000012fddf181601c17530066326f282b3fb066485e080d06802c083e506e1bc0b8659240600902a03e0f81e01000001c0202e, 0x780440000902cfdc0705d0ac0640840900c044198307664eddf3c22cc018000097ee1740c81000c0d42b0167a6fec0e0723500f606a0f022120090220e20440001a046088000097c6fdc0e0160ac98033010350658bd810, 0x3813434833068175f181702216406bc12430349e04508c1541d01e01a0000681508c0340000902cfdc070568121bdfdbd303813434833068175f183506005dd980d022164230150460001983409205032c920541841f41a, 0x2e0000d00a014000050af014000015880800003e0f507c0002944707a0000203c078002a4c2a078000028041bc014000528220e40002e00fc101800000a1d0150000f87bc0b80003a1780a800012059fb80e0de159fdbd3, 0xf872c1e0000a5110180000a50e0150000120400b0567f6f4c0e00609a0ce04bf701c1bc058340460dc0687081a4f1e106e08af28388690b21b4236f363c80c0b855d560ab7b81e0602741c8050780f41f0430800284808e, 0x1c018268340661a406854242f0412845784040060180e00180003306812421027029bd008810000158048167f6f4c0e00609a0d00581081208c1b80d02a05c0280d0000ab7908b10e0c01e00507a0140005288a0f40003b, 0x2f6f5c0f0ff278f0c229f203011c0e8000081f40f0000340740e80003a7280e8000e40cc1a0590d40502a83a03c05c0000d0d21501a016036038008580981ac1897b07e04000004f580340000b0ac0240b01c7eefede985d, 0x68cf0260000743906901a0582c01b81003a04862356f280f0000e41a406816036038008540580300801708c1142703103a0740001b7c80340b0588109883902c0180401984a0d215090bd341e0741a00e0020fdf2826, 0x57a0c00000298a0080003b0f8b241500001a0582c0270540c0138000f84c0180000053341500000578413800050068a981a0000d0068160360380085807e17cbd826000078390690680340b0580370200602601e0855100c, 0x8a09801120026ffc01000008090098000e40cc3484608a0680301d01a0580d80e0021642c3d381002c1312023effde503805a6ac103b2026084818270560a8014c40600e81d8390040001d93e076000039bd07400003804, 0x357ef3df83103400006816036038008587a6128220690452a8243ff41e0280000601a0580d80e0021c81a0330d20740f00c0040d41f8267fe114210460d40080000603c1c83483301a0580d80e0021642c05710605c05046, 0x1e0000205a02a0000300d02c06c070010b0f4c250100681365502c2f60d4d70360200000300d02c06c070010b0f4e0404a0201365500f2f6a88d70210200000104900c02c1981002805402810000028068160360382c409, 0xc0000580601a1600d81601c004010490140680800f0680cc0a01100a5ec0a8130040002787e02a0001412a0220000104900c02c0800f0680cc08814de80400000d02c06c070010b0f4e0404a09b2a80797b02a6b8f8821, 0x83558200000181002000001f8b820000078080c703c0000e81e03c0001401e03c00027b7403c00008002c4407400002d7c0080000b00c0400800000ed900800001600b0c00b0000180580b0000b803b5c01600001607, 0x6401c0001e040008030168100bc07001068129ffbcb07eab01a82910616c0f8020000180380600001c020ab00e0000f0200040340b0580370201780e00203c19834094030248140225ec09aac02a0142d8320521082a005, 0x7a683c241217820942283401064c0901800a000008090380582b1a832c5ec0100003c0342c01b01e0582500e8100d019bd30020bcca80500483c040072f6f5c16bc33e80842093c0241140b8460020000f0200020fd5604c, 0x7c69800080000215804816038fddf1bfb01c980c9802794014378607ea0100080000812c0200003c02c0e810002158048167f6f4d07848010fdcc980e0ba014380420321243409d13c0140001e0020240b3f701c1742b3fb, 0x900200000500efec038000140040280b012f05e113b0140000480501c0240000500e0060480b0000242e80a000010013f7012000028077a6020000020ac01c0000402c0140000201201000001034008000010cc02804bf7, 0x12020020540080000486901c0000600935002400004004070048000160243780700000f7b80600000c0280603e00c0000300e16c0280001a014048030060000600b0400798f80d0000200200281a0300000801401d07921, 0x803007002020448010000180680700200ab480200000f7e0020000040103700200004834004000028040100040102300200005008002ef80400001002c0613c0100000400a2cc028000090660200000e]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7
private def subTree_s : CTree := (.leaf 11 11 2047 63 3551 87 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 480904 1264416 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 1264416 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 1264416 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
