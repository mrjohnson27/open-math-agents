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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true), (141, true), (136, false), (134, false), (176, true), (31, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x7a14b0007614b0003e14b036f1923, 0xd0630007a24b0007624b0003e24b, 0x29063000190630002506300015063, 0x1005518b0007c3630007c16300031063, 0x1804b18b1800f18b1007118b1005918b, 0x1c02d18b1c04b18b1c01718b1c00f18b, 0xc05928b0c03528b1c06918b1c04d18b, 0x1c00f28b1404b28b1401728b1400f28b, 0x1805338b1800f38b1006938b1c01728b, 0x1402d48b1405348b1400f48b1802d38b, 0x596710005567100051671000496710, 0x558710005187100049871000418710, 0x55a7100051a7100049a71000598710, 0x59c7100055c7100051c7100049c710, 0x5a471000560710004a07100049e710, 0x49681000396810005aa71000568710, 0x418810005968100055681000516810, 0x598810005588100051881000498810, 0x49c8100051a8100049a8100039a810, 0x55e8100059c8100055c8100051c810, 0x5a08100056081000520810004a0810, 0x396910005aa81000568810005a4810, 0x596910005569100051691000496910, 0x598910005589100051891000498910, 0x49c9100059a9100051a9100049a910, 0x49e9100059c9100055c9100051c910, 0x520910004a09100055e9100051e910, 0x568910005a4910005a091000560910, 0x51cb100049cb10005a4a10005aa910, 0x520b10004a0b100059cb100055cb10, 0x568b10005a4b10005a0b1000560b10, 0x59ec100055ec100049ec10005aab10, 0x5a0c1000560c1000520c10004a0c10, 0x59cd10005aac1000568c10005a4c10, 0x568e10005a4e1000560d10004a0d10, 0x5ab01000569010005a5010005aae10, 0x5546180051461800354618005ed210, 0x518618004586180045661800594618, 0x51a618004da6180045a618005d8618, 0x5dc618004dc6180045c618005da618, 0x5e4618005a4618004606180045e618, 0x5aa61800568618005e661800566618, 0x5148180049481800354818005ec618, 0x458818004568180059481800554818, 0x49a8180045a818005d881800518818, 0x45c818005da8180051a818004da818, 0x45e818005dc8180051c818004dc818, 0x5e481800460818005de8180051e818, 0x5ec818005e68180056681800526818, 0x594918005549180051491800494918, 0x518918004989180045891800456918, 0x51a9180049a9180045a918005d8918, 0x51c9180049c9180045c918005da918, 0x51e9180049e9180045e918005dc918, 0x56691800526918005e491800460918, 0x51aa180049aa18005ec918005e6918, 0x5a4a180051ea180059aa180055aa18, 0x49cb180045cb18005aaa1800568a18, 0x460b18005dcb180051cb18004dcb18, 0x5ecb1800568b18005e6b1800566b18, 0x5e0c1800460c180051ec180045ec18, 0x5aac1800568c18005e6c1800566c18, 0x5dcd180051cd180045cd18005ecc18, 0x45ee18005e6d18004e0d1800460d18, 0x5e6e1800566e1800526e18005e4e18, 0x567018005e6f18005ece18005aae18, 0x569318005ed218005ed018005e7018, 0x458520004565200055452000494520, 0x4da5200045a520004d852000498520, 0x5dc520004dc5200049c5200045c520, 0x5e4520005a4520004605200045e520, 0x568520005e65200056652000526520, 0x5147200049472000354720005aa520, 0x498720004587200045672000554720, 0x4da7200049a7200045a720004d8720, 0x45e720004dc7200049c7200045c720, 0x526720005e4720004607200049e720, 0x51492000494920005e672000566720, 0x498920004589200045692000554920, 0x4da9200049a9200045a920004d8920, 0x45e920004dc9200049c9200045c920, 0x5e492000460920004de9200049e920, 0x49aa20005e69200056692000526920, 0x55ea200049ea200055aa200051aa20, 0x49cb200045cb2000568a20005a4a20, 0x5a4b2000460b200051cb20004dcb20, 0x45ec20005e6b2000566b20005e4b20, 0x5a4c2000460c20004dec200049ec20, 0x45cd20005e6c2000566c20005e4c20, 0x5e4d20004a0d2000460d20004dcd20, 0x4dee200049ee200045ee2000526d20, 0x566e2000526e20005e4e20005a4e20, 0x5a5020005e4f20005aae20005e6e20, 0x5ed220005e702000567020005e5020, 0x594628005546280051462800569320, 0x518628004986280045862800456628, 0x45a628005d86280059862800558628, 0x45c628005da6280051a6280049a628, 0x4606280045e628005dc6280049c628, 0x56662800526628005e4628005a4628, 0x5ec628005aa62800568628005e6628, 0x594828005548280051482800494828, 0x4d8828004988280045882800456828, 0x49a8280045a8280059882800518828, 0x45c8280059a8280051a828004da828, 0x45e828005dc8280051c828004dc828, 0x5e4828004608280059e828004de828, 0x5ec828005e68280056682800526828, 0x49ea280059aa280051aa280049aa28, 0x5aaa2800568a28005a4a280055ea28, 0x460b280051cb28004dcb280045cb28, 0x568b2800566b2800526b28005a4b28, 0x4dec280045ec28005ecb28005aab28, 0x4e0c2800460c280059ec280055ec28, 0x526c28005e4c28005a4c2800520c28, 0x5aac2800568c28005e6c2800566c28, 0x4dcd280049cd280045cd28005ecc28, 0x5e6d2800526d2800460d280051cd28, 0x5a4e280051ee28004dee280045ee28, 0x5aae28005e6e2800566e2800526e28, 0x5a5028005e6f2800526f28005ece28, 0x569328005ed228005ed028005ab028, 0x594730005547300051473000494730, 0x4d8730004987300045873000456730, 0x45a730005d87300055873000518730, 0x45c7300055a730004da7300049a730, 0x45e730005dc7300051c7300049c730, 0x460730005de7300055e7300049e730, 0x5e67300056673000526730005e4730, 0x55aa300051aa300049aa30005ec730, 0x5a4a300059ea300055ea300051ea30, 0x4dcb300045cb30005aaa3000568a30, 0x5a4b3000460b30005dcb300051cb30, 0x568b3000566b3000526b30005e4b30, 0x51ec300045ec30005ecb30005aab30, 0x520c3000460c30005dec300055ec30, 0x526c30005e4c30005a4c30005e0c30, 0x5aac3000568c30005e6c3000566c30, 0x59cd300051cd300045cd30005ecc30, 0x5e6d3000526d30005e4d3000460d30, 0x566e3000526e30005e4e300045ee30, 0x5ece30005aae3000568e30005e6e30, 0x5e5030005e6f3000526f30005e4f30, 0x569330005ed230005ab03000569030, 0x59aa380055aa380051aa380049aa38, 0x59ea380055ea380051ea380049ea38, 0x460b38004dcb380049cb380045cb38, 0x5ecb38005e6b3800566b3800526b38, 0x460c38004dec380049ec380045ec38, 0x5e6c3800566c3800526c38005e4c38, 0x4dcd380049cd380045cd38005ecc38, 0x566d3800526d38005e4d3800460d38, 0x4dee380049ee380045ee38005e6d38, 0x5e6e3800566e3800526e38005e4e38, 0x5e6f3800526f38005e4f38005ece38, 0x49aa40005ed038005e703800567038, 0x49ea400059aa400055aa400051aa40, 0x45cb400059ea400055ea400051ea40, 0x460b40005dcb400051cb40004dcb40, 0x5e6b4000566b4000526b40005e4b40, 0x5dec400059ec400045ec40005ecb40, 0x566c4000526c40005e4c4000460c40, 0x4dcd400045cd40005ecc40005e6c40, 0x5e0d4000460d40005dcd400051cd40, 0x5ecd40005e6d4000526d40005e4d40, 0x5dee400051ee400049ee400045ee40, 0x5e6e4000566e4000526e40005e4e40, 0x52704000526f40005e4f40005ece40, 0x51aa480049aa48005ed040005e7040, 0x51ea480049ea480059aa480055aa48, 0x49cb480045cb480059ea480055ea48, 0x460b48005dcb480051cb48004dcb48, 0x5e6b4800566b4800526b48005e4b48, 0x4dec480049ec480045ec48005ecb48, 0x4e0c48004a0c4800460c480051ec48, 0x5e6c4800566c4800526c48005e4c48, 0x5dcd48004dcd480045cd48005ecc48, 0x5e6d4800526d48005e4d4800460d48, 0x5e4e480049ee480045ee48005ecd48, 0x5ece48005e6e4800566e4800526e48, 0x567048005e6f4800526f48005e4f48, 0x5aad5000568d50005a4d50005e7048, 0x5ed250005aaf5000568f50005a4f50, 0x5e6e5800566e5800526e58005e4e58, 0x527058005e5058005ece58005aae58, 0x5ed258005ed058005e705800567058, 0x566f6000526f60005e4f6000569358, 0x527060005e5060005ecf60005e6f60, 0x5ed060005ab060005e706000567060, 0x526e68005e4e6800569360005ed260, 0x5e5068005ece68005e6e6800566e68, 0x569368005ed068005e706800527068, 0x5ecf70005e6f7000526f70005e4f70, 0x99062010056938000569370005ed270, 0x99882010b946201099462010b906201, 0xbd222010b4e220109ca22010b988201, 0xa1ca301091ca3010b5083010bd62201, 0xac8a3010a48a3010b1ca3010a9ca301, 0xac8e3010a48e30109c8e3010b50a301, 0xbd4e3010bd0e3010b50e3010b4ce301, 0xb50c4010b20c4010aa0c4010a20c401, 0xbd504010bd104010b5104010b4d0401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd0e5010b50e5010b4ce5010ac8e501, 0xac925010a49250109c925010bd4e501, 0xbd525010bd125010b5125010b4d2501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0xbd506010b5106010b4d06010ac90601, 0xb4d26010ac926010a49260109c92601, 0x92507010bd526010bd126010b512601, 0xb2507010aa507010a25070109a50701, 0xac907010a49070109c907010ba50701, 0xbd507010bd107010b5107010b4d0701, 0xb4d27010ac927010a49270109c92701, 0x9c928010bd527010bd127010b512701, 0xb5128010b4d28010ac928010a492801, 0x628831105a883110bd528010bd12801, 0x6ac8311062c83110828831107288311, 0x83883110730831106b0831107ac8311, 0x728a3110628a31105a8a311083c8311, 0x7aca31106aca311062ca3110828a311, 0x838a31107b4a3110730a31106b0a311, 0x73143110bad431109ad4311062d4311, 0xbb94311083943110bb1431109b14311, 0x9bda31109bd631106b1631109c14311, 0x828c4110728c4110628c41105a8c411, 0x6b0c41107acc41106acc411062cc411, 0x62d4411083cc4110838c4110730c411, 0x9b14411073144110bad441109ad4411, 0xbb9441109b94411083944110bb14411, 0xbbda4110bbd641106b164110bc14411, 0x73145110bad451109ad4511062d4511, 0x9b94511083945110bb1451109b14511, 0x6b165110bc1451109c145110bb94511, 0x73146110bad461109ad4611062d4611, 0x9b94611083946110bb1461109b14611, 0x9bda6110bc1461109c146110bb94611, 0x6b164190839441907314419062d4419, 0xab5641907b564190b3164190ab16419, 0xa3584190b3d64190a3d64190b356419, 0xab984190a3984190b3584190ab58419, 0xac1c4190b3da4190abda4190b398419, 0xb41e4190ac1e4190a41e4190b41c419, 0x828e5190728e5190628e51905a8e519, 0x6b0e51907ace51906ace519062ce519, 0x83ce5190838e51907b4e5190730e519, 0x6b165190839451907314519062d4519, 0x7b565190b3165190ab1651909316519, 0xab58519093d65190ab5651909356519, 0x62d47190941c5190ab9851909398519, 0x839471909b147190731471909ad4719, 0x6b167190bc1471909c1471909b94719, 0x7b567190b3167190ab1671909316719, 0xb3d67190b3567190ab5671909356719, 0x93987190b3587190ab5871909c96719, 0xabda7190b3987190ab987190a398719, 0x941e7190b41c7190ac1c7190941c719, 0x5a906210b5207190b41e7190ac1e719, 0x62d0621082906210729062106290621, 0x731062106b1062107ad062106ad0621, 0x62d4621083d06210839062107b50621, 0xb31662106b166210839462107314621, 0xabd66210b3566210a35662107b56621, 0xb41c6210a41c6210b3986210b358621, 0xbb14821073148210bad4821062d4821, 0x6b168210bc148210bb9482108394821, 0xab5682107b568210b3168210ab16821, 0xab588210a3588210b3d68210b356821, 0xb3988210ab988210a3988210b358821, 0xac1c8210a41c8210b3da8210abda821, 0x5a927290b41e8210ac1e8210b41c821, 0x62d2729082927290729272906292729, 0x731272906b1272907ad272906ad2729, 0x83d2729083927290935272907b52729, 0xbb14729073147290bad4729062d4729, 0x6b167290bc147290bb9472908394729, 0x93587290ab5672907b5672909316729, 0xa41c7290941c7290ab987290ab58729, 0xbad492909ad4929062d49290ac1c729, 0x83949290bb1492909b1492907314929, 0xbc1492909c149290bb9492909b94929, 0x7b569290ab169290931692906b16929, 0xb3d69290abd6929093d69290ab56929, 0xb3da9290ab989290a3989290ab58929, 0x5a928310b41e9290ac1e9290ac1c929, 0x62d2831082928310729283106292831, 0x731283106b1283107ad283106ad2831, 0x62d4831083d28310839283107b52831, 0x9b14831073148310bad483109ad4831, 0x6b1683109c1483109b9483108394831, 0x935683107b568310ab1683109316831, 0xab98831093988310ab5883109bd6831, 0x9ad4931062d49310941c8310abda831, 0xbb1493109b14931073149310bad4931, 0x9c149310bb9493109b9493108394931, 0xab169310931693106b169310bc14931, 0xb3569310935693107b569310b316931, 0xab589310b3d693109bd6931093d6931, 0xb3989310ab98931093989310b358931, 0xb41c9310ac1c9310941c9310b3da931, 0x629283905a928390ac1e9310941e931, 0x6ad2839062d28390829283907292839, 0x7b528390731283906b1283907ad2839, 0x9ad4839062d4839083d283908392839, 0x6b1683908394839073148390bad4839, 0x7b568390b3168390ab1683909316839, 0xa3d68390b3568390ab568390a356839, 0x93988390b3588390ab588390abd6839, 0xabda8390b3988390ab988390a398839, 0xac1c8390a41c8390941c8390b3da839, 0xb41e8390ac1e8390941e8390b41c839, 0xbc149390839493907314939062d4939, 0xb3169390ab169390931693906b16939, 0xb3d69390b3569390ab5693907b56939, 0xb3989390ab989390b3589390ab58939, 0x62d49410b41e9390b41c9390b3da939, 0xab1694106b169410839494107314941, 0xb3569410ab569410935694107b56941, 0xb3589410ab589410ac969410abd6941, 0xb3da9410abda9410b3989410ab98941, 0xb41e9410ac1e9410ac1c9410941c941, 0x4a1020003a1020006908200049082, 0x4b2020006b9020004b9020006a102, 0x4c3820006ba020004ba020006b202, 0x5990a0004190a0006db8200064b82, 0x4298a0005c10a0005410a0006190a, 0x6a98a0006298a0005a98a0004a98a, 0x6518a0005c18a0005418a0004c18a, 0x5428a0004c28a0006d98a0006d18a, 0x6da8a0006528a00064a8a0005c28a, 0x649920005c192000541920004c192, 0x542120006d9920006d19200065192, 0x5c39200054392000652120005c212, 0x5c29a0005429a0004c29a00065392, 0x6da9a0006d29a0006529a00064a9a, 0x6539a00064b9a0005c39a0004c39a, 0x5c322000543220006db9a0006d39a, 0x653a20005c3a2000543a200065322, 0x5c32a0005432a0004c32a0006dba2, 0x6db2a0006d32a0006532a00064b2a, 0x6dbaa000653aa00064baa0005c3aa, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0xc4000000b40000009c00000084, 0x1214000000f4000000ec000000d4, 0x123c000012340000122c0000121c, 0x132c0000125c0000124c00001244, 0x13540000134c000013440000133c, 0x13740000136c000013640000135c, 0x15d0000139c0000139400001384, 0x3fd0000023d0000031d000000ee, 0x436000004460000046d000001d5, 0xfe00000585]
private def sub_c_0_0 : List Nat := [0x12360588310000c3d8883eaa000048d81622c440030f61c24448800b036298730e00162ac0b0f61e002c400b016002c3d88a2d4580058baa153982d4e0016216e517b160028cd185b8b7000588b0f4628c000b1161e8cd19, 0x3596500030f622c402b05707c0f5ad593000c398786fb24002c7d906c3644003106221c2c800061ec4438d8f001606a858cb1accec7000ad9468dbd8d001462b656c00146a8c9b8b180016e588a35468003106220f6c0800, 0xb36002ccb5365865ecd000a3465ccb800aa1606c7591b30d5196998b320028c998330002c9338b2b65acb8de62d66000518a326dacb80012361584b0b2396580030e61e1bd9c594b2a0018730f6221c437b2cb26d999e36a, 0x617694000916136900031161f689a9b540af68c0030e622c3c378716bf6880059eb24cb5aa59fb40d55971b0b42002c2948b40002c2933b3e0018730f0796780030e622c3c1e03e6b1674005852f16700059ab1ed5196998, 0x1629855ad0016adb533c3616b00030f62215ed580061cc3c2adaa00162848b08618c35848a6b5200188b10b2769da0070b5000188b1061ec381f03d6c2d7837da700168ec9da4b4b65994d92b40d5196b6a36169800091, 0xb6a002c958fb44d76a85b1b656ceda0001ba30db55b3000c3d873596ac156d900063ac6885db1001541aa32db5d6bed8000b0a46ed7800b27606c8daa6cd64996da6b5169d983132163698f5ac3d064ed6b2f1b680da65ae, 0xb68d9994a0326b6aad7b46650d6adab33b5a08eb0800b075801182300157ac1563ac0002c1d5fabd58aaf000b0757eaf561abc002c1d5eac157c00580abb57aafd5e001602aed5eabc002c055daba00048b0961a29861b46, 0xabc002b0582abd596af000ac160aaf564abc00048b0db74002d013665d6e40056ca34836dc000b6cd30a4db7001629865b6001542c0d91b4d64db0562ac6002a85a7b636cac85b3ac4002a8581b2369ad4593b396a6d8592, 0xad95d2ba000adb5bade000a315b2b6d6d000c382e85d000c402f5bb00164ea8581b22d0191daa6cd64ab30db698d8101d67001542c0b61acc0018831161ec48858a9636c8c1e8576a75940055e1495a2b2000abd616b3567, 0xaec002b651a5af7000031162146ab65870e56283e20d430901d95bf000c3987d18a321c839000adb6fab751eb7c0028cd1aad8c3987d745d34716c2d7a6a2169951faf75dabd5be0016f28f5bd0015d2bbd1eaf147800518, 0xb0f4528a0003cf65e9d5383b8c16e35c7b90000488725b8eb6e380061ec3845dc60014668d2dbb8a002b651a5b4b68005c3b814d6e2000a334696c5c3000c3d88887b84002dedbeb7f4728fdc0aed4cabdd7ab82002ba576, 0xa988d9925b7406d82b15ce000902dc236118ee11b000b141cac3bb877000188b10118230001e7b2e790473afb9a000488725b8ebdd780061ec384708e000b728adcc0017268a2f25cd72ae58005b943ae5000b0f442e4800, 0xa9975000518a32b5ae98005b9446e9000b08ad95b0006220c2e8800b01610655d000161e86dcf00169edddc2b896f574d225b5716a8581b2369ad45936476aad7366b2417596dc85bd452e4ae45e355ae5dccaaf736a9b01, 0x456002afa31462002afd8641f75c00518a33469883115b0b5a93d1e0f97580030f61c1eeea8006201d03a0006201682d000b896f6dfd22b8b73d7652ea42b6ae45d2b94ba28dd2bba74d57c51446cbc57ed565cf55ee6b01, 0xab7486972b6ba8b02d6192629762b3dd9b5b774e6dde00176aedddc7b377400583abf618beddc001602afd8612d76c0055fb05618f6dda00162839587765764005bd0b41d2eadd6a6abe163d167708aeec000bae8c515caa, 0xbbe4f400587b1144aef800abb6109ddde001586d3d93aa1606c8b23b54d9ac95a8ac680edbb24b5d6ec2edc1b9d77ae7000b7770aa8593b0364591daa6cd6499685db9173e9edd0b89746deb4cb6ec92dc5bfa457156d2ec, 0xaa16bac9d81b236a9b359265a79ed35dabb7775fc9d01b4cf2ec000b27542c0d916476a9b359269973d5f53bba16dd925bdb7f6e196dc4b91752912c0b8ab69765acab74869719256cc52ec567bb36b6ee9cdba80009edde, 0x43686c00583abe5faf2800ac0a09410005b573ea8581b2364d5c5014eaa7e44de40015b13aa7500173ee05e3a45485765e3000b1eec85abc17867fc89bc578c0056c4e378800587913224002c75253fef0800620106f0000, 0xbb216af05e3bc8b66e2d2dba80028c5195b2b64005d3a91742c934caa1606c8d93a84b6a915e4ab54855b260a029d5414888f97950daa3bcd2d6f2000308269ee5e6001602af89a134002c1d5f30861000518546a8c0055f, 0x57d6f6dfb2db5d752bb1bdaf55eee0522b8abb2975d40014cabdd7b00079ecbdd55d06f6ec1bd000244392dc74f760005a7b51586a8323b5d64ec0d91b54d9ac956340773d2bdd4698afa9ddd0b6ec92dedbfb70d5e8ddd8, 0xca0003938e71c000393b4768002c1586b0157ec197d12c7b44b97e7b379c0055fb0d62509a13001612c4aba574000f3d97394bd5d55e4000244392dc754ea800561b4f64ea8581b22c8ed5366b256a2b1a03b6ec91a65cf, 0xa45772e2aeca5d7a2a753abd2c1d71076bb14440030f0ec1d8002dc61cc3d88311b0e1cac5511a2a9004588da70bbea5d4c60e23d1ebba60e002f3dd77697a40021342379dda38e0ca4de50de80016168c13726e00188065, 0xb9eafadedbfa23472e05c4bc947ebdd76af544400561b4f64ea8581b22c8ed5366b256a2b1a03b6ec91a65cf57d6f6dfdb627b73ad732d3cf65daba57ba95e2bb5e4a7aaea88dc4a6b49ee9d110014f6dedbfb9f6e2e05e3, 0x2ac7235763d752f5000ad82b2ea000a31464720e4001460558ab0001c9bbb7700157ec4a1f43e002afd823dd4540051aad961c3958a480835daa0d00173ab0da7b27542c0d916476a9b3592b5158d01db7648d3196dae, 0xbd57b5ecdeebdf1f0630c56377b40051818a3140056c18c31800580b0961864def001602b058615f7b8005ebbd93360828526f1fef6800ac162542a85001576c1d8621f7b000583ac1618ccdeb0017a98ddd46b4d5ed55ea, 0x77555047d4ba9b718ee3a8af6000393a875000188b1011e23c0058a0e561ddd3ba0015eebd57a0017415d511b9d6a2b0da7b27542c0d916476a9b3592ac680edbb24b70d32d732db2eba5275bcb7aaf906d15bca87ef3b77, 0xb88ba68e5ed001446e7561b4f64ea8581b22c8ed5366b256a2b1a03b6ec91a632db5d4f2f6d1ca3f70ee01bdaf7476bd800a796e0f3d97a3947ee1dbcaec6f691ad9b8b5e95f5c941ab7af2a1f754bba982e0b98b997a2e3, 0xacb59c9ab28188c92dc57bbc97b55f0cc0bd77d06dea18caea8aa1fbcf1fef82858f97bef8c316def0af90cc000c3d8887dbe4002aed84b0c4eaf8800ac161ac4a7cbe00018805ebe0178005870e56295f0cc70b7c0005bd, 0xbe76f5595a6b5ccb4f3db6b736eab2db8b2e7c8c0baabe82655d21fbceddef50c68f91fef81810014ee9eaf5be80017b22741b7cc00511b5164ea8581b2358591daa6cd64ab1a03b6cd309edceb4d69edbdae65a79edcdba, 0x39a4ddd55f5be9740c0800b51586d3d93aa1606c8b23b54d9ac95634076dd925b8b5ccb6cbb57bbadddd8deabc11f2fa8000e4ec5d8800b141cac3bb576a002d3d93aa1606c8d616476a9b3592b5158d01b4ca236dd925ce, 0xb4d6b9969e7b6d6e6dd565b7165eefa0d5757428ade543f79dbbdea18d1fe3e5f0bec00288da8b27542c0d91ac2c8ed5366b2558d01db66984f6e75a6b4f6ded732d3cf6e6dd565acf6b5925b8b2f7cedeab2302ed5c7257, 0xbf0002f80548f97a1095e9a9b22c27df8000c3c2784f000c3c2a05400160ec49c738e002c1d60334668000910e4b71ceb9d0016216e513bee002d3d93aa1606c8d616476a9b3592b5158d01b4ca236dd925ce1997cedeab2, 0xbe76d89edb8b5ccb4f3d9776ae392b937bea71efcac0b591b0e85cbb90b7afa8005b91b236000b78ba6bb57ab814896d5c5ba5729702dda2972e9c2e45e2ebd1b55611d532fc800abb60ac312624c002fc47f426ec6445e0, 0xa236f174d76b51586d3d93aa1606c8b23b54d9ac95634076dd925ceaf77cebd5c0a457156d55b698acad732d37aadafad15bce87657d7b0017415d5a7b27542c0d91ac2c8ed5366b256a2b1a03699446de2b2b6ec92e757b, 0x7635eef2578b895da915d6b8ab6a8ed560f55ec0030f0f41e800550ac2c8ed7593b03646d5366b24cb4f38cc302cf2d4563406d32fb2c0bef73acbbaa3356d89ede5b4f6dd925f3b7ad5edc3b1bc105093257af7336bd800, 0x5c4c169c571bc97e68edd6bf4002b6d6fbf20029c571ae200039376bea00288da8ac369ec9d50b0364591daa6cd64ab1a03b6ec92e70ccbe76f6d732d3ce6059e34cbecb02e95ca5c1451725cbb2f7ddd51c775f79574db8, 0xac76a101db6b736ead3db76496e1a65976af7389ed111997ccc0dbd678acafb25758174ae55f773aea9702ba26f794cd1c7a2945ae5baf5c97e2f557b42776eee5e84257a6fadfa9434e8325e4a703300030e0c8190005bd, 0x3351f69d8000e4e95d2800bb9542c0d91b2616af057bb9c95dc74fc26e66a315e8001576c1127b9c002ee5da8912fccd57b001456f3d1100177e9dd3c5ec60400580abe04408800b27542c0d91ac2c8ed5366b5d649969e7, 0x6476a9b3592b5158d01db7b5ccb4f3db6b736eab2b24b7165efaba5bd4318cd47dbd2002d4561b4f64ea8581b22c8ed5366b2558d01db76496e1daddcbb6332d35ae65a79edb5b9b75596cbb57b7b4ed0c5e8beae96f50c6, 0x1574ae15c000b943cbbabf4001888790f2002b6d19a355b188b0fa3d5c16c2d7a515cc3ed72a3f7e00056da355b2b7570a3947d6bd72ae77d800573a4d5cc005b8406ed50c5e8bd0002ee5db199542c0d91b4d69ec9d61, 0xabe284508000e4e41c8000b8ab66acddcbb564ea8581b236a9b315c2324c0a25fc894a1541ab0a177f400584b0d625582b0000e389bdfb8fb0e2f15fc0016168c14cbf6002aed842885100055db044c098000abb60c8c919, 0x234ebd792e6b94b980055db076248d11a000e42ff13717e3662147f4eb7f800580b096246c8d9001602b058917e2fc003d31422f071c1b6f26aeff000b07582c49ab356000393796f2002b60e31c6002c05601782f000580, 0xab34b175d2bbf5552feae611259d41dfcb9cfe6ff8f17a6224005801e23c400580b123ceff800b8aa1541c42506002e9dfe2be59de2b9413859c005852ce59c0055db1257caf800abb61ac4957bfc00187089112001dd5fe, 0xa76226f4de85ed6f2fb51bbe574e8e88900176d09dda199542c0d91b4d58591d93b54d9ac9563b5080edb135b5ccb4f3db9650312d3db76496eab2811ac96e2cbb5776b4ed7b53cbd37a2de5f6bf146ef95d3a5148d6cdc5, 0x4a30006b0f19e0f0af8a83001602c20d61ac002c12514a2002f95502cf3b078df1800f1c982830017c815cec7f77bcb38006220ac158001996a2b0da7b27542c0d916476a9b3592ac680edbb24b716b996d976ae60688bb5, 0x1576c21415cc002c4008010002c4009012002a85616476bac9d81b236a9b359265a226f25dbbb4332d3563b5080edb1353cf6e5940c4b4f6dd925b8b2ed5e88bb5bd37a2de5bdbe77daf951dba74816cd2f5d756941dce, 0xb51586d3d93aa1606c8b23b54d9ac95634076dd925b87696b996889bc94f6f9df7bbf772ed8ccb4c79edb5b9b75596b3dad0224d594597beae96f50c62251f64f0b25cd4ee133cc11b7a00030f62223446800b016106953b, 0x84d2c4591292227def305800161488911001611612c2000c3c218430017a5dd2f275e468e439026f27a310580b00017aaf6a381e6f907ca3b6f2e9d205b2baa97ada5d7512ac2f25ff556f4800622c403e07c000a0c04dd7, 0x5b957ec11f33dd44cf7000b51586d3d93aa1606c8b23b54d9ac95634076dd925ae65a226f2283a7b7cc04dd7bef77c045dc426332d31e7b6d6e6dd565acf6b49ab28b7165dda5e80b170e8edf20861dafb4b40b4b99614fc, 0xb256a2b1a03b6f6b9969e7b6d6e6dd565acf6b49ab28188c92cbb57bb576eee089bc8a0eefdf7a7b7cc2c099446d0d449ad6687baeebfb2247ceec36f5037c65f85800164ea8581b236a9b35922ce10efb4fc0b47cc00588, 0xbd0002c9d50b03646b0b23b54d9ad759265a79eb1da84076dadcdbab4c2642c5a7b6f5949ab286496e2cba8968688cc0a1fbcaa15d2b77bd77a86347f8f8ac141800beeeaaf2889000332b0d50b03646d35a7b26c8ed5366, 0xb6c4d6c9d50b03645b35b96516e911b4335acd0f75e8bfb7bd59381b79802b9573b80381c504b0c540f008006201883100062012c25800ad838070000adb5c3000000e4e05c0800aa1606c8d9397f3f1275fd0017aeec280, 0x6996b996d97c036f6fa2b2a2b796feba5bd780400593aa1606c8d616476a9b35aeb24cb4f3d63b5080edb5b9b756984c858b4f6dd925b8bb2332b2d67b5b591a65976af804c0d15bcae96f5dfdbdeacade5f67f293b00800, 0x16a2c9d50b03646b0b23b54d9ac9563406162d3db76496e2ecda6b5ccb4f3db6b736eab2b4cb2e26541e01be76f6fa2b2bcae95bbdebbd431a3e2830016a2c9d50b03646b0b23b54d9ac9563406162d3db76496e2ec8cc, 0xc06001870590b20023e462bd780800593aa1606c8d616476a9b35aeb24cb4f3d63b5080edb5b9b7569acb889132160665a7b6f596b3dad6496e1a65d9507726efe01bcb7a8633a5bd66ea3e46555aa0c0058a0e561dc2e01, 0x5126b59a1ee2ce7ce8e51db867cc00283b27542c0d91ac2c8ed5366b5d649969e7ac76a101db6b736ead35971122642c0cc26aca0625a7b6f595925b843f456f2b77bd431b012b00b41663fdbdbe0a16f9df62ce0aef24cd, 0x6ee444fb800abb6089512a00170ee05489e500d41e03001602c20ce50600066561aa1606c8da6b4f64d91daa6cd64ad45634076ded732d3cf6dadcdbaacb59ed6935650311925976ae2244ca83c0777cc0df4bc888ef9b43, 0xb0025864c80c08002c9d50b0364591daa6cd64901db76497defa5f365a606f2008b70ec5dadb626a7dc94b8e26f26ef7df1784f06f91f7001542c9d81b22c8ed5366b24cb6f23b1b2e59efb51c0b570f01c9b3ee4a863425, 0x237dcc0df4bc97ccfb8b2c0b8187948095210cfb800be21682cdf6be5476e9d205b381e97bc71e43c8005852bb81c003b1646e389d13708726e105f1c0c002c3584abb0524013a274002c3560b002bf0260500157ec3584, 0xb12630c6000b70ec6c96070b4166ded1bbe774efb51dbe582400605b70ec6c9323bc981b0385ab7b7cc7960800120254843c0e002c05601602c000593aa1606c8b23b54d9ac9203b6ec92dc3b1b6c4d5969e7b72ca0625ba, 0x65a79ecb8b0c11827054809377aef0137b7ae3af9dce2257da2402bc10002ff8b0b70ed6db05a0b36f68ddf3ba77dafc5f2a474a16cdc5bf9566961122be3c4ae2eb754f4e95aee5ca1e6fd544aa46317e3afc14002c1d5f, 0x6ae160f9bb57627df046099377bef885a0b36f6f9df6bf17c815dfcbc859e105ce0b00028ddd3a50fe6e75fc33d476fe000514679d519e0004dc6338e6ee44b04800b27542c0d916476a9b3592b6ec92dc3b176b59ed6db6, 0x6a8d0502e0a000c3d88b100ae159b4609001614b0e08000c38175fc0007cc895df3ee002aed832207cc000ccac3542c0d91b4d69ec9b23b54d9ac95a8ac680edbdae65a79edb5b9b75596b3dad26aca062324023592dc597, 0xa797f3045bab496a494db1b696caa85626c16c800358b64d70605b2000c6d8e31a2196c800311620c3d8760a0e182ed1d93b636cad9b5d6c01bed8800620c4587e0a0e00f902da26a6d042be0b000c3d875a7b45825ac055, 0xb2369ad3d616476a9b3592b5158d01db7b5ccb4f3db6b736eab2d646496e1a65976af765c6dbe5649389be0cb79801fcc7dae4446f55737b2f5af15eb99924281922138189b860d000c402360c0001c9c6b8d00173aefdf7, 0x26f7c9c6dec24d12307000a38162c9d81b656a2a8591ac2c8ed5366b2558d01db6b4d69edbdae65a79edcdbaacb59ed69f71984d5940c46496e1ab967bbb76706dbe49d8325fc48bd7834005f1bdf4702c593b036c866550, 0xc1c002f8defa3816066550b03646d35a7b2758591daa6cd64ad45634076ded732d3cf6dadcdbaacac92dc34cb2ed5eecb8db7cac927137c196f3004458fb7aafadeb99b5cab9de299924281922138189b860f00164a4dca9, 0x431122dee0c1e57d6f50c68fa3c80051cbe43ca8ed33ba63c80060da38162c9d81b656a2a8591ac2c8ed5366b2558d01db6b4d69edbdae65a79edcdbaacb59ed69f71984d5940c46496e3075efc1e1f2f95bda3a3cae9d33, 0xb81522ed5dc8a290e2c19f99810d40dd8c1a002c1d6033e67c0051a48690c00058b27606d95a8aa1646b0b23b54d9ac95634076dad35a7b6f6b9969e7b736eab2d67b5a7dc66135650311925b8b2ed5e8e60dc1d76aedddc, 0xb54d9ac932d37a161abe0c1996a2d3d634076dd925b8699767075ebbfaacb005f6ae75c9274cdc1c00066605b27542c0d91ac2c8ed5366b2558ed4203b6c4d6d732d3cf6e5945a7b6ec92dc597bb17d540dea911838005c3, 0xb8b5069a2ecc2000188b1010d834005a8b27542c0d91ac2c8ed5366b2558d01db6b4d69edbdae65a79edcdbaacb59ed69f70b03309ab28b2ed5ed90f2b87702e251dc186f706e0ec0e16afc0f2001542b0b23b5d64ec0d91, 0x1629c5b8b000c443f87f0016f5b359269984aecab29364ddc6dec24d12309800b896f5b3592698cb42d07c9372a6911bdb8ab6aeb527a8584151de3bc32c679343c228baa561200157ec11f4c22001592e94fd786f0800, 0x61c215c580061e12024000b5164ea8581b2358591daa6cd64ab1a03b6d69ad3db7b5ccb4f3db9b75596b3dad3ee16066324b70d31ab8f2ba3836ded3db8984eed5dbbb97750c448a44ac82d5c55b41fee7d5b5d83c5c58f2, 0xe2cc095fb8576aee5dd8917fefa85a0b37da8ddf2ba748d6cdc5101564ae0f16eaf4c3ce15000c3c40080000332a8581b2369ad3d93ac2c8ed5366b256a2b1a03b6f6b9969e7b6d6e6dd5656496e2f50c68fb8500030f, 0xaca04466058acf6b4fb8f2091816e15b27177070a6156ae202f5c800b4166fb4cd05620000605b27606e15b2c2af84404489000aef05f6100001c5981bfe57ee105a0b37da8ddf2ba748d6cdc5101564ae0f16eaf4c3c880, 0x4076ded732d3cf6dadcdbaacb59ed6b240236e09ab4cb2e7dc79048b84e2f02db2b838530a880bb37d6f5c80c1eacae1dc0a5183840000b4f64ea8581b2358591daa6cd6bac932db2f58ed4203b6c4d6dbb24b4c79edcdba, 0xb2364ede5f6bf146ef95d3a516ca08de287140c9fdb20001682cdf6bf146ef95d3a516ca08de287140c9fe0e0016149f93f0004defdc7d87178ad9000bb97ac9d0f200016066561aa1606c8da6b4f64d91daa6cd64ad4563, 0xa8d4dd4a5038718570b000abb6109f6150001683e5e0a393f2e260cc1e000400581996a2b0da7b27542c0d916476a9b3592ac680edbb24b716d89adae65b65dab848b84e2f028f2c29706fae0eb641f2f04fcc1c002a8581, 0xbdd7aefa8c6c29188cd6120014f6bde1327466b09000b55542c0d91b276cae8e0db7b4f70905abc15eed9000b27542c0d91b54d9b07dbcb7b7dafc60cb657ca8edd3c2d51a902d95d54bd6d5445290e281e15b64002e9dc3, 0xb4d596b3b4cba3836ded3dc257bd59613bb3852ed5dc3342c1ece120016283958770584c0060e0b18369edd1b4f58591d50b5d606d5357b5164ec8b66b2558d01db626b6dd925b865a79edcdba650330405b2b4d596cbe12, 0x4076d89adae65a79edcb28b7569edbb24b7165dab880c1d6cb09616c1981479614bea200005bdbdb712dfd1cc2c002d3d61647542d7581b54d5ed4593b22d9ac95634076d89adb76496e1969e7b736e9940cc0b0203075b2, 0x26b64ea8581b22d9ac932d3cf6e594597bfb7baf5e126877d463462bca5fcc0e12001542f427e2cf7db09000aa1606c8d93c1e59efb60e001454f75f7302cd1119ad6876c80005819964ea8581b2358591daa6cd64ab1da8, 0xdc1c909c138002e004b0c540f0c000b81606b0b23b54d5ea85aeb27645b359265a79ed45634076dadcdbab4d69edbd65acf6b4405b2198c9008935b2f7d5ecdea18c380fbcbc852f25fc122c2e002f5a81bb1850005b6, 0x3cf6e5940c4198162dd5b7acb59ed6880b64c930b098c1d832b25b869965f095efbe2acade600bec939fcbfbae55cf0a617bb86fdc6b3c56972b0c09cbf74817561929ee8c4e000122e8dd1800b0b460a794f000c383f619, 0x1984d5940c46496e2cbe16c182630709cbb2e0aed213bb779c633fb013852ebcbf560aae5089c001612c32ab556002c3872b1561aafd80704ec84b38200169ec0d616476a9abd93aa1645b3592b4d58ed4203b6c4d6d732d, 0x12fdd912671ae4c9b919260512314823782f2283e01b383800583b0d624de1bc00160ac3589498ec800580abe25c4b800b0358591daa6af542d7593b22d9ac932d3cf6a2b1a03b6d6e6dd5a6b4f6deb2d67b5a202d9058, 0xf52bcf2000a30a9d538000e4db9b7000b07580d41a800105a41144c2e0028d24748e002c0586b123b076000bcb44706dbdbb2ba559522b8ab683fa1dab783b07000c1d1223112626ee3707000bd77b3073935045124160e, 0x6af6bac9d916cd649969e7b5158d01db6b736ead35a7b6f596b3dad1016c89ab281894f44bd97698c92dc60e2cf48ae2adaab6876de85abc179688d64891189d912626e319f0bd61d891f0b8bc351039f01e4235031b72a7, 0xa2225f07167bc016a915c55b4876ad9e4bd985d414bf52973ef1aeca6b4baeb1bd138002f65c4a456f6c8daa6cd648df33449f4aa065d352951a7fc34c2aa5000610a6ab1d30cf28180002c09cc1b712a80ccb0358591daa, 0xb7559440058139709c5dc1130121abd67b5b6cab207c0576f1fcccdbdc79000581ac2c8ed5357aa16bac9d916cd649969e7b5158d01db6b736ead35a7b6f596b3dad1016c82c0cc26aca062324b70d32cb89cc1b6f69edc4, 0xb0002fedeebd6a5206000beb188632940016a2b0da7b27542c0d916476a9b3592ac680edbb240b0272e138bb82120663573c97daf005a9f879000561b4f64ea8581b22c8ed5366b256a2b1a03b6ec92d35ae65a79edb5b9, 0x680d9ac95a1b40d5196858b5864c40000aa1606c8da6b5169ec9d616476aad73666af64996d973cf58d01db66996dd925b8b736eab2565acf6b4660581016c84e048b84e2ee0981131446f29e4bb3032f7ab2b797d9fca4e, 0x19800048b0d612804618dd6ab59c005ab3c8d69acc0cac2002065a964b6720600026852d90dba4048fda340c000c41888563c8001b233635c33000354b2c3798b5af31ac8c4e0006aacb9b1d8f6a8cb4d8098001676c0d91, 0x6458740058a611870000dd186d930d80065963ec86096b1676cfb5465b83b0d0006b8cd4d860e000d9ac98ccac2002d5b54b4563ec933d198d8ecfa01b74330005ab6a96499ed8f6596884e0ccac26bad68c21bb59d9059f, 0xc3cd5191d8f6a6cb0f235a64d87cd7620b5ac83108dd62ccd8c998d697878000a91bc30da1621000308d75adc40001acb2526987c00098b556aeb0e1a6b963d969b0b4b86f0e5adc3a52c8f34c64464f0f000c396b48f190, 0xded959b9acc50002c7d95b24d4da03666d5542c0da7b54cadb11e8b3f6b7135b5c4e00048b0961a64c54b16c4c002c858fc496e1a6e2500146a8ca0ec48002d55ab10188c00080c44d6040000b3d67ed0e1ec44002ce098, 0xb2765990567610c9461629000c4188b0f61d62ac155db0a5e5915930ac15c37871652d2d9c03c6b44d1ac9ae614cdab394b03ed8eb3800b2563ecae273c964f1433fb44d8cc934f69680713800622c4187b0e67615b04b69, 0x61f64f04da20781c59606f0accff14e2a3276598b0dec520019c3373258a800310622c3987891b0b62ac9e09b440f038b2c0de1582bb4b47ec34bc13364d8a46f31631acdeb39e8610cd86ee29000c4187b11b1415c2b326, 0xc4f8a714800620c4587b0eb0b628488570ad64f04871b44cb01e629c54c8cf4178614c26d4db5c56c9f14800b14c29ad1346b2ca8619491bada715800622c3d87091b0a15f04b230de5e19bb092363798b62a000c4188b0e, 0x3d04799d3223278c400596b3d542d162c682d4d02e2d6b98bf181e8b5ace46ee2f00163ec833ac60002cb5af326c499162e2f230f0e62f000c3d888716cec94a562e00167acee0b662d719a9acc5a002d55ab6b18b000609, 0x65ad4c1f634000246c2b4f61a52319800c62472d3da2c58d05aa629b2c81716d6447e2a59731cc5f6808634ac396b40891e6458c800585238470005a7b458b1a0b54c52d62cb5bab5281716d64152d718e1ac65d8bc865ad, 0xc6e634a5b49c7200196b16c6e37b1c000b24d9acab6ac4c6b09b32ec6e002a8581b2369ac9e36ac58d8005b46c18d80062cb456dadd59cb20d4dafb2c3c968319b266c65271a1366558d400310622c3c38149698cf8c99ae, 0x65d6831d61d1ba30db3e3b0016dadd3296a18e6cb11cc5369da9e3a296d09970c026cc718d0dcc74002d159c6a16a991b292396d9aeb4926c6359ae306727a31d000b75671a85aa646ca6cb5b6b218d6a8593b518d9aa638, 0xc5e2a31f000b3cc6d89d96aa168b163686838a5a9e2fb75672d0312c758f8c6e3f050c69ae8ddc5e002afd820500a0005ba69cd2ad063f0018c31e9ad23ac971f000b5ace46ee3d00168b04b5c69182b1e000c59689ae335, 0xb5464d91e3e00167aa8632c7600194b5fc6364319000b2d8a6d3b53b458b1ac3416d18c6ce11cc658ef1f55e1815a1a118dc618f4d6b6764a52f18800c7d8718d136c7c002d3b1cb458b1a0b54c52d4c6e10c6ce30da163c, 0x646d52c9b40c84c59998dec8965b21000aa0ce3131933d190d9b5b62979100031161e0f901b32c86002ce581b23586d53236a964da063eb2c79cc68dec8080f20e420016dadc94b6939040031e6b4d658e8c1c80001b3338, 0xc53922c832cc92002d59e46b5692d4b27c564d0d7359c90002a8592ac36aac9e45650daad25a926b91b238006a7606c90de6cd902d5646001916cf5506b98cb05da068591400354b2563da9b6ac859140059cb03646b0daa, 0x6a6791ad32c03ac8593202b5ecf99b1aec9e002c2d5db040740e800698ce4c9e4e00164ac7b4b65968b2659ec4d9340030f622c43258706a615c2b347c9800187b0e694d3437e4b00164b1dd8fc8f68da9e22c9392800593, 0xb6b8a0006293c96ad20192b6d944a5949b75691938ddb5a6b9a323fc4c64c54b43b3cc6460011639944005ab67c6bb27592b4594328800c456a6d259e6a993c6f316ca0002cf354b1ed4d9664f6b2ca8d764f001679aa58f, 0xc9a002c958fc77586d564ab46d4d966223c96ead264d6b48fd00db56c76b46f65035cc760640c00164ac7b4b6a6cb326992ca38a326800b1f656c95ab3c964f145a26c767acfdbab52805a5e26c98901a4b462926b993dad, 0xb2163f2ad66c5994c0059eb1f64312d916a98a6b35aa644d150634dca852ad4d9fb4387b2a800698d81016540014628ca0c41800191e23b536aad5d9dc4b6e326d6164964ab365229394c0036069880f29000818d4daa5ab, 0x78ced9583d0e38259d3543ce154d83376b8d0899a013296a594345c980848f240c9c0840058fb2159b1959e6a8262d520167b9600059c10194ec9e2919989311656b218ef19e0b6c795c00622b418cb2b0006476af29b40, 0xcb7682d162c682d5305b5565c300ca11f6416b59c81602c002c058402c058005a2c58d52dd5a4c16369aab63181642cee29cb6002c8629b1ed5196898b558b100b450439672d00032664b26659000c4188b0f61d612aed85, 0xabb6101002000164ed5da4b74d51a0d9e40ad7d8e3631b597c00590c5367b16e32c63972d065dcbc002cf550c6596d89e5d001962c8629b1f96acf59dc5982b18b416b8cb98999418005b18320c387a06e339cb8001ac353, 0x6b4d65016630016b4c898f6a76ad9659ec178cad1662668d058d02831e002d162c6a864319e0b322d8ed28dacc40032b353b56cb330d9eb4597db3e20cc2001a9dabb46d5328592cc200304dab0404d1b3b2a35d98000585, 0xaa1606c9d916816e332e66001541aa623b536ead5566642d10a4a3fca59940064d199955ac66400195ed4dbaaa167b1de5eb3b03316357c16cb32fb416c79831020ccc2c85a1e63cae001a99e4b56cb2dd5a41bb6b4d718f, 0x556b09654fdcd0002b028b516002b05864f199c0056052aa5400584594b280058801402800588a1f43c005f7be99980056c12624c00585a31464a8951001464f61ec000d51ad40cb0399000657cc960733591b255872b800, 0xb1228851000abf60ac4a0040000004e6ccd8002ebe69010028b222a2d48c610e6c00157d1522a001576c1915cd6002aed8225a4b40066752aa2e19e6a001574b516a001576c3153cd2002ae9642c80000480a52b99c0428b, 0x71b7d6ede710001c9bc378000c403606c00062cd441bce0002c1d5f31662c00584b12b1562800b07624eb1d6001316279abcde0008d13228f13f37000abb612c494728e002aed82b124c899000400288c63dfcda002c055f, 0xb02d4ed5b540dcaa155556ce80028caaa554002b62a85500018786e0dc0006331e1902b9aa673001464570ae001464640c8000026efdf7cd79a6fa3785ed4f17ae71bd370e8edf20f41dafb0780e9537390006201e03c000]
private def sub_c_0_1 : List Nat := [0x732e64005c3b8150b3b000a329dd3b800abf608fe1fc001468638c700146954aa9000c443686d0002845e41bcea0000400925b9af349640145ab352e6cde365ef9d658a6f15866ecda6af38470cd9235c85900d966b39673, 0x6a4322ea31e732003148095cd9ac96e6e0145ab3a808cd25933566f1b377f332f63037dda9d8f0daaa463b5465b381e9c0d62b6a8571213f906d3bbd411d551752a7ab0d9579275a299d8b851cbd2b7dccb9900162839587, 0x18ec70cb000c53676a859ec59689b419632ace998d8c32a0028c19532a002b619632c0000400925b9af349640145ab352e6cde365ef9d658a6f15866ecda6af38470cd9235c86747339cacd58f6a8cb4cc399000e66c0d66, 0xcd25900516acd59b33592dcdab9b378d97be6ae469bccdce41ccd9eaa065ac859a6a79c856bd332c001afb1c18af4c0051a15a2b400550b3c02004e692c8028b566acd99ac96e6d357234de2e6cdce4314d9d6a6657390ab, 0x57b1964f180446d126f000b3f681adb2e36128c005a3bd5606068000139ac046692c8028b566a25ab9b37e6cb3d542d135f6a61ac56b1ccbe2aed04de6c65bb05b997a80016e4a3732002c296e2dc0018706b0d600004009, 0x618c22d4a032f0d6591e21182c7b10800b75690548deb2ada8f45b5b5b9dc00593b03236c840db341b17ab66b241adaa32d15cc7aea4a3b753792aa019359d15cab7aa728c0046593d3d0c1dc660b71f3a0006b66c19a32e, 0xcd64b57366f0d8366efe665ec606fbd81b26d0251daa6a8d68375d481f3858a677b3967d91b1fc422a46f342733655431713d1451d646957823682ca300161e34c6900162839587758eb00030f620c46c558507a0f9ad354, 0xcf290922a46a7ef500056c48c9180051848a9140056c484908005184839e4002f65eae36f4dc34e5476eadf805512708c818437b8c59fc7b79e0003100540a80051a4e49c8000080139a4b200a2d59ab3648db20f5206d9a, 0xb0369eb332b6a564b13dd46ccc7ad56771bd67d8fca30006580400925b9af349640145ab352e6cde365ef9d658a6f15866ecda6af38470ceb9b246b90ccc606fbddfb2166a236727a903651b53b56791ad678bb576e24bdb, 0x177efbac0cf6002d25baabc292b4d6a0015a2b4d6aad2003165aab3967d8935ccf06c2d05a5c378718e81dcf4001ae32e3619e0003d4c5202004e692c8028b566acd99ac96e6d5cd9bc6cbdf357234de66e721669a9e72, 0x3279f40fe4b4819f80001f2938d32701f000c418731161e244bcb2b6740f49a193698d042a857b3ad600f9b0676c2c6e8c463a07c0031062360aaed8507aca1ae01f03e00189317b5f9f400181bee8fd11b4dca927b3de7c, 0x934c173a4070ba4f340b8ecf40004c897befa04005852784f0002dc8d51a80032d6a8d4cca1b0c999519414ad00001aa566c596aab5e2965b9eab55a9b75234cc181beebd73e34567a1ad5ec9acfd9d307255cfe002b3659, 0xc539e010d9fd076e9a2a01042000c9682d0600188b1065ad35b099307ac57410006a4d96c0daa6a6da2c7e7f0015b28d0e51ca001aa566c599b646b2d3316ab14e6e720606fbaf5cf56ead25a9cff9e12aa0167ba0035c6a, 0xa32398730007a98a4cb0080139a4b200a2d59ab3666b25b9b57366f1b2f7cd5c8d3799b9c8181beebd7334a3b1f645aa32db54663390aecf575072b3fcfe1ac10da057b6ea4f67c3e326b3a4a300163eb33156a98b2d532d, 0x40a204003d494602004e692c8028b566acd99ac96e6d5cd9bc6cbdf3572373739037865739629b3a2aecf550b458b1b45d463839b17996ccc606fbddf65d1ab05dba69d820b74091021adc763a4482040030e1022040051a, 0xb7567318d90b2cd4d965a2c58d7f1a9e46836831999064cd08c9dad186ce59294932c00004ae6cd64b73766d720023349640145ab3566ccde365ef9ab379235ea62994767aa8195b3b68b16672156d05898812386b2dd35c, 0x4f09f2eddee81b040168000e4db13e000ad9626c35602aeef4564294f09f246a78001626c355d2ae54e0f157001606a835a6af6aa35000aa1606c8da663cc6c85c090016e88e196b518d9ea5b6c756e4cb000c6c80dea000, 0x6d8000cb631b2165aa8581b5016204c6a7a88fc54b163ce64d9e02db24af5aa5aa68630543dad90930ed902d0018dad43d4b6c4d6c99960b08fea8596152c58f3e31b2064d9e6416511aa04b50692a195f484987a049482d, 0x14cd8ed25a0c5e002a8329b5d649aa4a300165b18d9032d59016b5365968ed162c6bec70f260b682d8d1fda057b6a71036c6ce298a4dad634c84f4191050cd016800b536599f34329237590b27b5a6b1431e890930d9a1f1, 0xbba1000666bef77d1322469d9e8004a3b458b1a0b31652c4da99e4c5398ad6b2fc5f6eb19d9cb4064d933636859059ce7a512afa61e620019d12a67a00160ac4a544a8002efdf74b19d00036764a52720800b458b1aa60b, 0xb5acbdb13203e24d0864c362432c2e8e64f9a1000091b0ac26cb6862664d99793600024584b0b23fa18004a3662ca7335f7bbf98ac86296b1877435bab4829b310003037df045a0cf4e3b42685d0c00187045d0a0024238e, 0xa7895742000b496e86d8a6699988003110760ec00582b129752e80061c0e81d000ccc606fbddf0120b651b1365368b16354cc56db2dda0d096431ab63c160b400329946c4f2dda0c1167314b5802cd09a70c050da189b684, 0x4808985336063a524620a9648ca25a16d2e553344000b0a5b4b6800b3cd52d5d906a7605a05aa65b99aef809b58da8c99b0b4acb86259f402c7b3161d686d33422bed0e0033492d5cc020055dfbee590b55f45139a97b4c3, 0x16149468b0016a6d2354b56375b033e26a30d9468a000606fbaf5ccd77ef4dc3d134756d2eb0f5756f952d5b2baaaad585e5a24006765b3716a9d545e023ddd6890016a6d2354b57641a03533037dd7a8095cd9b2efa03, 0x74606fbddfd0f6815eda9d11a27455add18111cc223bf8d0cce04400130e2619c33800039398730002c866c012b9896e690105900516acd59af36e6e72020416d9e90927a0e38ebb811246d9ace79c822000d1644a2668c, 0x4aa80661c4cce4d0d2022614cd12d6e0c3eee3b420000124b4046692c8028b566a5cd7dcc0a559876a7335dfd08a1d943272f39c800081012b9b3592dcdd9b5c866ccd2020b200a2d59a816d9eb24d52d5d906a60eec0daa, 0x6a7686d25bab54cb404ae6cd64b737390cd2020b26663037deef821cf0805a2e840ba4f1cc38ebd289b40e894f822870b721140028d0e11c20018888a114002d4da4b576a804009cd25900516acd44b735ae6ccc606fbddf, 0x294375915adc3ac740f992d1895b3ec1cc06046edd1c80cfed708440006480f81f000d5062361b576a996e66bbed14c9b4d481951a18ddd10c7661a56d1a002efdf7513a20005bab576a900e8468ba100059eb24d52d5d66, 0xca96b73de8c908e3b0608a00020404ae6cd64b73766d7219b3348082c8028b566a05a0eacf25d76577f332f63037dd7ad926a8cb6d55abad7686dd5a4b535a822361accd4c452bdd09839ae0c4d1a8fd11b4d9092d32a0b2, 0x6b24d7470003037deefc8498689afe68bd12e63470006a963eb0da9b74792c9b5a65992143484986899119f1d08c8746800694d24a4e840016a6d25bab3d998c0df7bbf6aad5b6667b63ec85914028fd11d66cfed71a6e1b, 0xb1f6a6dd581b26d0320203692cf84e23f66c5e347b34d20000f391f35ece19411ed1e0018730fb0b629b30556465e08db383d048585328b6a5e00002db3cd52c7d61b536e81d6663037deefe8d6a76041db5ad1ca1943b28, 0x67837b49000b536e816d9eccd77ec0d93b22d01b336ab54d5347627b2aafb135b5b5b874f434967cccd00e8f65da44005a9b496eb3739005b67845354b1e3798b68ecf793ec0d93d21901a0201406d2445000b48d506f316, 0x6c56554311c326cccf464366da255f3989877f016800cdce4016d9eb7422b48e8eb556ad9ed6140363f3c32d11400348da4b740b6cf666bbed534758fc4ed8d5f201697a49a4a04d1c00187b0e6c0ca837b4914c640c8b1d, 0xb26d02cfda1c85585975aa238d519c63eb1cc5a233d719020400585a3048c220000139ac96e6d5cd9b8046692c8028b566accd9b0c0df7bbee404082db3c0e82208ab3967f0461eb0364c1dd91681586d5354647909aab2e, 0xcf76b54348dd197c147c30c3c002b058951ea3c00311620c3d875960de1c59603e07b64db30556b56506f0dd63ccf860d940011fa2359ad12002dd59eb03646c9b40115a1eb361e00164acad61c4d6a99188a00167ac0d91, 0xd1da4400151b5679193138c53a380056c2704e00002d089678a8809cd64b736808cd25900516acd4b9b36181bef77ec0d93b22d0040dbab496a70f68926f586d5354646d686f62647ec7b2059867080c9abd7693651945d4, 0xb1986b075ba40386800590b1f8a5910a5cfed52d533d65b646efe665ec606fbaf562ba0810993d079519be7b29765add3281ba88c62484968c745960c4aced20308dd26002c530c61090052e8214a0028d139272001a9e89, 0x2e2b82db49dcf485a4c5f65be5c4002dc93b274005878c718c002b05572870f00005a02004e692c8028b566a25b9ad7366cb3c1130f691b1ed5196e1a8fd118cc61a00167822691b1ed52d5590c52cb49b93967ba4c63bd7, 0xc58d53360080139a4b200a2d59a97347e32b8c594b13cb7681a0b31c52d60c0df7bbe64f1e32250c303175a535e650b894ab6d9ea422bb56eaf15c5522e200004ae6cd8e65a76290119a4b200a2d59aaefe665ed9ae34c63, 0x3ad9c238171c607a19ca1693d1973d180b6c4700b0160016dadd59c238ca5a85aa6478e714da767ed3b1fb53b4452cc6b3ec60ce4d691c0016dadd5a069d8d71b4a3b724708e00030377d5dab7578ae2a921600163ec85a7, 0x3ac97624971000ec8de2b057471d2a4482e2002c058402a0540056c2484900061a05a54404e6b25b9b57366e0119a4b200a2d59ab3366cb1f64314da7c638b1ac313652cc5aa137cb787a50c7eb4036562995156f8cd59bc, 0x7c6d8ce4e2f3565c66f9967322319796e5705c4005906596355c1b7bbe71e9c9cf8ca1755c000b141cac3ba939e002b651a620c46c3872b146dcf41cf10cbd9d49b70016417b2be9e71973a1c7570000de2b07645c4042c5, 0x5b0d171652d7ecb196aa016054b162e20000b66c010027349640145ab352e68fd66b3592dcdb2846ce89c340b4a8e66bbf64996d50c58d4d961e4c52c98926416ae6bb105ad672c732fabe29205455da08cb6d98a378, 0xb0acb2c9d963ce30d9e328290af00047eb35a2733181bef77d94b506bf65b189963cf6aaa8581b276a02c63624b8851fb547a864f1bb49b299095f5ad65127a32a8639330d9a674570000c15e5a7b77ce61c900146892925, 0x3037deefe892e2ae2c9552946c4d98e2cb4796da0da0326d8f19e0b2e2002c9151b2d8c4cb564aa58b1a9b2c63879310326c83548001e732d64aa8581b50162351256a8f50c6993b54d0ed62bc50eaf6d6cc393d6caa9000, 0xc34058b8937d1cca5a835f68165886e3132d6aaa85810b10271b3d4c428fdaa0c626b8df1c349c84374f3abe6516b5434c39099d340b347c47300b000b0b4608690d00005b0d02d010027349640145ab3512dcd6b9b3366c, 0xc7ad9ed4b6c3d037410191668c699082857000016e32b458b1a0b543d85c5eb8c5626c72cb63132d6bc638e56a6cb2b2e20c825f0005192f85c4005a80b189016800010027349640145ab3512dcd6b9b3366c3037deef82d, 0x57c263278de62d5480002db458b1aa3413d8db25ec46b34656c836c0000b7195a2c58d05066246a87b0be2b8626cc72d8c5b40f5ec6e30c66d8f05b6c0018cad162c682d52cb63132d642b260b6a6cb18e3633c9882d02bd, 0x6955955f61a68d6ced69ad667a3f39334c5e002c0b5a406899acc8450f86800593681a49a4a03aca0028d1eb3d60032ad9e6a76adaa592aa58910634baa4002cf6556a76adaa592c5279191b47b396e2dd5a4b53a35a5a01, 0xc358e74836ab2acbadadadc3a6bda361a00199aefabecf789f1c800647672dd5816b586a4234650f86800016bee60736666012b9b3592d0119a4b200a2d59a9b6655bbf54ac9b40c4967ab0daa647672d4da4b75605ad5b8, 0xb5ba3196db8040c92d79516435aeb52f65ea80d1361d63b2d24231818839b063284f85c858c7762e674b900002d7dcc0e6cccc0257366b25a023349640145ab3536ccab77ea9593681892cf592ac36a991d9cb758bd11a01, 0xb02bd98e8c46504858c0947ea5c282c7750e674e7343668805fa800b0efd5fa800a342504a000bbe60404ae6cd64b6fbe6cccc023349640145ab350166d967b2ae1a6a96aab0d52acd686dd68757b6a6d2593681893290dd, 0x18d7525e81600199afb8b2c189f33900090930ed962f0005cafb981cd999804ae6cd64b4046692c8028b566a02cdb2cf61a65b956efd52b26d03125b86a96aab0d66b436a7290206496bed25bad0e376d6b2157b5aeb51eb, 0xb0040080000b016187397200002004e692c8028b566a25b9ad73666cd8606fbddf02cdb2cf655aa5606c9b40c496e0f5e1a6a8cb6b35aaac3686dd5a4b53a1d5ee5204037590b24b5a547461727ea4d5940c4360c7b17e72, 0x83451eff4871786a228470260749e1bdf1fb54800580b123f47e800b06748e900035646a0d3f50016092d25a00002287ac2014b2955dd74632a9b600001002405164cd25a80b1726d8058001001f4f0db6000b003e87d000, 0xaa47f05098bc34fd5f04501b3548000a2318f830d000011845b625da1e96b342c2014b2955d3b02d2a909ddc7eb5485fbdf3b274a3855200160cec9d900005b34008c22db287aab014b29614aa426fd6ee5db4ba4a92d53b, 0x14b29559b93a51c344800b07618dc9b90015480450f584029652ab49298a76e87001609312620015480450f584029652aba767f0c5ced89aec9249d23acf7e280d9cd8002c158649292400668a1e029650160118452eb6c, 0x2c020c21136d8f0e0d5fe6d8002aed8322644c0050fa77a2743e6daa59a0042c2014b29558167644cb46c7033e6126036cbe106b46800264ecb36552cd002287ac2014b2955816bb97ae554c0454a3e0d68d00002287ac2, 0x584029652ab6d86f0eb4706d800346e89d0f43e9db6c7bedb00066caa59a00450f584029652ab02c3b06c8a217e3f643c501784c1b668f8e12aaf622a787068b336c001576c49662cc002c1586abf60cf697d7b5a3c00668, 0xc52606fbd9eb3b8294335cd120031dd503037deefdbab39681a1286512203361e4d0e002cf59db456af04b6764ac98a4e6c00143c05008a76aad652c2cd9a1db61a83b246736d52be0a3e7eb6c00106e43947aa40000450f, 0xcb0cf73da3f69b9534a800bee6057ae9400157ec11f83f0000040094b492545e67999a4c0058f6c0c746e69200163f2f354c4769316590c5231346b5c403a440058fb2159b14b54b236a6d25ba1523132665465052b46800, 0x25b04b4d800a2d5393369a00164314d8fccd77f4cd9ec5b8b305631682d8997256328cbf181e8d32000c0df76a826316255d32003335dfd10a1db4e980016a6d217903aca18e8c3d2e002fb98157ba580058f6a96aac8d90, 0x163daa62ccab64314ddfcccbdb4a016013a6e61cdaa7619a03b8f46fa6c0007271ee3c003110cc1980058f6a98b32ad91b218a6efe665eda50048084b5a6f01cd6d389ce01e9b00146539a73001602b00b3d380034d1f8, 0x6c00744c201d1ac54863122a3692fbddf1ed6a902343d30d332ab45d320240469b51799f4fa494b533350000cd00274e8b86a988f4a0169e99b73704f83da791c69f000244392dc741a7800580ac02e05c000b07580d269d, 0x13cf7751800b0157c4f09e00160eaf988d440022f4dad3b1780000a01202124a5a4c5a8555ac25953b7508000127e102016bef289345cc44307a50947d42002c3ca29440003939b736002c7d90c5397316b54c476a6c8e2c, 0x219a8d891517369f04686618f01e51103d4c002c7b54b496eb4a016ccd7dc0480864229d89151736e384608d0cda0603ea31705c87d6a4cdd07910a207435361f854d4a000488725b8e85d0800012020dc9d27c9a90006a2, 0x4f928863810001602af810020002c8629b1f99b4c689b22d504c65ac478b100ea7b53a00ceb3bd4e0019658fb21825b433fb54d62ceb2dc1d67edd20168ad0d206a7000cfad2353bbf9997b69402d7dc04c5ed4a6b6d68f6, 0x164314d8fccc606fb983446cb99de0a30167b1164c6a989ad53452060032c1810ba4f2c8629b1e0269d89e17177f332f6c5ac56c8b541316ab11e2c4036a72ae8d68ba019d9ccb5a3700810c6c0cf80ee98625368a8903, 0xd00cef2ae8db48d158ae99cb177f332f6d28058c0df71ec43189151d404f02eb8e4f8e6c63ea1d4c0420384f11b36808000d4e0269d8b802130c08000cb16431480913c2e00b181bee4f00810383196acf59dc14a19ae010, 0x33e40c005c31c300cc0000b218a6c8d8f6a988f1632dc1c806d5343d2ecf58ada4bbf9997b694bee024040dc1ec431b0010698c4b4b151d3780d45cd6206002c858fc5397316b54c5826100daa6c0811a1e98c476a6c881d, 0xbbf9997b694c06fe26b69c306002f75ef97e6000058f6a988ed4da4c596aac8e930127e00425ab218a6efe665eda500b181d2ba589e05dcb826010c184039eb40e8068ad0c81b3bd2f6b4e61ad64229d891514f86026b45d, 0x944002c7d90acd979aa623b496a996e91c528fda2b43c4c29b0731d40860c00590c5363daa623c59690818c4d1ad710090300163daa623b49a4c049f801096924903307a06422ab5853a481800012924c00084b564314d8f, 0xcab6b70e5d7bbb9f0fb93783b9f00055fb0409813000d2ba5b4a800b1f642b365e6a988f165aaad75aad4da465ba4714ca2cb4cf8a532232429c0fe7dd320005361dcb40019658fb2182716b5465b6ab07358402d15a1a40, 0x26f846f31f7839a840058fb21599a0e2ccab26e766a03f0279154f480d29970aa5a39a800051a54aa940058fb21599a0e2ccab6b70e4b471f0743b1f771b122f66a0000606fba2302c026c7d90acd9791fb41c588044c591, 0xd40002efe665ec0240462ccab88ed4d3b585a8674e1180d298332cebaeee354000bbf9997b181bee88ec7d90acd9791fb41c588044c695d2805804808cab6b70e67c9364df504a924da85c6aa5be54735000024d76a4dca6, 0x682cb716201c1c4799134dd0c2900e9e8cfa04413654caba833e5efd42feafb24d0557673e00056616eecea1000c442d85b000606fba23b1f642b365e47ed0716201131a540480869b6472a655b5b873502c2d51a8674a5a, 0x4548c6556a900199ac7d90acd97b48b1db2377d2b23f6838b100898d2b7dd96e29c1d631ae5adc39a1b3e0b2207aa33e000d2802596b5436130e7a69d09ea76e3ea800177f332f6b1f642b365ed22c76c8a56c536b70e23f, 0xc2976a54e7c000cb5aa1b097f3b30a6aa00185021e1400197881ddfcccbd804d90c5363f542abcd136b54cbfbb5aa40006601202965008584aacc0df7bbf63f2f354c5995711daab2364314c80446899a2e26c99951673b8, 0x805aa400694b1f642b365e65b631a09b0d53aab0a5da953a8000181bee88f3358fb2159b2f69163b646efa5647ed0716201131a574a009c536b70e32dc1c4799134dd0c2900e9e8cfa046c60266b86c33e2abd402cb54eaa, 0x69b95251699295972c665a651a546eb4363b9f111a56cfe40f55ea8d56002efe665ed63ec8566cbda458ed914ada500b5f7012022d6e1c23cd0716655d0d4ed55ac2d402cb066a994d75eeebb43ee199e66ab00026b08e03, 0x62b64314ea6d4a370d6dadd4a0034a01601363ec8566cbcd5316655c476935638fbafa884f6a3898db740aab18f26f568000e4db5b6800b1e19846cf4d5800333181bef77ec7d90acd979aa623b53692d532db23a4714983, 0xc1c95481daa402cf58aead26e1125e445b37ab40058fb2159b2f354b558a71632dc1c805a2b3d62a40ec8e23d23aaf4bddfcccbd8c0809ad75a9a6e5448029c6e67d6256b4a89cc8bdab49e05dd4ba980058f6a98b32ae23, 0xcbcd531662965b8392a903b548059eb15d2805b335df01388eb5d6acaba47566ad3999f472eae71edb44f6ac00163ec8566cbcd5316655c476909b8449cd4ed55bf29cba06ed49bd5c002c7d90acc606fbe5e6a98b314b2d, 0xcbcd531662965b83900e66bbf88ed4daab2207502343d4da2143b27d4c002c7d90acd979aa5aac598a596e0e402cf4c0df74aac56efe665ec02711d6bad595748903d4dab22f4da399a7f3eeae1cba980058fb21598c0df7, 0x676042d6b1d3988122f6a5020002c7d90acc3700801000163ec8566cbcd531662965b83900daad22c574920468788ed4d9103ad14c0df74ab99aefe55b49a9ad68dc1ec43061b4c624c9ca8a87207a6f4fe9b00163ec8566, 0x40288dae6a0d50aae2f0003037dec7d90acd979aa62cb54cb748e2962b83900a5567ba4902343d37a5808698020002c7d90acd979aa5aac538b196e0e402d1711da9b23a019eb15207a4755e97bbf9997b181013a589e05d, 0x5eda5005009010d5311e2cb555aeb5655b5369196d91d238a72e58ccb5a562f345cfd89808e54294ca3542ab584b2b346a0d5536b40dda0ccb3b54caa7708c481800b1f642b365ecb9a5596d8c206606fb8096a98b314a3f, 0xcf88600f992cff8033ee0cae55cee00e0d3100819a18000c4019833000e05c50e0d300003931161edd9fd87dcd0003335dfd10a1d93c5e000042c7d90acd979aa623b558a62f10368ad371310300163ec8566cbc40eefe66, 0xb1f2a68eea1b874734c000b1f640c1b4dd33a52b3691cbd76aeda187f68600058fb2159aeeea7bb976eed5dfcccbdb4a181cbcd5311e2cb555aeb55a9b48cb6c8e91c52c55fd58ccb57cb3434367d7611f94a1ba855a6b22, 0x686805ae21816440c0058fb2159b2f35465a6c2efe665eda50c0df70118b32ae23b496aac8e91c53a20c1b4dca928b4ce5ccb5a546eb43d539f111e7fc18861d8e98be5472fb5c30552c5fd2a5bdf26d0c000bbf9997b694, 0xc76606fbe87d1204305a3f6a6cb1b19e4b41986d25a9cbe5246ee20642c9cc7a8668640c0058fb2159b2f354c4769348810cb840db031d1ba04000590c5363eb365e6a988ed2010cb599afbddfb538b2d559103a95881c5e, 0x4b4fe088800206db00b181a1eef9b6911d13a7749c4c222002a859ec5903081b6cd2941a61838d1200187838070002cf55002182da9b633c98a730b262939f00059eaa004305b637f4002efe665ec8600055081967b16341, 0xb496a72ee5fcb6080548ddcf98818d32164f6b4a8daf31e7a1a1b193583959a256223a074c36dd13a4c274f32220018884e09c002878b813da574c0002078edb60163032120c13cd2a00081b6ca1e020888b82e43ea61a49, 0xc8252481b6c43005a87e9dd273cd4d84e73eeb09be9b9cce7c00593c536419658d3c96aca890d088c9998124d36002c5072b0ee7dcf800aa1641a99e4659032cf62c68240f1db6c430058c0e66bef77f05bfa47eaf6d0661, 0xd2999afbd0fbbf64196111b7465b19e35b41890c99906c6ce597abe4b0e7e834c3d129a4fc3b9222000488725b8ee5dc800b215431d911b75681b1ddfbef678cb6336598d4c832f4b199a0662c68264d9cabeb38d4cf2326, 0xcbb914605a5b38d4d98c0c6820431dda069c9a59162e35ecbf335f7bbe9592c362d1200314d9db745e5cfdb673e00314b4269c30014240b4acad9101c73e002aed83038070001933258c134800aa1032cf62c68240f1db6c, 0x6838a5a9810662d3934b22b3b914605a5c5c6bd97b9f6d16b460b121c999a8780a01177d24a5a3f09881c6954496d8a5339b18784b91001f4ff34f800b4ae21bc1e13c2000488725b8e21c4000b3c44718e29b3ac4ea862c, 0xd2840cc0df7c115431643cc7768206341c52d4c08313662d3934b22b3b914605a5c5c6bd97b9f6d16b460b1243199aefe984496d89b36264095882cda20a0000b59e2238c72ed9cd2840cc0df7c115431643c6278eed040c, 0xb3c44718e5db39a5081981bef822a862c878c4f1dda0818d0714b53020cc5a7269645677228c0b4b8b8d7b2f73eda2d68c16243933350fbbedb4871e16f0ce75114ad2b6d9121050014688710e001a7c0b59e2238c72ed9c, 0xc5c6bd97b9f6d16b460b121c943f4e8b8673631eb9eccdadb33701683c4ddccc69538e640050fcce0214580a52b75d15231926784006893037decf111c639770459cc5354316103431a500b43cd3e4166d08d20a00082816, 0xb03646c9b406d565597626c3a6bda35470014628cd45a8eb5aa2800a95526e054900170ee0548d30001b60169430789bc690015420659ec58d074490320ba4c88e31627976ce63bb418a5a9810662d3934b22b3b914605a5, 0xb3ecbb50000b2767ac0d91681587481acb38cd99c63e3d0ccf52800b2767ac0d9168164ad0b5465b94ad6626d40002c9d9ed3151aa4d4558cb2321690d3e002c0d916cd6aadd5a4aca8fd00e90a8edaadae90001541aa5ad, 0xb22da9b132e58fa96c935465a6c34f800a93a62a325eb3d51711098b496a5632c8d4ed4ed5b54c9e3798b6a7001a62a35d3a91516c7d916c097f53800d3151ae9d48a8ba7f502c7acd89f53000b2767ac0d916d5a83486a5, 0xb3617ee1605a3ba3f0a13ad580018885f0be000f9de533504755800bca66a0bea9001642c7983d32d375380061c18430800b1ed5311da4b20d818ee921ba08749000b1003006000b3da62a35d3a91526a2a5ed4f606c9e9f, 0x71b76a2d8005d36fedf800d31ac0935dad5ae362e82ab7b7cf580000100322d4584a3ac000322bb97aef6434d5ae362e87cbe76f757800be7836f98003dd072e7129bbfab400698a8d74ea48083e7794cd6a9d570e1c709d, 0xd3fa62a35d3a91526a280c58e50314e276a6d85aa655d239632e021295a0349061d4e3719132867607549dad3ae6b59f811624547566afd606a08cc3db8b48e2ddbdbe74722edf205eec3560006200bc17800b7f16c9302a, 0xacd979aa62ccab456f3a1f4537b758d9b8cc73c2feb200161e3346600104e085fed62002e55d2b9373d706b0000a14cd0b0b1f642b3354c5995543e0c76a73d0fd9b82651cafc7f4f831f57800d4d88add59e130806d4da4, 0x7adad5c800fbd97c6246b60016f60e38d2b81e20b00f3f890af14d001e002ff15f839ad4005ecbe31235a0004a8946634c1561acc005cfb1ed32c8566cbcd5316655d6527dda85fb7dac80058793f27c006b0b9e042c7d90, 0xb897b6cdd226ef7156d21d55217eadeb450585e43ab001e002e4dbdb9eb7974a853342c2c7d90accd5316655b22ed4245beb8817e915c55b4aa6ada82d677775a41001f66c07800bbbad2086b57ac03f5b36e14403c005dd, 0xbe3ad2412b6d6c0030bc1656051243eb200163ec8566cbc04010e91d24261026a76a988ed4d91c58076d20c364e43189151c528074033b35babedea853342c06e34cb54d172adcfd60ba53f24dd6431c07d15bce87d14eb1, 0x3e71335c000a2b79e6aa7ebc17666a80043f456f3a85d63ae2ec82a0f9adb5bd22ab3572e1dc05b29aaa14d54eb354002e949badb5bd22ab3572e1dc05b29aaa14d54ebae0005c55b556f5b80043f456f3a85334a090deb2, 0x6516aec9e29b205259664835d679b3da2c5a002d4dba3c9789493289950a48f1252a211316e2cb478bb168002e42785c66925b9ad730162c83eb5d6bb001aeae85de781ae8006b8d72f02420b0d740028ade5899ae4005ce, 0xb40d5148b5568582f16800d3151aa4d45d78a4549ebdd7a0035ed50b0364e35591b42d9b5e800b3988b365a2c58d535e800d796063535bb3faf000622b458cb16368b40d52c836368582f5e000b496a47f8b7b5b8b593979, 0xbb684ca38d9cd62e1ef9abd7e030b525152b06c5098b7b7b00001d638eac15d2c58dbafc0066b5cd130cd4c397f99f5f000d3151ae9d48a935155d5decde8012a486be0a161862dd7a7905b5e29950a422409b458cb16358, 0x86785ef118b996f80c648dc487b1a0354b1fb00003bd838248490005cd9ad5d6b9d7051c6cab0cd376909ddbbb975f5f254d81210586c10185935fbc07be3eb5f00050a5a928a82836284c5bdbd82001582babb5af92a5dc, 0x26647d9a6c10015b28d1522a4000f26c0101b00001e4b3974ed5323d817af22a9187d7161eec16a964ac7b5368190b1262793ca9155507d80002b62a4548002cf5506a764318b1366237ddebe121db04005181be37c001e4, 0xb8b0f6c9ec2d1c3fc4dc9bb2d6d82be240ae00187b0e622c42c50912f2c8ac98560af59daa3416d00f0381496becc59f1ae614ce595134c6665102b0b6b630c2b800b5b8708ee29b20525961ae6ced46d101dd83b0800585, 0xcab8c6b334a62796d03800ad881cb4000b0a5a049000a92030b566925b9ad73016d758b75c6b9908a14582823351312a251cdeac06cebe83e15edd5a413a15c0041f125a62a35d3a91526a280cb39b035ee23646c9a1f152, 0xc9f19607d8d28000196b16c5037a07800614ca9a032a00036712db86a6d9990d50b027aed53549961baea4e181e41995000b1f6432ad66c64c28005ba45c5a1909e440ed4da0550b03890f5e4b99766b39c4640e002c7d90, 0x2584aaa2a070016149592b000b9b3592dcddaef4c546a922e04f1720184002b892bf7516d4965a28bf9d0dccba75217e969b499a40b6b9908a145819a77b1312a66f561afa0e20794c5009fb0a6556aec9e29c64cb15259e]
private def sub_c_0_2 : List Nat := [0x597366b25a3f0a00fc001ae2ef140001aeea4e98a8c2e04f1720184002b892b49516d4965a28bfae60fcbf79a496e6b5cc058a02baba19bddebb2400952433f8be0a1495a078538db1965b626c73188adb20d4c7e000, 0xa2c594b75a4208406d492f25cc6a07800b0a4b8970001f962e8b1652dd690825adb536eaa71431aa50b2c2fdb5764f1932cb3d93cf440f654001a9b66aa1606d5354b2b89cf40d4628bf40058528450800516a9d53d83165, 0xb5b6e85054e60d6acf259364ec85935a2638cb05d951b5ed04f40a963229c72cb35759bd0056790d2ddb7053966001888530a6000058fd0137fc763b24a8975fc5670005035cc849662c023a7c9660018884708e0007e58b, 0xa9cc1805b13c6364259b536815423502d8121625b8bac4d93d5d6b993d210630b0334dde26477ba32cc0066f7648012a25d90d7c142a8f99993c00550b03646c75986a8cb6d759796e002c5965b4840589e31b219ba8b104, 0x3d9689a0ec300168d969e9b24d2f61800a307a4f4800a345ecbd8009972372ab536807af60000997156cd58f6a8cb4cc6bb0006f35feba000b155821345b29b5c000abf62516a2d000c402684d00162cb2da42036e850516, 0x89b0232ec3b556af6239071c12362d8fb201b6b34e0d80002b0b5368164ae8cb48ef89b62800caad4da01ebd88000220d9b3cd5270d920dce41b71e9126319a56c300167acdc8dd81956d5d93d87b000032cb185ef61d9e, 0x108210005c55b59da8e533be574e91ec60001c9d5bab00160ce19c3001616aed8203c0780058fb2052996d666c0cfb07204d86002c400d01a002d25ba141b005d8ba64fb00006b9b3c5033764f908a14cd44c4a9ae35d6bb, 0x281279da137717708244778223cb029c738766739df5757b18426c7d90ec90025d970ac162ce9d8e000f235389f155582c5d9147e7e5bcbc1b200002b0f93a6de679a37b20002544a313d580d97c035a39c4a057b1c0030f, 0x4f812302ec977bb28000fcb17458b296eb48412d49262aafc764800b0efc5f8800d72502d244c33471c79605d90ec89345577b66c7cc2cd90002d23d57e166c7cc2cd900016e42c8580035cd9eb55586c94b43c8d4eb3581, 0x2036e85000db55b0eb0b5368164ac081e65ac7854cb4d8e7aedc3242a36bd8c094d90953655ff1f23e365bf6d611decc9c88aa720005877ecfd8005a41603e6166cb00103c0b32a1f945ac59652dd6a6d2104b5a45f5c940, 0xb3967d93323c3e6bad68c26403786eb1666c64c4e34b66c002d5b54b1ecb2d11e4c50d8cf459fb496a593e2b7ec0007e58ba2c594b75a42096b6d48bba9c5bd939e465047826a9a02c02d8330522ecaa07cb3d81ae6cf140, 0x9c1b1400592b1e1bab0ce1b55920000161f962cb296ea9d45ad496fb48412d691765503e59d9e176c9cf229a650721aa359c3e4d4e4000a9d4598354fb1763ed1353b3ccdb0f800b56791aa35ab2563ed132c198a65fb648, 0x2ca5baa7516b525bed2104b5a45d9540f967678a066eb7428182b06017ae4e464f909ae35d2853351312a6bb089b16d59e46a8c85ad6483d4e40e4000ad87a8f50000891324259ecddb11c838ec90d52d5048d8b64036d66, 0x3d9b28005a2a9d4598354fb16d61a9daa533641a0e3cc49b20002ba2819b9836c789f1e50003b721b1c00581ba0ae8c61ab37871e50c13ce76653e3e1b763aededca5bcb02e7ec700163f0fd95b023798f6c50000587e58b, 0x680cb6e8140203b1cf4db86496bd8c0944f96eedeadeb9eb02e50ebd92ef4808003d3542c0d933d7645a01e900153a8b306a9f62f6559e3d2cd9a9d8fb21645aa1eab54d35a2e243d2002a751660d53ec5da2d916ad9b341, 0x68153a8b306a9f62ca89376cd6a94cb5a6d4a69acb254064d59f3282967a8000fcb16594b75a4b755380b00b14145ad4904b5a45d9540f390aeb2796f176c9c5d4b3b3c7914d32823db15aa6c36a76058f0a903cd46b336a, 0xbf8849f2c1d5ba3f0b2bedcd6404000161f945805d8ba9c594b75bab496a4501042df6b48bb2a81f2cecf1c857593c5db273c82e94d32823db15aa6c36a6d02c0b1e152404a88443d4c9273db84012847e000b27542c0d91, 0xa2c8109a343534a7193b2a000c4441883001712f8decb7af95f0d762b15ea8e9b2ba6f9236d465067200056c3646c8005852b05600058fb2159b2f32db5e54748e926a988f165aaad75ab2ada9bb7772ee9294b0e3ae95ca, 0xd240741090c62454714898409a9ed20c364e8074033b35babedecd516066807901d6aa1596daf6516aab5d6a4a84a52c6ad71d74ae55f10917f00385f93631ce40ec1d6db9df083cd345aa732ad345c2701700016a6dd58b, 0xb7a03e6a9012e0721c73b12c41f28e40fb8858007800b0a580b0000b7b4728fdc0aed5ea07800b7b63ec8566c5995711da9091710e45bea397643e1c80005882fc1c24dad0e4000b1f642b365e6a98b32a810c476a6c8e91, 0x3900034c546ba60204ba288072cc00417bbc58a4f9c80016e34c008be65826b170001456e702f71c5800058fb2159b2f021d4ed5311da9c5364716098403a019de91d24076d20c364e6b4863122a2ca102010caa2c0cd6af, 0x5534b628006a7642dc698a8d74ea45490115162ddbdbe65822e99ad5735af12936d316c005a4b742a713315022c48a8b53b229019f5b8b53a62a35d3a915240454530c75ed680f1863fd943273445c2dedbfa387228acb3, 0xd4d88add59e130806d4da4d3fa62a35d3a91526a2db8480d259f5925464fdaa32d6c0d32d5994c4c2a5a9b15b2164408b3b03ac48a89c88b7772f5decd5ae36086c7bc4a4db49c8001a60046c5b7b7ccb845d335b1c005bf, 0x8c8002a2e98a8d74ea4292409890046c924d7c64e15aa3948a695c54fd48ede843c1a581d8cb3d92002c3c9c93800102624d3002356cd6967072ef16293fb2400698011772f5dec861ab6081f3bbd35acdc662c4da4006ac, 0xd4d88add59e130806d4da4d3fa62a35d3a91526a280b39193312626152c5596316d25a9ec7d90b23960ca354c52ced9f81d5464fd491adb5a03c618ff182ca1891516d3b26ed213bb775f47bffc3c6c90d4643900016e464, 0xc64ca6d5581b2c6584e591acab20002a35498cad3e50001a62a3549a8b67b53622b74721632c8ca16aab0b3db1f642c8a3f69b950e4000d4d88add59e130804e43696a6d2ed5d926a87200058fb20d5314daa68ada4006ac, 0xa8d527192c6ba7522a2b53658d8f14e0b58ed3f1a993320ce753000390b234fac8001a7ed5e23c59692d4d81946162d4636b2389b1c5acd3e001aa592b1f68994da6b26162d4636c438df4f800391a62a3549a8ab1964350, 0xb1a33c30e5001802f656cc8c57415b6cd7c217ef7172805055f125124c766256ce001742ef372d9a0036558dbdf7c6fac15bc016eded1c36fb30005ebbd9057650003e7aa756000b015800981300072164550b458b1a0e98, 0xba118b67800b0561aafd833da5f5ea9ed0000234c546390b22a863227f52753590c536756365e684a46a2dd3a90d3ad162c6838c598a69644c4c605a5b75673171af67252adb22fd58cbed68dc640985b4013c60481890e4, 0x6458b9b4342181694d7dad026cbd4893fba752328008a8b8c19cd8d240529895b61c80a117eacd9d76cf6ecfda5b380002dda368b165916827b369000da0d4ed1dab3d8c8f688003d76a36800001002d09ddbbb975df0e1e, 0xba7523280082d07b3566d2d95b4df0dd012e2c222c17b9db4c006cabdd7be0ac4424db4c005dabb7770f6c448a22ad5825488f2f8d5ed200072353590c62c4d64629b3b5431665eb75672d1341d3151aa4e3258cd3998a69, 0xd590e5179d03a36d9db136062d8a6b25fda800187831062000488725b8ed9db000391a9ac8631626b22a865eb7567314d9dc59689a0e98a8d527192c669ccc534b22c5cda1a10c0b4a6bed681365ee7d890e4d9d6314893f, 0x73ec48726ceb1833ee9d48ca0020063e1ba025c580f193705ef895c787b54006d3d9c72353590c62b2314d9dd3151aa4d50c64b1b2f342626302d2e2cb75672d134169ccc534b22c5c6bd97a9127f74ea4008a8a7cef299a, 0x19b2b6adeebdf0564ec6224c5655b6cddac17528c59d9a00260c4a351b58005852b256400698a8c72164550c644fea4ea6b218a6ceac6cbcd0948ecada78c589dbab398b2d134169ccc534b22c5cda0605a535f6b409b2f, 0xd9a8bedb1366c497d9014ada7b3ac65ad5224ff285eebdf2764e15b1db0d68e4d2385b56313a50be56c0030f059b54006d3591540e46a6b218c598eceb19a62a363262633ea4e29b3ab1b2f3425236e89f861ba752328008, 0x295b4edd59cc5cda2d29afb5a04d97b9f6243936758cba752328008beaf86e80978c527c2d8f5a39270001c8d4d64318ac8c536774c546a93543192c6cbcd09898c0b4b8b2dd59cb44d05a73314d2c8b171af65f74ea4545, 0xb4b8b2dd59cb44d05a73314d2c8b171af65e33d4893f0c374ea4545d9a8bedb1366c497cadc9cbd77b21ab70383b56690cf000b2353590c536774c546a92722a863258d979a1631626302db13664168b1634169ccc534b22, 0xa8d74ea454939194164550c6568b162c6683a9ac865ec538c5b45ba69cd0aceb13663670605a54d2c8b171afb5acbc09eceb18e7d890e4da7b53678cf19e003671c8d4d64318ac8c536774c546a93543192c6cbcd09898c0, 0xb3d8ec81c0cc58d0488e296d18c6ceb5362797598810b3968322b4e1809a6d2b22c5c6bed6b2f182e7d890e4d124154aa8bd3a2e333e93cdd9b4f0b992956d81432bb1af5cf64695604fe7ecfb42c414000cf58a4fc00698, 0xb4d88ed0e42c8b67f52b54c4eb218f8db732002d6e1caa19088fb2e59000314e276a759963000b200846e216001655aa32db587200050fcce0214580a52a9252d2629a056c00105b1e041aa5bac464440036ca1e02804550, 0xcdadb3371e1430058c0df7bbf606c9b9963cc51a036a1863d8621926b2d5310a0326b9dca4b46c102a3123cc11909e13800b38786878b8d3adb00b666bbf09e0f2f008945040a6784e0018308c77023000593b03542d25a5, 0x390b18f42be293936c0d93667b05a036ac3b09c4515183db11ebc4686a8580032b62831a1a800b744174fb6c3037ddaa5aa360cb92aa01d50d0e2f4270004150b427818d4daa5ab42c00082a1658c36ce469fa1fa745c15b, 0x6a96aab0cb72b743c5c36cd2805a7a04f6da4dc224e6d12002cbd8e63194000427b74e66a80dd14ccfb450c3c8f27000550b4190a1380020a447269c842d6390b00042d6b70e105d3f43f4e8b82b79b5b666e3c205b335df, 0x6cd682d20da626660d598c6807ac22413d4c002dd5a4d039bad4ddfbee6040b68cbf8efdc70bf1e9b1217bd7b370bc002dc85f0bc00354b55925945a9b48d4db556126a369b00ddb5ac748f0e6631a4c00105223936c7598, 0xf88e3be389e36766800b26ca2d4da46d44d7233601bb6b48f354b55587375bad030bca00b0bfe953028f27befd0e3ec4d4ce39bc5f5ba37f23b8758df47c2cc2f000c443a875001542c0d91b1d66196d976a96b2c9daa, 0x25b45ac59652dc4bad4e3625fb50005a4b26daad4b2826b919b00ddb5b0bf66ddf30205b463be85e003371404a8efb66ed47befd3536cd0003647644f77bb4f34ed400002c049bc38e75b676d300002c048ecbfe3f5f26ce, 0x651b6400016ba0ae87e3f24a913dfa6d3db40000b5d05743f2234e7b1c9518c3f2129b6400593aa1606c8b40a9d459a3a9a68cd6501b47000544f54a1b71891926d8000ef80b669da8669dee05dae0000b0fc12f456f2bdd, 0xa2db6d93b286d4a689ab516b23758e8de1522ba5c4130a9b7000165b176054cd61b24d52b30c418cc7b6d800a9d45ac59652dd6a4b7d93681604f482db71891a3b24b555aeb0d6ab24cb6b35afdb3b686309463cc6062121, 0x3f00b2b01b2b175d3df7649512ece9db2002a7516b16594b75a92dec1805d936803f336e6e02caeae864fdb1b65c86dcdb5a99f11c77c713eb3ea60019bb5358e89f1e41dea600164da06d8721286d4dbab1659582d4e, 0x4a9132731c77000ee3cd8e242f5d946dbdb80000b6a6d7353a8b58b2ca5bad496f01764da00fccda5033764fdb1b71c838edbade2cdc13822a176c000b74c142604dac2c9d90d92538901a1a3f9712d0426dd000c382604c, 0x2dd692d4ea625e4bb1b6a600164da00fc02d45805d8ba9c594b75a92dfa9b6ce4fdb07a416db8c48c85a3b2409b6aab5d61ad564996dafdb913e73ed37e82536db1865048753000017b66c59652dd45aa7306b263f00b567, 0x2162a7370b0bfe71f6db6e77ef7ecd83ad97045f7cf4b705b59203a00071effbe3db6002263bedae05b5319adb130f6b800aa1606c8d936cd53a8b306a9f62db55a0b756a5942354645e5a1b27535b6000581b2345ac5965, 0x744f74b2baba1b35df3dd7e5b50cd1c7d8913e08d9b7c63b2b3bbdcd20e8005a9b26ca09ada46d5919b00dd63b6b5aa5aad265e593b4094760617c4c3efb5c1d5dfccc05b4a1cc6db3d18a04f16330c1d000b7569340c4c, 0xccac90d6a3f686fbc00105223936c759865a859ccb54b555846d65084f6a6b3149b2f2dedd67b2b743c5c69db26d02c0b6c3037dd8a0e514fa252ab343606501d3242a25b4004a3b276a6d23286d44d7233606a9a4ed5561, 0x6a96ab4659bb742e336e6e3c364da0581d2805a1783a83ce6cd8624b7023732cb4b650bc00105222d52d5561a1fa745c15bcda78733e4db26d00a8937088fbedc61e8f92eeed42f000415aa5aa2239364e5ad84f6eac9b40, 0x2c607335f7bbf63a5bd98d18d5196daaac236b2816d3991de265fc85e80d1331d72a04846cb4024002c055f024048001052239365b981a1fa74ada16cf6db33349cb5b77cb69cc8997f10c58e8ef09ed4d98acc52596d97, 0x129892dc3216485b6d69e8216c5ad7978630314858002163218c32db5e42c005bab276045316d63c321aa68a188da8b68001823199f566c4e374b680020a44726a169396b613da9b759ecad9e1a1fa76c9b40732db10c694, 0x89fa7744800b1f64a17e42d3fa82b2800b74e66c9d50d215942c23f85e000091052239350b4272b743c5c69d73364c16ec4216f5cb6800b030d6c9b40b716ead490b23a5e6d6b2814c5b461b3e67e52485800b030d6c9b40, 0x64789366a199f90c6f8963000d52c7b406a6e6710e47b2576a67ecbc6cd672325518751d646cd001476e1ddc4277689a929871854899662551260f5f12a30cb65800010a3c04df09989752d689d12000d5df097eac155cc3, 0xb27645b3193679681944b7bb17d6f5624b4fb374419a161b5d09dd9db893decedd000ec6ece0cba36fb6e000bea3194299a8fea51586d70016a02c624b4f606a85ea18d1f7668006220d01a0006a963da0353733886ce163, 0x326cf2d032831ad0ecba4ebd1337710003036a101858c488a688897b95765fca4fdc2002ed24ebb3b800068843fb5f6f800bcf796ecbd949fb78005506a96b9969e7b036aad4563406160c6b438d502460dad35acd2db135, 0xb03645b35926a96b996ee171779370800b5164ea8581b22d9ac9563406d52d705865a635a1993b6c4d55e1e7679682dd568abcc6f125a7dc3b89c15ea18d1f770800b27542c0d916cd64ab1da84076d89ab54b5ccb4f3858, 0x65a79cc6b433276d89aabcb5a6b59a6e1b4ccf2d05ba1535a2af31bbe3802d3bf97f75c90cd7371b86068137dc7b91f86e10017c6f7d81aa17a8704bc7f0dc0916e40017c6f7bf86e048b71800b803405b5031a0002a8593, 0xb03646d35a7b26d9ac935465b58ed75973ce634c9a03ad0d0d9e5b6abd6809ab1bb74af3706e1d03b36fab82bb97af71488ae55cf0c0d0bc4dc266207578002d4058c496f6fb593aa1606c8b66b2558d01ee0b797bdaa5ae, 0x4072dea8354b5ccb4f3dd8b036a8c6b438d502460dad35acd36ed93b22d98c9b3cb416ead95a6d03b7aefdf7be8bd914da7beb7aadb135651b7c54de849f849ecdf15787dd74c31c24002f8defb7b7dade600b5016312550, 0x335b7c005b2dbdb74005506a96b9969e7b036aad4563406160c6b438d502460dad35acd2c8da6b26d98c9b3cb416e854cb7bb18936edb2d03b7afbe12bb3b7eed6e1c240004ca297f7b84006244357676f800b5016312563, 0x6516986d18d6872de355a757afe6de2b1977b87715225d373d604a4540bcae63af5ba8482a497942a754e54d77019550000b0f29252000be170ee0243a9133147ee2001542e2ada48f56e782b6dc2002ec5d9bd093e443d9, 0x3357c1501ca99b31ee95bc563b87712dd42548a4bae9176a72e7c047700dc26d39a70bd9500006220dc1b800b5016312593aa1606c8b54b54d9996993b5c79d9e69657484e3fdf0ba1774e399ab416e90d5daac680edb135, 0x40eb1000550b8770121d489deffd41c97001606d4058c491aab1d506a96aad732d3ce80e5bdd8b27645b3193679682dd40931ad0c60dad35acd309696ba1b755d5a61536d89ab281b569efa8c6bd5b7eed2134357763fbfb, 0xba36fa8ddcfba77ed2c3c58603805bd36562002c9d50b03645aa5aa6cda595d2138fea16ed5deb6c4d6d0328b75b864bd22589b8f71800b9eed574dbbb7bb8c002138ff7c2ed135b2695d2c537ba484a50c8b588a3a1c4c0, 0xb5c79cc6993406d999e5d868768060dbab5a6b59a612d2d7436eaa0562a80002b1763766dddd1b7cac400593aa1606c8b54b54d9b4b254ba0aeaef5a0b742a6db13565031909a1a8ff7c0d5a8588f04771df1562dbedd85d, 0x8fea16e85bbba2ac6df5c478573ef8ac4dc6002d4058c49542c0d91b4cec7095d1dba002d3dbbb7d6f6d4593b68ac501dc4bb34703e612000c3c302b1001542c0cb7beb7aa35409b5016312591b4d69ec9b5465b6c2b1daa, 0xb6d64994b66b54271a494bb743798b5af96e163125a7dba869622c400084eed5b627a4d6c994b6516eaa8581b23649b35aa5757412a47fbe06ad42c47dc6ed5b7a5857d7c6e92c442570ee02439174da69a8e5880015d213, 0x16a2a8581b2369ac9aa0b6880ec936696f7d6f546a812163125a7d9bb7109ed7bee605436d70016a2a8581b2369ac9aa0b6880ed3c0996f7d4635ea8d416312674589b376bedc426b1000550b03646d3593b699d2d4203, 0xb5080edb135b24ca5b35aa138d24a5b28b7569e048dbb5a3798b5af3cf2defa8c6bd51a82c624588cd011ed727bb7509e7b5757423fa85dc6b015f5d242528645ad01aab3d4cd16770b9826bcda70ac6f22c400161e466e3, 0x8f91fef86e4000a52eeab4bb3b5c005a8aa1606c8da6b26a82da203b6d649b35aa6532de04858b4e3784e31669279ed78db2976b6dd2c4d027ba8ab34bbf7df3d9294537d0e6294be2ad5e12c4001542c0d91b4d64d505b4, 0xa7013773000763766442b15c09ee8b48e4707e26dee600161e4748e0015418b5afb6c4d6fa8e574b775ecdbb5637649324eb88f0a0e1bda4f74efdd3578838372800b6c52edd0dbb5b7d4636813937776bdd9cf6ad15d21f, 0x812d9ad509c69236ed6df5bd51ab12023dc9b9b6699b74bb5f428b030208c0019a336604cd800b6c4d6c9d92aa1606c8b66b54271a494b6516e98b1e7bb04f73ddd0dca66b71ac057d74b735da434849fdc8b5637914cbb4, 0x916ed2b884d434002a8593b51606c885854169ada59265280edb63796e3798b1e7bb0b11b35aa138d26fac09c4969f6699b74bb5f428b0303b9000550b276a2c0d910b0a82d35b4b24ca501db6c6f2dc6f3163cf761625a7, 0x91a8856800054164994d50b03646d3593b50162da203b6d8dc6f3163ce08d9a4b7bb0b109ab66b54271a494b6516eab455ebeb7aa35409c4969f7213dcf7b9ae86dfdcb7690d19a7f6ac560de476b749fcabe4256f2fcadd, 0xbeb7a8630e554164ada36665280ed55b626b8dc6f09c62cd24f3daf1b652eec5adb74ca16202366886b40ede01377efb981cf68a6fa286daebd8fbad0ccf3e2f8ab578408c00229c493e69daab5ccf35e64f85a08def85cc, 0x62d7156d5c83963a9523e28da754ea800a6550ae99cb00080ef2ddfbee606fa1cb2fe868cda876865fc005d8434868005dfbef7d17b5efbdd76ec0a03bb37f477674b5acd0e621a0012de04da80b1892a8581b2369ad3d93, 0x6cd7156d07f43b6aaadb93138510a7cad540002313a5d0b831b353d26f45738c4824c868005dbc4880eecdd81dd6b6f7c6218ce96a8581b2364cc0897a2b1209324e49f9c59a32e26e7a1b346fb548a306b54b7b7106f522, 0xbb03bad69d57167c90d5f7541454bf8008c4e9501dd9aa1606c8d935ea869505153e59d0045f49f8cd1749e8b79802b9573b80a927dc7533e7c8005d8407766a8581b2364e5fdfd24c93927e0dce2cbaded78b884debb522, 0x18d84238be23a8750005bb5494d50d000a309d0f9000a31466c3d6d61cc3d6e072123436881e736d5bab7adeae34e8ee305116eb445800a2972d72556aaf7354f4b93aa002f7e242ff188633a5bb680eecdeeaa1606c8d93, 0x8d52df1b4a304764d01db6c7079cbfddbc49766ec0eeb5b7bef71936786349ad926ccd24a5e7b65025d5d5e543ee96ddab1c256f6e22e9a457156d21dab6ada411d55c0b7ae65d2b1772177ac02e52e4459f2a4f1f2e9a1a, 0xb276db1c1e7bb03bad6def326cf0c6c6a81369cbf9d46a96a9b3343d2c6b68aababca87d9a3a549f6ee28dbdb7cba5145c4a457156d21d48f56d5b1d58945fc001a823321ef848282d7c4ea800b4f6a2a8581b236982c409, 0xb2369b1b203b6d8e0c6d68abc79cc9b3c813892d3dbbd2c176dedbeba0ba6e8dc2b89722912de1d57156d514b9345ae5ae45e3732ab557b9b54d80c04a987e01bbb83a8002a8581b2369811ddbb50163126364077665bca3, 0x94f6f6df24e49f5dae1334af57115246d9fe688ea000b5016312023bb65fdd8d50b03646d36364077665bca3b276db1c1e7bb03bad6def31a4d6353666876e4d6b2866893cea605db9a222419a1dc00251858aa164ed4581, 0x1dd6a9aa592692752ddedd5624f73ddbdb88ae974d22b8ab6aadab64e9b58fe482505222679f237b2b477000b8ab6aadbb224d05142a82905318ff274001542d5354b2576dd8dd9bdf7bac0d91b2726f02edc337a1706448, 0xbafa500b181bef772edd61b54d68f23406a6e671092926b0e2184172c770c1a5f1b754767dcfcd02a0ef938a1dd7f01a000947542c9da8b03646d3058c6c80edb6383ce64d9e18d96f1ab125a704776ef75efbb3760bfbb1, 0x216b40000cf506b10000cfc2aa800058fb258eeb0daaccd76b44ddf4acd68f23406a680edb00851f7c287dd7bb976d0c69402c08c16858d96864bfcfc3a80018785c2fe0000461125599aed689bbe95947df0b1f6497b009, 0x302752fe592c777c0045dfbee05b4a28fa1f75d0c58fac36ab332566b4791a9b404076d89a963b744a5cc83435776d09cfb27ea81622c28710c347dc3bfc748c243982e54740c1e4f842d684f85a0002d2550b03666c8c68, 0xb2791dcce36c8c30d2ad4759058c005dad1202147df0a1f75eedd92b1f8eeb0daa431a500b181ccd7deefa56068d68f235368080dccdb626a4a4b1dba3a97f1685f1860a8089d03d1f70c4d51d9065ff40b6f068002ed689, 0xa1f75d09a1802c022efd8fb26d02b0daa733884ea432d977f945c1a5a0002c963b8195971ca18b2763cbfdf29f8750005dab2563f1dd61b55a241a3592c768da9b2cc45924d75a41876b41a000b2563f1dd61b54d64c0df7, 0x8ef6eb33e94bf8e29d413a11ba05e6b8a00143eebddc4268600b666bbebd6c7c0cb26d02c963bac36a9cce2103d605ad68bbf8e95685e008199efb5f88777a43aae4714000393b75c800187040080002c963b8195971c834, 0xb90b79575168d06e65c800b8ab6aadddcbd77b20a2829049d0ff4c176e002efd0fd3a56d0b67b6d999882911c9b272d69cc89909ed4b99b2604a328b8cda7840b66e2db0789bd61b54d5323129bee60725286cee5450c1e8, 0xb7b6f9592286924dc2edc85bcaba8b468372ab8000eebd97aeee4b7b5016312581aa0dbdbbdefbd51f2a6000b6d7789ee966924f4005dcbd8e36ec9bc7636eededbe5d370ae253da44aeaef5c55b556d5b3b7564d249b85d, 0x29ea0a56c3237aab8005a8c6c80e51858aa164ec0d91b4d6db1c18d3ce64d9e13db4f8925b8ee973772f638dbb26f2f5937d2c25d5d5e5a996ed5705db7b6fa3e228bd57216f516b966e6e63e28d0356ab8005606f0c6dbb, 0xb4f2e49ed576939ec4bde555cddea60c627a002a8593b03646abb66b54d5251da8b4c1631b203b6d8e0f3993678635a4e7b27b69f124b71dd2e6ee5ec71b766f5dafb76ab958e12b7b71174d22b8ab683fa1dab6e4f0bab6, 0xbcb77efbdf45ed7bef75db8136a02c624aa1606c8da6b4f64eb10db407872d6dd9296732fedba6687b8f700096f026d3b77a98319570001122644c8001dd28ea8593b51606c8da60b18d901db6c7079cc9b3c31b2de04e24, 0x6690c8f71b94b0bd8deaaebfb0c5582b2557b830044fae496ab9bf81a0608003b24bb331fc69c55c002d46364076da51d50b27606c8da60b18e0f3993678635a494bb74d989e8eebd97725be24762265b7aae3dc66c4c800, 0x452bda1943137bb8174e00ae55cc683c040f7edfe99b0016a31b203b6d28ea8593b03646d3058c7079cc9b3c31ad24a5dbad0369e048dbb5ad9ad513dc483baee5d9bd86f2f5daf26b1aaf298239266c04009bbf7dcc0df4, 0xc70636b455e26b1aa04da7c1b0c7702e9b79801fcd72ae6341e03f840e724005a8c6c80edb4a3aa164ec0d91b4c1631c1e7326cf0c6b492976eb40b66b544f4775dcc497b1c6dd9bd75a2af5af26b1aa04da7bbf7dcc0df4, 0x678635a494bb75a044c93565169e048dbb5ad9ad513d1dd773125ec71b766f5daf337454e4dbdb7cba5591be4512fd9a432b8893cded2aa4ea46fdc343360009eda8c6c80c2c6241dd772ecdecbd728ea8593b03646d35b6, 0xb54d506f13d1dd773125ec71b766f5cb78d5026d399bbde7268a8092e46e5f15ea18d1f0c1000b5e80edb135b272fefea4e451836195c437b49ee9dfba6b0d1e50b6392002d46364076da51d50b27606c8da60b18e0f3993, 0xc6c80e51858aa164ec0d91b4d6db1c18d692d9b120eebb9766f65eb8d569cc160cd0b6f6df1815d2ac9145c4a457156d21dab785d4118200060ad46364076da51d50b27606c8da60b18e0f3993678635a494bb75a044cb66, 0xd025b40013db518d901858c483baee5d9bd86f2f5ca3aa164ec0d91b4d6db1c1e7326cf0c6daf96f1aa04da76ccd26d53541bc264c113ac19a16dedbe302acae10b094f26ee41bd18cb79e15161d83a8dcbe31320004cda8, 0xbef64ab0899b54a18ea43299e498c100002441488e4d42d272d6c27b536eb3dd0fd3a2e0ade6d6d99b8f0e6773364ec0e9402c607335f7bbe732264652db078a8937ac36a9aa64acef9194331e252e2ad389918cb41f113a, 0x6d99b8f091120b936c9b4002c7ac2241e33600082911c9a85a13da9b025b59594966604a4e5adcf656e87e67d3b64da036cbef77e51e360b0f50c6daf3ce4d59a3284b1130891826a9aa2d545e686608001052239374a181, 0xa1e022efa8bd3a2e3339e12b79bb36812acad80b6b54ca480ed5623c4d892db5613911a49aabd5604fd944fb512048005506c0cf90196d00056e878b8d3a41488e4db02db00916d30466debc4686a0480050fd3a2e0ade6d, 0x431a500b666a1e4a52c3342b673235665bf86098c650b5e66e32ea2373062313a5d037bef8be67857c8e480018c4dd3e38ed0266c000a7150c78c10006a96ad96e0e65d60745334b5a6b4ad80022241726d93680db0c0df7, 0xacad80b6b54ca480ed5623c4d892db5613904d55eb28513414e4cc33f00dd33bb8392002fbddf20a44726d93681594b6b54c46d8101db626aca144e52c4c7224e5adb02e66dd0a963ccb4ca5aaac2368c0abdc495980936c, 0xbef43eefe2647e721a18da8bd414ea4c32529619a15b3991ab32dfc30466d8c6508cb6bf511b9909189d2e81bdf7c5f33c2be47840011120b936c9b4040743cfc0374ceee0ea00002444482e4db26d01b62183037de87ddf, 0xb0606fe19bad75a9a0203024db10c694a1f27a3f681b65665bbcde1ca6e58c46274b6bef7df1782f0af91ee00072482911c9b59ac0b996a988ec9da926aca06231e1b76b5969b068080ca4dbab555840936c431a50c0e66, 0x68080ca4dbaac2049b6181ccd7de87ddf252962fe32e66866ce61eed45196cde509f2394538b24f8fbca89ee001998e4905223936b3581732d5311d93b524d5940c463c36ed6ddf65a6c2fba58668730f45aaac36e8949e1, 0xb524d5940c463c36ed6949024db10c5df8bc672829d433800311dbab5404882911c9b605b6666a1f77f511f8339131a19cc402cd10b00020ad5311daa223934f0858ad75a8e4d66b02e66c9da926aca06231e1b76b5969b0, 0x83699c001056a844726d9368080d96e23b524d5941b039359ac0b99188c786ddad3c2160f7216b756aab0b6c430058c0e66bef77cce34340288d9a49e3d07309bc4c8eee3c1b99c0007b8e4905223936b3581732d5311d93, 0xc16d8ed0661b496a72e94915243590b1977e24cbd8006d99b80b3406a76e31217baa159968399ca472196da929236b28324128545dfb8a0000b6c9ec4b38205680003037dec958fc950331dd65ac38e543034068000d591a, 0xb2d82cf4363c7a2540051912a25400590caa31eb331c2f6000bdd90caa042b3631714cc4bd58cc605e80056c2f45e8005bab380b716323c488331fd906bf8cdc50006d99b80b38ab26792d5e29658d51a0d8c2f7636cf633]
private def sub_c_0_3 : List Nat := [0x29b650f3b39b88ce6dce02fef818b35099d585f182d75c1a0952f40004ae3b6a96ab11d61b740404a800cdadb3374692f4f8e340c52f6256a82d073242c4a80018a5eda9b2cb578a5aa34118d67b120952f8c4f19b19, 0x9277b0c23da068001b650f014767371193166a10c69402c606fb808bbf9b533e70be02fd47bdf764974bd4c027ea820ca2a12b64ac7e4a8198eeb0d937336a943340c43330b19352530e2e197b873078a88950014690417b, 0xbb27bd74cab5a07bc00574aeab40005184e08200050f2e42e34a01630399afbddf2a21121e02396e236f4bab2f80024341a28e5ec005f051f3ecbd000a1e0204a8fa2e4db0051d9cdc464c59a87648012ee70be0a3c1a416, 0x163e0659368143c4a8b80117df25181b258eeb0a86acb8e5b600a3b20d337ab027e5e84f0162f66335d9eb45a84eefcc3b54e671096325280d0c5059085cb371193166a27e4fb82c67c935ec89290cbe42d71e8203a823, 0x987414b19290699bd5813f2f45ecc66bb3d67bef5be60885f011de00817e01a00002cdb0045f7c94606c963bb1f5854340cacb8e55813f2f45eeefcc3b26d02d5399c4258c94a18a0b2134a38f11b0f32459c7436e910be6, 0xa8350975997000c38340680007b265c5521c5f00059921a54591e2421ccb198d8fb3cd508700032e4399110e00143c4a97213c2e1b600a3b39b90c0163037dc045dfb2563f2540cc77586c0d93acae66d52866b4d031ce21, 0x244392dc766ecc0053ea7ebacf7800b877001a354c76022878951702780b36c2f68b50980a3b28033793f316ac2550a22019b88c9a830399afbddf5b2ba834443cec65dba8905b4be6ac5145e465c0030f62224048000, 0x16f297d2c5b2be4000346a98ec9bb6ca1e2544f0b88fc544040162f68b4051193166a0cbdfb3df066cea7232e001045fb8327bc0050f12a2e04f0166d85ed09e94ccd7deefdc0b87474cbd203df755742f9766ee113197, 0x3e0659dccc360aaee2fc6900167aa85f7bbe898f819665ecc4c81f0000ee2ecadf7de0010c51c0108b509b6ca1e2545c00a3b28033793f316ac25518c1444033711930399afbddfbd21f1babab5f21a4cabe6000c4034869, 0x18ef335f7bbe89912469b758ced059069cb84000346a98ec9bb6ca1e2544f0b88fc05b4a151879060bda130147650c666bef77c46997a38b85f33ef44c89234dbac67682c834e32e0031dd9e6d88033798c3037deefa26, 0x986d3cf81970018eecf550b6d9f0cb63562717f149950d7675bc8ab7cc0000b6948790631dd9eaa0db0bda00cde63170db6cf96eb1abe6b418a4cac699c0eac36ae1001542cf3536c78a705b4fc6a90234800b74472d0be6, 0x682d52878951702780b36c2f66310000a3b2606fb9512f865f045bab539f0be00002d43c4a8b8d285461e09e8300d1aa63b26f679b600a3b25ed0066f318288c0e66bef77e3f1975c3719f32264496e8cb5a08bed395dd90, 0x6c76dad067ccbb6bd5c1610018eecf5506d8607335f727982261dbab5397493e7cb5eae094000b05576c3adcb1161448b0f61c49e89513be8bda9e1282c2c3584da947e29094b13b62c68c732e14c375aeb4c0de49c00034, 0x2f663100034014767376946a8d071d97c85a4a20c161b756721e197b8ce3f121ecc67156c81952500031ddbab41672cf1966d88033798c144605f345fcf4aeec84c369e7c0cb800c7767aa836c30399afbddf02182d1fa26, 0x4a094001370891fa2359b440002c0d91ccd77ec95a1d2cd5196d66b58afb1365232e002efdbabee89808353b02d02ced6165a059b617b400860c0e66c4c650e42bd939416d688cc5f9966fa202f8002878951702780b36c, 0xb556af11d9db74042b08259090609e025000059b617b400632d55abb3baef11dba020d4da01ebacd606b0b2db499bf372183037deefa26446885a197c0b1948cba20b67415d0dad1180943602500137e3002504a002c1d60, 0x42680116e6f5604fc1286caa167b1de2c683a1c0860b2c2d8e532bd04a000c0df7bbed52d55abc476ead4810ac2d4da006c94c89911b43513179941790d8000c0df757a65f4f86c0000d28789513c2e0051d96d8058c0928, 0xba4f15ebfab7465ace31387832c1c37312a000051193166a28780812a5c87d025be0a3c1a0250000d03641925444f4783400061308e8f0d80020b49324d7b0c26117b40d000034a1e2544f0b8014765b60163037dc0417b, 0x226f687d2a08937c5584851ac598c60a23b3a50c0e66bef77ea859ec770331610312b41a82038ba770dc05e96e21a2a006a6a6cb065be38d0f4c5693785a1a00051a36a32c003110d41a800103aa167b1663bd28058c0df7, 0x21b13865d90b1e042b35bac444a000353671638658006d80583559b9f50b49b86a001649aa5abc476e808353acd605b60167c71a09be7385a1a80050f0100952480a350969314d0bdd7ac8c98bcce7e00b36cbe05ed16c19, 0x23262f339f802cdb2f817b45b06550113892ac0c61d90d0288b35ee7b43e8351288d12150c181bef8a49e581acd647252aaacb58543639b5540e6edc32c200319353c44042dd13c00002089966540db00b59b9f50b7475fb, 0x17aef64162500028780a04a988fc0084b49248c98b3b26a1b60169a17c2f75ebcce5ec5118c45b06550166227125ed2b01f41a0351287c71a0b0d9018d586d5354818322c0b1e0d0000051a8a1e02012a5a49298a685eb, 0x732a1b1ce42c8d6ab10c84a0a602dd0372537f340b732780009fd90ac36a9aa40cb265f0daa208d1664be000bdf7baedc7c97db111000054865d542aaa846d40051954c65c0040996ef8e340c62f8002f7dee89305af6161, 0x33fa712d1287b57ba0b5fe2c24fcb918c1447649e06a0d4000051a831602287868516094fc0166d8a3cbda1349267f4e25a2324a1ed5eebdf208b0972318289001d9430606fbddf2f98a49e581acd69ec8e4aacb89eb0b40, 0x4920203428b33fa712d00a35062c8c9f802cdb14797b4264a1ed1720d425481980aa167b16695c7799b14e31b3ad4d89e5d02168322b4ecf4300f8db626cd880800001143c3428b04a7e00b36c51e5ed0980a3166a08ca49, 0x82d7f835550b3d8ef4ac0cc58042c835312afe9135a0b6d97f3e15177f0b456810000042c850f04a9240406851667f4e25a0146a0c59193f0059b628f2f684c943da2e41a84a903301a571dd9eaa18cf1a9f012a00287825, 0x9873d22f0b268680511b3493c7309b868bbae3dc68762cf4768e5c30d4000936b40d00000450f3a46e40800a4929693145a04a001b6016bef43c05008bbe6a0c591904a9252d1f80d0a3ccfe9c5165ed098a2250f6af7172, 0x224479d2876a3b74ee1d1c8ea1f1522d0a4c40c00623b486c06232e63a3744a80039241488e4daccd5311da92936ead556165a04ac9b40733605b6218d28058c0e66bef77d019356506c06231e1b76b4f08583dc858ce025, 0x83b664893a50ed476e9dc3a391d43e2a45a1498818006d809482e949e804a61808a1e748dcea2223934356366a988ed4dbab55586b332d39364ec0a1802c607335f7bbe8051189593cda99435b26f2730638f825076d6d99, 0x68679cd6b18d26c5053a7c648544818006d805a4f41d26e4f00002501143ce91b9d4472482911c9b599aa623b52526dd5aaac204ac9b40732db10c69402d99afbddf9873d22f1036868985365a48127ad6e6526f831c7c12, 0x12aca2fe68b2076aab08126d943dc713c26e494fc44697b66cb080020ad5311daa22393435636ad75a8e4d66b52526dd56165b64da0399b02606fbd0fbbfa8881a55d177f04ab6a650d6e4e5ad63a4785493c44c88f40db2, 0xd177f04ab6a6b72718e8a92c2898b3961000415aa623223936c9b28b52daa4e5ad23c726b3149b756a996b40733604c0df7447a06d93433ce6b58c69362829d3e3242a259c001056a988c88e4db267243532dc6c606fba55, 0x2792124f45e26ed0dc7a0106e255b53289396b48911e8ee5f0005ba02444482e4d732db0c0df7a1e02111e8168717a61a494b4601fc2c4d39308b380020ad5311daa22393435636ad75aadd32d392e66c9d813037deefa55, 0x20641488e4d0d58d8e4d666a988ed4949b756a996812b27605b6666bef77cbe44c987179a1a0112ad6db519d938cd2d69ce2f800082b54b5588ce4911c9b59ad49492c259c8186ac6d6eab0b2d02564db621802d43eef9f8, 0xb756a4a486a2065f1130a6cb4902d6b1d152c90a89613f04f1c791206f1dc3500039241488e4daccd5311da929364da017c480e66dd06a14cc7454b242a3996d6ddfbee898b0903c6c049b6181ccd30f4660c71c58400161, 0x5a878086e6ea0b90fad4847c0014b23ecb88900022241726d93680e66c9561b55884e4d8102d43cfc1d406ed671b64671f6cce4151b5a7a0456c1206000e491120b936c9b40732db10c016bef43eefb54acd6ab11d61, 0xac36ab10b6c0257df2518150c8628290398777cb1a582256e894a03b02d6b4a016cccc8e1e23711b211dc626d022a6cc33862c79d9a1cc23f7f2d3899c1eb42fb5f8be4b7e8eaf927974d75d40a5cb648f800b8ab6a9793c, 0xdb0095f70d5928c090522364ab0a86c9b64d0c50520730eef9634b0d0101b99b55884e4d812256e88f9613d0ccd9a17c23e000ca1af68c5f00059222241726b99b2ace06f5af62c584001c922241726d93680e6435592, 0x73364ec08dd58cda86db1e188c8edad9c1ec000e481222241726d93680e65b6218d28058c0df7bbe1aac964aac36a943621a0a40e619634064a48fdad1ba30c7b69f390d1afe193c4cc5ace0a98788dc46bb86e6ee48206a, 0x8bc0400059cb7444482e4db26d00356241ed6b4168127336040836c02c606fbd0f014021aa592c94586b09e8c3aa199997c66895661a494b47e131180d13210bde814008b70d3f817835850ac4d392140500039244482e4d, 0x2e43e9f202500041488e4db261a816ec46d886287a4904afc23b97211a40c128000e4e108180022241726d936801ab120f67320286231d4076aab0d9265a6c0e4e1cacc526ce5bab5a0b40936c3037dd2aa012ce859a1c84, 0xb32f5c08000bef672dd18122241726d936801ab120f67320286231d4076aad6db8ac364b32b2d3616040833435ad0d11daf05b5aeb51e8630253335df3985470e6c4024db34a50f01085a424b4c182cb39025d18fc8dc9d2, 0x6d943f5109e3f00e81280020a444055aaac364996dafc9b64da006ab71996ce02dad75aadd151c483dad6ec4024e66c0b6c430058c0df7a1e6c06231d4060419a1e835ac61a189444609745dfcce4e6e82c848560df5109e, 0x20a4472686a05a60745816bf8e6db65936818934a00ab55586c959cb74e6596daf021a4d3e68104b2d0468f6b5b8719411eccd77ec0db8cca04a420b16287323b9b9d88e943b51db8747015bd5bb77be5483a00041488e4d, 0x1100008283ab37672dd111c9ae64a886a05a6074580ab55586c932db5e04349dfc4f9a06c9b40c483db0e32803cc774a50fbb77bef7129952584005a41d85c87811fbfd9a5df929000b721511f000b72170b200143d0c151, 0x2239343502d303a2c0b5fc736db2c9b40c49a50055aaac364ace5ba732cb6d7810d269f3408259682347b5adc38ca08f666bbf606dc66502521058b143991dce91b9ad75aae9dc31114723abb00f8b11683e92c200187888, 0x4ba4edd64db261a816ec4681890093996d9a500b181bef43d2ae8bbf8e6d3e6819680eacd8b22c34743b2e27306709319d0740016e4c933a002f85eebd799cb1df5bfd9a6ccc2d3380003936b2c6000b0808a1e860a8905, 0xd56e332951c483dad6d81ccd77dc09631621a18a1cc2c200088905c9ae640b69e6da4188300007472488905c9b64da006ac483db0e00ab55586c9566293672dd5f7bbe898b38b2000546ce10522202ad5561b24cb6d7810, 0x33a00088905c9b64da006ac483d816e1cb380419401e63a02ad5561b24cb6d7e932a2049ccb6c43005a8788d0ed414b08ec2e43c1df967bfc670000910e4b71cd1670000e8829110156aab0d9265b6bece010d27936c9b40, 0x3cc741283a1652125a106c186728edd3b87470ce9610f80ac7a2d09d8fc6e6520568bed75524014002fbddf5e48628e11120b936c9b40c483d816ec4732607335e9056738760f47e03d00058a0e561dc49ce00176ef7ca9, 0xccc41488e4d39202b1cabeacc028001c922241726d9368160435624b703db0e5ad014c90a491d6560280011120b936c9b400d58907b61cb700b7621c9024db10c69430399afb951b3802ad5561b24cb732daf020da994693, 0xbec2c96d042be4166fc1ecb347b41d1f21e95007b5d34114a0b449020a000052821ec0035bd591e8001888420840003e5f25f22c8000f75ed8370086a000040090257ac0e80000a12e0940000aa2a0480000abca040005df, 0xd21a4006290841a5b8869001614a29450012ea438533562fdbc9110015b1049060017c72bdaacc954206368b2167b1db41c498cf05b63cc395ad494964c54590da4153976d7b2c1bb6b4f43191277bcb185ab7ad4f2f86a, 0xb56f5a9e5f0d57d8591065b4108f61ed5601a60b1111e851034800caf6ab32550818d04f6368b2167b1de24c6782db1e61cad6a4a4b21b482a72eb26b5ecb06edad3d0c6449def3db7c55811e6a6b688311128a36212416, 0x7b0951eb5e5335050ce000014950b0800caf6ab32550818da2c859a6827b1581050d2800c64472220032bdaacc954206368b2167b1db41c498cf05b63cc395ad49496437c593151b482a72edaf658376d69e863224ef7963, 0x3e2000055de3e0000051c73dc001ec4471b2784003b22c31127299c3927500000aba0aeaef19d392f85ea9c724d11dde937392000055d033aaeaef1bcbd911dde937392000053b24a8fc0ce8000143b2f75dbba1778de5ec, 0x195ed5664aa1031a09ec6d1642cf63bc498cf05b63cc395ad494964369054e5d64d6bd960ddb5a7a18c893b340e8a8b53cbe444ea1e13787ba22462bb4498f81f13921793e3d6bdd6f418c141df71023d1c222000055d0, 0x81f7643e21600033c04105d957b9f0dd012e2c241a0900105640df120a0032bdaacc9542063413d8da2c859ec7789319e0b6c79872b5a9292c86d20a9cbac9ad7b2c1bb6b4f4319127668ea1050d21a400200144631ec1d4, 0x1ea000fc6a35700016e4a054c002d6b7739e3d511800aa0d4f4c008a38881bbdd044225d1080076216e4da210015274c546aa0d4f2f5ba125672cf5a2c59641b459dba60210c4d6b9c0c61ca20001a1706216430002dedbe, 0x7c37407a800b3d541a9d90c62c4f2f5bab396771662eb44da1a10c0b4a6bed6813682cc597b9f624392c6549d31519488cfba7520045450176d89b14a6c4c812fa2144617ee1466a094747aa89b94a98e151543f1895c61e, 0xb4433f4c546ba6022e8097161412615ce062e3910800b3d541a9d90c62c4f2f5bab39677165a2682cc534b22c5cda1a10c0b4a6bed681365ee7d890e4b195274c54652224867dd3a90022a28f50508bd95905d95b32f7462, 0xb44d0598a696458b8d7b2fd3151ae9d48a8b52449291b18da2d681373ec487220945f6d89b3624be33c0400c1ea4e510b774417082fd04504aed289307ad0f9240f500146524248000d4c67e9898937154abb00167aa862c, 0xc536419636332782da78f500167aa85a2c58d074c546ba7522a4d9d6a76432f6316d16e9a1313663670492911809a6c65a56458b8d7dad65e04dcfb121c88247a9681ea002cf5506a764318d9dcbcd09898c0b4b8b2dd59c, 0xd8e82400698a8d74ea4549a8aa4d493272400034c546ba7522a4d45b3d542d162c6823d634d90cbd8c314e316d16e9a159d626cc6ce0925229a6c69e86456b59ce2e24004ca5312b6c39117a091ea002cf550b458b1a08f5, 0xb2208753e9765b9e100b6914ec48a8da9d00cef4965ca93a62a325eb49956e9d48a8a824c31d7b5a03c618ff2e0c9ededbfa38880d90dc651b25118c7440002c78cfd3151ae9808b8417e79483a2a8800045bbd77b356b8d, 0x3606c0069f680d2ec9a01130880000f5d3fa62a35d3a91526a2d8fb21956c88216a8cb714d66c479e2dd5a940297b48e5cd4fa01b4e92d2ecec53b122a248104a203af952d68dc412002c86291eb63eb3354c476eb48e9f, 0x45f472dfdbcb7aaed70d03229742ef05eb76e38705157b806c000cfd300221c503bbcb84005b6b5ba18600b0430ea943a8650b806e7bb5ba86fd0feb17cb7b95d8004816e34c546ba7522a2df3b7b6fef0de345e002aed83, 0xa2ab88005ab680902dc0cfd3151ae9dbfa4571691e149fe169595d94400007aa09391a7c67e98a8d74ea4549011515aa592c4f585105b848064adb6286a6daac0ea0b1cc51ad3331b664ed6b2368db040d97c2a36bea3a5e, 0x63a8052f11e686882dedf3a38b88582825f66fd27309a3b852604d0bde945ec81b0006c02419e612002e7dd95137c9d551d090bec000dbb5ad01205b819fa62a35d3a90022a2d1c5c340edf914ba16f42f2beb76381dabdc, 0x198fd94881b0007234fe98a8d526a2b53680daac0a40324a4549b3368664d00b4665c6c1100001ea824e469f19fa62a35d3a920200601bb556af11d616a6d01b55a4b5364ac0ea0b1d6e120192188cb6b331436036d975ad, 0xb6d692d5354c8c4d594291b023798f3166b56e00458e32589995858b6ad1991e90b5a6bd17951b5ecd28e25eb7eb8ade5bd576330000f5d3e824e401bb74d3ece623c4464991d81326ccc0d8004123d74c546a9206d10593, 0xb315274c546522d6adc0cfba752004545018a087adf3b7b6fe915e3b8aaca6ecff2617ae1f47122888000008018a08585aab6da62a35d3a915150c3771c0fb08a3c92b90fa1edc51ea002a4d50ac3a62a301b84f64da0240, 0x3cf662a4e98a8ca45ad5b819f74ea4008656cd12f2205c57cededbfbc6aca7fdeebd7782faa9474a382e82b1ba300d10000aa1586d535419964da024003709edd5a4b023798f011b6d9189ab28180c62ca5ad138d258b5af, 0x19fa62a35d3b7f48ae2d23529766f017f9fea5000698a8d74e915c5a47516a41d719e6f94a47152800187adc0e42455a05c74ea50005936809000dd50ac36aa13dbab49605aa0de63c046db64626aca0600cc630271a4b16, 0x6503018c594b5a271a4b163cf662a4e98a8ca45ad0cfba752004545018880eba94b7b7cd5ddd056cfb070377562bef0622000164ea80cfd3151ae9808018b8495cd74a3312269a85f600196593a071d4cd2bb000d01205b8, 0xac36a9aa35a1bd9198b31e26a045942911803318c5981396beca349b5a882d38f5be76f6dfde35653fef5de01dc330003404816dadc0f55c2b89038f5001542b0daa6a8332c9b4048006e13dbab496046f31e0236db23135, 0x177bd105f2057475ffb091c0342e85bb6ee880002abbe37bd584b7046e34de1b926f1a1100006816e067e98a8d74edfd22b8b48f0a4ffbe216a1a38dbf63d40001b84f692dd593680902db5b8b0354067e98a8d74ea4549, 0xb5559996da4b756dadc58119fa62a4d458d52de51858c6c79cc68a926ad0d9429335acd1308f5b7b7ce8e220529b82ecde89808800055019fa62a35d3be40ae77a94001a628e40996f1aac9566aa0cb5aa593a8d74ea4008, 0x7d8b88000c436033f4c546ba7524045455277a2605efbe2e34a8dfb5c24145830913afe1e55ce5c4002f9dad48033f4c546ba752004545686cf900b3432475e3add00bcfb0702bb001542c9b4048006e138ccb25a2ad6b54, 0x67c8055933432475cdf4715c40000dc27b483306d550b24cb6dd593681605aa0c463c04728240b6da298e9353616e2eca20b5b6aab30cfd3151ae9d48a92022a2dbfdc16f6f9abbbd0a4d7112b4bcb8482b34160274c91d7, 0x4816e34c5bfa38bed7d800a8ba62a35d3a9075c67de337caca38afb00164da0240b717651055003709c66592d156b5aa5aaacccb6d20dab756dac08cfd3151ae9d48a93514d80c463cc7408935ca0b8a8e5f3b7a3d549b43, 0xd3151aa4a0145cd758a3340226398c18e00006e13ae2b26d01205b66505e593d501996489ab60d156b48f5b8bb359867e98a8d74ea4008a8a75d7ddbdbe74723ab0d2b577adddfb74ae8b6504b6ba002ecb8d2b4c3400340, 0x5248bef09ada396f58a30d2b4046fd937088c60f3b5dbd66f1b5ababbd2e623c30d6cec8c7000b2633f4c008a071168aedc6d6002ec3a55696ee3135d001542c9b4048006e138ccb25a2ad6db65c4ca08f220b4836add581, 0x115157132826a5e48f36064e63acbe50d2629d8a1d75f76f6f9c75ba0afadde0131c0000dc275c564da0240b6cca0bcb27aa0332c91356c1a2ad691eb7176510354b5559996da41b56eac0e98a8d74ea4008a8a030c7343, 0xb4836ac08cfd3151ae9d48011516c765014e6098a31eca475c620e65c4beededf38eb7415f5bbc02bec005816a5542c8d936d5682d4b27040b8800550b26d012001b84e332c968ab5b59996da41b56dac08cfd3151ae9d48, 0xb7a16a91008018adaef2ba48033ea354945ed0ef022e9547f10da7476fb59178004816e34c546ba752404545b7f7caded23278afaddad9b9373ddaafa43f732fd2fcaa8d7400550b26d012001b84e332c968ab5b59996b54, 0x94d4550d86896b85d6528252b2fe61a496ba002d55bab26d012058119fa62a35d3a9152404545018aeaef2b66bb472915f3b8b6f69185a45e10e7fb275266c1a1a0145ccd2551d731686e383b745e002c9b40d30d768e5f3, 0x204b80ba2aae10fd92acd606a85efc3cf649bdeb3730436a67383cef4afb6b00006e13d50199649aa32dacd64da0240d156b51018eb6c08117daab7433f4c546ba75240400c0176fc2d522b8b48c21cff240d0d1fa2e, 0x1151458309090ca17137776a4d48f69350ec763adaf6862a48a42345ce0000698a8d74ef951daa1649aa5aaacccb6c98cfa90022a280c52926e534805507d54130968741d712926d80000400ca2a1a1b5c48bd7ada5fb6b, 0x84f542c935465b5992068ab5a880c75b60408bf4c35db7b7ce8e02b6d77c97c93c5f76aad25bab0233ea35d3a90db2f8b80a07220905e264e6c06231e022aed5d800d3151ae9d1db5b542c9354b54cb6d25bab6d64c67d49, 0xd156b6b332d6a96eadb5b8b0233f4c546a9202c1022f6bb6f6f9d1cbe40adb5abbbe17af33b6c52926e5346d700978c3b3430e002e9aa3a511b6531867000000400b5617c555b809087e261cc54a8db0005936816e06601b, 0xb075801202400006c67e98a8d74ea4808a8b542c9b40b70902db427b74332c935465b598c72fb30ed81a633e26a651942931eb6f6f9d1cbe547584d035c377adddfb73ae3914987000becc7220aa164da024003709c66592, 0xcbb82d8d5af048c659a0e54be17ade98e452ba477e13452000045d0bbc9f0062b6b5633f4c546ba602e8e52208f716841a852a8823c42b3623f335be24520028c1b13620028d276440001a9e2919fa601507c0b53b8c7000, 0x19e8bef75ef903300b412671a8bc000cfd31518b1decbe37d6369b145e0032b35365994514e63452001a9e293c96ad96698a8d74ea4549a8b6d8a5949b7569193b261ba546d69ae3d0d191f8a9696d0ec90da522d532fd9e, 0x41682c000cfd30022082212c166a78b77c1a884001876a606f2b32cca36eb30e63b576906edad35cd191fb4bb2597cf40a93c96a71494964cd532edaf6323946d59e635a62a35d3a9151705b4364e0919a25fa92a44a8a29, 0xb7598731dabb48376d69ae68c8fda5d92cbe7a0549e4b538a4a4b266a9976d7b191ca36acf31ad3151ae9d48a8b82da1b27048cd12fd49522545148cf0100303e5f20856f691d00be2884b420b926a0a41cc2a2a82c00519, 0x6f4c546ba7522a29876a6cb2d59e4c539472b5bab496a730e631ba526d6b2764c6b8f434647e2a5a5b43b24369aa65fb3d97705b1a0496bd9a3194be39517a0b31d472dee0d1eebdb008240008bcc3b5303795996651, 0x4ec3d15dad15a20035bd5c576000052b64ec000052ba45e000f71bc07564110df53daf55f082a4176f42106a9508a4001ee3780eac85dbbdd8141220b3acf59bbc6d05fa15522a3a648840000a30e82c005d012e2c240187, 0xb72292fb001642cd550b3d8ef19e0b6c79872b5a41bad4e0665f3dc8a4f8afb7ac585148003dc6aec859aaa19872b5a41bad4e0665fc767c1179f1392b442f27c7ad6f4188efb8948b5ba205c33197d80001494570800, 0x713815cd3d5742002ee5eb900e680000a160e24001617640e9f83d6c0ae01c2000014669c00000756b4f81f13921793e5dbbdc3b0ce5bd0baf6077bb22c303d7dc5108e7360a5cfb92d757058b6d8000f89f02e59a5df35d, 0xcad6a4a4b21b482a72eb26b5ecb06edad3d0c6449b27358cd0a8b53cbe7b2cd1110d28a5b63a17b03b1d13e60d2001f312677afb1d83d67cc000051f37d8001eabf0bd8ec1debe600002ae73b000002affba20000e9d9384, 0x17c42d163846002c83530d504af89630b410afb412000d4e75bf6084b41fd412000395748efc26fe8004e9588a8dfebf6000976a29114bf74ea4229001a62a311100195ed5664aa1031b4590b3d8eda0e24c6782db1e61, 0x87b32dc492d77b0b6ff44e0017c333ccb8564b61e800855a6a65c2e0016a4f254ea2cc1aa7d8bcc0c9d4ca9c6acd0d0142a000c69d916133a7c5c4cbc98e8a5fb41200104adec237ed3a6122a45475e2993f6000b42bb424, 0x8c0000056bf8bc000765ef6d8f61d0b6c0017af5a4482c6168215bdbec1aa2d00089d16a14c5b855a6a1742b17e3f1fa44e0017fb34c2b170ef9dfba28b6001c4c5277b0baff66985aef85c45a00002942c520017c217667, 0x6a70332fdaa6838edf35dbbdf7b9b61bc3567b9eb0246eeec0b0c5e05e0c6305bdb8888477d1c5a211e0a4a024c3bc004c73e11e2eddef8292ec9bb5d01bb5970ca00017b233478001772f5c148cc002f7deebb71f25f1ec, 0x292c86d20a9cbac9ad7b2c1bb6b4f43191260e8a8b273581a4779f1713814f6ba23a8cd1a9e5f3786ac8d1ee7ab7d5b7024765b541545e278be6decbe20caa0354babec1e483000075542c832c6c79872b5a41bb6b4f4334, 0xaa1031b4590b3d8eda0e24c6782db1e61cad6a4a4b21b482a72eb26b5ecb06edad3d0c6449b27358544f603a1de7c5c4ba2c0a419ec3b22c2f5663deb1de0032bdaacc9542063413d8da2c859ec7789319e0b6c79872b5a9, 0x660032bdaacc9542cf63b818da2c8341c498cf05b63cad96f30da41bac6ad4a076596b4f465d292c9cd6334152c9ad7b19642d4f2fc240809f6bc3faaf503ee01684be73695106a62a4510800015ab0830000d395ed5664, 0xc22db0253946f72a021437000e2ee140f9500018704a0940034e0b7a92db000657b55992a859ec77031b459068389319e0b6c795b2de61b483758d5a940efb1965ad3d1974a4b27358cd190dc02d00cd2fcb0728736e1534, 0x6688861b911a418456c9b454e41a2519f6d8fa256d5aab69acda0000143c656800a306d0da000caf6ab32550b3d8ee06368b20d0712633c16d8f2b65bcc36906eb1ab5281df65eb1de52593e5d6a774d519b10675221bd35, 0x3d0c6449bf071331da9e5f3681aa758427f46d000657b55992a859ec77031b459068389319e0b6c795b2de61b483758d5a96a797ca4b262a22a72edaf6596b4f431964224c349ec7e0e265e4c77ec81e2d5eb04a3bd939ac, 0x7ec81e2d5eb04a3bd939b4b7a1aa7584244374d519b1067523089066d8129bd833000b42c8111a4d846e02a496088400657b55992a840c6827b034b68b2167b1de24c6782db1e61cad6a4a4b21b482a72eb26b5ecb06edad, 0x658376d69e863224ca8b53cbe7b1f838998e0cef8c232c76f42106abec0cc00657b55992a859ec77031b459068389319e0b6c795b2de61b483758d5a96a797ca4b262a22a72edaf6596b4f431964224c349ec7e0e265e4c7, 0x4933285c3f27e8e88198007607c2a7516855a6966cc3442002ed3898a46c617415492a2e659b4001846f31b10018548992a8963bc00069caf6ab32550818da2c859ec76d0712633c16d8f30e56b5252590da4153975935af, 0x2e4925f91b40001a72bdaacc954206368b2167b1db41c498cf05b63cc395ad494964369054e5d64d6bd960ddb5a7a18c89364e6b19a151cb6c69a9e5f3d88320944e3e0fb1d80330d1768b18240543bede86abec108da221, 0x358c659a0930d20ceeddefbdc3b1059b48a4decb93f625aef9dfc120660000515f824001fa3f22c2fd80042ad350b89916185afc87e37b0003b2f71b485249a2dcc7855a68b0c2b7e83f0da000bb77baf7a0b3e0ec110980, 0x272d35915b86f6000055d033aaeaef3d67e071c9344777a4dcda000d880b71640c6a8d04f606900195ed5664aa167b1dc0c6d0d06c86244187b1a9b2cc6782db1e61cad692d4e5dcb62a46e949b5ac69933276427a0a8daf, 0x38eddc2e82f0bf6f60787c85c000055d0575778ce9b485cf54de5ec88eef49b9b400002ae819d5757789302a77b6f5bda5605f11ce79c785c000a89376f6c8d0662469763ec8139c12c89bd80026f6aad5b3d6cc832c7d90, 0x26e3b53e4920bee980058a0e561dd31b4000029a030aba1778da5dbbdf7b87642e7ad794cd41424d7b2224c726e9f02fc375a113afc168bc5258b4000b7949ae9a08a913324861189c002f002a0f933a1b8000157412a3d8, 0x2b12340caa831b4e5e7147b18558f68ac8ae82ba2944d99cb1f6405c4b43a6bea674de5ec88e58c9b968000029a05d01d8e99bbbd605e17d2a5be7b06d0de3a600002af75efbb76b5a05d0bbd794cd41424d7b2221b4]
private def sub_c_0_4 : List Nat := [0x6d0d714d60a6cec96dd3422970b8003e377f9ac8c58b2300000530a3937baf7ddbba1778d59c76eef582e85f063454b8c1424ce98b966977d111bd9710017c4935ec01a0255b2ba4a89466344a350e980060c00a01d44971, 0xb1f59b2f331644d16d562ec78302d29af65ee7db45ad182c487238a2d16d81432bb1a724765efba1778b8bd87644c92a4447ac4def299a4f817c8c172a9d45a1723360d260b88006a76430fd4ea2cc1aa7d8bb3d676d5299, 0xc52d0191345b1f95585369b5559b189eccbcda31763c62797598b8a181682d29afb5acbc60b9f624390b45b6050caec69c9bb77b8761713797b1ec2547ad794cd4142d000005653c498a5a030a418da4f6655c62c4f2eda0, 0x6f711e5f59921d6aad5998b3ad4d96d8f21c001c21ec7b07b8f600025a7e0ea3847c4f634ebf53d8002c6d8cc605c400653c48830b4590680d2ec99e4b5764b19b2cc9ac9b20a05c40d8f2fe562d000005653419892e85de, 0x74c2989e5bb385a0fc12d3d82e29dc842f7148f6000493642c7d66cab8c598971074c2989e5bb385a0f6389745815ea9bc372f8cf6000493642c7d66cab8c598971614c4f2dd9c2d0e10f60ec1b22fdf33d521c6f0f6000, 0x77cec2093f077e3b22d800b2163f2ab0ac6359989b31cb7670b4171074750f637b7ae6e74eea2cd716b02c187aafb1d93e17e8e88f6000700e25fb3e11d9168000fc17027a9dc842f7149bd800b2163eb3655c62cc4b89d4, 0x87a0021ebbfcd39ad7312d924fd214961ccf30e1e8002657fa0942987b0f4003e67452612492d7aaefe3c412930001ebbf4372ec9eac9800116dfb3f21d8ec24b3be8b600334e6b5cc4b5dec9292c000051409240012492d, 0x2a30f4f600087a3f0b90b813d4ee2dbe6b372621e80093114a16dfe824ef64c0008567c1d83f09869264c0003e2e2412c848b60022d9f17130f61e80087a04812bf2492fc0c043d0018164c59b87ae8a4b3be760fc1f9249, 0xc0a7b5d15a5b2162cb2b05a2d53a2da33b6c4d8a5362673a6a61bb02c24e9ec3f7be0468f34413cc0016e3f77ee0001d3e67097bef70ecc08f61c01bc234759bbc6277f1b7428e854746c74000066790f635368154312653, 0x626cc6ce6562dc300b8968c5d694d7dad65e304741377ee798740003cce10f09bc3dcf86315ef3cc0001d165712e88f36051a6fd1d91617ab1163c3ec3cc002c5d16d349a18fbf7000594058e83cc34c3236d1d00001d389, 0x98b2e8000ec744f9a5c8003cd692dd0333c95a852498c4b891a9858ad76a860354c952c0003406d3260000333c967311e536a9892c7b403cc000199e40d27b0b2d8baa167b1dd9d818d4f6462cb218972f631c78c8add38a, 0x8a537c000e83cc0ccf2340c4992ac9561b556d6d68693d8596c5a99a2d539a9d6559b94ca8d8101680da31af35ac5199b34b5e9a065cb99925866e1f10bcf9adebf21d53780016170930dc4cdc000f60de4ba992000d5c5e, 0x1d4fd9df12e9ca0013b0f45b356aadad25a4000199e4681893299516a60b4741e6b496e8349ec2cb62c05d16a9d64b25565ac2b36d5299b6b37b231c8a8f6393283a3a92e6649329b87c0f8cdf7ec3f26f00077e2820c41a, 0x35ac5272be677b84ecd926a11782503f0025280004a098e584f84783e28bd70ed6be2ef60a15126e84cb44be357140d450f01775f0f4a0000a3e184d025543c00126bd803404ab6ba0ae94299a504f652a25198d420000ec, 0xb1745aa71f03e2b493e5bbb7ab7ae7ca0687968e42c0b94b757bd36b80be29bd215d8c0ea2303001458b2ae05f4bde92af70000ccf20693d945aa72de3e27c074354b55585a9b40c4994b2995105b604f35a42ca036d9dad, 0x3c81a4f65671d0d02dc624c97379aa5aaac345aa7353ca4b3596d813cd692c59b0188c786ddad63a80da1a9c35acd1344dc3e27242f3f61d56f6500001d00ccf2340b7189325cde6a96a9a9e52ca6544f35a4b741a4f6165, 0xa4a000059f3bbd7387780d2b944e258b0504758c219fbbb086198a13167f2f75eb786f6c7ebb27c1490004c289667e8980007559c99165b1737e6e38425d16ddf8a09b8002b3932400596c5d163e137c8b92edb537c00033, 0xb0efcdd080007559c9936e016975005a4b7562cb2b05708e865a2b0be23e65c52f73a211c20000154be978000167ceef5ce1de034ae524507495ee0b0d023c702bc3a5e0000580d30867e92bc3bb77ba0ad250002845e419, 0xb7afcd6f4a000161e643f3000584740333c8d02dc624c97379aa5aaac21a4f6516a9cd4f292cdca6544169e6b53692dd165b160ea5036a6512700f5ad63b3736c3843e07c4e4a7c7ace86eddee0bae0160491b94b75c2000, 0xe262dcc31404b81ab6d8440018703506a000b0bb2c9794966b54b54d0d01a3563b281f9b8904a6025a3f11f2b82e53f3000974b0bb233b76ef7dee3012ee74bf3700a81522de0d06c6113f3000ec8f81f14f8676dddee, 0x1bac4b910b7e4ef896d3e00002b5b53c00004808581aa1665eb0aeba8c7a6400001487e50000066791a9b40c4994ca88693d959c9936e07602d2e9617640b4741e6b496eaa751660c596c5c2233b7bcc04e98a44fe85422, 0x3c8d02dc624c97379aa5aaac21a4f6516a9cd4f292cd3cd6a4a4e532a20b6d25bab165958280b764e12cdd8e391272d6bf3535088f8cdf33b4f9c2000aa1649aa623bdd7beed9f13e1606c8b99025282644c797714a9e137, 0xb7189325b531d137b292cd6a96ab2995105b604f35a9b496eac596560ac193e4226876ced69ad629395dee1324cfc2e8e0fa0a1221100068029b2d235b5afce82b808a41223bcb422f280bdc22000896e14b47e600074033, 0xa2d539a98e89bd94966b54b54cb7299513cd6a6d2306b16b7ae7c227d8ec2093d6b37638e449cb5b37cb13283603118ed3e4069a1a195b84400261ccb8a54f8005058ef1488bc2d9be000199e40d27b28b54e5bd73d81b40, 0x3c8d02dc624c961a4f6516a9cd4c744deca4b37299513cd6a583422b7b37c1d4b97ccf62f76043dd831bbc22000791a9d9bb1c7224e5ada7d415c060c9be9f2094df000bdb06e01a7c00181b84066791a05b8c4992c349ec, 0xd27b2c596560b45aa738904b8165a0f91f1729702dd5ef84df8d37bb57e13d42341708800384066791a05b8c4992c349eca2d539a98e89bd94966e532a20b4f35a4b74596c5c2274516c503f425c0d5b6b84000c0dc2033, 0x437510000333c81a4f6516a9cb7ae7b844f4d03125b8c97379a98e8ca4b3581b54b54a69a1a033cd692dd0a6b168d729b2db5f2c32d318844c74623282a36a611e137e21f0934fc77a58a6f8001d0c77299513cd690199e4, 0x66790349eca2d5396f5cf7089e9a0624b7192e6f3531d194966b036a96a94d34340679ad25ba14d62d1ae5365b6be5865a6310898e8c42a202c06cdfbb781008012a89321130681de6c610c2ca988980000a2b95300000a, 0x6310898e8c4650134a882d2ca02c06ade4f4899c00f67e708df8dda24cef70bd2fa9828495433787a71130005bd73ed25ba14d6b51ab0560d0b13e4e57e6c5e3b9dd7e6002d4da4760589eb0688ef66c8f9171d6db616000, 0x202eb02b1777a730ad5cf206000269a622ec51b68ba7e6000269e46a7605c060c8ee40cd30ba62840c000333c8d03125b8c97378349eca2d539a98e8ca4b3581b846a96a94d34340679ad25ba14d62d1ae5365b6be5865a, 0xb6a6c1969cc00157ec102704e000199e468189329951b70d4ec08e896079ad4da4b741a4f654ea2cc1ac5e4b9bcd5196e52b556bd66b037081354d34340629b2d23563b6b58c0c4651089135bda7d7d881bf3d4d1ddb6bec, 0x606002a8581b27645a0226b54d9ac92ccacccb566b604076b0c9b4c44c002c9d50b03645a03546b56494d3666b2a6501b6a67cb3d13000b1745aa71df3bacd0ef800066791a982d1d079add34020609f1249c58cda9974de, 0x1d079add0333c81a4f6165b1640d19340c4994ca8db86a60b6c0cb0b5369182d16a9d211a384d7e76ab535616dae6ec90bbacccb65a328b5f7080f121631089de9267e2b7adf15abece1000380020fb2d4a26830508a1c2f, 0x1e3086eebf30006bcc8b461886c18b3840016b6c09c8a8ecb8f41b0666c0c000e83cd6e8199e40d27b0b2d8b2068c9a982d68009f126532a36928b54e020e0181c847081364e1046dada9976a634e69c005ad70004302bec, 0x606e119a1e835a776163466b280d818002a2791a9d81a9d45983165b1602c06daa1895858b31e63ab32d7ea68eec60355bd5bd73d2b8681df1301ab6d1763aa2de1377b774d8de0a99055f9bc36d90b00000a7e6fcc000a1, 0x34e732d68e83cd6a65835305ad0312653b7440c13965b168c981b2823d92b2956659b1df5332db5ec600f3542a36918284d844db69f5bd5bc9eae796273770ae8cb40d13208fbbd1d7088005ad3c8d4ec0b40b496ea8b54e, 0x24c078000333c8d4da06241d01a4f61e69600b729dba20609cb2d8b464730d3b03c9594a8b54eaccb36d6da9650479aa15160ac1b5347784516e9f5bd5bd73cb127cb852d2504c82f70ae291a70000ccf20693d953a8b306, 0x7b43ec0000ac9efc4005cf3e27c2c5d166a2b3d606a6b94ef875bf177a49981800066790349ec6a7604168e83cd6e9a010304e732d69df34e7c7126532a27c13e5a9b485968b54e656c519a5bb7096f5942de9ca079f8bbd, 0xd27b1a9d8105a79add34020609cef9a73e3893299513e09f117965b168cad4da401745aa75cf60680c9ab3e68cca167ac0b54313535caac2c79df2dd5ee3aec905d17546ce4bbdaccfc4935ec4b63ec2f5361d6000d90fb, 0x65ec49cf8270003a00f590b1f956d3b54c58078000e83cd692dd0333c81a4f6516a9cd4da058105b8932995120609ce65ad3be69cf81f14f8078f41c81d6b7adedbbacd6486f17862c078000e83996b40f1e83900ccd69e4, 0x1d6000138333c8d4dccd503cc078858697d8ec2228e80000ccf2027681891a9b99b03541635666576486f17862c24c0001e066792c858fcaac2b12e31b4f8f316358662c8989e5b6a8d04600e4b396832f5a5c5ce28d7893, 0x5571125ddeb20600096a49066078f20276a7606a831eba8d004a4b062d943126532a2e64f310b0d23ef4ee678cb2edc05f185240c000333c809da0624ca6545a9b99aa07980f10b1d714a16cfa28e3ec00584abb0ae7c941, 0x3c809da9d81aa0c7aea3401292c18b650732798858698892eef59a70000cc0f1e404ed4ec0d5063d751a0094960c5b283993cc42c34cbd88da74a0800066078f20276a7606a831eba8d004a4b062d941cc9e62161a524903, 0xcc0f1e404ed4ec0d5063d751a0094960c5b283993cc42c34c4797c6acf6000066078f20276a7606a831eba8d004a4b062d941cc9e62161a474103282aacd3bb23993e1c04623786e62a9030017c333ccb3980001981e, 0xb16d1d66a6897a5040003303c79013b53b035418f5d468025258316ca189329951732798858692067c1179ec764584d3df15565058192d8a2e018542bcce40c001f098f0a65d8122a3050b4213baf879850003786e634303, 0xb545073bb14ba96e9ccb40c4992adadad7083799756512642edc02d0d353a8b58b2cad1d66a6597a69c000333c809da9d503cd6e9ccb40c4992ac9561b556d6d6b84aca24c0f10bb7160434b16c80c78bc5d466840ea7516, 0x3cd64ab0daa2839dd8a5d4732378e458e2161a74ee67976ac181c683567ba5f4512c2e10001a7066078f20276a7606a81e6b25586d5141ceec52ea3991bc722c710b0d32f62369d3d80001981e3c809da9d81aa079ac9561, 0xb03540f3592ac36a8a0e77629751a0624ca6545cc90b3d84b5c20fb3e08be15cfa8a43ec0038434e7b09683303c79013b53b03540f3592ac36a8a0e77629751cc8de391638740fb1f6000d39ec4920cc0f1e404ed4ec0d50, 0x3c79013b53b03540f3592ac36a8a0e77629751cc8de391638858693d97c0d5cbb88eec8f600034e3ed7303303c79013b53b03540f3592ac36a8a0e77629751a0624ca6545cc90b0d32fa169323d8000d383303c79013b53, 0x1bd9dce4314b1d750d38fb5563a34ee67976ec924c553786acf74be8c48bc7400034e3ed7303303c79013b53b03540f3592ac36a8a0e77629751cc8de391639a0624ca6544859ec28e8be168e88a43ac7400034e3ed55833, 0xb020b5cce2412879a5810bca76e8498e81d6d5196e52b556bf49b181899698f103ba836ea7516b16596d6acd3d0cd100a656872f54d01e000d5311b2d3ce6c3498eb00009c199e46a6e66a81e603c42ec0869b25586d5141, 0x53424c00353b1ed52d535865b646c8678b3f6ead25a9403a01a2b3bcb2c55953602943719431d1881a40001e05b77019c628fae00168000154441980003d80a4d81005a0000f0107011f4138000667903481e04ed4da0550, 0x44cd524f5aac47b62dd29c46a8c9a18e800162e8b0e8b3d9761762c3c98a5936bcc82a707400003c596c5d4e6a8cb59b093c9b6ab11d8c93d646dd60e465a45956921d00028b306a9f62da9d8fb20d52d5069598b3db2b64, 0x1d004a500338271f33380d1f75125e1031ec3a00000b01b7c2f5c1b8da510c24aa206000a8e9b0892df1642e6a83ec0001e5608bc1694793776909c132a243474667977a6c224b7662d4cb88e800007aa7516b1659474550, 0x26f7eca20d6c76f81aa1a7b5588e36da4197585f193955231d943ce6d870c0010d1976433fb3734432c0000a38669c0000aaf65040022f56004009033a881a30b90b0008bd580e8be114a7c0e8000079178275600b49f947, 0x7b6e280000ad66e100001e017298f3137d639b4fc41025a1a20ebb03d800088d49c76d52d562367b6e9171e60000787422f27e365585f035714a7d97a01802f4c11152ba745c5d3a9042e4439abb4505d81615c30476b68e, 0x5b915e16000c76cb5aa1b0c476ead535067a8051fa2f27eac2ed5dc2831b57dbb022667cc221582f3f984dd39628540000ad75088001c31d08bc9f94756003005a95d3a2e0f65dc714e7c005da42776ca0b845c25106b670, 0x560e7e116b8827a389be3b6a8cb6d5623ac2d419edbab49642c89390888fd00e58acd9fd9432269b838d861b481950b8dad42a82e531b1c22586162d5a290bd4d29c34b53a2b28b493300d28005b915a2b000b0f23e17800, 0x1d08bc9fab034afb1c01ee42a4ea7de8e26e84ca0e3b2c2d5196daac47585a833db756a6c85912721111fa01cb159b3fb28644d37071b0481950b8c2c03eb568a42f534482a728b34a000056ab42a0000f1c31d08bc9f947, 0xb23a47492025aad531601dd3151ae9d48a8a97ed5316b498a467d49011472915c5a4610ef9dbd055b14906a767d289a194ab188b9940b77fd7bcc3b770bf3a65351573e002c7d90acd97b14b226d25291fb4c5aa0000f1c3, 0xa3b7ce179208ae9a6c6654294ca184cd6a2a95817bb573e002f9e98a8d74ea400862a29f3eb122a2580b845d160120d93778ae002c7d90acd979aa5aa19fa62a35d3a9260da1cac45d0bc0002403763ec8566cad6ead4e5e, 0xb5b3be17c8f24c4819eb8d8af7ec9bd8c37ec2631438bbd23c000cfd3151ae9d4947e8ba5648f0000900dd8fb2159b2b5bab5397ac8e91d248096ab54b558b2b5d6acaa0774c546ba7522a2a5f62d8a40439fb7e16ef95bd, 0xa915152fb16c5347691dc5a456fedec8f698cfb131208af15c0002403763ec8566cad6ead4e5eb23a47492025aba62a35d3a47716915bfb7b7ce8eb54c59955cfdd9b555aeb501da915152fb16b498a46780829437750b28, 0xcbd64748e92404b55aa5aac595aeb565503ba62a35d3a915152fb1619e60f1312062a29f3eb122a2e36f6126be3126601b2bdd7d64780004806ec7d90acd95add5a9cbd64748e92404b55aa5aac595aeb565503ba62a35d3, 0x62cd50d86924058b32add95ab6934c546ba7522a2a5f03b6aab5d6a1bb6b65801162b632f412019e0226018724c935bbb8db7a0bc223d697a00067e98a8d74ea4545cfac48eb95171b7b0935f18932c0005bab5363ec8566, 0xb75a472f316b53647492025ab6934c546ba7522a2a5f6a98b00ee55b555aeb539f91f9506edad9600458ad8cc52529941b0bb2482f44bdbe2acdc6c34bf72f40039f036092c7d90acd95b14da9b7597ac8c8fca852994691, 0x1baca2d69b09600458ad8c97b851a1a2e9bc61e408b79bee36f65fecd37d47617277ee7c00377d3151ae98082a37ec223d6a2b73a12bc9b8537c00590c53a62a3549bdf7c559b8dbf70d1e20b79bc0001258fb215980de56, 0x650e94701b0c2861e2b86880417e4780024d7b06780801945528ca6dacada2b80004806ec7d90acd95add5a9cbd64748e92404b55aa5aac595aeb565503ba62a35d3a915152fb16b498a467d4901002dcfdd98af23f2a14a, 0x241302f866785b66e5832864e5693f51cb7b7ce5e8003617a25800004963f4c546ba7642b301bcad6eb2f691d25522a2d914be33c934efbd8e7ed4a025aad52d562cad75a80eb16c53524046a767d289a1e832956311767d, 0x88b70aef2b67232a90db91001456e741f9be002c7d90acda472f3166a86c316655bb32c30a42f9bc0001258fb215980de56b7597ac8e91d24809aa62ccab766d4ad503ba62a35d3a915152fb16c5233c05b8d24d7fb34c8f, 0xbe6e960102f7220000402403763ec8566cad6eb2f591d23a4901316b52b56d2354c580765e9516240458ad8cc529a72a14a651378c3b9fd3151ae9d481c0112fdd454bf6a867d49018d0e47a2e72505425b6526f37e01c02, 0x1c0c5534e54294acde22b3000092c7d90acc06f2b5bacbd64748e92404d5316655bb2e7ed4ad503ba62a35d3a915152fb16b498a46780897a546fdb120223818aa69b19950a50dd6516b66f1877224826012649b0d2de9bf, 0xad75a80ee98a8d74ea45454bec5b14def0b7472915f3b8b6f69182a087348906a7945a0dff67d1c0e440039f04806ec7d90acd95add5a9cbd64748e92404b55aa62ccaa076d2698a8d74ea45d97237bef8b8d2a37ed89011, 0xb556a71601dba7522a2a5f56748ae2d23086e7dc88cf5ab472f9dbd0553009034345c022fd84478915e6fbc400002e28bc4372f10000cf01003005ce98a6ad9314ed788002dd5a9b1f642b365eb23a47492025aad52d562c, 0xcfa382c62b3723956a2a5f19f5240451ca457cee2dbda460a821cc030e481a1a2e7890d28adce83915de200019fa62a35d301003201ce9b857795b38e95486e1a000d3151aa481b04963ec8566cad6eb2f591d23a4901354, 0xd3151ae9d48a8a97d8b6290100318ae834d36333ee541c0529943c4b7f7caded1d85e4f17cdf361248071cd6810945e200073fa62a35d3a90092c7d90acc06f2b5bad239798b354b558b2b5d6ab53a4ac881d62a8096ae83, 0x2a383a17c340556f6f9970a39176f91d7a3babd939b261206c0035419fa62a35d39df30021c3400033c0400ca2a94756c9b24cada76c2f0000900dd8fb2159b2b39f566e46dd5a9cbd64748e92404b55aa5aac595aeb501d, 0x365c4779b12e1054d928b8432a80694434a002a221e5766c8002dc8a85c000698a8d74ea4008a8a06c1258fb218a6b3656b756a72f6916a8c5ac8e92b558b12f81d4055af2ad6a5aae7d59b91789a9c538c72419f589192, 0x2e23a00039f94cf1000010024096a20681de6c610caa288e7c0009a3091b4d3c707d03595980003c70c7422f27e51d581a502004812ca00661a209e8e26f8edaa32db5588eb0b5067b6eac81390888fd00d66650d37071b0, 0xbb976b471373d58eda9e32c44d51969390896ead532867a9ecd820166abecb89a50000795814727e8bc741c334b7baf5e6701a02ec5ab378976909c13d1c4dcf563b6a78cb1135465a4e4225bab54ca19ea7b3608059aafb, 0x8a850570ed6288359ed9a735062e3691333f0662a00003d76eee00d5660cd09dda1d17c23f9a542b04e36c482344ca0942f2cc67d70c111ed318a20d6832f80c5c5400002c7e809bfe3b0b31c385e002ff15f78070c0058b, 0x8bb7cde4c8f001189f08c78ba000051c33860000f033bb884eed0e88a9a7733a8bbae5067dcc0760585c04524b51b63f9d689eb9a0ee8e26f8edaa32db5588eb0b5067b6eac804440359a2ae0eb19150005dcbb776806ab3, 0x7b6f0cd418bbfd0660da8f9440000f5db8a8b10362a006777109dda1d1a7733a8bbaeb08a090693cec0b0c17713149f21c33ad04e27e8e26e96b1db5465b6ab11d616a0cf6dd59054a4e51fa01acd3499134dc1d6fcb8dbd, 0x9717ccb8890becbeeec6147642c89e2979c710898442000b11505ebbdd7fa091c304b2b60fbc3308465f448f00007874213bb60ce2a2a058923c06ca2be11fcd2c1382470e08b898a8002ed86cbb884eed1415c3b58a20d6, 0x79ca6b53cde0006310061a8a035a69000288464984a297a002254507652880001ebd77c2c596560a036a70e88ff04f471373d58eda9e32c44d5196893b204e4225bab559fd9432267a9e826a7b3608fd00a32b7ab919ab4d, 0x9372f66f2e13f90843421520da389b9ea6a78cb115902739fd9427a51a9ed475299bc0000f22d940801622a0bd77baf800da2d53a691a735062e634218323583419f760f91c4c11d1c4dcf5353c6588ac82a5272aa6dd67f, 0x8100000f22dc22b1006d16a9ce02290f6363ac4b0ae1d1c4dcf54c66a78cb110d655364152dba8119ff53a9a810001cfbc4900611c046d9ca00006c54bdd7ae6f3c45673780001ebd762c06d4e8a83a15048f8846325022d, 0xa2d5383444882185e0fbb2d1c4dcf51fc143531a9e32c4531ac82a52736e954e7f79ca6b53d2900007a3e58b01b53808012a881a208415c2fa389b9ea6a78cb115902739fd9428d52ea394c5439da0000f408910040091b1, 0x1614aa15400162cb2b05a9d8edaa5aab5788c2456167b6eac823f46559a5a093ab2000068d6288b1150516a9da389b9ea6a78cb1159054a4e554dbacfef394d6a7aae000054dfa860000f00d5413b6400f68a4e016247c, 0x9db202290f6a52ec0b0d435c37fa63557d62e3a6918b92756553aa3a40b416e95483b5711adba76722ad0874532e7a710778100016e48a9140000f2d05bd226eca8c0e9485cf3020f01dea9d5c000c383b8770001c9cf39e, 0x8100000f454a9d45a6f47c8117b20868e26e7ab1db530d38c9aa32db216449ce56b559fd94322b756919ea9a18986cd823f403a4ad6b3569a09a44ade37f6f6fb5f304c0000f4549bc82e3e165b160368b54e1d139550408, 0x54ab09e4c76be73880001ecce82d458b8d3a136e3a9d9c4ee0fc22a902a816141520d24a6f6696fc4e9e68486fc0000f04d59e9994d4929bd2249d2de7016f62637e05f3880000ad73378000ef3621a20ac8a000041c0480, 0x8a809b33a8b41702245012900ec23e69d2a3a389be3b6a8cb6d5623ac2d419edbab53642c8939cb08fd00d66cfeca19134dc1da44d8240ca807cb8992d24c499b8a76fcc26549bd9c52067f09aba77ede537e001641502c4, 0x26f7ef1d9e66a9066d5623197585a85a4272aa4223283dadb063bce04c000064083d804aa2068c2edf80001e8111f067c803d9148f600003d1501369d17199d45a0b811228093b0901149bf410d639a736c1d3f00980001e, 0x3251d9ca02f2d40000f5d70670a60ec522d432c658001f84b735ae6cdb9ba0d8cb0000787402601802f4c0cf222a574e8b8ccf74ea437ebb484eedddc06775ca0bb02c2b876b2ca28835a4f3db34e62e36a6789e4b60ee8e, 0xbb409af7ae1196284c5bdb1960000f3b0018a54888cf42609aebe1e066aaf33e9dbe232c9bdfb2d479a19c8528832c003b022374ea468e26f7ef1d9e66a8cb6d5623ac2d419edbab216449ca3f40359b3fb2269b8394684b, 0x26f7ef1dc306a8cb6d5623ac2d419edbab496409c84447e806b367f650d370704b6d85c5b81ed72232c0001e42609aebe1ebb4aaf33e9dbe232eeec4c7124b66396a26e1131db506a96a86580003d0a60f4122d4000065dc, 0x66aaf33e9dbe37bf47137c76d5196daac47585a833db756409c84447e806b3328c1c6c0b8a8d6132d14e84fb8e32c00033bb531dd84305404a889c83d1e2694680003c84c135d7c3d99ef8def22374ea40cb7d8e010ae8e, 0x53a13ee3b7e00007af8c105572200801204b2826f2b849387a639370898eda8354b545a80002655799f4edf142775c65a8d8525aa4912d1960000f215bae0cd09b898a577609bb0cdd07496a8d00007865a8b42609aebe1e, 0x69b83b489b00365c545a2a61315a0aa9d2c8f346580003c09b4ee671965aa295f1820aac7437e8ff27a50391000e25c0667d3ba389be3b6a8cb6d5623ac2d419edbab204e51fa01accca1a6e0e36006cb8a8b613228094b4, 0xb74cf519454001678b539100162e8b55085d8b0f262964d64320b2c5398835e65f2d40000f026be23a34e8b8cceaac65c102a25a9c03898a4e44fc66d9251ff47137c76d5196daac47585a833db756409c84447e806b3328, 0x31a80d4d3432d40000f45270054465965b163a22a4761f61125496ad3e625664651f6000b2d8ba2cd52d5623c596badd6d83128d54e3433120031db506a96aa548008ff2f900476000596c5d4ed1c4dcf563b0d2d532b5aa, 0x16148b1160013d25a0129c40000f47d978048c480003c3ee290cbb1659582d4e1d0d5196daab5788edd16a0891d89b9eaac2cf449e91b224e51fa01d24ca30769a2e2c267a4b40243ec005aaa2d53b165aec6c162355a8, 0xb536919696a1f762cb2b05a2cc180580d04d7c47423f4028c9a6b5cc1c80b2a29c176b5750ea732538a769378fb286504ed00007b3fb3709b3b6443b44f52a2e15f69da0000801204b37aa20ef3630188b421b85531b9ced, 0x64e0093d00300145aa7003008b78018006a988edd043b576aab0b3db2016d00d66cfed713d27b5a001276800196545c8b5465a3eed516a0886249b9ea67b3b4c480003c32ca8b91c9b645aa623b75a474969ab216aea7093, 0xb556af118432d56ead25a99da16401d81acc89ac8b409e83114e31e2da36ed6b1d406d0d00a323bee3f5300300007ac0d91b17538b2d1644cdab6c49c71f6b7531179e8002d4dbab1745aa764dd236442de9203a00d3dae0, 0xc76e471659c6836ead25a9cbb96d1fa05cbd8c6d7b1c6c6d4d9605ac7b9846e84207e7a2dedf6854c50350030001a87286a001824f25aba9d4598354fb16d1190a99040d6db3934184c681f80003c0fcb2d8ba2d539aa32d, 0x427769c4c521ed77609b842cc70ca269c8666940001e0d40ceee213bb432c0580d04d7bc745f08851fc994122cc69608a157123daee9c35c226b4e4c628835a0cbdb3166240001e19609af8989820e340186a00000ea859e, 0x1d009af7df11975380680bb165958286a4260ccc4cf42a2e45aa0fbb556af11c7db744dcf5454ac2cf449d9047f2d33fcb809ab91da08404c0000f033426854d2c2976104aa65dd1df04e56a8f786b104d4839e80000f215, 0xb228ff3fb4d09aed2fe02f0bf70465800a9d4598354fb161a99b0cbb3d688350002a353a8b306a9f62ed59e466d8259359eb204e1afca1c66b3305b63196002a751660d53ec5b536456409cca112767acee3c5321a80001e, 0x7683ec0002601a9d8f8dda196e02290f6bbae106580003d772ed151722d519696a08809806a760167c0744c72c2b876b5f11971d8d5d0f8a06a06580003c0cd09951722d5311dba65a5aad5daaa9c4dcf5454ac2cf435590, 0x5342ef4d202d33226032de44f6f4c480003c32ca8b916a8cb4b5044c47692dd5abb5562cb2b05a2d538131f11d114a3b1373d5152b0b3db216449ce9147e8073fb28d24d370704d5342ef4d2022e322584ade80f6f40960c, 0x3131d8d5a8f8a111e0ad8cbf7151134e749498e900cb0005aad5965b1753849e0e9ce9962a00003c32c7dc88940048a8b916a988ed25bab576aaa751660d62c131f11d04dcf5454ac2cf435590b224e748a3fcfeca34934d, 0x538ca1939799fc0000698b01286cfe44abd77b260c145051500001e1f71f2085f1312001179f04260ce3fc118a43ec0001e04c0353b165b1602e8b54e3e23a0a8b916a8cb4b50441963ee44010025282a21b198e755d9126, 0x8217c4935ecdad15170c823623da5541198f28358a8f9993faa859ec76e4522248c58a8ece5236836e8ac23fa412514b1580014652224400007aff165b1745aa735465b6aad5e232d56ead4e7948b480aa41e46a8c9a1a9a, 0x4ec02cf89f01d0854ac296025282a21b17b31089348f71b2a801c42000078f84118394214b00003c85419ddd822585708f698c5600001e016034131f0196562ed833822696840cb000078130cb31285406a762ca02cf89f0, 0xa2c036c5b064ec32ef85eb884545c8b5465b6aad5e232d56ead20448ec4dcf556167b642c8939d228fd00e7f650c8b4934dc1ca693d1b01769ef4d171d4f6f57de14be6ec97cc0652eb86630cb00007865debbdd7c01300d, 0x31a80d4934391e00013276196a545c69d884988981fccdb54a2100003c0993b0cb52b99cf80e898cec9004c18ff21ef7937a88284c5e3b7b6d52ee478b5588dc056167b6eac823f69a06d45a5d9a11080001e04c7c47454e, 0x7b06ac8d1c76eef5add85da2b6f67f68e8892749324f82973cda2880f903c8c000015454765dbbbd071d3172cd2efe7f0000143b2f7bb24004c92a4447ada38e39181f85ca0f51613e4600035465b6ab165aec6c162355a8, 0x5481f2eaca89dd4752255700002b14dbbbdd7beed9e4d79542cf62c2d0aeaef5154a93f818e8e8c127694c142b346ee9dfb4110e63000008e01403a89a52000050ecbdd7beeddad3c9af061936b6d696d0629ba1778ce118]
private def sub_c_0_5 : List Nat := [0xb5baf061d9665e462f75efbb78cc9b5b6683742ef1bc3186ac8d1c76ef6ec2edbd8c155eae047828896e7dc95bc3a6a73e2cd6ae34ebf58c0002dec0fb7c1f0da55c0016f6cf5506c782da9e2924d16612159af4ece4edc0, 0x6a78a6dddbdab970ae2571a44ba43e1b4ae2000055506a611f14dbbbdd7beeddded6eadab7926aafb5928d71001adef75efbb70510ee174410a63e68eade00005168aa0d4ecf62c3c8c9ac9629c82cb0d7620cbf681b1e0b, 0xd6e715102b6945208fe576000ba43e1b4aea000055dbb5b541a9e29b24cb2cf62c683681b1e0bc6664d9c8dbba1779bbdbb0bb6f6b8decadf03ce007c628e34925710016f6f75dbb8411ee2414ade896915cf5d35bc00550, 0x57d73ee4ae01d362df1e69d3ba8a0c0e90016f6eb575af746e93af5b895ec0000a335542cf62cbf682354c394b3330fb57b0007db08d453ec000488725b8e19c300001577af299a8297b314abab76176ded5cb85712bad22, 0x230f305c89f8302e40029b4690608c00001564aa835365967b161e464d8a7209ae6838832fda06c782f199936736b75e0c3b2ccbc9b5b62d1742ef5dbbdf7b8761188c15c6f299a911050935ecaece39c33b1d1d274acd7b, 0x57577addabe4f8dddc0dcfb93a38a9124bca669981b71728d109a17420f049c669468000a8d4ea2d6acf2609682c9ac8138659284c9acd672d9cd713800002ae85de231051e0842468002f8e6993b62d7011800002ae85de, 0x60ae21dc89f7100000529bb7b73ee4adea9dac0e3b26ba0aeaef05d5eb5e13e5c484849291527badadce2e10bf6ada514608729466ca8c51800124a62895180006b0b9f03ef6af5536000051aec58d04c9b39b5b88314dd0, 0x6e6ed04fc60000b783a1b472a000055d0bbd53a02d38cd2e560c04c710000055ecbe36f49b5b6b3d82ea862c64c5a2e85deb9f727582dea9d9a54da8ca70e229d5c24b29f09240572b0602628c0015384f1f880b014005c6, 0x5757c6f65fe7c37d6ba9c751855ae251ca457175b9c556d28a3dc743f84c03d3791442fe43b970a0140003110a01400000ab7b7b2ba936b6d742ef4a84f8e18922585eae20ab4600e9459d63b4d445580000ab5b742ef395, 0xba748a775c5dab48d46000015712916b756d716ef5d077b6f6d6aba7c37d4e39c50b51ee3a07abaade4ab5d6a4f842fd8fe7803f80058a0e561dd715600002ade9c9aa167b161e464d64b14e4135d6b59c8dbb2ccbcb45d0, 0x5eae205a111a64535e0430d381400056c29a5340000aba177afdbc08602d05a000014e2109d506a7a3ae82babbd7c02047fa36822fdc177807d84d28c71000005550ba177a0a040a377ede041f3ec2694638800033f4c546, 0xbbc142f2b777c2176f5dec77a2d088d3229af021869c0a000005168b25542cf3536598b0f2326c539071065fb40d8f059aeb5baf061d9626d6db198e93928d2deb41326cbd8e5d0bbc141de9528cd7d6ba85a7823fa54386, 0xcbf681b1e0bc6664d9c8dbd7830c9b5b6b2c5a2e85de1d27251a5bd0a0669bbbe10ba11ef640f77a700923140a000005168b25542cf3536598b0f2326c539071065fb40d8f059aeb5baf061d9626d6db198e93928d18e5d0, 0x77c2e11a0000157faf6126be2a14cd5bdba177aeddee8f9a393e4fe0ba11e2cc0f2b21f1d98fe0003a6eddefbdd1f20868e1d2000055d0575779dee8e2486765f0e900002aa835365967b161e464d64b14e4135d6b5a0e20, 0xbd88d2eddee9111f2f2d15d1d31d3e5570ba8d00000abd849ae85de33baae08bd9a2a8d00000a24d7c6e82bad1c490cecbb97d7c0ce8000157415d19a50a3a4935ecbfc3fa843d9cd29511a68e2492f87f000015742ef42d, 0xaee8d00030f5b81c84882c4a0e0c1600001565acf550b40d8f05b53ba177ade8fe4683a6f8429d1ce205a11151f0c0a6d320bb5e1c3381848bd43e527b883f8005dbbdf1f1c400001567aa8353b40d8f058feba177af8926, 0xba17793e124d1ce1b1496833ae0474df050a2d01651b5a016526cbb058002a859ec58bd61902cbe52ed1a05a058002de5bdc015cab9dc04695e68e522a4ebd96d5d3af97275852c5eb5fe9a3835f08d00057eafae0c00574, 0x38f22223dda4a931c74800bdce2028000015541a9b2cb3d8b0f2326b258a7209aeb5ad071065fb40d8f05e33326ce46debc18765997b1c2d1742ef050b356358a0feb76af93e5cfd1c0b2f738805800005550b3d8b0f2326, 0x70600005629b776f42858dba177a3e5f156416ae79b4380f0423a25910e040000a0a163714dd057577874ed28f97c47f5bbb7aac82d1b437870223bc176495023cc733a000055f1ba1778e7abeb7a169b78fe00002af299a, 0xc826b9a0993673882e82bab76176deb81bb484eee47f7075d6ae1ab50aa8654156b8948ae2adad6e1fce5ab629ae1af8ed64a24c2ee9c58f71d03d2e76f94a85e2ff5210f8ab000015742ef0b47810c088e9c70c0016e4a5, 0xbb91266885a75c00005050bbd1f20a0febcae200000a0a0aeaef5f124d1f109c7f50abfdbe2a0245301be0000154460b9f698033d6206c6f800173a8f5fe00316354d7ada2dd590c16d8d738000145a02858db2479193629, 0x2d02d07dc108f97c45a0000145a3161e464d64b14e4135d8818e341326ce4ce850b1b6b461d9665eae8ab37c168669428fe8ff1f1098b400002aef5d00a0dbc92629168e1888aa024453489b88d1eebb4e0b40018a4f25da, 0x24c419fc1f63020025021376367b05bb63e27c0e78fe57c9624edd67b2499283e7a46bd6e2981a443f80018143f70ee0548a648b6fdc1f302002f847f42773ee4a804f32767d2ad2ac003149f0822e3823dbb0bb5707d800, 0x57d6f6ba8fe0bb2a2e2522b8ab68e594d30346c2027d7660b0000e43e27c2e98df794604005eb57d6f6ba8ab45f7c23fca04261407259ec16ed9d88401fc6047f00057c960c0d1ba4ebd6e21810007c4f80dfbf6dc9e004a, 0x3e28bc28476be0e0474ddc428f9c74800b1a702ba8b4001541a9b2cb3d8b0f2326b258a7209aeb5ad071065fb40d8f05e33326ce46debc18765997936b6d6958e16845e0b1e98ab1c8c640e58d1697c2f5c7f4272807d956, 0xc40c7051b19b1a30c9b5b62d08be545c4a5348ae2adad6e72d3b14d3024468d8e94403eef80fe1d2000d5aff88eec8b0a5d9983f800550b3d8b2860fb88f318c61fc90e3ec0059ec1680137b831f6002d6e291b664d8cd8d, 0x99a3f8005da24c0a9c68fb0018a6dd85daa167b161e464d64b209aeb5ad04c9b391b78818e0a36336f45a40fb1a30c9b5b62d07c3471241d2726f799cadf110930e9001a3b14dbbaa167b161e464d904d75ad68264d9c8db, 0x1d2001a9e29b776f6c932cc58d04c9b39338675e999c00055a2219d000d4f14dbb951712916b74ed7142eada39703cf81c9bb77bef719cade49a226d65487f2554ee3ec6700005a5646d0ab000bb97aef641c71b0c8095d5, 0xb258a7209aeb5ad071065fb40d8f05e33326ce46db1c8d20b1a20a36336375e0c3b4a071abd9665e4dadb1683e27c2dd85db7a2d25440fb894a6915c55b43a4e58fb1fc558ce2429dca81622a4794ffae9ddbadf46e4e959, 0x84948a8e527ba77ede561030226c5ab7720c26c0058d35d6b7106293e0af8dbdcfb9273d6f24d020e02a719d8cc2e73499c0016d8f838e1fcaf912dbd16903e8e222b883f80058a0e561dce0fe00154196353b3d8b0f2326, 0xc525a0f89f076c2d5bb9cf302a212c51bbbaec42d02a93b144acc662b2002cf60bc527c4f822876c9645a9cfbbaa21d882a8a37b2331c00008bcf83803dd11dd919dbd91985a8001465a04da225eaed84d8003e27c2bc5c4, 0x1fda384ddbd57c6dee7dc939f7d93f81070085e0a0b923007000550b3d8b0f23262d18a4d75add7830c9b0db3278818e0a36323f89268eb1b6940e59665f6db058b433826e079c0b8948ae2ada396534ac81044a73c4d800, 0x88aba54d49a8a33c88937ba787aa44fd91f5400e62cb2197b14dba6b19154882c001648b41f0aa1679a9b2cc5879314b4164d904d7620b5b97d8e5a0d78d8e348c326d82ed2db6c6664d9c8db058d5da20a3632072c68e9, 0xbf7521e043091edb0223286144e49bd610580005f9ab764925ef8a3000078a8d50b3d8ec0e137b218c5989718d0aae60c7cbb426c0001e8851485f9ab04c9d865a952a399c5c69d3e2b85313ddcdaf7c083b291131eeddd7, 0x2522109dd7c3c3f80001e8f82e509ac28ff300d58bf4ba969ef8e900007a3e213baf2845c80003d1da5dc52be2c284d80019799c5c69d04c7c4f80e852a9da211ab8a40b04db54b556af11da4147306f7df1a1f51488dd3, 0xac2cf6dd590b224e72c23f40359b3fb28644d370729f360a61206542e374a2b2c05089252d6e39980487480003c26d248a3cdb1fc4d80003c7c04d8441d2aac7f4528fe6323410dd372dd98b532e226c0001ebe30c0954cc, 0x5b2916ad4a3c6d1a82c3d44d879f1323f2b6d0ca6800c772a5aa1fdb54cf48c00003d312f7a13bafa3f0f09a26f2171dca93fad519edaa1fc0000f02c1e8b66add5a19603145abbccfa741368e26f8ee54b5465a112d5623, 0xd3a6ac51959146000a88cbd3a09874159aa167b1d81c26f642346312e2cc4ac80003c0b15d8f419799f4e8261d0d5196daab5788edd1ff472cf49bc68b19838a6c76615148ac800aa0d5311dbab54cb6c0d91b26d007a2bb, 0xb759611fad369b950160000583d0a78cb018a2f338e81473f5502c45850cc934c11724dc8c48206976c5180003c0b07a14f19603145e67171a74745f15570cd5012a2273107f4162304dc51c7f3199b4aca49146000658b8, 0x4c7c0f88cbd3a2e33382c42a26e085fecd228e08c1d8a47e209e6d04c0000f012940ae0ab8a300007819dd782307546ae613600065e67171a74130e80580307a2bb516b66ad55b1364dc74e3b146d51545aac46d86b0b3d, 0xcb62998d0b90016a6dd0fcda8f749712f9538b32db54638c6b2f0c26a63080001eb525bed25ba22c45f2edad6a829ad5c89186c9c290c17a4c09234aeb236cc5c800620148290008570b62909b00007aed1268200b00001e, 0x1840000f1f004c2e60842942776e2948dbae034059a51720000f02c42a7c4f8026be37b2ff09b1f99a6a751601b62cb2a762ddb5add5a4b52b84981fc2aaf66eec821d82f07b41198f28358b90173b51ee8c225c4be44ca9, 0x1fc0000f4880257c49347c98e4dc224a91d200006a763e28bcf83808a43d8615dd1d17c4934828a83a0003803e28be2900d4ec3d8615dd0166c4f80cbd650590013098c3a0005443f862e0faa025444e268cb00058570cc6, 0x57d7d8cddcf76a938df8100240cdd2bd9be57bef70505f2ae50e48295e9dcc080049498e9016f0018edaa5aac47586dd590b2359b4d691d245640001e1d32225001204d1f2551375418ee54c156a811147daa9952359e9f9, 0x7c517ab2380b7a8b2b8771284329c00007c517d4ea754e15c305b8d286e3ac237274a381c0000042a21b2d6fac1d552257d2a2e21a5000169595d9338002c9623b7564f2d34cacd604c93141b76b6c71f13e16f6f9dbb, 0x324c506dda9b5a479940c463a604ce2d23e20400901b363639969b0b7e696552c45407c2dd85d951705e51c0ba6a92991c00007c4080123620ce5022f0bb2a2e2522b8ab6b5ba1d3969d8ea9c0bb216ae7caa5d8b1e909c0, 0xa64bd6bc5c484949cfe800b7f604c93141b76b453d8e1127795f61681ebd4ef0009400480811e3e28bcf85cfb92b7aa72b89434eca1b737980dcef3dd3bc00019968b2407326d666a988edd399b27969a06266996dd92581, 0x58480250c68d4469400592039936b3354c4764da0626b74e672d34c5a56dd92168b026498a0dbb536b48f328188c74c0dbf65a6c2c71f13e0040090330366c4ce1a5954700cd8893bc7f5138890007c4f82a0588dc830862, 0xb1638f89f019ea81621a5b76176545c1b88f2ae8d22ba7adc3fd3258e18a989cd5d86c4e01de1421880058a7787780058a718700002c454033cf8a2f3e066db920d71c184312be0894c8fed78b95749d55368487b97bc47, 0x5bc696a753aa711c2e33053a571ce0000d6eb48f8a2f3e1774d899c34b2a8fe18b9451c0eb19c000029db9a50002240e64db26d02c9354c4789ab35ba73396adbb242d0d32c099262836ed4dad23cca06231d3036fd969b0, 0x68189add399cb4d3169581324c506dda9b5a479940c463a606dfdaa0b0cb4d8334402d0edbd8e3e36ec2eca8b83712e8d22b8ab68e59c0a924449025eba63d601cf5bb6381239c93800016958e45e7c0ce1cd38b73ee4ab2, 0xc4001a656657c77ad5343c4764ed491e651638f8a5739aeaaee9b1338a25d8d22b87712562f5c297564899c00164da05bfc476a48f328b1da609051c1ea95ce6ddd1ea000f89f0bdf7c42d36f3bc002c964daccd5311d93, 0xc422400592038d5311da9b75936c9b40b55599ccd8165a5a0f8a2f3e163b2d6266996dc2c324324c506ddad23cca0d80c4668c7500b433036fc4486238066cef20d71caf8220f533985a0799e5eaea8f7447765112f6466, 0x490072c86318b8c4d9885d2e2dddb78e4daaf1cb7800016034956114bb086281301ea0000f00b1d1220091f117259406a76a88040d88febdeab874ca045e754a882698f328ac9378fe6ad47c478a105486dfb2df28d98971, 0x26f1fd47ccc2558460b8e90000787400d4ec594058b92a27c517c8802004a50544362754748febdeab8448449524de3f9ab51e3d62841592733098113bf62f0b7d509461609eb5465a6342cdaa928224004a93e27c316354, 0x66ae0b793795211263cca4925bc0001e8f9878b780003d22245dd71d20000680b4ec3a044ddabb7770749615c3b5af896f7086a05e3db1120013b22f3e06ae87c503505bc0001e1120cd09dda1d002c5ca2f3e131c224a9, 0x8fcaaccd80003d148131f1700ae246ca0401a389be3b952d5196844b5588e65d6167b6ead2249b216449ca01cb08feb367f651839a6e1b3605c72d654b5a5c228ac0b9eed4df85fc18a6ccd8001122e4f88261d2040094a0, 0x426633489b02e39680d992d250b184a2d4b4cdd1e42633d42555ac290267e24dec84150ce09bdbf749e8ddc4bf8959da88900079ecb9dcb8cc16e399e00007a3fcfa426aae3e19c000078b7b801122e4f8826bbaae0cdc7c, 0x336000056b52de0000f452712e00136b191a4dcfc2b8952584224cb1720000f0263e08bc5c9511125bdc0452336048b099cd1c4df1dca96a8cb4225aac4732eb0b3db75691249f825b642c89394028fe46d66644ca30734d, 0x3d83d9651d99047f30d0a13d80025022d585298e08009406310045270009b47137c772a5aa32d0896ab11ccbac2cf6dd1f8b204e500a3faccc899460e69a6c0b881b3250b184eb866e8f25a50933c7000001e8205bf34c2d, 0x3362e40001e3373e23e45242775e4699b000ac15599c9f3148cd80003c224130b91d2040090330d10409bca908931e652491720000f0268a42e509dd791a2e4004521120985cca0336701559ec1720029d889401280e080c, 0x1fc0000f0273371f1581ff8fa04812ca09151fd4799b000078cdc7cbe2ac0138507131487b47f9408b4f60ef91507f4e54c786fccff8005c230a69144317058f600003c84eee0338fb1487b47f56051dc519b000224130b9, 0x2c23fa290891720340599b04c4de5495908932d0a00003c3fa293897002245c80d01666c13068915040cfe9c26ef72549594ba112659ff0000785c96501603444c8802004812d440d06c477c8a8430434e54c288f007f5ef, 0x42776af8dfe282b876b1441acf6cd418bce11494797a068b101a00003c2245c80d01666cb28261fce02290f63fe049d821405904358b8e2de26dc25f1bd855272a1c54ea8e9002c0003f0b2ca92b37f336c6e22c870001ff, 0xb75692d55abb1826cfc92e06a282b5b456e75a82431879b0945409b001464d989b0000b2f8026952564224cb1120000f0261122e40680bb16594cd82c42776c198349e84df1db54b5588d9edba46522e46c52058002ee5db, 0x677aef71511124de3fab027e0b636ab321a26e5bb13c58cc72db542e3681a9b6358c79305b26d798d553641512842e782d000078165f004c84e46dd701644c86b80713774b08892a2ec2c596560a0cecf044b42d5196ccb, 0x1364de54959112110b0cca05a0000f03342704e08c121360000f02cbe009909c8dbae02c06ddabd77b9c03891ed7757082d82651cb31c318426b4e1441ad065ed98b05a0000f380713774b082cbe009909c8dbae02c06d16, 0xb48274ac000aa0072c865e69d6eb2b0fe000aacd8ac29542e4003b20592a4448443989244d80003c0b2f8026427236eb80d05a7c1179f14ed1fcac137952564448442c37766538005a0000f02cbe009909c8dbae0cc16c7d, 0xbaa19db1580003d16cd5b45f7baf8354d3f88f162d1b75690a6c090b11a89e8a998c2f421bc717a000165f004c8bdc01f1bdd7adec89b26f3e9559267647c0a882d4ec3da631fc173524679110372aafdbc01fcd5311dba, 0xbd77b9f04501fa511e1be822666c0000b0123675d3e03360000f02cbe08bdc01f1bdd7adec89b26f1d82247f94009a7d1267647c0a882d4934ef369580183d0d89d229f07c955fb17b5400e62cb2197b14e31b756762e645, 0x6a80707f590cbc8eb14e31b756daceb13b419146036226c7e40022f4ec3d8611b3000079c01f145e7c01682cbd77baf83d924c26c9bc7f319280ac00d0169d87b19b36307d5011390af934e158000ec8fe0a131666c05926, 0xb3ac4d98a7d1ae5c68dbe1ba77ec6f8e479e2f400592acd541692d1d41a7cfc8001e8b651782d0597c2551f998c7fdaa0bdc584989ecf00862f4002bb1e95400e62cb2197b14dbab3b9154f1ff0003d16cd5aab65352362c, 0xb556e99ee5847eb4da6e543fe002c85661e8b66add5a6a964711a6bb75a4b488d7000078165f02b06cc7a14f5b2034061617007c51795105b7aef702626f1fe3b4fa0888b5612ab17ab44fcab7d3e072c865ec538c5a149d, 0x9b42f80053bd447e3368be0000791782cbdd7c0ac1613663d15dad917b8ee5489b6a8cb4225aab5788e3b56167b6ead259027235cffa01accca26360ed222f8d81718018505e800b215987a2d9ab4aed53e3b952d52c8e22, 0x732651612e20001302cbe02f45f4a9088224ac9619945600001e3e28bcf815126f1fe3b4fa940112458bea9d45ac596560cc14a1064599a7ea801c1fd8b2c865e4670f314e316856daceb1318034c9b3736c40c42f9fa, 0x2b209c0001e0160345e82d0597aef75f002004812ca07b226c9bc7f5604fdcf9580000781302cbe02f85e9f82e21125493704f1f40902557009c0001e917236500be000078165f004c2f45f4a9088560b89f8917236500bd, 0x712e005e82d0597aef75f004c034059652b03d844937936ac2f8c7f9f463116aac3fef647799b83f086a608900030aa1acbbf7480ff80004ee25c002cbd77b84d8897b25844480003c2f4130272b11f49bca9112110b0cca, 0x3c0b4165ebbdd7c0130bd04ee01c48892b04df1dca9136d50223d9b5588cb0d6167b6ea65d9047e7e1a6c8d036700e0827000705559c1000078ac6a213c7e15c66d0251fe4dab02b00000f48d8fd28155c9b2b00000f027, 0x546a9e900260000780580dbd77b8340ef83953210bf33f862ccdbdb17a0000f1472344caff16f2cc04812d44363084a21192611404d80003c85444c8d8265bc090255702240001e400288c64a02df0b47e66b25af7c44800, 0x9c16d5004d0305e80005966ac802d0000b01382c001540cac0c04c0b00059b04d63e06598b1c09c0001e04c0b2f85eebd60b413a151120340596513704e1698c9408b54b6b817aec20e41171d7c4aa0f6936f110e0c2, 0x79c4b80bbaae1179f08a48512492d83b2805197b83d99e9e00c362a2cb341542a001c0389571148ffcc590c8010a000712e034e8b87ba7fc00623b756ad0265ac1c70000592b1f92a06565c4f586d3ad353c91663158, 0x265149aa623b756a85ccf743c8e4ba5d2934c04ba000b0a5d0ba000940aad650f6a892f51e23c00121e0b5f047800099452444031650f64c53191d000492e25c025a3625991019fd38f7111000712e02eec15d957b9eca20, 0x94028e0f11a474f74dca3c0183d15d8d73625996cd5bab45d10f42128a5199eb4c47e514001f0c476ead521e473ac1ceb3d5d61202f85d00e8780001e712e02ee951146ae1734a083c46a9da3a7ba6e51e0f45b2aec061ff, 0xccae1dc17400007ae92c0b9f725673ccbe617edeb735bcc1cb000003c546c8c526a87c0a2812366519c70f45761202fdfc5b201403d5a5da5140000a2c05180001e45e7c0a8b89700d5311da9b756a95c5dd42b4ed7341d, 0x369180001e3f0e3cbd836427280b7cb487e2351ec4047a0018803606c0000f1f045f314fc48683b2811e0008a4e25c02002c25ed5c23a000e25c05d46ee17f0661643c0000f1f0712e029dae679a58167dc957f859e6256, 0x98a9acfc18c7ea9b00044797c66135800712e0311da453a2ef4ebcd8ca7c12800003d88d93b89701692d5a3d53a2ede69f07610495c41e969281250008a4e011d23c47b3146ca462f775f5109e036f7e1123d00084e506b8, 0x4943f334e6b25af74091614d931627a9d9ec795379b3d6eaec6bce35309280001e92409acdc659c44deebc1c4de00096e6b45e9436c81b4d8000056be4a000311b27613149c024a26e1112823a4d8ac117c628ca6e525000, 0xb576a81359b14ec5410e26ca8529943092e8879b2a4a5a374937a154284dc22249607144ba00045f148b09b357635d424c64de001aa623b53646dd5a465b642b3692380b571365429409acd93464ec26d53658a4e25c05ab, 0xb224d3163897016a81359b28ac48ba34dd04cfd1f9831ca4319e8b16ef6f42f85d42b03cba0000f8fe90a800620118588b100161c3958a50e2c5c28b1000d5311dbab2159b48d91b53a489a62cb48cb4e01456248bd6ab80, 0x14e84154da962393c80062020841000014500a0000cdd078a021f83a50000452712e00dce9dd459adf0ddb1d85c90f3f58344ca093d877c1110f00003d280ea04477e5bd0f0006a988ed4dbab48cb6c8566d23a48e02d5, 0x712e014ee6779a7c1d814180e06d3ea84000b0955a494b53a53e80003cd5311dbab2159b48e2cb23149c4b8004d66dbb84843cf887e17217027a9dbe12f7770de5ec144751bc84477ae3dc69407600d81aa494f21d9fda79, 0xb9a9db8950ea21d828d79aa3400452712e00b0a56c2cbc6700663c0dcdf6dfc51a00155d3b712e02eebdd0366e4e92c28daa200001e5ccaadc01f84fa049d841d26f26e315dc50e001c4b80bba9f40da7d000b9955d3b, 0xb7e9356f52260fadee3aca5c2764dcc4a51a001aa623b53646dd5a465b642b3692380b5741315c4d950a5026b364d193b093616a9b2821712e02b5d6ab5692a9dae6598b3e8a5c9508a34f82bf580f35e63aa3c0175f69e0, 0x712ec15c1f08a524b4ee6b4745ee62ca0d70a34001603e0ec143a882c00000f2e6a7774ae6452712e01e696050ea20b0a8d5e495a8a5bdb88b3adfd22d6eb287b0c21b291a053ba0da5800001e024aaee7dc976a0bededc4, 0xac09fce953a0000f49e83a4dd4d80003d645aa623b536ead232db2159b491c05aba098ae26ca8e25c01f07617740d9b11dea3524a5ac06a62f7ea17fcf674e6ca51a001c4b80bbad50134489d3b2962273806a6000380, 0xb8f1949bc1ccd2f351e84f47a0001359b6a93894de6b4d99bee384f4d800229389700ae22669dcd65ed4dca053e001c01f825aa6c0903353006d4c0004b47e124c52712e02ee8683623bd4ec1f531282f7c867b2a2f65298, 0x57085096a6c56f2191e18c26e112239e0000e25c069d17171df683556e0000f2002652860f1374d80000f354c476a6c8e54294cb41359bd244d193b093616aac8365b75692b31c05aae25c05ab530a7c091614d975f5109e, 0x5ab642b33897016aededc4a456fd7487c69b73eec993203838808006a988ed4dbab48cb6c856604c2bb491c05ab6449a452712e02d556bad566d890e5ba8c5410e826cac9f131b0613950a51e0ba458146a3d45eb455ea6f, 0xab756937bb05717755b8c762a48480b286124040001e6a8cb6c8e23b49642b36923809bdd85aa04d66c80aeb76b831b2b3f51aa1d4410100007a4f49b556adc0001e2a2e25c038e090404a35dd0d10713780003d88ed4dba, 0x79652a98cb27b512c7000078a8b54c476a6dd5a465b642b302615da48e02d5712e02d5d9b571774342b783831d8ae82d064859bb28612a3543a88572001aa623b48cb6c856604c2bb491c0b22e25c05abb37adc7a2d9, 0xb7aae537800015abd5c8000153553780003c545aa623b48cb6c856604c2bb491c0b23149c4b80b5766c808f6572ec0a326fb7b7147dac7184e11672b0bdd7ad9445d242c548080065ad50d82e104d66c61384561852782ce, 0x65b642b3692380b574128851aa7d4f80003ce01c4ab8b21a9c638e51878798bdad8c46b4dcb6567f19543a885720000f1516a988ed232db21598130aed24702d4d912696aab5d6ab756ad943276b8486ea315d86c5d379ad, 0xb7569196d90acda47491c05aba094fa7d51aa60a280003cd5311da9b7569196d90acc09857692380b55c4b80b555aeb559b3c0544a2901025280198a35709bd84ab962ba0b4181b66ea7c96a2283c40400354c476a6dd5a4, 0x2c27811153b5cc58167a84599452e4a56c2cbc67006646cdce9c5fc28a001aa623b75642b3691b236a749134624396d5026ba8d9596d9b64ec24a2bb0b487016ab15c4da0b1623d49488800026b36a1d4c1e0000d5311da9, 0x732d486f5d463c560006298a456080d666a65140032d6a9642b362c2e89e480945b5e40400354c476a6c8dbab48cb6c8566d23a48e02d5268c4872e8262b89b2a14a04d66eea3276136a9b2821c58404f3c527136aca2bb0, 0x28a0031dd9eaa16eb2de5e638d4c5682c001148d98f45b35695d80d2c28bdc4b80c520b223945aa167b1dc0c6a78b0133682c0ddc2f8310bb830028075da014006292b163c80d9eb3b8c455b132c000314ac66a7542c0d66, 0x916eee8e164440000f3802e8aae315dc3c126cf00007000481981b1dee24d89b9d9467f4e3dc4b4a226f1e000007a293808cba775166b93c5ee50174000078091f08a4e25c0550c7607206151b3809a0e16f0597b27f3e1, 0x576bb6e53aa38470800522b87702c9b403e28be399c43c46a0c5d01be17ba43b7a40063021a6ba50112f046a3c4000e25811e8aed6ce76ab4789769e3628ea853e503c4000d39c41e95696c9c4000078f8389701075c72b8, 0x1649aa1f1a47504d0dee086de8d080026f934e449cb5b64da0592acc7c4f11e35807f4b6c719fe684d08006eeea8759e300166e5bc7c08976a5d9e20007c1c7593680836915c33c5772f5c788f9405c05994ee3da91d5a, 0x45e70ae2ada34b9da8e5f35d8684f71c494491cfed9b3c51daf81a100111e223b23fa002de937b25936b359365ad50f89a1ba749d1b1e23c67f638cff346684001f145f7c2f737abc11a8220298ed112cca36000c3814829, 0x892a50899e20000af701de000e01449e338800311b285a07c4f85efbe2dbef95f8784c26f251bbf6f021c69c16f524e1000c9b64da0592acc684ef5bdbe77d8d08003e0e389be4db26d01069c85a3272d6b991b564996b54, 0xb896fe3898200007326d93680901cc86239036ac9354c476a6dd566b02cb4b41f13e0835c71373436fedead0be6af9b016dca44d454982650c63281c23891e0ef4440884f4f15f846c5a0001f13e0f261c36c46c00150207, 0x680e25c0623b74608090330482e4d95443c7adc245bbb7b712dfd22342001732ab3c07e5179f0b2559ad5b40712e01111512d0122dddbdc2d712dfdd1a45774d2824304b08c100045f6ada0151088188b41fd0916eceb5bd, 0x2c3936c9b40481149c4b8094284cc646888fa7735c7e47811206c6a6ef832e8e1642ce2cf000003cc0dc4b805717750a4a10489252d18c8b11a0e91c4000079c4b800252815c4a138400326daaac36481359b3c07e6b35ab, 0x4a6ed6e8e123c0002c864db26d02291b31e8b66ad80d2c28bc1335429b6aab09f998c9d635665342710e200003c8bce1590c9b64da01f08a4e25c01c43c1a884f1f87c511b36c7f81a111c75bbbf9746e09c4000079179c4, 0x51716a7ec0d4ea60b329e00000b5c4b80c76070a2d9cbb7770163e128a000c6005b2078013d9aaa009a06027000078c6005b2084e291b31e8b66ad2bb2c204917c4728b936c9b99680712c964aacb5854f2d298c9171b3d4, 0x712e02c859a7c401f1d81c0596700380003d642cd4523663d16cd5a5767c326c0db26e642234071d6eefe5d1b7c85aae5cf406641769c800f9182435400e0000f5926a9936c9b408a51fc16ca1c3d4ed732c288906924e67, 0x8a48bc13c7f28b936c9b40b020b4d98f45b356c0680c2c2049c4b80b247e5aa32d3889acde11a3c1a884f0077c50345718263d996ea007000078b0a2f385149c4b80bafa884f1f889f9b6739bc8fe01cb03e2b3665403800, 0x4d40e498b1e62837b3b9c4b38b2221907214241ba907000b72741c400161498931000c381c83900007aed5d7889878e100003d640a2e4db54d52b2d936800b5c4b80d3f02606bd4938dddf085eba3a16eda163040000f590, 0xacab4a6302d3049162390723441c0001e8a46cc7a22f04f1fec814500f584f9161c9b6a9aa5655a531b5bd93a16e6416ad9ab4aec06b8970070883b777c3744b96127c487883800ac36ab323543e5935ccd93b02b6606dd4]
private def sub_c_0_6 : List Nat := [0xe014b01bc234f84b93e2d3ba8b35c1a00a0000f45245e09e3f82d3663d006961712e02c8145c9a01eb0daa3e4d52b2ad298c41cde1b960711e9da457c50340380003d148d98f445e09e3fd9028a01eb09f22c3936d5354, 0x818d4dac65b6d01742fe45c1957060686b4ac94d790700128f1602d000e25c05eebd6f8413800712e02eea2f3e11480680b1d03d93b1b1bdd42065c8794107d5012a227215ee69c00e0000f22f8a4e25c01b301a09e3f82d, 0x94002f5c4d234e8b509df178926ef61652a887151aa7a407100022d94084ef845251f240c10009408bf5c1450008bdc4b8004e3a0839b9606f8a9d90a00009c74380712ddf149f07c25c9f166b43cefb18da72a2c4c16b29, 0x7d953077868842fccfe18b7c07880001e0168b6502132cb62c06bb05c3071c75f174d26de26b89a46a0611c483a7831db54b5588d9edba464710002a354e78314d666a6a9554d403c000153aa3548aa29f9e000007806ae1, 0x7d0358935f12cb62e8b0261f85b8aa5a92aa8732eb54b376a93982d25d5af36d6a22efa4da2a30871ca91ad92a8002c59652dd6a6d25ba1f94588b564cda4b897e31c6d6c600d906c637730a1c00002d1698c1448010980d, 0x94084e0e5f193603405a2d7881a2041a7701815504172a9075625ec33efa256b8e2de63051200b1659582826b3cd52cddaac475aedd5a4ad48c85033d77f9b5518ae314fa603c0b5ba212e53af5e85540000d5897b00599f, 0x14562cb2b0562728c168c5cb6d51b73bf7e1671240d3723432830844380000f4a0426710f141cbe326c0680b45af103440834ee0302aa082e550b7945144800b2955952c4e5182d18b96daa3bfb3834dc8cc52aa0000f1e2, 0xb1745aa70262aa56551a1cb3c98ed0b54a416e939ad05ba8d56f5cabb37543e4eca47715775302aa0000f1552b3281099c43c5072f8c9b01a02d16bc40d1020d3b80c0aa820b9545897b0cfbe817835a569459a4499c716f, 0x941075622a071c84cb798c14562cb2b0504cd5196d9bb5588d399e7b5f6e9190a067aefd518ae794f45c5884a36ebd6eaf4b948700001e38878a502138397c64d80d0168b5e206881069dc060554105caa41d28b34893165, 0x47e5246eac064263ee5216686b7423d1b82e820aa80003c712502132de02d168a2b16034131e28397c6f6068936f11c040834ea816260582e67df44ad2a9074aad96439542cf63132d642b20a06a6c71df8ad2a80000f596, 0x14545aa73062cb62c134a9c626582ed90b77590aab5465ba7f26c0db565a966636b50dba85203106858aa80003d45aa75bbb7ab7ae7d90952174f800b45b28109965b1609aa801cc178b1a9b2c639671b1b413c9882d4e61, 0x5988711ac1dd4c4591100003cd52d5581b235842ed66b776f41359b42d766e107cb8948ae2ada43872cfeaa44380035ba1c48e10f6b21c00002b70a1c00007acb00b45a84c069544ed280f841cbe249a2a4aa540e38b7945, 0xd23a4b4d590b576a805945400596c5d4ec1cc5500ea714e4319eb446556b4d6cc5676b311e00003cd5311dba65b6bed500b45a84c06a769407c20e5f124d152555ec71c514c6165b1745aa7581acd646ddd610c56f4e42de, 0x62eca2628a71770191100003d280aa1f071c7c4e200b28a8028b54e60d62ecb155b3cd5196dabc4679ed7dbab5288b26d90b23a442fe9203ba69891c05aa8f31365c69ad305394a59f019944c51765540059ec9b64711dba, 0xacda1b138d5478002c0d9e63c8f2d231fb3e8f000581b2364ea758ba2c4106adad5fadaac90c46a88f00064d6a988edd5a9b48cb748e92380b56c8e9ab200b6d556bad56ac0594540145aa7306b1789b2e34d698648a52cf, 0x23a002d4da4b74d52d55ab67ad15a9864c4b642c8b8fd005459d91d6242a46264cca8ca0a511d000262d6da9b496e86a629c4ed4daa3610436ab403456760448ee4c6422a4d6b1d6868106a000a9d62e8b23c2043530e5ad, 0x1ccf8c6a8006a988edd02db576a9969f10165150058b2cac168b54e60d936c8e910bfa4b4d222c1c805954c59b4350244071aa000b2d4eb174587e59e47988add5a41404106adad1308046a11d1a80008ed8fb2ad4cf4628, 0xc18302d6b2f9b404dfb8d5000078aa80b45a84c069544ed280f841cbe249a2a4aabd8e38e214531828ac5d16a9c099aa59bb556af1182dad76ead25a9ad4356c0d66b236eda05bd5bc8711aa03cb429a0eb18b5ac747e117, 0x878de6fab22466212f00401cced9dadbda377a48e800a345387300003d28109d16a9cc18b2d8b388550f838e2aa356a859ec7797716331626176ce5a02dcd05c881c1fd076c865e0be9a519e296d0d09915b642c2031711e, 0x166086aa2d94084f1d93723b20e4daa0be305ea19e223a0000f59eaa18b1a080b304354a8b91c7728109a2d9217aef718c14562cb2b05a2d538131f00383fa0bd90cbc59afde29c62da0cadba100cc58996e1569a60c441, 0xb208051fc473a959b3fe0e69a4e4575d4cb4c898901f23a000f89f0c476a6d5d16a9cc18b2d8b26e9ac2202dd3f8b0b563159960492e368d44f6c84c5bd57824e12fb7b4fa1d95400002d16ca0906a820bbb03c45380001e, 0xd5311da9b496ead5daa04d66d9695131880254d6167a112c820147f11cea566cff839a693915d7532d32262407caa8000166086a95128a8b65018c40084c1349023ad5196d9bb556af11dbab496a4a71549535859e844, 0x662c4ed016e1802ad34c18b4ade591233c5d6d8d7936294cbdb11c4d35380481768823f8005878d67100000d4ec7c08e80b304354a2ca0318801098266a8cb53995526e55135c140897c49362c8a91aa415e24ea9dea1154, 0xc598ef02d8b2cac16c865ec538c4cadba100c4ed016e156a9a1e5f55ea1028d9c4000ec0f115400002cc10d52a25165018c144802c596560b45aa730604c7c0aa550b3d8edc881c1fd8b09bd90cbcd0714e3132b6e840645, 0x46f6a62a033bd780218594960080100003d2807f2130166086ae3b26f26ef8d50b3d8b0a8b91c0a474a2a2d318800130f227507efd9c4b34d4d964473c98a539326c82493103576382aefa84208149ce200003c3caa859e, 0x2ab6ab119374d61134fe2c2d40b5666360b11aad41e798a80cc69934d0d0cad8fe000078059821aa51516ca031880109965b174588e99fd383fb029541e44e8e235465a5549bc9b4d77c42241fd3f8b0b512a5998da355a8, 0xbe2d5e0f8ab1def84f65eb0040000f550b3d8b31db8970145aa71e4b3ad4ec865ec62656dd331627683228ab69c301bba69b4b83342b22b7b8b96f1afb9ea25530e80bf7aeae11d00002cc10d528a63100165b17459aa32d, 0x1aa001c4b80bba8bcf84522b0582c780d016008740f64ec6c6f7487a1032c6a80003c02c06826426800c64a045a514c10d52a2009c03891ec3faa859ec778b09bb4123ada193590c83669a981c65988223954936c70925ef, 0x8186325063bac364ed5340cc808cce47cd3aaae340230000781340c712e02eec52bd799dec88908808dea5e00576f6fb0e80460017b60d76a3a00001e712e0002ddd45f148850d504d1fc28476819282d384452c62444e67, 0x1bd9decad9c3d0c8cc9e432b74ede5dbb57c73c1180003c19566bb82b600326d9368160606b5415c6858f665ba84280001e45e7c10018c94111c2241c83b9a47f000c760701659c0a00000f389701776290268fe1423b592, 0xcb319062338001c03038d0850e92494b5160c480000ee25c05dd45f1487b27698c988fe214904aac8500003c356c8389700016eea2f3e0ae011850c9b036c0d937323f9a04a15cc42ac9565ac36ab32621ba85258f314, 0xb776f47f4a1a76b99f13bed3a878a8c1a3384c89e90a0f9ade914a8b88014000d5700e2402807046ddedddbd7ac09ec82b8bba8bcf82003183f88500cd6e6c4c4d3b556b99613e277c748a8c81d38f70ce13d4861f2910fe, 0xb0960106d12a1b441201e736d45d83bad310690ee115a70e802292391906056110277145eb48449892c798d27e81140001e04728109c1c83b9a46a800d44278fc66d0460000f38000ae2403ab845e7c2290d5b2008c13b77, 0xa50dd90c99937529c9d2ad2211dc22800a31466c3b10622c3d6e07212283686d1035a79cdb03010c21c45d1e5d2b78df53a08ab81d3dd6a694d5802faa540c000519b1157eb02dc0e424587518b0b61eb6583abb61ac1589, 0x36c635b30850c146e8fe055ac9c127045a0621dbb3d50fa905ff8ce1a35282280061cc3d88d5fb0d582c1d5da3eb7c3886f2fa664dd4a7274ab48847710e0028c519adb46ab6072b0d582c1d5dadd47d6fd1b5ad8156bdf8, 0xa3747c032d64e14750c87d116664878878284ec03000a321c848d60b08b72c4580b0d5768c5855acdd9d38afc0ab806693ba2f0521c8e72a6531df08b0015b5875190e4c4587d18b09602b70716a60f86f3160ded00c9b38, 0xc0b40dbb07da3ab5831ac9a8d4829b93e0fcbaa1c3a42ba18c0056ca35582c3582abf60ec255d5af4716f97d33243cdd490999050c31f42204ee3ad458eeb0c4380061d61ec4519a30c4587d60b0d60ec255da2543688055, 0xdec58bc20e48083686b66326ce02ae2131ad24a5830b7c11a460aca254409a9e736c46eb757008a01817572ae6b5d38d1c49c21c318ca2770e33409615f242661f4259514030000e4c468cd1861f612aeb0e1236168e071, 0xac1612c0072620c3e86ae9a38b616bd48b7c11a8906f0e2d982ab5307c0b842d1da689826b8b380632b02b760821727e02e0016168c588a3361d8830f6235b58751aad9612aed86ac1602c155f0e2d4c1f03d1bcc78d6b40, 0x326ce0c6a4069252cf39b641c0f58f50d41a0c2df0469182b0032e937d4716c02ea3e1043051d0f6ba1d38060001c98830e61f46a8cadc5d34716c6056ec1043dcfca3b48d5a2dba1d4c177041000c46c456cb0f4668d30e, 0x426e25c03e2cda3221aa4962cc7b20193c7c79cc68c6406722ca34ac636b403044580ea958e0c431712dedd1b7f146915ebd6e42817000a30c4588587ad946a8cb0e61eb703909135a1c5a9b400ded982ae2107c3798b178, 0xb54c8e065816b4e6747340acb28109b89700110ea0c886ac598f6403278f8f398d18c80ce45946956b4030245809687d3aa7f0862e88300000785e9f01aa54402937c768bcaad8fac36a991c0cb02d69cce8e68159650200, 0x3baac742e0cb900c0000bd00a7c06ae8e26e8bf1d955b1ed0206565940e25c002e2e40c2d3899d3f0256949c18c179bbbe1b7aac42d07cb886969102e0002f40f02ea76801178b8cde924b91f01aa54402937c76556c7d61, 0xa441f017000bdd7beedd50b03646c9b4045e7c35ba761ed2081f1fedac0f80000a4e80f80001e17b8eec7d61b54c8e065816b4e65a056500ae006443562cc7b20193c7c79cc68c6ba880ce45946958c6d680635ab02473aa, 0x7a92a7428deacaac58b15bb900c0001f06a79342868e77c0f80001e17a0ba2969dd45234dc96020e0c0000bd00a8bcf8389701280118d52a24df4763b2ab63e06561b036a9ad02e373a74183777c287958e0c07c266e25bd, 0xb039cc3000017aac560baa0b800048b183cecf1858dd08c00028158c9b9cec08450003f05c09ea765ec2080003c2f41700545e7c229389701a775166b91b21a9d830b200f9ccd50b0364f39b406eeef90f5bb26ed4194e9f, 0x81832333e3bac3606c9b9962cc7ab2daa86ad006017832631872e64c807219c0464076bc4e1acb5ad28d685c79a18f42e0cb7b85ae45d109b775dc4895bc180000bd358e25c03aa6e6a182688db90fbaf98630000f828158, 0x7c411413592c77032c0c35b263218b17868064ce464aac2ce0d605c63c31ad509c69509edd56573230072846b5b6bed3e40cc87c0303cd5708e0095d200cb003000017a079c0030713148170417c4014f806004d236c964a, 0x17ae00183898a40b820be200a8bc22826b2592a060c8c77586c0d93732c598f565b550d5a00c02f064c630e5cc9900e433808d69c4e1acb5ad282e0605cc4b76a21400cb012bbaac2d8300280017ae000283071314817041, 0x16a6dd5a4b1e0981635465b642b3691d247016ad91c5231d54821d04c5671e26ca8b3e27cf63ca0b80058f04d64314d9eb3b8c455b1300e0022900501a01cd98050002f6293897000b8180417c4016c858f2c009802800, 0x700d5196daac476ead223f3287024c33d93e64d6660e0609602e0005b919c1800017b642c7d6604c03570961b16595828f601745802c527005badd5a4b520b348d916a8cb74969ab547036c8c205d194a114367ad311f82e, 0xc80c1b9a5805f73edeade0600005ed8f00ed5311da9b74cb4130aed25642b35a4380b56d5591c52ec0b2d8ba2d53802b897008fcca05c326cf567e0e0c80c1b9a5805f73edeade0c00000f0bdb2163eb3629024596c5805, 0x43a098a860c4d9f72a5d4294b3db2b27798a6f37137464e41c7343106a72700300015998ae830c00005e82e00f63c1335415da4b11da9b74cb6c8d90acd8a5d8165b1745aa7005712e023286069b950a52cf6519604c1b0, 0xb2159b1658b2cac168b54e60c02c0282e06035050063280c48a882e00002b600630000781758f00ed5311da9b74cb4130aed25642b35a4380b56c8e9a2698b2d556bad400b1496176004a8b54e60c596c58058a4e24180c7, 0xb555aeb56292c345aa7312cfb9f8a88603bb838a30c7b5acaade8dc98ab78ddab08c618c0001e00f63c1335415da4ac8e23b524d2c86297600494dc1dcfe546ea3120600000f007b2363c1335415da4b4d623b524d2d25ba, 0xd25a6b11da9268cb6c8566b48702dd5aa0058a4b0bb0b1659582d16a9cc1802c527120c05023268618eea327612a71e6cc59c0544a386d7200c00001e17b63c03b54c476a6dd32d04c2bb49590acd690e02d5b23a689a62c, 0xc077463dad1b8d302e00f00163c03b54b5409ac8165b1775072b65042b301800005d63c03b54c476a6dd32d04c2bb49590acd690e02d5a2d14818117b5a03c6eb4cc9c8fd8a8631ca03c000bd03c0b803d91b1e099aa0ae, 0x79a964238006a6e01c4c526ee5ec2389f9e6f31d804700007acf60baa18b261d060249655305c0002f5c4b80bb7771f082e001642c7d6604d45aa7007b22d5196daac478b05756bb75692d4e92ad47009a2d505c03c1867d, 0x2a01700001e2a2e471d937aa167b1634100562cb2b05a2d539830266d0c9ac86412a5669a981c6586bb105adcbec72d016ed78d8e348c3c16472cb63365e64d3433959a171c03898a411cbd8ab1c827dab92488a049d82a6, 0xb843bc3443c84353031800aa167b161513c8d4ec863166397b1ddbab40d3934b22c5d675898abc8a6549b965b1602c06d16a9ce01c48f623addc09544c19a14d8dbd5bd73d44dca5babde8dd364107bee005c9321700051a, 0xaa167b1659032b62cb2e5eb745bb18b1315618f1dda060a02dbbddd36217ee149b1df30d53605878ab3043e1a37b290407d00162cb2b05a2d539f64188788cce85b66725283d800b165958280b01a04012833a88ddcd885f, 0x181694a8b31c77681a72696458b8d7b2fb5a04dfb9526242aec59652dc655c893760b45aa73060160366d0630f61f4f8cad1de1a261e050c81fa1e54c786b104d69c9061ec0001ea2d53ae10f8768c8119936b6c1f80001e, 0x3c9675a9d90cbd8c4cadba662c4ed016ec8a2ada70c04d36959162e35ecbc2e07b024ec23c4188788cc18db676aed89b14a5ead89903394ac746dea23aeb03c2380004d542cf62c68211c2e1e4b3ad4ec863162797add645, 0x7c2e56ae0ec0fc20c3f0000e4e1c3f000b1ed5311da4b756aac8566c52596c5d16042c5567acccb4d319ea3f0fa000b2d9ec7611f189420b8c4c3d8000c834db685c00007aa859ec58d071dd8b2cac168b54e04c545c8847, 0x65a24c17daac478b2dedbab497f16f691b9fa483ee9a3801fa7010c42b03c41af17741ec000bd700e2407b77b2163eb36292c345aa73068a4202ceb58b7564596893bf8352b5e91d4e0bdf156ad25a5edee9acfa6ee701dd, 0x4e0b83d9bcbd9ac85098b7c03b07ebc025444def00f0002f40782e0f6e01c4b7704f63cb081201a3d8058058a4f86f7c629ca4fc611e02b35666287b0002f40f38071203dbbd8f005642b36292c345aa73068a41eec8b54, 0xacb6ab42b5a68086306203b7b6fa07b590f96cf0987b0000785e82e76004af641c37809c0780d5c25847b00b8a4e2401047d64d505098bb54f82b08fd26ef00f0922226f783d80017a035709617603d805c5271363c0100f, 0x27e3083f07b0001f8f063bac2d52d507e00007ac940c36b8eeb0d9373374713e7f680863232030fc0005e82e04e035709611ec6f2f607bbde3b30b8a1316f803d80017a07817380712ddc0787bb250331dd61b0364dccdd1, 0x13422c0001e0f603dd801201a3d805c5210b0704393f0fc30843800bd97c402b8094c612368870000789be8ec77585a9b40b55606e8b54cc886064203c80214000bd01e0347b00b00b149c4b8004eddc1707b7c37be314e5, 0x160162938910f26d585efbe230a0e1441ac54445966bf62581300208e3adaa40dce02b8245fc088f0a8dae813e6f2238480002f5ed829bb027c005928198eeb0d81ba36ab42b5aa67832e053212c002f8def760049e041f, 0x81964b1dd65b1745aa72cd59f89c5600003c2f409048762ec1c707b01e58405805712e00130476a856206e4db542b822581ac2c7b39c9b5617bc4585a0b311efd913a4c6f0703e410e0000f0bd0f603c06ae12c2ec0090f6, 0x2b17502d31e5a032a905235b2328005191c4328000c8554f1c5980003c21c56012760121c7151b258ec07d61b54c8f2540c732302c9b40acb6043dd16a9cc1802b8086a3218b31ec8064c72a0308ced6d6a573bb1dc23000, 0xbf603c0001e17a21c5600f81964da0399b258eeb0daac43605ad5652cb62f25299024ec02438e2a2ec43d80d5c23d805d4e00b149c4b805617bef888b2fe3089511328835859c659f4562ea0ca2921698a3c67bc76c07800, 0x3f8f726325d0900015813f7881180000d1ed148b0ae101f76909ddc08d319581478944673800f00003eee5db42776806ae11ec02e29389288359ed98bce0598e189ad390642300003cec00900b00ae242438e08d26c4580f, 0x3cb10136b119065ca8bcf19a00319409b4e31865800c77992d55616cb64043800b247803d80000a03405b8970003eee9b108c1a07b4520915308c93019734a438480000140680b712e0007ddd362118778681ed14a10d25, 0x71203cd8ddd788b10240ef0d051210d449361ec43e3b316359e18ec3f9495ee25d7c06f2240f6bdd0cc234d28a433425ba571b83299685717586e22a918e4e5e70cd0018ec65829a40b646688709749815591ce656066800, 0x53832de82a0f96461ad0234c822658cd000c381903200007802b8970003eee80d0163bc341b1788b10241448435124d87b19662c6b3c31d87f292bdc4baf80de44819ae49beb7f0534828de1919a0005e81e00a035c000b, 0xbc40a43e591a6540b428cd0001ef194a9b4e6d46700003c2f40280d70002dc480f363775e22c40903bc341448435124d87b10e7931d98b1acf0c761fca4af712ebe03791207b5ee866596a7452196334196794b6e49bec53, 0xa03c7786801a120a20d6786120000bd03c0140680b712e0007ddd362118778681ed149e22c40905106b421a4af0ea21fc316f72f70ec83f26e6925d867049f01bc8901ef1d8873c8335bbbd6c196f46767908904dc68fb, 0x1ae000580501e3bdc4ddd0d06c4a24213167f06b048d39b291048a19b7bcb2d8ba2d53868b7a6e3832deadebb26d0692dd76627cc889f0014828de191a4002cf5e005346d1a05b057934688000154906700019b7bdc000b, 0x7017742469c914034779b10d0880a2421336468231fc3173486b3b204e3f466d16a9cc18b2c52b3c27f32087b57648130ae1a2e41c682908600e902d959703a91890b8742a9385b13e0005e8057001109bc451a20005e81e, 0x17a27c242c400ae0007868713774059b11de034a2421a8907c670d6d39228138cdbde3dac905904d4816caa788a34f1604315d6c1e38d3000099aa02c4896721f0d300007b1d8cb9531fec7c0d1a40005e81e00ae240780b, 0x862bad7cc522d48c6a3d1b8a2404755400600069313b258c4cb026b21036a802cc17681b18d30002f40f00d00a02dc4b8001f774d88461de1a0a24213f862e69048d3922813eca8a427c695921a63b9c6e2c08ed504f800, 0x18e1f46880017a07807b8001601477b893621a02469c44114806ddd08d228139448427f0c5cd213e37c69ac4a8907c670327240a73c9654b714e22d9eba666c8d0d6765b287e8cdbdf62d82d921a2a9c1335465ae4001beb, 0x98c7f00180017a03dc000b00a3bdc49b10d01234e22076577645027d94b106680d08c596c5c52289086a21fc31666e0fcd219c27c6f8d3b3d9e41925b88ae48018d1b1f928565615332e801800b3d62ea73549db6aa62d61, 0x13e002a80486a62b424000b3d8ed8e0c509000001805712e0007a14a76aad613dd37274a36832000e01c49b100a3bc340034929691069c33ef700780000b149c4b8001a02c7b00fbba1a0779b108c1216269c440ec801c85, 0xd1cdfb1dd8f818322b0b40b02c5ad563e63cc8c6318d6943340000570112260deb19c0005e8320183d802b800d0e26ee8038a5319311303f8850ffc16250aac13c6213e098e6592196224220cd00000cb05900919cf26d81, 0x23163eb0896b54ec61b17f11600043e3b1e8b66adabb4ea09ac7e4aac2a786880019b1487b0c219c0005e81e006016293897017755c03201806c7b0cd7648009904190f510fe2b719d7bd55bd9429218dc92d7c507936151, 0x2620e61ab4018c38cbc2c66e3910bfdaf78e0e4000bd03c00c02aab2e97c4670f419aec0095dcbd70709b94f1a30584588b0002f40f0cd76004af8ddc838e246700c1177ec7a14f0060155597426f8eca8deb5b2586294c6, 0xb55032c08873c8d02eadf2a0348813de0bf0322dee401d080c6f80017b63dc00058c570ccbd078da67c4580017a3387a2d9ab6334b080300b149c4b80bdf7c555974116f844f826b2563e060c8c7634465d81b26c598f4c6, 0x70118845d9226e0986a89f0820b9df41ccd222c00003c7622c80b54ac36a84580017a21cf263b700016312d976004ac7e4a819585ccdaa11748c6fba51337f3065d14d56faae5cf4a6d67231af65c22c000bd03d8eec7d61, 0xbd926e0e1371160000f0bd0723387a2d9ab4aef5b80c19a585d80120060162938970131845ddcbd77b0dcc9b905070a8937d1c53f1d918b1f032b0d01b550daf93b1132215229d47c41044280017a079d801200601629389, 0x7016489b82613ef84761727c59addf3bf824334000bd07200c02b801ec344060f454e0c8ba012760aac45c6210a0005e81e00601629389700334093b019c0e4428d1b2409845c6226e27c6a82e083071df6690720000f5dc, 0xb18866e3b1bf63eb0daa819604439e4681929d8012712259bbb8e74a3221a95162d900bc63e40664cf3bb575495d4346fa361f1680960018ec019016a9586d50df0000e4018057000ca2400c492b290a0ce0002f401b89, 0xfd37708a5a83331518e6a2ae1f80001e00714945a0898b234fc07e0002f6e9b8000b18866e3b1bf63eb0daa072aa86708571238a1f549d38128cfb7d8daf903f5db094002e9e3bb1f92955561b54a461f0e20000785eb80, 0x7600480184a2a23543f0e33f04b60e84a0002f40f111ba75201c8d628800d650ce2c2e0002c6219b8ec42c527133174e8b8ccf9b7373e271427c136b1818aa864151bf76058f3cf1c038c0001eba60e4a20035956a842c52, 0xb1f0315556512c1295dd5bab4aa169ac60940000f0bd700016310cd10e7906fd8f681031cce3bac36ab108ce760048252a0bf71b5c7113c1974742d45ab84502500017a078672e1072511c00058c43371d8dfb1f58555161, 0xc7632eb0b40732c5ad563e1170d9919e731a6f488ca70657f1433aa064000a8dd3bf6f3e19b6c1160000f04abb80e40280c1e8aec192d9024ec2add5a93622d5463b1bf89e065655a61f8000bd072015c046219b8ec670df, 0x7c427c13410b2563f2540c554320a8e8ec77585a039962cf1c45e3e2fe6f5d8d1bd0a1280001e17a2141c80300b149c4b80095772f5dec3721f9651441ad85cba5443f862e690417c427c13410b2563f2540c554320a8e8e, 0x6014192ab2e97c6f7839712e00a20d6094f8466e3b10e37cf258f818321a058162cc7a1a8c62f189f221e7b5e2ccbfab5bb0128000bd03c0e46b144006014192ab2e97c6f78858a4e25c05dcbd66e4945443f862e69041, 0x8445142083901e585efa493f04b52d41accea2e6000f0000e62900306451420b8970003dee80f0000c89fab0006015c01b93a51b41c80017a00c02839064aacba04a1e8aed6caa7ab756b1d8df55103313d655a60c8000bd, 0x76480013413983648a8dfb2883883f00017a03c88dd3a915141913f560015c046219b1b46fd8f8181281cd81938caed69d70fc0005ed50006e25c0627d3e0e5f121e094002c0d501903198f0390000c89f9471b2ac001c52, 0x56000c02b897001f813b7705cf88859b9d4487a4dca619b1b7193506532a6d3e3bd0a614d01d3095596594fd002004005840020040001e01e0307b111a920c8a38d95600162907ebb97acde5ecc2e42cfe0a131726df009f, 0x560e25c0592b1f92b1dd615236a8170277c2de67edec0dcaab0bce43f80b8000bdb1f032c9b40b0364b1db800640162900300210523213a765d05c09f1900e61a88962cd28a8978c7c6341700017a0780780c1ec4441913f, 0x60005ec5200a00c192b01b24fc0780c1ec0047e0b813d4ec209002e88e90998c941298170263cc27c66a9b04f7b0dcc92c2e988c5be00020005ec520060042098c4262e07e53b474014ba17201e0307b111a920c89f8d9, 0x3e017dc71950c600c00003723542cf62c6838eec5d16a9cd4c0e32c3c98a59364135d882d6e5fb41af1b18c3c1765b19b2f3269a19ccc359a0140001e72211ea859ec598eec596560a049d838e0630f0b7142b7541b2f01c, 0x3e2179df5bd1403aa0f3bdbfc04c0001eaa167b164c3a0c04818b8e01e0000f047aa167b16341c7745aa73062cb62c13391006016c865ec538c5b45bab3acc589da02dd9146034eb4a9a59162e35f6b5978137ef3682e4c3, 0x6838ec0158b2cac168b54e04c00ece5bab496a72ee5bcbd82c54a3fc636bd8e59a6a6cb1b1e203c8b331ee613d05246eb19642c9d8d18f686a64d6334d34884079f10bc04d3e5bd1f84582eade42af8ae7c0f39a00c0001e, 0xb496e801dab93004c620a663a80ce0027000596c5d16538a65a181300000cb2d8ba2d5391333612603c000032cb62ed52996a99280280000354001c0c006002cf0260060b2ce005b218a718d9d6262ac0180008f542cf62c, 0x8811cf23583d76a023800b1753a8b306a9ea6419357b0211c0058ba2ca72a7306a9ea67363360d2d4ec7d90b22d5196b3f05d6e2d4b2268a52906654064002d53586a7642d059f6cad714d1b06c9694a58ddc380b800623, 0x64438226d0b45b46c8609c78d63125aa6460c800151a9d4598354fb16a642383226ecf506323b56d9ac7d90272d35915b8064002c5d4ea2cc1aa7a9997d11ecc8323c9675a9d8f6a8cb4cc03200162ea751660d53d4c951, 0xb7159f698326895a54d04dabcd0dcb203120d80239b0b4a3118f31d1b611c00592aa164ec0d9168080db054e09b59996db8c494598354fb16899b55a0b75692d4b2814c082d6b2423d6bd8c479128775b6b1417411c00151, 0x1bae598c5ad1202523cb6d3ba2e98a032001542c0d91b276a9b3592acccb6a751660d53ec59b0b4a2ec6231e18cdb5df03524efc8250001b362ea751660d53d828a2b27542c0d91681892178bf83489ad5366b252e2b332d, 0x4076d9a1b3e292c92ce5afb75691898a4064002c9d50b03645a05b8c490bc510bf83553a8b306a9f62d131e91b359f698320137fd82daaad6d9ac932d97011d3584a6d5682dd5a4b535a9942012f24d5adb246c0136d7921, 0x6978cf05b63b41692d48da6380fe153576b6a6419000a9d4598354fb16cd834b53b1f642c8b5465b6a8175a9c4ac89a294a419951a68470010bc510bf83553a8b550b0364ec8b40c496e1a3daa064d41abda7b24a6996b56, 0x7870845084a001456e73b479909ae10470003645154ea2cc1aa7d8bb3a0fec0a26b23285b313707e002ce8d9145539a9893b21285b293707e002178a217f06aa751660d53ec583208f67ad16c8b5679304b41b208331232c, 0x4262140032db1811e034073a0bce28cf67641f80018c23471ceb6bf72d2e0483d01d97fc7ebe40dc001e840a26418c0058cb1753d8280b0137fc23c0680e743674512266109304a0b8000058fd0137fc7600d78049cae5dd, 0x16c144986eb180343f5d012e3c65a3b4b84214459f31282425c4f64001b8002e46e884d16dfe2cd07c4a0008a25c1d94f6858bd04580009b4594d58b60d53d8280901a9512882f7bf3d9f05bdb7c240c59a83b49e972495, 0xcfa29d9bdaf4cc2ec2e0630dc51c36b740b80028b306b1753d9b0696a763daa32d05d6905dda95356a9b214ab223106eb1d4ccc8ac85ba67a8fda6b58ad75a9011b066a07ed69e8cfa29c26a32b70cded7b8f08817031809, 0x163ec5d4f60a18c370900db2e27b2000c6000058095c8dd10f95f1281b80058ba2cc1aa7b366a763daa5aa6b01a59682eb74cf51904db208fda6da9534d90a5322b70e3c2256bad5690625911bac75011b066a07ed69e8]
private def sub_c_0_7 : List Nat := [0x5c4dc9cb5807ecf6dd5a4650a6826a0147e2ec623640b9839a68dd4816b58e81f4ccc48238a705c002f5ddcb1ecb58ad8c6a96aac858ba9ec1404d1671e54422063144366ffca108e4ddf940680ed96ea1d091314cdd047, 0x153a8b306a9f62c510bf1b30be0d03283c54417550b0364d13591942d009bb66b54a65ad36a534d6592a0326acf99414b05c002178a2065078a88bf834366a751660d62c3561f270d4ec842e0d224daa32db2229650daa, 0x88acb5329986b72f23e1b050aa093dda58377285d8c42b8a29e683f001542c0d91b2753a8b306a9f62c049ea83ce3caf84d099075ad3526cc25ec932d064da9715a06c16a594135064002c0d503616945d8c477cc7863032, 0x153805a9708f7baf5a7a7b31b6de52c24c44cc214f84211c0000d3502f004a820173e27dcbfb3267f4e3b224d189ee1bc255845f042126011c00151a9d4598354fb1689aa8581b2364d8280901ad6ad53576cc112c94e6, 0x1e00e8b54e67b649aa32d0056af11dbab496a413b282f2c9d4d34314d96ad6ec36a602753117064002a751660d53ec5a2605c02c0480d06528558147574b160f49e12f456f2de74360fc239038f920acc9448c505af6009, 0x7866108c9307bc130003ec020a6c2380003c0c81f80f007606c9d91100e66b0dbab248fdaa002acc16062009402c7b536623bf6b40480003c03c01e4a6a8cb4015abc465aadd2016aad72c0809b23a9a4e1dfb5a0fc0001e, 0xa5b74d6cd230c60000f003c9b64748e92d35031aa5aa004cb68b54e60c21d9ea9a09a698256a75c99f4480ba81412800001b496e8058ef01a1a289d2f5881302e3c0bdc13000001a26b12453dc33e1700000104b2b702c1f, 0x780180dbb402c2340cb165958280f765936c8e91d25a6a7b44c0043bc344a10944ddc689b7210787d87a1202383193c0b7551e206a5881b82500000202c7780d0d1085f9d4478781437000b0a5ac350005a08d09e51b, 0x8e0000f40c00562c0196566c03c0580d0941a9584a126f07a0909b5360cc250000031225fdeb0d400001965b1602e8b54ebb5033268696a8cb6c8e56b545aadd5a4b52132b5e91c235ab491c026812919343654a71ae04a, 0x7e8ed0f89329c50a0420470000781758b00659404b361016a726d918180cadd23fb20d372a14ad23a4b4d03fb482ee8b29cd4e00807b05a9cc18239f045e7c650cb84d8f309bc0a83abcc0940708e00007847094049d829b, 0xfc0000504a09400250abad732782500017a07ac58032ca0259b0806b15aeb564db75a460632db5364749134a2c0c81fa9cd4f641aa5a4380b543067dd342ed1f80204c03d82d4e05c11c43b3709b752d7ae471e1101d3f6, 0x8e45e4966e0941349bb9010b38a6f6d971d2e04200900007b3740c004e4249003c9b641a6d91b1659582d16a9cc19179f1970215c7010024f744280003c7c42f884c2d018a30850002f44387e09ade02680018d75314e7f, 0x2cb62e8b00f532202dd23246a04c0780000792b6c354b5403c0001e01f62cb2b0500602e8b54e0640fd4e0098199359b0696b0099aa32d005642c8880ad76ead25a9ad48ff48ea7176d37496543804d34d0dd5ab6b43067d, 0xc476eb26e91b536ad9417964e00813005a2d5398300b560364a393f45f088bd0099c01b5c83792a37518900f0008bdd91614baa7404800006596c5d4e00a02407c0cc9acd9aa32db22202dd232d2209f4935c65401400593, 0x6245440980003d62c01b54c476ead5b5c3f603cb2a32930cb68b235b52ca32694a69864d8ad91d016434897964f6a9a1b3db4828001305284b303233b35b6b460b122a2db463ca42105da05b7412004c0000103c2f401b54, 0xb54d62d20a000401582d4e60c02c09ce0be06ac5fa8f816151bc8c788e111c85fe82459a180130002f40f58b006d5311dbab56d70fd80fc9ba46d4b282f2c9e8b2350040980296560a04e7b4c51206ac5fbba6f25daea390, 0x7ed7500980003c58401e92b20596c580b284b303233b35b6b460b122a2db463ca404e0c8000bd7649753746c3787b8eb45804e0005e81e00362c01b54c476ead5b5c3f603cb2a32930cb68b235b52ca32694a69864d8ae91, 0x5bcefdc11170e8de01900000207801b54c476a6d5b282f2c9ed5165b176e91951646ad0e4c33db482800132d04c01582d4e60d935ac6916b9644a51fbd00d30c9b1501e04cb0d679b40ca619f03e217e03a2871c54422312, 0x6280998e8aeacd53966e361400140583207e364a3a2f99211c2211777e0c8000d9844f7dd91614baa742380017a00daa005b1659582cf698a6ac5f8546f20fc0000103c2f6d6d16a9cb34029322c359e619f10bcfdade844, 0x2e05c000bd006d52d5165b1788edd232a2c8d5a1da41416a6d582665004ec0935b238d9b05b3b5ac74570324ca0d4efb780260005e813b0200daa623b536ad9417964f6a8b2d8bb748ca8b2356864d5b05a4b236ced69ad, 0xa2c8d5a18c363b6b5969b0b572619e8a0b5209b4d1fb25f645b0b1e3becd19735302e6b4f42cc26b1a9a203514ede18c673b5e0c8268d9da71a00b800b1659582d16a9cc19e83747a22402680017a51c8d468064002c0584, 0x60c3645fba2da759e17cc5284b322069f065642b333b3baeae2a84409b369ee8837d8041c706900007800805a2d53983012760e3a1d88309a00001e9fa2d539a9ac6d40b341900017a00daa623b4804c625aa2cb62edd232, 0x7645852eccc12800002d16a9cc1a704402642500000100b45aa730609a20e6d0930002f40f3ab7204684580017ae6dd43ec10a0005e80103c05c01b54c47692d5165b176e91951646ad0c098c3b5acb4d833d1416ac02d4e, 0x602ef828f0a902dd91614bb3304b0000021a40b8036a988ed25aa2cb62edd232a2c8d5a18131876b46232d3616ae4c33d14000805d4e284b334f832b216443ed66677a5cd69dd68829d8915110a22c49894be06ad47bdf, 0xd205c01b54c47690098c465a6c2d5165b176e91951646ad0c5000200a24ddd37423427dd7aa10d200000dab00b62cb2b05a2d5398300312c27e20090816f44b083b2a330c499f073624c001472653144f80000362cb2b05, 0x68604c61dad67a282d482600b539830940d245c49b789248bcf8e6f2c2f74081ee8d04dc22b8eb2027c2fd6680c1a4000bd00a594a109345e7c737961acef74f73e38d031c4f80000201405ed99879bcb08930000785e894, 0x6a9642c8d6628d8b0220a4000078b080904f2901380000201405c9213f37a618f22c32eb37bdf1b227c000bd00a8bcf8e6f2c359dee9ee7c71a06389f0014588b89f1280005e81e02e00daa623b496a8b2d8bb748ca8b235, 0x6d5311dbac9ba46d580200b62cb2b05a2d539831ab235b4e703908162405580017a00401b54b556af11da9b4804c62165b176e91951646ad0c61b1d26ad6326dad23c05e4c005a9cc1a30c55107368525fcb822940001e, 0x2c2786739bc8bc0c0000bd006d5311da9b7562ed20a0b545951933da2c8d5a18131876b40b8c463a1a49a91e62b9344a5ab6b15aeb514a65b838bc9b000402dbc09f06031d6667d6246b4a8b44116214138a515609c0001e, 0xbea1d0428003e07c5df0690002f40b8036a988ed20131896a8b2d8bb748ca8b23568630d8edad65a6c19e8a0b536ac05d4e0d25e48f13562b935ac590ad75a84a0273bb9f59d8e5598db49b8440607c4e4bf61d809c004e6, 0x10a0c09bcdc9733244280017a0c0f89c97ec3b0180000022f401b54c476aad5b58ad75aad2013188cb4b2d8bb748ca8b235687936c8e97a9c30ed68a002ecf41386413e7773e8e5b52250028440d330c093b0149814795bd, 0x81f48ae2ada5d872e90af812800000803c9a0168b54e60d30e6d2bfbe773edeade1160005e8036a988ed55ab6b15aeb55a4026310b2d8bb748ca8b235687936c8e9767a09c320171876b4505a965a01405d4e13e7773e8e5, 0x3c2f4b28036a96aac5e23b748c99e8270c805ed5c98a2c8d726b58b2164442b15d05899a608b024ec0b08a58f04dc224e75608be4dc44bb42140001e024ec0a338eb7b7f2df89f14a00254094b8827c0054ea2d6f56f5cf, 0xd8c7b8d3a6d8f42cc0000103c00daa5aa2cb62f11dba464cf49b885b036441386402f4591adab04c016a7306024ec0b0c78156112068ee07e1d117dbda0a3a0558000020785ebb00251e0b0ce75608be4dc44bb42ac00001, 0x22ef421dbd15e60c00000117a07855803b16595828176a988ed20131896e8505aa464cf41386400b30cf8c072a2216c0d910c40353b22f26ec7ab351646ad0c61b1d004cb41354e81b28c9e83f0e96f6dd85ea7cddef24a4, 0x40168b54e60c4cab3b9012c0ee850ab0002f4008036a988ed2013188216c0b1eb536a8b2d8bb748ca8b23568630d8e93567a09c32017b5a282d580560b5398300b2a24dc55cc33e08bcf8c07166110184e788c39499567, 0x560364a393f45e02605b902f411c4811788004c000bd2ca00daa5aab1788edd23267a09c3201765a04cd800560a2ae7b4c55446ac2a3af04e0000f030006216c0d912cad52d558bc476e91933d04e1900bda4026310505ab, 0xb496e8535abb0359b45591d40da86d8c463c0c0005abb5400cb2d8bac20c96602700000661c8402405c0001e00200daa623b53692dd5abb5400802d8b2cac168b54e60c02d19235140d0c098c41876b58e81710a4d418027, 0x7be7741900002600daa623b5200802d8ba2d538a1acf7ea0b99dbdf3ba0c80000103c04c01b54c476a6d25bab5600802d16a9cc18b280b56051c9f97a835b648b916b5a0b453030c9a03e7006d186ee99f2d401e001aa623, 0x4016c596560b45aa730698a09ec85666b1a46700321a8d7100b3d284190172e481624017000006d5311da4188cb4d8013b756aed500200a596c5d16a9d935ac590d241f46a1c0d4e30ed68326988fd9e942598fd41733b, 0xd2470036c1a28450d9eb4c47e03c000014ba585d95f051f33036800006d500281302e09c0782e06403c0001e006d5311dbab2159b48daab56d605f813004594190d46b825900ae467a1901900003c04c01b54c476ead5daa, 0x14a03c0000f45e1f4170036a809c1902e00004c01b54c476a6d25bab576a80132d00a59405d162641b64341a28450e54b3dd20d811f9c06981f400013006d5311da9b496ead500265a014b280ba2c05c1380fb204cab3691, 0x86004c000015604fd1797a064000078036a988edd590b2359b4d691d240b80001e02600daa623b53692dd5abb540099682601e8bc3e82e9420fc57045d25642c88c72695998ab583815ad6ad6ad041831367d6981f845937, 0xb25586d5621a2c04c9782700000daa40cb1ee67321e4acb648b2d8bc6cd6723265b66b22a381300000cb2d166a96af11da901e0b9a98270264b897e3601e0000f00101e5640980200a02cbddf051e0ca5093783d7fa09166, 0x45f9bcb083f9b79195888a71c5441380003c03ec7c0cb26d01018ac00b45aa730601680036d0a0769b5dd03f00162cb296e01f63e06593680e6401d92ac36ab10e4aa2c45c8b5ad6716d71302e00003ec7c0cb26d01cc803, 0x168009906d07f42b1b359c8c0eed9d957216b4a89e8115b041f80001f63e06593680e6401d92ac36ab10d6526ad67235b3b2b6b48f02e0000040f00fb1f032c9b4000764ab0daa7322b002d8b2cac14b702705c24e496d4, 0x10aee8bb9096e8214000910e4b71dd88500153ac5d16b27542c0d91680410815a4b2cc7d8a136b3e7a2db32f4061f4000bd07e03c8d42f7b111c6406d00007807d8f81964da039900764ab0daac43606b28ac00b45aa7306, 0x7e09e8b54e60cf40429ab7b111c6408b00000c07c0c84fa7ece03f04f64ac7d61b542b002d8b2cac1662c4106a2404288500007807d8f81964da0427b2a00ec9561b5567191993acae6710e9fb3e44b21ac80fac5854827, 0x62c0fc3698c3a911c6406d00000c07d8f81964da0427b2b64ab0daab38c8cc9b160da2b002d16a9cc18458bfa142143680017a00c07d8f81964da0427b2b64ab0daab38c8cc9b160dae6710d65d3f67c8933226ab203e8a8, 0x11603e0659315963c02d16a9cc1a8508510a0000f00301f03213e9f0da112c958fac36aace32304f64da00ac00b62cb2b05a2d5398300b427280c116fa151051f08b0002f40180fb1f032c9b4084f656c9561b5567191993, 0x2680d25dcfbb2bdadede00b80970293aa992b5e185c00000583354cc964ac7c0caca791ccb40a0a24f1b359c8c996d9ac8a8e24c0001e406971259dea4373d812f65d824691676126002e2ad9a454b6e0424af15e848800, 0x6a809aa26b24ee259573bd6d67c04b000003599aa5aabde600fc85db773c2f95d59513368ddd64359e67a8960017c6f7aa0588f004980003c0066180b1df45aa7306006596c580dbb41a049b54cc944ec7c0c3c8b11a0505, 0xa89ac8d40bc7c0294000013787c2090a5940008118ab734efd558b8908294000fccd64b7368ab00153209675ce0f80528000022f6f5a002c225a3c1f0c08ab8059b9082f884b00017a0040f1617ac801d9137bd8e36f5b77, 0x19fa600410c16335a6160d1ef7793e0bb0016eac0dab6a7a474958f65a8fdb4e26c1c812d4e2c03a60ed556bad5692a4808a8a31c72e7d6246b4a8dadd5e370618ffd92ca05d0000b308e960b3000006f61bcbd62960a4a0, 0xc4c4992482ac1d6f5020ba1765458910c1623368a82f4aced45d0006a7a600400bd5d35ae860d5ed80466800b74d4f48e924088fdb498324163d96da9b4833f4c549011517568bbcfa6b6d6eaf1ff35a614b3bbd0705d800, 0x9e22ec00581b756a45d59ecbd8cad135365879330321174002d4da4b022e9aa58fb44d4d961e4c52c84a481dc56d44d70ba0016a6dd58101002ed55abc58d4eb5e55b1f64348d6a65acfda6e923068fc0e9206d2d2a1a682, 0x69c2e800581c4595b4fda2c47671918cfd30639a9b2c6c76f2de9e4c5382d90ebcd7ad3f1a996c8264cc832f6722eee78cd19d3b8026d517600067e98a8d74ef9042a003380024f50130066800b02d4f148cfd30af97b256, 0xb53692dd5aab2752501935686ca11f9b016e16100b34344f71bedd116e0005db53b5679314b5a64367ad128c19cb9f5ee61b5252466800b1f642c8d6669b9785ddbacac2ec0034e6c48145d800b022eb11656d3e2eec865e, 0x19f51ae9d22b8b48c21cff01061f328b7c47692a2d485245b6dd562402255b50dd63b6a6b314947ec9194121b5fa4ca8d4945d78806471bd90408f8ce1e12d5deab6b9d12c67000a3482867000d3151ae9d4809751549623, 0x24d041e06c42c4e84670000362e866d506a988ed2593176d02a2e9852833ea35d3a45716918439ff52332a922dacb68e00830e2deb15baa928044ab6a1bb6b4671d73b0cd04a8000362e8668bbb26d02a835465ba614a51c, 0xb75692d4dc5a4610e7f987ccaa4af104b2da5245bd6212ad0f2d23014cc74548c4648ca0a8dafd264a4670b662868a38dec820ef7625ce2c4e8425800b5a020c3d93a8a3388a3dc6fb7446700001061c674579be338003f8, 0xb5b638d69af628ccd9a6c1114546d78b718c2c42f5039851bb06dce4aae7458800bd71923128057d73c5b800b2633f4c4ff9800ac4a8000362e85d8cdb26d02a80cfd3151ae9d48a92022a280b6a8cb6b3294b5588e8e522, 0xac3a62a3647522254205aa6b5782de8b140788467808ba025c5850398529b06af636fac1da9cf629b04670dba8f29d2a8ce001461030ce00164da0550b25586d5621bd75274c546c8ea45ad0cf0118d9ace4618672350627, 0x12a101ad5e0b7a2c49aa03bd77b804545d3e72350627b1c339f08b7b5b6cc7f8db68cc518f6261506dc6409279318aef0b7001a7cf4333d830d4c9dba68c5f05b8b700006c5d0cdaa02ece458e09789f4fea0b26d02a4d92, 0x6b564da00081cb753280ce670272d7b4a64631b124625756ed5f47f76a87c67000b5402005e263d0c8d95c352a36be312baba177addcfa7cae75732868563380001b1743345dd9368154025d92ac36ab10d49d3151b23a91, 0xd3151948daa19e023480ddb5a5f067097b1d898f43e1646cd2e80b0b5f30a37503ba2955d500800164da0203a93542c9561d3151b23a91b5433c04598670f86d7dd012e2c191cc2a07892e8a5776a25c00427aa02eeb0daa, 0x1b60200001b174336a80bb09764ab0daa6b55274c546c8ea444ade0b7a10005e67bd77baf859368030058a0316e37a13b1663c02251858139899a4d9412f6b46700800109edd5501bcc798b0bbb26d0101e47b2558460549, 0xb8170ee160da6a2540001e17a0049bdec71a6f2f5d666a80984b0a51d8364514b977a7c20954cce11415387b5502ce404fb73e9cea291101152247e790960000d8ba176336a804bb2591c045a4b4b69b2159fd4b89d6431f, 0x3c2f49bdec71b7adbbb54b56d4eb304b5c24c0fe3d682c91c4b5ef12b6eede87ca452a2e204b0002f40f0264ef7b1c6deb6ef6ada9d66680ef4f80958476f706df61657c93ad23cca9ce4501b12c00000b5397e0ae914fc, 0x2f40f0017c23b2f75ef6ef6ada0353c080481d068890e35d902b12b3f2e2adad6e91d0ee0dc2f6f4d40bc7c0469b7078aac1ea91dd34e6446450960002f400937bd812c069b97c45c85c09ea76105deca03e121025800, 0x3e11ab32844b7ee3adedbb162002f75efbb720a609fc29a2c000380bdd7beed8a529a3d8fe48214a002a8581b2364da01ebbdd7beedb2d6a87c4f86d6895304069aa5713c2f913d0890720ee6914a0005e9727c4efb35897, 0x14b0788bed4096002a85926a97baf7ddbb03646c9b403d6296440b04ee2c53a8b3ab7b585280048f76ef7550b03646c9b403d7222c93544ef5993ae761644f5d8a45b76176a01cbcf378a660b3001542c0d91b26d00f5d66, 0x14a35734b7b77e2c00000d004b8625119ce02940000117a7c412e058461f1cd5f513e0005e81e6a96ada9d66c476a6dd13704cddc25be112c7c0fc85db776f44bd4ea2c03405d8b004b784dcfe7ac27c3e575ce376493235, 0xbd8e69c6ab00f22caf92da55142d3ba75a47996e9dc34e77ce935035482cc0001e17a005685bd2dedbb02dab6a7599a0026bea1e4595f2056b69540b056142d3ba75a47996e9dc34e77ce935035482cc0001e2df121d841c, 0x3eb24402000002078f8825c0ad52d5b53accd0311da4b756a89bdebbd83c9cd38d76016611dbd4697da8dc911d0bdae9aa347ef51018a6d60c747ccb19e47d45b80003c005d10252dedb8f8dab6a7599a002613f6f5680b3, 0xb5369237d1c03f70d93d231897156cd2d052f564b81f0002f40f0013e2097028b7bead52d5b53accd0311da4b756a89bdf10b308e0e5bd4697d9d851b1d0bdae9aa37a880c5365ab9fac1b031d390ad07c8a90092c679043, 0x2040f8e057d91e35ba4795a69ded84b0000045e81e6a96ada035326e12cf88257445bf02b6e1662defa80441610c31de00f11ab32a4003e3a048d23b8775a910290eeb685855354e010000bdb56d01a9e654811aafae23, 0xbe249825c7871d59ae1877b7702302be6bea90c2187b096000935f16a809a91cef5b29dc9fac40f63d0613f80f6002545c40ee000008bd020fb23c354c47692dd1f1417816fabd508618ef004ba4525c620a95c594825800, 0x15320a57a771280000081e26e010083ec83849af8c7871c7b9aa5ab6a612e9151cd6f836e8dc234e1ed179f90bb2884a24787a12c0000117a041f64786a902302cecbea10c3d80003c0045eb54b56d4da000426e041f641c, 0x5500086ae692aedef513be0f60080000adb61ec00001020fb23c35404c0340145414a69c3dc4a7164c28dc1bba69de918020000785e926be3599aa623b496e8131f9b776f43e2e9aeb766fa99140629af735dbb0c762a0f0, 0x5500113bcf05c2534020002c2d52d5561b56d4d9680498c308a68040002c96d5f2b5651c9fb6e8db41c3c86b34755291ad90080000081e17ad52d59376a6d02b30047d8041c74788385bef892609625302df50f82caf92d0, 0xc1b7d84a0b25500100035404c2516ca771e9305708940002f5f0df54160aef91ed2833c17094d1280004b20b0960005e81e5a16f5aa5ab6a760413566ce76aab093700576aed8333da1a9f0df5760e89c760dbed7e0595f2, 0x10e4ddc70946a607ee881f000078093b071d644a30910ef48b5baa95c33c04a00017a07800dab6a612eed833282f85d809f71d3f2e884b0002f40f354b56d4ec0826acd9ced556126f6f4025f009776aed8332837d5d838e, 0xac3606b3137ce6012ee5eb3797b1cd002416e34090bf6ee1a9bc895056152e2ada9f955b06878b7a01000354b56d4ec0826acd9ced556126e01025df003e00aed0040002f40081e0d404b02b9abead5021dab8c4ec03e5e0, 0xc2330c7780d0d01baa641f78007ef7b9f03e000008bd01a02f0884683ef0049ca0a897bb0bc218606a0a228f1eb218de01f8c407c00165b176aad5e23b3b6e91933db24012c8e8dd35a480f80003c2f400b54b576a813353, 0x9ee4647a91ab48282619fbd9412df0bc41fb6ae8b54e60d1962298a65c3686992e4b60d449b74688240fd50ab2224c0001eb3c11209b8dbc00a69351b4848d2c88cabe424c00560b0d612c00af1933ec2580000202f1184c, 0x2884649833d90e3d6c911a04c9de7b89326e315c6b901a610c2c8904b748e855c30b749c0f8000022f40680bbb41731184cc221a07781f589a7241d448424c1d914408d6a8b2d8bb7453a455f090c8c99ed9200721c13277, 0x3e0fb00f84c000004058ef01b7683405cc461330881f04b07ea606e589a724181f0000045e81e01b7680585cc4613308846b756aed54c31df45aa7306006596c5bb20d007d6269c78812e4548329db29f0df0a8921a10a32, 0x720216f80bf51ef40268340200941984c9147c026800a2d53983165b16c16a8581b2364da043b8788a02600000202c0684cbb576e6661125441a0bddd3e153256834906f0d620340000040f00f15801405c90c233309341c, 0xb1659582d16a9cc1ace4276476574f993b3e449991350da11026c128790ec2638eb841340001e00222c0180f81909f4f86d08963ec9b4073364ab0daac43656ce323327596cf9126644d56407d62c2a013805a2d5398300b, 0xdc0000080f81963dcc80b01a7c1f63b0825530aa6050d03bc1a675a5ef0f08ac4d3920c368000177c1478340680000180fb2563eb0daa81964ec0b1e6299dc2e0000020781380fb1f032c9b4073200ec9561b55886b2805, 0x6942841b9073c84c3a5d90680000f001b7b6eac580f81963dcc82783a2828b2352ca8ca08d9368000ec9561b5588443d4e60c02eff1662de1b908967695a102d074bc0505b6c303e37534e5e27901b800586abe83d09551, 0xb88b7ae7a25bb21f2915c55b41fd7652e72e1e83c5560dc0000f0010160344d82700b04e15df051e7c24506d000136dd02e0da0d01a00000207826dba04e03e0659315963c02d16a9cc1ac5c3b83ae391ae0dba36f56f06e, 0x8421300001e17a0042685cb7409c07d8f81964da0399b2421c56005a2d5398358b0160341a010024096500331370785006dba81a5df377a0a1b81a00003c1bae106e0000283706e000034ae15f43753a8b21fa2b79f06dbd, 0x8faca49b87d0002f5d43a50e81b8000010685442604db7403e0658f73202c069f07d8ec2a66050d03be97e117e6f0d6269c9061b40000100603ec958fac36a99182e04f0300280b01a04009025067510261b13e1530340ef, 0xc32469061929eba9d188b001026a8581b22af042daab1cd52cc0850016a02c624b7b7daa8581b2369ac9abcb54d52da203dc1886f7da7d9b7d6ee5eb9111386808510a002f8defc31789b84cc40e214005a80b1892cc90d, 0x7623caf5d50b03646d359226ed5196d63b556b8f398d32680d9e343b6d766d00da182ba6dd5ada382a4df1f7b877019a445a9090e89a831161852786100164996ccc7fe67cdec4b7fb85430b700c2002e5151c2af15b81bd, 0x2c61f6faddc76376706dbd564cf9a48c131b6b5999be0fa00204ecdc0b7c4b187dbeb772d4058c49542c0d91b4d69ec98850c2d9994daa6a96d101dd9564cf9a48c131b6b5999be0c2002d4058c4902766e052c61f6faddc, 0x5d97143fd5a2b8e4db88a10c2002c0d506a96b82c32d31b5a2af31bb2f6a3125a7763772fadea18d1f442800813b3702d50b036443eb9abeb63acc07d0016a2a8581b2369ac9db440764994c09d9b81635058c4969ef8861, 0x685444564609880ec9561b5562cb2b05879709daa579863a2de8350e818430800813b3702c6ab5016312550b03646d3d930fad5196d6310b6aad7597406d9afaddcbd83c9cd38dbb21849be0db856f69edc4564ba64fd22, 0x60b0f2e13b54ae3a2dedba8302823c49cb5ac8d1fe260b80fec08ac01b30cfd9df0dc7b8d3c798d0bc5798616e6de1d14ad18cf81a5264b7f5544883f0000780080f15945aa730681964c1382e00a1b61d803b1ee6426b40, 0xb62cb2b05a2d5398304db740d0a888ac8c80c2606d8310ee1e0a01d170adebb507e7c560373b941d1093b10680000f00117b45aa730601f032c982705c01436c3b00763dcc84d6800d0a888ac8c13101d92ac36aac5965, 0x6851e8b54e60c09c1700b0651005658f45f4140494500764ab0daab165958289906b387242f37210f0a88090000d117ab001e2b002bec76007c3501f0000068283f0000040f02e04e03ec7c0cb26d0001d92ac36a9ccd65, 0x24e6b028e8566840230090000040f00f15945aa730681964ec78050688be8281f0121d2deaf6b9e5942614704e0b8058328805155834000764ab0daa98604d258354073aafd234026001870730980000f00101f032c9805, 0x1f032c980506851e8b54e60c09c1700b0651005658f45e0fc01d92ac36aac596560b10409af300600000c3c0260000081e03e0141383428e02ca283283403c56516a9cc1a06593b1e8be8293f56003404874b7abdae7813, 0xaa1606c9d9168009c0058f00ed500f8003e20940580f00000c028095cc02c00001908024000018300140054ea2c02d8300501f63e060acb2609c1703428e8bca283207f1000f8090065441ab9b10600c0001e7200d40001f, 0x6670d408df5ca00440001e91218400003571541aa592b0364413d930723221a82ec4ec581fc272f17c2dd64447f6bda50cc362a3e40aa032e1342e0000030e42680003d2341f80003c00645834001542c0d9107256017000, 0x62d9001a03fc4e300bc2030240cd145f084f2732205cb5a272d7defbe2aacd6b4a784186f9811b7a6f8088002ff7bd58593aa163ec95bab7128408e77324c5acad982f00895add8022002c1d5f04408800581aa1692dd314, 0x6326dede86e0e775c028095cc0540001e9361cc000bd2ac1b80002c6a9992c7c0c3c9752c0b1e6299dc368000031e03080003d878110000230301335400e12008800007542c0d9304ed533259186b64b250c805c0e5ccd61, 0x1160000f4a110a00001ca002004812ab80443651787d0d46f0dcbb2492f7c2553b0fe0000f04a0940005ec620fa00001b53c5279196061818d531dd9e682098368500902b6ce656638c99b18e4c83b0b059aec6664d9c815, 0x6b39186188ab3eb205280017af88500000072800801204aae0110331360fef809f00007a3e09b00000c028855cc2580022f0fe02c4a000818099aa00702a1404589300000c0801204aae25007f10b4ec1107d0d46e524bdd, 0x5ccd520686d089670560130ce2bc0030f0ce19c0001e71e2b0000bd3fa2a0000035cd4ec13d50b03645cce216a9597325eb37226c5040d0da562ea59c84e5258a0a5b2a6dd01bcb2b626c00550b03645ccb54c9564813d93, 0x126000078109400440880000604411093aa1606c889412c2141989f5cc26e06bf5150110578ba022002e10b0166040128b70db67191a2804f0332b6226a801da7b63c162e8000bd6ee2dc0001e71c2cc000018562c000003, 0x3562fc650cc0002f5bc8ca00000c968c2192000018250240407e66b7ba308000bd0740e80000300a02c7e66b5cc2ad1789490c2ec000bd128250000bf356f8c4a00003e0444981100024c0589300000c028ab0688bc22896, 0x6a6266f907a0a43380d00012348aab2da19c00000c3219a0005ebe10a20005dca090c330428c9074040078a077c5449be8e08804f1dd616a6ca654c09d3f69828da713806a5b3163b806800580b080680d00061c14428800, 0xc1b70ae25bd0748bc2f81aa76281df1b92a211028b2302667076550b2609ed3b999478d89e8ca6a9595ea6210f81e0ade3819c6784754b0a400001dc41760ea5001001e216435f0198068b9051bd8ef4a8937d1c11066887, 0xc76ef49b80d000004c007a0000066187800000c5bd3b556281df06a3721109be8e764147194a91337bac789501a91d651d98a0034000019000483520b0180364524951667e61c6d584034000030222ee500c97ea03c080b7, 0x640005ebd7022000078111760425003a16f836e10c90a422c06ab028e4fe0d01abe00c82213711d52488b50952a472500d0000067d88e00007a0f01a00000c5d88b024040344a0192fd41d03301e0340d078b1e925aa07a, 0x8e0c8889bc3dd74c3e8a0a900950585212a021216790e04dddf8d3cd20200001e83834c00087c641c066bd4b7a3403800003c3a068000bdd7804a8cd000c458835e0e0d01afd930e00005edf512a00000e050a40005ebe3, 0x5cc36ddf0a0088042040610e64df19070b0202000003d44278fc011bae094308da1b611039937c641c2c08db00000f5109e7440c88d025baeefc69e691b60000093a1b40003c4c52c235000003d44278fc011baeac06c947]
private def sub_c_0_8 : List Nat := [0x12a36eebe3b10f8c9a8329953a7ec0c09c6d65b250671bc1c00a01362c37ee15e424c38e023f90980500002740695c710e3000079da8e20000060a0df001602b00140280005eb781b600001ea213c7e008894bae0206a2ab, 0x79d88e4000079db06700000c5d40c6a98ec9bd9e2a2c8da9b2c33879314b26c838832fe566c782f19a2800a132eb9f84b21cc3c2ab0980000f2a60980000180dd44278fc0110107c5733be088544500100c27b8190ec, 0x69d69534b22c5c6bed68c11ce040128b709800001d9eb218c597dadb4b97add65669ccc403c0cb8401433ea213c36c73b201b83a19c9d11ce0005ea231d000001dc2bae392cf1364b36d90133036f6f43a5e080a368f88e7, 0x1d8aad730ea0261da8edd3488221161117283f489bda76517d71aefa362200001e93a3a8000bd8d03a00001e70639c0000342775c028855cc304000ba2a2c8ee140c6a96782659000f97b14b68c636eacee45662c4f2b0c0, 0x1602c20180300000180d13da88041f11407b80822f3f0045733be2a211191814b244ddaa5500399782605fb7465b2b088028000018880462ac0288800000c608e4b7567033861c7767873896d44278fc0db0643a008864, 0xbafa884f1f80463900c0a962d9031f203c6e340715bd5e37828a0f01b40ed17ac0cdf74967818000079dd0f0001542c0d91733596c9027450546e15ba0cf09f13d95d3e524c9844b3ec59998815900607c9b76e6f2c32818, 0x6c61e305a590ce130000030302ac96ae6cd63f2e1550b0364c13ed46a964459b992a20ef1b6460882284083b00009d018e25e295c780780768bf3783b00000ee10ba2a2c8c26550b0364c13b54cc964514592acae6402e21, 0x761300801204af740c000007031aa63bb3d7085995126e12aeb8e41be132c865ec52da318dba0cf676f0331cacbd4205bd69d46cdbdfbc6107ce822a4121300040c6a98eda984c3c98a72b66164d6a41004c0018eecf01c, 0x9404b4bd8bf7eb031aa0266a614c1f0ca070140260380000068304c0000797203e00000c0801204aae25063b8180980ba2f10a4dc518c20765c9de80708a05c0063b26f030133be07c01c1d8000060607e669cd6b98968ab, 0x818d531d82602004812838a76aad7303e0d4925ee9b90fa4dddf0070900e00063b07c070281510d20f80002502001c2f8b707c000018100240955c4a0818d500c01725afd4bd8bf07001c5b8ca1060e00000302004812ab8, 0x3e214ec8007cbc17f18dba16e9f32b1ee26e2201c000007031aa63b070130f88150385446a8b31060d6ff03e77b76c2980000602f511f8098ac155e6f0f05842600000775c1187326e2cc1f08306a1300001e2de0f800003, 0xb026465bd4c70342d7dbdb897803e05aa44132e8a571c414c006b70c3541aa56509837eed5db0a650523ad2dac130000bd3da14c0000324d9a426005027a884f0761b61300000199e13000018818d51a0d9ec760e02622f, 0xc20e2a8581b22d5013818166544220a540638c680e2b88bc4408392b00d0441f810200000cca110002de8761e0240478ce1021f0408001c8256ed8810002f4ea0760000e013d50b03645cce216a964b32593030ca6d3e36, 0x176ef78ec07c82c6504417e7b86700017af585f8000063541f03507c002a8581b22e66c9027b2789d95c27c8c37a4e5ba406c5ad697847ed28032f11e07385100600000c478340887e0440900000040f41111e00001853, 0x3905986104e112d3bd41a16f6e25e00f81686f8daa44499696b748fb581a8000c20e2a86646a806029881107836e8dbdb882401700619a3384a85a06a1f0a8d22098018000a206a0faff14177a7c41a800144630650a2, 0x17a2d4510001821841c027aa1606c8b99c42d52b2e640303901a84c1021b4ac5eaba909ecfb14b2a448dbdbdbc02886f92606a0005e99d144000018531037c04080003d1d8408000023a4298000061d84b6a213c7e00884c, 0xb880f83704c08969c4cde00f81686f8daa44499696b748fb581a800007541aa592b036473206e133036f00530dc000370440dc000018c10c209ea8581b22e6710b54aca20436958b3e448370731507c45118c57025837000, 0x16e6e4418511943b0370000060180801204aae019ca0071542c0d910300883f8855ccfd44d8a813e2bc5b8511063b0650350000181a80600000c1aab045e02c39dd706a00030838aa0d52b2d92cc806060835107836e8dbd, 0xc040090259400cd5c0350dc20c640cb05c1718f03fbdf7c04b0441102052480600007800a7812c000018b71063302097b1419ac41800006ae2c953b5ccfd4370cb05c2c01f844be022040a490dc00000cc7102000018a0, 0x292583481400000c069f80108bf5109e128052629613e2280f70e8020184190ec12a0446ddd700c1109be8ec64d4254d81b1f9283850a1be0603adf1a93a60679119fea440a000002ab80c0000060601c550b02d5332592, 0xb38c8c0f95801a27b5100645e14022b54cc993606d653c9752c082773309ecfb1446f886ca91236e525e58351d1428d58060001956683506a0005ebac06a0000a01f02405459dd10300000180d13da88041f11407b8190ec, 0x45e3485404406a0003c22f1d03482289006a002c902e19624009800006034fc09ed4575c0c3dd02034c0366900c0000181403e0344f6a23f0061ee81002b606a85d71742c036958b3804c030785561cf3980600000c0a06d, 0xc098780e6aac1a800006034fc09ed44018080127ba0180000300c5440a01f01a08cfc09ed4575c0ad506a80d6e88e3c6c2940300000764aa80617ba7b809835be014c6d0df81a8bef88441500d4000030c20d555873, 0x3a16fee2522d6eaa4e2ae194405000003b1f642ebaab0fa31f4101b454b0a5301500163ec82b01b211c39bdf18e7bb4101b0280000192d3f001406800006036eb9f802807c031f104a056a835406a062e89511c78d852806, 0x65b59b16691d24074e02d50288bc2f8b31c4544222bf624d331323f62acf4729370980500000300d6aad5d9db1ecb711da4b2159add691d24700685bdb52b54b0861016022ebea213c36af80141a8aac0a8733dc31d8ae82, 0x166c540a9d002a000a8a2f01efc488dd3bf6f280a81500002b1681500000c035ab028d4c0add11762cc71ea213d8d808844028002d55abb3b585a9d92ba2098718ae81ac741801500001b11da9b496ead55abb3b642c7d91, 0x300018831161ec3ac558507a1c704b4169a155ac59dca88359114a6116a40c0dc266c800c000b14c31842021bad800c0000060340a006b556aece80f068014058bb1f99a735ae61568bc570937ba2158b590b1e17c63d66, 0xc58098598e22a211189034022396ea315d0421ce8626ca80d55f8350000040f60606a0005ec5306800001815d4575c0681400d88edd5aab5767734ae61a61e1179f15707b874137ac2cf72c590b1f6442fa3f030d355fe54, 0xb2209996d66c59a46b5e92ad44d0e02d51a16f41adc20be0203c2ab0e631d8a860c4d9f41c5d4098c9d2685c06a000008bdd541700001ebb213000001c0e0e000623b536ead55abb3b63d96da4b2159b48e92380b56c8934, 0x4d605a006115c116f531e1d175155e651516fc225221a7add2392634f1281c00000601ad58356a76aaced61b255981358102b75c068140101e339aab0e60200000302a27b515d701a05003623b53692dd5aab57676c858f, 0x88ca0168580b83115e9ca80f7491c00800000c0a80d028020f8ab83dc8bc035aab576741ad61b240604f6a2baf836e15bdb881741c3f21b6251df0020883a02e06407000000cd80b8000019eeb556aeced616a67e517d92, 0x94433e7fdeb0300000183304a048082270376f45cdbf43a6ca910140ee054000bd3c60500000300d88ed25bab556aece86101a0500aea213c0601ad616a76499680845e7c55c1ee070dcc5995126e188741c855619054125, 0x78ab81800009408623b756aad5d9dac2d4da05923f36040ae659900605b8aeba8c780a8006a67e5a022f067836e105db7b7100c07c5d2132e7a2503000001b406a60ce5002502404048d225b5add0ea473967545cde2, 0xe8f741c1b902a0005eba507000000c3a06a00001806c476a6dd5aab57676c7b2db49642b3691d247016ad912698b2b5d6a01032412b730202dc092b89417518967d2a21800c398d4e6b416af6b7af2c3a02d0002f4e782d, 0x290ca6cb0c314cd201b000007676b0b53b244dec0826acc0633989777a0b40000345e022500100240955c0c97ea01b11da9b496ead55abb3a0884289fa76056c858fb2217d96d666e7a4749134380b5416b3f44f6f41a836, 0xac3799fb1644e635a58550014668d30f61d61c3958ab0a0d81e609674d50dc1930aaea59134523c636d4b37290154003106234668d30f61d61c3958ab0acac1eda2c12ce9a9b58370155d4b41326c889091ec5cc31845a9, 0xb06c3988b0fa3346ac3872b15614dbb2b07abda890862fc0d81e055c54d4c38b3a69a6e113ba964447986308b52808a436066e376cb03600160eafd87b10c3987b116202197b1b7a245f81b03c6560f42a86f0e2cdda9d96, 0x26e2b01e07406a0000f38d0780000180802004812ab819328003623b53692dd5aab576740a82db2163ec885f04ccb6b30b7c59a4463d6bd24c5410d6a2687001b2d5b7a1831367d6997515f835b9f7256f0150016218855f, 0x24096502b802a22c3402db2163eb362c06a2fc2209777a0180000300d88ed4dbab556ac0401004b280092b802a22c16d9db1ecb6d2590acda47491c05ab6449a62cad75a8130681920cc63b150421801b67db7b7503f035, 0xb556aeceb5368103732e799900d800590b1e01c0fd9104c2bb4933fbc497c0a8350000066601500000c12e9d170048083dd4920cf339b15169680400a00000404008000028040080013324851501000001806b556ac04010, 0xa8a030679110369894add3a900d41e85504c0d8553f8bde1ea60a76014002c964ac775854885500000c858100240955c4a002a0dac940c07a0b865881cf20f4000030442167eaca07a000130366a81202808b06c00013025, 0x91e2a867e98a9393475b40b020c2f9a4063d6b58edbd1ca4d6dfb28526d0d00b3432475df5471bde1580008767ec85a25900408ff26b40ca40f40000301599eed1261be0d400003cce2e34e81002409419bdd14092405549, 0x4d78b5eda9b496e904545a9201805061d3a0b036b2d15c15ac8591d255989a1c064e4806828e360d0ee605845cbf827849a28be29d5c2166e52fd8560002f6e3858000446e9d4804d789046bdb756a41606db560f457545, 0x188cd18f1923ae29df5471bde13c0000300da745c0561b612488dd3a9009af16bdb53692dd208a8b52405590c52da1a9566b3a13f48b2dd244d0e032724034147343b988b97f5145f14eae10b37297ec24800006446e9d48, 0xb3acb31665b638d5d73b41c4198330a3f64398da1849000446e9d4804d78b5eda9b74822a2d496a8cb647e4db5609c1803dbe6902d6dbdb7e13d00b435264819417909e00326827b03af6d2111ba752067e98a8ad6db61b0, 0xca002c958f8198eeb08277336ab10e3640e17c0000301599c6f858bb44ac0a85c000006180580017c4934fd09e9d82b0000032fc2780022352424d8f0aa12400111ba75200300a0c209af120810faf6dd5a909213ea859e, 0xca280f886500007a0e86e00000c0303501599c2b0150d2158006112541703480000305c2e00000601805667a920306791152b74c248561be1602e5dabb77ec4901516623c2fda9b8481f1b62c0da195de9f10ac00000d04, 0x18ed5058f32f5861f5aa0e000001e675c2a566806f00000c0300acce1a4060cf52a196f8cfd11c9d8328000060180506922374c67d490ac587338b8d3a37c2c5d7bf64ac4905f0dc2cc47ae625b70ae8a5089f8b0f706d, 0xde1c0060df0b084eebaa02c81ba601510444df1d8d19a01c6c7c0cac3746d50e3c6c2942b000c76d506bdaaac21c4000031e8b641a80accf7c6600cf27ea816105c45a8a80c0852a24df1d8d129f340383541af6aab0870, 0x9e0005e87b0ca002dd8b32d05442b0000062e34ea8b01898b369fc260b8488dd3a90124135e2d7a21d4a8cfd30d5036d50b3c25278ae7aa4b442a800223526c7855092000018060aca2c2480600000c0303501599c2b065, 0xd244d19392051cdb353dcc804a41d141b7be4c8278000062e34ea8b01898b36ae122374ea404904d78b5eda9b7421d04006d314701a80acce156d5d9d6a6d001ed81acd6fede8560a436827dd7be2aac1144c26f9cc32bbd, 0xd22cb749134380c9c902d56d9a9d9f5bf2956f42ac02792196fd871000078a30650007c6568527f815400003516446e9d4809209af16bdb53692dd208018a574c549171a74032e12607f13166d4ce13ec86296a559acee91, 0xb98155fe31e520fe06c3840aa00088dd3a90124135e2d7b692dd2086a7935965abcbf882cf3416ceb9d1f8dd688d0cc787200000c27a8b22374ea404904d78b5eda9b496e904006d314700603501564314b686a4cfeb359d, 0x17af542a800006a2c88dd3a90124135e2d7b6a6dd08741001b4c51c018a541a80acce13c38872aa1606c9827acc0f6dfdbd9a815829055650c9cbc84f00000d45911ba752024826bc59935eda4018a56a480accea39b60c4, 0x1516a425f0e800001806cce0281aa8ba8ba6088d1cba752024826bc48235edbab5213c2a872b21a472f352d2497c2780000621c13061aa1606c9827acd1a81ed91b7f9e6de8560a43682aa130e39cc2a80017a70838800, 0x5eb40435bf11000000cce10c00001d9067e21cf74ba556b0a369f10baf76e08a41060000187b01a184036bb3dd2e83eaab5cc1f802937bae2cc32dfc1022040001e42c204000bd8881f8000bd8a21f400003d459ac0287b, 0x268c9cd8087b487016ae2c00c204226791aa2cc208837be3b06cba2cdef91e02ab584062eb88812147691ad938c3d2382ca1020005ee1412000326d9067e21e06354c476a6dd32db49a47491c05ab6aec88061b4176e0d1b, 0x33e2052d010024096500c9106ae020bf58345edee947556198dc8ac26e110540740000066d083001936c8c0c6a988edd691d241d308da940e206ed12683e204000030f603430e4db23031aa623b75a47490744536a503b2d, 0xbb77bef70ec2e437def9269751256109400000c3d80d0c27c407852bae279153da08eecb37aab58529844000020048128337b806ccf88100000e06354c47692d4e4db236eb48e92268c9db6087c5809939dab09e0183a28f, 0xb496a6c8dbad23a489a3276d81d04087b01a1871600633e2204a1ee12d7684f8a2000ec89309b1a61104f80017b1544d800006f6876172064f7cb0896bdf1244b0000064fd610e818ea960109600000c3d80d0c2f71f2161, 0x64edb03a0810c20343d8a2a935174c0cf2224828e6a767cd0c1094a1ba8bad68a614e451e48aa01f75c57ca60420000f6a115e00000a36154001ed449bde29c005da13e06cf70a60017684f89f00013f26d9067f031aa623, 0x10c180000bdaea2bc000bd3682a80000186e288000030f6034309f174403eeb89e83ef7ef8cba94cb08408000f603430806110250f709f12c1d000003818cb5aa623b49936dd691d24702d4d91269643165abb5413c0333f, 0x4c180c61ee082f74505d4624f20a88650c000001e4db23031aa623b75a4749229b5281d96da4380b549a5aac595aeb5590b560980309b0899e46a8417be3b1e066977d7518967d7916bc300a47d3a9d681ad1442a857a7e, 0xd244d010de2a90a3f4e19f0c0040090259403255c3dc2f6968418661585442231207575010800c9b031aa623b75a47495a9c596443080d0f61d103a29c22204305da24d07c30000007031aa623b53936dd691d2481ec8934, 0x4a0495c0339418ee06026b3ad4c41a08cbc01c335ba16e26ed005d1ce3aa8d8a25baba0075235b2038005852ea2880001e77226c0040c04c44439208b216771486000000e0602609e019aa64db236af11a73c596ead4e91, 0x33e9680700e00000c0901004a13c10817a76f74dcaab01c030679d95951c0070000060480802509e0840bd3b7ba6e555ca0192ae1fae3b8180980328f58506a369470762a12200ec536402801c77c5440700000651d55810, 0x33e2204a1ee0f61860602600c05da9a72a39008568bbbae278190ec7b4254930421be05c00003110250f707b01a1840359000e25b148bb76420c4f3df1b63643366f02e00010860d3867c0801204a039ee00e00000c10860, 0x33f67b1640c04c018440943dc05cb083bb2001c4b6296d17689359dbc437d040cd5a14980b8000762ec4983b00000c440943dc1ec06861c7775c4f22a7be3b06cbdacde49955ac21a7298a881c0760000184f0421834e00e, 0x83f7c734bbe2a3a38310730c40000187b01b032cf62c6838ec03590cbc01f14e31b742ed98da0bae27811b4e83e2806da69be39a4f732277cf7c9c8d91d01cc738660c94e62f85d5de19c1d80009e0383d80d0c20843069c, 0xb760ec0001e8fe0ec00581aa009ab3354ce62b83f31e4877528e0b1042000018471a92996101700000c27c0c04c0871d86051e0380687b02f8449525d1020eda9b2c0c424c28048bae278238d40e6aac070000062eeeb89e, 0xc222074e28f0f60343080eaa1606c8b9904e01849dd713c08e0fdf124d9a40ba2f04364ab28871a5586d5621076114238b03981101080003c0064404700000d1784f01d542c0d9112608c3083b0fc562f15d4088525e40b3, 0x5266c02b3431200843000b45c8fd094ac83f7c40880017b1583000017abec1080000613c3d80d01d64c0328fc224a92e8810422eeeb89e83e0446ddf1cd290c0bbbea381109293d0761d4088000030ec1d80000613c9525d, 0x41178ab0e65b7f6f42b00bbae36af80210e600b3980200000d582ab1a80840004f0f60343080eaa1606c882700c046a4d45d3033c88849a3974c135666a8cb6a4208c4778a47d61b756a732e794bc4ad205bf14cd6ede855, 0xb03644133540c037c930a77b4b08760e8064114228000c37b9ed09f27b1a815843bc018c300000061ec0680bbae2791501702e00007550b03644278bb1261540000309e03407550b0364413806d3044424d1cba609ab3548, 0x2267c440943dc1ec0680eaa1606c889e454116c9561b5404dd912613f9bc6f8d383e4f74fca35857ec2009c95604c0000309e00b4e01133e2204a1ee51e1ec0686101c29ded2c21d9314740322c204c098000068bc30d50, 0x40401281257128007550b03646c984f560aac1148605aa3ed50496a804c00550b0364413911092092e9826ccb522f101100000c2786101a0440128fd3867c2add7026ac2f7aab7b5315d900200000c2780251e05d17e9c, 0x7ba6e636c1abfc599e05ee26451c1f9b17eb542c0d91b26019aa5aac46092b082db747e4194aa8e1510d90f4576536ad55bd600511ccc6476bac2eb433521141200017b5702280017b11c190005b29dc7a544c2e09000003, 0x9400cc08a8f082048cfe9c7b8969ee9b909e3255c41abfc599e05ee28e04dfad9300c1168e1354879001d0a819004c00001862114002d0a4c0b40000301c0080803302267c098c904a0495c4a009ea3cbdac2083a71ee25a, 0x73392901e466b365461e1d01c0000184f01d542c0827b220080801204b280198c957004547c1a07f7f81259210f586f15aa4100b40987c5d22641e04c2a280c5280200000c07027aa1606c8b9904964ab0daac4200808025, 0x12799c09b230496e83688ac4c8fc5488f670d298f0443580e416cbb05a0005e81e05a0b4005dc4277befadd818c0b6eba12b160b4002b0c3d286c5aaf05a002cf912048000a8d9c11e1b409800b258eec7d61b5503013d93, 0x4f9941ce23b536eac8daaac2e66b361309f76ef7dee2e480d05b6063a08054b242a2ef81e6690aa0000f38209e000575d463c0e4000035d364ac7e4a8198eeb089973360413d65b556ff1080e09976aedddc06775c4a8af, 0x79a3832000c776432f5ba69d680310005d3935aa32db21646d5623c596ead25a9ad7a46b56922687016a84cb7f76eee33f69ba0857895306394d6e7d0c000016ae9aa160413d91b7e1541849cd3e1540000304d542c0b54, 0x50130140008d395b30da40583773184f09e0031dd9e0c4d4f199e4c5382d90b63cad986d48200fc000168550c167b16341c76ba6df8626a6cb0f2629326c84320206cece4d70670018eedb5a93216705501cbb97b03088b, 0xd7b0308580780481d1221cc19c408000033583380003cecc30000bb77704a85500173c555dc0c21311202d000ba4168260aa182cf62c68219c3f04fb2197b14e31c796eaceb22662c4ece62e181694d78aa168cbeee330, 0x5002044a8ed6404d826db605a00001d9eb3ac4c605a535ecbedd59cc598ec0106050093c40895bde2207208a12837c2e9f66bb46c0add3bf60c42684d000006480940000070208a0018eecf0100240e22c86a0ba22000002, 0xc671a4279e4c5382d1fe56cc3692d482ccbb97c6ee631520802ae20b5ac9993b433d06fca8daf358c644a83c668178930650f40b40007eb3d8b0142d0b7b6432f007c538c71e5bab3ac8989d9cc5c302d29afb5a0b42a860, 0x5b8ec4adefbdc82c3065db380702908b811a384b860001032cf62c6838a6c832c326792cb196ac982d8e3631db9471ee1c6426431a060001032cf62c68364031269c62cc42680081967b16341c76098145bd0fc0b5a9b2c, 0x5819027b21040d9d9c9ae0400001684d6a78a71dd9e818098302170ab8d41660bb40d8c1600005a135a9e3b0c17b03083c2a3a380e08b0c0002cf62c818098f2629b201801605009167045b261b59053f86000000f14d90, 0x40d5311dbab5393596da4d23a48e02d5b57644145bd00401ae784c4ad7681982c432d30a53283602400a86940fa601684f0000061c02d00173d685bd5f2bae9752b5b20b00040c04d67b1de2c6820b426b5365879314993, 0xc000311dab6516a6de80200c184720640c00bc33865b8170c935281be24017800c476ad945a9b7b76aee0330c01903282f4ac8343f000b56008030150cea06e05c3a501940000200c1a503e9805a190000bdbb01800040c, 0xa80000184f818081aa623b756a726b2db49a47491c05ab6aec8d900516f40334d698529941b00fc0bc0801204b2806480a570fd41d8600cab7c3308da29726e597b5e019ea68540fc0005ebaf0ce0000f3ef0ca0000f08c, 0x103010354c476ead4e4d65b69348e92380b543f19362a65027d91c58076d5828b7a0186480a0a80ec30151088c481d0e50740000f30d0c000001ca0024094082b8014325fa8600cab7c3308da29726e597b5e019ea6854, 0xb496a748e92380b543f19362a07509ddc06775c2a8c70e21103766b5cc4b42501d00008326c0c6a988edd07e306cb4ca04fb49a47491c0b238b2d481d04c0a01d06105e568300df2a37b82a31212ac9eea01d0002f658054, 0xbae15477093cce081aa621027649918a54324d4320159a61bee98f41a346e6825202600001dd706777109d50b0364413daaac3648135660739cf328710ac1101006e5cc0800001e93c0800000381808326b5465b88f165ba, 0xb76499ae95ac4e113233f60c80340a8700de0bc00003aa1606c8820be199c0682f11e0e422020000004b8839001542c0d912b00badd8730420bc000471b4562dd82000000c0ed50b03645cc827b260a1685bd00576aee033, 0x5e040090251920295c03a2a2110529350940ec3e8653720dc1a02f00007b7004a00000c08025024ae25003c0300e800003026076a835401c132c909904f606c8b99c4364c145bd0041847202012b7bef70ec2e4149058df, 0x6e184725bb1b414af866712a037398210e604c00003aa1606c8daaac364ab3026c476e8138100240965003a5704dc4587f10a4f4fcdbb088052641b2cca2e40d83700000c0981daa1606c8b9904f64c03354c4364807099, 0x3e28bc01069be2aac69cc57e2ec8b0a2a7f0170708e6782034000030042506fa2acd20141780000600b338351be0543806f050000018dabe199c0b81d00005c0682102e00001828b7a076a8581b2204c17daaac364813566, 0x274734c01d3e20083486112a0341aaa02260de2483c24c03400623b496aad5d9d00d4734c0020d2185501131cd12594126188f04728e163d607163530e80dc000030041711509a00af033483500000c3d80d00d4734c01d, 0x2f62541c3d928e4caff166386aad61077492385eebc13a51b6dd958b1e07c9cd660658b02201d00001809d1cd30008308e40d21dc0edbb0518a41780dbdc2540fb531dd5981000d00001809d1cd300bef85ee01a03400006, 0xc04e8e6980040340801204a0e8a881d9140bcf25abc5221f3259003803400006a3800810126bd80543e8864860bc00006a380082c0451cc0800000301b28008025024ae0050c97ea0e803013a39a62f85eebd61041fc1a, 0x132191781300000c03013a39a6006ddb06775c0e66701e0d40296401a000018060274734c00201a0cc34dd7bb40540e66900a1bc3801c00000c03013a39a600100d0661a6eba13bb4161501642cd3000d022041a380e000, 0x5e00006806087b56eae64bf17800e8000077bb3380f026014085eb024f6524851be0070068060f80aef904281820c163530eab7c0381f03acb7118aeb49a48e0007000079dc01d0000045f01c00000f33df05cc4b4558c2, 0x62cfe11a28f316282ca06a00124e677647f05098bc3530c192ca23451e280320017c333a4946330e0d2e606400001deecce03c098050217ac093d90a37c00e00d00d472e181d0c748ef002ab8ab65a952db200a42840d, 0x799ef5deebe00180781300a040094a07b25ec03d1c05f70f4c01d02d48c7a2d900e0000081602c001612ca5563bc34448a271b6ed61133f0565501602c001d91fc14262f0d5f0cce9251883206b0680b66b5cc66a26016, 0x8bd3b48703a00006863bc021ec902600d472e1d23b8ab66968591231ab166646d1640079f1b76140ce27c2a20580000301e01a8e698ccf7c00bceb02403c00006a3970c0681d0c748ef002ab8ab6696840052d5c07800, 0x2c00006806a3805821dd5a3f7e2f0087cc964aa859e04cda2c805a01e140ce1f10ba5453e00f00000c03806a39a61155c30467e2ebe67be003431d23bc17156c8871e94b6c92310b20980b59e6a89dc0e84678835161016, 0xd440081537320c5901500017aea01500010f992c95506d0d4ec802900000d17e67be00981c889b2563e06044c7769e04b991a5a7eb28190bc06400580b080640c80000608d1881d03a0007a2bb5b348ead5d35d74cf582ea, 0xbf00580edd73f008c0ca7510e9d918802020418b42a00b72a81800010e0a6c92bdb5588ecedbab53a7c1e82fb21598418984aa0bc005aab3ba7ec932dc47691a9b40390da818193188c741782f000078c082f00000d1509e, 0xe0180680fbe42c83e5bd5a17e00b01dbae7e0118194ea21c2ed923e20b09e042cce446a022a3e5674405bab520f41507505f72ae939d5c05468a2e5060ae00a161b21382b301400000ef800700c03407df21641f2dead0, 0x320c0e80000340c0c80000799c039f8be00501080601a03ef90b20f96f5685f802da8aeba2a02ef126f2c202e0000180601a03ef90b20f96f5685f802c108038233f175ef801d0329d414a77a4774e9981402800001df0, 0xf97c859042b7ab409e5f802c8c40a02102f5246791103374ec851da46b66c7826a900a4f302a0e64dc1f0b30f2208425545f81aee65581a8c116554d90e8ad3ab3f00e000018100240955c02a00000c0ecaa9bcb2814800, 0x3e24c0b00000603c038021bf7c7348050501a4060cf4eca567e81400000c0380d00401aeb8471b42506fa2abe20334c0cf2228c53b51cba720af90b2a469dd3ad0010f6480780000603401006be199c03dd7d447e01180f, 0xde5449be8e1e98ec688205b253ef905b86d586d5005000052ed9f100e03401006a920334c0cf2229da8e07cbe44f00b4fdbe216c2c507bf624ad588f77a1b40b00000603403698a397c888dd3a460300780752a14c5da77, 0xc9a23c5986e0da0c4968db9e61380280000e0146d5da01e02c290020d2054378700b0a808981dd1e2680a00000e0080a5dabb605834805980a816205c0d801400003004052ed00702c1a40aa1301e036f88220b05900286e, 0xa0cc0801b22233c1281200e03401068016238078580b64aefd85f77a0d80a0000033080780000212c0580000601c0680200c03c028da01684f4e8b80295274c0cf223470475d3be416ef8aab0454740c858b276af47092, 0x4ec0582c5f124d7b051cc0dac1f521248b23936c992505a0500000300a032a20330288be502763aa446e9d4801a01b4c51c1640400dd45a920a8050c97ea01c495fbb522c00c01a2d24c990c504ea4c20b01600001b4c51c, 0xb60ada980200000c038050660480101004a0524522f3620a8050c99400182c105d9449aff0a35841f60d0850884df4763202c494168060000077101600000c028250240400380d0040180669819e4468e5d3be552291814, 0x200000280600e03412ca00663240502a9150694780a00000a0900d00001c030050d0020000023e001c000027d801800002760014000030040340380502004812ca006632415014362019501662552040d008be208b47020, 0x5b2052ad5a92bd724b601602e2500c28b51eaac108093f00280000190006000002006036a62bb1e8052d4ad9ab457ae496c02484eeb81a02e0000180d4548b40d016001614b981400000aa614f1e80480000758826b4e01d]
private def sub_c_0_9 : List Nat := [0x42776eee141bba0483eaab04516efd84426ea55e1e3210f0ce048b60280000280701a00c010104265040d2abcd64b64901200001c01003bafa88fc02a031249558100000180280800401c018ef014148083c3a980487a2bb, 0x2033c09016bb484eee0332821f40e8220881249bca9024000041110257ec08c1502c000068100240444a4a01920680900000c446e9d4809209af101b022cfc395900220000100700a0180180802002888dd3a90032a65da, 0x1c028678140222395580b020032a643352a0242bca00340380000201000c0380a19e0500888e55602c0901001953088d45a937ede1c3352a02445937c7679ac7c0c01d595ccdb61fe276d6dbac740900700000a01803803, 0x27eb086a0093f00480000500c01c0801dc2204800001a260400000301b99ef84a01920aa0d00e00001403806015526a28cf22374ea40140360440780e1244aedd5a92d281d90e363c8d4c31691d240280000201001c0180d, 0x1033163546a6cb0f262964cd8f20e0b4c26b8cb32f02e00003007bd77badd5a40da2742881d04a0580000600e015500ef01f5248885f1252a6dd5a4b5281f1b5b1c5996daa31acbcd8f308dd0280000380301d99ef8012, 0x157aef700cd3033ea454c78604ea8581b2609e354091dd6440cbd4bc0382de8511a00940400000a01c0180601a33c07d45a93033160266a805ace65602f6403101f09b8a40db2242775c0c13903404c0980017a07b67818, 0x100000380600a00c0680a01d99ef5df00255246791101e076e9808b3d9e4faa5e0261f6ed3b249206ce6078068b9b5141a0ec0520664dc98d5196b69b5664f0700800160417361ce6050000bd88a04c0000201001c03014, 0x143775ec928014000028060100240601195b7740480000e00c030054921a9559f8d3867d2d28b7b916c0480000a0180380301599c070083f09240486a5560200000500601c0300801599ef5df00f0084355da02267d6146d, 0x2e0000b5da02c0000a81602c0000380600a1a80b0000140480a800006aac090000140480980a00000f4e813000024014920240000480500e1e005000006015248090140300925a02a02400007004020030050f5532568bc, 0x1c03005020024000180320680901d03c05c0480101a04c0080001b0680680000e004008000025e80080000c01404bdd01200003803382078000035cc07400003a76068000050060195c019000014035dd03000001ac2, 0x6a48120000280600d0200464280c0000240881100002050811000004678100000040b01101a0000480c018000040d60180000480a014000040bc0140000080c0120000501502c05c0080904b8440680100001e5300d, 0x1c470090000200c80800002c04002012008000060a20240000a0040440b128004000048020040000154c00400004808010000044ad0100000681001602c0000701602c0001001a0140280000a01c0780500000488813, 0x6006cf1f54bc0520664dc98d5196b69b5664f07001000058008080020000301b0100000400b0060700180001200c0180000799c018000137c0058000100280b00b0140000380356e02c0000901c0280000d02005404809, 0x800401003014120008000020540280a0080100000600e0100200000b64802800003640008000100071880100002000b130100000280201431404000002028010cb00a000060120260140100a]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9
private def subTree_s : CTree := (.leaf 11 11 2047 63 3752 77 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
