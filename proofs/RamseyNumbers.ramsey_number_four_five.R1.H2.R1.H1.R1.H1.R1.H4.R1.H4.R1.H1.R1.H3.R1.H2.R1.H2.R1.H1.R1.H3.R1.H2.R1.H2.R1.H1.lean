import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,5,1,6,2,4]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (141, true), (31, true), (35, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0x5e04b0003e04b0007504b0005d04b, 0x7a14b0006e14b0005e14b0007a04b, 0x7a24b0007624b0005e24b0003e24b, 0x38063000640630001c06300015063, 0x6d163000671630006806300058063, 0x7c363000763630007c16300076163, 0x4d4710004947101802738b1002d18b, 0x4d671000496710005d471000514710, 0x4d871000498710005d671000516710, 0x4da7100049a710005d871000518710, 0x4dc7100049c710005da7100051a710, 0x4de7100049e710005dc7100051c710, 0x520710004e0710004a07100051e710, 0x5e671000526710005e4710005e0710, 0x514810004d481000494810003d4810, 0x516810004d681000496810005d4810, 0x4d881000498810003d8810005d6810, 0x4da8100049a810005d881000518810, 0x4dc8100049c810005da8100051a810, 0x5de8100049e810005dc8100051c810, 0x5e4810005e081000520810004a0810, 0x51491000494910005e681000526810, 0x498910005169100049691000396910, 0x51a9100049a9100039a91000518910, 0x51e9100049e9100051c9100049c910, 0x526910005e491000520910004a0910, 0x5daa100051aa10004daa100049aa10, 0x5dea100051ea10004dea100049ea10, 0x49cb10005e6a1000526a10005e4a10, 0x4a0b10005dcb100051cb10004dcb10, 0x5e4b10005e0b1000520b10004e0b10, 0x4dec100049ec10005e6b1000526b10, 0x4e0c10004a0c10005dec100051ec10, 0x526c10005e4c10005e0c1000520c10, 0x51cd10004dcd100049cd10005e6c10, 0x5e0d1000520d10004a0d10005dcd10, 0x49ee10005e6d1000526d10005e4d10, 0x5e6e1000526e10005e4e100051ee10, 0x5e5010005e6f1000526f10005e4f10, 0x5eb310005ed210005e701000527010, 0x55461800514618004d461800454618, 0x558618004586180045661800594618, 0x59a6180051a6180045a61800598618, 0x45e6180059c6180055c6180045c618, 0x5a061800560618004606180059e618, 0x5ea618005aa6180056861800526618, 0x5d481800594818004d481800454818, 0x598818004d88180045881800456818, 0x45c818004da8180045a818005d8818, 0x5dc8180059c8180051c818004dc818, 0x566818004608180059e8180045e818, 0x514918005ec818005ea81800568818, 0x556918005169180059491800554918, 0x598918005589180051891800596918, 0x51c9180059a9180055a9180051a918, 0x5609180055e9180059c9180055c918, 0x5aa91800568918005a4918005a0918, 0x45ea180059aa18004daa180045aa18, 0x45cb18005eca18005e6a1800566a18, 0x59cb180055cb180051cb18004dcb18, 0x5e6b1800566b1800560b1800460b18, 0x460c180051ec180045ec18005ecb18, 0x5a0c1800560c1800520c18004e0c18, 0x45cd18005ecc18005e6c1800566c18, 0x566d18005dcd180059cd18004dcd18, 0x5ece18005e6e1800566e18005ecd18, 0x454520005eb318005ed018005e7018, 0x594520005545200051452000494520, 0x518520004985200045852000456520, 0x51a5200045a5200059852000558520, 0x49c5200045c5200059a5200055a520, 0x45e5200059c5200055c5200051c520, 0x4a0520004605200055e5200051e520, 0x5ea520005685200052652000560520, 0x456720005147200049472000454720, 0x39a720005187200049872000458720, 0x45c7200051a7200049a7200045a720, 0x45e7200051c720004dc7200049c720, 0x520720004a0720004607200051e720, 0x5ea720005aa7200056872000566720, 0x594920005549200051492000494920, 0x556920005169200049692000396920, 0x558920005189200049892000596920, 0x51a9200049a9200039a92000598920, 0x51c9200049c9200059a9200055a920, 0x51e9200049e9200059c9200055c920, 0x5a09200056092000520920004a0920, 0x45aa20005aa92000568920005a4920, 0x59aa200055aa200051aa200049aa20, 0x526a200051ea200049ea200045ea20, 0x49cb200045cb20005eca2000566a20, 0x59cb200055cb200051cb20004dcb20, 0x566b2000520b20004a0b2000460b20, 0x460c200051ec200049ec200045ec20, 0x560c2000520c20004e0c20004a0c20, 0x49cd200045cd20005ecc2000566c20, 0x566d20004a0d20005dcd200051cd20, 0x566e20005e4e200049ee200045ee20, 0x456628005146280049462800454628, 0x45a628005186280049862800458628, 0x49c6280045c6280051a6280049a628, 0x4606280051e6280045e6280051c628, 0x526628005e462800520628004a0628, 0x45482800354828005ea62800568628, 0x5d482800514828004d482800494828, 0x4d8828004988280045882800456828, 0x45a8280039a828005d882800518828, 0x45c828005da828004da8280049a828, 0x5dc8280051c828004dc8280049c828, 0x460828004de8280049e8280045e828, 0x5a4828005e082800520828004a0828, 0x45aa28005ea8280056882800566828, 0x59aa280051aa28004daa280049aa28, 0x51ea280049ea280045ea28005daa28, 0x526a28005e4a28005a4a28005dea28, 0x49cb280045cb28005eaa2800568a28, 0x5dcb280059cb280051cb28004dcb28, 0x520b28004e0b28004a0b2800460b28, 0x526b28005e4b28005a4b2800560b28, 0x45ec28005ecb28005eab2800568b28, 0x59ec280051ec28004dec280049ec28, 0x4e0c28004a0c2800460c28005dec28, 0x5e0c28005a0c2800560c2800520c28, 0x5e6c2800526c28005e4c28005a4c28, 0x49cd280045cd28005eac2800568c28, 0x5dcd280059cd280051cd28004dcd28, 0x5a4d28005e0d2800520d2800460d28, 0x5ead2800568d2800526d28005e4d28, 0x5a4e280051ee280049ee280045ee28, 0x568e28005e6e2800526e28005e4e28, 0x568f2800526f28005a4f28005eae28, 0x527028005e5028005a5028005eaf28, 0x569328005ed228005eb02800569028, 0x49473000454730005ed528005eb328, 0x456730005d473000514730004d4730, 0x518730004d87300049873000458730, 0x4da7300049a7300045a730005d8730, 0x4dc7300049c7300045c7300051a730, 0x49e7300045e730005dc7300051c730, 0x4e0730004a0730004607300051e730, 0x566730005a4730005e073000520730, 0x4daa300049aa300045aa30005ea730, 0x45ea30005daa300059aa300051aa30, 0x59ea300051ea30004dea300049ea30, 0x526a30005e4a30005a4a30005dea30, 0x45cb30005eaa30005aaa3000568a30, 0x59cb300051cb30004dcb300049cb30, 0x4e0b30004a0b3000460b30005dcb30, 0x5e4b30005a4b30005a0b3000520b30, 0x5aab3000568b30005e6b3000526b30, 0x49ec300045ec30005ecb30005eab30, 0x460c300059ec300051ec30004dec30, 0x560c3000520c30004e0c30004a0c30, 0x526c30005e4c30005a4c30005a0c30, 0x5eac30005aac3000568c30005e6c30, 0x51cd30004dcd300049cd300045cd30, 0x460d30005dcd300059cd300055cd30, 0x5a4d3000520d30004e0d30004a0d30, 0x5ead3000568d3000526d30005e4d30, 0x51ee30004dee300049ee300045ee30, 0x526e30005e4e30005a4e300059ee30, 0x5a4f30005eae3000568e30005e6e30, 0x5eaf3000568f3000526f30005e4f30, 0x56903000527030005e5030005a5030, 0x5eb33000569330005ed230005eb030, 0x4daa380049aa380045aa38005ed530, 0x49ea380045ea38005daa380051aa38, 0x49cb380045cb38005eca380051ea38, 0x460b38005dcb380051cb38004dcb38, 0x5e0b3800520b38004e0b38004a0b38, 0x460c380051ec380049ec380045ec38, 0x566c3800520c38004e0c38004a0c38, 0x45ee380051cd380049cd380045cd38, 0x569338005ece3800566e380051ee38, 0x5dea40005daa400049aa400045aa40, 0x4dcb400049cb400045cb40005eca40, 0x4a0b4000460b40005dcb400059cb40, 0x45ec40005ecb40005e0b40005a0b40, 0x4a0c4000460c400051ec400049ec40, 0x5ecc40005e0c4000520c40004e0c40, 0x4a0d4000460d400049cd400045cd40, 0x49aa48005ed540005ece400051ee40, 0x49ea480059aa480055aa480051aa48, 0x568a48005a4a480059ea480051ea48, 0x55cb480051cb480049cb48005aaa48, 0x560b4800520b48004a0b480059cb48, 0x5aab4800568b48005a4b48005a0b48, 0x59ec480055ec480051ec480049ec48, 0x5a0c4800560c4800520c48004a0c48, 0x49cd48005aac4800568c48005a4c48, 0x4a0d480059cd480055cd480051cd48, 0x568d48005a4d4800560d4800520d48, 0x55ee480051ee480049ee48005aad48, 0x5aae4800568e48005a4e480059ee48, 0x5a5048005aaf4800568f48005a4f48, 0x5e4d50005a4d50005ab04800569048, 0x568d50005e6d5000566d5000526d50, 0x5a4f50005ecd50005ead50005aad50, 0x5e6f5000566f5000526f50005e4f50, 0x5ecf50005eaf50005aaf5000568f50, 0x5ed550005eb35000569350005ed250, 0x566e5800526e58005e4e58005a4e58, 0x5eae58005aae5800568e58005e6e58, 0x527058005e5058005a5058005ece58, 0x5ab05800569058005e705800567058, 0x569358005ed258005ed058005eb058, 0x5e4f60005a4f60005ed558005eb358, 0x568f60005e6f6000566f6000526f60, 0x5a5060005ecf60005eaf60005aaf60, 0x5e70600056706000527060005e5060, 0x5ed060005eb060005ab06000569060, 0x5ed560005eb36000569360005ed260, 0x566e6800526e68005e4e68005a4e68, 0x5eae68005aae6800568e68005e6e68, 0x527068005e5068005a5068005ece68, 0x5ab06800569068005e706800567068, 0x569368005ed268005ed068005eb068, 0x5e4f70005a4f70005ed568005eb368, 0x568f70005e6f7000566f7000526f70, 0x5ed270005ecf70005eaf70005aaf70, 0x5ed278005ed570005eb37000569370, 0x5ed280005ed578005eb37800569378, 0xa906201005ed580005eb38000569380, 0xa9882010b1462010a9462010b106201, 0x9c883010b5222010aca22010b188201, 0x9c8a301091ca3010bd083010a488301, 0xac8e3010a48e30109c8e3010bd0a301, 0x9c904010bd0c4010a20c4010bd0e301, 0xb5104010b4d04010ac904010a490401, 0xba4e5010aa4e50109a4e5010bd10401, 0xaa5060109a506010bd0e5010b50e501, 0x9a507010b5106010ac906010ba50601, 0xac907010a4907010ba507010aa50701, 0xbd229010b4e29010bd107010b510701, 0x62c8311072883110628831105a88311, 0x728a3110628a31105a8a31107308311, 0x6b0a31106aca311062ca3110828a311, 0xaad4311083ca3110838a3110730a311, 0xb3143110ab14311073143110b2d4311, 0xb3163110ab163110ac143110ab94311, 0xb3d63110abd63110b3563110ab56311, 0xb3983110ab983110b3583110ab58311, 0x5a8c4110ac1e3110ac1c3110abda311, 0x62cc4110828c4110728c4110628c411, 0x730c41106b0c41107acc41106acc411, 0x73144110b2d44110aad44110838c411, 0xb3944110ab944110b3144110ab14411, 0xab1641106b164110b4144110ac14411, 0xabd64110b3564110ab564110b316411, 0xab984110b3584110ab584110b3d6411, 0xac1c4110b3da4110abda4110b398411, 0x62d45110b41e4110ac1e4110b41c411, 0xab14511073145110b2d45110aad4511, 0xb3945110ab94511083945110b314511, 0xab1651106b165110b4145110ac14511, 0xb3565110ab5651107b565110b316511, 0xb3585110ab585110b3d65110abd6511, 0xb3da5110abda5110b3985110ab98511, 0xb41e5110ac1e5110b41c5110ac1c511, 0x73146110b2d46110aad4611062d4611, 0xab94611083946110b3146110ab14611, 0x6b166110b4146110ac146110b394611, 0xab5661107b566110b3166110ab16611, 0xab586110b3d66110abd66110b356611, 0xabda6110b3986110ab986110b358611, 0xac1e6110b41c6110ac1c6110b3da611, 0xbad4419092d4419062d44190b41e611, 0xa31441909b144190931441907314419, 0xa39441909394419083944190bb14419, 0x931641906b164190bc1441909414419, 0x9358419093564190bb164190a316419, 0xbc1c4190a41c4190bbda4190bb98419, 0x828e5190728e5190628e51905a8e519, 0x6b0e51907ace51906ace519062ce519, 0x62d4519083ce5190838e5190730e519, 0x73145190bad451909ad4519092d4519, 0x83945190bb1451909b1451909314519, 0x9c14519094145190bb9451909394519, 0x9b165190931651906b165190bc14519, 0xbbd65190bb56519093565190bb16519, 0xbb9851909b985190bb5851909b58519, 0x92d4719062d47190bc1c51909c1c519, 0xbb147190ab147190931471907314719, 0xab947190a3947190939471908394719, 0x6b167190bc14719094147190bb94719, 0xab56719093567190ab1671909316719, 0xbb987190ab987190ab587190a496719, 0x5a906210bc1c7190ac1c7190bbda719, 0x62d0621082906210729062106290621, 0x731062106b1062107ad062106ad0621, 0x9ad4621062d4621083d062108390621, 0xbb1462109b14621073146210bad4621, 0x9c146210bb9462109b9462108394621, 0xbb1662109b1662106b166210bc14621, 0x9b586210bbd662109bd66210bb56621, 0xbbda6210bb9862109b986210bb58621, 0x73148210aad48210bc1e6210bc1c621, 0xab94821083948210b3148210ab14821, 0xb3168210ab168210b4148210ac14821, 0xab5882109b588210b3d68210abd6821, 0xbb988210b3988210ab988210b358821, 0xac1c8210a41c8210b3da8210abda821, 0x629272905a927290ac1e8210b41c821, 0x6ad2729062d27290829272907292729, 0x83927290731272906b1272907ad2729, 0x73147290b2d47290aad4729062d4729, 0xab94729083947290b3147290ab14729, 0x6b167290b4147290ac147290b394729, 0xab5672907b567290b3167290ab16729, 0xab587290b3d67290abd67290b356729, 0xabda7290b3987290ab987290b358729, 0x62d49290b41e7290b41c7290b3da729, 0x9b14929073149290bad492909ad4929, 0xbb9492909b94929083949290bb14929, 0x9b1692906b169290bc1492909c14929, 0x9bd69290bb5692909b569290bb16929, 0x9b989290bb5892909b589290bbd6929, 0x9c1c9290bbda92909bda9290bb98929, 0x5a928310bc1e92909c1e9290bc1c929, 0x62d2831082928310729283106292831, 0x83928310731283107ad283106ad2831, 0xb2d48310aad4831062d4831083d2831, 0x83948310b3148310ab1483107314831, 0x6b168310ac148310b3948310ab94831, 0xb3568310ab568310b3168310ab16831, 0xab588310ac968310b3d68310abd6831, 0xac988310b3988310ab988310b358831, 0x62d49310b41c8310ac1c8310abda831, 0x9b14931073149310bad493109ad4931, 0xbb9493109b94931083949310bb14931, 0x9b1693106b169310bc1493109c14931, 0xbb5693109b5693107b569310bb16931, 0xbb5893109b589310bbd693109bd6931, 0x9c1c9310bbda9310bb9893109b98931, 0x5a928390bc1e93109c1e9310bc1c931, 0x731283906b128390729283906292839, 0x73148390aad4839062d483908392839, 0xa394839083948390b3148390ab14839, 0xb3168390ab168390ac148390ab94839, 0xabda8390b3988390ab988390ab58839, 0xac1e8390b51c8390b41c8390ac1c839, 0x73149390bad493909ad4939062d4939, 0x9b94939083949390bb1493909b14939, 0x9b169390bc1493909c149390bb94939, 0x9bd69390bb5693909b569390bb16939, 0x9b989390bb5893909b589390bbd6939, 0x9c1e9390bc1c93909c1c9390bb98939, 0xbad494109ad4941062d49410bc1e939, 0xbb9494109b949410bb1494109b14941, 0xbb1694109b169410bc1494109c14941, 0xbbd694109bd69410bb5694109b56941, 0xbb9894109b989410bb5894109b58941, 0x49082000410820bc1c9410bbda941, 0x69082000610820005908200051082, 0x648820005c082000540820004c082, 0x4a102000421020006d08200065082, 0x6a102000621020005a10200052102, 0x541020004c1020006b9020005b902, 0x6d10200065102000649020005c102, 0x5b202000532020004b20200043202, 0x5ba020004ba020006b20200063202, 0x5c202000542020004c2020006ba02, 0x4bb020006d2020006520200064a02, 0x543020004c30200063b020005bb02, 0x6d3020006530200064b020005c302, 0x64b820005c382000543820004c382, 0x4990a0004190a0006d38200065382, 0x6990a0006190a0005990a0005190a, 0x6490a0005c10a0005410a0004c10a, 0x4a98a0004298a0006d10a0006510a, 0x6a98a0006298a0005a98a0005298a, 0x6498a0005c18a0005418a0004c18a, 0x5428a0004c28a0006d18a0006518a, 0x6d28a0006528a00064a8a0005c28a, 0x4c1920006b9920005b9920004b992, 0x65192000649920005c19200054192, 0x542120004c2120005ba120006d192, 0x6d2120006521200064a120005c212, 0x64b920005c392000543920004c392, 0x5429a0004c29a0006d39200065392, 0x6d29a0006529a00064a9a0005c29a, 0x64b9a0005c39a0005439a0004c39a, 0x4c3220006bb220006d39a0006539a, 0x6532200064b220005c32200054322, 0x5c3a2000543a20004c3a20006d322, 0x4bb2a0006d3a2000653a200064ba2, 0x5c32a0005432a0004c32a0005bb2a, 0x4c3aa0006d32a0006532a00064b2a, 0x653aa00064baa0005c3aa000543aa, 0x5c3b2000543b20004c3b20006d3aa, 0x40006d3b2000653b200064bb2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000bc000000a400000094, 0xde4000000f4000000e4000000cc, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e6c00000e6400000e5c, 0xf3400000f1c00000f0400000ef4, 0xf9c00000f7c00000f6400000f4c, 0xfd400000fcc00000fbc00000fac, 0x102c000010240000101400000ffc, 0x10540000104c0000104400001034, 0x108c00001084000010740000105c, 0x10b4000010ac000010a400001094, 0x10dc000010d4000010c4000010bc, 0x11140000110c00001104000010e4, 0x11340000112c000011240000111c, 0x11540000114c000011440000113c, 0x117c00001174000011640000115c, 0x23d0000031d000000ee0000015d, 0x11d000000fd0000046d000003fe]
private def sub_c_0_0 : List Nat := [0xc3d87710e1d0019a30f61dc4187400668c3b87f0f000ccb8730ee1ec3a00332e1cc3b87400665c398700066c70421f38000141999c13820019af360a0140003375bd6299bc00656cdb9b80058acb196736800cd99ac44889, 0x706001c166c13e27c00067cd2ea1d4000c439b1c10670ce00310382c6588400620ccd9a718e200018830e61fc6188000620ccf99717e2000187f0e620c5d88000620ccf99716e200019a73362cc400030ee67c4587c00668, 0x16e390af37e71e4a31680013e281beb81700df05b8b70001a334ba774e00033b82cd9881ceba206c8d71a3a171988b16000cd6e0b36068c400e01b3a0c68331c5622001885c1620c67880003a8cd6e0c3406800027f33383, 0x37f8b0000670d19b335838742e89cd85674200317234742e84002945278b7170000cee0834383cd99af10ba7140ea1ce8560a8e801b838c5a574afb7c72438c6738dc5a0003466bcd819c4fba7750281ce8567400e1cc37d, 0x6ce30a0000140e01bf63019c4fc0006719b889d10ce0001a1c1e6ccd6ea02b2d719ce801b83871a38c66b9774a4fc9eb9319a000503807398bf1800074e27caf8e46fb8bc00067cd79b03462c0ace6dd0234070e85cbb98, 0xcd819c500567400e1cc39b37e335bf0cd00019f3666b0d028311398744158df8cd740e031723472e334000a00cf9adc166c0d1881d413f700159d103806ce5b1a1bdc60e70a015e37a001c1e6b0cee0b360550ace55d1140, 0x740159d1036c68e1dcea3572c855cba131c8dfd0a8000cee63388000d0e5b21000cd590b20800cd590719800cd99ac4c6320018b318e31000e70de8cd468b5dcae310019af3603872a00033ba25ae000343a04680003466b, 0x18d732e1fc778d400635ccf8731d6350018d70f668c738d400635c3d9a31c6350018d733e1cc6f8d40061fccb8d71b6350019a733635c6a001d3aec5d8001d42e0ce40005037e72e0003466b0cf9b1c162074e27f183a1, 0x734000503830d19ac33e6c7058d5d389f37ae801c3a20a98f81b93f700e690b1bf732e7b1839c72057d19b8173200050068cd619f36382c6ae801c3a20a98fdbe640718e409eb900018d5c1621c7b8d400635ccd9a71e635, 0x1a1cde3b000e9c7263a000e690a639001909cae715ae3350aba1738e5f392ecc6d8de70e380001a270ce1000e68e6e37000e68eee360001a3358677059b3103a87338b31739b0ace75d103646b8d1c60e3171889c4a15, 0xcd62831f396740e290a0556fce45d18cc724e909f13e0001a290d210019b1c1036c480030ee25c460030fe67c3b8930e800c3f99f0ee23c3a00033b9dce600310ba72bb9a40066bcd815b33000cd6e0c2ae3d00027dbfe3c, 0xe68ee676001885d3b0961200310ba75d4ba8005cfc979372864fcea00191dc867d72b1c63972e4ff1662ec5f8eb392ecc762df1e63dccd9a739ad7c46a5523b95c49485d1b874ae6f1cfe74000e689f3a30018d434383, 0x5af9e466a15742e79ce67acf79f1492884a79f73f0000cf4cb3e80013ee073e00074e57f3d800140df33d000cd8e082a679000c271ce7672e4ff1662ec5f8eb1d8b7c7999b34ad7c478931138742a82b3be7800019e78e77, 0xb9ecf987dc8bc0d4f4000062ac52f067f000dc992323b3761ec9d9ab70dc196e33c0971ae064162cd55acdf8c8991b3a327671792e565c63ac7d9f615be592324e4aceb96975657b3acbad9330c1ed6ef7b09cf1909cae71, 0xd0400191681c72e5c9fe2cc5d8bf1d2e1c762df1e63dccd9a739ad7c46a552cb95c49485d1b8748a6f1cfe81000c8b21395ce2b5c66a15742e71cbae13bd8de70e81000e9d70ae1000c8994d8465ace99bd93bcf6273fdca, 0x19c00050380d0e00335b83125a180066b70626b42800b7f61ee2b72b9175b405e76e16a2f265761ec632e5c7cb5a10003556a778740000cfd672c4322653613405c5b199ff41dca67cc7aeb67e0018c740e82d06001d42eb, 0xc779996bb95c858e74568b80fa30000a080f01c0039a417a2c0039a3fda2800631d0da174393f37ba233de3b4699f1cae715ae4a33c8cd73ca49c7a7a515093448001410921200073433b44000750281c015e24ee71bf0ce, 0x73473348000cd6e0c4b8970019adc1872d1e002c4dcd61fa380036b6e4c9ad465761f96b2e5e46d383f0732f63005b46800c63a11b5dbfb0f715b95a0b94cd599e0fd0ada6f3b706b36a2f25e1caec3f2e65ab9ba1b44e2e, 0x6c1785b235fd1b7374730fd236a2f3b70d0800347b2212fa4721395ce2b5f3367919b8ed0aba173ce733d397d119ec9467c524e3d22284d25a44000a0829a4800097d1ec8b1ce9040cfdf48800140fddfb80073481903000, 0xb80c5daaddfd280034632d674cdef3d8bd00c3ee6e93001622e0317d18002c3dbfd09622e0317d08002dfd87b8adcb3f5a0d0995ac8d9cb51a01935c8d1d62d8e36966accf07e840016fec3dc5b88dcb3f5a0d08cfb46366, 0xcd1878c9e9d00027e0369c000e68f8e9b001a3ed0592692def0de32c73a409fbf7c5881f4bb0ed31a64f369a0019a0f31e600019e72e9900019e75698000e9d8730e000ea17b697001885d3adfd2c0019cb3ab89a5400588, 0xb99e466a15742e79ce67a61d9ef3e2924854ab4fa60d340030f2604c000033d25d3e00033d2aa54001c16210b81700068fb24e5738ad7ccd9e466e3b42ae85cf39ccf4e5f4467b251a6d0b67cd38a4b4eb8fd249134f000, 0xb40cb59d337bcfa6ac5e80b90cf9b5b69b95755afb18c1f8399b6a000164f4a329b88cdee0d84d2adcb4d58bd2395b4d000b278cad0592bcf819a7349bd9802cfb7bc37a534ab29b097119bd8b643a5b4d64272ba7b38ad7, 0x84fa900009f84f09c0066b7059b03462013ee9f10e1d0700d9d063470e6f71429570257713627d460033638213827000631612bab439bdcf68d33e3955af9e466b9e524a2129e7dd44001afb61c1fa840067ed09a4ef0372, 0xb657299a684001622e0310d4000342372cfd68319693bc1a82c45c6b81a5190b5568f6a2e43706a4cf9b5de7b9ada750dcabe2cd199e0ec1fa8b525afb61a4749800b6195ad8000c62271b862ec7799b39ad752ba8d41a8e, 0x83d07800685d17a9f54000735a9b53800428773536a6000e0f358a06701f600ea60019b1c1071d4a00335b830fba4c00372cfd68342693b3764db832db5171ae06a0caed55acdcdcb56f2e45e0cb8d1d9f36bbc8da748ea1, 0x7adab40061ccd043356000140fc7558000cf9b034383cd6e685013fc598b9cd8567440e1cb3220e4731f8eaa0018c749b3867da175464272b9c56be66cf23371da15742e7b3d397d119ec9467c524e3d2aa8a83daa4000a0, 0xcfb6c974eb1cfc00318b0972b9c56be7919a855d0b9ecf59ef3e28d524a229deb100019e9dd3b000e9d74ae9000e0f358a06441c92240ed6000318e936718e73b67872faab55e2fb71ab05beadd5dabc003a7293ab8000a0, 0xd0800318b72cfd68342329b1171ae0327671a4daade7b22dc1acda8bc96fef05dfd40c872bea5cb8d1f2d5cfb8ed7db0b19bfb83f54df2613abf21395ce2b5f3367919b8ed0aba173d9e9cbe88cf64a33e292510e3d2aeb0, 0xc69ad40030c72b9c56be66cf233757a15742e79ce67a721a5d70e7bcf8a4946d2ad6557f59aadd6800033d5ad6600033d5fabe0030f66742fac800635c7dabc0062174ec3186000bf57d321e446d191b28648c9393f2564d, 0x766c862bb0d700033583b07600191656b6d64d866b4c848d31ce3dccc6f5cbe735af8b14aea346b89311697c74b8541eb570ee910ae3c378839cfe984d468a11eb6087adc0038208610c00067ae5ad80009f84708c00620, 0x69d64f4a329b09a6991656b78d56e2337d2ac4ae7dca6816db19e4163d8518ddd3d08d4ed3dc1c658e5cb93fc598bb4be2fc74b871d8b7c798f733669ce6b5f11a95d46e571238a506e8dc38e9378e7d35423087ada8d9a2, 0xd2eb873de9b42daeb5d8237d3a708deb70018733411b2360004fbe97d2001c10230460030e66725baec003955af9e466ba173ce7338a15cf59ef3e292ccd8ef59a19531a7f5ca605fb4ab5d000750bf57e8000cf59f5c800, 0x164da76946536134d6b7647a500059369da5194dc4b09a6b4adbc6257298db1e6aacdd91656b9ed02db633c83852e9e846a767dae60d66cd26d3e06b837b3196b7c31ae321395ce2b5f3367919babd0aba17399e9cbb90, 0xd05ae800631c721f2c2656caec8b47a44cb3a4b5beb0d0477b5c6ba0001a2766b800187b35248d6e003363820f81f0005c1ba6cef4d00074ebdf4a000cfcd3b4a69acfc0034d355b80ca596dc4d34002de5df652d66e069a, 0xd7b95b2bb22d1fa432cbf7d0473f556ba0019a3351cf39e00318da8624c8ae5658d059675e8000d14b35e000c6361302395ce2b5f3367919b8ed0aba173d9e9cbe88cf64a31ce9bcf8a49c7ebab50c49915cacb077b2ceb8, 0xb95afc00370cfd8c9b9355b80ca596d84d75af9b5ebe001af72b5a76a6da6fa6be000c458d5f4d7a00318d84c09a52eb341d341f35d6424698e71ee6637ae5f39ad7c5d88b1d295d468d52a624c79ad5c3ba4378e7d356bc, 0x72fa233d928cf8a49c7a5551507b5400064395b2bdd8c2ace324649c9592f2d65dd83b0aff344b65839986c1000d25a560ed84001a0b3bb95b018b6a1b41b04005f0cbfb0000323b416a1a4b4acacc6aec60fc1cce1b0b41, 0xc5f8eb170b7c798ef34e3dccd88f39ad752a9f1cae24a66e8dc3a6a378e7f620000d14ce99800c62c031ce9b3ff3cb618000d13ca790007347fcff800750c0180000c63a1749ea8c84e5738ad7ccd9e466e3b42ae85cf67a, 0xd378df63ec10001a2726c7000ea1c1e6b0cee0b36620c42e9c4f868c5cbd97039b0aa159ceba252a0d91ab81c68e1dc615d2be393113926fe6f1cfa6a48b49363000694cc6d96c50018c5a05bcb95aa32cdce601b0dcb93f, 0x67162b2cd8a001772f7b3bd8200318dbc653702c467ed28dc9b5ebfd836a3625a764eda6ec6bf0018c76367227f8e74de37d8fb1000631b79622e06bfc09a532b6a0caec86ee5b8c6790722646d83b1362da0d8d9c89fe39, 0xcb9afb50657cb573ee3b16676c66d05f2d517cf50ebf000ce1baea8d500019c5a8b3ac8d9231668972ad931d682cc3076be0018c5b867ed28dcb5f5bc653622e0359bf1afef9341d83a82d458a647628005a862db12e5658, 0x74e19d0a21672cdfc1c0e4744e70dfec9001702e3588d4195d90ddcb43971a565ab4173d8b6c8001612de355d01786c8b11d7e002c56bf653612de355d01786c8b11b14002c5370cfcdcac45c6b80d55acdbc64ece2c8de4, 0x2ba9101c38171ce61d11be250151c7b9e5246f800635140e9c4fb820d19af36067c3a4fcdeba0070e61d11bf738151cf3802bee054962dc7ce6764b90c5685093b9bc4d89dc2e2916ae2314800c558a7148000d027f3666b, 0xb1773d8a62b001a4d9c588647681a55a1c01a3190b5fb17729a0dcb71d90b1ce76d558a80063172b9c56be7919a855d0b9ecf46fb3da53cf8e38003831401a1d3e21cd627c33b9a7059b0393227004fcdee2919d039cdba0, 0x6c583f65800c62ce2e0588d2965f5f352c56bab6564272b9c56be7919a855d0b9ecf59ef3e2924cc94e96eca00019e96d2d0018c71ce7672e4ff17e3ac5c2df1e63bcd399b11ad7c49889c3a153db3b7650000cf3b676800, 0xb1165f5f352d95b2ef95f3d51af800591b8cce2e068c6cd686e534a689682d7b1d66006365800d82cef545f0d940019c5c0b118aacbecad97681a55a1c01a31afdcbb94d0715000670c918b5a1b94d118eb1f6836bee5b30, 0x17cb60ecb0018c74a656643b12d0da0695b2000323b40d25a55a1c00c8593e91cdbaf80058acfcdcb5fb29b1171ae0327670d56c8ec8c55af991da0b50d29a95a1c017736568c661836f9ea8c54002e3591671b23155c0, 0x6d3b20005bc6a6c834d5f46d3b200062ab159f9b9329b11afb646cc64fb35925a0692d2b006be0018c74a5a1b54d2b625a0d9a00318b72cfd62b15329b11afae0355d299b7625a0b50d25a5352b43803466cb6d6da6ec6cc, 0x624d4f42369d99aeb5d000680da6e569a67575b66000b08c8b2b5b6c67906de3126ab7d1b5ebaba7a6aeb613675a12e7e840016f31937266ec9b5d6ba0016f1aad846e5681a4b4ac01a472b5a864d62d9d335b69b22eb6c2, 0xda000033d34d9e00318e94c73a29cb93fc5f8eb170b7c798ef34e3dccd88f39ad752ba8d41b95c49889d1b8742a6f0f6ecd73fa657c26a31348f67000cd1878c49890018857c2f800019e79ecd00162ee5312d98002c25bc, 0x18c75f5bc6ab702c267eb158ab64322cadaead3b26b836d970b23625a53665cf681a13436cec84e5738ad7ccd9e466e3bd5e855d0b9e7219e9cbe29d119ec9467c524999c7e9f4f486767eb3da04b811bd3d080031094f, 0xb5562800631d7d6f1aadc0b098aac567ed29b2191656d099b768e840018c7416cec72e5c9fe2fc758b85be3cc779a71ee66c479cd6ba954b2e57126bc746e1d351bc73fb4400631d05909cae715ae3350ab97d378db5c6ce, 0x24db48003a81c7b200034a69cdc9aadc8b9acf9b5b636a57e3026bac88da723615c13927256be00192304e09001792ff344d740032cdc2cb797342000646c8ace62a0019f9b958ac55afac25bc6ab703425a1695681916ba, 0x52ba8c5c395c49889c23a370e8547e9bc73e91541ed582bb5b69c62d6d43880844364ed76a800cd611022000cd1878c6ed6000b5f39ea350705691ed35f1adb66ed4daa0033461f34db5000382075b4c0009f82b0540039a, 0xd77b540063172ab5f3c8cd742e7b38a15cf59ef3e292ccdabdc863b43e99759a1852f4ab5cafddae00318b72cfd629a75a1695a035d5e1cad9caf7694c658e74539727f8bf1d6c8c5c2df1e63bcd38f73362370b9cd6bed2, 0xce6b5f51a475070576b800c63629a762ab1395b3967eb42d2af76946e57858a5cab9ecf98edd3b91a035d368c1fb5721395ce2b5f3367919b8ef57a15742e79c867a72f8a74467b2519f14938f4f5b5f4fecf431b4359c9d, 0x88e0bc0061eccf9a90e6dd0019970f0b0160001c102f05e0005041cdb80004fbeb7d6001d38d51aa001c1ba80b7b6c0009f7b9b68006684028040009f7f0fe00009f6fbb640066637b9cd4aed80018c73e669c538bb1de66, 0xd9e584b325b9400bc0061e4b696c0062174ebfdf5800c63a1b2b314ce56336c63b4698b9cae8727f8a7446715af9ef17928c738dd0b67919bb65fc6af73c46ce7a01720a4b6d4e171e584b36db1aa9e9f5ca0db80bc586dd, 0xb14d3b155eecfda5319372b196e196b3a66f8ced0d89c97905a5336cad95f426bebc3b558a6a5ce972ae7e8067cd058fe06d7574f09ed7db00bf1da347d78b9cae8727f8a738ad7cf64a31ba16cf2335fc39e236a493c6da, 0xc63b611a3955af9e71de2e19ae7949687c5fabdc813fc73626da87c64d676c7b2f4cda7f596b355b57d734e1d7db576f6df00187333e1ecd64b50e8247a1b780061ccd19a888ed50019a30f66a319af8006215ccb9800631, 0x6d372af9b14dc400318dbbdb18ef1768827e8d1cae71d0e4a16be7919ae794938fc6f8a6c534ecfda53195e1d72c53685ca67d74ee46804f581af23685f128271986d3af3b7100070406f708000cf99f0f525ab487770000, 0x19ae794958a69d7b817b24cfda5170a42dc1b871492ad3e99ace657d09a0eddb0f52fb89a0b18babb8800631cfdb611a3955af9e71de2e19ae794969405eb859269f4cd6eec534ebddb590fd9cb96cb7713556a5722f233e, 0xd00c52e45ca67db9400631db08d1caad7cf38ef170cd73ca4ac534e05ec92ce2e1bdd9fb4a657485a134fe834cc96f71326cb579371e80629722e533edc80032e5ddcbd97f71800c63b631de2ed0f8bd1a3955af9e757b90, 0x64967170e2abdd9fb4a6d8c768d31739527eb5f1be7919ae79496df485b934fee5dc49752fe13dc400318e7edb08d1caad7cf38ef170cd73ca4b4a02f5c2c92c534ebdd8aace13fc6fb7d2169f4cd95f4268364d96af26e3, 0x7466f1cfa45c44857212e1c557bb3f694b1395ce5684d33a0cf69a8dad6ef5b30f575b92e433eb957558a318bc37cda9369bc9b90006315af9cf51d8a69d9fb4a355d015faf22f850748f720000cf5fabf000c63629a702f, 0x64c95290ee7cafba19f341bac0bc00684d0796ae56e3629ba0005b5b3b63d97ae63dba6772eb6dccb33738000cf5db73000cd187cd06e50018c77167ccd38a6c534e05ec92ce62ec778f73de7ac758f311e665af891c3b95, 0x5f681a558a69ccdd935a8cad95f4265acb9b8ef2680d23722e858c67da35afb33b95a3400631b14d3b3f694c540bd922e1b39b8b3e669cf788f14e7ac5d8eb1de3cc7b99b39ad7d46e5712622746e1d0a9bc73e91772337, 0xdd78f1481bc73fbb000068a53bac0009f84b0940066c70424448800750c3586800c01839b4eea001a3ae86e90018c5b5b55bc2d93435ca66accf07e85d138bb1de665aee5721639d15a2e03ee400174f06b18dc40033f372, 0x6bec36f0df3123a1776666c768d31739527f9c71ca1142c80274c08ddba380039a391bb40009f811020000689d33a40039a42284400631122c3739ad7d469e5cae2452509721234d6ae1f3e23dc738f4dee6972f8b9d1e3a, 0x676cd6eaee4000d7d99dcadd8002c534ecafa1346b7205f681a3e7e695b899f68edc9a458d5cd61f74196b3ac0172aeab5f6317cf47000c63a5ac534ecafa1346b7205f681a3e7e694cfb725cdd1dba596b3ab957558c6ea, 0xd22dc19d6006676f588dc8635752ebb3bd1c00346d8a6e40bed0347cfcd29a768eb436c9b8691bc9b92e9e0d677a380058a69d9f9b902fb40d2b475a16e0d1ed9691bc8cb72be84d1acf9b5b1adc9736e8363bc3bb30760f, 0x4a74b772000635a47006ecbbb7cef833bd1c0032c598cb597346800cad662cc000b9b625a9323b51a000058a69cdc817da0d1ba3b2b585b2362d99e8066b721b5b69c1e0bc0068dcfcdc817da0695629a768eb136a2c1d8b, 0xb90dad9f67ed298cad05a8694d1db8352b43a32e868eb5fb92eeeecc01ba9b4ea1c1f7c7526a2d1c00318aeadc99cd6bea35258933e6b570f9eccde7ac758f0f69da9dbb90006315d599b3c8cdc778bb43b9ecf79f133292, 0x5f622e35c06aba3b2b6a0caec86e6e5acb9bbad062addf6301780062d9d37780069cdc9a5347b436c9b8691bc9bb80002fb80d56c534eb8d621b9680d1ba399132462d6333a68e0018c6c534e05f719b9588b80d574068d, 0xddc00318ea0beb62352b2169d6472bdc0b8d7bb4a62a62d9cadc5cab9f8cd9f341cb5906f965cc86d66f26d7db18ed1a62e72a4ff38ad7c6e85b3c8cd7f0e78e7a92d1cba929ce0a5bb5b7800013efcb47000b14d3b3f372, 0xb16d29a3b706a56870068cd537777633e68383754800c62d3ae3694dc972da0b3bdd97bef86a9d52002c534e05eca6e3327b23701aae936716233f6326e5a832bb21de1681a56eeb43971ace5ab8f73d9db19be5aa6f9ea1, 0xabdbc417800c3d99d176f10001a2af55e0019b00f01e0018c73932427e6f71ce374693a5cae463719c56bd7542c0f7476f00019b01e83d0001a2bad750019a30f9b8370001cd1d8c8c00322646c88001a75c6671702d05a8, 0xbbcd4ac5000c638c9b967eb14d3817b29b1171ae0327671a4daad91dddaa71532462d9cadc5cac66cf9a0b1d63f90709df26b2d8ed0e06beb73da5362c89aeb07e486616bd9730cde18bb1de66db19cd6bed748ee540f6eb, 0x4da0005042084000050422844001aab52beadc354b72b24c5b19666db0b5f6bb950d990b1ceba80b00cf9eee0019a0f99f300028201c0300028202c05000e68f7eba0019b03606c0019adc1888d5200310ba75eabd40058f, 0xc73aea02c033e7bc000631d52dcac9323b718cf20b166ab8c9b8352beb90f7763b4698b9cae8727f9c56be7bc6e85b3c8cdde19f1cf06c4ccfe21169dddc00318e66cf23371de2ed0ee7b3de7c4cd08a1026dde00030f26d, 0x671906e366db14bd777604b3bbc1a26e4b436c9acb46bf19137933bb8f7532831dc9f84b26e49c9400324649c95924005f2c1ccf779000b15aa736b556e564b19604b3ad12d0b59bf172d9db6fbb0c76f8891de0b5dcae42, 0xde4002c1d8f64dbc00037205f649aae80b0763ec532662d62340000d01bbb40000ddd741acb63b43735a2326b3bbb80032d66f686e6b446a5677770005eb62191e80b19b93400006e40bec9329b1170191b5562d6e2df633, 0x671625975b2b66d1b400006e40bec9632c95a02e06f0de4c8b156f3deb92800631d53bd321395ce2b5f3367919b8edd0e8727fa21cf67b2519f133292844e3d426f5001aa71ceba40d0177a000b4f6a9b86f3001626c6337, 0xc7b99b6c623ce6b5d23b95c49485d1b874ae6f1cfa070018c6e0355b90dac17b72b256218b5be5d8c8f196a967b7631c639d74e5e02e2fd9081c8d9cf16efa276e6929788dc2a07000ea0a594b000281f43e800161ecde6d, 0x7b40031094adec00318dc0b256218b5be67171b54b9727f8bf6462e16f8ef34e66c46e156bb95c459090aeba80a7448dced7d052f7a800c62dc817d92ce5702c4316b7cbb191a07b8d8e31cb9727f8bf1d62e16f8f31de69, 0x646c59aab59b716fafc2ecd019c903b38b8daa77ae39c6f909cae715af99b3c8cdc76e8743e29d10e7b3d928cf8a49c7a68845add36d2d841bd8363da9304a76aef79779280061cccf9a8966f7001873339292520004fbda, 0xd750148d9cf7d0ec8a58bfd33adb72ef80018c754e39c84e5738ad7ccd9e466e3bd5ee850ae87c53a21cf390cf64a0a467c524e3d34422d6ef40976f6d67a7f596f80018c5b902fb258cb25587b26dc196e04b3b63ec45c0, 0x8450675bef80002820cc190018c75493fc5d8ef332d772b90b5d08880a73cf7800734220440007079ac502141107bdfe0880018c754d9264962170e81df0e5c9fe2fd90353170b7c779a73362370ab5dcae24c45909c5215, 0xccd88d6bb95c49889d1b8742bb9f6f800c63623782f56458e71be42dbee573e2d7cd39ef3c8cd725b7c0037205f64992588652c558a5d0bc2d577c800c6364b54ef8b7cc56df9efc73909caad7cf2335d0e8773d9ef3e266, 0x5afa8dcae24c45909c3a15d75bd202da73286c9b8326c0d6248dbe8297a64d118922120b73800c62dc817d92c94c92c46f0652b8719322b6b6259b87c64d8137c5eedf36fb41e81b8abd76fb9727f8bf1d62e16f8f31de69, 0x9cd928006212a7be80039a3d27a4003a85e4bc80063172ab5c66ba1d0f9ef3e666c7686452989887be000665c3c2b456800c62dc817d92c94c936fd9cd536dac43295c38c9cb93fc5f8eb6462e16f8f31de69ccd88dc2e73, 0xcd61a835000c62dc817d92c65929922e1b10ca7786dfb6d67354ee7c73909cae715ae85b3367919b8f31dba1d0f8a74439ecf64a33e29271e9a21128445169ecfb7064d81ac4e9d15bbe34faf5decbcb4e3e99207a77d10f, 0x17a00034560ac000318d925c2bd589323c67905cae715af99b3c8cdc77abdd0a15d0e4ff14b9e7219ec9467cdb2a493369f4322951c6b3d9e4b811c9d8450836806abef90cbf96015aeaf6f800c38580b0000c385fcbf800, 0xb78c4adf6955eab876fe424698e71ee6637bb61cbe735af8bb3e63ad91a8d1aa59c4988b1e6bcd6ae1dc5ba442a639c51bcd323a5cf9a2312440e1220d6d3f2b004317bbdf73c037521ab6f800cd808b73800ccb87f350bd, 0x35200066e66aef469616fe0001a2bbd770019adc1837dfa00318d846e564ade312b7da557ae32c848d31ca06ccc6f5cbe735af8bb646a346a967126bcd6ae1dc598e80bbeeb04da547bf00038304bbec00631b2561191d88, 0xdbfbcf7e6fd72b9c56be66cf23371deaf7428574393fc53a21cf390cf64a31ce36cf9b675c2924cce3d42422047bf8d4b9419e301c68b5dfee2380913d7e00248431e01c0400665c3c28780000c6250c94eb3dfe001cd1a9, 0x760eac8dbab0019970f8b9e0400034571dfc00332e1e0320640061ccd044b7e000734670ce000c6b8ff6f8006e40bec966dd7eca593d88de6c935f800c639b6db64a6e40bec9632b096f35fb236aac4ac45bede1a57412f5, 0x72b9c494688b80c5adf338b8d6d7190cf728e4cd4974dfd2601ef02495468da0c876032000631ccd8ecce372b24c92cd2f5d8e8d066ba1d0f9ef6ce7cd118a5caefdcf3abf196fc227789c401971a33c83b94353bf81ef02, 0x931af9250ab8457d411a22a9bc0c0061ecce88911000ccf9ab0f66514c870c8a78447118550abbf22ac00068afb5f400631c5b9cf3363b338dc817d92d7ec8b3964ab2f61194d886496697aa3419ae849fe37d8fa1f3ded9, 0x19ae8714d92b10c92cd2f5b80c5b19e41b09bf95dd7da31c0e57ed0beb90d1b26d2ff23a57800c3c8d91b000c63702c958862d9cc66e66468e868c62dc766733ceaf16ae2343e7bcf9b7f14e4027ee573892873d6f89e974, 0xd0f9ef6ce8872bbf6e0316b7cce2e3355b6b8c9d58c871a2d657ed4353789ca0c0e085d0a416b85f4b451a4a91c3200061ccd45acb5800ce79991a0cd7424fdcae71d0e4a24c43ae07c1000665c3d9a8537030019cf33234, 0x2530be57c9825dbf089dd9710065c68cf728e4cd493ddfcaee8c54d44432000631dbbafa63cbb5d92bc00631dabbdca44bb85e00318e2dce799b1d99c6e40bec96bf6459cb25597b08ca6c4324b34bd51a0cd7424ff1bec7, 0x72b9c56b99ecf233743b9ecf6a4b3e19e0018c72537205f64b5fb22b08ca6e058862d6f99c5c6b2ec92cd2f56ab6d739673c5b99b3c8cdc768d357edf7426737eb95d0e4ff14e8873d9c73d928c6e85b2067cdb3b1d198c8, 0x1b775f706bb3788f9eb79b4f389a7070018733393426800333e1ecca87453c45e0c001c181de0a00034559ab200318e4a6e40bec96bf64565ec2329b10c92cd2f5ce4320cf13fc5c91f820c80001a2927040018c71ce42, 0x9b1c1f84ed5defc1aecde23e65ae6d3ce45576400631b8164ac4316b7ce5c9fe2ec779996be24c5e2df34e2372ae2879e2242ae8f213cc07f2038142be113b6bc1d1087017848000cf5e2bc0007058842d7080019ac1f83f, 0x190001cd18f31e003188c8c94dc817d92d7ec8ac2329b816218b5be67171acbb24b34bd5aadb5ce58c8cf39727f8bf1d6c8c5ca55238b7c798ef34e3dccd88dc2ad772b8911aba3714e1dc59bc1e67b5cfa20ab24af82a9a, 0x3c678c00631ce79e757edfccd8ef17629c80335cf687cf79f11993f468e5738a162504a8b342f95f26eec800c62dc817d92c95afd91672b0965d94d88b80c918b59ab7cbd59c5c619176739e2dccc63f1de2e3384ff63e37, 0xcaf966e3b196ab7d6dc633c8390f2264bc93854f1b3bd0f9ef3e67919ae79336a5d5fb7f14e404668d1cae7142c4a1d5bcd04792a4c6ddd7d2beb0a9c5d935f5f800c638ef17687468e577b948ac392800067ac35840039a, 0xce595ec259a6537035035562d7d6ef5bec869999c644b8d96725dc7c92ced8ce15c26a2aecbabd7e86217caf930eac00631c5b9cf3363b338dc817d9219195991672c5c4ff1bb24b3561194dc062da82ef2f5d8f6f99c5c6, 0xb8d96754a68c97736e3c22c92c652569dc2afe19ee13676a0584d87cfabb383800644ce31c58cd7e00318b7205f64864656644c92dc633c839cf3ceafdbf99b1de2ec5390066b9ed0f9ef3e23327e8d1cae7142d8dc9462d, 0xc67905d5f0765363196b3a66f64dfc5beb869998b314bc37eb54e43845a75d5800c62eadb902fb243232b3226496e319e41d4b9cf3363bc5da1f3de7c27e8d1cae7142d8df1699ccaf8cae06a06aac5afaddeb7d90f226bf, 0x73da1f3de7c4664fd1a395ce285b1be2dce58cac632d66f64ee1af54cda7d0c6b3e0f08942228c0d3374ef090019ac127070018c739e66c778bb43e7bcf84fd1a395ce2859b902fb243232b637cf2335cf322c64c9352db8, 0xc5b9cb1932d66f70f852664d19ff85000c639cf3363bc5c4fd1a395ce3a1c9467bc538b6c969f5ebbd82e3e9921088b1a84c0dadcb5a6d92dc28006316e40bec90c8cacc89d5d8865361339e79d5fb7f3363bc5d8a7200cd, 0x191959913abb10ca6c2673ccd8ef17687cf79f33c8cd73d8b7395bee129098af0ab976ff7cb1e6309a2eae9f64cbd6f2ef90018c4646566e40bec95be629c258adf9ce799b1de2ed0f9ef3e67919ae792132275762194d84, 0xccd8ec17e32c5cdcac90c8cacc89d5d886536132bef967563341e844d1aa611284d0f9ef3e67919ae7921672d3fb67185e5e12dc2dfe061b02b5e3f0a000281e3bc7000e9c6c0d800195987e57b7796784800c62dc817d92, 0xb7da0f42659b9daa75d6e9d15a1a01ef90018c5b902fb243232b67264595f19673c5b99b3c8cdc778bb43b9ecf79f1d5d886536137cb3ab1890b41e84cb3aa5346e9845a7d37f0a5eb6fd8ab0f84173b433ab0018c716e73, 0xc6364b2b322b08c92c4397c5e2df34e2327f8bb1de665af891c3e3ac7872b11215ce595f7cdcbb7ec63855e564d70ee9e83d09c2d9ef0c001966ea70b000bd4f6e99e1400318e566456109fe2ec779996bb95c8595d8ab0f, 0x40ec5b7adbe5d881c00631756679cb93fc5d8ef332d7c44857178b7cd388f1238772b90b64385c758f1b902fb243232b6726458c9921cab10ca6c270c65ace99bdbeb86c518af0abc1aa75d6f4d330170314b236fa386800, 0xc779996be2242b8bc5be69c47891c3b9574790b1d63c190dc817d92c64ce9765c0d40d558b5de5ea7b7724edb9bbd4e8d7880a10f87000cd187f351a5dea00318f0d756679b902fb243232b322c6564ecd37065b812c45c0]
private def sub_c_0_1 : List Nat := [0x40e00318b7205f64864656645c36dc633c82eaccf13fc5d8ef1ea9572f8eb1e62f16f9a711e665af891c3b957466f1cfa45c858cb52f0eb7cc598a5c0bf578594b2dc876120aea9d75a7602f0e0018c503bab33ce5c9fe2e, 0x82a8811569d9b481c00631e1aeaccf13f6e40bec90c8cad8bb1de3d52ae5f1d63cc5e2df34e23cccb5f1238772ae8cde39f48b8890ae42ce4c8b19207e1d62194b2d674cdec25c3e14bd4f69a1d6c11202a0636581a8769d, 0xcad95d91672756679cb93fc5f8eb6462e52a2df1e63bcd38f7336235aee5712235746e1dc59bc73e91786db8c6790503d8cb0eca6c45c0d41a958b5f7b7d77b21e44670bd4f6dc6cb392ee3e49632cef0ae13b96cf5acf04, 0xc62e5f1d63cc5e2df34e2327f8bb1de665af891c3b957466f3216d880a818d9606a1c46f72be8d765365e50e000e9ca694d001885d38e2e2000318e2de1e00318e2fe1c00318e7be1a00318e2e75600318e326e40bec90c8, 0x27f8bf1d6c8c5c2df1e63bcd399b6c62370b9cd6bed748ee5751ea503d90941d9711343b5d116b7ac5388d8a7cd7308c33f63eda03861080e78389000cd0780f0000cd81c0380007344608c000140f99f30007061af88800, 0xc80335cf687cf79f119b95ce2dcaf2b70bd764991b24b7081f191aadadbf389d1a8446d044bf8b2fa9789800ccd8ed42228c0da75fc4cd07bac894c81e26001cd19d33a00318b72b259c903b4dbcadc2f5b236496e319397, 0xcf79f339e7919ae7b3363b40ed36f5de5c65a96cb8898449a2deb14e2362aef5cc686cfd8fb680e172f082784b70938b00040f8c9b901971a3fc83bc7e2a00044d97d8f95c2ee84e28001c1ba80ba17400631cf3abf6fe29, 0x33d90b39e2ddfae573367919a67738e3bd5fb7f43e2973d8c10b67bc818f33e233e27c538ab8840afe01ef165088a3034cd15bac9e38a9e2e3627eccd0019970f8bee2e00318b72b24c92c3b23b18ca6c6f1233d8b4cee87, 0x72b9c50b713d0f9ef6cf10cf98ef1ce2fb1b0653458d0018f321395ce3bf5b920769b795b8592648c8f19597d8fa946c3f878e815c401920ee36c6800c62dc903d9264961da6de56e17ad91d8c6536e31958dce5c4b1ce37, 0x686c7db45cb6c1831ad5ddb1b8bb1de66db19cf6b99ed4a7becbccd0018c5b959264881da6de56e0c9ed5672d26ce19193f37b8e71b99ec768d339e2d72a95738a16e276344485dd8f6340063140ed34dea3427e67b39e2d, 0x6b76c78c000b2ece2c1e59cb0c8ac7e95bb8c46dedc9ba4d018d3136cb7c7895a2696d7ad05b1650de2f360d6cfc58003556e179b89000c6281f19372b24c8d9258cb0eca5a6de56e168666b3864fa4edf5aac0cc598a5cc, 0x40ed431962ec7799b6c6735ae9b351c23507c640034f6a1c5acbdcad22d82f3e00693c6000338d2b60ecbd8fcb396191716e3177db1b51b99799945a0696cc748de7693807003686d6d6b05716000c8988dd2626d4ad134b, 0xce1c674393f37b9ef17e3933d8ed1a67cdb39cf16efd72bc4066e7142c7cb4e1b440ae200cb8d19e3ac83b9377a4f42c68f07bc6a86989d65b1e3814c26cfa49b000509a770371a000e0dd40580b0000503bd77a00318b70, 0x7d2080974d2e30003358200400004fbfd7fa001a0342c1fc700066db68c9da4de7e3600103b7299ad41a7d87b7f71192321b416a1b8136cdac9ef3d9f6933340063140eca58bdcc684c85b9324b50dc2dbda069ed4319718, 0x543c7c0061c2ea5d400668cd47578f0007fb3481071d001870bc1780018c666b7040ed3ee234be376ff19372c0d79da4f1ce319c38ce8727e6f714e7bc5e67b4da34cf9b6739b95e219e466e71720e790b233d3873c8dbfd, 0xd7dbd76a9cfe3d90c08175e3eb2225c86df48f12dd23d2416225800c3c8f11e000db39f1642cb95d21a448b145665b788b289712c00665c3c2c859000cd1878cb19600187b33a2b4560030facb5960030fac8590002a7d4c, 0x72bc4066e7172085b4e1b440ae200cb8d19e41dca39327b12df493590da4a86cae896001c183c95c00052eb28e12180063127e6f51a395ce285b4e687cf79f0cf673cf2335cf62fdb3c41c8233c538cf20decb884b8bc71d, 0xa86fdcda15742e71be39e2bee054962dd6166987ddfbc0d904927a8392180063140edcad034b69f711b858799b8cadbf1be30c9f48dc5b2fa5da4e70c37c674393f37b8a74467bc5f8e4cf69bc768d33e6d9ce78b5426fd, 0xd0e0f358a00face32b48627f8b31739b0ace881c3963b9c6187d9a6441c8e63f190c00033e6c0d0e0f358a027f8b31739b0ace881c396bbf781b20923fcfff8c0000cee0b3606874e27dc1e6b1419590a396070e61d1056, 0x7440e1cb656caf73f2d65cbbb770359fe7fe1ac00621c3ae9c4f8670d0e0b36383cd6e685013fc598b9cd8550ace754ab7e1c8dff178b72bb895d103670e0e09f1bc73ee59f8a4562b03443dddbb8248ff3ffe3600033e6c, 0x6fc4ff1662f16e57712e2e736159d103670e0e1cb39d4d8391bfb4f6a195b2bb3890c7738c6aab35641909ca64f79f8d86b6ccd5d8ada069768994b70b997919e65cb8f968358000cf9af36068706e685013fc598b9cd856, 0x6ce59c3e283940758adcab9ed0b2d254cb9732eeddc1267f9ff86b0001a335867cd8e0b10ba7c3aea0503836fc4ff160e3c5e2dcaee25c5ce6c2b3a206ce2dcea357e33180e81d00027c3466b0cf9b1c10a0c42e9f0eb9a, 0x6c9c7c00383cd6283425cfcb5972eeddc4f424a0e71b000e0f33e6ac3d9a04fba7c4219f0eb820d19af3639a14195b2be840face1a7b506fc4fc35e2c4386331762f1c9c635539b16edfecd0562bac3dceba2c4b89b13838, 0x70619f35b82cd81a0503a713ee6b2b657d08d3da83380fa1ad0a396070e61d10560a86fdcda15742e71be39e2bee054962d4ab21b5859ab20c8593de7e379ff8fb666af681a5da2652dc2e65e4679972e3e5a0d6002efde0, 0xcd19ab33911736159d10360718d1c565672c731c3b11bc0d96fd10490cc3cfe5936a2d5ce9e0499112158904000e0c33e6b0d0e69c166c736159d103872c49b2b072cafa12ee887cb996ae3b3cbe8c6a06a3d93459e43000, 0x744a553603806c8d5c0b96c68e1dc615d2be850e60e41c788b1362770a4fb5537f71685714126378445cfbd628476a4b92b2244b65e0d720972ae7aef684d8cfe2ff9ef7d0cba0b243268820007358803466b0cf9b1c161c, 0xc38e6c2b3a206c0e31a38a70f6f1b19fc5ff3bcd29da2235eae0c9709030c4391276830c00383cd6e0b36068c418744fe6a140ea334667c38e9f10867734d432b34f0d7612de311bc01c9915c4bd86fb1662e7361542b39d, 0xbc16f3425ecc598b975b9b0ace75d12954d80e01b2357034b1cb63470ee30ae8d71c838f113856fe854930c3bbb7d843e5ccb571d9e2edb9824e0c190154ed0f09129e325c888c3001880343a7c4387f35067cd6e0b36668, 0xc52850eeb9b7405741c381730e88f905437ee79ce2925d78b6762443a6d8d7fa78a6030c00382cd988433e84bba21f2e40dcb571d9e2ed4b94c8e98000d1881d3ba813ee69c1621cd79b30f6650cf9ab3461c69ed42e233a, 0x7405741c3816fae61d10e23e5b242a1bfe0ce41cf39c52494d75e2db833b122087298f34a092aaaec4ee633c63974c71000706e6b3589f7059b1d406874f88433b50cacd3c35d84b78c46f0072b8995f4210467430c9f9bd, 0xcafa107162c4ae96317381736574af8550ad895be39f744393110366fee49c39bc1c4001c1e67ccb9a30f66a1419ac4fba7734ea034382cd988433b4f6a01aee233a3182990e656b081cade657d097b1c013f37b8a50a39b, 0x42cdfc1bdbc623780e590d79a52896cec208e94d1cfd5bf64ea324c531426084d009c706d15cf696d5ed010400019dd43a774433dc68d09fa2eec9a4c5cb48c820000d1885c1e6bc3a28033ba77059b04fb4f6a01aee2656, 0x14027dc166b0cf9a30f66accb87f33e1c0d0e69d3e21cd8d3da85ec186298c66560d7610716aa428e581c3983e5711d11bf0a8e85cf39c42adf0afb814a770443bb217c1c9f8056736a4b16a44c7ce4119e29644ee10e706, 0xb78398755ec7642f922629439c1988de05be506c9ca64984b684c10a8c1394c5a28f0d2dabda0294000503a713ee083466bcd819c9f9bd7400e1cc3a237ee702a39e70057dc0a92c5a4a1cc9277362d4753861d40031ab83, 0x7341a335867140e9f10e67c399b32b0c3318d3c35d841c5aa90a396070e61d11bf42adf02b3a173857d0b37f2503382a39e702a4b16b9bc7c411c40b570c33dc993d0e47c9a85c44a770443bf07208cc1bba5346299913b8, 0x42ae85ce37c7218a46739e2be4a1c0a3352494f16dc148821df83b217c411c40b570c33dd2b933464f4a54fd298f34955433a692125a4cc0c30c00383cd587f365098201355f04ec0e74c0061fccae0f1ab8213f9a30f66a, 0x5da722781c8000d8db2dcf294001a133cbaa41000667cd0e0c33e6b0d18d4503a713ee0b3661fccae6b3561ecacd3c35d840e4c89a85c4cafa12f60c3438298c60e2d54851cb037070e61d12163e41582a1bf6ffc19cde3e, 0xce281c166cc42e68340e23182990e656cafa106185b6a0d3c35d84b78c46f0072b897b02b054736e831f0387303350aba1738df1bf390c52339cf1284287ca7614c52494dc7dc1e0c410a524410f7d1e6b1a2824aae9cbb, 0x70e590a1cc98c4ac2a8e46fee1c9f1bc73e86ade3110e57b2e094a10f7d2093cd634a756f912ac938176912001a132d254cb9732eeb633a60003466bcd819ce439d744a541c1bd7407200038375199f32e68c3d9ab1ae6b, 0xc4b89b13e29c598b9cd8567440d9c3e2873a6310e656b096f188de0cae74ca5112be974d8d112000e0dcd66b0cf874503a87059b04fba7cd18703462170257714e2c2bedf071e25c5ce6c2b3a206ce2dc2e56b08c89cea35, 0xc4f8a71662e2bee6dbe05673ae893603806d8889f38742b8a089342b94d95809d3b8241071000cd187b3566bcd81a1c10670ace881c39673a6312a03e9df5e8d71d300199f3461ecd41a335867cd8e084fe2174f875c095d, 0x6a01aee233acad95f42584b78c4771e5ab837819130f6c764ee632b679682e9b4b666cd18d31cc1d689b7912000e0dd409fc43874340a00cf9adc166c734e9f2b657d0830c2db5069e1aec25bc623780711c870257712e26, 0x52857dcdd2c6f81542b2ed1c838dd15316fe0e01b02227d591c3b8b3788b5cf822000d3c35e56cafa12c25bc623b8f2d5c16a1781915c467444ae3b3cb98c4ce45e6bced55955a2b40d2c89000656d66d05a26967200034f, 0xb9573d8520c6dabfe9bcdf458720005e6bcedc49f0000cf9adc166c0d0d3ec25bc623704a5104b997d18d5d3045a8dd10560a833420b9ba2ea5011000c3a281c1e2174eea03389fcd6e0b3639a0d0a4933b812bb89714e2c, 0xce27c2b3a0070e6066ba127e859909a47ea74c00382c6b9ac3409fcd828333e68c3cea1cd3a7c4219dce8cd0ace81d0e292bae042a63ec7f901198387304fd0b39c209731a7b500f6d15a5b3682d862d022e3309d09f357, 0x734281a7b50cad95f4206bb096f2e23220e4c46f00c30b638b71e5ab8221c89104044529cedfab997d02b05419a1058d39b74174c1c3a17304fe8bb9c42c7cb16a44a0e720e9da20eecb6035e727c6560a0220001a335e6c, 0x55872000692a47b84715582240030f66743a388005a0b2564f48de7c0cd2700334b7e21ec45c062e21c0068fb259c34f6424698e74866637afdf39e9d52a9b211887000ce193dcac00d8035800750e0dc1068cd619f3609f, 0x369c68e7d0db49b948900073462cc3800c6281db95a0696089a4e1bd2fa5994b70c659a4c3efacf9b676c710c758ed1a39072f8b9ca93533da6d6be2dcf2335cf2422249294271ac0d8026196b61c72246d5f25444800667, 0xd2fb10ee800c6281da7dc46537b1b85bfb0f33719372b40d2e25e5604595f4b697693c7035f09cb39c00471910fa1c9f9bdc539ef17e3933da6f1da342259f36ce73c5bb1dcabe9e219e466987ce3aedc839e42c8cf4e71d, 0xc798edd74b0001b820769f710895e7b8ac9c8900040e448eed87b7ec55a7dc4652dc31922ecdace193e93b95819a15cc6aad4aee670e324fcdee9b468e5738a16d38ff4e79120018c74bb22d888b80063169f95811322, 0x50708dbe000c62dc103e32ce0bbf1763bccdb6339ad7d4699d41c235fe00318b70c64dcb4393f37b9ef17e3933d8ed1a67cdb38b5426fd72bc421167131eab10b3c7d38815c401920ee3577800ccb87853aac00165f84a94, 0xcf78bccf2162519e466e7cc5babdcf390466dfa1124a15bc69e3e9ce2fbf225be96a49e0c016b932bfc000cdce17def8b3cb989b61004aa3112c0066c0941280018f1c5a738e9cf6fc00103e706e18cb336d8ce6b5f51a67, 0x72ba1c9fe715af9ef17e3933c85b3ce7cdb38b757a68844a138d606d382b4f73c77103f80cb8d8f000318912b0f6fdb959262b6f9b84cd40f8cae25ecd2ace2e2d8e6449614a6705ff819be63b4698b9cae8727f8a738ad7, 0x15badedfd87b24c56ef3ebbd7a1c9f9bdc539ef1799e468f1f39b95e2f9e466e71a388593769c9bfbf0a37087c33b00009f7c2f840062128c51800067a6137c006735aea0f51c860018c5038896e18c9b937cc768d3176fd, 0x33d8911aa21dace5f5ab8780bb20fa38b80736014a21000e0c148290018c71713f8446793462d9d8003189125ff7163c5bfb0fc26c1ef06e56498adde6a57ad038896e18ca43666c778b942aefc5b819344ec5de00318e9d, 0xb24c55b8632ccdb61be6735af08ef5dde33d8936b30f6a4fadcbeb570f01778583c44854fa1d05df3bc000679debbc0063140ebfc44d87b7edc88959262adc3195c58f17aeef7096a5bc2e92ef9d98ef331bddb19cd6bc23, 0x19b8ef17285d0ee7b16e7b5099f3035e7d6f1e2ef30f6a4fad3c6f09be4480063140e225b86326e53bf1da34c5d3b37eb95d0e4fe115edce2b5f3de2fc7267b6b2ac42d9e73e6d9c5af1f4e6af40ae200c90771b3bc00372, 0x40ed3ec9322b0f6fd8adbe1138b89fa1665277b40e837fb71784268b13ba61030fd0d73a77800c638bb43e7bdb39f00c8fe71a3f800656b4ebfc0061ecce89910800c636fec3b726e044ac9315b7cbfd10e829df21b33679, 0x18c48963b50b8b5422ffce79e757e2ed0f9ef3e13f468e5738a16c738bf7eb72c09a7456dbfb0e81f1934f11364af2bc762b6f87f3883dda71aca72c6efce77dcc9e2ce2e2dd24d1c46104ef000dadb7dd69e200318b72, 0xd3b6fec3a07c657168bd92b51a6f2bb0fe13967385c7d38cf1acdcca2e00318e7919ae7b43e7bcf98bc9fe04d3a2b58ab22c6e96117294ce0f1d56717896c3db1a78b3b74a1034511dc45fb3f33d279b0dd17000e084708e, 0x670ca743e7bcf8dcb026b740f64ad05a869608921349a39c7035dca6b2d82e636b6df84f0727d0df07a960007061bc37800c3c9f53e80014103a8e000c633bee2329bd844b1da85c5aa117fe2e27e8d1cae7142d9cdb9604, 0xb7f61d8adbeb947753658fce14b349d8e4b14c00009f8354b00063172f8eb1e5a8cac72a663f7e0b45c006312256fec3a07c778b942e73c5b9e466a8473cbfe77dc465345d9c52c62b6fae522e68579ee63599de00318e93, 0x72ae8f5ab87ce6679cbe3ac786f351b38b8b63a995e5ce099e9640507e69e89558000d3d175320018c6c3dbf6e58c889604443a7677e66ce6678dead746b8935ab8772fb21c5d1762bb635bccd40f6f9a7dc46534c298000, 0xc49b633e66972ae8f5ab87ce6679cbe3ac786f311215c859ef519bdc09562e234f11379602a67d746a2965edb8b44b7e68217bbd41f3e8c7e5ac881ca9170ac5255800019e7163f000e081f03e0018c7332d7c49b633e669, 0x225812dfd8799a81f196b7443a7677e6637bb6339ad733ce57126a346ae5f216b570fb21c5d17a6156194e9569e226f2ef980a99eceebaa58d14f3dc5d076d199e9e8133bc000a0813024003830f5a7800631b0eb87332d7, 0x7fb95aceb454c36d199e9eab14c0000a084d56000631b88d3ec3dbfb24c56df5e5112e5c9fef9c5f8bace8b7c76d1734e66db188f39ad74b2e57126a3c84e1d33d2c0f96259166db4f6d103333d3d016049e7a6000318b72, 0xbdbb59564d278fb747652214a90a266373136db7c8000cf48a91000ccb9a8760ec0018c677912b7f61e66a07c64dc994dc469e226c95e562b6fa9863933d90b39e2d72b99b3c8cd33b9c71db9e844858ef4ecbdb7176b683, 0xcf687b1e67c467be6e2d8e9d863f1bdc4bd9c755637e39ef1dac9027e7749e2f11204000503c578a0031899ece79e71699d19ae7b33630d5ee4343e7bcf88cf1ce4272b9c50b63c8458eec3dbf62b6f970b38d058dae24ec, 0x72b89351ba370e99cde42373ed66e64f16decf19c5d7b8b63ae931d48b7c6081fc0dfc4601c073c64080063140edc8895e5ce161edfb15a613bf024cdc658e4cf642ce78b5cae66cf2334cee71c77abdcf630d0f0890b390, 0xc1ad76ee5ef678df8005302256fec3ccd40ec548134fb88df99c327b94bfda1532b9979dac902001716c75326fc00318d87b7ec56984ef22533503e326e5796df670204e5c9fe2fc758b85be3cc779a71ee66db188f39ad7, 0x69386f8e37ee1396738008b8ecc59e318b98d6443cf1d0e4fcdee7bc5f8e4cf69b469b6716ec772bc40c3b90d25b877cb0ec1bba843800a55bc6afef90018c71763bccdb6339c234d93c4002076701aee53596c1731b5b6f, 0x69b79594b26b0970d9ee83b854c00037240ed41a6de59ded4ae632964d74e778006e481da834dbcb6eef7b266ab7327780062ac3eef1020018c666a07c64dcac3dbf2253be98102b25682d434f69795811657d2cc3ee2697, 0x182b06b5ae36001b920710ed41a6de5b2595b2b902b96c61a1cefe174c1a95cc652c9b41dc39de002ef5f06294c00008740ed41a6b72b2440ae5b186873bf2b657bcb4c2e63556a5742ddea8cb33bc0037240ed42c9322, 0x663831ad60050908b6b25b7e61bf88c24e420031899ece79e71699d19ae7b43e7bcf89e1f5e39c84e573892842d8a73363b6f3c8147e0cab0d692540a9be490a43ed9326039080013efb5f680013f02a05000cd6e0c4ef20, 0x4d106791000c6281c43b4d9dfbc0cf62d33ba1f3de7cc73909cae7142d8f3398cdc619e5cf6afccd8ef7eb726a1795b85ebb25337195cc686dadb45cbbad84d8addeb7c9e19c58e4b174aebb22c6f65c44f157108178df21, 0xe480031899ece799b1de2d33b746eeb38d2695534419e460031899ece799b1de2d33adc9038876a0d36f2d929dfc85aab52b157718a889ba1c898a5d1bbace349a554d106790800c6267b39e66c778b4cee6db30ce349a55, 0xb98d0db5b68bad84ef7b126c96e2e95fabe0c9d9c6934ab6ab3931dc18a358652a46c8f26fc1e28c1be4cf252c79ec0009f7afc94003a7602c040037240e21da834dbcb6ed935deb2572da1dcc6ab772e8089e46c532b722, 0xba4c759860be4c001b920710ed41a6de5cf6d4b90e56cdbbcf78327b98d0db5dd6e4800318a0710edc9a834dbcadc390da169867b1699dd0f9ef3e639c84e5738928c539cf3c8cd73d99b1dd9299b77addb26e48d99b0301, 0xbbcc52e8ddd64ece349e063dfc840037240e21da834dbcb64b90e7b6a5c9191727b1972d94b43b999ec0067b6e481c43b5069b795b8721b42d69a959264563194dcc686dadb471be4d6f99c331baf8318ef27000d818a60c, 0x40e21da834dbcb72da1f21cad9b6cc6f0b98d55a95dcba02275d338d279d9fe721000281fe3fc00081c43dcb686dc9a859269ac8b90d8cba13bdaaef0b99c840020710f72da1e7b6e4d41a6de56e164b19329b98d55a95dc, 0x69b795b8592cadbc392727b15731a1b6bbadc9c0063140e21da8372b24d36f2b70e43c92cc656cf64ff1763bcccb5dcae42c64c56c66f3625bd2de72700195b36b276716aadf315e4800318e7b27f8bb1de665aee5721372, 0xbd78caef5be6a47f19c5ccba4d0db5b68baf84f8db1d663831ad5a152822794403053c466c4101c5ca4006d63c10438886f80fca00037240e21da8592e4ec8b90b4db193bd8aef0b15731a1b6bbad3bc007216e481c43b50, 0x698d81a1b6b6d1c9a9831d0df83353b0c41dbb74c087000d99ad71be4dc98006319deca73d93fc5d8ef1eed872f8eb1e62f16f9a711e665af891c3b957466f1cfb7240e21da8592e4e91591721d90e2f39a3569b79643370, 0xb9174d8932eb096cad9b4699a00318aec5d800318a07c64dca668876a0d36c95e56e19edcb93fc5f8eb170b7c798ef34e3dccdb6311ad790ce5712622c84e8dc3a15378e7f90f27ce491677b29e52c558a366b43056e95cc, 0xb26dc1b332db98dad9e4cd64566b026709df8cb90e3bccd9cd6b99e72b89351b97c85ad5c3f27d7466f1e4053b47dd77f210018c71d7270018c9b94ec4dfadd42cdfe4200318e72cf600318b019de0032b66db3769eceb27, 0xadf5bc002ea6456e33db4dce0679cb93fe1dc9dd5a9516f8f31de69c7b99b11ad772b89351e22746e1d33a15378769cfaef48a70290c12c7fb740f556e5200034556aac0004fc12824003341c03800017520769adcac9315, 0xba9b3372b24c5503b4db26dc196dcc6d6cf266b14bf4c8adc67bce13bf195c8e437b794e73e1f99b3c8cdc768d1d599c72ba1c9fb9ece3c371ba16cf938529ef59bf5bd37a3684548b6b03d7ebc840009f7eafd400068, 0x22e00318aea6ccc05cb93fc5f8eb170b7c798ef34e66c46b5f1262270e854ed1fc5df8bc006936719cf87e66cf23371deafdbeead2ae2973d0666fe4043c9a0c80aa4457b76b2ac891ca400665c3c2a855000cd1878c8190, 0xc979372864fc74001b3372b24c5503b4db26dc196dcc6d6cf266b14bf57499159ac099c277e325d5c859c693e52679cb93fc5e7bdd5defbdb8ef332d772ba8f116424ce8573b2ef7f86b8c8117351bf243e3a00187334117, 0x6459c98a5b8bf58cf20e43c899269835ae4d83009b1f5d58bf1c99ec6f3875f4dfa448d809800c9604c09800b774c19731dc194c0003666e56498aa0769b64db832dc09731b5b3cc2133591314b717eb19e41c899271d5c7, 0x73dc373e2534f137e98000b0774f2b657204ce385da163ad699a60c6020031d013674cdee1813000d9ae636b6e56498a88740f795b8368b27685a1813cad66392583b90cb9895b0c1565da30130018c5b06106cd73180b15, 0xb25796ef3706a4faee636b6d0c069862fc759c80039727fc3b93bab16f8f31de693f999b11b875af8931d0005d8ce9cb93fe1dc9dd58b7c798ef34e66c46b5f1262270e854ed2efc5e001f5aec67467b39f0fcf2334cee87, 0x5ae99f51f2a000d36f65ede529a533e3bd479996ba690019cf87e664d18ef948007d6d8d7633ac7467a98673e1f74f3319d6718eee91929bfb7781ebe49508b90decbdb3b393000e0db5b90800734648c90000276f99d372, 0xb98cf3933eb5d8bbf95f2cce6b5f126a3d6ae1ccdf2d000fadb1aec67599b3c8cdc768d1d0e8727ee7a1170d33d4c33e5d34f092a6ff2c000fadb1a69e5599b3c8cd468e874393f73dc34cf67c4f137f6ef03e43cac00673, 0xccd9e466a34743a1c9fb9ee1a67b3e4df4f1c98006d5debafb933eb6c7cb339ad733ce57126a372e4ff17e42d6ae1d496c8c448d6e99d1cf8e9202e6934ee164272edf97b79300073445397000c63b2364000ce0d359d363, 0x8856d75972c0018c570ae10016f903f2accc8d066ba127f8db5f19ee1fa1f86ed9c618ed34aacce1732e936b6797bf4327a78b37c6df2c000e9c6d8db00081f3934dce004edf2ec6758c9b93637d7731b5b3ce5bafb9372a, 0x28650c006dde07c879780033d8e5cae71559b5991b2439d66ac9f291e166f90bb2cf608270f2d00081f95666468335d0e87e1bb673e13f33d9e5cf2691c4ab36b34db7cdcac96bec6dcb1acd93648b86c75226458dc52a42, 0x27f8a5cf630ce3c349419ec80f1f3e6d9e59cb798732b26d64785cce42ec99e01fb8fcb00038203e07c000a5485cc799000e636db59189885cc400322c6f6d6216b2e6200397f0ddb3488a1ae191b64f7b8f0e43cc000631, 0xdfa6733ceaf027c9afbb4db7cceac95e2bd97b74ea6d1fd1e2103885fe7b991637d38fcdacf11ba4ce31c5e20002b457e06e6600393207ce4d3738013b7cbb19d372b258c934f2adacab071666cf23351a6afdbee85cae87, 0x49981f9a000ce79991a0cd743a1f86e7cce0dc1aca72c06bfee64df84112d8eb3c0c17c303800706ea03006000181f01b70c06001b9207ce59c3398cdccc8d1d0e30c65cb21170fc76a1343f0dcf9b6799bc772b9c49fa16, 0xcf84fd0b5f769b9c2c9f1a475a728c1eedf86b0613d08bc07f9b000ccb87c610c20019a30f9ac3580033323419ae8743f0dcf99e5cf395c76b8521557433acadaf3500019eabd570019cf3323419ae8743f0dcf96f97633a, 0x67564b8bf34b27c6b03735d39adf7be07df92137ae07000dc903e70ce6337332347438c319422e1f8ed42687e1b9f36cf3378fc5f3ceafdbf8a720395ce24fd0b34db25bdf6ee07e35cdb4e0bddf921303800dbbbdf43f0d, 0xe4c81f3934dce004db9592c659cf87e6619b8ed1a3a1d0f8c21170d5099f36cf3378f78b8be07e68c92c9e07000dc903e72ce19cc66e66468e8718632e5908b87e3b509a1f86e7cdb3ccde3b95ce24fd0b72669a04edf2ec, 0xc43877363a71401a335b8375027f340677059ab0f8e46fa57dc062e7361542b39d52adfcaee257440d9c3838714331c91bc73e2e071a137121e84e8665d695e0d33a3b0682bb5700a2b0f0b07a00019e754e23b07600072c, 0xb258cb0399e72e4ff87727d90ead4aa4716f8f31de69c7b999be62370ab5f02395c49909d1b877166f1cfa45cad6db36da7b3bac8c4a0668b016da1e76670243d0345c332ecd934e5cfa03d0007060d01a000c621e83d000, 0x33ce5f64385c44e1dcaba3e1b7dcd389d7d05fcb5cb07cc6b0610cc908f405e83e87633000666ce6b5f51e24d6ae1ccd9bd33ce5c5c6dde07afa2345f0543300066c0540a80072edf97b44e800e5881f3934dce004edf372, 0x648b875bd22026002fba0769b9c2df372b258cb1de3dccc6f76c37cce6b5f3e60433ce571266972f909d1eb570fc9f1e1bc73e332029f340da7601aff8470419167b6b3c46e93384af484ec000db19f334e665af8935ae73, 0xc73a1f19372b3561193affb2367db807a693a73035a0369c688dae1d8e43cc4ee590476000631d2e1e800207c64dcac9013b7cce976672ce0d379372c0f4761d5e8727f08b86f0e33d9f36cf0fbc4a1399bc7e2fcd2c9e06, 0x18c4a637d000e68e91d2000eac9f99ee1fc6b399bd468e57389b4cad6db43f0ddb3c437ee7cc73a217fe0640a46dc401971a33c83b932d30d380702904bac003ab37a8d1cae7127e81cf934f6a195b36db642c67b87e73, 0xb517e83d370c87ae34e1cf8be000ec2076a0d3ef63ab37a8d1cae7127e7cb2b5b6c6790736a1633dc3f39e87e1bb671c887c65a70da71a5d6c9ce95bc6aad4efd643236fa5beeb81abb6e0d3b2559c5e81c34000ea171c1a, 0x65b676d3d8f68ac9eda5bc8becce71355624d4d76636b99ae1b5cea678dbc3d71bbc0760003426797c675000e4067b39f0fccc6771da8f50956271000cad6db19e4140ed3da86326e5612de355b98d0ae56cc624d917568d, 0xcad6db19e41c73a1f86dbc6ab5db5c07a6fb79df4b532377eb21d760006f51a395ce24fd039f2cad9b50b63910e7531b45faec001762eab170d0001d87566f51a395ce24fd039f269ed432b66d42d8e443e326e4c8e1a370, 0x7564fccf70fb2263ecfdb6c679071cb5f61a846fccbe9d3911522ebc91320078e201e00333e6a548a900063161ac3400656cdaeac43b723b1682d43708695d993d91b3ed24ec00037a8d1cae7127e81cf935042d8cb4e34f, 0x833644c7aff6e098edf32910e04edb1bd468e5738a16d0fc3b86ed9e20e4339a07c6548b59189e6aa8407d76e34baeac5af1381941955f01e001c1032064001c16210ca1940069c990d34715ebaec0017fb70c0d95b79ae1, 0x4d37880070ddb3c39760d55d5b6d75dc35589a5df8003b195b36bab27e67b87e87e1bb678708740ece349a5583203c6aaea5d770d5626901e000503bf5d6001b91d8b2595b36b27de6b859259f660eac9f99ee1ece12ae93, 0xe638940013f33d89739729b096f189625001662f034dce40032b5b6c67907369bdd0fc3b86ed9e20e409f99e6c87fefc5bcc8640394bb4891a3413dcdc4a001c102704e00332900200000780ecc8781afc5f96a781c005eb, 0xc7221d03b4de2a362f5d83e2ebaa8052017bbd4c4f00df113b4b80010e04db9592cad6db19e41cda4ff439bd468e5738928e1dc376cf1072067903e3277f78b6b2ac1c4f1f03e25b7cceb1b3b288a07ec1d8969ac8f98700, 0xd2fa70d5726e59489766db83203c0013f33d9cc66b3a83344420f2c0019b020841001ac8c4f00887c98003abc64761b900fc4b0889f99ee1ea117fb70c0dadf8d687e1dc376ce7ce66f1ec9656de6b84dea344516d9caefd, 0x80800103b4dc64dc8ec4ec8f1adf021d8001af807b72b24c89d5e32bd961397a4a844760003ab27e6f51a395ce2858cf70fce7a1f86ed9cf821d03e326e595adb66d3b164807e258448a1422ffde7ccdb83245c3c6b036b7, 0xc84e556be66c773b142285e1ea14000875d4bb007babd0fc3903e326e564809dbeb86f1d8a625db6efe0ce2500081da6bab27e6f51a395ce285b43f0ddb3c437e99ee1f8e6e95ce6aa80048ddf8083f8f7388c4a0004fc04]
private def sub_c_0_2 : List Nat := [0x30fcd0003a75b6b6c0013f33d9cf3c8cd73da1f86e7c6c6fad3c4dfd2e00043aea5d8eaf43a076e564809dbeb879c1a680f629780ec62550b77daadd2db6efe0ce25000eaf43f0ddb39f3193729d8a1799a850018c9b96f4, 0x4077bf9b2dba4490adae33c83cd0004f29ecbb79b000c42bb5768000d13da7b00073480d0180027e6f51a395ce2859039f233dc3f1ce87e1ad3da8632bef3aae63556b36f2c9e9c670c5cf99cf237639f4b7d9e4b6e914e0, 0xc7281da7f34bb96edaadcc6857c5b458fcac08b2b87acb3b3b9a000d9cce367000d2f7dc9f9bd468e5738a1640e7c8cf673cf2335cf687e1b9f31cb4f6a18c9b94eae6973321b556b36f2c9e06d38ce18b9f8b1d76348b69, 0xb16da1755efd2fce0003ab27e6790381369f8c9b933a5d9a5f9a4ef6cd37ee636be6f749b25dcbdecf39b800756d3da8338b9161137b12471cdf4934b6661cf47db4e6e0033666b0e61cc00312b40d5195de6e6e0034b93f, 0xc62c2985000750c298500040e04da7b50e71ce594b2d66f612c9f3acacc3d88dcee7000336d8b645ce8005ccba4d09b25cae720000993f40e6f51a395ce27cb1cb4f6e56f194dccba4d09b5dca9de7fe7907a0456158a5a8, 0x50864f0309800081da7b5010f63aefb55e73ce0007377564fcdea3472b9c50b01340e7c8cf70fc72d3da8632e70d55b1b596cd6f2ee593d3972ae7b299d4c5cfc2eabb1639bab0a4199f67b23f5b748ac700073483106000, 0x9dec56d037e693cf0112eab17cf000687e1b9f09f99e9be8ea9140d0b1cf0003506b2d9af3dcaa65681a5b49e39cec003ab27e6f51a395ce2858cf70f6e4ca596d84d1e9119109832600335e6c13e2830f668bcc26203414, 0x693a73035a039ec9170b15b9ebaa914e031317c0058ee6eeac9f99ee1e81c09b4fc64dcb9e584b786fb47a44644d576de92b989bda14dfb953bf9e000b1dcddd593f33dc3d0381369ed41b969364fac2cd136e77731a15ca, 0xd23a3d22322131a4b018afd3aed44c000b1dcddd593f33dc3d0381369ed422fb63d2f731756db20960f2b30fd6166a2f800b1dcddd593f37a8d1cae7142c04d039f233d8e5a86326e5cf32b5b68bec9d7fd91b3fbcdb807a, 0x6c777dbf000026eac9fa0737a8d1cae713e4d41a7dec6e464e2faac13166ac2327e77731a15ca62b681b037e0d779da486b000dcad036b6e0dbed460d61ede5bf37e000eac9f9bd468e5738a1633dc3f43f0ddb39f319372, 0xe737312a904b8317c0020769ed4043aea757a1f86ed91aabb007f0ee701af6dddf37cd56cd5cc6fcd09b5c34baac604ce1383cf0c5837e000281e1bc30019b1c109913200103b4f6a021d752ec3ba8bac1e7f20973ee6355, 0xcd8208410000f44ff1c9bdbbfb0df5b63bf55f6791ace780033604608c00043aea5d8eac9f99ee1e81da834f6fd17ede5df4ab639b1b66b9edf80034fb99749a1104b957083d6c3b1c00103b4f10eba9763ab27e67b87b55, 0x5d8eacdea3472b9c49f99ece681db96256a0d3cf937ece011ac1dbb044776d034b693c72e573c8bfcf5bf00010eba976207ce160c113723bb681a5b49e3975743f0ddb235787355e737336db6b104dd20f3c3c262c39e800, 0x35517c003ab27e6f51a395ce2858cf70fce621d03e326e4bb17537e652cb62fd92b7d70f3834d01f64d9167fb0876394cece59c68d569c6fc001bf32910eba9d59bd468e573893f40ed41a79f2b839c0079938be00043aea, 0x6ab731b5b3cba717c003ab37a8d1cae7127e21d03b2966f17da834f3e57073800f32664c0008766ece996b296fceac9f9bd468e5738a1633d9cf1ca07c64dcac95beb879c1a680fb26c8b3de37cff612709d8e527539669c, 0xdbbafb979327a6df75dcbfe7a00368132ac64c800067ac758c0000f7566f51a395ce24fd039f269ed40c9b7e42c67b1ce87e1b8a443f379bf0116ced0386f9f63b7dc4a0004fbe77ce001cd1c3386001d42d95b200103dbc, 0x73da1f8770ddb3c41c867cc5221ee6104679cdee3eddd7cfad3c132e5f58c13bd36fbaee5f93200064d03b4f8be03da85ec7566f51a395ce24fcf937ed0fc3b86ed9e20e40cf70fc52d56e6104678ce2e3dd2d0c9e988e25, 0x42da1f86ed9e218e7193728bfcf6ef9326c6d65b35c7d3973e757343f0ce2ec703d7dcf9f491bc0981902a036d317b9b0db2640035f6dd6fbaee5ff3e00081da7b50e7b77ef63ab37a8d1cae7127e7c8c9b7e33d9cf3c8cd, 0xd23cd099000b3d61193f34000eaf43f0dcf821c9f99ece79e466b9e26494c07a0769ed40c9f0fc73cdeefb55b99b39b26864f4c4675625c4a002e95e03f1b38006ce0f47e0002076a0d3ef63ab37a8d1cae7127e7c8c9b7e, 0x6ab731a15cae3e1ea99098d60ab38be93a01ae37a86b00166acba42d2cc869153200003d03b4f6a064dd593f33d9cf3c8cd73da1f86e7c10edc899253c4bce035ddf6ab731a136b67972b8fd32b40d75a4e0a65d835b7e00, 0xce79e466b9ee1fa1f86e7c10f8c9b906b4a760ee09dd4aa9284c59a52977daaf390d6001d593f33dc3f47a44d242600013201e81da834fbd8eacdea3472b9c49f9f2326df8cf673cf2335cf70fd0fc373e63910fce035ddf, 0xce24fcf91936fc67b39e7919ae7b43f0ee1bb6788390cf821f19372dba94f9f583b77704eeb38494262cd294d2cc86efe25aaed56b1a97e6c00343f0dc5217f683e7c4a001c16210be17c0013201e81da7b50326eac9f99e, 0xc724cb4bddc6aac46eedd23f04c80020769ed40c9bab27f8e6efb55623b389900040ed3da81936fceac9f99ece79e466b9ed0fc373e63910e03c9906be6d4cb9bddf6aac476706b0001ac9900f40ed41a7dec7566f51a395, 0x6abce588e93bc01eb5c577dea4c8001326e58c9d593f33da1f86e7cce79e466b9e6fc64d03b5069e1af3853264426348e97e77772e626f68537ee54efd9c001d593f33da1f86e7cce79e466b9e6fc64d03b5069e1af38532, 0xcad66336d83b1e7e1b8593d9d77eee69726400043a076e4d56e63426d7729895a0696d25aedb0b68cb99060dd9c001d593f33da1f86e7cce79e466b9e6fc64d03b5069e1af3853208c6f51a395ce27cb87e39265ac3675df, 0x6fceac9f99ece79e466b9e37ba1f8770ddb3c41c823472b9f043a07c64dc9a834f0d79c0996dd4a760ee0e563ba9284c59ad2c90990d57d25b843580040e1af3834f6a064dbf3ab27e67b39e7919ae7b43f0dcf98e699132, 0xcf2335cf253d7dc0f6eb720d7648c9b7ee1f8e503e326459ef1bce197695525132ce0d34ec422bdbcbc9900027e67b39e7919ae78dee87e1dc376cf107208d1cade5bd760edddc26a5c854ba1884558c2eaf8a464c800193, 0x647795b85b626421c099936fceac9fe8737a8d1cae7125067b14ddfb26d55892e1b7d77a916b23128e217cdf933b40ec0007564fccf673cf2335cf687e1b9f043a074a64cb2b00fb079c099000757a1f86e7c10e4fccf673, 0x19590380fce160dd59bdd0fc3b86ed9e20e41bf193468e55b906bb24226cbb23b6c4fccf132a45acaab81f3b1794438136a5731b5b431057cb09a3847937e0d85f836002ef5dc625b38003720d764b2b20701e22738597, 0x37a8d1cae7142c67b87e73c736f99c5d2e29c2f4327ae26c769142447e760000870d604db9592326eac9fa07c6595807e6dce0226f2d83b2edc1919d8d9cd4a0ddcc5c2dada1b68b436aaf934c65cc4ada60ab7ccce7100f, 0x6444c8438136fceac9f99ece79e466b9ee1fa1f86e7c40f9c044882b2f61299657686761b25d2be7a4d9c31db8707b2d23fdc748ac69d800003db906bb24c8903889ce165f2b9936ab732f2b68b08209d593fc6f9ec9937e, 0xb87c4ec9da1686cbaf9f3663bc4c0060ac18d779b000b877ac9f99ece79e466b9e37ba1f8770ddb3c41c867c469cd5216f703f65f6f419559b5b99713000c918fda1d7f7559760ac18d760d800326d56e63720d764807e7b, 0xb24df9d593fd0e6f51a395ce24a0cf70fc73c3b14a07c65796f5b706d106edf638ba4d4f4327ac0d0826faacda0f1e4c8ecdabbdf90c1b000c899c638c70002e632227f8e5b25d2837c4d9c6388360033d93f33d489b2322, 0x33d9cf86ed9c73c3b6aef79c3a4e0cde2559ca5e3d9ae5bcc39af2d000d35d593fc6f9ef439bd468e573892833dc3f1ce29b7d8e2e96864f50826fde2dadb4312c99dedb5670737000760c9b55b98dac0793210e1ac09b72, 0x37a8d1cae7125067b39e7919ae7b8770ddb3c41c867cc7281f193553b106da6f376c974af0638e5bce137c22bc5cf60d80033c879566d6e5366992732a45cf4004df9325479c000c62544a8800b244ff439bd468e5738928, 0x326eac9f9bd468e5738a16d0fc376cf10dfa67b87e39e1d8c9b9478e52a167660478e9b74e8fe7107bb4e72db982479bc208f00010b2001230139b8006d6dbef972d000dc835d927564fc07e37cf6c889908702664dbf687, 0xbbf1e2f0314b7d8e342657b6b8cf20e4320ee20f773db99cb74e11b39efa6706f68f0000489fd809cf40006b7566f51a395dfa4fccf70fd0fc376ce7ce1c81f193720323f9c6bc720e41c000870d604e0da0769b77f385f8, 0xe2067b39e3940f8ca0dc78bcb7adb8352b98daef95c868777ec988920ec91c452240bcd74e6f7041b5b7e3d08360004386b02706efc372b24eac9f80fc6f9ed911936fc6f51a395ce285b43f0ddb3c431ce2940f8cb3834d, 0x6444c843813326df9d593f33d9cf3c8cd73c6f51a395ce3a1f86ed9e219f31ce32bcb77a9937062841ec9de0710c9142cec40b48914242e4d6d63c0006e41aec900fcf64c843813326df9d593f37a8d1cae7142da1f86ed9, 0xd3a73e114e1bc4ab1e38ece42ec81073f0011e1b906bb2403f3d932326df9d593f37a8d1cae7142c67b39e7919ae7b43f0ee1bb6788390e1f9f103e32b27a719271aa45089210a5bc487956731e340020db720d764807e7b, 0xd27bd670f2d00106c4386b02664dd5dceba5725aab3dbdfcb6f96a2e5a0009f99ece78e6df5f78978e136b1d84172788f4200178956741001649d5e87e1d08a765e2559781e3b14e237dde2900e80000dea3427f8e743f0e, 0xe1da23a022815af1fa0f2d183c5dc35ed1ad483935b5b7090b968007503586b00040e1adb93abd0fc3b1971a6e18104381301f06ec913fc6edf99167be7efcfa00ad78fd063c13232667b398cdc73d098a5e0e5b8e20cd11, 0xcf98e503f1a6e1cb763d9abbec91aad22b9890b9ab3cb6b676e3eb268aa9578d5fe3400310af15e2001b906bb24eac9f80fc6f8c903b7e6459ef8d370c09cfdf9c1b26421c09e8737a8d1cae7125067b39e7919ae7b86e7c, 0x326df9d59bd468e5738e87e1bb678813f33d9cf1ca078f1c68f738820f612f659adadbf192522e6bbdc103d020e0023c41b6e41aec93ab27e03f1be7b6444c843813326df8cf673cf2335cf1bdd0fc3b86ed9e20e411a395, 0x6444c843813326df9d593fc73612cbddccaed572cdccc71635b5b68e2664c0020720ed360d8893b1770ec0006e41aec900f6444c8c9b7e7564fccf673cf2335cf687e1b9f103907ce022699107000dc835d9201f9ed91132, 0xc726791a67cdb3c3f7eb95e219c5c81286fc1aec913201ec8b3de3783641da6de5bbcc52ee9d8e2ae2102993e52a16763c74503fc6c386a4028f933b08876d77080f0007610390769b06db906bb2403eef314bbb795b85bb, 0xc3e6c09900020ec8b2b5b620e0033999e72fc9f1e2d7d478935ab873376d6dc69664872b1f907000dc903b4fbcadc2c900fc779996bb95c858c970e7bb316ab7a0a3000ce99bdc30d600103e326e4eaf4393f37ba2386f0e, 0x6e004ec963ddb19f334b957466f1cfec870ba8ccde4237b8c8c9d98de9aead560680ac91709322378fcc4eacdcb208c9800c67906ef592e1b9ed22b14bf377721eba80a4c88dbe829b380876e590464c0039a21c43800668, 0xc78b5f51e24d6ae1ccdb9571590b6c087c656ed9baea3b441cc9c23b26ab36b3245c26c202e3f18a818c4eacdcb81a4111b3260004fbc836000007e3bcccb5f126b570f9cccf397e4f8f043dbb3b4ba99bb7240ed3ef2c86, 0x50a003451c0bf2a140000fc77999b95e590cdc2f5d92ce6b5f51e24d6ae1ccdb95714679cbf27c85b6319423b26ab36b3243610171f8c540c627566e5c0d2088d9d800003f1de666e481da7de590cdc2f5d92ce6679cbf27, 0x646c936ba4703d43a5d916da9b5b7bedd6fc7600063ba43211e803f6fc001a95cc6d621c09a076877c807e3bccd21b3999e72fc9f1e2d7d478935ab87336e57216d8cf98c9b9189d59b9542aef5f13f8d940522db536b481, 0x33ce5f93e3c5af8935ab8772b90843e32b98dadb41073b560ee9e56caf9d8e8e8480bae8518006e564807e3bccc41cec10700003f1de666e579643370bd764b3999e72fc9f1e2d7d478935ab87337b633e1bdc6476142e3f, 0x7d09158a1d8bc052f3dd23326001d3ae53b0002df6d8cf99a7332d7c49ad73999e72fb21c2b95c85c344eeba20f7836db14b0a64c000a07c041c0020769e21c358a35d8baae18a300028db920769f794c9b5201f8ef33673, 0xd3a46d7fbe8cf69158a410bc1c14a592faab4836ea85000dc9038a369a03f1db7cc0999b9508769e04ec963ddb0b5f1267ccd2e55d1eb570f9cccf397e4f8f0de39fd90e172170d37b8c9766aeb7c64e02a06d3a46d7fc23, 0xd74fa2f016b4f6d92559077914641f03f08f735f000070411c2380013f085e4000326dc9038a369a03f1db7cc0999b9508769e04ec963ddb0b5f1267ccd2e55d1eb570f9cccf397e4f8f0de39fd90e15c5e42e1a6f719206, 0x747ad5c3e7333ce5f93e3c378e7f6438537a9ed8a591b0a6052bc96836001b9207146d3407e3b6f98133372a10ed3c09e3ddb0b5f1267ccd2e55d1eb570f9cccf397e4f8f0de39fd90e1711642e1a6f7195be50b014d389d, 0x6459ed22ebe6fcdf8003a82a054000666ce6b5f51e24d6ae1ccded8cf99a5caba30be11d77c78deb43800067af51e0006665af8936c67ccd2e55d1eb570f9cccf397e4f8f0de3c8a3211e10800c7bb63332d7c499f334b95, 0xe224bef05190019996be24d6ae1f39ea333c9e4c8d0e80706c00604b258ef1eed8cccb5f1267ccd2e55d1eb570f9cccf397e4f8f0de39fd90e175199bc85c34de9a713bae9f45e02d706c664214f264a873e63025417faef, 0x70ae2f2170d37a21d03e326e4d3ec9013146d35be72ac0864df033a6fd0150369d39e46d42aff7d19ed22c10a32f2388de02964be904bfdba28c006d8cf99a7332d7c49ad73999e72fb21c2b8b37a8d60ddf73e688a01cd8, 0x72b9084381314777cfab5540d64903dbe806ce976686a1d732ef33c6f97c2f8aff63adf80008702681db9355bbed36f299350a001aab52bb864c0000fc778f76c6665af8933e66972ae8f5ab87ce6679cbf27c786f1cfec8, 0x6e1818e7993b98dada1df23eaf82df403bbcbb2871f5000d91895d2b08ce349bfc7c00031937201f8ef3367333d01443813b2428d6bb95c8577daab7e6c8c4ac23293a37499c6937f8df8006326e403f1de66ce667a02ad7, 0x73f90b64385da46f59c25792ef800063bc7bb63332d7c499f334b95747ad5c3e7333ce5f93e3c378e7f216c870bb48deb53ba4c9d2b96e92edf800087026dcac90a301f8ef332d772b90b3999e40f8ca02a066fcd36f286b, 0xdb19f386e323eb7af7e3e8dadb52f2b701479a7332d7c49ad73999e72fb21c2ea370e66dcae4210f6f97637ec0c5adf05d2d0da29f31505dfafb7ac84a320031de3ddb19996be24cf99a5caba3d6ae1f3999e72fc9f1e1bc, 0x6f9ca84ee047d05aebd5be6fcf817fdd26449174348f7cc588fa800c77b633e70d6c8c4ae95847c1a4c83d7a0007d5b959214603f1ded8cf9c37195e5bd6dc37e3e8a32d91895d2b08c9f49b38c0c41cb5d19000dc807e3b, 0xc6235c6b80014621db959250a04d94b3ab096f2df3120260004381314681ee636b3eb77ef9343026000fab72b2428c07e3bc7bb63332d7c499f334b95747ad5c3e7333ce5f93e3c378e7f216c870bb4b869bd40f8ca8cb4d, 0x50a001b900fc766f409f19c0828d03b50bd999b39a6c5af8935a99e72fb21c5b95715c9dc3a35db19f043e32652cb59d337b093c6c9a2149a2b74e9b0a2e35f8b9dd6443a570ebcb6dcea376aedb7c9894bcc9fa0ecfa800, 0x26d4142d9ab087d407e3b37bc67332d772b90b3999e6e4c9f49e765fedf1bf67fe7772ae63428be001cd7186fc00318ec66f800007e3b37a04f8ca073bb63cfa8a3645962d3e6d64f6f22fb55624d4f46e5ab993ab2fe5d, 0x33790ac259a394c874b70443556497d19d279db1f81dd5db75e8519000d42cd5cccb37579cddf678a528c80040e04da80a36aad9aefd170007d5038136a028c07e3b37a77542d9a8bf9b5be67fb94d098edd88be00051a07, 0x8bf682d434bcac0883d349e3972a8bd19d1fa41fb91bd3af6dea57a257bf35dcbc8be001d4142af4000503db7b60001107acad95f1de66ce66f536350c7bb616be24cf99a5caba3d6ae1ccf397e4f8f0de39fd90e15c5ea3, 0x600c00001f5a2f731b5c5f01f8ecde813e3228c43a076e4a16d05a866995811691693801b7e0d662d76de5190007d5b900fc766f409f19c0828d03b50bd999b39a6cdb19f334ad7c49ad4cf397d90e15c5b95c85c3443e32, 0x81c09b50146d55acddf6aa001a84f13602b68c8008be7d407e3b37a04f8ce66ce681d363501478f76c2d7c499f334b95747ad5c399e72fc9f1e1bc73edca8bd19b096699c5d26c89ed805dfa66c543d5a804545c00631, 0x2e003822f1b358ef332d772b90b6c67ccd38935ae7333ce5f64385da5c9f1e6a370e66c4e9e791fa60887130018c694d29000ea0342e048b4a69480013ef19e300068b732753eb3f8d6977ebedeb3f372e983afc7b0cd8d, 0xce69b31eed85af8933e66972ae8f5ab8733ce5f93e3c378e7f5199b71590b19022b7b616ceda8b1f6d73da4568ac93820d75e3465aadccb1ad09b5cea67977f08353d0da29e43c64ea40694b5c02fc4ddae9d4030420386f, 0xf545ce5321d2d8ff5f6f56ab4028cf1702e00051d848bedc90381301f8ecdef1967005e8b9ddb40cc443b343ead56e636b6df835aa800b519b5be51700117c51d8467081c09b50b3545c43aec3eadc807e3b37bc6702666, 0x40f8c9b90a3026d4136719bd98122faec02ea16d4656045a3f4807a7ee46f4e9cf7b6f52bd6fc9c004c000878bebb0fab7201f8ecde813e3381051a076a17b3336734d8679cbf27c78b5f51e24d6ae1ccde32b096699c017, 0xa2e001aae79a2e001aa8cd8be0033999e72ed54000a33eba8d42800ce799b1dbabc539a76cf273ea0016be66c76eaf14e69db3c9c51800c0b809b801700003f1ded8cf99a7332d7c49ad73999e72fb21c2b95c85c34de887, 0xe3000336f15467c60007137578ef3367333ce5f8a800d6ba1cdef0e721c4c0067ccd38a5d5e3bccd9cccf397cda00142d8db1a000faa67b1a00142c5fb1aa1400517b1b6340058573d634003abc7799b3999e72f61400517, 0x7578a734ed9e4fd1000517e87d0c0074270fd0c00517e8745c00742d6bd0c006245af99b1dbabc539a76cf27e840028beafa2e0039df0fe80000cf397e760032b657e5a0035f72fe3400142f19e320038aa1ee3200142f18, 0xe9a0036c63b7578a734ed9e4fd3000747e97d2c0074a379d2c0074ae94003a1748e92e8fa500074d8edd5e29cd3b6793f4900199b1eefd72ae99d3000cd3b6793f48001d1fa3800e8d8f3a3800e4fd1800744c7bd140063b, 0x6160033b9e036b176be0bdbda00033d7caf80033461f36a6d4005eebdb7a9a6dea0016d6dc321e9e0033461f034068006a50e769ba7000e81d37a6800e8a9a3a6800c7799b3999e72fd1400740e87d17a5f4de80003a639f, 0x48ec92d4b70b4d95b3de0265b70350316ea573d2baec671487a9000c76e9b216d2ccd9eecf2ea65c76ba8521dbbadeab492ea3d480012b25395adb7510017018b3386617298eb1fc1d856f6b0bea000318b0b616001d3b0b, 0xbd5d4ac6587ceda4f4a754e07c6b5bbb9925c0baacfd350111f8752001c385be69c47b21c2f27c79ab08810eb73d540009f772ee40019e27eeaf1de665afa8d4aa43643d4faa00013f03fa9800c63a534a0007578ef33673, 0xea400034527eae0003455ceac001d39562ac0009fbabc778f76c3a6c84e5f93e3ce1c2df34e23cccb5f12387746069cfec870bb49c20fdc44855c5e7348e2e1a734f05ec92d4b70b4d95b2be84cf7679a3b73bfdd3b0174f, 0xea58e75fd9eb18cb6e06a062dbbee55cf6bcc758fe5ac1fb8dae758000d39a782f6496a5b85a6cad95f4267be9d809cb93fe1db21d58b7c779a7333a6c46e1739ad7c85b4923e24717d489a16b2add5babf51d6f231e6693, 0xcafa135fe37cf7d3b0d6d5defa3baccbbb81a8175316b9f8680034ebd4d3c17edec35b537e6d69092637af59c340004fda97e4cb7ac8009952f34a61a00186b0be1700186b0db78c340019234e69e0bed4b70b4d95b2be84, 0x27def3de00187335171eb80030f61ccd19a9c11113188600d92a799d6c0012a2536dfad000b6b6dadbb22b6e003a919ece79e78799d19ae7b18639c84e9b57b90d0fc373e23372b9c50b128648d39a782fb52dc2d3656, 0xebb86b5961a001d48cf70f33ba1f86e7319b8c31ce4274d9e757b9072b9c50b62973cc91a734f05f6a5b85a6cad95f426bfc6f679a3b73bfdd3998693c2f86bad75b799a3bacf5cb81a818b5cab9ec758fb2ec1ef784e75d, 0x71442f11215712a55c095d70a57dcb07d3b8f589614797e1f4002564abc3fac000cd99ac3f752000d3c17b4e6496a5b85a6cad95f42752c7267b2170f74d8efac61a4ab8680034e69e0bd925a96e169b2b657d09d6349f4f, 0xfb8b31739b0ace881c39673a8d41b63471838dc510bc44855c4a1452ae04afb877acfc4961c197f3cca4b100116519494900027f10ba77058803466c0cee0f358a0cd599f0e3a8c598b9cd85673ae891a836c68e3071838, 0x7361542b39d52ae891a836c68e33113812ba57dc93871c8dfcde39f4d4bdac25901c6e141c39671442d0ab8924ce2e920575beb60a159a91ed408a12fd401f9eb1492225240009f705881d466bcd81a05066accf87033ba7, 0x924f58b7126000ca593de83820004fe2174f8743466b0cf9b1c1620c598b9cd8567440db1a38773aa55c095dc4d89f146a0673959a7590d8cca4a4d944865240009fc4019dc1868704e9f10ba8cd79b05066acd18731662e, 0x642c4038a43b7178493314b94c758fe0f24c001c1ba87058803466bcd819c4fe2174f9a30e0a0c598b9cd85673aa55c095d7440db1a23571838dc283872ce2885e2242ae24932140aa57dc93871c8dfcde39fb40fc54310c, 0x46a0db1a38c1c6e2885e2242ae250a6566297298eb3ec1edddb760e9e76a587df21247f9ff9fe000dc196dfeb96d6a7980013f885d3e1d0d19ac33e207059b31662e736159d1036c68e1dcea9570257713627c5195aca5e8, 0xbab729b2df2414c63535a90621b596cd681e870ff00070619f35b82cd81a04d37573ae885c03806ce59c3a1371282f5321300183ef9b776e975692000705881d4067cd81a1c1e6b14167ac8347c598b9cd8567440e1cb39d, 0x74f881d40670d19b335b8370427f35667c3da803f3392938b31739b0ace881c39673a8d41b63471838dc510bc44855c49dc38367998332b20d1c932140aaa55c095d2bee49c38e46fe6f1cfb8bcac914ff5e16c749109b1d, 0x5be729f883a81f79d7bce5ae46a01d00013f885d3b8370588033e6bcd8ea03462cc5ce6c2b3a2070e59cea3506d8d1c60e371442f112157128502aa95702574afb9270e391bf9bc73ee2d83a86a4e86a6355c54703c00621, 0xcd0450d34842280004fe207519af36068c42281c13a70cf8b31739b0ace881c39673a8d41b63471838dc510bc44855c4a141c8dfd4ab812ba57dc9387b77a819c87ecac526e11dc38367ac8330664d1c931feb40dced4b21, 0xc38e0eddea06721fb2b62cc5ce6c2a85673ae894a83806c8d5c0b96c68e1dc615d2bee28718e4c4442dc9385716dfd0a9bc712e7d0a03a6441c8e63f1318694ee111b84f59a72f64d450895de92292f0968257a00940061f, 0x74f885d40a0cca19f33e1e27ee581c3987446fc2a39e700e70afb81524859bfea06721fb2b5909c8ca42badf5b0b82ca5b8b35039882371434d054a1d88485c1b0000cee0b36068c41885d389fcd787b0fe6acd0281d4667, 0xdc05324843114e0080039969c0daf483600019f3586874e27dd40a07059b1a713f701a819c87ecac3390a1f172c0e1cc3a22501582a1bf736e79ce15f702a49c7eb05ed6401b32939a62eca40e0e20d80009fcd79b034382, 0x65a0e800383c6ae9c4fe6b0ce1a05066cc42e0b0fe68c3d9972b1bd7364fdd0038730e88dfb9c0a8e79c015f702a4b16eb042cdff1f399d92e409421424e0dce698b81d41c38857036680d1802722e50678bb71a2d5c410d, 0x728090003a7c6ae083466c0cf9a333e1e750e0c5009fcd64fcdeba0070e61d11bf0a8e7b1f399d92e41c039c2bee0519a167366353121d99132987dbf65b816f3a2660e18a134061081540038274f8844f8575be506d4bd7, 0x2804fe210d019f36382c6ae9f32e1fcd19af35667750e0cdeba0070e882a63e7324fdcc6c972006c2bb4737ee79c039c2bee0519a166fe49f2b2f7298156423d017c6981244299132987dbf65b816f3a9f5c74f01e0bb, 0x63f83c1d00014187f0e668c3d9ab1ae6c0ce1a1d3e6bc42e09d438327e6f5d0038730e88df85473d8f9ccec97218a7ad98c2237bac86deb3cd1cd2b8073857d0a6a0b287501d55a9cebdca60240aaf40423f60c218af2024, 0xcd60971493f37ae801c3987446fdce05473ce00afb815258b71f399d92e41cddbbd40ce43f65631869758036bdd708e0d9eb20cc199347c367540175b048c843883ab7103850bb81e2efa220330480032b310bc2c52e531d, 0xcd819f0f66513e281c1e5627e6f5d0038730e88dfb9c0a8e79c015f702a4b16b9bd60859bfb99642c401d5b8b53786d040e472dccc58a1bd0fc9d72086ac3c20e3b01180f00063574e27c34067c3f9a1c166cc3d9ab328a0, 0xb20d1d0b399d400f2ca055b53d65b99cdb400f00009f7041a336067c42e9dc1e6b1417b89f9bd7400e1cc3a237ee702a39e70057dc0a92c5ae6f2b2df484c3f7040e5ef7818a5ca67cc7af90924f50702a80074ee083466b, 0x70057dc0a92c5ae6f5859eb20d1ef763e733b25c823306fa80e698b005683702c26e6bded4de761ec1edfd7358e68dd2855000281d389f7041a335e6c0cf9589f9bd7400e1cc3a237ee702a39e70057dc0a92c5ae6f5859e, 0xbdda812130fdc0bdedfde065b79c495a062972a0e33e63c9eaf90ce0019af360677501a09f9bd7400e1cc3a237ee71cca14412c1e73892000e0f1a8a013ee0b35e6c0cee9dd4068b299589f9bd7400e1cc3a237ee702a39e, 0x42ce6eddea06721fb2b036d617bae11c1b3d641983320781c42b869b28154675a965b61e63af725956b6f03c00027dc1068cd79b033ba7140156ca65627e6f5d0038730e88dfb9c0a8e79c015f702a4b16b9bd6167ac8347, 0xbc6c892237012db8302adf282921ee41423c54e7a071000e0b36383cd795838872b29641948550018d45009f0d19af36621704e9f35667c3819c1202527e6f5d0038730e88dfb9c0a8e79c015f702a4b16e3e733b25c8233, 0x7400e1cc3a237e151cf63e733b25c838073857dc0a3342cdfc1b8cf178e9422cfd90250467000cd619dc166c74f9ab0f09f14188434055bd38a49f9bd7400e1cc3a237ee702a39e70057dc0a92c5ae650a39bcad65194d90, 0xccf87833e216202990e62927e6f5d0038730e88dfb9c0a8e79c015f702a4b16e3e733b25c81284280ddcde56644911dc0ea71072e62bf025a8746738d1572769a14f156000503a713f8d5c1068cd79b033b83c438a49f9bd, 0x70c33dd28a131672cd210c8b629c5f571902b6096d34ace88c1e0000d18870e667c3d87f32b839c931620bf02824b50e8a1172116408a10001a1d465616ae20e5ce4882340718007078d5d389f7041a335e6cccb9a85061c, 0xcd79b3353a8cd187b0fe650d188733e1c0ce09012e2927e6f5d0038730e88dfb9c0a8e79c015f702a4b16e3e733b25c823342cdfc9421424e0ddcddbbd40ce43f6560788712a8a6b84d38f8af6bd215438b216202aedc0e3, 0xc3d99733e1cc4219ef4ba20a98faddea00fce222d8b514ee1867ba50ab652485256524b56c5e3aced482a8000cee8b2b3100aa2f1d71a30aa0030f665c3f88733e1c0ce2f853cfd902b6096d670aa001c1e35140e9c4fb82, 0x9a029c003a713f9af36067140e0dd406827e6f5d0038730e88dfb9c5ece64f8b4e70057dc0a14bcd685a53364a56820b085c02c1d044f4142001c166c0d19ab0f62165378db809640b8167a2482a6f3838800cd79b1c1635, 0xccf8709fb8037ae801c398250e6493e569c12fc6812d70c3385580014027dc166a7519af363a7c421a033e67c3cd3af493f37ae801c3987446fdce2f67327c50e05473ce00afb81524852c85e3644285832829e94d8fa21d, 0xb42d299b2521724b6b3ad89c8c8ad04166e221700824000e0c503a713ee0b35e6c0ceea03413f37ae801c3987446fc2a39e700e70afb815254daca1287328501be5693e338aab8db4034191ce41720003466bcd819c503a8, 0x706094deba0070e882a63e7324fdcc6c97218a41e12ab76a5c0d9bf73c8601239c70057dc0a92c5a8cd0b37f25085093837737a803f656438954535c269c7c57b5e90aa1c6ca32162072dd73f07e429d25706a6c2ad72d93]
private def sub_c_0_3 : List Nat := [0x7004fcdeb9b7400e1d1054c7ce65cc1bf73db249439c72057dc0a92c5b8a41e2180364a812036d61039e65c25c0706c859e660ccb0d83a2e325531490a4a5300d800cd79b1c1635cd587b32ba813ee9f33e1c0cf884340a0, 0x3363f412699765117aa98adca11012c8106c0016be24d6b9cccf397d91a8d4967ccd2e15c5ebb25f7a812800ce6679cbf27c78b5f126b570e7b5a801b0480003466bcd98d5d389f704281d466ac3819edde56d401f99c825, 0x37c2b3fdcab9ecf98eb1e61f7ca92686d140e01d000ccd9cccf3a6c85a4f3b037070000503ff06e001a7d88ea4d3af571ad7dc0f6ed9c05f6e2d4b7065b69ac3e57d29a13ac63bccce9b39ad733d89351b97d6ae1dc5254, 0xd6cec822055001d5f1dba6c859996be24d6bb633e669ce6679cbec870bb49c5f27c79a8dc399bd7db77855e707906a494bbea2150003a82a80f000666ce6679cbf27c78b5f51e24d6ae1ccdba6c84d3ec433969d6733d9ca, 0x7042583880069ed3b1561ab399ec1b02fb3d62199752d7dc0d98758c778f7331bddb0e9b39ad7cf9908cf24dc49a8f34b97d6ae1dc5254747c9f640fdc78e140d6d273e917ab83ab6f69b783700a9d5772c9207979f4a1ed, 0xc1fc81ae5f20fd9cf3363b7569434393fab025b1b8925eb79c1b000e1ce5ccf673cf3c373e6d8c76eac66b9e7d69e367896001d499cebee07b74cf25a4ace5c9fe3acf98ef64037cd399b11ad7c488d63ccd40521f80066c, 0xd3edf74a490cff73ee530f6a45859f31ebc17ca4ea7a14c002d4d8c65a1f8005a6b12c982a80069d7ab8d34fc5586ace67bb100becf347672cc81b055d096f72bb14b4dbc2e53700e2c999f31d63c96302e2bba9adda9368, 0xc84e17126d270ee29c5ba33943f40d39f48a1523a82587029cb5cbb925d445300075051c5380069ed3b1561ab396201b02f0ab95f42370b53a0d935eae359ef39f0fccd9e466e3b468eadcae8727f8a5cf671e1a4a33e242, 0xb398f54aba6c84e8c0d39f48b8890ad884b395f4267bc55c282a67f65b73edfb0f172001a734fc5586ace02fb100d82ae57d09afb81eddcf6dc1935a9c0badc5319e72e4ff87727d90ead4a8b7c798ef34e3dccce9b11ad7, 0x16733de2ac05adccf13f7578ef1ea9574d909cbf27c79c385be69c479996be2470ee8c0d39f48bd5f6438b70bb4b2be84d7db74e50b9bc90681e4bb925d445c80033ce5f93e3ce1c2df34e2327eeaf1de665af891c39ca, 0x67cc7aeb036000d3da762ac35672c403605e1572be840fda0c535eae35afb3d8b9ce7c3f3367919b8edd599cd0e4fdcf70dc6f9f270a42d3fa533fdcfb94c3d9f31d63d6fef05c865a2f1293365d34a853000bff839ae0bc, 0xb97839b730fbfc2f8cf13f756a554663b1c6e984ce42bdfa1b4503814c0004fc1f1c600186673ccd9e466e3b757a1dcf70dcf890946d2a17c0019bb4edd0cf98f5d614c001a7b4ec5586ace58805e0d82ae570fc2999bee8, 0xccd9e466e3b468eadcae8773dc373e28da55acaafeb3390298005ca33c4fdd5a955198ec71ba613390af7e86d140e07200069ed3b1561ab3995f4265adc6c52c432666e1f01b67b05f679a38a6672cc9985ca67cc758f60f, 0x65ace59801bbfd61c78344b97839acb1dbc37298a10b000d059ddd51e0001a734fc5586ace657d080db3dd8805f679a3dea0f8cdd9365adc6c50535b8b53632c3b73672cc998694bfd72b0bb3e63ad0707e0e9e6c3072673, 0x66006c1d63b468eadcae8727eb5f8699ecf23373e39e4844473fdcfb94c3d9f5e024cc7af903a000eac9f99ee1fa193d6dc24c0034a10cd3e44400666cf23351a3a1d0ee7b86a66cf843000657d098a817d9eb521f9b9b70, 0x68e29885e57d080d81d683cf773ee530f67cc758f5cbbe57cee9b2d6b82f19b60f6dcda2ff0be24e0005f30c33ce5c9ff0ee4eeac5be3cc779a7336235af8931138742a7290769817c001a734fb3995f4267bb10ce7a9332, 0x74d90b3e669cccb5f123a3d6ae1f3999e72fc9f1e01a73f06baba8025a001d5e8727e6f714f0de1c6791a67cdb39cdcaf10cf233738b9073c4a12169fdc098bad52a92a4a896000c425649500069ed3b1561ab3962017d9e, 0x69d8ab0d59ccf762017d9e68f7ab2be8414c42c1d68324f9fd8a315d29785ac365b917359f352123756ff3186b77cf4292cc77998deed8ce6b5ccf27cc49a8dcbc25d6ae1f93a3d3378f2909cae144b6f203a0018ef1eed8, 0x48bd5f5199b6e16a6cf5880aacc99cb26de17a885b14c57729a92f867cc7493df2c75b376a6d63db46ebf2d224e001d3642d0cd734560f070da2ea1270016f6f0b52b9ec55b2df3be5aa0858001e0c7b3fdca14c0001b34f, 0xd903f71e385035b49cfa45eae49f4a05cbcf08cd803c31c3b2493b2eaa58b6a9cf7e64b788927000281f112d000d3da762ac356733d82f07569b1de6690c6f71eed874d90b3e6695af891d1eb570f9cccf397e4f8f00d39f, 0x7566f51a3957d7a1c4b6b943e524006fa236508a38000d139ca100069ed3b1561ab380bc1d5a6b10155933396e16a7780a6216c5302f520e39ef1de3dccc6f76c3a6ce6b5e4367cc8467b126a3cd3c35cbeb570ee29d1f27, 0x40e04c4483a000d3da702fc5586ac459ccf60d81d5a6de0155b807164cce7a95a9c0a29885b14c57729a933e24eeac9368727e6f714df2e1bc3b1c99ec6f9f36ce73e219e466b9073c9e36e02728e525be85c7d3a501b000, 0x37a8d35f703dba890c80aa88c53c006a9671a4ccf673e1fca73319dc770652a94c000eacdea3472b9c743f0ddb3c437e93f33dc3f39e7cc73699b860564c156db94239e814da38814c0678138d89a3d0938000d15cc53000, 0xc7267b1bf0f28e49caa31ebaacef3fa68d52531f4dcedecd497c6cfd3e8d8938007564fccf70fc520d9925886736f98adf9ea4c983890bbe69a35494c67b066e75f2d6ed497c3d42a7bd8aa000ce7b3f3314fc7654c003ab, 0x62b7e59258864d9ec38b1ebaadd19d9544159ff54eba1107bf6ab582b241cae94b381a64af8000cf3dcae800c62be8ac800c42c08aa00006cc89b80c8b52c92c40556736f98a315bf3bc193605b6f9ec38babd0e4ff14f0d, 0xaace7a95be62849f1de3dccc6f76c3a6ce6b5e4367cc8467b126a3cd3c35cbeb570ee29d1f27d9066f1e385034e7d22f572be42f54eba1107bf6a9cf1ba41dda94b17fa675b6e5190003188dd1ba001cbf27c780dadf314, 0x72f015da8dd34000033d7031a000e798bc7e6300013f7578edd3397e1c2df34e665af891d1e2370fd54b8ee53436dcc5800265a748dc822e200310ae22be00133b4d84649c005b7cf6c8838b7006c32302da9649621936f0, 0x34e7d22f5724f60f785eb2be630d2ee531a698df9a0e822fe849a5001b536b50937e0030fe6a57c6980063bccd9cd6bea3c49ad5c399b37a679cb8b874ce2b2163fd7dbd76ad2131a75f814591f26836a6fcdad210d2800, 0x26dc302e29c7251f43f0ddb267838bd4845aed04942d3857e916dde07afa5fc451b0734003226e032044813b52c92cf348c0b6df3d87106d8ef1ee6637bb61d36735af21b3e64233d89351e6972fad5c3b8a747c9ccde3c, 0x4132f276422eb57a931495a545e4bc15bc30734006312b656c003ab27fa1cdea3472b9c49470ee1bb678839033d9cf1ce2911204edbd83de17ace6a1fe35d06911462bf234a175a3691085370239a0009f9bd468e5738a16, 0x72e4ff873ab16f8ef34e6674d88d6be42c49a8d03387c04650ca000d3a654ea19500181b019d4000e68ca995000eac9f9bd468e5738a16d0e4a38770ddb3c41c8089026dc302e29c7251ccf59e6901c4e6b4d7d3a737b12e, 0x329adc569423aad34f73e9711bdb7e019bc4e367e8cfe04e51d84ae3aa002c1ef02bf488ea8007564fcdea3472b9c50b687e1bb671cb7011204f0287139a6535b8ad285a71dab4de82362c1d202be7340069d32a7538799e, 0xdacf50ee0007566f51a395ce24fccf673355a1f86ed9e21bf787e7cc73a2314b4d3dcfa5c46f6df8066f138d8213f467cae728770003ab37a8d1cae7127e67b399aad0fc376cf10dfa04db8605c538e4a3f0fcf9a22db871, 0xbc57ae763d469a7b904ef625ce229e8191fce3467b9495cec0620eca9f19cff21700199f3529f3fc00332e1f188310006fcdacf50f880032888456c433aa000448136e1815d5e2927f8e4a387139a754ee1cd000772f5efc, 0x468e5738a16d0fc376cf10dfa67b87e391121c5b84bce623f86c388d388150e80069afa77b12e9788700037011204f029d57564fccf673cf2335cf687e1b9f3871bddb3c41c8233468e5738efde1f8e7446290e26a8f8dea, 0x643621931a5b7cc52f0b526cb71ee6b1821673400339d066940067b6441c5b8036b6e32044813c0b6a5921a5757a1c9f9bdc53c3787639c6fb64a3f10720737597003aa85d0e5eb43a38b5dbd4190002dbf00d64eac9f9bd, 0x990915101a004a2fe849a69092af6eebe49b2ed24000c62b912680044038af522000189370ad797b99b7d63bc52ead24000c6ee5c9ff0ee4eeac5be3cc779a4e5666c46e1d6be2444c00064657644dc01b089d5281f425a9, 0x53e001d363b756e556b8cdc619e757b90c53b87ad3d84ac000643226e004ed4a26c0b9ec3883626846cb5bf3491ad5c3f137578ef1ee66db0e9b39ad790d9f32138a33d9a786b9780ae8f93ec8c45b4f1e38b035c15cfcbd, 0xbd6e573893f42c67809e05e53c6ba0e8475a3b163d763fdc876ae3675970f6d87ca44b48003a6c76eac9fb95ce273d04f3f765b6d6380074d8edd593f72b9c5f999439e8279fbf09d9b6f422be000e9b1d9d57a887fa0c42, 0x7a8fa31e6b570ee93a081a75ae7c6ea45eaea7c003700276a590e05cae1c5caba65af8ef3c8cd756e7b43e88e1b9f36cbe9484d36f5a5653eaf9693d43282b5da8d8e2f3f45dcae728a7c003700e2e9b1dbabd0fc35f4b4d, 0x70b89351e2224fb49c3b8b7468548101a73e917abc92ea32f0a594dbcf9ff425bf5a56fa0d33a80a630c6000c62b4969000750c1d690000263233db220e20d94fe424698e71ee6637bb61cbe735af219d5f0ee4f88b12235, 0x7564fccf70fd0fc376cb95ce28596be79d5fbf5b8013c0a1c467b8d16ae2102e9c990361681fe8853145def5a84b40003226e004ed4b21c0b95f3d871c72e5c9ff0ee4fb21d58b7c798ef34e3dccdb61d3623ce6b5e43025, 0x990360ff3b598a3b35f6f58ed3f12697a000dc038ba6c76eaf14e87e1ae556b8cdc619e757b904397af3893f42c04f02d9e9d908b42262e82f55e3f201883b30bd0c58eb2d61d76a847f963800c3f9a961ac3001909d363b, 0x5af8ef3c8cd757abdcf630d0f8a5c870ddc39f10e242bd7aee5e2d02f465110cc82f4001b8071c84e9b1dbabc53a1f86b955ae33718679d5ee410e5ebd772f36ce7127e85b44013c0aafacf3937284f4bd4ae58e824a169c, 0x53f31773bfc658ce59d70c31800012a207a8a7c00666ce6679cbf27c78b5f116a333721b6c58864cdc009e050e3014d032c17f70f85423441320ff4c5a97bd4c6000644dc009da9c0a3232be7b0e20d94f98cc84e55d32be, 0xccd8edd5b9ec52afb59e9f43cb1c006f65eafa55f000190c89b8013b52c85132482f562302e7b0e20db5ab87e26eaf1de3dccdb61d36735af21b3e6427146791ae6972ee8f93ec8c78e2dc281ada4e7d22c92eafd44c61cf, 0x2f4003122d7cf23373363b756e79913700276a46467142b9eb86e7c485b65cb99e64362193605caf9ec3883658f7ac8106bb87b82dfb2c5a036056bc758e0001b32c6733b341e845a0003126715ae3350ab9733d9eb86e79, 0x39a04ed4a26643814bd67b0e3aeb2139574cb5f1de7919aeaf4393fc53c4dcf70d33c51d63a1857dca74f98c000321910716e004ed4a264905e8c6624ce2b5f3367919b8ed0ababcf58a5cf70dcf890963ee1eb4fcde7194, 0xd0eeaf1de6674d9cf2119ed75a2a01a48000d3b43364e1bc3b3e397db067b1df0fe52ead3d420490000643226e073409da964362193036b7d70d8a18cbc242da9365b9a42c00321b10c9af090b6a4c62e390b00032191370, 0xe52908ee194d6e884569423197acf72be7114807f24d78e630006fc3cc959d6ccb1f00cddb18c0019ac198330019947c0f80003219137039a04ed4b21cae0dac4326216ce59d1a5dd3a112418cba240885800d0cd91a7248, 0xdc6d372d5c33e0001915a944cc872be7b3197ab426d4df9b58d2ac75a0ce31fce13e0630006bedebb56422d00018c7412c70016a702d9e68daeb0be42dfae55d36715af8ef3c8cd757abd0ae8727f8a5cf70d33c51f3e70f, 0x5be6535ba562854460c95fdb6106e75d26a4320006bac84e9b1dbab27f3852b5eb2999672ddcecbb97d2b000dadbf302e4274d8edd5e87c53c4f869473e2fa52b6b769b2ee0cdc303e958006bedeb4456f800b7cc534267f, 0x2f4000646566e167ad4b242176d1a45880aacc864000cdd959a3330d1b624858000e2dc01b322cf63232b9cd0265eb02da944c42cc65be6287c35d64272ae9b38ad7c779e4669aa756e7b4393fc53c34cf147cf890b949dc, 0x28502101a56001999d3673c8467b45a564ac000504014ac00335880100001bd35bbfc77000684b865eb419cd001a119c17a6616fb2e314cb57858b3656cd622f0332a48c77545d5be4cecc6000d08ce2c35c3b7d9698a6e3, 0xa40860a0000c62578af000750578af0000b8d96e46a9bd5b537e6d65a095a70e3972e4ff877277562df1e63bcd27b7336235aee1f122e0000202d3656cafaa7425ea11367b6da56c768d1d592c72a4fefee398359c50b200, 0x22754da6cacc52f0e57d09b8f2d365b9a2442e5c862b7433fd8834a89b3de02a48c76eab3b5c1a64a025639f38e0d5fdc002f8a00000b93835f1dfc79c4393e7a72e57b1c99e28190b39f0f721c1f3c8cd2186765e39e, 0x72e4fdd5e3bcccb5f11215af13b77a9400000d81d59e19169b2b657113aa4c6684bd59eec407e44c696df31462b9ff71de1cb4d61b29cdb9b7402e32d3b8501bcdfe2598ef336735ae67b51e2472fad5c3f273378f38512c, 0xc49485c3ba34ae069cf9cd0018cf209a50000e8645a6cad9ef2be02b3c0d844ea9bd5a10c612c6496a43f373b817958b05cb7dafd63e3972e4ff873ab16f8ef33044ce6b5ebc14048f888d36fcdad486596b72ad40c96000, 0xc46b5f95642c48e1dd1b8b034e7d22c12e0ab80ec521aadb7571000c76e9babf56442b8000656caf622e06a062d6f8e6dc6cb373ae6a484ac002c62eccf7aff1cb9727fc3b93bab16f8f31de69c7b99b6c3a6c479cd6ba47, 0xe278e4cf637c4938739f29ce23356fa16354fd57200069aeaf1de66db19cf95247824b9400656caf9672de5d5c6c432fdcc490cfee42e400173ae6a485c6001a6d8cb539edcb93fe1dc9f643ab16f8f31de69c7b99b6c3a6, 0xc799cc66e30cf3abdd363bdfadcc1d1ee7100647f38d210f1c272f6329add10942e4c762912f70018e721395ce267b8799dce6334d51f2a34bd80066c09c1380025669b6332b67bd4ab90e6dbe62d7319e31fbaaba97293f, 0x19a67738b9ed0fc4d0b70dcf88cd7bbf5dc33295755f5f47617494299e46c91998370c0983800265a7644b020019a30f1983300030e66824648c0064272b386ab9cfe3c7fa65afa00067b8799dd0fc373e639c84e5738a16, 0xcad95f01036b716a43f58c34adcef2a5669ab8b1cb07d099731c65ab7d92d8a5e06b37eae6644678cff24e105c40001b03a1916989607eb52dcef2ae4b3cd1b0ba5669ad22c65b8cad9ef0163933d8df21673e1fca5cae79, 0x3286d175d23a343046b38d60e00270d22d7cdfc00656cafa10f863860e0032b24633d9cf87e7919a915cf687485c373e246000e5c9ff0ee4eead2324516f8f31de69c7b999d362373eb5f123877466f1230002580e8645a6, 0x34e7d22b80a438ff5f3070018edd3642da5ab8ec7575c1adfa8c8c7000001d0c8b4cb8990b2db10dcf2b2262599ec1b63933d90b39f0fdfae573c8cd33b9c71839ed0e85b86e3ccf890983f296febb0ec2ea1aa018a16db, 0x701ca48667f70000343f0dc530669007757dbd8aa97f84525936b800018c4aa9550019b03b8770000e8645a6cacb8913321cf780996b0772e4ff87727d90eac5be3cc779a71ee66db0e9b11b855af90b1262270ee8dc5a15, 0xe0b8fe4968166e46dc09f0172158006ba526fcc3bb81001aa75d3f052600034067cd99ad49a95736e742b056000c1c1d0c8b4d959712266424b33de0206c4ff89e3933d89270e736ff9c75f6d539e77835942b7cc518adf9, 0xe01d5856c77c3f1ee66db0e98cf39f5af9f321397c499a793eb570ee8f1e01a0ac0001d0c8b4d959712266424b33de57c040d9d599d0ad8ee90b97cf9999d36ddd7dadf64669ce6b5f21556c46e1712622da4e2d0af51, 0xb4831422712001c1ba80c41880065bb9d9772fb810016f923321cad9ef2bdea3e19ff8d69f5eae000019ee1e676df314b862e794c19db796ee765dcbe2e40019ee1e67743f0dcf99cf3c8cd73d6fb4267fdb699a0c8b9, 0x352fc034dcd6ca53e4e963000e08348690019cc251ac185275c8a227240036ef03d7d119c8800c3d9a92724e000c8691e9f712d22fee0017ce3c0067319b8c2e1b21cad95da3729703b6d758d6a47a7dc4b48bfb8005f38c, 0x7103f85c80068d85d27656caeba98a381db7ca75bebee1b9cd8adf95d891913321cf7bd97a9636907b860d24a54fc19eae995d74ee4600a132058c166308b5568cb63080030fad15a20035f70dcacc52fcc902c6f9dc94b1, 0x27eeaf1dba6c85b4b5f6d591858c002ecb7cc572b3145d570d232266439ef2be3933d90b39f0fdfae55d367919a67738e3bd5f8c343e29d104a10b70dc783545ceb7700d1b94b81719b6dc6aeb19ee4dca38fdecbd4c2163, 0x5d56fae1b14172e5c9ff0ee4eeac5be3cc779a757666c46b5f1262270e854c21f0cffc282b00072fb23870b7cd388c9fbabc779996be24716e9b21385b87ae9c0edb20e2201294b2c72f3a8984000e5f870b7cd388f64385, 0x5cdb6d6383ab3cd1b0bb21b10cbc5f2d533dc3f94d2a33b065272d50004ff863ab6e78ef006668359cfaba875aa0032b657d08b1edf1f0628c56f0dd06ca2e40003a19169971246cac8999092ccf795f0159e06cc1c2b2ec, 0x5c44b01d0c8b4d95b2b836172b56df2c7cb2b8f74b0f4917445c8000756781b0c8b4cb882b0b968c91b2b2266424b33db1462b6fee5dd0ba2c798c35d58f757062d5690d345f5e56e78020d0927578efabe6650f9cd6a800, 0xcf76f98adcb63cc62eab8c7564ff1c99e9c2dff94ebe0f9065c9000c77487336bece6b5f126a3d6ae1d2a19bc7ee300068160e01f2cb800019ef40ad572e4fdd5e3ba4399b5f2d7c7f8890ab07000b1f1ce369c2b5400056, 0xeaf99943e7373200190dfdc002f9cc000b7cc505cb96cb2e06e18b9001a4ca613f7578edd3642cec221cb0003187c05c8002580e8645a6cad95c1b2e264289923056172e02df392628c54f85d0bc2d942b00048d95913321, 0x6e8ddef8b9d001621a439bc768d1d5b9527ee716b99e09dca6916bed6e9417b52a9c0bc5ce00027e6f4cf63ba453b35bb9c001623333a6ce6b5f95642c49a8f5ab873378ff5f1d7a41a6178b9b001699b9b985a4249d5e3b, 0x18ef336735afa8f6c75724e189d0000cad95d9c68468cc859cd88690e619e617757a1c9fe29e26520cf624e1fca738928741237ad166df326d78a8071ee3c003ab27e67990eb74a0e3e952f174000318948290002ebdd8, 0xb10d19a4399bcb7f9c0b4d628e71765bf4b0c3ef8b9d679731acb9871f8ef336d874d9cf3e64233dc375d397e4f8f1d01947450141288c7cd00c8d0b9000e0c4608c0004fdd5e3bccd9cd6ba359b5014173a20019b01702e, 0x738bb1f5a78d2f0836e827ac6e80005f1bdedd5ce0007564ff89e24ce2858cf70fc6f6f98a38fbd5a10c66934aad360cbf5dace6400396cb2e05c78000ac4b01d0c8b4d95b3de57c056781b32144c9185cb38662ce72ce84, 0xd10dcda6bf53547b9c40191fce3467908728f1c2751a4db0828c0497ac001c18490920009f99e074322d3656cae1599c684e539659ce73cf2335cf687e1b9f389e2406c2e6d4b73bca4b1acdc0ba5731a6a48628cf2c3dd4, 0x6c2e6d4b73bca1589667bcaf80acf6a5732ce19ce59d09ca5d0381490c52fc3d6d4171d8cdd867b7c99db0951161eecaec7b59f4976f6dbb585d00007564ff89e24ce2858cf67319ba1f86ed9e206f51a6fde1f9f31cf0e, 0x757a1f86e7ce264fccf673cf2335cf233c499c50b70fc6f6e09667bc0453394e595eee05fab14dc3c46df4af840bb2912395ee002c418c672e3edf3147ac001d593f33d9cf3c8cd73da1f86e7ce278901d0c8b4d95b1be29, 0x1736a5b9de50ac4b2d3656caf679d5e8727e6f789f0dc7267b1ba34c499f339f0fce39e466a1673c8cdd03d669abdef5684d7fa4d2ab99833b850fed6994bdc0003a1736a4640366e7796cf5a6cad95c2b3a07acd36c3b2d, 0x72fc9f1e01ab11749a6f2ad279da093fcda66a285ba0001958dee3ddb0e9b2167ccd39996be24747ad5c3e7333ce5f93e3c034e7d22e57670ce72ce84703622e66ba490c51a6f2a67904aea39c0d38ea01b990000e864036, 0xb4d958dee3ddb0e9b2167ccd39996be24747ad5c3e7333ce5f93e3c034e7d22ea33360d85cda96e7796dc0562599edacb99b7cc5277dfa740cb6c3b4d5ea7b7856cd380e64003a6c85b633e669cccb5f123a3d6ae1f3999e, 0xcf99a7332d7c48e8f5ab87ce6679cbf27c78069cfa4506c2e6d4b73bca158965be628e8196d87ba2d34a65e17400019c693d52f5c4464272b9c4a62d772e3350a94c000ce349ebeced909caad719a431d0c197ae0001d0c8, 0xce69ccca19e74d90b6c338673a12c46ba69bcaa02bc811a9cc0066c11a234005be628e3cc65e069af5c003990742e6d4856258322d3656caee819c339d09622e95cc490cfdb7df2740001cc83a19169b2b1bdc7bb61d3642, 0x4419ddd11cf7320001d0c8b4d95b1d9bdc7bb61d3642cf99a7332d7c48e8f5ab87ce6679cbf27c78069cfa45d90e17690361736a5b9de50ac4b33de57b3ce65d03d7662ce539d88eaed34ab587924bb3aab9bbfc9cc00666, 0xcd2e5f5ab87747c9f6419bc78e2c0d39f48a9cf52ae5319ae9ccb59b80ce6df38f6289cc00036075678645a6cad95c2b18cd4ae5f93e3c1736a5b9de5259809ebb3867396750381b8e9218cdd867b7c99db0941561e092ec, 0xb3d69b2b6570ac2e6d4b73bcabdf1da73ccdb61a409e6f59cd6bbd6bfda8f52a436f0a39cc85600027e0bb990019b33589e13c0001d0c806c2e6d4b73bca158965a6cad95ecf63bc7b998deed874d9cd6be7cc8467b126a3, 0x7c4001eb3dc7b8001ebbd8250f70003977b00033d3d7000e81eb0007379c5d000072a8d33367333ce5dcd800cac9cec85e6644dcec92f7001cb72b74dd082e6c90c86e779d39800b0d649950c8000159910b90000d81d0c8, 0x1cedebf3082e002dbf00829050003d8e63050002e180d02207000e7748a0400050b01a030007b100736f3280c0036ce69c52eaf1de66ce6679cbc01000fcb7b3ff0018a5d5e3bccd9cccf3977e4001f16b87e20031cb97, 0x5ef6dd34f1ae32f73a0817b2179b4ab73b24c8d9166e670b1ede3f1b88ffe0741481105e0e41f7b45ac3542d78bc08731718b6398003e28c716c004267b4f6800669c52eaf1de66ce6679cbc26001cee46c1f000f5ca1c1c, 0x962000098170acc8d9166eb3764563ae180ccaa0433a8c61da3cbc79f83b372f028992ac003550831e4003830ec1d8003a07fb18c003a0740001d0463740001ec2168c6002fb41782e002fbdf56c905c005be69b9c009d8d, 0x96379e5b32a0e39badeda6d1e231ddbc51ca398006651ca394000a0776eec00269e356378cf41ce004da6c17e9b2aec93736592c6f3cb66541c7375bdd0971796c34b4dcad88df89a8001d069c96c001eb4b1962001ec209, 0x8093dc003e29dd3cc000689dd3b8003d83ff39c005859c939400687db6efd63c199c8001b9d93bccc57a6de0bced5a6b000b25619b9de6e9b79d95356b7b3500034dce004ec6af7b6e9a78d719e836f87374d9a92aec9373, 0x27e67b4bcdfbea2a8c822289149400593b0ecb69200074135a6b000957c766b00046999b3999e72f2ac000139a93597bdb7e8205fa68561732ad89323cdd646cdb15b7f78272b009cf03a79cf7ea423175bc71d8bdc003a0, 0x1d029a534001d153d534001712f332da4e0012ae93670bde6a000b0b0657b800e809552a800e8a9552a800ce004da6d8de829a78c719e3439a6a2f7b2179989322bbf6f33735962b3be6b524a4b39473000b0b49692800, 0xaec001d0573ae600213573ae600049b597cf0108bd730019b335893126001acd67b98cf1b7dc7be2cb9bb571c1b7c1ae572000f62b85710018e5853754193c2b80000d13c278000b0ba5eb3800d0d4d2ad55c0016161055a, 0xb7cb1e6a37302605da6d72bf35cee6224678dbf7bdf37a15c43b5f1bdd76536a24001616115ee000d37385cc678dbef9d71be35daecd63448890007459568911200073758eb1800b0bceeecdd900137f4be25bb2002c2e25, 0x6e795b3759db4ed16da4d4b7949ee2312b7cb1df8bff44892ef75720ed5cefb7174480038add9bec00381edd76511411dd900117eb9d730016168d5730015ce2fc5f00028f11573000d5427572001d0125a4b0019c07355c, 0x16c2d9b44c4000343e7a16eeaf93ec8cd38ef1e623c7b99b6c3a670ab5f0d62473ee1dd19bcc3a0016be24d6b9cccf397d90e2c3bee780a6508d9cf53efa25f94bc340019c396c0600073670026d36c85e6bd8c8d91370, 0x83b64af077c559b9c9b942d32437b69fa00b8655625b43a72d80fcd3cf29db2112bc000503ca794002c9da16898940067cdb18edd5e2946995adb66e6e0cb6ced876885e71069e59cf7a5501cdcbc08eacaa0019ac0e01c, 0xb6c0d81d017c3bc378767cdb2e5f6c19ec768d339f299d9bf5ca841329add108ad78fc98af0cf71a35b4fd005c2302c3d9365a5780070e72fc373e6d8468e5738a1625088591656b6c65056f26d6f8edd5e29647620cf673, 0xe37d1ab30080bb34fb4aa000e68fb1f600015989666ce6679cbba65af8935ab8a1d3a8dc399b37a2e315642d740d99166ec06c8ec4656b6d61ee82f5ddd3bf66e3a82e700d6453afc2fe550000acc8ec4077c55aa591656, 0x4f8d6048ba27908831380034b90f222f5e14cece0614be79258064dd9b93da9650c4c0002b0366459bb15603b7cc4ae431b67b99b39ad7d478935ab87336e9b216ba33daa591d88cadbce5532d66f64f12dd55ebbbaceb68, 0x159890366459bb15603647622e8337b9b95adb1a5bf190f1eed874d90b3e669cccb5f123a3d6ae1f3999e72fc9f1e01a73fb21c5ea33366f45c38ad75aa74c9a23127035b18b17f89f66c621b5188006311b43680019e, 0x4b995578a61c50d4ada62d68cc02ffad441c6da7d9b600019e7dcfb000e9b6c67ccd39996be2474760682ad45a800033d81b02002fa5f36e98b4000716f1a93140000e2dc3336d890d08e430006e8da30a650c9393f26e27, 0xa4057800666ce6679cbf27c78b5f51e24d6ae1ccdba6db19f334ba30ad8ab216ba37a0d99166ec07aa591d88cad6d8d283ab7cc4ae433d6372a970b15bf174321e4465acdee6dd5c4d18976e27c2b92726e4fca194643653, 0x3fed59806f39ddb3d70ebe46d4816a0000acc8ec407c0ee0d99166ec5580f54e56b6c579b9b2cb7c6d989358c768d2e45cd756e559eb1bd0e4ff38dd5c726790b209e53a717ab3b12d7cefc1ff6acc0379ceed9eb875f236, 0x6cc8b37603cad6d81d0176e6cb2df3126b1722e6b3d6377556a5935c2c5716df83fed59804ee8c5af96fad15726a67e219a79520ff2d400187d5cab90001a2bcc62000d63213a6c76eac9f99ed0f95adb2f567625af9df8, 0x19a105d5e30d0e4ff14e88e27c349419edb3ca56a4ec329add108ad78fc9a552e1287242926f6a00300d4b942bc0039369f9f9bdb72f0292110fad4aa00015b1515ed75909d363b7564fccf729647621caad70823377e87c, 0x8530a4003446b56fea4000ccd9cd6bea3c49ad5c399b74d908aed8136f4140067333ce5f93e3c5afa8f126b570e66dba20a2bb2a8005cbb7eced6a0000ad8ab54b23b10c8b2b5b606c0e80b8772bdaeb2139574d9c56be3b, 0xd90e1769384cccb5f1167346b316211fe1fa2fea7581000624c5d79000b53336735afa8f126b570e66dd36d8cf99a5d199e6c6faf1d6cd5eabb6c3b1580611e555d6a0a26544d2eaf2da2ced05001520474294eb5e40009f, 0xc680020291b39e7cdf44eb2978a000068ad55a8006bad5215991656b6c0d81d3a239e4cabcd81527acba8e265260009fbabc76e9b21397e1c2df34e23d90e176911b3285c64903bc4c001cbf0e16f9a71193f7578edd3642, 0xa0b05f21ad46598f76c67ccd2b5f123a3d6ae1ccf397e4f8f00d39fd90e15c5b8a1d3a8ccde22171c351ae280ef8d0f991a380640d63a28a74bc128bf6252c31a0000d14be978005a9b357aaedb0f4b18aa204b936297222, 0x4b2cea82c17c87869c5b8a1d2a4d1052c04af40b5be80e3675a22ff0c40b96a6a30757599ee0e68cabeffd6a6b38d17edf4132a2471e3400015991656b6c6941b62ad539bb01e3b74d90b5d1b658f99b399bd6476212cb3a, 0x70ae2dc50e9c55aeb86836c07aa72b5b634b4160be43c34a4d1052cc68cee828000ad8ab548366476231de66db19f386ba6c85ae96be24d6b9a73999e72fb21c2e3d746e1f93e3c034e7d9166e36cb1d96656b6c697019bd]
private def sub_c_0_4 : List Nat := [0xdb0e9b2167ccd39996be24747ad5c3e7333ce5f93e3c034e7f5d6a94902317ed2f7f664b1a800cad9631a0000acc8ec463b36ccb19d666ce66f52cb22cdcb1f1eed874d90b3e6695af891d1eb570e679cbf27c78069cfec8, 0xcbf96000062c7799812e3ddb0e9b2167ccd2b5f123a3d6ae1f3999e72fc9f1e01a73fb21c5a20d52f436a9bd644c8ee3b2fb68d1957d6ac6b7c19ee3eb90a2d895f1c7c0019edc8a62c49855f1c7c00034531a620031de3d, 0x72fc9f1e01a73fb21c5a20c55aa5e86d5a0acb19166e58fc341b603cad6d8d2e3407590f2216b7d01c4172ffb3a18b1f650cb0cf708e49d0796997e5db6997da32afc6b5aa82800c9b93f41800d538d3375d3b919692465d, 0x4400942b323b106d99d1bd4b2c8b372c7c55ae81b603d52f42966d55eb4160be354917eafcb63a0a0020bdd0beb8ea75e350017e2fabebbea0031de66ce66f42b323b106d92c825c7bb61d3642cf99a56be24747ad5c399e, 0x36ccb19166e58f8f76c3a6c859f334e665af891d1eb570f9cccf397e4f8f00d39fd90e17156bae1baa41b03a04b4143be1a80afa30291fa0a0031de3ddb0e9b2167ccd39996be24747ad5c3e7333ce5f93e3c034e7f6438b, 0xe1db2068bab16f8ee82e69ccce98db6235af90996385c48a4dc58d10018c4688d100185b0cb44c6a0002b323b118a81d01772e4ff876c87562df1dd05cd3999d31b6c46b5f2132c70b891c538b1d2a4f0d0000acc8ec463b, 0xc7d2ff7bc80dcbc0a211d5181089c9b940e24f56759dd487fb53000e279e466b9e9906d2a8d1e45fa900067ccf3abf213a6c76e577e913352e21ca01919ee371f00027e67b43943647a7e828000acc8ec462a07405dcb93f, 0xd0f8a7447138334150b70d250cb31b3339218f33e12ed4c2f4d32c3aa244f1f388a3406510b8da9c33c9eb93aa200343f0d74d2fdd91fe54951ea8ee5e044f4eab93a34302a8800e278a497687e1ba2321395ce2e997ad00, 0xd0fc373e233c73909cae7142cc8991d88a498832b5b6cdd544c4eb2e007560c9de674cb199c220e213a63d9d548d126799837147aa880081abd591d88c54c8b2b5b6cdd8e4cf642ce7c3f7eb9574c0733c8cd33b9c71deaf, 0xce3a1d0b1282878f394d51e07afb5ba4e713a99965be624d616d3569ddb3efd1901a200318ada5b400343f0dd118a7398cd84413a8d6a6728b3a8f50461ba980070fce633c607017658fb5300033d9cf3cf0f33a335cf713, 0x85fa9800189d650bea88001a215991d88a498a99162068d8d57a95ed5395adb03607405ccf729aa3a7f6eebe313aca5d8d100015991d88a498a99162068d8d57ae56de65781b66ec07aa6db03a02e3471c99ec85c3dca99d, 0xc4f85724e83ca0d4b169ff6013b868800c73909cae7133dc3ccee87251c4f14e73c6da9b4fec6313acaa8cbbd93b7753000cf3abf6fe66c76eaf14e4025c08de86c9001a7f59eb2d8c002c433ae1bbd97abe1aa32435675a, 0xdb38a51a395dfb9cf15323dec35a4838d2d233dc99ff001afb81edd313acb804412bc0001b0566459bb15603d52c8ec4656b6c6941d0172bd86b1c99e1a3c3f94ae133ba9adf419624c575f5c8ba17e19eb1b66f912eadcd, 0xbf26d80005664595adb66e6460db15588d5380c68edb58f86adf1b633cc4b1da34ce7ca5d5b95cf233743e29e2706738e3073c4a381aeb2bc7ff4fd055c2b6a4852425dbbb5cecfc4e3440022344505f13800c76eaf43f0d, 0xb37ca41b66ec0761e9270fd0fc373e67142d8e77ea15cf2e7b57e3b1120e80bdbe832c4b81eb73ff72175c22b9acfc7f04e4f1731c42f6e7a9c8006d84a78ed1a3ab72ab5f3c8cd73c7fc0013f33dc3f43f0dcf89b538272, 0xb68dcf122d7ccc8d066ba127e67acdf29de7a1ca1f0fc739c494629dfb9e757e3b1136db3703607405f5b95e4a2e261149509c5e49513b5ed23aec9342363fa62388249764000d169b64db9ad7ccc8d066ba127e6782b322, 0x4e4b1f1b5d991ba5dacc17b986411b33f7f7036e406a91a003122d7ccc8d066ba127e67b94e7973d89f43f0dcf88cf38a162518a70d19046d3664692e2d723a46800bf17e52461a000159913231a3959a6ae1b26dc2ceb45, 0xc48b5f3323419ae849f99e1a2d34448566459bb2b03607405d70ef3b3764f94b7336d08a4687691a00068b4d5c364db983a02f8916be66468335d085664595b799b627e67acdf2906c2261104e5ed9bb01d24d0e50edb323, 0xd388260c8005af9991a0cd7424fccf0d169a2242b322cad6db3732306c0e80bef3b37492c9f296e66da110764e4b1eece1a3202a91b391a449c800666468335d0e87e1bb673e13f33d9e5cf27815905cc823672348aec800, 0x4f5064000d169b6fe46e245af9e73323419ae85cf627d0fc373e233ce24fd0b19ec762242b322cad6db3732306c0e80ba6d3202a91b3919c948a0ca1f4d33676b419000ce996e715af9991a0cd7424fd0b419e581dcd5422, 0x11215991656b6d9b99183607405f13c8d4e50658aa3a4f02b2df41758e9b4c85d9722ce996448a4108b7b04e0ef3657b272000f85feed59b20011a63b43fd0534c48dad120006245af9991a0cd7424fccf70fc77066fc5f9, 0xb2761e46e036b27fee633c67f74cff8001a2d34448566459bb2b32306d66e92593b0edc1acce4b3b7334bb45678cfdb7db4b8ed199760d91a0038aa72832003122d7ccc8d066ba1d0fc376ce7cce24fd0b629cf2e7868b4d, 0xccc8d066ba127f8ec68b4d11215991036b3764db9cec5ec13827000c48b5f3323419ae849f99e69b7658ad24b0f48a726a60018916be66468335d0e29ce28568c47a5724ba40dd9001a1f86e7c1a2d342b322cdc0dacdd24, 0xc48b5f3323419ae8743f0ddb3bf73e63b27e67b87e39cf3abc68e713dce200cb8d19ee4cb493dd10e507f1aa4e58a50a88964595adb66e6460d81d017d4c627597003aa1398adbe8f5544976c99081035300070610020000, 0xbe17c6b84e40009cb122d7ccc8d066ba127e67b87e87e1bb673e639dfb9e757e3bce2345a68890acc8b2b5b6cdc0d81d0173547b9c40191fce3467b9327a5a7532e1a4964ec384e6b24227219444337f932dabb213800056, 0x19c56be66468335d093f42cce9963fd0ef08b4e194bb20033323419ae849fe6eb7d8d963b38841a1f86ed969b95adb3736e0d657fce4674ff43b041844651108addf13f372f027e710c0e5700004fccf6979bf7303033c, 0x6459b81b1ff62b6fb1b2c7d0fc376c84e98036e240004e589338ad7ccc8d066ba127e858cf687e1b8a468b4d11215991656b6d9b99183607405dc8c4809d23570b15b7d0819c2c7c6d5c2ecd229c86275908d439a708d84e, 0xc48b5f3323419ae849f8566459b81b1ff62b6fb1b2c75c39c50b63b1a2d3444e56b6cc8c1d017dbbade242b152d55e5db3a659b969e1a6082ff4d52f6a8887e24000ccea594b000cceac558800c48b5f3323419ae849f856, 0x32e3467b9327b23642cac5a24baa748d0018916be66468335d0e87e1b8a4d3041a9cf849748d00189338ad7ccc8d066ba127e85b14e7973cd36abcbb67462772eac9f869820bfd3555109721e9028780061ccce4c498800, 0x468335d09ff5c20d98adbecdcb1c9fe36562a590f6f72629cb38a16c76d359d32c91aff43b84190aae67e189e007561121fe8310a46800c48b5f3323419ae849f99ee1fa1f86ed9cf98e714efdcf3abf1de7169a6a8f7388, 0x932627804ac9c1bda4b21fe831090f000cdd6f99c2d7ccc8d066ba127e67b87e87e1bb673e639dfb9c50ae79d5f8ec44e563547b9c40191fce3482bc512612ae6d18d1bca65600007405c2b32364595adb0d11138916be66, 0x1c385be69c47b21c2f27c782748b4ac0018c7213955ae335d093fd058da7748d0018916be66468335d093f0acc8b370363fec56df63658eb853919ece3a1c94629c7634444e56b6cc8c1d017262ac54b21edef2374bd22, 0x840ce820bfd7c26a8976f6a7f08000687e1bb649f99e11348a6f989d65be0499d52370810ff419dd10a10000dad7a8c7f0f33ce5c9ff0e958eac5be3bcd399a726235af7a7126a331ce1e7700074d90b5d1a8bd52236b4e4, 0x18916be66468335d09ff4e5a1f86ed91a215991656b6c0d81d017890878270db1ca3088042009c003126715af9991a0cd7424fd0b639d0fc3714e3b69a22591656b6d9b991ae162b6f99c2c7c6d236606f7dba7fa809a6, 0x3e7a1f86ed9cf8858cf67973d8eda68896470810ff41e65122917026753f1fe8417fa002264501d9120002d7ccc8d066ba127f9badf63658f9c50b19ed0ed372b5b692d5c2a8dd9a4508000666468335d09aaa309a76b21e, 0xcdc0d8ffb15b7d8d963ae14e58a7388d111395adb04e3806b10f4e0decff76e95e976073ad3cd4d3c6827000c48b5f3323419ae87148566459b81b1ff62b6f96393fc6cb872b5b609c70068e714e46b10f4e0dec45c1d017, 0xe8b3b246800e779f6100007c5235fe800b0ba893900050a94d29800cda94d29800ce02e7374d4832159a6b12b7d572ad2c71277e8275bfbc0ceae633c67f962f8df0ae27fc0071509c138006245af9991a0cd7424fc2b322, 0x8c6b85b8077ae169ef724b9d8001d0570ae0001aad70ae0001cddd99dc0005ce6eb7cb1e0ce70ab415a6a5c8636cff2b01302ed36e608d12305ee6df109da36dfb3d4a69cb0a5f30c0ff6959f35db2da103734fb23676000, 0x6ad2dad3871bb200009817d6fc0ef75720e21deb9e505d7a0f8be49bd58559ee580018b6f033dbb2001eb570ae0001ec737ae0002776419dc00319cee000399121ff1739bb2b4190ad9c00981769b6fa7632c675492775bf, 0x3ff7219fcecbb3731ac3664015c2dfcf7b9a23575253bdd3ccca0ad442b6b93408448001eb200400001ec2004000002b0b9cdd352e431b67f95adb4ee02605e92315b7f7e19d32d66f912eadcdae1765804e79e73972c4b1, 0xeda5c0074c84708c001f5cb0a1f41000c539a76cf27cb000349b387f9764004ec7f8ff000639c84e9b1dbabc539a76cf279d80028bb8a714003a1749714e280074490d218000e6ce004c0bb4d4481585cb23cad9badb4d4, 0xded8ff80800dedbd80045f42bbd8004ecaf35e4006a6c518a0006ee9d98a314000e1dbb8006a6d4c003646a2d4c0028bea2d44003a4385d440027640580a003a63c8d38000fae584f89f000486cad69f37373655a0a11bfc, 0x7c003a272b3446880064274d8edd5e29cd3b6793f2b000cdc3e713e3a003a652ce26003a070ce180032c257e18003833156cd492e67060002e737656d1b6d82b32302605edfb375d57313e69c11b017145795b5c0783000, 0x7d9d67ae800d4c5efac800ddcfb1f6000140fb1f6000ddcfa39b800e8e47c8f800e6447c8f800db3c9f990007041e03c000e3ac8ec9dff5c2cbb80f133440f8c6f31001cc0c698d00199b1dbabc539a76cf27e60003a503e, 0xec0f40b873711bd874e19052600276403ec2003991702e000353760ec0003af92fec000353293526003afa935260027672b526a4c0075febe003af6c8ebfd7c00517ebfd7c00742717d7c00585d11d78000760f10148ff37, 0x18857e2fc001cc78ef1d000a1798f310007d52a731001c1848f06001cc1e4706000d8f3834dce6b5f956a35249e5e43c80012185ce56b3b69f3738a0ac3a40981782f73746b46e0d6fb862c7667c76e67316b36ffaea93, 0x6754bf89991ec730111225bf4644006a644a89400740ebe89512800147b9fb180050a644c8800ec54be978007578a734ed9e4fd8800486cad676d3db602605df585f5f97d6dfe9c46c9b596a75a4d08c3175d000a153aa75, 0xd3a4fdd5e3b74d909cbf0e16f9a711ec870bb48b8c92077b95e73f00efd90005178d11a0007428d11a0006583ea9670e800a4804c0b9917f96fb6de1d62b4bef027b322003a027b4f60032c27b4f60037761dc3a003a1ac7, 0x70bb49c26665af88b39a3504b2b2214c51fa2fcff54e5260005c85664639b3834d44921b2b59d68b6d2db66e7143a409817b90cfd49f06b994938eae1eba6476ef03c3a57a343fc2521dfb240532200276764ec8000e791b, 0xcdd6dad3dd9d2e645895bee18b1d49876e26cebae86a81afc0c4991001063b0c1b32105fae800e8906e0d80080a6508d932af3cdd49eb2253043132930013b3136260013b149a93000e5f870b7cd388c9fbabc76e9b216c8, 0x1cd9c00981769a89243191b2179991b226e795b375b6b4f766de5276256fb862c7ecbd983b4052375e79bf01eceb86cd991001a98a5f67001d743540d7e0627b3000ec5af3b28001cd9c1a6a2490ce28098170ac2e474e56, 0x179ac9de7ed367ad334868da59cc76a000fd347f69000fd33363b757da394bf40004fccf34ed53ca608f2900028208c11000ead2213fe1e67bb4000d52d3b39ad733ce57216bad20891fa000140fd1120001460b817000, 0xd1fdc3b8800b0b047b8000e8bda3b7800b24dcec981390da0b4bc2305dda96976dd2e003b6e8fedddafb6800e57a43b7000e87698e5696ed7d5bb676d001a9bb676c001d7f82f6c001d27ab7560013b11276b001d1ce51ca, 0xdfbdd8006c8d45a88000b8eebdd4004016aa33fba8003eb9605c0b80019b6008ac158003b9f74ee800213394ee8003af773000e68d19a3001dc8530a600199b3999e72fdc800585124248002854849080066d4849080076f, 0x6e6d34736979632d838d72b2604fb50c85a5dc6d372d485a5b42659ee024853381e2268ce1b56ab5dd27b8aceeaf17bb0d6eef48fbc000e809c3bb800ee7ddbbb000d45ddbbb000736e37bb000d45a88006a2eeda88004ab, 0xef0001f1388ef0001f910d21a0007363669b649b9d93ce004ec6c86d05daa11ad205ddb74b800b0cd3738656cdc320c8da7b1b21b1b0007b18d8c880069b9c073191b24dcf4bcb196c1c7bc656cdd69c640e60019c0c8d92, 0x9b736c0034dce004ec93731cd8d80b9cfd2f2d838f6ab0c645ee5e6b26cb36aebeee369b96a42643a5b42659ee107c49381e2270c86b56ab53dfbc0acef2f17bd000ee7de7bc800e81a8bbcf79001d15cd8feef20028bf78, 0xb0f493a0f1977f497be0007aeefddf8000ad643bd0006442e6c86970019c0098171cc73da6d926e764ef3636d2fc625b5720e3da96977ae829cf8cdb7b4d36fb7e8f442eef8177b9fd8d8004011a5dec003a71a4348003a0, 0xcdc05c731cfdabaf9a6de66e7df3af58d7459dbbef7eef8003b1497efc00398025efa00395e76cec002763a27440035375eebc003af77debc00395ed2efa00338013c6ddeb4be6e1cdaf9a6991b7cc4aefdbc62b3bdb34d4, 0xcac1c43b5a7f00001b9b5896d7303bf7f00117d6fadf0016156fadf0019c009e36d2f9bb2b0171cc73f6aebe69b636435a7efe0b83b0627a1df5d14c36e6cabb3d93b7cc55ab5e074400202b73d0508fbf800ce004f1b697, 0x62b6fefc5e077ec027e501572398006700278dbbd0e6d2f9b9d1191b7cc4bbe323cac05ce7ebe69b3516faf7b90cffbff80bdd2d856b7078f677bcf17182d16f5776b68d187d6468cb194003e28cb194003551823040066e, 0x6aa6d3bf80084ddc9c9f7c001dcdc3386001d031b636001d1600e6d0338d8003d68cb19400355355194003d63dd064006d64d2e8800670026d34736bedeb8db4be56cdd6dbbd77c745064c8dbe625197a0f4de33052cdae1, 0x42fe140074542e85c003f2df5e10003e22845080074030e61c0066d802294528008bf42a85000b0b42a850007b1e0fc1800bd5aa4cf70f33b9cc66e30b2bca5ddf00f06000ca77f963e07c10007b0bdbc08007addffbf800, 0x8f7c9bc4ec99025af8142d8f6001aaec9d92001f971525de24003d72d25a4005ee78e2b7c4000f0de1fc3800956f5c9ef8700028cfae5846be18005ec8ca04c5cd92ee3657c1b7396216257593a1429521187d65698a1784, 0xa8b1af8178e00117ea2d45001099f4f8d000f5caaf8c000f8a7c4f80001a27c4f80012ac0e78b00004ec35115efa5c2066ef140022fd11a22002c2d11a220032b5b6cdde1c09817b25e23bd5720e3e00b4d73b4e2b525a21, 0xf1e00170e66468335d0e87e1bb649f99e64595adb323a45cd77c1fef1e0033834d1cce89ee419ef18d9c3775ee97b3bcf85cad6db375eaef9e1e32813b25e0c6437396369ecf8713d2d1999d9ebff6c7c5b0c9f1e33c6f89, 0x2ecb3c7dcc8103b081b58aa30aaed019032002c2819032003439bd469c349f99ece7b65caefdcf98ef87e39e219c4f7388032e3467b9327a6ab3870e72033714efc25d7b07f47a78a88825518032001ebd51aa2001aaf8f, 0x745195ee419ef18d9c3775ef9e0af6779ee9e163db73b279bbc501958ecb052f7b1d70200c8008023ac75800ce0399d14657b9067bc63670ddd7ba78af1cb85a6decef3e17374d43227fee433fef804fbd169646b1f2b5b6, 0xeebdf3ba465ce004da6decef3e172b5b68f6dcec9819d7dc0caf0fe206b849e9eeb7fb95299ff0320028bc4d3fe002854fdef4ffcb4c813dc00027315bb44f400586f1c40c00702ef742a7ef7a7fe5a6408fe000d37380e6, 0xd2f95adb66e033bf1d1782ee91940bb4def31ec81f8a726b1d965bface13a0b84e000b8591ce527be3e040ec14b546153930016179613d001de8b4e97cad6d80bf03d6e57a470fe2d70a8818001cce8bc13dc833de31b386, 0x70ddd7be77a2d2c8f2b5b6f0405da6ae109d79ade5276e040d8959db7cd1563db4f1e420af2517264a8270007e44a895000e774a9c9800e7725528800e8094484000802420818007b839a0cf78c6ce1bbaf7cce004fbd169, 0xb2367c38b333d2d1bc6db1bffe31864f88f400073019df8e8bc13dc833de31b386eebdf232e70026d374bf7acad6d8b484eb27135b8103dcbc0a2a84e00145e2ac5500109a5344d0019c0733a2027a5f374d47b9067bc636, 0xdf91ebb8c19ef004ec9373bcdde6c9bdcc6ce1bbaf7cee91947f4a67774ab5605812450bb578c42e3f8003f2e2bd6a95000b0cea82c4aea155463dc2a94c003818bd9091ec000a51fc3f800013b24dcef3586cad9b8645a7, 0x8f40032b72dd2f649b9de6ed47b86468442e00395eba3dc0035309d1fc003a51a709c000733a2ce004da6bdc833197bc63670ddd7ba77cf040677e04eb24dcec9c7a1fd6dd216963dddc2570190019c0270e6744d37c1019, 0x34520796000e8e44088000e64440880001fdd0fa581302f649b9e82bcd1ea119ee1884c8175e7e4c3216966eedda3e8dbcd97a51388000e64510a200074e510a2000d4d46e8d800e81d7c95d1b00086895bcd256003a651b, 0x42f674f3b45b4d6dc270fe5a1c434bb245c39bada72cd30bc573e3fd644a67ebcdf05c4000744077e08004ecc7f8fc0039727eeaf1de665af8890acbbc7fdab1f800defb7773bd0ed4001d42e75ce0037b698d30000c4910, 0x33d0c5c38aebc1387f4865a085edbda6e2161ec9d246e764b4bb231d366cf750b313aca279d58f7e28b8019001d8a4f78a001bda27c4f001d0fa5f85a17e0a85800e9942e85800e9904bc28001cc067a1ba2ce0d3643013, 0x3988f934571218004ec998ae0006a643486800740ebe8690d00050a628c5000ebdc00c4eb22bc757c5170908f43bf03f42e003a203f07e003530e61cc003af8e61cc003c30e61cc00255ab81cc0033801302ed34733a2, 0x2e293c511f2ac4d2434bd5c3c40007322ac558000e63288a8eaab8148290006581482900021ad6595adb21a000d3ef66fcda839baf743027799b9d9002f61e85a17b6f6e4ee98a43521bc5194454ae2660003ea28d1522a, 0xf042e9e6944f1e757c511f2ac4d25eccc001a9bc7f8f001d7fa8f8f001d105d0ba000d35a7decdf9b52c6f439025127e87a045676d43453cebc592698f1c000881a2903e1800743435c40c5710000628c4db7314003af373, 0x5a1e3a409449fa1e81159db50d1578b24dcda60dcf8e001d28dc9b9001cc3736e6000e2bc10ba75efc1e68d7289e3e701d5f0de3800523820167c3000b1bd79c5670026d340cb4fbccdcdb85ecb2005f6a6fc999c43c378e, 0x5c23a7c8c50f262b7c8800b1a399c5670026d340cb4fbccdcdb859002e513c7f91f26651151d55703a7ca000ebde2bc9156f26003b1535f2400034535a6a0003d022b3b6a1a2f905e2c9373791001d2966790001637a1e70, 0xf2665056c50c580032c412824001a862cc5d8ef3367352a9b209412001331c5670026d340cb4fbccdcdb85ecb2005fc7717f23e085d3aff1c001a681969f7b33801302f642f33706e7333c7717b1ae2bca3cd2e3a3f2b5a8, 0xac1b77ca000e81e47c8800e89e3bc8800cccb5f126b537a675cbec8716e55d587a69d8bab4229f1c00034568ad00031d9bd69c9aa9ae2e001332c6b8a69a065a7decce004ef359002fe3a85c12e2fa3c39e56b360143d0e9, 0x148206f86f30653cc0009c6fcc2cf98000ebe21782f1e5c6246bedebb5640797000e29a7decbcd642c3d0b825c5f47873f0595b375b6b4f66c02f910f43a4ec442f2a4a73b171891e5800762f29e540063bcccb5dcaebc, 0x32d3ef33736e17b2c8017c59df7cb799f35e5c6bf9b9fbe0bcc6bed6f381f8786c5800170e96b51e6c0038a1d22ead4022d2c1ea7ef9a001df5c5717f2e3a45d5a8b4195811696693a3c3d4bcc2fe63c7acb2f093a41f99, 0x76a2b462482f320035303cf2e0032b59d0f4bc6cdee6f37b980038acad6a074e6ea17207cdf7d9fa1e86be8df2d41b7a8bd88b0af7bc2b00145e15c2b001d2215c2b001afb6ef0388be58004ec31662c004ccb1b9c009b4d, 0xe00d17c8323885b9bbef938560026658d7159c009b4d032d3ef33736e17b2c8017c5868bb775531795ad3d9db50d15918e9857c5fc86e6f33e4856eb7454ed619c49f005afbebd04540028bc33866003a443386600031797, 0xce004c0bde66e68aba198a4342926658debcdc2c842bd2fa3ed4486045e283d77d9790ce5462c1884c817449856003773dbc580022fca8950003774a89500035357a866001a6b4fbd9c5fa198a435636f3590cad6daceda8, 0x7b600142a43486000faa43486003a003c078003a203c078000312d20b19ef331bddb0b5ccee7cc48e5f34f0dd6bb21c283caf4f6c1e000e868a8c54cc714d340cb4fbd99c009d90e2f0afc10ba75f0ac0034d032d3ef6717, 0xbccdcfa198a434291c5370b21e085d3af1afe4bc9956efb2f3cdd873b1e547de6eceda4df80fb001d0cc50d74352f05c017d2f0cc1e5a8b418b0112436963ec173497b73230bdfd3326e491b021f6001429993320037b459, 0x7ac3ec7d8007b07c87d800ce004da681969f799b9b7002fd0ec6ccc454868c50a48563ed5b87a1ae08adbda8e01a5e2159befbc4052000e87d2ef33736e005fc9f7d979e6ea32b7991510992b700028d5bab700004c0bb4f, 0x6476d15bc2b839166430008b3b54e7c2a8a03b22c8008911308d8ec85b164002ad5cf3837a9cfc8d4f2659fe8560032b59d0f4bc6cdaadf36adc0039babeab40071555a8a8007459568650c800e807c8f9000e8a910f9000, 0x4556d15bc2b286001d000500a001f93d700a0140070ddb2504691437ea1cf4780500a00310941282003c48fb69b9c1d7c59d1fe2c39e56cdd676d4345455072da2b7857330007891f6d34f9219cad9badb59db51c01a2a2a, 0x1bc001d38de1bc001f14cc9e8000344f49980033801302e065a7d9069b799b8373149332435ec1c43ee950052876a32b022d1e1ebcc6bed6f7da707868560000c8a41f79c009b4d69f799b9b70b2005ceee9764767737345, 0x6e6dc2c8017994867c59717e73d2b90de8924d110c82a8c0038c486979e6e6500074132a430000322907de70026d35a7de66e6dc2f659002e38bc4c868565c5e6e8ff161cf2b5a7b3ad15152b79e8378313b5856002008de, 0x856064520fbce004da6b4fbccdcdb859002f5183d37d045166dbd9db51c01a2af1d2ec8eda59bf36e4d3099a45ef365f78ba8c00142a2f45e0038aa2f45e003a019a334001cd19a33400142a614c2001ebb7d6fa00009de6, 0xabe002a337d994867c5cfd7ebe6ea3000740fd5fa800a8c86695481a8c001684c5dbbbdcff484a8869aa30000322907df18ce004da6b4fbccdcdb859085751a9548688532bcd8a50f408aceda868abc591aad7268be15800, 0xe20001f91418e600338013032d3ec834dbd82900bde66e0dcc7dc2b559c5ea36e6f127cb2b5b6b3b6a380345454c8ca1db4839e6ecdc4deebdda398fa89a001cdc738e60010cd2af1757f73000e2afcaafd5f000388973cd, 0xb699ba702ad5ceab400670026065a7d9069b7b0526e6bccdcdb807a045676d4345455a5d91ab78560000c8a41f79c009b4d69f799b9b70bd96400bc2b559c5ea3789dcd13640f100f408ad414383850c004819fb07239da8, 0x1c450c7dde602f136afe8fcad6db811d591c46c9a4f488637a26800856d340cb4fbd8388520fbce004ec801755b95a39e8f9c1e61f86b7f0d1340042bce004c0cb4fb20d36f60a4dcc3eef33736e1676d4345455a5d91c1c, 0x75fa3f2b2ad39f3d2280de55a00215e70026065a7d9069b7b0526e6f12388a18fbbccdc00bad089a7cb2b5b6b4fc08ead469e9c40311347a9b98004f488637b88000237dfe445460010af38013032d3ec834dbd829373789, 0x2fafb6a9cf55b07df987785600142aad55a001f9715eb6ab4003553a674c001430322907db4d69f7b338013b2038a15aade056df2b68fedf57e26805d7de600280069a065a7decdcdc5e158a4f123ef38013bcd6400bc59, 0xf97f5f75b8221eb4df99f320035c434b8395f2de5df32001caad719ae8743f0dcf99e5cf6bee07b7790a66bd9d6c0066eba4c4788000b8162189ee6001706e4dce63597ee9e5dcb795f9d695674ceeeb44d0014a9ee013, 0x72a4ff38e3933c85bccd225bb0443d69bd710137aed535e45cc848500c0019168fccd9e466e3b468eafb413f73d044cf75b4b99f608800750b756e800d1ec89fa5c1b78c46e744ddcdc4049bc8ccd8edd593fc73da11a670, 0x287c632b0223a70adf84e0e11b6c037529ac01d76007001885c13a8706d3da805a0b6412ec5cc681729b2b66bbe01c0068f644fd2de5c1623726e744d63401b73007e2174da6e705d8c4c49b636797e5e4666c768d1d5f68, 0xa8c16c00005286064520fb7b99c009b4d69f799b9b70bd964265219a55e2dfaf9b00f6deceda8e04d174bb2375f6d3372ac79be602d1084a201c003f22f216800670026d340cb4fbccdc1b98a41f764002ccaf16fd7cda19, 0xb3b6a0c4eac68abc74bb23b37e6dc9a6145ef355bf8b00e0000c8a41f79c009b4d69f799b9b70bd96400b94300a01c3d37d0456ded4702d2e16fc5c423aaab38bd465a1322629fe00a0000981775eab38bad07e1e01f9994, 0xa064520fb7b99c009b4d69f799b9b70bd96400be8f0e795b375b6b4e627566e52e33d06f062834ed5567179fb207cdf890b74928041fdebbde5f943000f5f9f05b00001452670026d340cb4fbccdcdb85900f4df4115b7, 0x7e32fc103de0012ac100200004d110c8256f5c9e4000e8a2615b8001f6f71a6b4fbd99c32b66eb4f676d4062834d1591bb5b68ab38bbcd9fa1682df9b4a3034bce9e45ea34004267bc8bc002852f25e40066d51a5e400007, 0x6aa691ef000027643b7de66e6dc2f60177905c6618de892ab38bbde790000a180700a064520fbce004da6b4fbccdcdb85ecb2005cc4eacdca5c6afcf41bca374bbc8893c5def2ac51a002f63cd9fbe6ec39d80b740206ef5, 0x73b035e60812ccf95e9288a440004fbe57ca001c18811020019158b49a262d4061856001c16210c21840068f6450132cf082bf95e8e5a849b044002c7db747202000750340680007ae5f0be0006aab596b0007acf79ef000, 0x6c763800311b93749a0365b9551800322d1f481d5c04a4704615e57d08fd09fdce62348ac35cfd8748800520a46eae08e8f645012e7311b9b71e15e57d08fd09f99ece79e466b9ed0fc373e6296725217624db2426361859, 0xb21dbdee4f41bd16d560f879a5f128c36de2661270d089548910c4a001d169152200148e9068f644eae0241185795f4252200d6399caec49ba82c9350b0f6fd87d2200195f42006645a3dfa13fb0c6fba9546d40d42c75df, 0x56e9465bacba08980593cda465f06843600e00248d042b74100077296f2dc00068aff2dc00062bfa94530c912b6169c9bdaf36944003d72b656c00062c2ef71e697c4a32dd272cb587036800594a2003b9cb796e003bb636, 0x737be61b000b0a3a9e40008bf5256b000edeadca1d724a20022f943286002c2d0d2860000ca8db6e08b3801369ad3ef33733bb681a4e1769764052656ede50c038051f6f71b85ec02f57de43de347dd3baad6eed128ca11b, 0xbc001c0067069a04c0b81969f642f3373148f7002a8db6f958111ddedf681a5b49c2e01e9510d8e7de31b386eea40fba77c347e1d28eb74431c16b3c834d0da7e44a5d0014006315d0ba00045f89512800585a0f1280073b, 0x1d1655a1f43e001b2dea69f61844de0628c032b66eb31a36e6f064015c081c199e7de06aedbef2bad468008023546a800dadb516f903000d3ec3316b87661910b962968adeee3bbad21ade5ab5fcb40c8006556f98ab56, 0xd3823047f37a5046ea48009d90269400070623c47800ced766910005c2016d1348112d3e6a25543ee8ba0bbf80d03a82336bff434003065051c282000e771c2380000cf4a23800050aa0941000cdaa0941000c42e9d83306, 0xdf20037b4e89d000033ce89d0003a3a044080019e33fc155fc0034868b6bea4800bd4d3ec30896cac5afc01900ad36d15e051ad21a2b14c2d6c32b66eb6d66ec8d9d9dc01d93e43a1b48ac68fe3cd5254680062b7813db5f]
private def sub_c_0_5 : List Nat := [0x51a003a028a514003a2a8a51400044b4fe869eec6a04843a70d408a80b084003821142280072be886a0d4000e8908610800648016d13485c2225a7b27a1b7ffa1d22b1ac190204e1fd3a39f50d0006277cf3e001d5772c81, 0xafecdae6421000016f534fb7d61844e56b6d66ec8e8d9dcc9170b1500f68946de0690d16a4b006c95fecedf8b9990d9b644a1b722e6b1bbab95729e51d079270ab69bfec1a10ce7515410af18946d396974f35da73c81ce3, 0xf34cb139f9d001a5990a73485023b86ddf3955d3980073755eab800e2bb87ce000b29689a459e6a972279b3d67f39efa79a001e02c3dbfe1240963d86f32001762eab87e0000089d5203006000b2561995d0d000d21a2db2, 0x31b70cbd1d1f3eca0f74e87e779430fa0001d2b69f9f001cace89d1001d8a90d21001d1ced1da000f8b1c63800161ac932bb27a5921408dbbc6aabf70f39e7800799b0f6ff84b0f204322ef586b24d5db34ef670646f3ea9, 0xaba00033d5daba0025582c0580033582c0580001d2e16499592330f44d6fc35f80f40f720437fdba92929d578e170e95328f43797c27a2001cee49fa1001d152524a001cedf137f6fe003a186be5b9581d701d7dbd4ed521, 0xf3d9efd1dbeb86c532ce5a4a7b8e0474d430bdeab81ff3a0038a81f03e00142a184300038aa18430003ce86bb117afcc889f3c15ad1348b3d95b3df2dc71966e15bbf4564edc32bbcac194147091bac81655df46001cdd5d, 0xe5b967d1d86b2432195de7b27e93d1800d2cc87a19ca3ddc07b5ef5f3e637d2000e8676835d88cad9ec2b701b44728d0b48b26636cf32507d795b8b2bbc8223d1800e5622044000e94684d0800f33cb72b5ebf3a1aec4089, 0x580b0000730ae95d000067ae95d000740f4de980065848be980006bb24caec9a73f48dc6f3a7300164fd2d9eb20d2044a73ef4c92d127300164ec3599e5ac3d90dbfb44ce976273f4979f420c84e6001a834fbcde940006b, 0xe3be8910273001a9910220001d03afa20440002764c9f44003b138c718003a1e560d7623d1dbbb869cf3d856f4d689a459ef45e82c99a1656636f2b064095d16004ca43017861eeb849cc007440981300066b09813000744, 0xa153c2780019b53c278000b8592a53811acb9aaa0aba187c278d7da5e3ce80084cfb5f6800e2aa81500006abcd79a800019e67cea734e6000737434e761edfe96395c25879021916eeef586b24d5d9c5e7719e90f721a, 0xb1f60edbdebf3aba973708f476ff7e3158c76f8c8f1ecdd3a7d3f9d000f631bfa7000f8a74ce9001617d1fa3001a1f86e29e10519f0fa3001689bc09c65f7afcedbf62b779add677d69e36ef1aac756813f9d001c5413827, 0xbbcd6df5e3a5df43b5f6f5ec3b58d4512f52003a6512a24003a250ea1c0037b2ef5de0027663ac74001752e6b7f4a58ae6eb7cb1fd4000e814a694800ec596294d29000a154728e0007d54728e001666d15af6f16c970e19, 0xbd76deccd83b1f6bd97b78b6586570f9de87d7ba5a8ef51ea5929dae03d54c4ee5928634bc75c17aafd6203e75947fa0a497a1e74002854929240074ca3f47c0074a588b100074a57eafc0076292925000743e977aedfb15, 0xdf8f696852a9c32ef6eef7040f41de0007c538670800d4ac87a7a43f0bc6b6b2aca42ef3814fcdea2f41fbb2778003a33bc7780004fbbc778002ccb24b0f64fcefa800160ec7b25f3a00139d99f3a15939800b29689a4089, 0xb089cecbd9a2056fc35e5644de6590e96f534c929faa000a16995320019b79dd32a64003a1f013b5ea4003286a96fbd4000b0d649942730017ac06273f50c87ccd87b26ef2c3592656030006a564395b3dbbcf4efd76b6d4, 0x70bb49c5f0d37b6fa01f2e31ef9899950f599b988fad2c564247b2848b64922800b7961188fad000b1df06d5def303d600001964009d844e765ecd102bbfea2f2dbf0d7e6590a46d2d7ae9971a4951c2f7061f5600006590, 0xd795913799643a5804813f5700f80dd2d7dbd4e8fac31b3a15d2f8a03eac0074a574ae800285f59eb0001f54f3eb00076248b00c00248c76e9b2168ad0cd931eed8cccb5f126b570f9f334ba3ce6679cbf27c786f1cfec8, 0xbbebe997b0e29b778d24adf955e3852af09238048007c5c538a000e8a03fd8000b0964380faed7dbd4e8ed631b38d5d2f88f1407d67af001cc23c478001d8b827ae000032c27aab86ce2ddd904e765ecd102bbfea2f2dbf, 0xb10d3c7dd90b0966acbdeca65ec1211dddbbc682da4ab4555e3834ba556824778c0180000480b69e776cb80b0016533f77a016002f580cb21612cd59701202d39e9648c40b2b321f3377edfa260d7ea2f2faab7770d9c7ab, 0xf64002c95a068fec400693671ea92afabf54003a07abf56002c2f45d61eac00338d27e673b7aa0013b355799000027d8594b44d3da5d84b3565f4aa55665cb4111ddcb2a52d05dfb7ed519b5ca680daaea60d6314c800009, 0x6fb79fda8015a54aa9e4fe585ed800355584b08003dcdcaf7adb80148468fdaf7421bdd7bc776c6c0040073b921ed40073bd3fed00072d69da132b0b9075ea80dd9e64d96bd8b3266179371fb26dcdb307fb3000ca9ab5ca, 0x9b70c7dc9342f12461880050bee7dc800e2bee7dc80044e887017b9001d153126200148000b7df70002008bb1760027e0a6585edc0000c7b80275f6dda6567ac834769ed3aca5ea02fbc29277af67c6b5ba42b41387da373, 0x70611422800c62c218400074ec2184000956a85508007c5b1fdb800b0b4728e000f6c0338c3dc01367ac834769ed3aca5eab3005f78524ef490ad037396379d69092f6fb94d1dadee9dd45df76c6dde086fb843fb5956262, 0x86355400585db90c4007454de9bc007187b8024067b6863ec2ca5a269e3eda5d84b3565ef6695ea4908111dda381ead079cf6f481b8aac1c4752aaaa1abac23c64db32873c997a121bde31b386eea3d3ba54f76411406000, 0xf711c3bc78c21be87dc000b09d4a8e3dcc6ce1bba8f4ee92bb7f44af6dc5f7abb2f70001aa846f6c003b96fedfc001b89d44847768e02269f5560bddc4dad52e5126862d01a1093be95540074524c4980030f0d377daa26f, 0xb41a11b9b2cdb7012f3f9c5a424b700026fab08531a3003dd10faaceea2ee36002000e6e3646c00161401002000e6f9dee0dc0002c2c04808001ee009f61652d134f1f6d2ec259ab2f7b34af52485958111dd0f5683dbd55, 0x69ed3aca5eade1493bd71a485683da373658df6f3fb55a424a956ac0036b45324e58543ea1acb56150800800956ac1580008bf50ea18008bf43e87800b0b43e87800018027dc59eb20d1da7b4eb297aacc6f0a49deb96a42, 0xb0966acbdecf6090b2b0223bb6883d34bf6f68194002db6956025558e1e33d090def18d9c3775ee92bb7f44af6dc5f7a8bd7640040000969f612c8328b2e08acd294bbed52e5340685760010007b8024016dda6567ac8347, 0xb2e72b2b0220f5eb90d2b0a65df409da269768194559005d4bb53d0aabb5401000147dabb5000d279daaabd0def564004ec03b554006a6a654c80075fdf74c800749ab2ac0001f5cb09b006000012f7006001b10d3c7dd90, 0x395ec5a7373659a0af55e75a503fabef539e86a5e82e5464d2a1f9ff70211fb210e3d85c01000e568410800073484108000cd6210420007e67c7dc000146a8d51800ec5d5fab800cb103e07800003d0c04b4f019642c259a, 0xd7db77dd67e69e03011584b341e8e57ae435eee5daec6716fd4a0010013b2637bb00195b5f743b296233f524c3b67ac81caf62d3a07b73bcf9f800583b2fcc5a7d88f74000008e6e8602401594b11bc33f524cad67ac8017, 0x7ac778ef0007b0778ef0000f9c0caf249e63ded4a32af62ee2cf097cfc002c2e92770000503b85280019d337b1602c00587b27e740100001200401696b2ed3eca588de00040059a69f652c452400400005809003d0c73002, 0xd39a7b17bc2dc4e0b53b41ec6e45af6d2cf997dcadd8d8307e0e641ef00066d4748e80074f9dcce0ef32ab41ec59ab33b3d6bc4be926a6ef5dc5c8312da5d760f1d8c8321e0e82ed6bdd000e81a4b49000e8aa1349000, 0xf7def80065850def8004ecd57aac006a62dc5b8006eed5bee80034e69ec5ef087ce9ef73bdfba5294705e989475ef2cf7b16adef689c31118125d87741dddd5c30ee00117e89d1300161689d13000f61047bd000e6904208, 0x69d6602c67b69f63ec1801e9fbc005de8b7f7173f0eeebd0cfe0338655ec6cf097f838b1fb96e313233e0000ec5232460009d8fddfb800e5681be0800ebc1f3a7fbcf7567b6a96ef63aafdf189f7ff0000762925efc00740, 0xe9909e138009d9f17e2800140fe7e28007041d03a000f87d78c4ee5f7e5bbdd4a307df100037112ff07163f72ddb97dd4a307df0c0045f94728c006ee94728c0075e670cab867b1b3c25fe0e2c7ee5b8c4c8cf8400004d97, 0xdd5a85907c300094e1a34fd19701a75c6b3cd1fd8db1f64cb9b633ef87722f96936eec2e8e420481f0c0066d4809000035c6bc2f307b77f860002c67be870cced7c2f87679a3fb1b63ef9977c4d561d03c7c584e667e1000, 0xcd99ac4d89b000026cbb4eb301633db4fb1f60c00f4f9ddf02e368cb7f783cede7f85defe1b2a323ec6cf097d24ef5dc607313ac9d744103ff0000401c0f81c0034fb80d3ae37c36e2c9da9da0f63722d7b6967ccbae56ec, 0xf8d398bde16a2dc2f43246e2705a9fbcb41ec6e43356676bdb4b3ec1ec804de0e61cd82f8fc6e63f1fe47c9000a17e47c80007d544fc8001d3071fc7000c19b82822f34e7e3000e774e69c8000cf4e69c800c62c3987000, 0x5a0b4005178d51a8007428d51a800001004c9004d9769d661a7d8fb07e75b85bfb8b7a18be8c6a37843e7c9b3cd1fd8db1655ec9ab32f6d8cf9b6dd6f9583f0730cf8dcc4727c90007d4720e4001ea99859ef94001a7e8c, 0x50a93d27800f92026cbb4ebcedc702801004c9005dc5654b4ac187cf81663a7b8af7c3f7aba1a313c03ab46a05aa889a220efb555ea2d0f97f3000744089f2c006a6544a880075f544a88006a605a0b40075f05a0b400383, 0x7796ac02392724003d6392724003a08050080009f805008003d85aab5400009b2ed380080264802ee2fc9bcff02c7d83e9ed1fd8db16e2b4995605f99ef4a11897bc298d344a49293d2ad26adeb9be6000ee55beb7800, 0x641f38000e6670cab867b1a436790d189f835595c2a2f9a003a4d56aac00004d9769df26f3802f800059234fb0602c3e5bfb8ac5ef0fccb3d6bdb89c16a7ef197da0b90ccdb4b3ec1ec804deea6c0d6af89c9e63f1fe47cc, 0xf80001a734fb8d703e7a53649d3fe1fcefa167b02fb15a5ef45314234c626257d1000d541efd0000c921a74fe86398ed7cdf9d67bd8ad2f7dd5d0d189f77d59517cf000c91b8b276a7683d8dc8b5eda59f32eb95bb3756a1, 0xc1f82d8cfcf001682e05a8f9383d8e58964b632dfe8cf98001bdb61c1cd9f05df16b7f2400001e9f3b804d83b2ed3da7002649f03e4de7f9971ae068cb7f7821a7cf4a7f459c32a5abec4c4bdeb3d3f1a9e92bf050f219a6, 0xa6d4d800285fabf540066d511f54003196397bfea000bd1718647d3001669a7d93d7ecabe7fb1b3df3c003e2d7fafc0034fb80c9da9fcfddff480034eb8cdc593b53f63682e433e6d3bb3e6656643a8348d8cb65735bdb2e, 0xdcd71bd55c8635653507d4b41a9590dc0c1ededb0fc9c1d72af8e04bf8b1c4e7d7486a39ccfd7001d31ccb99000c27736a0b8d95bd55cdb29f5352b21bd17abb7a72fab61e10694d6fc6beb3b80c5f5c0073ba6df5800067, 0xc9d94b2a7d8b917bfe5655c1ccbb26000b76d71af60ec1ecb98c816fb0002c4321bd1f4d9f7b2b41f5ec9da1695f5c0065669d71bd8d9edcdeaae47d767df5c005c6e5b67b736a0cadeaae6e5adc7683ebeecfae002cf656, 0xf4ec584264eb94c7d8ee15c91952ff32e7f448cf322f90d4ab83800740fe9fd00013efe9fd0005a5ef729654001d3ca11897bd3f0531a6ca400255f07c9c003505bb64b792eedc0e5ba132b7b16e7ecbebb6c6db84f24e4c, 0x1cc3a8750001a1b3b037f9ff600072bd15f3c004ec06e0dc00316dde735ae35eb94c7d8ee0fdde00004801f8195990f2db34d3b4234fd41776c9d87b76c96f27cf4a7c617574f9dd05f21e44b817ab52d9e68f9333dbbc, 0x486e6726000f81cb404801643669a7684bd4d3ec9d87cadd3e776a0b8105edddddc8791175325bc9f4acf707c99d0c5c38a3b4c587eeef671f2b49fd8ea17299731f63acf80b60fcf0d8af9016001caf3c678001bdba8750, 0x6217859d337e5ba1352b21cacc52e567463ec759f35cc2b83ee9e1713ccdb0736d6cec2eff64c7b9e9e9a3fafaa48e9ba2fcf059783fd2001cee50707001870b2965000fcb68678001cee9bd3700019e9bd3700027190a8e, 0x3d3fe0656e5ac86c3d93b34d3da768402ccde9233ab7606ef4310bc3f66cf5b26e2d4d9b5c86d2cfae55d5628c66d060fdd80040034e69ec42f0b37e5ba13e97b1f64db5b633eba77218cb5cc1f8399b7d9000d1da734f, 0x1eee37ad8ce2ed281440b0c2633800340d857d2d07da6dd653ed800638c66e9fda0016f2c25d3babaf5bb26b0000248619ece60580039727fc3b93bab4d69a85be3cc779a71ee66c46e7d6bb95c49909d1b8703402400009, 0xc488d5d1d6070ee2e6301adf64bdcf92b4d407400340b78c4f5ea2ed1fafb81eddc85bf5cae715af99b3c8cdc77abdd0a1529ee434393fc52e7b8692833da6f3e70fd709136da941d4e222e1cb7e008e62a989a045c40bc3, 0x757b6f34e3cc77e5311b85c7b99b5dad772b8911ae42746e1dc5e90035bee6339f256338005bc6277eae0a2ed1fafb6eed1b17f6b5edf4ba633b1ce9072e4fc0ef0ee4fb21d5edb16f8f31de69c7b99b6c62370b9cd6bb95, 0xcacc8ac3350c2775b6e99e4b4e5c9feaacf9c9dd5edbcd38f31df94c47998752d772b89311642510e1d0ae90553c2875000c42b71548000d159144000cceaa475000d7db76c233a66f62f2b68f33c969cb93fd559f393ec8, 0x34b658671539df7cd8d5d35b8338005d6b78d96c265664561b5f350b2881d96e05c88696cb72f1d59cf87e66c768d1d594f488e574393fc53b3f4fe71e1a4a0a8941d2d9f24eda14a4d29a2336c31254bc2dc001afb97d84, 0xc38614c2800140f91f2000d1f9cf87ecfccd9e51126dc768d357edf756911cae29d61ae7200770470416e000b096f373337674c4ac5e4bcac33b24e13c28c6867000b096f373337b82bd59d312b0d62f2b44d03a05afd644, 0x94000293e9a676c9af1985001612de6e666ece98958bfb565103e564d6266c35c11e1f6e26e8f02d92efd2f5c29b0af9e49b413bf221a5b2cb70cf39727fc3b643ab50e2df5e669db7abb11b85d5af90b417530b278b4000, 0xe5e002ca207b20c8b47d886755eccf39727fc3b93ec87562df1e6bccd3abb6de2370baab56ef53bf5e887114d33cbc0039a22845000588ce7c3f3363b7569135869fdb610554d64a00b22bd8000d15eeb2000b78c474244d, 0xb1081e93b37d3584ee0d90645a3d2d90cce6b5ccf395c49a8dcb93fc85ad5c3a66e1dc9f643abd2066f3e63ca63c2b34edbd5ce1756d7afb8002c433ab2881ec8322b0d49d7af2f01267b39f0fcf23353568773dc353367c, 0xbacce99bd90cad95e501df30a002ca58840f49ec865664561b4a5bc623a3d9bdc1d3584f97de1294d96f9dca615f72bd99e72e4ff87727d90eac5be3cc77af334e66db7abb11b855afaab56e243bf5e887387e1477c00594, 0x2d0001c104f09e002c25bcdcccdd9d312b1795935dc1b0c3c325dfab2881d96e0519c5a35ee1330b926cb64434a33800584b79b999bb3a62562f2b26bb836187864bbf5f68b431ac2661724d96c88694b4000b1165103985, 0x838f290507d71400a0aa9349b5645d6425c3256539419e301c68d0884a614e6b98fa544610aa90a07400665c3e32464800b09a3dcb93fe1db21d58b7c77af334e66db7abb11b855afaab56b95c4988b7a9677472b5f204f, 0xc937ff076446b97e6fd36318400191b19b16104005fab096f373337b82bd59d312b1761b2b0161e113535fdb19c0758cebdbe984cb463933da6f21673e1fbf5cae66cf2334cee71c77abf6fe87c53a2358216489c37206db, 0x192002c25bcdcccdee0b3a03a529b2dbeb943c1a05f303a002c25bcdccce99b81db7d729a05f46ed74c20d9440ecb46481d001706de584b7d729a0341c29b0afa36e6ed682e9b226d195adb0c234a324005cfc0b6773ab44, 0xb6c6946135202d9bb436055ea324cf39727fc3b93ec87562df1e63bd799a7336dbd5d88dc2ad725b89311150230e1d0a9edd9a32400584b78c4737364b7da1b39f0fccc3371da347426713d13fd9fb734daf8db73335c1cf, 0xd9f9c49469bda0be24eccc2f06d08db02a06b2c6100066ece9b25cf5ea6792d39727f9f393babcd38f31dd35c479997c2d772b8931164270e857451edd9a33800584b79b999bb3a6c973d03dbeb94d05a061465b70588e56, 0x3ac4461656b2962d9181d00081ec25bcdcccb702b37b82bd59d3646236fae55cfcad6d9a001668362cd2e14d843085e31b6a4d12e9e55c3194f28e4fc9b927225db193add270cece7c3f3363b468eacce27a72ba1c9fe29, 0x1e0c46505e162652af9b1aba63080e80018461461000b2881ec8322b0dafb6ef03e43622eb32dbcc3ab39f0fccd8ed1a3ab488e574393fc53a7f38f0d2505074b67c9216852934a688cdb0c4952f030800584b79b999d337, 0xa5e690003009ceff4c28006d4ca2e4168000cd199e0025a003d88c2b643a80066ecaec432cdbb19c0000086b66ed400da0703ad3af4371f6230ad90c900164ad034a184002c25bcdcccdee0b3a5ea076f562ab1761b2b657, 0x96929d1c8628d92d000e8676b5583738096800321193a82ddaeab80339038011d4dc6f434eb0c9ceef32b6ccd52d092db905a19760c67ac64d25f34e4c27a19da36877d05000ded9dcef800e8e828da0006006153df0c, 0xc0296ae631019d6eeef65a65cd99aa5c82d0693066e367b7cd39309e86768da1df192002c272d67ec66e9b2e4b58292d000cb39699c5c8b08d71a36e34b4001908c9d4bd3f505c082f6ec6720ab097719c6936ca24d2d20a, 0x4bf08181e0f6c2d6ef8a0a000ea181b030019b52fa5f000b2b75302001836d7b2e594001cda9853000033d69530001cdd614f40039dd2d4b40021a7c2f9a82800001e5ac8464a0a6a1e02c35924e6cadb8b72b09685a6334, 0x5f0c0892c7d3a47ce75c90001c620544d0651f4007150640c8003a09bd134003a0815028003d77b049492800e77285810006a00e9a75e86e3ec6d78eab4030805dc6b81a521a74f66682929a5a43e9e950298604c8139341, 0x72f2b2441a7da97aa8380027eeaf1dba672fc385be69cccb5f123a3c46e1f216c870bcbb5d488da869ef49a7001cc26f4ed00019ec04de001cc2bc4a1001bda76c95001701ad897074f7129e924b487f6b2604f4a814c784, 0x164ed0b4a92000085db0414003a7cee002326ccd83b1f65fcec34016d434a34e075702f5598bd1719b8fb1185680755afc33a31057cebbb7e721c90e8676bd6495dac6a250abf9dbe5d7c52da56924648009d941e96800, 0x39b6000067b64825d93d78f4f3877a9d2adf5efe8578000e81fc57b000c9123d78af000290edd49355a0ad69af00005181ead2003a641582a000fae5848e91c00324b420e99a4906f2deadf60162cd7593dccb817219fd61, 0x6a17ada6089074dc44bb27f8390202d98dad934f467be6f487cba499f348d7a2f4000e9d7a2f4001bda7ccf900019e7ccf9001cacf41e8001d1f26e4d001cc88b64d001caf7a640001702c0316b00001925aabd0d3b01dbe, 0xb0b4568a8006aaaf15e000e76f5f9c2f4001d0147a8f001d1547a8f00091d925a1074005a62f4b558073db30a43b7524a4eaade3eb495a82b4983095a001a98ad15a000568333cf2b4001c1ba80cc198003a82b456800001, 0x57800064d97649e76d0b2eb5e82b3d83ab1eba99bf4f0035870c5783a9601a808969856af5e017b894fd3e38661c8147ce1b7dbd76ab1462d5befd5cc5e9f415e31f686cfd1b26d827457098744b6bdcad0008bf4568a800, 0xe40de50809a1340039589a134001cd09a134001c1e6b140851ba89a41702c4d0005d4cdd84a72e86768da1dfc9e001a1b3fbe58bc00337b99585a1b3fbe5600003eb5e98ea985610013b317d30000f62982f4000d71a35bd, 0x84a001a76a95d4cdd29f4d4b55686c0aa78bae8004011b036000337bb0c759ee0cbe593f3b80065ccdda834cc02de5a32bce416f58a5bebbd601b1e2fbb0c770664fbe5a144d28f51482e14000b0a82d058001410a105800, 0x629723065be6639dc003536d37cb5d00012edc72069291b900000976e2cdee05c662daa5a761abbd90048ebacee00197337851702f4316d52d39a35bebbd8059a0916c6d7b0d67763f8304cb74d75eb3e4425850003a6425, 0x851700eede564b5e214000648736c2316b7cd3b77ee38500019b8c9648006cbf9d075685975af41456a14677b0171b54b4ec8056800350113902deb536296faef5806c760000337ceed4044e40b7ad4f17dd863bae9b4e4f, 0x670cc2df58062d686e6325687797073546afaa2f9580000cb9a65fdc02c97d8578b0000038ea5642a0d21c15af000142a83506000faa83506001925845c4735a45bec02c51a36e35c4000ad72dcb396b2b2ea66e325b8b27, 0xbd0c5aef69469db133b800cac735925b23bb6f98a316b98c7da1b19c158319fb60b097cf54580000c919c1cd39a000ad65666e32400c28b0081f505c0bd0c5aef69469db121400085056b96e59cb59599b8c9648004eeae2, 0x112cfd2462f602d4768000b0974d9fe7400056ac1dbb621958648016a081c0dd8469d70af45e16a6c533a4280003259200166e56b2b72dcb396a145b265d603505c0ceec5b9a327bbcd3b3a6e36a65680065600281f505c0, 0xdac8f291eea00161612424000c198a67b807e9eae282db9b5854bafe05c027f4fc34db7c00401cda2a454800b0bb736e00027e67b39e7919ae7b43f0dcf9afb81edde4299af5edc00170eddb016a2c0400583b761af505c3, 0xe293a4f4edf00195b3da43a53eb931edf001d0131a6300003f1963bdafb636b8006297af3d80160db7c2e882dd5d0d22a04dda78e71e8a001cad22a45001a1b1ce8a27f01dd588148a91400306d0cc533dfa75054d38a424, 0xd757c8ea68adaf6859a34cc198058635cdbf00f8c7a7ab94d0bcce9db9b5854cdf75ebe381700a4d3f27fa2834cb14dd553374003b9d53aa600351553aa6001cd1ba37400255f454508a00073b9bf37c00656cf61776ffa7, 0x6299273a328bca6e9b49d4c88916fc351b42cd1ad60c19200162a456029140072bd16c0400585d12b140000119256a14583b76c4035dcc63395ae19cdb8574b506746517976831463f84b96f0b687e02f5e7bd4ac93a7b01, 0xcf6568e6dc3b7cc972d31462d80af2ee3b80c2301ae237494f2a15a00090fdf757374003cef2d0d633b2cdc2ba5732e1b19657b42f295a001d3e770c964856ac1dbbcadcb725b108501aee1ea0b987358fb19b85c2ee9612, 0xdac2a6212e200167ac87b16436a5b9b0848bef752c04a399483b47358bee54c64e43faede6ae2001f59e721f268a6162800497c6beb245000326c859e2b5ec6c3599656c86d495a001e00358c9b2167800b24b53e772b72d, 0xc86c960b81bd41f6744800b3d643d8b21b52c21b9ea5e9eb8ba1f5e487ef8dd433f7e47cb74f5f75b5b269a80ed40e408c4e04685d8553001bda144f500019e7ac2800167ac87b16436a584373e9eb88c4a18e00757eb21f, 0xd1577745b52da1a2c002454b487d4c27a3fdb40002d2b20d3ae35eae87ef8ed7c292bd5f6b1a82bd40e802bfd1600005f4ffa2163e17c3d1400064d9eb21ec4ad34eb317a800e946a1d3e7772d643a12d4b736577a2a9e02, 0xda038bdc4a72c60525a3cc48d0fa5d7dbb5e4d98630c001f918630c0039dc9b936001f96d7dae0036aef728d2ff6b800e8a9752e800002569a80c9b20d3b4480bb8d703cee05b530d2c7d83b3dec6cc5ead29d3d952d2, 0xf3b0d005db1c0b702e332ed177a3003526b0cc390417bbb911ae5c867d826f8b6830dd0c5c38a3b4269080fd92b854f125d81618cc3000705884318630013b205c0b00028205c0b001bd92ea5d001cc2f6a5d001cacf11e2, 0x192000c30c9b20569a75986496a7cef2dd0873400b50b3da82e05bbbbac59976efb95f298eb41c1da2c0079d66f6ec0dfd2d12001925a9cf6c20dd7a7f7a50af6800193640ad34ebd5679a3801d28d43a7ceef63a26c1d8f, 0xc0633b2cdc0b86ce4c3000192c86c672dcad642cf00169c06f4265a39bf2b71b14b94c7d8e95a68383f073326c5700c3000b976fda095a001d3c008c9b3d640ad35068ed3acc186649dead4de8f3b7b744ea0d176eeff325, 0x619f1ba1a043193e507000e8e838c6000b2167864f4f9dc0072b72d6436a6c6186f62dccc669469c06ef5684bd1969956e3aa7ecb016432b4d460b986001cb72b17ab0d80d9c8ceb80630000c964363396e56b21678c318c, 0xbd1bc1ac5c01c8002ccb4eb31f29a3db1d29ec6c195a682cfb466f065f7a1693566d983b07b0c6b4390bcd39f72a62a9aae1c800255aae55c001cdd53aa600033d6baa600349b381c9cc47200060cdc2f47b2682db307378, 0x69d6605c38af599d87ed6bdbbc0eaac5d785d57268e585cf080051785d0b80074885d0b800746784f080009f784f08006f68bb1740074c83b5ac0009f83b07400590b32d3acc7ca671679a3db1f6363c00a0eb52392e57b2, 0x27e004000013bb21b38b32d8cad5cab1ed4848e9369d7ab4a58378495768200bdaf8f449312a3a2e616d6784003eb298f73a2c003d72a2544004abdbda24004267c6f8c0009f7c6f8c003f228d7b400363123a4d9c599, 0x6737a1ab5ca682db2eb8e4001640c359969d662f559e68f6c400e94f6363ec18c9e9ece3e56931c9776f0b5b122d8da96012b57e5695ca785b7bd6731ad6390006934aa802006d57c7a2498951d1730b6b6de000e8200400, 0x2d7b7d45402291bb670eea5b2b7524f77a5db7c003dc605f59316ea000f5ca4148000b483e75ef7dcc7e3a3feafefe19edf001d011fa3f00181721b5182fb780034167d759e1000b2061accb4eb3dec4648011c971adeef0, 0x45a8b4004ec80f01c005cbdbd75b42b56b94b483e58cc898276fef4ebdefb98fc747fd5e46433dbe001697bd3bd00b769420b1ded6cbaedd43b36b0a98a1bd00073ba6dba800536d9e9b69b000bada156907cb2167b6af5c, 0x4bff5b6f800e80a01400006ad632c874f9dd75ae5dd762fa176fc176029e0a4a8a84809d80800e8a524a4800d0b72c3e0e6603cc71d7c780e8b414cdc602002764dc9b800353029052003af8290520035322d45a003a075f, 0x35e6bc00665cd43c4788007062544a800706ea032064000526e8686a690930f000640c5f6f14982f7c722309fab8270f537848180a4800eee9d29ca0b0cb8780061e4e89d00027829225813a5f848524003d712c25800280, 0x4937b640130000f8a781af001642cf40038650bbdad975cec29bf031e23b0d7d2e77d81721d1dbdab9842033504041646897c7ee2a9d3f2604c0004ab0660cc0045fa3b47400585a3b474000a077cef8003d635e6bc00355, 0xebe4cc99800d4c0c418800ebe0c4188007060c4188003c880e7a9e4001d1cf21e40016319059eb21ec5ab5ca5a4cbc3e74f9ddef4ef6dfc3c1bf4286412b7234335ca6985c98317dbd4dd6c942312f7b566ed14cb14d79a6, 0x5100019074fad6c5ca94aa9e0577091e02a40037b15d2ba0037b6cd9e0003984aa954000731525b2f47abed5dee868c4f0058a548004ec58ab140063158ab14004c688235162800e64548a900074e548a9000d4c4cc99800, 0xd4c4608c000e80648c90001cd63190407052183434dcba04cca9317eac5754e952000e9d6f29d001a98a9152001d7d5a952001a9899933001d7d4e93300039ac66850c80c6e4686f9f371129332a4f45446f7062003a4a88, 0x3c8001cb93f7578ef332d7c44855d370e16f9a7123a3c46e1f214de8506c8d8932c04548001923ec70e7afc5dadc460c13000167ac87b16acb483e130f7dcc4f20312a5f3cc91f62317427ae3adad934d441790e6b018800, 0xf9cc508130f96200f240b3c44c000210f63efb902d2260b376b64d350f427696b0967c498000e9412c2580070412c25800e873d4f24f0362a757eab559a003982b556a00033d8256a003a22cd53a003a51b136200276152, 0x2e40030e668240480005cad1625b44df1dee52184cc15bc0010f8a9530ec8158ec76ab34007150560ac003820560ac005ca22bb58f03d012dbdca45f1982c24f10007aef608a9150012ac180300019ac18030001c83d8ad2, 0xbd5679a3db1d29ec6c7d83e9f3bae35bdde01f197de85a4d5ae53016400c707e15579742e4317dbc4c3de9de51e524180803c49278d7d6060001ee34ebd5a50f12cdd17f596f6894fa480b92fd3c40039dca25fa001f9172, 0x192007d8d9968ed3ad88e4b18f0818031bd1bc1b85c0d18d49ac5cbba1776f8b206bcd7184e006184c3a19b431852418000ded3eca4800957ac498000655ecae55ddbc2d95b1dd0062000008c9b2061acc8e4785631a7598, 0x6496a5832def4fd3541142bdc73cfb074800b8000590d52c92d4b06e8691cf7204eae39202a49ad21d0f12de001d33a99e2001d89700e40017a1a7346b3f8059937ab80c5aef35b6a372db3e0cc16c741880030d63ec859e]
private def sub_c_0_6 : List Nat := [0x649630c3583b200c6e0339b7cb818a66ed1b80c18800ba378701ae0000326cf59030d63c1877a6496a6c603160d60d8b5deb7c2459cb38cdd71ae8e7b5c0bf523fbeeae0c40067bf4fef4a12fd001d3e77590d5386b21e7b, 0xcf728aef3166aeb8277dc05bdaa43e339e9abdf757031b0bac1880069cb8180dca63ec75a0dd7f9583f073326c570251000672ce2e330100032418324b1964018b4e2b5661705ca672ce2e3031000c598a5e15c000064830, 0xde28c51961b4620033dfa79d279b8f1b87e128be84aa001dcabaca2000d199960130c00192321b320c4000c9b2061ac183064963018e6ed1ad3b018300000c1925a930d63c18b5182fd3e776de60c326c677ab07642cf001, 0xcdd9ed921d4d53d3e77316629702e8dfab921f32231d30d6bed930c6c182655247e634a4f1231ad28ca6e000e93579190009d88c51880027eeaf1de3ddb0e9b21397e4f8f3870b7cd388f332d7c48e1dd181a73fb21c5e73, 0x12800301b63ba3aa70d091cb3cb73767bb5f6c986514e9a5e6ad2394db49a46861a28003a023947200301e59e5b6bf54b63c3424737743e967bbd6529ec293cd656b9f60fe8a000e994527d800cdcc7d8edd89bc0032cf2d, 0x672ca2e04de122d8ee5e1aa28d1998e17c02279ade0ca7fd0cf71b4ec27e604c0b129024004ec8130240039727f027873ab3e82df1de69ccd88d6bb87c49024006683f27e4006a9e9bf56ad26d4e923505894a7e001c1094, 0x2ce7a95c3a28f73d3d3f3b7de31b3861e840fdb85d1b0bac818007ac76ced800741a3a9f800d4b37398d140007d7aa4dc0000c354e404e7026c1dc3ceece6048000609cd92603d53900ea5eb19221f2cf2db1f372ef5be, 0xe4b608003d8d375d40040906032400d5e69d65d17656abc00043d98bd0b8180b27b94c75a0dd7abc000180c906363139c09b30b8180dbe812000180c906363139c09b2e40f505c0bbcc5a04800b2f95b3dea51920c6c65eb, 0x379659c693c3690f3b009d5787baae4defa1f404800cb01f43e800ec587b0f000c76e9b216665af8935aed8cf99a73999e72fb21c2ed2e0923ebd61e0013b004809001a4d9c34eaea9568e189a7fedf6ac73b0586c00426, 0x2bfe5c62e6a7ef382b4ef55712f114a2053f403e5e77001a994fa9f001d03afa9f53e0039829f53e00353229452003a075f4528a400755dcb2a335000e8831462800ded19232000abc00604e94193d3da7597cadcb590ea5, 0xa413af5f6df000ea17caf9001b5b6a4fdd9a003a9694715cc47ee77dad934d46b1eaa62772c81d62001687c11cc25db8bf7aab5a77bab89084dd14ac0a5bac4006a626e4dc0075f26e4dc007c11cce285c0976e33d63203c, 0xa1713e27001c5713e27001cee4ff2f00030bd8e191d5d3d0ff1a153bd1dc714fa1c50003b88941637aac39c12897371400029759442de8002d074f312f7b561c377016366edfe34982252c394520cadedf001f58afaf9, 0x65f7034635bba1775a9d5e00000604e941920c043f4fabc026f5598bd0c05b889764f70b425c6b7bcb6c7d97f636bf58bdcd25b7c8aed6e5ff5bc2009001a53d88c2c33b7dee714fac57fc22f9e5faec2dd2bc4e64a616df, 0x3ed4c49ddd7c660f9c0007e460cc18007e5c549d93b000f71f6b02139cd00034ebd5ac5ee5e8fac57fc272f0b65f4be25aef8cbfbab02eec2c86e440e28001d40dc1b8001eb97d2fa001ee115dadcbfeb784d6200043de8, 0x1920c043c09003a5004d8469d7aac6321b1f7a3496b1b06c91b8da0f636bc61619e2887f6ba60e3025ecc15f60de139a125277ce03e183dbebe4ef4eb97e7d95044d276002f0ddd62e60c48be330600043de8b81a313d5d0, 0x3cd0f67c96a07857e16d6ee0460c007322d45a80074a0a2144003820a2144000c9060026c6409b08d3990d8364821ef4371f636beaf001185866d058fbd5a51ee692e2887d3013ba72a60ad9356044ec007157e44d49a800, 0xf6386590dafb4025fa79832464ea1ecf99ea3836b52d8cc314c1800ded19a33000c6238070000078c1a138654650b50d43d001d8b75c2d0018733393a274003e0b8a170c91b88c2f638644bbd50a219644abf18b193269a8, 0xf6386590dafb4025ef5694307e5e7aed635079a81cf918a38032bb6306001c50fd69d7a3e08b8648dc4617b1c32c86d7da0bd5a53a79834c82cd279988cd9dc62d2d3060032c0b31660032c2644c8003e0b8a170c91b88c2, 0xb53649b9830000327a780106021e04e94013612c634e648c86f5598bd160ec7b71185ec6d7e19abc4edc50e6f823f4c1a294939df6b1a83cd0f41e15fa40868c4ab801200276cf957eb9a8043d000d3af47c1714c91b88c2, 0xcdd646cc0c864ed3570e2ab3ccc2d85b36890240067bb0cce19ce84b8d95da6d9981200139994bd6dc44bb27c81017375bddad934d4314eefcdeef18190ef4c23983001d2823847001a98c098100090d23d9927600009f7a, 0x81260cea6b74e691c18debdad934d42d090fbdcb5d5e6516f98a271b7b77749edf3c5062b485f08f2ee80f55dcab0252271001a9853edf00196138a71001cde5904cabc0022fcb2964003774b2964002423d007d21c00409, 0x1bb883907000650735deb7cca2f2c059489b8450754410626d000cd61d43a8003067535ba214e6650735982f579396d834e348adeb14bbd6f93732880b2903a08a441061388009d936a5200050a9b937000b305eb96d83, 0xefaf347c800002025a80c90636329166eb52650737be45364af2ca4cf6c191077dead5a68da710000c539a4730675110eb74e380cf766e9b4c598a5c9ba4c759cf5211078b6a86f20ef90bb983001a98bb977001bb9f23e4, 0x2d4018d8cbd7d3cc1da91f3b5b269eeb305ea04f2db1f665832474e3d58722293a83e400569a369c400009003d3c64b5006363044983b3cd22d49947142e1389d4c022b510b46421c9a04de48ccc187cf56893e3eb4a20, 0xdf2003a1f4be34881564daa03b9781508dd6001d7c42ad34200074ca11404006f517a0fdd94da001d0ef5ed6c9a6a0f72d0b305ea04a71e5b60ec7d9948fbe4c1cbb2beb9a932313332fa33000dbbbde43983000024448c9, 0x7a00fe7e7028983cec35be62cc52e9754001d105ff5300000404b501920c6c6522cdc9c7a7f3edf32ef6eef77a12101ff38000324008096a00c6c66f9d4a90df84100ea167abef9001d0ec1d8fb32b98afa47a4c8c4cccbe, 0xdf2002d4f5760dce000009112005a80c9063633a7c66a459b93893b715ce3a9f54df3d55e6ea5b07c21fe3b21e7be400522cdc9c49df54eabb95e6ea5b07f085e83e765d500053c9f9b77e1000a459b938b8a977b777bf6a, 0x9795a6087980c3afb6ede59c134526ef90013b268cd1001d0fa5cdaf2d40772f02a11d500073229a53400001e9e025a80c906363044c66277d0fa5b8adf3afb7aed55a1405e8753dcbc09d7f9fb0763ce8074e71015da906, 0x11232418d8cbd7d3c7cc66a459bb75ef9cf70242c433b249ce087c3b3d6a7dff7d29ad21a330823f8066182d812003773d9f86000503d97b2003a78c9002025a85eb0636304493b8cdbac7338adf3df4a6d23ea9d4e7eee5, 0xf9a001ebbd823c478003d6e53ca4003d839dca4005ebb3361b96ea5672ce198e84cb233b7cb46e9b6eee9700c2f8051bbbb1f0d5aad3be11dc880028546e8dc00585e53be4006568cd198003d8e4519800001012d409df5e, 0xf6108a110018272431f63b857ee000b652a9864aa000d23e7601fa2001a3330b7bf3800693ea574be6800002025a80c90636304483081319ba7d9eb52d2184722e53f3791000b3cf733dafd285804ca11e51ec0a9c92a, 0x423f7322417024d6ae5df8bf2d0db2686a69572df25b672ce29dcdebb019212012001cee9dd3b00000404b501920c6c6089061026335ebe9f3bb91273650dc794e7bb7c7518b314bf5913e6fd1b652a986617fb93a508f22, 0x1144ab21b022d85fdf1874000fc8b616c001616ac55800000404b50e45796c90c90636304483081319af5f4f9dd85c09348f9cde6fdb146b9f72ef644bf0d45ad5a10240030be7be52d401858ce9f3bad934c6185e6fdce9, 0xc02c30bcb5af8d72ed4b4312fa489860fbdd4e70925b6074efee8006a16498a5de6919eef2b4651fc81ae5c20e96858635ab977e317e432617630906447e9f6935580c3f380053b416190320007b8a0983351ab14e6fc074, 0x7c4fc8a3947000025a40016a1c8af2d921920c6c6089061026335ebe9f3b98a5deb7cce59c3319bdf3b00fddb42a0983351b96d0db3e0fb9984988091b07f7a9c865ab01d04ad34ab90912d8740009893ad5afbc001a8030, 0xbcbc61ee74f9dcc303292ab42a09837ce604989181989a97ba67bfaba225e956b2fa050b6f171f9c001d04cf99e003a2cab4608c00000911232400b50063633a7ceef9cd460bdddc87900a3fce0017e6e8e4364e51fe7000, 0x1120c2048c9b18d203a7d1f9df77ef874001f7f49282b53f7c00030a73f798374db536f593fdf001615c4fde000989181799a9686dea8260d236a982bfba000048c9002d4018d8c1120c03a7d169004a04c66e4564b3df29, 0xcf60483a59eb652a9a630c2f3f1b498200eb3a534123e3c6e2c1a849441e2956b2fa0f3c0900074131d42000e809a1340007409a134000b0bd153426800164992657d4ba11fc268844a134ee064d0000008096a1c8af2831, 0x4d14fda609cb64fe99871ec2e9a000087b19a4d93d3fc03919985b29d2c3134000e5ad432c874b8779594074001cb5a803119d966e65bb68772da8b5ab421d0000c9002025a8031b197afa78890610278c466e4564af2f29, 0xcacd41399cd64f602df33062d806e637a63ec6706074000324008096a00c6c65ebe9e04ac85974e795b96ea5cf65e881874d26c9cea2689b84ef81eb7e34ee7d77020bb48a081bf09804800746772ee40058cd26d4139f29, 0x10e9cf2b72dcf65e88187419d9666f5ccb7770da1b19b9775c0ae0c6a29a198da1e36c39b4e017f1ca674a110e800294a907f0003a02905200032c290520002c2339b34d32d95a1662d46e5b436cf762e631d6b783134000, 0x13b3944aa001c8255743c7484205a023c14a3b088a4040039027851e82d3f25bab1568454aa000a153f27e000c598a5d27f00032b72d2f580c67659b86ce66f5cc632cff0660a66240c0001219200404b50063632c8597, 0x6638319c3390e8829a458fb06224185ebe9f732e934367e266e5dd7c26d46d4b284058044bcaa4f1a4af76dc4b759e125ede11c46c13e52ca808004267caf9400097002025a85de0621d044830bd64ec7ce3af832aa02caa, 0x2025a80311120c3a193b1f2840da40b0de2520acaa00000404b50bbc245b18310e8224185ebe9f3b9a9897bf190e550f9f83eb202ed6c9a7c5e99813020004be92bdc2a5e3bc52012a800001012d42ef012b5e32418d8c, 0x6a032418d8c2076bd05348b1e22418339670cc66f60c7f177901363b97745a1b67bb16a6d0b28303807904aafaaa3c3220b1c2251e555898e6040066d803cce638008023847080074e384708000256bf9058fc18d9c3a20a, 0xe53351411474c5f7d8115b404003a7cee002025a8181b7cc583a0121920c6c6103b5e8298a5fac87f3444830fa39eec7d83b7b726e8e4067b6a5833516ae0516f367e53d35416132857b8e7a0112b009008000e804804801, 0xe5b6a59cb382f433b2cdd2491732ddb19c5e055a881200000404b500621d044830024326c674f9dc40ec7daf69082b3d981b7cc598a7d1bf590d00e0364f776d4b51b96d0db3df463b8310113b1f3ce07c80064f6a4183dc, 0xdb6bac7c8006476e27772969f6f98b012112c7d9e33fce984ae42ea4a6d939b2f7bf4cb83c643c899203a67b193385fd71e1f2003e8058adf3877a8c90016cad990b0e8000008c9012d4018d8c0241d0448f9b329cec3656, 0x14c508990a6000f71a7dbe112e8a0cc65ef18dbbcb86eebdd081f034a6baec4f529a99b9fc1030016f89eaf7a22103373f8206001a7d93b0f43794dbe62cc8c090899a83e6e66f2cada973dbf5833197bc2df27bde670f03, 0x9a13400282d6f810c0800b26dcc00d49b44225a7d87a1bca5959037ebf42df316b713b9abb08cdd9ed8a3f8bc1726fd337de5d498eb3dc86bdeeaeb714c5799e5236e3ea09de01be56bed92f22604f400346c818049d800, 0x70375796b3ca9240c9ed897ebf37e806f5efafb6ef032bc606fb3c391a3ddc3775183dd3be5739fbe1cd304d40280b00fd1414bcad7aaa4543e40039b554aa800067adaaa8007155548280045fa96808003a85dc80400383, 0xe9bd078d4867eb66f5979cfa19ed8a103b7bf35dfaeb9f82f47c80069f64ec3d0de52c5800d89de4ba992dcc193d399e33f99a40c0034fb2761e86b23b713b844830e536f98b0127b83e73767b628fe2e4dbdbf4cdd8ee43, 0xb7d61844a8d6459ed8a67fbc16e1b3421b443e7a1a47b1a40eb4ea527b9da917cd09c3fb9f107deeaaa5da8d001ccb572aa00162575521aadb749e800cb0b9481800e30d3edf593b0f43444b23024c5b94db81f29a50fba2, 0xb64c558a5c30d6a36d7adeb98d95addc867b7cd72aee001736f864f5ca001a1b3f594b780034fb7d61b37a8d69a1aee1d98033731910b9628d0d9f812dc768b2d348e5ab294680069f61adf66f51a006cc32251a00002b4f, 0x69b70c35a8db7d619910b962804ad1348698bbb01bbfcb374b06f2d6cad0f27dafbded6d7700067ecf6ec3bf000d3ec30b969ac88095a2690d32d967bb87e0035aee48c89bd4b7f5dc001a7dbeb0c2e5a6b22025689a434c, 0x69a1af37396b0d2a9895c867f731b361ac86cf591d8fb87e02f5b4c65d68838b586a405327df360152cf7628a96001a7dbe113d35004f3f10b7f8bd4b000225a783ac816ae66800112d3c2b012b5768b20348b3d2a80034f, 0x63dc1adc6bf9dd5b6c0000b99cb59100169f6f98a365bc17e721e4471f7219ebbfc2b7cf24e4bcb593f2eec0ada001bab76bb152c0028d69f619a6aeecade765532399b52effb4868d6d1770005dd95adb4ee112a35a7dbe, 0xbc16e19eb18be78bc0067b644bb31c338f4dc3290e280016fda7e0ac1952ec0592a1b6c71436acad79ecf769b00002d05866558a00060a6eb52edfd7f69ec6ed7e56cf76018a5bec70bb19c7a6e19486c0000cad6fef9df0, 0xee9de3bae36eed5c0005c8b9acf6f85f34e58e00020069ee59b2dc8b0cc5844e1ad7dc0d29dc3b9a016b85a2832d21a2b61ef1603bce2f5d76deceedb9dc57a79e435b4be35bc70c5e002dfb3f69f95991628b7d5b58a4ee, 0x28c1502a001d26b15620001a2b1562001e0175706b9b5c00036569ee5844f4d4018be72d709e7bd56fc628ca12a7bc62000d542504a001dca31462001d3444b4fc5ebddcb365b90cfd80638ae15da32efca237ac20419, 0xb44c918fd70e6d6999713bb655c000593b7ec96b8000113869a7b966cb7219fb3d8c47bab83001b57cd72891c5ef1ba0c62001d19e33c6001a713e190ec38bc00365b7e225a78e64f87bab852fd7db7668d624400ab4e570, 0x1832eab33ce80018ad9364ad46e6e38000bb946b4fb7d6180086b64595b370028c4c56b800069f61844b968c57319fdc8624d902b0016799d2b8656e5b96b2eec063bcd9a2da2642b92310006240059e05667e225a7d49, 0xcf76743a32e0e8002c3324b7d9b9fc314de5727a931d0deff36a9077c85df1c000b6f3bab80055dca35a7dbeb0c225913236259ba66da272cd21a2dc8bf95fed833d6378571c61a8c590f22337c937373a683cab94729c62, 0x62b9598a5f4be6d858c31ec18bb80034fb0c1d32b322ae0015775beb713b87cda2690d1610db2afed999b56d1f2001a7d861123e7529031f2002b80055dca35a7d8611318aa4da26483e6c9a473dc40eb4e3872d6249eb25, 0x48c89ad16846916787cfa0810dfd253288e1236f286151a001a472dd08eff2c889702d152457fc157318c60dbe4d887c80069f61adf28dae00143a656e5ac51c78f9649689a4345afebb99edc8c14d958c5ccc1acd83a000, 0x643a5946d0d5dda10645e772dd0ce5701dea637cff6bc9a6a1685eadaca340069664290a046dddb955fb879c72c00146e966421d17633a112d3fd274d485dc20479cdbb55d77000d2cc8796e560e8bb19d08969ec885ce28, 0xe5b9583a2ec674226d101302e0c3b4e8419179038aee7b92c4c89f2ee3b736b0a9810ed6398ec83fc877baee00164ed0b4cb441c5a7889061a3da6deb507dbbb5c15dad934d421a5a1f0f1fc335dc003968745d8ce844b4f, 0xed75e36b1ebc03037e2e9e3d6003a39eb3d6000646a5b4364ec96563227cbb8ed6152995ddc16791de0e5bf0d3d80438cb1af7188003d639672c0058582d058000a082d0580066d4ca9940034f51b436c9b4dbd7685a6592, 0x1b769fae44c9384b09b3c613f56ec4203c7afb6e80e982a71de000e2aa714e0007412bc0700001a03b21e33c8203400657c979657700051bcb72b074112d3e86d93b42d35a6334bd6bb8096a5ed3a10645e48c5c3121f6e, 0x322a0aad48d3202503b4f77fc78d468000e8bb19d08969f95b96a8d3d6c885ce28d09965dfbbcb44d22d934c6f6de000d93c14e0610b2b490d8aff5f26ce7ac006566456e2772eee5ba133d812d4afe26f34d206ef38c7a7, 0xebb0143b28d000d460b88969fd34c8a82ab5234c80ac1281d9e2bfe7f7de4f0f787fc002dbceec357cf21e44491926e6e83ca7945de0006ced3d9166ec06d2044dc8c1ac49240936c57e6f9a8d3dd63717a8d000225a7f4d, 0x182b0631b7fc000f587467564c01005b44d22a4b456455fed859dcdd6aee6325666a36e3d806a2ef00034f3d75259166ec06d16ceb250e8ce9a457fb98cad76089caad9d46b3dc2aef1b3351b9a24dff743e187bac6a04, 0xf8d4a481a31ad28ca108003d6ef210f9d69b66d91005a93689de000b27685a6b4cb316885cc210007ac3a2ec674225a7bbc69b60fced8fb42d319a32eb4404c2b697cdd6d301b467fcda2e664fb14d95b35c8348cf6f9bbc, 0xdf02e7c9212b8fb8ae000ddcfb9f7000140fb9f7000e64570ae00074e570ae000d4c4849080073448490800e40c194128fab14e44a0e1416f2c583cb000281e5bcb001c834289a514a3d0589a0019ed9181269b64ed7b0c, 0x4ce0019181269b64d8374348f63481f064095a60be431c825c664051c8003a20cc1980019181269b64d834de2b9831867c6e86841024f92b80026f323024cf0ae5d82b80019181269b64db3b06e4026b09bcbe8640d08204, 0xb999eda6d931c8f73d3a82796e8a0cf81bddde026e36ee8e1bba8e4000049a6d93504c19fafd0e22f2cfb4f76a305f218a695e25de5800b0bcfe5780028538c4bdeee3499de5800e559e73323419ae85cf26767897176e7d, 0x982330bce92a737b86f74178e3300009769b637e08cc80a3300033c618d6b836ba2613040059db6f3bae3e12ca0d6b41df8c93911e58009bcc8c0934db276de77306842573008e4c18c33e37434086327c95c000c8c0933c, 0xab42c2f90ac793304000a0792f24002854b89700030ccf6c8c09743206632b486f7dc8ca5f720ddb02df70000684f205bee242fb8006a62784f00075f2784f0006a60680d00075f0680d00059d6198104bb53796cf2e65d8, 0x2b967586604b4d37b3ddb79dccf2e65d87ddc63d3979260191faba2833bf3bc3daef34abc400e85e1d5e856d000f5e17c2f00004be87110df3043253b849c81769924733a6516cd9ee6e1b1e0982f9103200051497309d5c, 0x24d36cde289bd9bedee7bbd564d95d490acbb044b4f668572ceda6c08c3066601adb71eea3cb6b4fb9ae55cd0de9e74ba23f53dc660007347e8fd0003d6d3c44874674bb1de3230ac04aa4b4db26caef559bc516f737b34, 0x95ef1d338de9c72bc0058536c6d8007d5983304005c7c250e6ad4244b75b4001924f13de1c8007b97a9d1465833bf3bc636ef2e1bbaf7c2e8fba3dbee001dce1cbee000f5cba174001762ea33c2b8001de3233d76243a33a, 0x112d3fd3bee7ebc4437d6d982392126014efc8257caf000fd78886f417306e3e1295f2bc003f5e221bd05a5bab46493c4f795e003a02774ee003d3e7b646049a6d93b6f3ba608e484969b021b612f2bef70e4000e8ba0f1a, 0x7cc484ac0fe3bf02f5f079eba4840066b0f21e4006a62b0560003a82b0560006ee7ccf98006ee7d4fa8000a07d4fa800743ec301cf09e10001d19d3bc646049a6d9bc50570f5d891996c998cdecdf6f6f55936575242b2ec, 0x80e648ac0007781d19d323024d36cde289bd9bededea3d76de772ec112d3ec48ccb64cc4ae4afb1a40f8886f24371f091581fc781f34072303300041bec3a731d158000c8c0958d69acf2e670682f90f227dc3c2460fcbea, 0x2432437b3198239300f2051e82c72000bd41d1763a28cbbf1f72d09c256000323024d36c9b25b3acbad933ac5137b3ddb79dcbb123903ad3c449eb312b0cf2ec06f2424840058d69abb19d612be3c18ac5ccac27803869c, 0x112d3d92d9db4ccb89ddb21c80003a3bc646049a6d936567aea48565d8ce844b4fbd566f3de28b7b9be6f0cc64b675975b2243e9cac3f5e22393095f18735692dc240e01beec0cc001c466f323024cf2ec0e41c8003d3b23, 0xf8a7b12100033044a480e8ce9de3230258a07215c9bcfe33df2969b64d959eba9215adbcee69f6bed959e842c319a179c8181274e017967a59e1307eb733e8064945768dc644c12190000cc778c8c0934db267aea4856, 0xb9c245b1d5ac34640554f778b067bcf780c80003a33a778c8c096281c8571fc0cc77f9ef94f4d69b64d959eba9215adbcee112d3d2406468c4ef00da660ca08a148d3ec80c4655a47348d00921beb90c53132fa1e05fa864, 0xbcecd1b8dff198000f5b4f0c966686b4db26190001eb0e8ce844b4f778c8c090cc1c96259c66e7f1378ae0643dc40c37958e23d848c3ea7cc5dc32000ba573b83158000333a68e4778c8c0934d0e8ce844b4fc50fe0325d2, 0x65761ec634d4cc9cd9cb01c0569ac872dd40bbb2cc17b8f9119de49baf84d9ebbc000c197a903e867b5024f54cc003a39ed3da001832821c9f588180050a39072000cda998720003d6d3eccb4da1b6483a348a92d17b4db1, 0x919084004ec81706c00397d91c385be69c464fdd5e3bcccb5f1238b70bd47564c9816002c3592024ef2c9da969a81d39b71b09632f433a7ddaa6e02e3b12c41de00069ace9e5bee001b917abcb0019bac3592e9f3b809373, 0xdf2160364e17cf568e01516cb3ce5780084cf9df380084cfc95f2be000f5cb796f001cee4c49800161354e1ab0cceae00127dcbb3a19da3dd257b3c214418bc3676bf87d56108001cdd7ba7c1bf875a42c556f45b777b989, 0x98200200c267e4d55f163e982001ee3e722e5827bc198cbde31b77970ddd475f7494d29800273b09649b8d86024ef190d897dd79f549d46e4bb19d66ee9f7034661a842f7129f4d4b4ffe4c6d52deafb9782c32931d36f26, 0xb1a7bb17caf0016199d58477f72354a48ba424c093bc643625f72ec4a729a53000b09aa5de317c35d3737012e9f29a79cf7400642ad4a6000049ffd84e9bd3e0cefc983de280779debe0fe80589fb384c4cf3001d03b9cc1, 0x13b2674ce00028d4f29e000a14939270007d7a612724e002c333a77e049a6ea977929ae458d3dc922e931712786b17ca600179f00b469e6002c333a778c86c90124e6dc6c25897dd79f54caf77f721245d262e24f0d4a6, 0xd536980974f96c0ae6da2aaa6c3032c4de3c6e0cc4f6284163bdef97e0efb590201e31067b000312f7a87cf6000c86d880569ad2279ad268d85f54f431cdd2ec6fbe24e0b425c7a53aad58651f462662a929ea8f33b72a9d, 0x253de60be72ffe3647061d6f94aa38007ac714e280095f64354bbc64369acf66eb0d6480974f00ad35a44f35a529998a9d7b9d37decf6833197bc636ef2e1bba8ebee8eee57058a14508c4ca6001c6190db1b21679a3617, 0xeebdf049000c0a04be805828e2485306157de352d789dba9e849000c0abd5a225ac01add69092fac24800590e9b702cf346c0b6480974f312f7b561c5df3428b88580d951d7ab444b58035bad2a4751c00590e9baa70d605, 0x900248005690b01b3e16f507efeea90001cd702c976bad2160367a24418bd7ab4492b800e7ad29c751c003bc64361a57d9e6636c59d4a6d19641a36a9b4cbb337592025d3dee74da8e24b7c8a52bceed2d3ff1ad261c3174, 0xcdd6480974fd5329b46092b13085ee74d4a6969ffc982deaf83882b0c3cbcca0adca5c982c6f912400257d90d536199d3bc94da330d5c0b3cd1b02aec6439b80974f6636c4491eea8fd54c4ee538154be1f6792bafb7aed5, 0xa8e00142a234460038aa2344600111df7154889c8a23000fad11df87222a911800b25ef5ab670ee0294c4a3977756bbc88cef0fce0cca60019c1a6ba28432d815c21001c638ced69b7084004afc0aef190da6b216197633a, 0xb8cd37385e76ad51fa18e6e97637df1270962323d1a8ec270c8c76b7cd5a7befa2124002c9092b7a04ac333ab8cd36f3b565a59c2f54afc0aef190da6b20bb33774ff7b086ae4a6fa0163888a6ca9568e1ebedbb89d11cc0, 0xbdf842ebfd00e1c4685278478db2124a60002480934db8aef190cafb0d64ba7d474e767ad333153aa7400012b1ad36dfb17b8b9c190d89e3b731dfb20bad51c00590b089ce57800778c8737586b240499d4afb21698495bd, 0x9e6b4a535899ec1f0ef463833197bc636ef2e1bba8ebee8eee5705814d428c48a6001731dfb20bad3d80029db2404802d9e95ed35a44f3f7ab48495c5e9aef2dfb17ce19bac374f672cc6e65d277f3d99e320490d5a53465, 0x6439ba57d86025d3da6e70b8b6fd8ba9d7b9d3453273b133d83e1de8c706632f78c6dde5c37751d7dd3be3bb95de1c2c50a2bdacaa8c6bd9229800092024d36e2caf53bd35ee3bcb7ec5f380056439bac3592e9f67b02b48, 0xb1754ab680064561aa9718aebeaf5f6dd8c734811d52001c5411823000e82694d2000c8ac3743e973db98f99e3bbd6a3d12aa4003a5043a8e003a04f69ec0032c26a9ec002f393eb8a321a7ca6000c698e5d853a000493bc, 0xb00840391cc001cac39072000e6839072000e0f358a0428c88391cc7f21c800720d1fdbd47c16b00003a028b5160032c28b516003a1e84e5b61ac95995ead34f6dc6ed6cb2a3de83c8b4ab8000644d3405ca6ed37134af52, 0xd55c3b93ec8757b545be3cc77ab734e66c46e156bd7a21d8931138742bc290a800bbf49187d800019832fbf9000c999be59e5b6a37859d6e68510a000429716f3769428001a0b44baf7fdb6600398850001cc6f273000720, 0xd878f800590cad6f3d572dcb37533265bd0997402bf9d40ce7a95860f560078016bafb0996da0c6733331663c66001ec20899800169639d3682266208000016c8656befa0abc792cc6b4b198009d8856fb800645a3dcb93f, 0xb7ac474272d645a3da0b50baf7198d28bb90ce7a958b429e6798de8f8edb04ada87ee7431980042962f96e84ed2d00035c9ba8c4719de6a48cb58c5d74280003d58b6a006c0b633b9f8f98027bc838cc00762a67904003d8, 0xc66001ec20c4180034272d64561ac95995ead34725c6ee2cb011de85a5f594c7b9cc0002deb11645952c92736d57232a00010f715a0b50baf7a1b6691ca8002e2b22d1fdbab83416a18ceeba07bd0db348e33001dbba1dc5, 0xbcd77fd6dd8f3ac6b2a3736dacadb658b64b675a2b2ec03834e667d001682d435164b71ec5b67668cc706e540016f588e84e5ac8b47dc5c67dbf2a660682d42ebdc6634832e4339ea562d0a51cbd1af9b6402b5025524ab7, 0x1771adeb11b25a45a834f68579eeffadbb19518d67d000c8b4272dc6602ee35bd6239f6c3592b32cada6de6bcedb2ec33c67eddeea5efbe4d8df5af4a61d0cfe530001d1cfe1fc000c8b4272dc6602ee35bd622d41a7b42, 0xcfa00298322b0cd02e4b11ed362c05dd8684ddee0588be4d8d8bddc79764d92d9d65d83b069ccc6600191684b7bcb588e3301771a9867d6e4dc5b5168b0d62da85e76dbe7592d9d68acbb00e0d3994c000530645a1396e33, 0xcda94929000e80670ce000e8a670ce00069c1e9d599c27f3cb4d99c001616c758e000c8ac3349d1fdb921f99825c7842fc5d5a001c188510a00191332399c734e800e5ac3d90e84cb373ee7594ed21e980364c7c0313de41, 0x6c6fac4b7433f80927858e001cc0120240014c1915866818cf96f0bcc99672df69b93eb588e8fbbf9f6c9b6d6af73db1beb6a398dfce5d036d0ae6752d3b835ad336bfb85ad1349d5bdbebad8e338948e1c167ea21529000, 0x4c0980066c04c098003eb6456183d59462f96fa1cf6e63e64fe6f5dab3c08a65b001a988a114001eac4b71acb600191530ed3619a05c9f5ac443d633e5b965293500376380b5cf6018f93de414a40003d6a06723c00b5f2, 0xa61da6c3340b93eb588b726e2da92915abaed05bbb0bbd961eec615cfbd4ac5d52bb8faf2db6304dead3c6bedbbc0e9b8b132c8ae23826001007368b11620003d4f6c83c7512826d3a09800749acda7400068acd598000a3, 0x684ddd03e0ec02ded1580004da44ea322b0d4c2d0349ed2d02e4fad6221eb47f6ff61805a5b7b163653073416ef7b2efdd8ea5eaf81f1ad6ea51dc7d6790187bc5a8bfa72f3e89c7f4848003d61622c4003d84242c400322, 0x14c191586681724135a0d22d250922bbb0beda0ec204c0019176962377ef676eb0d3dad0349d23eb43d68fea4ca7cce01d7dbd76a9d1696dec8a7ba7ef8027af8f86694830cbcc836a299239cfbe157d80074ebed29000]
private def sub_c_0_7 : List Nat := [0xed2d02e4fadea40990a3110f5a3cea601696deeca600c1cd06f65df425dbfd58b1e07c6b5ba94771f59e4061ef16a2fe9cbcfa271fd212000c8ac307aed3a3c734f6edde675f6f5daa73c8a7baf1f0cd5c4bc443df7c9a12, 0x424003a071ce38003b162ee380036186239efdf72000c09815836c3000c8ac368fedfead7deaed75c6af4ebf001afb81eddd1fc86f53f402d7b35d000771f58316ae001adcc0e055f6001a4b4be388ac00322b0d4c2d0349, 0x1e9694cc50d330001f550ca180019e27eeaf1de3d52ae5f93e3c74dc385be69cccb5f123a3c46e1cde39f6e2a1b17286000c8a98769b0cd02e4fadea40990a07ad1f6810922bd7e39bb7799dabeebc7ee4e3865114ab8, 0x429799a0b50baf65005bc8643de0509cb7e02840058514228400530645da6c3026425330ea340b93eb7a92140f5a3e7b76ef33afb6a9cff75e3e19e2e611799a0b50baf6519b80b48609206cbca658b80007ae392f510e2e, 0x4cc8a98769b0cd02e4fad0f4853a921299875317575f57afb81eb7142db5845d79e8e380593296fc89a87b6bd8ecb8b826000c8beb01bd75c88004ab71ce380062e6454c3b4d86681727d6f52d1feaf81a94d7d5d7b7826, 0xb10d3402de6b44db5a2db1662def06a1400009991530ed2d02e4b11f5ace6ec3426ecddee0588be575d8bb63bb9f5050e5465684800490c4b6c450800a60c8ac3340b92c44135d8684dd9bbdc0b117caebb63c67f5013000, 0xa754e8000266454c3b4dbc673a3109599b24caeebd876d8bd71759d689834e6331c0227b19a8b51d0a791000e990a614800645a3fb7a0c82d030cc633000e820640c00027e0640c000c19a8ddc207d0d021ed9eb8b800339, 0x3b2764005b79dd05f21e4404cc8a98769b78ce509599b24dd9bbb6ec277bf2409967970346722b43895b15b1668cc5875d7614db300a904188467d728000f8a7d4fa0001a27d4fa000c2945a90a74a4000762a754e800068, 0xb98c8b47b31c1ad89871d9e8639bb728b3db4ebb5a31a648b3d11333b2003a4a2c4580003456c4580018d331c1ac3985322e30830724faee2764cc0818054ec1022c9ae764003a09af35c002854588b0007154588b0003d8, 0x6454c3b4dbc67284accd92e517318b9d965768712b34b62764000266454c3b4dbc673ca2ec31abdf732dbcee82f90f22212b3361da6ec1c27920ecdb1c4ad6791081458393b89d9000c8b47f43edddacf6a2c000c298d339, 0x645666c9026a61da6de16867352cecddfbe4ddd9db6dbb0db10a344b63829989d9000c8b005ff39885000322a61da413212b25666de16867352d0a1d96c7702e634d00addd9e5e6e36cada89ccbaf675b6345c0276400026, 0xa60d357aee6674ce596006baccedb6d3a68885391743c3aa2d161eda6351eb61e4516003b1531a6200191592658ce57ab4d1c877ab8f71ad808feb298451c880024d58f964afe57b515b000322b638299a9ccc034e800212, 0xb25da588f10dcd73989b63b4574595de6428d314580064484ac9026a61da6cc9d96237258d36c517a57886e6626016d13456bd6c5bda90c1b801b69d9000c2986a904188467d290000c89095923b2c46e4b6c614c6acc826, 0xed2ce7506c1e4562190d926d89cf47a14c1b6bb171cc6637f70089cc9839319f711038b8005dfd97c880034dbc76ed8534c428db5a8df2614001915a2c02c40e65cc6eec66f971b614000135303b3cb72c80667284991273, 0x5eb84f24e449dd8b9b1601398a41067434587b6a39e4c94935060009d8503250006447331aaf5d1ef73b7a0c1c9dc44082310b8ce0b19a168939dbc981605da4da0c000fc8bb176001007368b4168003b964ac660017ab22, 0x516832efde66dacad84587d18c8587e96e1368af7b45679731b160d3997f54820c000a43b7a828e0a4000743edc81274290000c89095926d8a2cea026a6076796e5900cce6a5a735ddda5855c0b11a8067417fa9c8af7ec1, 0x80236c6d8006420160be56d1e05ec35926e764f12af5d837f309871af1927b7cb11c9912bdf719dcf7811d95a15b538bcf4f2cc2b170006589352d30a00178eddb5251600191212b24db0135303b3cb72c80667352d39f69, 0xe377cb17000e5ba132b769d1f965775bb00b622e0321fa97618d62e681ca2d04906b377f65e2e001cb74207a643966dd8056e6d62c9e25b9405b65dfc0e35e258d75af73d0e29cb6146735f7031b717b94000a2f17a2f000, 0xb25da747b6c3a8831b9b6ebcc852e628b702d357ab446236235062e64305f609ccc277f724871af1913b78e49633bbb8d7bb2a08def50ada9c5e7a7966148300072dd0995bb4e59c5da8002de36e0d4af35cc686da2ea31a, 0x4e6766a35ca418d9ae972800161ae507a6018f93dcf6c8283000322a61da413212b2476796e5900c9cd9cd4b419726ec5d4622dddb7319be575ec45a2656cf2f3709699684ec80004d4c0ecf2dcb20199cd4b424c8939aee, 0xc1acbb94000645da7d6dbc86801589da268ad7ad8b34c00ccc035c963582b06b3c6129cba19b43b477fa880000b61ae5342457732d8b1368b68b9f800645da7d53284e6766a35cabbe831b35d2e6600191769b7f713d5328, 0xbdf8419134db279c002b45b44c82f935ae3673307095acfdc78d095000c88641d9d1f9c3b77beed78e8939e0a1d01c4a8950015b59134db26017b4de66e3ca399dbcf5ad539ff51b997499e12db62d16d1601638c80e65d3, 0x69f666c6f4369b436c90640e8bb19d08914ca77b487312bdb9889d9bd579fb5b17e0dbf1ab04ebe57c5683206126d0efca6000d37945e76444f9a78c8b7ad5988d8694d0d2f556db98cfd9e5c812b6c70533112a002e633c, 0x9e7d44005e719024ae2f3f0007ada7d9900a332d134da1b6483276912b7818bd6d0007ada7d99b1bd79a6d0d0c96dc3a2ec67422653338191c32f3f693dc922e433fb98c5f0d62f0541b03076bac5d54c4ef7919298001eb, 0x313bde467930019bb1a68d65596972e5d7f329800662b4eb94001eb69f665a6805a1a1903a33a19968a5356de7e29b018c8b13d4572dcc67ec81652ca0007bac6b4d0c8225a7b17e0d86b17893b90cfd9edf35cab9400348, 0x3dde4c39f6beaa627e1c0deb3a79eeaca001bb9eebdd000281eebdd000d3e869ebb32d356566e19179cf7005b56b943a70c6718d2c6f5eb24192dbaec674226c4ca6cb505f2ee614917219fdcc62f8bc1506c0c1daeb1755, 0x1099f0be1001195ee789227bf3bc636ef2e1bc1f751d7f43be50af0faca35c6b000fc8899130016378efa0000cb279b2f66b6c679800e9bbe6857d0f26000f5b4fb32d3402d0db6e1d044d8d5959b86412de1979ecfdab, 0x67f7318b86cab53dcc87d10016ffc1b17b99f380032067f75bc180095fcff54d93642752c3592025d3c0587c9e767bd03dce9a77a31c658d7065f0f782df8dbbcf8d70c0b3ba8eb966eec990c4fa1c9a854f300109a59cb3, 0xb4d732e2bbfba4d459e5ef491f740034f002016a4da264961b9f8a6e9bbe7c98c8670b1fe8465ea3626d7cf3f9c94d97619fa21627e520586bc6517d1000d3d9258658ece06474db259c31a4a65cb96a0be5dcc2922e41a4, 0xd1a1246465a5cb97730a1e000f590f21e000d550f21e000d3c00805a9368992586b259c3e8b2bb7ec5feefdf745197b850afa1f440034f002016a4da264961b38589f9c1f0ef463fbe001a7d86b24caedf801ce09cd9cb38, 0x1e3160cd1246044789a443248001f9124248001f14588b0001f144e89c002dbfd12bc295a780100b526d1324b0d649ee6706576fd8bb57475f76c4fcefbe1f1d14198d6879f0c18ef15471b77970ceefba858ee99bb1a4a6, 0x248003bcb4fb0c00402d49b44298c8c4cce1120cd0ec236eb4cd0000039c1a7f797778dac9005899120767bdea3678cd273334002c3005b3d6bc163453356882c0a65aa66800773334668006a28de668001d57b9de2270ec, 0xeebdf0c478d3340b092000b26f71a7e70833197bc636ef2e1bba8eb966eec991a6189f4283726334001eb988310001a7d86b2564c00805484294c4eb2a93688530c8670647a8e01b136be799d4f9ccbb0c924ef266b7a789, 0x312295ddf79ef1065f869e77c3e9c3775183dd0205007ff210b799af1b2cc7602b264878608008032af7c21e001b577bc4133400000805a9368adbbdc69f9c192592fa25790f73f14c493a68c88331acea751ef167b1b386, 0x594490608ccee3da44ad6db44e8af3b17627ef6fc4b61f423060800b6f9c1a6e8fe51dc6f3de0e82d59e2bbb1ca3e8001eb69f665a6864594491ee005a1b64adb8745d8227370c825a644ea5e7b3ebfed5f4d0e7be4af219, 0x1dce18430000ca99c2e16493bba1d8de19c1a0bdcdc86c4849c4e09c3f96872ce0313800761eba7cc3b40589c000320c16487ac2b7c0a93689650000c8305921eb6442e7e0549b44330000643d6225a7d99b2543402b4d, 0x4971c3ef458000578c4ce05db0812023e47984e18000e8a8f91f00069e2243a33a5d87aedb864182333372ca648016d5da268ad22bfdccd1b139ee5ea7451960cefcef18dbbcb86eebdf0b4c30145c0a408a2001d14510a2, 0xe96c199bfeb5628946ccdc0ab84f5db75d8ce844b4fe9b1610c98914bcd4ea9fefbd5762c00018219192005b44d21a2aca1999b83a5b0666ff99d57fb996ad709ebb6ebb044b4fbd5a36271911450c204458e3428800408, 0x765d07a9d20903d9d4680059433337064182b85921ebb6e1d17633a112d3c02da2b56d21a2b2aaff676d85cc666ff85128d99b8162c743715636271ee1d3ea4ed1a252618825d7414400060864648016d134868ab286666e, 0x43262452f35aa2754ff01f7a1a277e21d9916aeaefbd265160510006ab61549c58000335c4d1a08ca4c0074543a874000cc145660f5d835959b8320c15c2c92db8745d8ce844b4fe86e2b861eef52768d17553126345e83e, 0x715c30f77a93b468baa98931a2f41f3b2e83d4e9048129a330002e1648bb19d74d4a70210c989e6b5440fbd0d13bf2034bc1b033000064182b85921ebb6e1d17633a112d3c662ca1457aec1d98f3b63e66e0551bd3529c08, 0x54aa3400064182c9066056b44d205134cc327aed7b4db06d3ef5ae1b6e1d17633a112e2baf7a951dd54c4ee5928634bc75c17a0f9d6741ea7cf90e8003d6289a6d8369f7ac320c15c2c92db8745d8ce844b22cdd66066743, 0xb44d203a0a200161ed934c0e800044b4f0e8ce9761ebb6f3b8320c1648b845134db0763c66056b44d21a65afb3cb7b0cdcc6b705eef64343a94e04189d642979a9d53fca36aeaa50c2ce19466f91a190003e25f4a9400715, 0x6f16cb0ca42b1ea82ae861f08c19f692a2473a5528007b90236ea49aaf1c295784f42a340072d485965bfc084aa8740008969e0142b030003665cb1eb0001900934db0e491908cc000192c38a269a048608000c8225a7830, 0x54a000321ebb44d203a08969e874c4c0851bb76abaa50024907ce56e5be711365adf39710e80069b63f2b39644ca94001ebb44d203234f43b526ccd8f51bacb9aaa543a002cf087b44a96d7a42b0f6c9a62a5001689a289c, 0x43a001a7e965c2492ccb4d3d60003234f3d7689a407443ba5970d49b321d0000643d7689a4074b3cf71a7a1d54a90a046ddaaf4a96537f4aa928040f98e1e8594784bca8740008969f95bce226df3dc2f571a594002a4d83, 0x8caec96f0006aab19630005bcbe96f0005f5a06cc4aa5f4001a4064112d3edf5c362acbee5daf63d95b96b92dd0be8003480c8225a7b398cd6fae1b15628cbee8dafc07cb4f82de00019044b4f3d761ec634d67319ac367b, 0x43a2883208969ed22cf2de69b526dfe56e5a9097d315f4f6f9c033943a001a6d864e677a70ee5adf1e631ba28cb4297d0006916790e88969f7ac00b4cc32b7accd864e6908ef3359c3b96b78bd8f2b1a87a6049d482850d8, 0x112d3ec327358eb7b96e59d09ba571a485f40032b657cb2b8ee8b0f5c6001a7d99a92b7800064112d3c098050ac05eccd92b0d95b96ac7658bbb4270977f86ae5e446319270821d000d3c3a21db4415ac95866581d000074, 0xcadcb52137fb7c7c18ab14c81d36dfdd13a8d366a6dbb877417bb54d6f7963815f6fe00396e566916783208969eb1d77684c8075171b391f2eff84dcbc34c6322610c92dfc0072dd0996432089dd2b8d242e3000d22cf064, 0xcdde9e749ec41e6efbc4a2ef3c0a2887400145e28c51000f58dd9bb000d54dd9bb000f5907a0f000f58f61ec00019044b4fb7cc56e5b43b98d6c0cb6599b7418a380700001ec7237000005121db44be9a459e3d619044b4f, 0xeebdd25756fa1eb19630004850236eacaaaeb28003396703e47c800198016d1074b6e2883234f5f4492df2c75c63e59ca1d0016d6dc32162b652dfb4d248002770a20e87ad0eda26916797d37f24952552daf65eb99c02c7, 0xef106486c630f81eee3b1838f759b5380def147a0a604b8eed0586d0da001c106d0da0029048b7ff144007189a535d053800019b03d87b000d36b7c798c6e8a32d0a6fe002c95a27b9c69276b7ee11c3c67a121bde31b386, 0x3e170fa6e599a9741c9354e117957b95fd6f1c0920001981d03234f00a1b6c35be2481b40021d1981d002da26916b2cf5b7144191a6dbf61f695215ba3d6225a78f95c6b54c8a26b256556533558cdfcd1f74eea2efbb636, 0x662db987e0cb42d690e8000da00466074b6fcb6dd0a23d6191a7856f4e40ad15cb690d0d8c12438f967422e3e176ed9cb3db99829ad924000b559c1c70003302b5a26916783a5a5b6e28836b4f20490b96dba3d619044dbe, 0x1982883a5b7485cb6dd1eb0c82259cb384e65e9cb3bfcb3c26e8d9ee9ad1b7cafa49b6eee5a48c2fe7388da2686c621b373962876e65d8284055cc358dda70d7e55a243ddd00d2302a001a9370d41731a836868761ac95f2, 0xb77ba77130f6a8cfdb55cb6318304e35b0737e6fa68551482d30274ee15683483900172eae686387b5854a604bf001e2c164171e67e1a3073dd2817755abdda758d9072001d40d91b2001d3af05aa001a7924b0d64836801, 0xb0c055719c7322b1d6532cb44d219ad9e072cbc6cb18b96c3eef3669ded53cd1a4bba0540060ac18da86c80069e224660a23d61d2dbdba484492c958602ab8d639c7594cb0641d4b44cd436deb6916b16359e002d30c8864, 0x99cc601c9b824775be3b3f6d5a1427e150da1d051039001873339381440022fd540e80022f86d0da003774ba0da003a504f09e00142a3d07200353021042003af821042001c18210420003234f1982883a1ebb6e1b492592, 0x52228800246e5b9672d321cac4098ae5cb7d80d63b070e8001a46160c967843f2dcb2057a19cad2cc85a7d92b0c3217d273e18751c621aaac085520396f6cd599f01c0073d844e80da0010d34f4e764b0b743394398320d9, 0xcb3d0ce5696643959235295cce3380e760e800032348b3c21f96e5902bd0ce569664395844b4f0da9183a5cb630c7b060a2c80c9c921f00da00163b07248001bd8a285ac37005fd19828800306a09d0e74204198000fae58, 0xb442902b592b0c3219c2c7659e903a6e3cbcfe6ef1240da000d2364248003315e40e800396e5902bd0ce569664219044b4f6916784386d68acbc4e37851d8643a0c85f475380fa4dea73f8f5e431b3a3cf8617ec1b40072d, 0x3cde7df803900117ea529100028d5423d0007f8e7f26b59c79524cb3d6003a19cad2cc87a58a46596ef80b0f46fbd67dd6b090690007440901200066b0901200072dcacd3d9c603b0c7c09c000643cb40a88969f9672d06d, 0xdbeb1ec35be3e09198a1840720027618430800396e560c8225a7839b0c7c1c90390001b4326e902bd0ce56966439587338a112d3f86521435e9aab592190084ea1a4b44d22cf1063d7c051eb35073339a2b783737af0ca91, 0xb25daee8e82ed8923d121d309e9126f6d0720000981705c4d14f9840000e796e845c6d3c36938672efc323481f2006ddf09b96d0d8c5ccc14d6c7c800e5b95ac35beb86c51c79380001b40af43395a5b96e56112d3c9c039, 0x1820e5a7adeb336880286d0003041c86469e0499234db0d6fd8b815fbace053015000049a68c107205432089f9d627d0015001cb72b0151cdd0c3208969ec84e506d073a11719ee270ce5df8f9b4404c52056b3c006ddf09, 0xda15ad1348a92a96d7b2f149731addde62ad940cdd002a0003206d1820e40a856b45525a7b48b5ea95978a4b98d6eef31514cce301819032003375d1628298000150da15ad10c1072d22d7b78a92005a1b3fc1a29000015, 0x148002761ef148002d85b36f01b4000150c8d3db3365ba00e6c359967195b96e84ed20e4000646ccd96e801569ec8853598c060e40001569e0659166eb3180c0c80002ad3ec359967195b96e84ed20640006469e3041c815, 0xb9163ec1cee99ac576f33f636cf6c3dccc2b7d3785abb45ec9a434c0dacbeffeec7fc251639241280003e08969e293a6a825ef237818945d6f0c608940019947b0c10001f044b4fe86398f77314f62910208c05b06252220, 0x69f6672b769033cb74258658e492ee8c8bc96481cdeb0c822587b57b0f685a63606b58605232cb98d0d9fdd61ec00064656d1f61ad16018c5c33b74dced7a78f37c51480001c81969f7ac0a864644c8d89656cdd6dacc5d0, 0x8c5863a19b4618630a4894000065a7deb02a1904483912964ac3599cadcb7b4e84190b1ef2124dc79687b5bfb97741a1ebdb9974d963181f2d9d84b4cb45805998a48c5863a19b4618630a4839000d9d8c5a11f20000a894, 0x644322f2592b7f72da1874658d4ae607400195ae8311b7f72da1f2d6443203a3f9cbd96af25921283e6e9b1ad7a061881cc667689ad8d9ce8851b68740016fee5b43ba1959910c8bd6d32d1601062c4199ebdba6d9d848a4, 0xbd6224c8f4d4f118ead6fc1143d9f096c1ec001f43e9e1a3d8003516cf72c5200069e0e6ef5be0337ac0a86411395991769b24322f207461ed8da8d87b42d31ad094b98cb3009cc66785852074000191a1b3fbac25000656, 0x113bc03e5a2690cbd9abfe149816ffb4cb7e3d8f763ae3bd87a088a292690760f6001d18d81a4001d18a494900027de01490001900ab4f0e966591ef0b44c8acc4cd6900e6ef58fb7ccd6c1b2f7fc292ffb4cb7f6ad9507c, 0xb617fd99b677fc064000f602ad3c3a5996456601cdbe58f77844b637d66c3a6a78acf56b6e827ac609c0034f073779b18f602a1d2ccb22b316f9638893dd8ea877613600000ab4f0e966591323b31336c1d8f07377adf064, 0x7d775ae9839613d0f1d1b42ba1d0003097d69e3ead370720000cb4d02a193375c5645da41380002ad3c0ce6e645da6cce84e5a0640034f07377adf01902a1903a599b1ec8991d9899a3d813dbfb96252e658ab44d21adb4c, 0xe198eac6f6ba5fd84c4a6e1150407b00069e09f01864032d36c3805190057b4dabf076fd8bb3dbe82244a656b0d67d99db1a90fad7fb510e76d963d92e9aff53c7703f5568af08a11d4ae052be23c3d80024867b7d04a000, 0x58ed378658da63c4d16f635103d80034f04f80c3201969b61c028c802bda6d5f83b7ec5f2b58658f64a5307467a3dafa1240e80003201969b6fdf5b4f04f80ec3805190057b4dabf06c5c39e56b6cbfec32c71122507b1ee, 0x1907503a417c88066c359f6676c5a2e030c8d36c3805b57e0fe75bf62e1cf1a2ffcc4b1c44dd6b90922fa661cbb96ae3b091ec647a6fd5ee06beb895e312294921e3c134ba31adbd3d381df2f11654ecae800e8a8e092000, 0x69e191a6dbfb0ec56df027b56ca844f433ddc32c6a04e270143b15d000d3c13e030c8065a6dbfb0e0140a889b0c323b4dab0e6c5fe77830e85744a5cdf401f0c8f4dee118c52c19777de3bc874000057b4e56b6d3b813b4f, 0xef3de20cc630f81dae6dee6a26525b1b0001e204655a78a2b0d80000320140a874647689a2b2299ad22fe34f0c8d36dfd8762b6f813dab654b8444b062baa0a8248d4320aeae95d000064028150e8c8ed1345645335a45fc, 0x2a1d191da2690d16bf82769e191a6dbfb0ec56df2c7c06226e6094be86c3867a0b1b73789bebec74beb12253600000a87464595adb4ee6473343201969b6fc02da268ad22fe6de69f61d8adbe04f6ad95603112647a69b0, 0x690d14c8dfc8c60af6b6fcaba8669578b79a3d8000270c8065a6dbfb0e0140a88969f80c3a322646c5666da2b576f9a434558f5fed83337fc576ffb62b986c2eb5c8612922fa0f63226bcf1a038c72d83b074000cf40c805, 0x3720003201969b61c0a8f62ba2243a591644d3fb8f41777dedd1027b0c64631ac7bd5c68f97aa643f3adbc79e053f0d80000e7a3d7fdab0e257400074bd409c3201969b6fec380502a225a78c812e1d8313235c2c56d15be, 0x3e5dc5d1741e3518dddc79e053f0d8000ef6b8464591d1fdc5ddf412ba0038c074bd409c3201969b61c02815112d3c7b1d4b2379caeb223e5dc6c958643ee8ba0b08323349dd9feef66c23819415a6e47b000dadc6556449, 0xee2322383a2e82750ca0ad76a7bc0001900b689a28f60e809c3234db0e05444b4fcad6dac8d9d190a0a82007bdc864c48a543ee8ba0c423d6001a788902a1900cb4db0e09c3a15dbd4c8c39b21b0c322dbb3858e646c8fce, 0xef23d80002769e1900cb4db7f61c3a08902a574d81ebbce3218adbe322b1c02da268ac8ad8333cad67403b48c2c3daf521f745d078d4214c118e07194ab01ecf78001ec09c0c815112d3cf5b223df649841eb000015911f2, 0xedddae561a8f8746d68433c7e01c00743bd56fec3b2262b95ac8db0b7d67403b33e19c4c3b69e2ba6510242300e00202d283cc5740007404e1900cb4db0e05444b4f1ec574d81ebbce320039efbdc653494b6c0b067c4778, 0xc5e2340c800bd179db9815000d3c4486402a065a6d8704e1d07b58d00ec8c39d86190ce163f0cb23f3b89f6eec7dae561a84e3f0d6843397601c000191ed6343a02769a0140a864112d3ed134868b85803d86190b1ec8e8f, 0x2b2f1a7af53ece3d83a0008be3d87b000ddd2947b000b81d0c36093123f0ee6f673b52543a0003dd61ac90e600ecb1b9e82b11702c9b216b0c5edbe1a032880139c0ec2190150190013b26c06400039bb5fa2ad209c00423, 0x171f0c7b073ea7230b1c64def114778ef001d8677cf0ecff0c39d892c61f1fd9b00013b0b1963001d1ce20da00001ec90c802a066ca321b6e7b813ee53a95e47341bb0dc3163b38715703465bfc347003a7614f8d96978da, 0xbc001909ee00e1cec4f1db81a303661ac5e1d000007b243200a819b2964d90db73dc752c370c670399c5027836626bcee50e802edfb171b46c077f679e13d67785f1ba17832417348a5ba9d450bc00003d94b0d64baf38a, 0x1cc01c64338e187500a9ee0336502f50d61161d90db70e809e0d989af3b967a8efece1780005ea1b61c03d921900540cd943dd6199c220efa1d3b5fc3eaa1d000007b243200a819b287bac3338b261791077d0e9dafe1f55, 0x67362477f1d44006400007b287b813f69e9f3b849579dca6247341b7156246d7671de3dbcb7531de0007375eb0dd3e0d8273135e4b18dadbbbde460da0012fe7ad6c1b4000ea643c8186b6f5a6124002868920e8002c3592, 0xb0cc06c9743cdda12dedc6e5acb2ccd94bd07b57aa2c6e2b4bdf589b4d3d43e2660bc740fb3fbc0a2306d29f1180035305e0bc001cd11d0bc0000385e033a12e2dc6e5a02c0c8000bd9bac3007033da6ca3bc6421d2dfe8c, 0xb90c6bea6a5643a87765f1c1edeed0e0e6e0d66fe5d01389c921a8e7323d80008c1917a2c9586659701ac207b23c3163b01e87d2ecc9ed5ea8b24a830b1369b7ae8c3b4d4ae8417127d84c80da9f63680072be886b86d000, 0xd281c563d787b9dbe58d7b7bc72fbc11dc6d83dc3775ee8149329084b43d800416a1e1482900070614829000b10c8f735c06c574129a5a4cb43e0b05323a001aa8530a6003360530a6002cf656647eaade769e5b7372d6e3, 0x6423dabc5de061894e65fd060002c459e647b9b5072dcad703d55c8b9b6f32d769cb9b8feb8f6b25779ac0f6001622cf323dcd95bd55c8b79da796ea0b9b96b71fd7cb8c6bea6a56437019f0f6b40dcfd9358b27686f25ca, 0xea6350006311a8350001440b1f0c6d00000e06418586b2595bb488c674cb19cd94b18c844600000e06418656ed27bac358864290f52812779daca62f558fd564a963118002c3592118322f459140ecb1b9d88b80d606d6a0, 0xed4f43b5ed5ad32ee672db3f53c0778007142e2bcf3e8c9d4ca6000d4c3bc77800ebeabc77800cdc42c6459f1b4000465866736243e6f200f64996594c3a066ccaf50607b9c50ef441df538f6a7a1b546d556ad8350f23b2, 0xb32bd6db8303dc39baf0d4cdcb1c77827836624b1c8c97fbdc6a00000f64ac332cb282319cef201606418599b123525366e190b971a65acbb985245d062f67d99b8a1b5678832c70f96de77092c3abd4f70e6441df47794c, 0x20c0027610620c001cbf0edcd6f354bd92965eca04a95984180008cb6e01c0c8303dd61ac932cb28353b4873cdddac64755dcb67fe1b33eb36c5ee8ef0a23500045f1de3bc006ee9523bc00007b2561996594c3ace40c88c, 0xba2c80e0248bb17419ea73bdf67ad30916a4cc5a37614cd6c5ab344c005300033858e58e4a94b00001c6a588119666db8190607bac37690e79bbb58c8670b1faaee5b3ecced890620c0035310620c0022f90620c003a5106, 0x29809fbea20b81dac36106119666c35920e8ef3465cb5a974590248bb17419ea73bdf67ad37ac6a4cc5a33d34cd6c48c344ec3801ab118000418038d4b816200c88cb32bd6db8303dd61ac975531252c3a3bcd1972d6a61a, 0x4e002c9e8064b6741380071401ec95860320c0f708cb6f666772f51a962083092299dac13d69441df48c33858fc32c4e4a92a5efa9ed535cf40a2021aac0640014be01164d7000b18caec9bcb2f6000038d4b10064181ee, 0x6413e6e00f622e0316647d3d23b241cce29388d4441bac32754bb445cd675320c4600045f20c418006ee960418000a353435000589b18fb846000b656bda203000001ec45c062d6f991812648ce0e6a56b1363013bee, 0x234460007472344680073223446800007b10066e0316b7ce2879827cdd9ed91f4f48ec905c11835db94d8220e7c533a9c5d230001c5754a7bd4cd80007142e003cbc4405322ef539fa60f8144135c0035f6d5a40f438414c, 0x1ccb530d5f1c187cdadc05949804169b000039bb08640546b80001900f62191b240257018b5be1180c17a8279bd71b37056e9e91dc53ee231df7aa7533c99292695fb4d6749db4413c7714739dbe2e64379775a81b0f0bea, 0x5d992a4af53d7dbd67e6e5e05420d800000f702c401962c6badf3230add3d23b24715d53a99e4c946c1269b000001ec4019b80c58731b06c705cf99ac948711589b000117ea69c400001ec401904f37ae33230ad7018b012, 0x360883bea713b86822ef53e7c78781468335b76423d007e460006a63c2784004819fb5e8f080071401f5f6d539eb41e84f5ea6164d01a00013b0d01a0001256906be3b80000c827cdd9ec03d88b80c5adf323e9e91dc51b0, 0x7cdd9e4aebedebb56429a000001ec401904f37ae366e647d3e775c062c0488c6a05dd05ef8e43c88c659de49bb184d9e91800006403d886460497a827cdd9eee35c062d6fba7cee0ac91d9238a170248183461183cd98918, 0x22e6b2522b13886c0f59ef2724e4006a62724e40075f2724e40045faa07bc0045f3d67ac006ee96a7ac0074a5926c000220efbe143662fec2f988d11a00001ec4019b80c5adf32423161d76027b8cd8c48facc35d848b9ac, 0x5c16f88d00003201c13dc62307b88c00000f6200c8279bcc8fa7ceeb80c5809247648460d041723590c8c000b0f6fac9b2b1cd05ef891a35c4e4f99acbb1291ba2b1c28710f59b03de468006675687ac005f182e398d71f3, 0xd4c59cb3800ec52691c0001ccff26882145a003a025e4060018cb3bc2b84d9e9ee00175708b1d3d60000c91823401f15056b28c909cdbe5c19bf2b522de46800033a6736309c800e8601cf762a0ad651920123db61ecdb3a, 0x20ec7796977c708b5f21e209ecdeea84f00117d16a2d001bba56a2d0000648c3236484e6df316e9f3b80924734046baf58cde4cdf2b72dd4b92d8a381bf590f226493d6c64f7615f0acf501a2045bafb6a96347059cb3800, 0x5c17298eb3e63fd0cf6af5060d059960f660af2ebdf266f73db1e3a7d73c044000cad66f1003021613c0000703246027d9440fa5c68e56de0064001a00324608d32364891c09139b7c59e91752cdc2218a6bedebb56e4b8f, 0x67dd3e775e8de4222c3d9366e59d99177c1e220005cfb94cf9a3b30e40842ea2bc230d46d337112ff069417700173ecf5afb64c9dad5bdba8461a99670017e2f9643c88d9f24e7523000003836b28c91a762ade404827939, 0x6a7720d000069dcb74200706d651925e8c545decf5b264ecdac617700001da7036b298a99201209eb809ce5ce5ba132d5cf621786e533ee9f7a19958cb91f49a9da92ee00003836b28d3b1532427204827ae0b94c7d8ee15, 0x54750d16800111ec5b8b474201f19bd14b1975ad8b2065f83d16800e9f626e7b21b196a7eca10000d3803836c55652f4324025d3c9ce5c09eb82e531f67cc744472dd0996ae7b10bc25df079a0b3d6a7e57d9b1822000327, 0x69c01ee422dbc3b8db2dca6d88e2ca21066f630ad317420002e40550fdcb72d5d3294c62f9a38001720447b1655ef9b8ad268ed387374300ed5bd935c6d985d16d94b381543f36ed2c72b07f5781e2790d6f5e3df17ab79f]
private def sub_c_0_8 : List Nat := [0x6e284337684b7bcb6db80b0ab626d8da6b8a8e2ca07c812998f6cf5c0a742bc9f67e0fef88a10001a503d5c5470000447b169c01d9521067decae522dbc2d9aca365ba002d9bb10b9a840007b26b178516800111ec595371, 0x522a94006f6522a4400747e14a440058bb4cc992f000032223d8b4ebd439ba1807420056f4591d280bc2a87e658c874b1ca47b2b0d46d648dda96879ff7746d08000e61ad923000deda651e800032223d8b4769dd0c03ad2, 0x470d3481f433da8127aab1001ef9b8ad2ebdcb752a43375a1219fbaf7e5b8dd000550dc7a1b734bd6a796e96395a1207e7655e00337656670c9ec5d86b21a35a72a8000d3803b01111d0c0ade805edcd2f5a9f66c874b1ca, 0x3ae00337656c55a36c8d8b65484000019111ec5a75ea7143f403a10603d4952ad26e3ef9542afb2804ba79ba01769ac5ab4eae868c4f00eac4dc16a9f3e3420dd000ebd0cc2c7badabaacc4fc4f7eac4b5e05568001835c5, 0xe37ddf9edb04273c8dcbf53ead0005b1de0d1157800421a3fb7301ea5eab559d9d096f76a9d7b95cb7dd0726adcead8c330ca752f432639e0bf782af9cc75c00322b3b6a152b085a4d12f3aaf000c216921454a003959d7, 0x1720eb0be0f45ad299b5d061eaf03f76f12da3f8d26537d0583d87b001614df1be001d0da75ead419585c83a61e7f03f4909e1a3fb76d6da9bf0f32d0f8be643dabc0000eaffe00f628b5168003a9a3fb77433dad12fed78, 0x58c002f0341be6af00000769c84188fb2b90cf95a00000e065a708868fec4dd1d74207300ade8d280bd96373d0485157f2dd08ad2f2326b76d4af0b11b90cf98d5d50f6da116800b90cfae534ebc2c0396e84bd5a5350656, 0xf9e678f0720cb3e4e81cfc04b300034e00fcb7422b4bc3b8d89b10cb5735650006e2b4803b4e421a3fb708802ecb16372db6362c3e799dabc78e7fba0e50cc32ce6592001a7007d08ad2f0ee36b196ae533e6d97215e14a, 0x3073b56827181b63d5ff00a00b1516800e873d5f81d039f80916800b077519d9d70000644434e00ed1fd89ba4207330b9d745ab49b8ac9b28b2805db1598caadedc56237218e31abaf83d97d83ba8cecdd000e876c6c5b2f, 0x45ab156487cb17cb5652c6b288b40068fedde676afbaf1f0cce94bd26e0b7dc2c9000766dedca6acb1400007032d390868fedcdc569088bd439ba1b3a65987595594b7b7151c2ca6236dee431abae75c3e22d9586a36b1ed, 0x599cb7422c90421d9fb9d20bdeef1678f59200348e8fedc39bcced5dc874bdd2c9f1e8a55c2c9001a3fb70e6e8762ed407cf33b54e87ba7efe3c16ab85980000cb4e00e84116b01f54b1516800f7cb480381969c840445ea, 0x5c6fdc16ab8435e3de62f0001d54c4bcc5c60003b2dedebb54e93f7eaa62772c805bc0003b0215abd54c4ee5c585ba400bde4322fbecac88ab78003f7328178f8a9fc59317c7ad5000b272b66ed1b62d64800bd439bb768f, 0x57086bc7bcc5f4000dd019110d3af50e6e86fc2561a8daddab89d1b5aba506106205b402ffab832881281e0234cbe8005eacad9badb59cb316a039ade5e0be9f87555c65bb3562c096bc000743dac7b789afa00039b6a9d2, 0x5e1dbb47e915aba12dedc5471cb5888c2b51722e8619bfebe9b82046cec69a8ab160d3d6ea014351b58f343d45a002eb31abaf83999afa0018759d019110d3af52c75f40843b3f75aa7496a800032220732fadaa749fb82d, 0xf4d399c2c73f18e5cb93fe1dc9dd58b7c798ef34e3dccdb6311ad772b891d1b87378e7d2ba6ad7895c00591bce850612c90016474272d0176a2e2b70184851588003740644434ebd4e287ef4300e8b6d02c9674ce70eb35, 0x61fa5bd6de11222638d10c1c59cd6bb95d4758149279dcf0744c0005f9da04c520d6e2600076813148c310980018ef5e66637b9cd2cafc000ccd2bb4a6a0b5588ee6bc2cd589b52b44b54005bcba0d1da8dffc01a456a800, 0x676262e9dc8cb4c472bdf0b50b544c000b2495f2e5a0666d297d341676d404c5c7be37c32d311caf742d4366b80cd59360fb44c704c000b2495ef55a0666b1da52fa6a1a516ada8c09a819ae0f63968903b6fbff68700347, 0x69d9732d7aa00e9e6c3dbf61ed66e6de16229e4007aab40d3803bc2184262eadca1e0b51b360dbc2c6b7660e4f2002d0592694be99db504af9704c31aba77232d311dcd95ef0b35b50c4d935a2130002c9257cb9681a52fa, 0x67d72980307f70fccb5cac351b599fc7b45a0028bb3f67e003a443867e003a191b3e87c678307001a3fb77433db7ddf9edb04273c8dcbf53eb54005e4bf8d116480000ed3af402fb22ac564b70bc89e596ab1000dc2d472d, 0x110e287e8e6171d0f4a0ea3db3d63279718b9a9fbd695708a54fcbca1051381700904b54001ba032221a75ea7143f403a2d3a97a2c882fedda3d58815658dcf41694428d2957f2dd09ea96487164d5e16adbb6a578588dc8, 0xf2ec1b355937eec86b480b57171514b278476278d68dceedfc001ba45b6780381969c0eaf47c112edc6ca74f1117aa561a8dadcf9839374527c5a40001ccfdd5c56960e000dd22db3c01c0cb4e0757a3e08976e3653a7812, 0xad30413249482743028e162464ea62051001f044bb71e9f9a94fbf7f2d42352f02e0002e545c5b0e51193d219fd624afb800018c579af30006e916d9e7140647e83a00ed3af47c117119062ad512edc6ca74f1117a8734f5, 0xb540c8883748b6cf00769c0eaf4371b41653a7ceef8225dc50fdebc2e2320c56febcc28a2915ac1f21f553139a808f977012511899898814400123275311c0000b3cdc6d07c112fd3c7375e701e5c9bb07eaa62772ad6, 0x18a6e800743315d560871a5bcf30dd000b116dfa7e561eda44b8000032d3af538a1fbd785c0071106e916d9e075652f474f6e225fe0da05aad223205118b812d40ade5ba9590a43d08fde08587920c9faae6ae345c246051, 0x32d3803851b8c5bbcbd88bd4e287ef5ee87d54c51bac54c900974f09fb973df579fcc9c62c8c76bc6a561a89026e80001969c01c28dc6b117a9c50fdf625c0dd3b59586a36b73e374000b71371cce2b729ba0e75a6cf2d6, 0xec8b7d89701ed6a025ad5570b5b729ba00086bc7d69799eeb862d500001c28d88032d3b1532448e04bab84fcf68b40001969c01c28dc62dc4dfcbd88bd5d78dd307c54c912381209f9efabcbd64fe3eb4c8c821c68dd000, 0xe8662bb7410919c69c6000e86e0cc576eeaee0c004bd4355a5f9c10dace0c003485aadfdc04bd6fe0002c433f74e0000743eaa62bdd073d4bd5ec5858d1adfc00656d1b62da4000032d3803851b8c5b89bf97b10398dd097, 0x5bc0000cb4e00e146e3076d266e925fbe2dc4dec45ea7143f7af743f62c1cb8755314b7a4607345a0000cb4e00e146e316e26fe5ec45ea1cc6e9b8b2a45ad21bfe930421d9c1858866e31f9cac351b5968271f766e80075e, 0x90167a462c07180011681969c01c28dc637492cb7137f2f623af62a64891c0904f707231e6327ad3d59c600021de3e5eb83001a988710e000065a70070a3718dd24bb11a4f6da2dc5491d6f52145a00003e2a6499ec0904f, 0xd57ec4c57bef7e6e80001969c01c28dc6b1039baf74326e5b8dd7be4968b5c62def62b54b82b8eaa629718730b1231541700008b40cb4e00e146e31ba497ef8b7137f2f6207375ee86e33d8ad52e0ae3aa98a5c7b9439d3e, 0x65a70070a36216f5c67143f40974f3748b5c6396313c01d7baa9586e800392f638b2cf09772c003af371f7defdc90002890cc27b8c001a942c589d1a8b40001969c01c28d885bd71baf743603a4d54327cec16219d9e, 0x7ee0b5e18002e0065a70070a371ac438a1fab78dd3bf2890cecda10b30d23105a0666f0000073bd4e59ccbaaedc68b2b210c596a25404b77e001f98767e1afb6abcc754002566d679ae640074331490edbf0075eeaa56396, 0xa3620b83c0b8cefdecf55f1e39ba1fb1570f0ecf22905aa8b52b273e2a7ed45afb1355a62ae63ac57e731d6001d57c7f4f5a4dc7df4bdeae0b7801f153f421ec800bd58a839bbff1fd55e1ad2f7d2f7dc02d77e000732b8, 0x24c90279cdb94c7d8ea47bd4f67aaf8f170f0dc1c1a7d092e90b27cedf2acf5a9c1ed1fa83066f17f8eb000eabe3cf8a9f990fa00074fe87d2d14aa2f707c54fea5f2d42262f02deb9da8093d786001c50191fad3af5007, 0x25d0e5e8625a4c1c1b32448ef0e561ed3e2eb6c98ad60d811e180097b069690621711926429f4962b690ec364ef0c0021aad2e65d53aa000f03c7f553ac18816cbd3ac000eb0070a3622e0316032d39c50fdb8c5c1e03bf, 0xc0bec533324b0e13f146ef0700e0007440700e00075e715efe410c5754000eb0070a36200cb4e7143f6e3170780effa7dea754f0d1482d5447c54fd0898bc033b1632c60000cb4ebd401c28d88b8c759d538a1fa5c1e03bf, 0xe7c0e0000382e001c0cb4e7143f428d88b8cf01df9d6e8658cc5392170ed6320970ad67bd88380005c00381969ce287e851b11719e03bf3add0cb198a725d3f72cee025701d50adc0990d41c176c6246fcdf8f9ed95a9d9e, 0x7e01cdc900005a1881c7c10bc650dd756eae869c9000e86628c598b001d0f0160540875800038f82178ca01969d7aa561f12c612c996022e0003a24e42c60000cb4e00e146e3588bd4e287e970780effa79630712b0d46d6, 0x3287482f7c12e0758c5b9253e691f802198a86bc7bce0700001c1940bce494ffc13ac62c03b8a0323f428b4eb8c7485c1708ba3b2c47430e75a7a71ba9788134a1a43480001c7c13ac62cb801969c01c28dc63a56203b392, 0xeac46c6ebb5308001f9b92236e48003f332873d4fbf00433150d78f79ce480059100f7a2e3588bc85c00ab733486eb12b44642852d32c9001676feb213996a4dd000bfeb24d200000fec6d40f62e00000cb4e00e146e3038, 0x5e0d964d886e15e2dbde7d28a0c38d913a9719c50fdebc2e3a1984eaa62abcf6edca52fdfbb52d63b251c5ddea52c0001969c0e003de80a20bc1b2c96e179f4a2830e3644ea5c6b10e287eb920e75a42c59e979ec4c229f, 0x252f67705cad390e7acedd9a047811e6760fd862884b3c0bc000e6e8601c0cb4ebd4146c45c6070752f459105e0d964871506dc2f3d78b6e52cf6cac351b58f8d834e2b439f1832d7eee43f0c0320000cb4e0a20e003de8, 0xd5201d83f4fd4ac8521faa82adcef40c859452c0002f00e05eca307c0b8080cea9e8767ad18123d0212771ed7edb7ab4ea5b7f2f405b2b0b1719a405100001c1d371b28c1c1c000033aa6f57cb71401f1512cb2891d6f74f, 0xb287918385c013660c25c6d08b159d72d4716641780005e7500cea900f8080bd9460e14508184b8da12deac5674ce796b11ba16df6f4ee0a200003817b28c1c0cea9420753df60219052fd54ee56990f6f5f9308002db819, 0x8ba160a59a84e20023dad01cdaacc2021487eefc7c2a903c08d4000d5762c3e184001aa40385c0136601c0c8f55a51652b4005786f0317070002cc5c6d08b159d72d4716641c000033f2f548073a9e5c9b85e05e0e00b851, 0xd5201d38e2a25804a7a85c4e2003cb82f2d646c9a019f97aa403b07f7c0e271cc3441df56850334d21138e6eb8da102c61de5a61138800f2e0bc9a11b032c1c1c4c3efbf2cb5a208f6b4271fbed52e285c007190ca87eb48, 0x947eef7a87e001bda29b920000bc8d934033f2f54807f2e9c6ca588b3881c5cb929c730c2c220efafdd6832cb0daacc2752e5ba596307e4e20005c819d5201c2e6f0e5ba1064694f6600747bf7658b19c9000f2e0bc8d819, 0x58eefc0005cd29792ccd7875400003819d529c6f45911736203f23d0b9791b85e7d2964ac332c0fc00003d88033aa538de8b222e50382f2d646c7338a17016219bf7d04dcd96586f743f7b1f520f8e4ac5e960fd0545d21a, 0xbcb591b268067e5ea900e9c6f459140e2e43f307d04dcc0abaa77f619e03c34bc851a52af0fc00352b21487055e180000e06754fcbbd16445cb7302aea9dfe8240f702e364a592d61a96dbb9edfcafbc0000cb2e364a, 0x1ee0588033aa7a1ac902ad48f6c1701239480073760f6400007b8162256019f97aa6f56d62d71ed6838ae86cab865e8592056423736b0d48f6d7882e026c55832fe1cc7e83e4e2eb872a7100145d38a71001d221e271, 0x5a0399c5271b0c3f46fde8f2edfc10fbb435e3e40c2ae0437c004ac00e5ac5c019f97aa6f56d68f6e289a11bb10c1d38d861fb0eae02d06b060ae54376dcf67cbb6c6ff8576d9e04bafa06f8df0018c46f8df001bda303e8, 0x1eca4ac033f2f54deadad1ed680e6714fddb9b2cb0daac7e8210f9eed9fa1af1f05645c2a903a582a0ba0a8003b10540a80008d81900f6206fdb7d4a3d8f40847ec37c0013423601ec4307958067e5ea9bd5b58b5c7b, 0x33f2e566a9bd5b5968007b2852dfb85465962f5587c304002f56d695839bb668f0b0ae25eb2c5a4376c325e02bc9bcfe943c252c00019f9639803db72976502a79f0afdb347a4657017196001b0da502b8007058842b857, 0x268067548070af672c8b4860eca82b8002364d00cea91cc01c2b8df7eeae3b6057001efb415e81be000b591b26806754deadad2b3e5b8a00e37c2b98260e976c30fd3501ceb4858297d5af42d20ae0019632abd097400057, 0xe63e5e4250334c52c0008823446800019d537ab6b4ac00e4d08d96b0ae0eaca5e8f2edc583e2a64891d6f01209ee0c2e48ba47adc2b8002364d00cea900e15f1577ab3d652f41e8108049922def2efd827cbded815c0011b, 0xcd388f64385da52224f044088000c225ed1e1f800743d09cb77800b3db7142b800033f2f54f4300e0bc3f057b8da139691a01652ee2d943dbbc017800d09cb6e35eadad2b0b591b269d0c05b07b8a37cf6d99de170b4a5e8, 0x1622ca32cb0c81ece68f0b1e7e07a4602ba50d400000e06754d9cb282e503fb17ef67b4798200065099044296002562d002fd0fa5ef00167b43f32cc3b6a28928334c1108d0009d81102200027eeaf1dba6c84e5f870b7, 0x1fae486fa0702e0bc7311a297bd4e7cc83fd50f810bab3c211a3bf6b5bc78a5800d57317b194b00086bc7bce23400003d9440e05c0cea9b382e6c402fbd5f2c734acdacb402b91a2966086fb2c3501537bfbb435e3e47054, 0xb282e6c402ff96cb2c32710fc880a5e8f0b08f42e6940021f800588b28cb06fa07b383996807e351aafb1fbb435e3e4707e00015003819d53673be94bd1e1611e85c29a005388000a801c5c38a033aa6ce59417362196586, 0x172002765811720011077d08811000019d5201c1d7c1bd01f80002f033aa47338a17001eca588b3881c5c8170a81fac97b13043f6cf19439e4c9c968f1758b08d4335ac8f4ff694f772ed9d2c7b8a1500005400e06754d9c, 0xf97aa403ced60d240a5963efb10a5e7027192a0b180091058d1016a8852a381163001cc25a1630012b0b194b000e0841883001ec417819d537a9fbe2c329e3c3f1d639e4c82259e1734b76b0b9000399c50b998a7f96b0ba, 0x45a1f80002f0a82e439d69d4b6a003819d53ec6cf03abd01f983a292c604ad78830b9d3dc55921fb682f57cb1cc2e3a19fe189192566d63ceb41db7bb1e51078170091d3f5c616a001ec6cf03a0320482e74f7156487eda0, 0x2744f30b93c0003203a5c52d4002b491a2c60000383a6e37a05c8000a80bc0cea97142e3a1807b25ec6d00fd1721ceb4ea5e9e04acf5afb513b81d07e1077a183a292c65a862e438c8044f3bb61c02cdea93a464163372a8, 0x12b2f56d65a0399c51323fc313ddbb06542eb421e1e5bc02db9a800084039deadad2b06fb8a3a97a00a932188dcdd53b07862eadb9e1e0060800007033aa43f0df0a80bc737430247b40ab71b3c7a04216a68f33918bd5, 0xfc37cb18b9bd5f2e566d62786a1081825a4144990c497b10e19c8e487c02db8510007582885100006754deadad2b03f0b900e37c2a02ff964f039a10304b481c1a845b3badba4391d48e199a800180b6f643bf17e588a2d, 0x33aa43f0df2c7f2c9e1d4bd16440a932188dcdd5443990f0d1077db6fc9b811e12780002882f0a801c0cea90fc37cb18b9f96399690383c8efc0bb73264310d33c388730edbf02441c9aa1d06dba4f00002f0a801c0cea9, 0x1be58c5cfcb1cce282893c304b481c1e477e05db9d862647f8621a67863f6a1db78a1c08288002781441785400e0675487e1be58fe58e6714752f40152647f8621a66e6ea9e1bbfb6f61aa18fde05140c10000a20bc2a007, 0x2c62e42238a1cde887ec42f964f0ea5e802a7f9b9baa98af0ddfef5b6f50f8113c0000bc03819d521f86f851296150b18b9088e28737a21fb10be5ad2070791df8176e67f9e1fbbb6fbd7815432780001785400e0675487e, 0x2780000cea900f8a80932409eb832e72dd087372d5beb9e2235007e000067548071be2e5697570a20002a02f033f2f548e671401c3f0df17258c28844297e887ec42279513810bae9e1100002f00e0675487e1be144a5854, 0x278c758fb27f9583ecf5a9b4c279bd306a50790f402f001626c65215d44f000007033aa7151391116f8440000a81103f019d5201f1501264813d70056bd0b792382f2c64f09eb0164f6fae308805e002c613d27a0039c5a6, 0xdac7844400000e81ecf5a9f62dcc2a000e866280cea9bd5f2c03e2a0ad652f43245bdd3c0904fdca171706cd110793255c683411000019f97aa4038540898a9922475bc1580904fbd0171700510fc0bcca088b8c73525dca, 0x781a3428fc40b014400019f97aa6f513d088e285c74300f7a0f22d2f2f9aac97b1b503f6cf1b118b190a5800959b5b9f13d0000642e044e8662b54deaf9601c27854bd0220f22d2079ec6d04fdb64c3ac926485a4f0004ac, 0xe14439f6e34595b375b6b316450834827a172d462ce1817bcb9372dc79261c8040e05d41a2034d4249e000089d0cc5755033aa6f57cbebc01fa7812dca1709e32127a52d03817b3d698c5fb1506effdfd8b4bc4d0b5dc6, 0xa200017819f97d0c03a072581c42a59eb4dec4421ca643a5ac432cb0cd1c2223d48c7a3cffc52580002e69400211000019d53d0c0382f0884f2ca588b3881fb759e0a9ec4e532c4bc0bc0002f089d0cc5755033aa6f57cb, 0x9dc1f8007620d01a000068a701a000749ad44b0000190b801f54851c540bd03871bc963c1c72d64364bd8e84d283da9207e0000bc0cfcbd53d0c0392cb297a0288120c425c2e1e49db678f41ed096212d374e0fdf14b5347, 0x5e52c38a070a21cf15598b1fcb590e84f54321655a02e124196cdcd7d877cc9630001dc3b5c6296002f41e40c44f000007033aa428e2a05ee285c05cb301faf406205a25c1c592f636807eaf32588c4341948c82b6d222d, 0xc54dcc0aa14348d10dd1820000bc03819d53f2c3f13c05c1471506229658cc159235058c0002f0e201d03819d52147157b1b517f32b72d643897422792e0cb4d400040e05f150df420effccac5daa73dbf98200001c0cea9, 0x3db490a58009597ab6b2d02c652cd43ae17a52c004acbd5b5968656e5ba103b79958fc32801a80001c715743b1f6a0f6a1002a52fccb2a659718b180000e06754851c540bfe587e2781c4b1de4305648d407e001792c8a07, 0xdad2b003851c540bfe5b8ae877a03102d12f3b425e02188698991a8b6f63eceda8e4c20cf38df420784390ba68f150700b30d02cc00019f972b354deadacb402887300f8a817b8ae8681c38963cacc85219e117452ef22c9, 0x166172cc7cb9597ab6b2d000e1471502f1cce283102d12e0e2c97b1b403f74a2f32588c43419457086bc7c811750bb96b21d0961c3b0f6f32ce81c0000a21cc03819d538a8a5de8166322c3570fa77159d0b300006754dea, 0x4bacead033366b85cf3068174f6dd70f20ae002d05921cc1a10d2d65704c834000dad2b0444813c4bcca26980d000028819d537abe5f430fd2b36b038eaa628d148107000017819d5201c5985c0717a2f20710700000cea9, 0xd08b1c442d65704c80c800435e3cf13ccf365ba7e4a834c2200059cd1fdbaca5880ee1c41720702f8abcced539fee9c038347a1882e5e40fc002c95866581a00059cd1fdbaca20702f623155ea7142e2566d60aeb43ccf0c, 0x7578ee9ae6650f9cc2b800b8378d93051000ce41c0380016f3736956742632c82f070002c24a005e000038b87143980cea9f960bc28e2a071652c459c40e05c170710efdbb478570d03f5c90ba0fccb19d61df636a158f2d, 0x72b8911ae42746e1dc5e90035bee6339f25606800207b096f37352703b75b5eb68c04265915866237840b5fa63575f4a2dc33c4fdd5a95c77af3336db5ae38f51a890fc0034a326cb59732e816d8597ed0661cc6b490413f, 0xb0cc472be640af92ca501ac937e806d96c886940d000b096f373207a4e0772b5d663575ee5b22b0da5188e8f295786fd016fb772a7787edbbaf8a999e72e4ff5570ee4fb21d5a95db62df1e63bf299a71ee66d7788dc2ad7, 0xe1ee57330cd33b9c71de87c53ac318216489c3781ebe5298f34feb81a4504a3725034002c25bccacc472bd94dcc81e9381dbad72d8d5d70357c360363bc29af2ee5a034002c2656b296f373207a4e076eb31ac2975ee5b22, 0x644856d463933cdcf21673e1f685cae6619a430cee71c77ac318216489c0d4a63cd3e3483f000b79611895beb94d058ddd60ae002ca584b79b9903d27cacc8ac3694d1f95c0e81a1e01f32ce5acb80590ae3933da6f21673, 0xb9a37c0073b6aa44459800b100e00d1beea422000584b79b9aca207a4e0742881a0ae1f80d0000fd62c3f000b0cbd6ca2070f8c983f59c5ff6a0440165a44fdd5e3ba6b99943e730fc002c35a84102200059d688bd6ca68f, 0xa81c0ba21d6e2b4ca68f6e1a5ed472d7b96204434ebd5a10dcc041bfed7c49156fa5f624fb4ef9c5fbad00eedbd45ec791a12fdd4ef71be00396e84cb996af5005b10cb747d2a8e62cf70587b7e17187b5981b78749b11, 0x3b03c8000e437377ef534e1c6001b800540fa5ed4321e5acb6920e00706f83e7521e16f3ed5d6627af4700006e001503e97b51cb5a7684cb996ad032da48d28701be1e1a4ee5dd66b2cf98d5e1dd98387000067226070000, 0xae481c0bd88b81a80e9b5911b05f6a3e79105fc46800d1edc002a07d2f6a3968173282b75ba211be382e06a0dccd64718f20f41732e68481b96b49dcd1be00002a0702fadcca72db81a812d359809a132cb4eaeb71e7a2d4, 0x7bdafa9f8fd00161da568f7b801503817f691cfdad82f12454be6d5dee5ae5fc91a7e523729beb5c9387e800f36c87da0f20015c802a0702e1eb4a05c6fb7a846b2d0ee38df0ed42d72204680074038c7180084d36471800, 0x1cb6e3dcd633a4eec684634d3aefecb222003736a0b11a3f9690c22294ee3dcd632956ec684634d3aefecb2180028e25a5d8444002d4a7f71f5f6594b50108600000adc103e97b51a3c6fab74a2234795a065a1dc7e8e0, 0xb7f4704430f6b2ce5a75e1cb9a1188e5ab9a2200068fe5a01503e97b11703506e66b377da765cd0996ae69116714707900000a81f4b8df4a2adf47b70b51cb4468f21fb622e06a0dccf79ac90c223967846934b57412988d, 0xb119bb15257034237a907ab3b6db0bdb41381b7cd8b3f697b38ca61dc037fc5bcc79fd7070000736f5f7f8df001d17ac08d00001503e97b40222cf59068e2200037000a81f4bda8e5ba3c6fab711a3935d0f265a1de920e0, 0xc7d9776565f1100031507a06cd644b10c63772a7791125789c86000737ae495800e77b3c88800c1ad0760dca62443000585a0a3f40000564762315524b7ec56e531b63d834790f20003c9bc0f20012af5a0f200195ad4323, 0x6cc67088990258001a90961e40012b8e0680c6ef9df2624498700004af72b6663ebe57cf540e0000f7002a076e02232b66ec696dad359db518a81b3230f495ec401a65a381980f21c8d107efb5f12432e5b411e172b2d312, 0x28295ec5b26b11b9839dbcd269568e141001642d066ed1eadcca0add6f3d1def7ba40506c5806662504005858225040000540e0db4bf7a64779b2b66ec556234a0e416695d7081ac4bd4846d9d64c3c0700f282f73d894ef, 0x9f91e4a58002837a84412cb40f7002a0728d64ef3696643ec6ffb0e6f6e4c5f61686c982957b4f6adf4a30006956874b3211665180008825968002a0769d7987234ab437fca0e966422cca080040ed3ac85750f405ed4071, 0x15badd10bbd373decbed208090d2e294b0017fd8734a0b92d95f163f093e0be8007b07a8b18001104b2d000540f7fda5593b3c51ad4071b6e506f5017b396215be8f64c65056eb744362dde9b9675c0bbdfb44701720240d, 0xe62200008825968002a07296d1ef334ab423934a59028d6a038db72837a80b99415a6a2ce0b3d1fdedde94100164039bbde05dede44fdda9c5e2d9a800022096146b501c4a0deab4001503817b3d7fda55932961cddc194, 0xcdd6dad4189e00579b8071bcda507234abfede9bcdb40e6ef47612c28251af512c000cc4c8ac775c969f8c79da9400a30007c47e0a0800b16a51936db4b44b00000540e220965a028d6a03894b68ede9bcd90282adddc5b4, 0x43395b375b6b39a36c8da8313c0039d8b6e01c5de991666b1eff8c41d9104ffe172836c1a530e6687f952146a916fe6597d82ec5cb19b83f3786a0ceb5f24b0003d640a518005b369564ca0800b4022002a0702f640f9656, 0xdee50570ce0bda356318f01c0c56e7b6312c50400718c4aa11969410000150392cef4c8ec4036d2f9bb15257035d483d088cad6d8af37064d798780e41c03ca0bdcf46d3bdb31111e40004400540e05ed012c69dec6cf1f2, 0x2fc00eae2aaea1e99194b98b10a652e13fc5f710774ef8d25677873506a0003d63506a0005856aba90d4000802300be800737acca580000a81c9677a6476201b697cdd8a92b81aea55d43d088cad6d8af189433c6411ec9, 0x35d483d15e432391a20f0d92380a5ae1c4b8808633035000002a0702e3b05e888259de90ce97cad6d8c4f003ab8aaba87a2bd9bad3d9d283316651a83fc39393500eff06a819410000150392cd2f95ace888ef4866db189, 0xbcd32996f8904638cd40001e40150392cef4c8ec4036d2f9bb15257035d4aba87a11195adb15e312864a0ed53517b2650e2d925040000540e4b3bd323b103c8a08171d82234be56b6dc00c49cf8aa76f6ad9d06d9bb15257, 0xbfebe9b7e0f63572371311cb5b8c4400000a81c4412c06da5fbd323cad9bb1a5b6c54866c4189e005783d5754ae06ba90f2b3a504d40e468866b6494b5c38971032d660432e5b411e172b2d312c7d9776565f06c00002a07, 0x21974d84d2e259ed2706d61e400310ad825800336a8121800396e84666cd59d1ded1e1c43bdfca7ec87cd8bebfebe9b7e0f63572371311cb5b8c79000b40cd59d6f0b30c874b0881842fadfdfc61ec9add888001cb742333, 0x58eccc44490a483097d36fc1ec6ae4311dc63cb76e5a35f74d8488800001d80819c556481b598b41bc396e84666cd503fb11112419d524184be9b7e0f63572188de1627a51639de563a3cf95ea02e3c9dc2fba7e6d83e5bb, 0xf8aac9036b3168103d88b8171b737aa2e1721a933e634c72eedcad423c80001900f8aac9036b31683d8a07602222c45c6dcc5c199dc86e0c698e5ffc1edec4400000ec040ce2ab240dacc5a0f6281f781de674cd796e84, 0x336481b6f0e5ba1003fb3b41ec503c90a48dc1968c2bf9741acde1dd983f0732fb777541c94b001cb742207219bb3079416f77f2ffb7028200307b2f6f775707318282002e572dd0978771b66cb57ceeab1821800044019, 0xb945058e14b17dbb2f090c6cd242e832d17c002d0170d2c6a1bd8bebf982db40be0017ff0736f350002d0592921491b78c2c1c5c0003116cb784a580011001f1559267d7280c836b30c68796f0b41ec4a094bd7ad94a0800, 0x110cb003e2a0d1785ac6e3421ea9b9a0758d9680adcf348d485f00000f8a903819b25ec41b5981103cb787b317d7218894bbc3776e53632b5781968c2bfe2200001900f8aac90361e5bc396e84f66222cc5a0f6281d9f31a, 0xf785ac210a61ea9b7373c5481ee46e60d0cb05f1cc6bd83db6015428f099bdcf6a5792feb4417c000440074214c3d55c8dcccb315068bc2db9b9a070337fc5f72d01762eeb15a784c99b136302b7f1b630cbe04c05f000, 0x110843152070334c3d50186237219f5860d0320792c730b70164b52bbc3917af714b593b6ea7a030000038884214c1b9e2a40f785ac0be67cdd6c30681903c80c2c942873199b521ed77ad8b440300006459202a3c800088, 0x17da51a510cb6f6c4bcb2e82d7403c68ca7e4775616f28243000426db4504003a023a4740042623a4740068ee4bab08e800f5401ec468f0327c87b3213995ef07bde23a4300001900f778722f5ee296b276dd4f42f800007, 0xe44713a6e257043271a4000852f21a4688732fe9700001a1a52afe5ba1193141bc852c0065c68996ad8f2d28200003888420c440c68f0327ca58b73c5481ec45c0b8cd63d57b2b9572164815428b1cc8b1a6381c5a95cd, 0xb7ad63d55ca658ca963ee65920550a352b9b7745f1416940600001800e2210868f0327c9b9e2abd481d8890c0d0cb2e53566b0c000aa14d28d2957f2dd09eaae431a297736ea9700e2da03d9a4e349968e416d3c1ec00019, 0x7a1262424791100000cbdc00e969ffc98e5e5bc3d80000e81c0c34e0f7da6c95860d195b37373670cab79affb3f7037368c6a4d1999dd0b9b7fed8b2e03000003b23644346c4656de01ec0000740f8a8443734200603dde1]
private def sub_c_0_9 : List Nat := [0x1b3e9b2224da5575cc9f25c5c000019f12627a6b4e00e2591d4172233bd6dce09824329eab92960022f90c218002c2d18218001ee7d6e5fe305f00000f6500cbdc7febd797dbfb0e5bd8ba3a11125b8b97fbb6220003dc, 0xb256190ce56cdd6d97fb3858e646cc9892bdc01dd9d50f6ce8447d66116a8a5b1362f7404400000e627801d5033d345f7d6d52f70a5e1aba0b52df9704905657c1a4be35c4a5800be77c19d9a4001c55cdf3b7e4f5cb8170, 0x1c0c5940e6067eb68bd6f93a069e2000064038e46777c5b1896362000a588800e062ca323033f4ec9586190ce85ca10b8b980d400011001c0c594646d3bb48c8cdc52c0000703165191873032752f434ed53d377cf69, 0xf63680615a8d22cd6ffe0f6a2d9dafdf1100000a5807b8c062ca323017717375bd622c06e431abae75c3e31cc2b7400c9de3508e0f91d9b6f3baf50880e62e7dead26ac8b4d8d8f3c487f6b71a4b6b376b880798f48b2880, 0x1857fd8328256fab815a1f530788005b79dc6a0a5dea11001c0c594646067375c63e402d1c5c510162d6287cf6230ad4691f577fd16f1a60c7884000029601c0c59464771805dc5cdd6f5889d9110c06e45d0634c72eb880, 0x32846f979f80006a003818b28c8ed00193e56a18328256e0acf42f31102003b1e2f5452ef571a4c1eae9cb3366bb9ae433e635f30f500011001c0c5946461cc0ceae53087cf4000111a4403818b28c8fd88193e46a039e94, 0x6f6ade9c82b2f354f0b6f13d400003818b28c8ed45a0f62064f91a860ca095b82b3d0bccf5616c32de3e31e80006a003818b28c8ed00193e56a18328256e0acf42f36fb6de77088d228b7d89ea3f13e058998a727a8003dc, 0xb416a348a2d3c47a2c9dff6f6c38ff862834ee3dcafb15aef475f02ef73f102e17c2cccec5d1c65c1f2dfe8c3d000161cff169bc502a05000e6e3fa05001682ffb0e6f7c60f5194f733e2a9a112c785e6d9c83fe002d030e, 0x17b990400018499affa05000cd6e06e66b7734ff8001016de771a82977a84400703165191819f547a05cad2654ad116de16277219f5ca6cd742f0434017a53681e8000064f9080b6f3b8d414bbd422003818b28c8c39fb1, 0x111c63687d6d6202d0fcd25307f90b00003201c0c59464652cf4210b517a8d47b1b40201a4333c2f6c2cc2052c6a0a9ca61331f5a7c37d3f085400718bfeded87179a72653dccf8aa658ce44db2c6002dbceedbd90edfdf8, 0x2a85e4317843feb1edb8737b8ee18115e0b54bb97a5c41000003818b28c8ca59e84216a2cc7b140a8204068d69168180b33b607ff0b9a8bd4064b1a8242a859789630000644014b00e062ca3233d0d20c8ac74216a0d45ea, 0x6676c163b01b51ec746d9811006502d9b2c6c1affb34b7f5218bdc7b9b784aa5345f28217da7ea5c58c0016311001ca5818b287a191d98421ec6d4205b376804034860d7fd9a5bf62f7857c819d1ac0599db0a917369a5c7, 0xc1edef071f2b9b75584fd50734defc627eee2a95bb910ed4701c800622c4ef096300052c44007031651918803d084346b48b40c0599db03fe58d029a0b9178589880000da58e60f40a000f40070316519194b42168040348, 0xd223d8b1dc867cc698e0396217372d6e3dd9a8707dca66a0600000703165040656297cb7427aa2c77218e31a350cf8442cad22c8fd88f6b40c8439819bc3bb307b35072cdd97d87bf87881c800b94c0273faab90c6ad06ec, 0x3201d9ab7a6f7620445b2c1c73590b17640322d7dd067cd6d395f11ec001b4b1ab3c2200001800e158e6d9410000003b0103171b42139675cb6e8317b2881c2a83900001c0c594646220a59a810195b96e84f54b2bd8da0, 0x296000400076020607b5e840e152cf7b16e697496e8cba03d80008000ec06e40f62963d80032a66601d80818f636784403ac1f6500965ccb5cb6d794bb658399014b000308a5b34b7ec5ca5800b136319714b000ccee4018, 0x731729b736cc1e73400007629ec5ac356bd06a00001800f722c4dcdd40c42ca2070ac1a2cf33ef63729ac14b00006003b0107252ec4dcdd40d8d9d5d007200003b01030064c28801ed6819525d02b7a2c4054024c5de5dd0, 0xbd0c9cf100000f620a5818d40d8ec58565c0c92f45cab7cc9d9f31d63ff2ad35a9be583db3b5bc167a000039296060039c1b3df29991a8b956fae7b3e6c6736f958b6eec77079e200006003b10b281582a352f63a59b9b58, 0x3001c2b594024c932e5a9cb5cb6d33254cd61cff8003c40e40c0070742e6ca5e8024c9cd065ccb5cb4f42e0b956f99f1e800006009586b50cfae5366ba0c9450e8a3d00001c81800e52cf15883d18aee7b216286a02a59e, 0xb62839045ef6a4788000183d1678f11fff620e4d45cab7ccfae47ca68e06403da6b628202a3266d1a30ad5f24e48380001800f652f4012410c5cad325d14820000a141cc96c3a0800006003f2dcb597004d94b11ecd02800, 0x173a490adcacde6a2d05a8b5f8d78a1a8000060ad34162f75c7531d42a0000c007b2804acf5a635099ae55a92b4c5d07000b0d6f97020800006003a070ac978f4000072060f11e8b3c6a2e55be67cd1ee47ca3ffec502da6, 0x350b81b358bbc17e57aae2c8652c005cab9ecf9b1df2bc0d04d400000e0e4f15c6d09cb6dbcee3d1651041a8b178ad703246c77299f31d63f7cb0add43ae462c983900001ee3337b8a0640c684e5a7a2ca0121c97a11c20e, 0xbd17a80cae06cd782fc8e45ea8385ce92f63682d45afc6bc510700003001eca74f9dd90c0cd9ef63ef569245fada2fdc8ad4db93b931e20f9b6d2d20e0010628e06c3c40000c007b29d3e772080257a01cdbdbd4064a5b27, 0x73b8ede81800e52d038560a967ac37b16b1728d433ecb5cb4f468cbc17c9a094b0000e771dbd03001eca5e8024820a5e5ae5a83ae533eb90c9ecf1ffb4dec5b62bc62f6a592a66b0e52c006e3b7b96b96807b288200c012, 0x351652f4012654fb8755896420e400039b7a52c40007602822f0363b9a3dad032a02a3d800039b7a52c40007602060d4594bd0caad00ea1ecc86c4a0800001d8081840e152cf7b165497564d88d18d48095d0b9af2cd4000, 0xfad938a46b7eef0629586041000345fd6d93adcd400000ec041cdc0675742e45e1030064c28804bb64bd8da0184cfb4a59e6660eaca5e8024220d8e0e2960000c0070acc92ca0f600006003839b7a52d808801ecd9af05d0, 0x6407242c67e1dc3b8000070737000c1391ecc059d6e90f9742f094bd09cb50420e2960000c01900f64bd8da01856a34a59eb5f86593594bd004b490e4e28838005b79dc0600c807172cb2d3594bd1b78092d21c8bd7459a8, 0x643a12d91a06f6cf8445d5dd983d8c88800001c0c0010336181b5e8b29ec6cf337b0f716dfb21f7852c000070737000c0196024e59d5c8dd37403e0f6296006e2e5c4ba3cb2d7b1b400db96b3366b652f45b7b502230789b, 0xea4cc8e4b37b8b6fd2afca40b83edb9e8b4d6c5bbceedbd839865482f305e9ca6df722b618f26e2347044000b9172ac5dcfe5ba13e560f6dcddeca5f2c1cc65ad60b392002c301800206403fb1b400dacf594bd052ec5f2d, 0x12e6834272d2ced1d99215c1e220003d89c4854005cfc2b722cf332c1ecc3425d4e5a462d3351230000038180ad7a00c8b9392724002fd5a4724000180023b803839bc37000cd861102e40ad9e5a4d5bdeb47b94cf9b65c8, 0xf64505a0b6cc1c59c000881dc01c1cde1b800600c856629652f45cab7c0499f34163ba50725c8be425ae7b37baec9cff9180003b803839bc37000c0191101598a0f6b297a2e55beb7164ec3b3e63ac7e77337b91854e4918, 0xd2c2cc120006c6fac4b7433f809278024000062cf7b1b0c01d9b967d09cb4f45e86ad729a0b6cbae59c0033703167bd8d8603201cb3d8c785ecaf41e864cc874b242bc82ccb3800b0c062cf347f6201fe52053d1652f4012, 0xbc3702f501803367bd8967b17cb742024b95eca73b00bd015190e964842cfda6e0b7687f6b1a09840900071552e680000ee23001c1cdc0bc2220b3d8b03167bd8d86d280659f341b917c80d8e404973d803572236a51cb21, 0xe4dbe42c4e3a4093475000bdb5b3847d6451add4c6c91100000c007075650096a969d902c35be1ecc518b5c066f631c7986e5a0c01c80003001c1cdc01dc2208c0240742e6ca0ea64362d0702400022077118b0da5003839, 0x25d3c64ef914a57b5925a3aa1f0ef0be75d3045ed001dc001b9371bd1d3754812e9e3abc48eefac93464ef92bc9683e1de7e03a80074d6e2750ca22815badf934c3df29342c5201dc001b9371bd1d34ea1f817c8a056eb7, 0x6c43b8c83faab41b0770007ac7ec77000be3831ad8ea0000600383ab2804ba7ea969d900ea019e9a3dac92731103a8c3bded59be42c520adfadcd37d6905e3044000024dc990d896e2752f474d1103a8770ea001d3590d89, 0xe9a18d297d63288875bcbd53096a955ed23018c00719f1322c8c0000c678c8c789299382f6f0823afec360630012f261296230000909180c7030ab9230c6002131572ae0004fbef2ae001f911823000310957230001b1c17, 0xb800eaca0127dcbd7a7819e9baa5a73dcb937459eb636c46c709c17bde3b83195e46c8f2a8a5aab52638404a2ecf968ec9b0a0484003550a01400066c0a0140005a167a01ee0363bdf05c0c03ab2804ba7ea969d900ea019, 0x272230185c0670cc539b46276c5a6f7a7cf785c4f0ea5a83b8280500000901c92100e0609cdc0075650093ee5ebd3c0cf4dd52d39ee3636c46c5cedf10c65791cd5147e96aad498e10128bb3e5a3b26c2805000001c0c139, 0xd6e0393d48da55e243abcde5e1b0b597f7be18c0001800e0eaca74f9dc04b54b4ec8075325b1082f71f221eec921400001800e0eaca0125ea0901cbee11163028338e5b9641c80003001c1d5940240901cbee033d3754b4e, 0x91a2314b0759a6474cb86f41665c0074032e65c0039a32e65c007454a053000019e9bc6003a5ad7db74074e0118a58f1cd324200333a9b118001a72731ec01d9cdc06500601d594025d3f54e403a8067a6f187b896b6e95e, 0xe9f900ea74d7b8e756a3621dd6853359d242520cbc982ec168ab86f132fea4df1e4fa4751ff861dc0000cb4ed53d340383ab289cc7b339b804ed9c3f8f4e2780c012663378752d41dd9ed9474fc807538c6bedbbadc0714c, 0x5a818d761210000600383ab280499cdc069c9cc7b030662ce1fc4ded524ec7533bcf6067d3af582e18d7639d1dccf7098ee00105c0c00707565009339b80d39398f6060cc59c3f89bdaa49d8ea676279a3617cf6067d3af5, 0xbe98b5bb5d52ec0000383ab28d3ac35be62d7007b018025aa72013830c0c0ab80007201c1d59404806090d89b9ac87501392420000c007075650092f5d52d380cb386729cdfc4deb81e9f3d8f60a00c09db311d43b9b1e1a, 0x66e4870193830d726e75b2b5ec759eb0c66cd6aeadf2260484001306e84c00002469d61adf316628062e458967b92efa6496327ac9080003001c1d5940240641274d69cbd41c921b0d6f98a3162af722e697612c0e40033d, 0xb0f70286aec271e9f3da5662c18dff9577b52629500e2ec0009c007b28067a6ea969cf70b5c2fe5f4a936bdaab41b0ab800d5305f0d3632700001c81800e0eaca74f9dc09354b4ec807500cd86b7c3d98a316b0f7eae0644, 0x7409354b4ec818049d92107201eca74d0304c2d90f664364939997b9193c4433db7ebc98be8ca777d03e24f4ef0629b860260002cf58965065c0030c2604c00001800e0eaca012d52d3b201d4033d378c3dc643a949cd93, 0x3f60001d6a969d9030093b03001eca012032c8752b1927364ec3ea05d94360bfa7cf62012b3f5bb018cf49e367abb5794fa3620001234ed520e89d92107201eca0182616bd90d93b0f6c9b3b346577f898000033f5584b74, 0x49aa5a76403a80600383ab29d3e771216757009c6445d96bc1c812033d36f933dbe7853241fb1ed6493987432e614442537fe1ecfc22198e9b79355adf21b10b000d52d380c019b276ca86b0cf4f9ee749e9370fd6517d0, 0x2d065ee40880f8cf5ffaf243f18eeb9f8f4688663b33e4dbe7c9fd00b1b52b7ca2bb6b0f22609260001ee3e1e5e5bd0f8000316bc9083900e0eaca74f9dc09354b4ec807519d5c02719110b317b276c8fdd0d669f710b000, 0xe9722c492d11094ed8aed0f6de0d8e00840d190b320362003a2a7f3620000c007b0f6fc7b68c4e6cd6c4db165e65c001210720600383ab29d3e77012049aa5a76403a8067a693bc024c0d8a16b0f6fc7b317d19649399de, 0x7b865d9d2ecb804e0d8d93a1acafd3e7b62c85831bff2af2635b80ee5f2369517f0eaf69ef86c2600000c0197b801ec4ce14a7b552d4987fe85800121048d381c93032ebb19d01800e0eaca012d539000cf4d1ed64939d0d, 0xaecf9e4c13122fb577bcc02ae000bb01800e0eaca012d52d3b201d4033d35ee7a7cf62007b139b0f701fc4de5d84e2f8a1612218ead3ffc4e2a8c8157723260318002604841c81800e0eaca012049aa5a76403a8067a6f18, 0x2d16270915766e4e4ef07cb7e65c4446362e4ef00bff5e47e3d1a1f44331f936f9f27f402c6d4adf28aedac3c899201c800b90cf5a75920300480c8072f7a32dfaec0e855ef8df030a55c005c0123aa70d3dc4a7d352d3ff, 0xb0c06286874c06caac4e0025acbad8921000091a7592b0c0601cd9e68c01c34339272ceaca5c8b12cf431b3565f6c431800c0383d95320bae18c00019049d3754b4e03001c1d640b28753a78129dc0e49097626018ec9273, 0x243701a7599b2561ad368cba0b52e5930670c81ac352bb0e709800000e18f465c0b10091a7599b256180c039b4d679a3019e9baa6e85bf5a972d9c3315ea999905d1b63761a233dc017bd69356123f5aad777260001a7592, 0x284ffcfc6dec87868980000720641274dd52d380c3dc00f6ded34ee12418c2b7a7cf63daca147b5204941306e5ff59ff8630000601cda6049679a334e00f66431d882424c02a587b52998318000480601cd9e68c01c31d88, 0x7febd4fc3dab0e50a953083b03789dfb95f67579340de05f0b7ace19760809d80003206003d94024bd5ffbdaa547e2dc6177b9f7b97e01bfa4d04f3785e310f933fae04660ddcff2760000c007b280480cf4dd52a09837d6, 0x16168f147000062d4db8033d3754b4e329ee456eb7285c9a06b08a41e602c9d8f10ec2c3f029fa300d4f74284003b98c0180003510c018000200b9b6aa3006000019e301c6cfd1a03000060203001eca012b536e2cf019, 0x33d3754b4e7b801c2b7a7cf63daca5b8b53a9677130c044eca17d661037bef601bfade84f3787f4661079bb247de0a3a2fc6c4ca95386eea427ba77c2afe1c9a7268871fb812ae9fb2f0d493b001dce1f95700117ca3947, 0x2160000c8077febd576a1fd6e9f936d5aa5c18085800cdd95ac8e8d55162431800cdc06085fb11b567da732a6900e400007048d381c86327650990d94b101a01200069c06003854b5365286bbcb1980ca1000031679a3617, 0xba094c3d9944422b536f26ab5be4360040000601206369d64b2b00402561b37603b132981cd9e2d006754e405cb8d32d65dcc2616f8c1758ebfedb4ee125d341d0037b801d9d07cba0c5c859705b6180e3d5a31270111d20, 0x194001f9166072003b95640480000c00704995b370040ac3daca01209ed3b54e0304fbc80200004995adb4eec699b80c01900e010018120736781d06369daa7a6e03125902c3592b12b9563ca6cb505f2ee6130a42ee068c, 0xe8a53c650001ec0609cd8c66fbcb2b64b0096f9b2b14bf56e277643c89924f58070ad651706a963225309b09033ca7528123dcfd7a6e7b7b93877aadf049304d4bdaee85801cf7519442e1f0aa0720039dc9d216002008ca, 0x62daa6df04f10009c000f6031632dc4ee00e15aca0120080649cef266f6fb2b6a5c96c5170365bf5aa7a693bc87913249eb3dcc66c9894c26c27ea839db67617b8ca2bdade9bc10fad3bca888b7fef9c1c800cd622c45800, 0xb280487b02769c13c402de5c07272e5eab1806794839b12ba9e5a5319285a70d93dacab36ab25128fd44a00003201c0c056b29ca40964e0b89e80fcca828f3295094001cb75065ab9e0e40001800e15aca0121ec0e6e0027, 0xb3df298eb1f6bd83c1380004fa4c0ca5567001003dbeb94499a731dbc2af0e094a3fe2500034ec062000001800e15aca0121ec012c602769c13ef42e01017298eb1f129bc99b977b9f83d885e16a6d72cf02700006003856, 0x4b4bb2c3dd11dcd8c2780004f9bb3d8181ed6e27701900e15aca729b524ec985a612800013e6e00e0602b5940097a180dc6b7b729a9b1d63f679ae332c1e13c0001800e15aca0121ec01013b3810013ef42e0128c9ee55c0, 0xcf606403856b29ca40934ed53d36df1395d8b910b0c900009f370181ed6e2770070ad65009004032f7027b4ed53d35245beb924e58edc01264e2ad6431948d9368aa78a253d448d0eb0375286f7923ddc3775ef85d24c3ff, 0x1ed652dc012e533b813e6ecf613f37b146cafe1a76a91297e89ce40c8791064b8f30dcb4185afb6561d9b30cc033a4fda11fb809c0058cde4cdf96b81192000138f603001c278c9b8da137972d09e0007b01809f63013e6e, 0x3006403b656c9702fd5e169daa7a6d86b241a09cb3a672d52ca59ee9ec846d3466bb3bac4892b62cbc3e601190b4827dd1dd53bc2b0005a40482e2f5e9efffa6fbdf4687fdc8add6fc9b296f90b013c0000403006403856, 0xf4638cd79e309e00013b4e0d1aa40c5b79dc24accd9e68c13f00b7a65f6c427800009aa52400704ed3834594b0cceae8b17bf59b83e592033d340c2d2f7a13f757d6350b6f5b948ca413c0002700f652c406812800013804, 0x316de7709204f666c9586033d34023dc7febd4fc3e143e38cb7a2115badd37f26831e4c459a975bdd06b77570c3680063494cb972d661cba32400018b121f013b4eb0c064ef33ab3201354a48cdd7259e84f110ffd7aa01, 0xf6d1903d9e09e00003dc02700100c856e9baa5a7093ab432813d864916fee8af558e9684400069c09ecc818b1364ac3004d529203433a0f813c640c9111679a36016f4cbed884f00009da75861b42204400000f65354b4e, 0x7200013818655ec6d05b26681400002703001da7586b242500904f2844e6c617bb81436c4850b2613c0034e12813d9084f00009da7592b0c067a6ea90ac0100c007b6f6667709209f622e068c1264e2ad0ca4da2221a121, 0x1e57802859eb4dec592815655a283d80000801c1d353bd01400004f04e06003854b1965009039b13bc9e5d9364b69ad40b90720002781800e09c2a594025972f458cb701580272dd099686405007373d885e16a767ad4fd9, 0xb416a3495afc6bc503d80007201ec468c0f772d90018024b52df84fb8d7002b027008066cf5a6f62d78445e86a57c5e158658e646b8e0fbe0d70490000ac09c6432a2b57284400003001ec4012073a3027dc6b1209c31bcb, 0x1dc0005c87c03009c3196741036800018b121ec3e02701613c0201900f6fd070b9110b4ad3055ba365343534024bd472266fada2f02eb7c9d060490000316241c84f04e06403d88d180483ddbf5ea3904903a1737a3e9fb1, 0xf6142f42070aa1400007b0316241c84f04e01c490eef636a2cf3260a1652f0b170a000049018b121ec3e0270160e427dea0ac0100c807172b4acf5a60ab65009317bc2d730b8dab8a5a92eb4724d6c524a4549ccbd78d39, 0x4e062ca207b3dec52edca67cdb80ccb168e90b4b063bd40138c015166f0b4a341bc8cdfda6e00e373ee9ed6e3498bce29c340c3da9404a3905af0c7910827b90534adf44df9e0f33fbb42a815000e826e85500013c0c007, 0xd09652c409440f67bd8a5db9405587dcfcb4cdf2e3c20020540005600e13c2872dd080e590d8804e062ca207b3dec52edca02adb04a33e6dcdcc02088578cddae5d3c1ec619b0bc02a0001c8506422502b00709fcb742588, 0x3d17a013fb16d9619a3b320316500900b2b5d4ac580403295598126c1f785bbb17c1d61ca084f00009c0a8076036180c0630ac0100cf2dd088152ae93b9e49b505e138367be533239a0e40005604e0600384f07214396b21, 0x6d8af307e8cdbcddc509b6c1d4e58603a001d153b05000001c27dc602a0e993de80740000a80760209c1cd8b03013ecf0b941c52c278000ac05403b01b9409ec303901656ac5fb109f6f6e28da09e0002b01500ec06e5039, 0x542b0270080600c80760361ae5039b1613ec45c0b8c0492ae9324c0e82a3172b5781e581900009c1c81500ec06c3018075679a3db103213ee32550ada4c025c01270c42835ef6218fe55a624d620095b79dd72af42d2, 0x64761ade00702beab2b58b0316c2d8b4900e000025df65cd6ac3ddcd18c5ee631c6797bc0c000f54d200a80000977f371d9b94d99b05d2b40831ab93e00e0000381800809c0a81969daa524080b0c2503a3bcba2ce746004, 0xb077319e31cba60e400004b096f373027000c8ec3007627b9ae6342639729b20180336fef032ee6cc66d8b4b69209c03800638d0b9b5b0678c66c7f9d6d1e9700b54d2209c000046c1681aa357bcc064005d508206000004, 0xd47b63a93374a94b020800009712e28150720000232300e0e6e25bfb0ece3463176439b8eca9d07573020b3cb33c58038000096f2f7b5ac1982998841000c4f8803a00001003b2366968195d93bccc85945b1b7809d97313, 0x4577283d800009a5591d8764362ee2752b0c1cf3804f1f718f5f0540e8a50278000aa15b800740001cd91d1c0ac002dbf4fcac6f82a8000a076fbc054000f731b0f470c1400074409e13c00670ccc1079504f00199b39ad7, 0x10800002207b21b9ade588646286c3338cdd896d8b31c2d6858759d0e36dec9af51841cc724b13e4202bdcf87bdab09299837120c4200064564bb8a4d0469693d6dd1000000232300fa541cd876436fec304fbb8d6ad8b60, 0x1c8bd439d951013d36a50a96ef7ab957b124000026565eb64191d78d046e9e1ccc5a40b916088a640b800749ad02200000440f642c4323b2768461625dcd6f0398a1b3b61838b38cdc213a18e63da8b34176ea65057d121a, 0xb2005ec45c0dcda3039b236ccd8dacdbc82f77312da1b263097a884cadcb7d565953b8b9775cfd8384f24e449dc0b8724b1125332ba9ba9e81c58524daf7afb819cb38b3ae2f0db05c00002207b207cac4323b27684614b1, 0x40f6432b3220d00d9963739998946d326bf97f4e60ee0000132b0b9623cb5c094a1e1ea80e81abadf6b5e8da0000132b322e5b6f3d51d9cb2831c08b900001103d90cacc88340920a3ea84a000e5b9640301b12400002207, 0x6441a03d0941673d8775241e43699b87ca297dc4a00000881ec8322070cb07900000995903d90eddd0d90e9647aa465604ed2b49d68752f323b80000405c25103d90cacc88341f206c3b9b9b21d2d798598b300001017524, 0x636d07068f4000013a1b129df3c3209fc32105c790000082cd7f868b5133077000009bc2c83220d002c59d8b1b4c9ad459d6e7331a2214166002a907c1b4000023220d01e99ced165801ad43261660000202e40f6432b72d, 0xa643de68ca45463dc007473ee3dc0000440e0b84a0b3cdd641930ee64606aceb2fb68cc17fb37de01ea66036e873d87a587e3ab847b547618631236983443d000315b94c6d8f60d1ec0000274340f641a21edbfed64795ca, 0x6ccd8ee78f70000110382e1282cf376f0b201f1930ee6460687a5be62ad9a77d245ea3dd2a8e45ee44411e272563d0000041280b99359dde081c770f4b7cc5712b73a48bd677b66b20c8c0d07c1679bba18e6cec7b5fe4f0, 0x64606ba90b3cddbc17a93002c3c81b0966e7332e7daa62a3c8002f51efd0cf68f21e4000795cfc74fae780f2000bd6df3669de487a1e763daff2785473f84960b9ac2600039857e24a0017aa551c8bdc88823c4e4ac90800, 0x1e4001f5b635ebd0cf6e3a9e03c80000440e0b84a0b3cddbc2c80f4b16c8c0d0f2bcd491b80d165ac56cedcab9f521a031ec1c3d9980d1000015b9d921a3de991d88a48cb74adbfb7cc54688000083d07b82e40f6404a58b, 0xb24ceadbd9002e44c7a2193121dd70e20508cccf49fec12a9267ccb68851ace93000001103817e00626c82193aa57b4a8e465964991af585e3f411ec9bdc1dc3b800737cef630fd000f71918fdf6a3d0002f56c63c872096, 0x40f641960b3cdc95ec9323de1a557aac76736dc0bbdc3bc391f8930ef18d9c3775ee9df0d4f872d24e161573329ee456939e4de27da93000117ea7139001dcabb9380000119ca071679b963ef0d2abd4ef3f11c9c6196257, 0x9e0948a3000636c7aeb142000011962071679b92bd92de1a557aac7674ce6c80176777598d930e8639b0e93b3da8812e141546086527c731673c3707f7e01b8003820fe1fc0066b0dc1b800749ac0504007625f84ec00004, 0xd0d4d38382422245c5e8db7661b8003d77b04889100000881ec802e1a2ce59d32c1282cf37257b25bc34a8f2b78c480bdb79dd05f2206ebe250ae3b26b3b895acb1bbacc2d7aac7e878749d9eda6288101941be0a8fe7888, 0xb6ea51b34ef9ce39488c46c4e3440036312c2580000440e05ec802e1296df784ee1679b868b39675a559625758f6f17ad926243ca0be440dd71ef887c64cc6ca159dbad84312b0b6eed64a33dc3bc392b89afbe0488cb1b5, 0x4e09b4ea151000281e08a0000f8a7914f0002f781915da9402425ed2960032b66ed1a51c0006eb28c8ec309682f9bbd5826b94d9a7791128c670c8026001ceca994600025a0be2a02b9bb425bdf574c347f2dd7db7781dca, 0x2a20000253432453c30300bea2a8500bdb7d7a8a3951f568e56cbb4f6fc5ca9d06187b96db8c3000013d5a395b341bdbfb47bc54c0000428feaec87b024c6491c94fbeab64a8d20a4657d7cde8bc99c0a8800e80544a8800, 0xbe2659859af0480000261082f6f1ee0db9df7c6b8b0b6ef7c0d7e86a68488daf0704845c5ebb3048000ea14b6e255c00602c0a998a58000082f781dbebd451ca5fabb21613d85e864f6f461c31a26544250c300044618860, 0x178002cfe6ecad71ef88c96d4d72ff9220000134a8f282ece6c206eb296f189b233bcceaeb69a6761f0122c7cdd964ecd6ce5b7c6dbcef9ddbab218240000119de101e505ec206eb296f189b237b8fc6bad922ae5c277824, 0x178000023dc0dd6519cb3ad2a77ac25bc1e4c8d89c17048c735ee56cdc95d638c8b24fc4ea2ffb3e5c1333333d33bed8b44244cec5e166c297d343534ab81fc41c24818658120003d3a14f1c0c805a78b30006eadaafa0bc, 0xe539ee748bc0000114568504ece33729db20ca2cd74fa96f72d07dc135ca73d830b65edf529e99d2384333b1417c0b8024edfd4826094893048800004b20ca19c66e0dd6530be016c56c99889eb4082f94e7b331ede061e3, 0xc862f1cedd85d8c652d030dba579253314f568011f89e539ed175eee5e0383a96b2ff4a9efbcd0d82f000004049701b1c170dd65013b38cdca77a7ceec879134659a6cd52ef8b3bb20ca1b4e855142f091349662c3508d92, 0x82f7038c3dcb28e76ec2ec4b5b7529a7ab8e08fc4b19b6f3b8af643d6ff585f72f2d7e10bfda8647ca73da2eb2003af752a0eaf35ef86c2440000202404ece3375c06c705db368ce30f703759453b52ec874fb357c5944ee, 0x2ccbb0a408c931e2660913dfdde0b3e36218e1b13f75389df3c388c000d555d967001c635f6dd01d35c4608c00009d9c66eb81c612d6bedbbc0caf00e4f54a846296047e25e6c479a61b0378b0321090b300000809d9c66e, 0x218ca0ab96649ba2cb3823ee25a000575fad3d0b3967001d00ca96700096b6eeb74f42fbc496600168061331c1a4300000404f642cd3281192bed06c51180000259ae9e09d9c66e82f701ee7299bd9ed175f1f6ececf1e13, 0xe9f86c5e0004a6ba92d08c0001baca024b81a31b336304e2f09108c647b9af7968b0f64d7632bca896ad07d4dba60598b344f5f5b06a0a2d419c1200073619c338000cf5943380074ec14b5000009b9aca32304ece3376c1, 0xc86f718b4ef22389d3692bf13b279796b2ee000020240dd652e068c04ed99b18f7b956f9a008cb0ee75a0e934abb092d5edd925a991a2ecad880183302ec002c3d94b4055c5e7d6530884b50004aba4d842d21436ab52fab, 0xd9958c3bf0178001eb18530a001ec20d30a00199330c02604003669de44713990257b276aef7bdb300bd800b0e3ca0b8240dd65191977b956f8bdb402ee000025870af72adf34145d75f2b620060cc0bd800b28c8fa7cee, 0x481baca07c2ef618bddca682d02ebec21785aac25bcbacc7189926be82f000004b0f61ae5340683b0ad0157baf5d43e417e3165011f89d922fb6aef7bda9b5f8d2b8622f030167be0c9db520a30335f069856897d2d89e2, 0xb29c0cbb3370a82f2c21424741ce8e12b000010bb0240dd652c38f21783dee3b3b257d4ac25bc0af7598e6bdb179585e0000482f07bd871e573e77911c4e4ac375942efb26c5ed5cada969fd1c30e4ac00004b0e3ca0b976, 0x46c8eba7db937c508005cab7c30da00bde070c68984ab805459bdf4be0265bb9858042640009617bc0edf5ca6804ae18d13095700a8b370a97d2f83766e9758958000081baca096e064ac04ddc0e6c8c9251c2560000206e, 0x2a3681a08ac3205c2f617b2a7c5c560007c5184bd800693805a5b7a6f7652d960e642c82d7d8bbb0cbcbb80000830c37594025c0cbb337178c5d90b24b2025a0bdcab7cd02bab276e3a4ae4da8fac544afaf93213acb5000]
private def sub_c_0_10 : List Nat := [0xb082b04c80000830c3759412d05edf57517bc0dee74f0253b8bb64366e1405e324642c5cb50ac3036bd97e01693680b82dbf6e625ef44a1580000206eb280485e31764825a0bf4f9dd90ee55be6815d5ee66eb925deeb926, 0xc78e2cde39f4d54cc20a22df7598618006476183d321b6fd482ad7511bc6556056313bd05600012d05d9cf521a21baca0736460992afaa0aa1d02b6565288dac58996cd3bc8885500001061f0312c1b895c17b28264a1056, 0xf61b85665b6b56c2d8b490f600002323d2b6181c87ab0ec86c5db7b89d4adf873bd905eee0dacdc2b27b676187c7755adba8e624d14fd1580032c0c3186001d5e3bc7b99b6c3a6ce6b5f3e19ec499a5cbeb570ee8f93ec8, 0xac6277a16a0000134ad86693d4a7b676e63c7755885eaab8dee9422a60035317328400002695b0c3458658b65f9b993de69996a3e33069ede478ed32256002d8db06923440000464601f4a839b0ec86c5dc4ea56fec35ec, 0xb7e1ec0cdca257ea90907b00001191807d2a0e6c35bf0f6066e5340b0ec86c5db762f713a9073cdc3459792b2d567da1153be82349312b00001191e95b0c0e43d58764362edbdc4ea56fc39dec0dd804a9855aea235560e2, 0xbd83ecf97abd7db7781f1a49c5cd4a3c8ef072dfa8ab5d27629c8ab001614558ab0019b52617300001190e5664761839b49b40c21aa4ccbc6751b3e13c93912775add5aa08f97ab49d4e60b0662560000232300fa56c35c4, 0x17cb72b7aad081eba932166e1cef631170206c55f6e019e6521ebedebb5609380798452994bcf1e2ac0000400fa559187b016cd99be4b64364e92752e5b95bd56843b372aea818627af588819bf2e06c301b25785c3d073, 0xf4cdf9682fb82c86c9873bd8c21aa4cc3a84aeba9f29e84c8e7cb77e3c5f6dc04bec5dc000040f4c867b243e39e1510d321104ac0000400ec8c3d80b64364f2b695f54766e50abbbed81abda01560000232300fa56c307b, 0xd2b61839819bc01e8bbda06bad2700e910c53d921f85a65e57c8c1a032002d0349c03a458707aaea61431306606adefe2802f34ec31000009681874f43287aa9cdfc2f26140000464601f4ad860f602f2b0abf5b6f00cde0, 0x190ce18e5c4a1b64c9f600642c8018819c1a255ae0c905e002c1dd36780640000464601f4ad860f602d9be561576f3ed7ad6277d00cdca680088b180700001055dbc62601d9187b016cdfed656f5b7d39682f643492c9b36, 0x24c5dc00313075b9ae625768572855800008c4d918620f79b9a468dd2ace3735cc6380643d80000818989b2362258edede0f5571005dcc684c72e5019ac37767507b001958111630c40000231300ec8ec3592d2a0eb735cc, 0x32a00002656034c8ec5dbc6276da7709682f90ccaebed6efc7eb15f834bfcca80012d05d918730e81594a23613244677995000010720a9bd238b8d0740adac8c4c4230c00103b261dc61400004b17732fa00b0f9713ec08d, 0xb0c1eadb57530c654cb95ab9465400004cad6da775bc034c4db25fac86c8ec587328c1d02b294d64624920ec3aa447eb159b50ef430997000012de364bf5af8a36b77e3f58ac95fb5051800004034c8ec35750f59b837195, 0xcdcbfc538a7001d009792f001d105392f0019996bb95c846f4ceb97d91b633e669c49ad5c2ed2717c9f1e673d46e1ccda6a7561e9a76bc5d429e0d5c492ed408b12ff1c81843c2814e0000265604e0699180bb8962cc287c, 0xf545dc0007b62601d91e6e4af729a0177684c71bb8a7c1d8359812f0000132b5b6cdc09c0d07364761ac587a0f8614caf5e9edcc497f6514e7536f95fefcb8ccb9849ea73c53800d4dcb8cb800e8029c53800e8829c53800, 0xb164bed035430b79adfb5715600002354bcd33192aff30a001aeb49c1b6cd9012f0019b92bb38d1a06455800008c4c3d8abd2b729a012fcacc8588a12b0f7d3d5337fb41ec0007b156c8c9797725e0000269501772ae2212, 0xb896fec387a0f84bed05a8692c9acfb27bccc18c2d7511aa08ca856fac625560e2de82ac00004b88c9c3d5759e87489946396fed8ca8009ede478ed3230a000023546af798978000099b81787b62601d91ee6b98c7055b48, 0x3265d9299fb51c7dab8190000103d43464b6a1aa3083373db8e765d6e67c000040f55d67a3f139e66c000046380bc3d80764764ef33206a9a4706e0039865c000046260bc3db64bf56de776436477b3370abd2a02da458b, 0xf9a0eadedc9016c6adf92fb40d75a4e0d02979b00691028000025a0693a56c580b1b563f785bf0f4c19a8b67028cbf00e915995d7d5ebf9e9af89946396fed80a0000082ad8982f0f6d92fd5b79dd90d91dc4017b9ae631c, 0xd9641d00000805190d9305e18b96e560f6d9003b23f547641d5c9cb2e074ad246357540d8196a9332f18f9c1acc8e6601032000025a06bad25a5e0dc02d9f48de30320000231305e1edb25fa00ec8edbceec862ac0cfaa, 0xf33933726013400000207aaebeaf5f19733e5cdf89d89e940c99173001afb6a717bec67c004abeb665c000040320bc0a0620f4c86c3d93cac1ed91873bd8d518412baea7ca7a19b26473d754b7b8201b8bedb8097d855800, 0xdb66a2ba9f28f2fc75f71e89474def0837f468000004db61ea7b021511e54d41a8001a98d41a8001d7d559a80000101787b6462aed035d0320532b313fb5af6e9b21b2601f06b67bf9732925c10c4d26c3873bd85cfb712b, 0xe66819bb25dcd78f381a8487048d000000805190d875d4064178620f595991873aea7c9299d37e312b7a9a8000010178140c495c0387b6462aed035dc320643d321b27959b23130e7707ed5ccd7b7d2e9e0d6cec26fe1a0, 0x3514919be01fb5af6fa5d3c1ad9d84dfdc98271ee1f2faa2c5fd3de397bb7bc4fac6cf20d7b86a6fdd47a8caee8a5225040080002008f51ea00318afe35e00189ee6b98d2d8e601c1adbcd40000080bc0a0624aec86c3d93, 0xb94100001d40320bc0c800d22dc4178000087526622db493b80c800008c8d8982f0f6d92fd014cadcb431019074100ea6439dd691aa4cc028000178140c4c8c55da06921edae81964361ec9e56626d92fd0070e695cd0691, 0xcb2189060b90303dee701bb99601a5e010300000232302977ede7aa3b2c86c9d87081681a4f2dcb21e803873d2abb198a9dc1a189acb6319d806e3fd4696d9d84dfdc99f541242032e188005c0b98d2db7e010c400195b57, 0xc243d575fab0835f6dd0cf2fd0506700001190ddfd40faf380abaea671fa9c315600190a438242ac00004bb978da887b000012de7aae5b964eca0c17373af1b510c40000232302977ede7aa3b2c86c9d87081681a4f2d, 0x53b7bc33d93b0e2ac650000819505580062fa32e633c0ce0000269501762c6d062000011918190296f3d51d9bbe01c39f2d643966c9d870816800c02f0c5a557633153b8343db8115771fea3090cfd0fb712b369b90ef818, 0x30052de7aa3b377d91862194d8ee05d200a830d01cc663682d8b28998d170086200001191b4db7977cd033814361f3729d657950d0000008d36efb172577319e31cbdfc6cd0000640c5ee612b0000100a5bcf54766efb23, 0x15779af382f03000002014b79ea8ecddf00ec8c39dec0f4062db862b07772c78026c6fada8de605e4db00349399680653282efd4b2da0cbf430eba99cf56680e06bef6cfc00c000b0bcf0d000062e4aee660d63832800004, 0x64a8aec3e8c156000023230319b80a5bc670d232b5df00ed9ae631c0c567ed9b2799979ad43510f77bc3386200001191818cdc052de33869177c03b4966168065357b261880000402977ede323f547640c5c5d09cb405a9d, 0x1761d8bd8b1a2cbc3d693b6c01c39d9f2d4d259815368413f0ca55be97703a63e4f0a52188f111eef8278000080632b3230296f337338b16d22ef8070c572855d9f5fecc065593b0ec9431000008ce2c5b2799979ad05a8, 0xc402ec3b1709f729064efbf590c61d754aa6703a1c03587cd4a08f1d9c5e28018001dcabe88f0000100c65664618805e6e0296f19c348bbe13d93cccbcd682d43514562b027800008c8c0c66e0296f19c34868177f2b062, 0xb561cfe1f8feaa5125d8ab000012c6e6e0c5b55a6e95e18b1c02e70b6fd0d91b12b456ada2b2a2dd6779b876097d9a5904e156003b13e00c4002c35be62413c0000402977ede3230e77b00c656cdd6d99c6939dcd22c587a, 0x6ae419f304709105c61ab95a28d9369bf08e003b149c186003991641580000258dce0d37a1dbcb8813f4aaec157a3d9176ef87436c976b866254273135a1c04558000099b9a6dc4b7963402e7058e18b6aef715743464593, 0xba76c33a31b08e00347b22edddac2400000963402e7069b6de7774315611f37338a4561adf04f09cc8eefda2b56c55a2b27a1764ec3d9ddbc85c238000097b27775ee87a3d9176ef8761ac9273ed68b6f304e6576fec38ac, 0xb249cf4ab38bcd9ba8687b6aea76c386764232b465ef66211f385b1ee27cba0a617770585588e78a01c004011ce2ac00004b1a0173834db6e11fbecac0919ba915bcb8813d76695f2bd9ec8e8db3632227323b996899e345, 0xb45436c3b08b0cce3375ecce00534b018398cc44f61711c0500008e0901c8f308e001a3fb89f282c9804700000b68948345bf8060005926e7689a2e70d1ec2023d9dee2a43a0f7b776050000040e6c8c03814b7977c0c586, 0xee224fa0bc57762ac0a00000801ec45920296f097dc4a1b64c56670bccdc9b8dab27d619765ece5ba5bcf03aedd63424701959b54310ca001666ef30f158000025864e6ce2f350db0e052ccf0902800002007b249cef3373, 0x15800002014b7f436f3273b24dc803b71b57eb6fc93eb27619765dfb117b338095e5ba5bcf03aedd63424701959b5431095001648238951f424c4a80000964803d880296f2e212fa1b64ef33716e56af478acce032823895, 0x85839c7d4eb004be170d749fca0c73800e645f87d000e5670873800e8063c65000009e017667008e13e72dbc4aa2540000400f61ac9014b7f43576593bcc9cdb8b72b56256ccdc1d2c2b00a0001587c929c08158003b77a9, 0x13b09792f000e5f870b7cd388c9fbabc76e9b216c870bb49c20bfe2f7aef62f525e001107418d50bbc790600001367656b1f60ecc38a1d22e013b23cdd6f3b28ca441d04a0c6adee0850d78f7990bbc1480dea2f55fc4c, 0x1cfd9c2ec0320c4d8b2755e7d0b8978e700001337656b3095c83062dab63c5c74358f6da7719ae02b84011646e0d45025f92d590c76164001bda2b16a0019bad0daa698ca8b75a2e6e1c4b2000435e3e173cd25fe0a40936, 0x2c80000201464595803802f3b7989b5bcbbfc90aa000009b3991656b1f6db3704f67039d29fb081168b59124e6aa82aeaf89bed6daf5b0666ff8aa52e47df551e61326c0000238a1d39bb86027646b1f2b5b6b796612bece, 0x6a377efcb12ab9c67a0c8681c55000004b119c2c9de66e225f495ee745c67a099781c59000004028c8b2b5b600f620aa005ce011ed15ab4a6d160459dd6462592d57bcca81b8897d25576f7784744590aa000e2b099f921c, 0xee8e1bba84d000013386be32e956de04f6577b83b19fae6137ba775583dd89c6361adde2fb4191ac0000201464595adb4ee00f622f6154b0601738047b456af8c345b3a5928228260c57b59189abb55c9a82b3fc7c721c17, 0x6459bb2b0952a8b8401593b3611c02dabb44d16cea821acc9436c1c62413d9c32b322ccc26ba27e299ee9e0c6361340000409e6459c5935059c2ae5ee0ec135f8bff7b41aaad3fb32105efcb5109a001ee419f03de026e36, 0xb44d15b15b01eccc0268000080519166e09b712dfd87670c56df0140000100a322cdd95803d88bd8254aa2e100564ecd805ce011ed15ab68b67592a821ac136de5df6713507bdbe745c67a0adaa4a13400004bd801ec4014, 0x45d51ae520c6cd748268000097100a007b11eab2b04d6901b43b005b1e13400004224dc2f3076000012d15ab696c9ed04cc0da000025c4f5595ac3dbf02801ec4315b94d0ae636309b63eee712b44d89af0f609a003d5005, 0x64b958ee822b836efd55a06a2caeefd4609a0000201400f622e25bfb0e1359c66eb8a8b836da2697681945e69980638b709030002d0308b44d16d8e96520062fe9cc0300000200510e1daf186d000012df81409b9b8ecdc5, 0xc1a55000327f556ac8900000805003d886961340c66e3b2c8ad00766a9c4188895b943aadedc9650c6ae083ae5b6c59760d1ac1d80064f6e8358007106bc254000040316f2eff330804f83b0000080600a007b1179af1f9d, 0xb30009b8a57b40c498f5ca00400002007b441d80a588696136de164b40c88eeb12b57660013534af729a1340b997cdaf3621ec59000004b7968ac4371b57eb4aa5e027d776f23512c8001aa257b94d09b5340b997cdaf362, 0xb94c61b6d9309a0000201400f622d134b0301343b112b785900132205feb6d03542d57046b177004001a5b22b4095ee53426d4d02e6177be0d6cbb80064582f051cc2ee000025e027d776f23512d4000020072256f32b5ab, 0x58f9c38658d2d5d946b96a001d1b2c5192d4001a133cce85900031200f68ac400268a0512bdca636d09a05cc6bd8283b5f3c1ad88aa00063cd9ec987600001003912b7968ac400268a051a5b22f5b682d8b5404495caa177, 0xa2e6a0d4000e851c8d4000959df5d7c42f0486bc797e1962ca419a0001d54c49a22fc32c5948331e00332e1f19632c005172fc5f80074886a5f8002c7b103ecc8d048605dc0000458f9c0b50fb3232d9f891b57c5a800004, 0x9a000024acefad36f6005ce0e2ba1b2364477474da2b579badb345697676d86182f063cd00d71f05fbc7cbc350b84d7835b3764e62b0640991bc8a86a5025c7c0001460d41a800cd80d41a800d4c6bcd7800ebea9cd7800, 0xf68ac400268a051a584dcdcc8ad05b1e5a0881d73309a0000201400f622d134b004d170c112b781372b5b6b576c2d8d9d9dc25da9954ce5a36cd9645c3731af14a6c6ffa0be432d4c18bbb8ab1bf04748f89d0188c7942, 0x1ef77d8915412773f835759e93dcfb154000d15a5da0b62caf2b022172c44bf342680db6e65f36bc52afe325294003065ca678d96e617e00001026de600f68ac400268a051a5818cdc765915a0b6210195822bbf518b5000, 0xe3e5f849b5eb9ec6d8f706c1af707d9a0a093dfbc7003127eb1b1a870c428bf00080242885000a2f15cd40007ac680d0000741cf4d000000801ec45a2004d140a01809b798a5322b605a8eed9d64a592e6306b579c03d257, 0x68b86026de62d4529911ddb6d6c2ceb2560c592e6154b36b84bf338b78d79ff177e86e2ac68e91f0810314e828463c0100000801ec40140316880104dbcc52991154b36b85a2db02d4776ceb252c9732db6706963deefde0, 0x3b4d09b4795c25c58a166e295a4cf012097ef937b818001caf5394a000bab47b22159db9fbc331f18b0a1000e563e07c00040c46f030f800001003d880040140c014b3008bcede6bce0bc268000080600a007b11689a5802, 0x2352f0b2000cb0550aa0007578ef3367333c55283ed6bc4550003abc7799b3999e72f2b2723504d97b2446d42a8003a272b364508000040281343d007b1000802818bd960ec7f9d5d41c6f3193027ec1b95cca6420ba1cf6, 0x73eab3e8940da0500000400f6200a00200a1343d018cac777479646e6dc2f1813f618ca9976e7ee650a111f2a846b164bc8660080000403195b47807b10050ee84d0f400ac9de6d2c04fd8372c654cbb73f73285087c154, 0xcacc8ac30070316501104db896fec3912cfa0600000464400b4ad8600e062ca5a26976819b84d224764205cabbed50268000096f2e0fad6a8412e55cf680db6fa5f36c61340008765a06000004005a572b322b0d712dfd87, 0x6976819b2a50453319b84db82d1436a900337b0b9b80f33b54368006457f2fe9cc0da0000265664400b4ad8600e05196d94b44d2ed03360440619bf2df54cc8ec840b95756efb656238b5c0b1abc7835b384d00001001695, 0x66fa559158600f6f2e081a00b689a5b36b41801aa1ccb95b89b50140000100101466fa572b322b0c01c0c32db296881134b66c1e80cda054a1340306ddb666e7b792ecbadc0c0000080080a32d00e0632b322d2b61aca5a2, 0xd2ad206880bb16cbee25a26523b9930390000100a002d2a01d9158601762c1c8dade1652d134b65f6c40c00000800b4a807cacc8ac3018b277980a7aa652766ca5a2cfb729a5ddf6a96800a0000099580c5e605f64c01014, 0xc7d3d93de410ec0000201800e0080a03900b68aca337b06d16d8695209b31a004d6b8d7afa06d00001c010140300e58d805b456519bd8368b6759b34b7fd8343b04d0000100a002de00171506e40f6fef332d00a0000266e, 0xca792728e8309a00002018cdc00b4adbcbbecc07b0870000100a0070040601c805b456519bd8368b676d8695208cd9a5e6e0db6f2efb307fc3d843d930da000020f7b78d46e7b6710f836fa6a810e0027787610e0000207a, 0xd2a01c1c805b2968ad584db896fec3f52224cc98ade61ecde2ceede60cd46e794730a6541c80000801c010140300e402da2b296de7769566ecdac1b45b6167436d9b10ec4b665cf6361358f3326b8d7b09dd3bf595721e44, 0x2257fda88a4b97829ff343d50d7db0df400a00002007005a540a5b79dc06337039b0c13c02dbcbbf652d17522257983de7008ed166a3dcb3ae8b8cf41dbca0a0a2eba081407641c8b7e848d8020000100c66e0296de77002, 0x68601400004005621a6912327731a1b6bc1a05000004b0cc8b3704fb796c198656b3ac8c02d9400f8a8372076e17fdbdb367fcb5002800b33bc191d9400e000025866459b827dbcb60cc32b59d6476f80134d6981af676f0, 0xa8e9181c80000961991656b3ac8c02da26e19b827dbcb60cc2df002b10d3767352b98d0db460a7fdaa1b5b5fbff7cdb0018000012c3322cdc13ede5b066195aceb23b7c00802d8869ad3367014bffe74523fe6c3731a8dcb, 0xfe7a426a7d32c2c2ac3b71681400058583c134002f569ba4c90f43cec7b6785d935951c92847000010012f569b61991656b6d9b827dbc6460e4720fd9a808c1c8000080097ab4db0cc8b3704fb78c8fa1e763daa46ec9a2, 0xcdd95827dbc6476f8015b0b3acc002da26e01c40c6f0652c99a6af502f7ff1506ebf00e56d0476b0d4b915c7637aa19de14348143a1e763da9eeece41a641fd2e69d84a0a802800009bb17adbcd276f87208d9cf350a7885, 0x737e170adac4a11d968181c88026a14f0460a96f88f8001280c0000043917ae2a64595adb3239826a47a774d65c03ba97d8d80a800004b7811d7ae93b7dd0c736763da9f2ecd32d3b34415131dbbbdde8818000012c3322, 0x90bb5c238007b0f5c8c84a0000104794f9ce6b2fd047001bdef6d639bf89c1c8000096f277b00be57cf5402a000016c3322cacc8c0101869bbc2c1da265e0600000400b6199166e09f6f349e566476f80159400f8a8372f5, 0x64595801323b10d36c1805d9d689addbe09f9bae63430556f12a8397b9662c7de9d2611c6c05d5d73507141483e5a60e77c51bdd42577608e001d40d3094000025bc4aba4edf14f08f39c25717f6d7e975cd43586405e8e2, 0x1960faa8c0a00005c743959b5b6a73e89e2f63dedf5df1e02504a001d28d684a000012c33230316200100569bb3ad135bb98d0c4e378bd2c8b3704fb7811f6b04a9a8208238003d812a0604a000f58f284a0000100c586, 0xb420518ab30be583b54005000052ff814000cb9ad5cb0940000258664400991818b10d36cc6cebd20173704fb79a4f2b5b6b7d689bc09c6b7731a182a08ee28736761d2a38255d9a6420a68c29deff20283e4c2452890047, 0xdb9adeabd2af17041e705df0948c238000080099c5bcdccd3591656b1fe75b835114972ed1343b98051addb07fcccc0c0006a4d7ad101400001001586b7c13d91b22b7995b37005031621a6eceb0763c23b526e1731a184a, 0x56f37334d64439cc8e56b1f662db6ceb82b1ed0ae108e57892551e6a13eb381f6a424c0a5ab7a37fda9936bf30008b81f0000119c5bc58e5789255109e13c003dc9be13f3c04f001cee4c84f00000946c080e3ec00bedd, 0xb82dc9b9de3428d4ae63436d0db82560c6664b70584763407c0000400ace0015bcdccd36e0ac7644c4b676561cf63cc881803ed32d15b4b14ccee63436d0129ff60c6b8c6eb8847be75840c000b89759a184700001002b38, 0xc7543977c07dea1fc411960a0003a651610400395f4436e1fc0000269b6672b68f3e559f6e24eee30583687b0019b04306d00195827dcb64a2b2d0e960a000187b51b4213c006561594374b5a1094000023380056f37334d, 0xe8639ba5f6ee19eb2b583e9f6ae83d98dd2d0ce808ef4344e891cce07c0030fad30f60000200558ece0015bcdccd36e0818b336486465603f689a604ab98d0c285e36a8beae58477d6dd98d09bc29838e66190f7d0fa5f0c, 0xdcc062c90c869b6672b01fb44d302835ec33eb5b1df958f704255cb6cba3cea03e3e41ef6e24eee30583683e000f72d1408d2c4b239da183edb4b78eaf42aa7eaa6da5c1ec0000467195bd6b63bf36f049802dccd36e0ac7, 0xb44da1b760c03000002002686d36de354bc7eb423dcb634d5ef82146d0d32d103e000010010056716f37334d0316672b0c8b257056381fb44d30250506c6d6daf5cb07cccf005fd6da3e7e4e0a63407c000040040159c5bc, 0xccdbde0103e000020056716f0016e669b7040c3236260c6c90c8b337332b31c63211e8692db42d319760ac18731b76010300000200567000ade6e669b70563818b24322cce5603f779aa365bc77301f32525a129a632e, 0x96f189802fb5af74d5d609400002321e5a0159c7add1e060340c8674009a6b4cb838043e65a66745371bdc3bc7ca9fbde397de31b3c870ddd423f747761142950a4ca11c004011fe11c00594b44d301f000b336c5a2031, 0x790e1bbaf740a032854bf1776174188000301a06400500407c1883ecac11c0f800009a3c02818674ce2de2c7004c84239630941f28a3dc3bd4fdef1cbef18d9e4386eebdd0280ca152fc5dd85d08e000f9771a1411428000, 0x1942a4712600a6fc1d93bba1e68c76774eea2efbb5a11a0c22381944431242380000817436bf182db5b7e24ea41a5a39a2f917d70238000080159c656f5ba3f96818674b1c013210941f32d514dc6f70ef53f7bc72fbc636, 0xdc7860238e6eddcc43d85da641b7b287219448fd13ddf1e0c40076e1cda3fb588e959b58f3035a373383d8000080140c0680636899ab38005651a6dc165f8632b7ade5b96b7187cbd3a3c0f8c83a9649639de3e411fb888e, 0xd4788dc398ee54ce52cb2c08e549695e8d535837bee77981c800323b244fdd5e3b74ce5f870b7cd39996be2474790839ac749b9b8a9690086890238000080603400558ece001656e5ba3fd6831b29689a6b35bd37072d32f, 0xc76e99cbf0e16f9a7332d7c48e8c39b23d4788dc398e44810c2e592b0dca91ae228173250d872dcd7014d14058e11f375c66b0fd26c54dacc6b2fa8430006789fbabc76e99cbf0e16f9a7332d7c48e8c2185c64764ac3073, 0x5a81cb4d610c914e997883c02ccc3dc16e0493e900d00a0e1bba77508e002d888382c2c9df07b000c4d8e6bd0e40000259200a06001031b32d352e868b28bd6dbac7671db91670ceca10e990470007d4218430006789fbab, 0x67281ecb6665ae627597008a7317739fe7e15385fdbcb20c48355da7f67cc280004401cd91ae3b3210c218000080159c5bc0301a001031b32d36ca3130e76492eaf5b6f3b8641d4674b1fd6dfac8811dee1f21c9dc4125cb, 0xd1bc1518e994862c99392272ab2a3850ec81ffc7821001d103f87f000034e7bf0e1c2df34e2374d90b64385da4e1074c4217f6f18906abb4fecf987f001bd82805000117c28050001d1028050000034e7932b2962196592, 0xa1ac8c48a53aaefbeb0be164187c205ae68140004160f693bbdd200a00000259f666ce2de2c76b8326fa69aae210c218006b826afa04300001053827c3a399c50b8cdcb1d2be56b6c4ec65220283bdc10843b2881c0bb2c, 0xb78b1c015921901a0ea01f063665a6af5b2897439b1308f67d7f821666998ef0e4b63894125cb5a8c8021e19bfed502855c1937d34d5c7ae217c0f8007b97eafa170515a157c05f849f593705f000214280500016c712db7, 0x860a0006c91fa37d70d820d5001f191782f7e73c534a5610c0071862410cc48f4df9768e00478000a0140009560a014000cd60a01400074135423800e314fd4278b086000026951c8d36ca077f680c40000400a0619d338, 0x86000d378132888456eb743d480218000096f1a88a4b97831ff343ae2d79ae5f4062000026956756f18966e58e95f2b5b69dcd3410d943bc391038170dcfc6e58315c20a03e479d344e18ded426176b220280000a36eef7, 0x8c8f372c74af95adb028bd760f786ceb1e01c3e5a2b56cbd955b0086e287361d2763a465220e82506356f754486bc7ca4799f04eb62605000002335d2ad319d4eeb78779f8c65dac4e018da15c210f02e436a77e6fd363, 0x1157fead3c50282aafd0140000100f8026460619165600ace021ef007cceae0da265fb399a807b1e77963db006368570d980503602e87cbd36db6e0ca1c4eca0a0bd9f9c0b72baf885e2c23800644009a6af5c540a021800, 0x6541740a73129ae2baf0e920c188b773712e22bc54184dc01c0000403ec8802b3803010ee0b23cadbc2d132fb616601405db56ca99a80207d63f67007b78c499d2c73bc36018847ab80500a0000297bbc4692c0a05000097, 0xcb36ef37684074c880128bb99c41b462ee168758d028000c8ac3599673cb40365903e00003e6e645648012736e40eaca72d69b6640c000b2962196014000010028026700600fb2364595821807de170767598b1f6ac3e028, 0x3b2016d103e42813e868a4b97c2da1b1ab98d6f0660a6620c40000400f9b991002d1fdbab80e6b240bd697be06232910048f441744413705a4681680000964bdf2d2ebde48a685da37f0fc54330bc4de5e831000012f1f2d, 0x82c238a62601649d02efb677d2de85702b4a69968d1006200002007cdcc880168fedd5c00c34d03f666f1f2dcb20eadd83151773388368c5dc2d0eb1a0620000200269a01f37322b33cb72cdbbd1fdbab803a03178c0f82d, 0x64564802802028d36ccf2dcb3a12dd81803f78c145a207c13c18dffa1a292e5f0b686c6ae660a6b60500000400f9b99100200b6480a34db33cb72cdbbd08062f181f0500f827aa5b440e8189f2bd3a3ce633112a27b0bdf8, 0x2d03902380000805003e6e645648ec805004d36cc8cee5ba101d01f6500a14edccbc60c41400069bcb72cdbb686062d1321620c67885f26a3c6ed0b316b58301880069bcb72cdbb6998344adf2e12d46d081800001003e6e, 0x63dbc72770d1608c240005ebd0d161eda8e790188003b2c89a834db0d78eccf2dd09964035bb090c6818dcc19d689a60186b63e70660a66206000350644d36ccf2dcb364ac35d8ba8dd18cdd7b44cada660ebfe73024000, 0xc8952af8b501a0000486c77e2dbceec876f19105f54b682d43065f17fcce33140172831000aea1e8281679e978ef48e239e7cd4c1fe0bd3402f800e2aac82f0005ea058b3f43e387b4ca4f50a00019168fb256657aaa5, 0x644bd472050ee3a2c11862001b9ade5c0644122ee722d82bd5b360db94cc6d02a50a00c472771d1608c24000b81b9b47ea06c76defc4eec861203d062ebd3dbd66410d01438e5e932888456cf5111c9b7e532186f34b0048, 0x4f5cbfc485f0016f2c45c0d40d8ef9062b0d665a233bc156c598862000d8efc5b79dd90da5575b416c5693442f2de300de382c1857c085338714f9bf30c40000c588b8171b733220c577067363b6f666fc4ee0bf90c2f800, 0xb0d72a7b27c2b390431000edcc8b47b085a493702e01c95254e654739f7f1f98610d0002e03626f7c8ad8ea00c4000ec818b8d6214e848b81b999168f7b9dbc2f862bb9c897a8e46cd7284034ab40c23c624dc0a96b6eeb7, 0x566120001d9644062e35c0b10a742405f0c41a028031030003a18ceb321e9a571cb62651863783193e4340000be062c429db8171b731d964418af1ddc19d6657c7ac0f53db20862000c88240c2e87703732f56887b431068, 0x96fdc2fbb017478521f00b6e12c0065815c17c005e9e86766dedc2014c47d687cd28ce7ccdca3a0c013dcf5c83b5805000e86060ecaf53da0c67a8503296f6f4792623eb51033911172824300d3a120006a60901200075f, 0xe86029161ed49b51f2504800001002807cdcc8ac902804eca2e07d3028a74016a019cbd423f430148b0f6a4da8f9280c000030c88245e3bd202825d86b32ce796806cb20280076e7156519168f0f53db8e1949ebb537e4ed, 0x2801f37322b2476402802030ce59d5bcf5a1c8b1dd1bac07c7933b5eb7c5aa736688a94188e40480600002800f9b99159200a00813b280316657a8481c9dc440023d160600000400401f373220316657a805b240a013b28, 0x42801c0000400401403e6e3b3a3d915920280a00c32c6e4dcc13ee653b702e30176b01bafc6cbbe4c4048b52b6f6644259d9dcced90344c8984aec214bff92016b313e4393b88810f607c72bc900a003328e803e00002028, 0xdcc01401014cad9bb1a348b17968173cbcba56ae5a0cd9597c0380000801ec432304fb9ae0002f54a74ecdc6b940b85cb58d976a1a9014000012c432304fb9ae020700a0099c301cdc0b94eecbd40d4ac7d9db50d1266373]
private def sub_c_0_11 : List Nat := [0xcb084c16800b17ce80c005d98c4bec340be60a00074003e07c0065816c07c000040040174a2551c006000656e5beab42381172c440b80000881ef1ef00a2c980d81400001103dc0dcc01ef1ddc6a401c0000400f62191827, 0xc00086f502858e263b2db04c00b613af0106084006581500b400004cdd6f7d682800001001005d29b4403021042000028070280099cf521e005ec5f3ac541b80c01f0517c98d82db957cd80076030003a3d1705a0b400730, 0x700000200203a068176560940b8000040420140381465810ed4656e5a0e01880000801c013260300741081a05d958250210000102bd8b05c0000200200ec980c01d6e01c40281440fa5196043b400d861283c3b7fdbce17, 0xc69a372d06e1dd976e595ab94c4818e5fd940d8000766000c400004004074188570359b9a40a7034000020070620b83e00203a15c0d5bc0420140a2070701c8370ee5a856a8a321b940db9b373c4a068005bcf5a06989de1, 0x5b3c1782f9a8e7900a80000801ef459464600802e94602057375c6d080bd62f52e5bafd660140000100280240e01c0a021034ce40c036645eab2cf2d1661fad42c530401c0000400e0680c3376720840281440e00b2b66e, 0x4c06529c81500001003d9464600802e94bd57a00a5bc04e0a189963bc3661a4353296b1c0a9de1c94d1f8911da8be65b93834c050000040280a003d946476f0b1b4858e842cc313bc209c0101dbd00174a743c3a7b49dfcf, 0x5965095a81a000cd5a4e010300000200200ba5013814da39b81d72d00c01eca32305f332d40150153d8af93b02a0000201400a01eca323005a5013ed1cdc0be665a069385d9a83ae5b6a0035753bcfc57415f0a059e7a5e9, 0xb28c8c0a806075cb40c5b165f804e65bc627eb6fd019b6f3bb221d9c136800e872bad7467b13bad8029733540357a47933bbe2068000070040174a01a043b527cced284068007433cd8630c98c0420000380200ba50f24f5, 0xc0206aba9de3e4fc4a456c5cc47410d8fbd20a0712635314e416806000a141682d001c551382d0000140a57500f65039802d29f5b75194d6eb6de64e3d580a0000140040174a016048084000040040174a027029b4737007, 0x14e1caeb341b94c8c0c82705c1f189873d295d7d5ebee06a51e40150302a4a33213974fc0c0007c51700c000715de00a80000801eca5bc62609c0101d0281cd91805d29b4737006075eb40c87ce5b7eae8db702a062d8b2f, 0xe867b726de9e7db500d000cad6d80c00000c01eca32300b62c0d81702e0000201400f65039b230040174a01d04e018170a70f8063af731a29dbbcccf6b6fb57dd380efc4a7b064d9780180000400c0140101d00f652de014, 0x9edd0c03007b281cd91802d29eabb71d9cb372b96db7037d4b9898403bbd76a9ed2297a40e800dabafbdd3802532f2997607a00740001400b703733660637440d800e879b80c693cedaacc56ac0341f69976079a06800004, 0xf547672cdcae5b6dc1081bea4618135d16238f8108000080740b8060040174a3375d4e38463cb0417a53d0e20420000201700c05003d940e6c8c01005d29d0e7b01a03acdd751da92af2fccde907fb525081d00001002814, 0xb281cd91a550e8a505e8180adac8c48170040174a014aea618136561a2cbc2a854b9656a9fbf064090026d1510210b07d00660d2442bbe1e37ef1a9d5b1ff58af828000cdc460260000100281403b5d40b80600f65001694, 0x2801eca00200ba500b81daea0872b66e031a4d2acee30c1583a189d640a3730274b57e3219d5fad068afda702e0000209604e0b7735dc2ed718a3faa04e0000258804f640097b02ed7a2e332705a0000e8060439bb49807, 0x6c624719df8798062956ac7a3108c80aa7905ec0e800008f70030176719b803d94672a77735c002800802e9404c09efc6cb122061f1ed52e9003be01deea055c301f03a0000fe3603e001eb1fd03a0033c11733806000006, 0xe5e16fc4de903a000010050280180bb3903bc234a0204f40859c659e5a01eca323cdc066d458f2cc09c0000402c38af48210000100301767196796db7cdc7c802814aeace7735c000f65039802d2807454816bd37738d0e2, 0x3b3b98125f267784afc3230336de77644c93a0f282663e41cd2d166d6f680616ae6938001380000c05d9c66e02801449583042000020050295d5ee007b28c8c030176719b80cb39005a500ef080409e810a5ad6ff5813f84, 0x4ebb0a401bba20a0ca26dd6e8853ec96849e2440cc30c2be1f999c3860600002700c05d9c80200ba500a338cdc01eca29d03a08423ea0fac0a014000e8b0ac1400000e0741080200c05d9c805d280519c66eb28a7423ea0, 0xc0006c0058bb40ca00e800008934865a8d82be3d66410360000a0050040741081802c0600000602ece401005d280519c66e00f6514e81d04211f505b79dd70048d75646067731d90e6092fc5f203075d9de12c8992741e50, 0x4877bfea1dc3617616e82704e0039857c04e0000201800c05d9c66e00f6519ca9ddccc8c0101bd41b048632849a0280d800008084028140313d8030176719b803d94672a77735c064600b4a01b0140bd9401d1856a1a4a66, 0x64a291ade0a014000030176719b80c76ee8601eca32300a0500cb390e600b4a0213da06e4ae4a39f51e7abf30c209eceda8688ca15281b0000180bb39004063a18213da0174a01b92bbd7250149ecce337007b28a77736a0, 0xcdc063b774300f651918050280659c873005a50f6c95c9473ea3cf57e6186ceda8688ca1528210000100301767006f2cf2d00a0500c4f6cdc01eca33953bb9ae0323005a52ee58ff599057c00a05eca2d00c2662d2700601, 0xe00001005d2801eca3230e6050030176719b80c818e87db80d80a3da0878456c04e790e7d477e00180000400c05d9c66e031db803d94672a777307364600802e949ea934863f7d82187505a804e0000301767006f2cf2d, 0x8bbc5c0bec4cf6fe3d35daf5c7cd101ae02e00002006b2161194207f837a3a1d94b25680616c5692c87005a840805c00743e960500000400d64103d94012bd6cd3216490d2578070f40280000400d66adfe8cb09642e29c1, 0xd99b2831ba2baa1a381e5a06c0000403001ac8207b29613a93f0aaa162b4f6a561d800c80000801ac8207b29613623fca456fba93f803000002006b2081fa1d940127b67afc1bd0752c21d13c951c5c38a670ce479dc0, 0x700ac3d7532ec061caf5590300000274300d64103d940127b7a7d843c93d6a39d1f82752f457902e062c301603206f49edfaaab55c06dd561567b0017000012c3006b2081eca009b8006ee534168175eec2ea868c66ea01b, 0xb2081eca00902c0600df5202fd0cf6f4f04e16219b80079b54a29d403262b72c0dd6f0424104c05000002006b09d4ac8207b29d3fd702130e57958019ec1b55e802700028cfaa1b04200002006b2081eca74fb09a4f6fad5, 0xb28026c201603006fa9028a6551c17fae5600840c0000096180359040f65004816e87d3c2c4337000f36aaaa28a7535598adcbcf8176b79b941ac59a62bf2a2ceb08688b13004a7eb20bc003ce9041301700000801ac2586, 0xb7cc518b7cd06d3476eef7798060006bedaaf301b0000099ec037a6f5c8815859040f7a20d5bd6a6be41469d05e00353028050003afa990500000201700d64103818bd106969684e5b62ed415f0300000258602e01ac8207, 0x3600e80000400d6100c339b80bb2c8328602ce00ba07b2802417cf6ad9680616c5693a3190dd15a96a2e3a66f58be3006416a60e0006586f80bc0000402fd0c0359040f650049ed1cd6100c67bf4deb9102b0ad3e3c17816, 0x801ac20186737017638a1e76419433802fd0d03d940127b47374f9dd2bd9267bf4d379fc2b0ad3e3c6a064075f3f4edf5c867cc214a4268f3817059e04ee40b8001cc65110ca4084000735c9ba24cdb1c17be26b0f79c4, 0xd64103d94013d3ec2017b34c859243495f6ff46695b17cc403cf60314caa3d125813b4afda8610b486ec7a3a8886a7a9ea880bb8101700145c1702e001d0a3702e001d10208180000100303895e05f3dfa6441eb80b800, 0x6000c0000400c0280be56cdd612c8327b3ecc2d7ae7b2369d9c014e8681eca00995e00e1a58b9ec57c171ed4ccd10f24f5f20650a151f56aa38018000080500359040f65004d84b7fa300c731a8f44a76ac005c00002014, 0x82f67e57b499ec1e998676d2600fa1f4f3db8d40d56902f3ac3030006e05c000e63f2702677bb35e05c00004cdc01ac259064f67d9865640f65004d9a0600280000400d64103d9401361005017cad9b993d9f66000d9259a, 0xb2281eca009c68ce005324b1796b2ebf982f2be7b07ab3e7533b003029d3e4a81801654f98d32a8f6feb4cbf5614498b9fe5b6b02a212557206000004cac01ac2590cdcc9d72d9140f65004e346700299258bcb5975fce61, 0xd26c9ec5d55d577a0c1858ad21ea992b00340014298e030000020e6e8601ac8207b28027a7d84cad9b99c693cecc9ec8d9f6616bc0532495ed240bdec030138f393dd575a7ddcce35e05c0000402f95803584b219b993ae5, 0xe00002006b2081eca59a6492bd90dece86027a78181fc1389e81a05d716e300b030000022d002e00c0359040f653a7d840f587810f002bd4005e83f75c6682c3d05614c817000008b400359040f651924af64205ec2338, 0xa6551f98d00deb2ff7bb809c1eb8c500b0000134af1db160680000400d64103d94b34c92578070f4062f6003170e2804d84b81a324ae4abbe746a3f17126f1a3210101600002006b2081eca59a648c86c25e800ec9c05dc6, 0x2e00c0c5e805c0f17cce09d670c0c000009612c85bddc796993f2dbd165f3802e000012c27526732bfa1cf6a652ff7bb809c1eb8c50180000100b803e8601ac8207b28026c259a642c925781800e1ea7b00bd2bd480d58b, 0x9cc403584ea4ce657f43b2081eca0090167b57a8170300de7b01904e6282c40d03000002006b09d4ba1d9040f6500480b3dabd40b803bd07041e5bd9c00b8e18370013adfd86005c0000274300d64103d9401202cf6af5, 0x16bd7a19ed9eb51c5c38ae9f612f55e8e2edc44bf978c831476e6a758fdfbed695600dc00004e6201ac27526732bfa1d9040f6500480b3dabd40b803e9e7900c6f5daa7468038044005ab72b0bd04f372d696e2fdc0b000, 0x700fcc3a818000010034afe8764103d9401202cf6af502fd3ec2339b1605aa38270313d7e09d4bd15e67b01902c00002006b2081eca009a8f613a933995fd0c059ed5ea05f6a9d17000de7b02704e00002006b2081eca009, 0xc9551f6aebeb8005fa7cee03077013819c8655e95c17b50be00c00000801ac8207b2802405af5e867b6c200392a7467ae4aa8fb575f5c0e9e77010f00032ac0ead2befaf424b07529ca7c138003ea8ec0c800009612c8058, 0x9eb3d80c328b51680613060c2d270079707877010987560ae14fa2902c0000274300d64103d9401202cf68035ea05a4aed5debd3c0c6acdcb28c0c00000801a57816b09d0ec8207b28024059ed006bd64ae76b8d3d8e8cf5, 0xe5b2bfa18093dabd40bd846e37a27b7aec3d0cfb007dcb2e056c827b9573db5310b1d3c3e7831000d901882700001257d84b20ca362da00300000200695fd0ec8207b28024059ed5ea05c018e6b0805a4ae4acec746a3dc6, 0x167b57af4f95e05990ea50636801bc90071ab04bfc1c593d4ab0160000100359040f7a1a5349b65805bd0380000100359040f6500b6a564202ed00c2b64de9bce0112ff05fb8370000100300bb2081eca01664206352a43, 0x2d9efa1806b2081eca0090167b57a803e9f610e8d799c00c40000400d64103d9401202d7a81702d9efd37ae440ac3c7d69e867b47358464edc44bfc19ebe5de72299480bedeb535f20a34e828000013a1806b2081eca009, 0x4602c0000400d64103d94013d3ec274300605c05af53da05b3dfa6f5c88158569f1e0a0ea5e89ec0c67a837651ea2df31462c566fd69d52c00c000e60852901b837000012c25902687f9e74bf0ea0d81b8000080a0ea017, 0x2166405522288c05c0000401600c0359040f65004caf6496697af290159efdb8e47b8034ea604df9a4beb72ff080580000400d64103d9401200e57b24b343917a80a7b961194157b7cc518b5faf9a5c0acfd64948a17ba98, 0x13668725840473500bb397f1703c480b5ebca73dfb7e30f73a7deee5e1d4b5c982bc03a953cdfa01b366bdfbb45fc0700000801ac8207b2802401f890472bd9259a1c8029ee584b7cc518b5faf9abdf5f6dde07adf9797f, 0x5ebca7a7d73dfc313e870276005c0000401601ac8207b2802401caf6496687202301c75349097bdc0380000400d64103d9401200fc4caf649668722f57b96100bb3901c9292d4982900380000400d64103d9495ec9005003, 0x63bf2f54c1ae605c990310000100359012e00d03d940132bd9259a5ea393eb01601dca40567bf6ef70fc72f26805f6a5ea353dd3ba97d70c0a06e031000e6e3e0280000100b00b00d2bec8207b28c900567b01200ecd0e4, 0x637a001d940132bd9259a5ea393eb016017ca40567bf6fd3ec2113982056b9efe03e310997d0e05dd80b8610ea0b22ac4355b4fdd77031ea3552d0170000100b00b00601ac8207b2802657b24b34bd79480acf7edc72097, 0xc02dedbd5b20740000200300d64103d94012c92cd2f5e5202b3dfb76f27a586ce90740000200300d64103d940132bd9259a5ea393eb3dc02fcbfc2031bd002f9480acf7eded0e25bfd7f5873793d33a41b80000801ac8207, 0x3d3c81fd7d0dfc6a7ba7752fa0a00b80000801ac8207b292bd92009b3400d7a8e4facf700bf2ff0802c1883abfcd12d90162d77a00758466570016c9862cd6daf6ddb7c489ce27a5a8bb02080000801ac8207bd16519203a, 0x329d3d1401615bc9a9000e531a4af4729f6ef71a26257f4763e80bcdfc29a60dbe6738ce4c0310000100b00e01600c0359040f65004caf6496697af290159efdb8e47b9f5818de802fcbfc213406e3781d5fe6896c820e01, 0x800c0359040f65004caf6496697af290159efdb817d257a0f4994e9e8a00b0ade4c0394c03a01761147b30e400c6ff618206186d0d7b795f40708cb9fe0c40000400d2bec8207b28c900567b01200ecd0e4b0805d252f5, 0x40e00c075940132bd9259a5ea05d14298d240e8ca00be520c2d96a56897f881861af602c0000400d6410380301d65004caf6496697a817450a634903abd00585680be5202b3dfb73d20c674db20cc385a23cabfc18418800, 0x895a94366f58690000b00000802c0359040f65004af50f401c0700000800c0359040f65004f4fb092bd9259a014bd47267b02c05cca24ad248a05683ae4d48018e01016ccae002d62d6f99c2ec9bcb507500b00001003590, 0x1c8bd794f4f5a1bfa3dfd0e04eb81680000801ac8207b2802401d9a1c8bd6c2018b40dc4abde8c02cc8b301b02e00002006b2081eca009007668722f501402fa7d84671a4d2ab273037a2e002d4b5b12bafb730fb94e2c04, 0xc2e0582c67b0316800bb71d2695700d1c13dc014a3be1e20580000400d64103d9401200ecd0e45ea02805bdcb080580bf29d89edef55e8b8c4576a371d25d4b9782dd625af020160000100359040f6519200acf602401d9a, 0x82da9450d8b611f5925228a40a63845edd9205c0000400d64103d9401200ecd0e45ea02805f4f0b19eed04166e255f80187d657a1df1d5aebf585f308f136862101702e002008fc02e0000200a00d66801d9040f653a7d84, 0x6f700359040f652c2729d899efdbdeab8c4576a752e5e0b4b582d0000100359040f65004d9a5ea0280580302ca3f90017d897a1b889742a0580000402e01ac8207b2802401d9a1c8bd40500bb08062d0371bd15d7db987, 0x7b8027a78e418499beb7842bfcbcbe3ed6040cd270b23300c7575200b00cc0070030faca220310000100580300d64103d94013d3ec259a014bd4720169200e081b276e3a484be04fac37816da8d4aef75770002c0000200b, 0x4f4714360239ee0a00000400601ac22a8b21a484bb7177016103d94fa1bfb8bbdc01267e256f517aec81184588bdd150f755300a1c30dc05000002006b2081eca016648dc6d0379c2ec86c2331b16dead42a812e00f4900b, 0x51c00c395ef6e161de8375282f476838559c5feb5002be0a0003e28a40e00000400601ac2752e100812d27a1c40dc0000401601ac8207b28c8592371b5000f495ecd6201ec5d8455025c04bb80b1edc14752e10082e068c, 0x803801806b2081eca026b7ec5d1d2db22210c000e255910821000009612c858b03acc420800009612c83286636801c000cdd67d980330000100359040f6500b321649611b8da066362ed42a812e00f4900be9e0cef66b1, 0x64810407028bd0750058037b8026c2026b7fa318b82412dd48c0b3282f9bb00b7951fc82d04162e13bc6ddca132281a0711b9209000004bd801ac8207b2805990b2408202c0180e0517a2baf4fe00627597b708410c21800, 0xaeb7b0120e255811eca016642c902080932e0dc219d4e316128e7d0895bd45ef21542a60b89b99b63781200000803801806b2081eca74fa55ab22104508e00200be208a114006c7b343482280000810c0359040f6500b321, 0x100359040f6500b324b4010c04838048c86d8b440063902080e0507528e6b749ff5a0b308e418002180000801ac8207b28024018166480e0120e4642104070283a9613a97082cc10c0000401600c0359040e038145e8, 0xcf98f1c5ba4cd3b4dc2db7da5b964901304a07a5e11613a1200001ee0b6ac0f00032846e4717126548f3367919a0f71da34d5ee8718395721a1c9fe29ce24a0cf49301e826c9422a34184d52ffbcba3f1b92eb4d2f370848, 0x900700034f6a1642f601cd1faef2b5b6979b940e0002e246cca39727fc3b643ab16f8ef34ba607788dc2e42e09b49a78899241210304a0006508dc8e2e212339ad733ce57126a372e4ff21234d6aa4b93ec8c44ead1a83b, 0x7bbf0d2cfd90590c2304a022e25ca17869e33e48ec771a2c8e70dc881681a580f000e68d984a00075169206d8612000194a464c88d97191c12b1c99ec859cf87b9574c3341e99dce38ef4392892603d04af603946949846, 0x9fba1c9fe29c86e436a717e1a67b7d417cf9b6787c8e904be119ebb094e9467b8d16a371c447c3e8aca6101c0006529181c01a750242d2c8581361efd72ae9b38ad7c76eac07e8727f8a74470d25067b7d6d992723839f4f, 0x40fb4ef401eb6fcba5e6e501e000ca01c2365c41e99e72e4ff876c87562df1de6974c0ef11b85c85b490349203800339e9f07a0f400194a46b4806848c09b0f21207dfae55d35945af8ec39f4fcf23341ebab34babdcf630, 0x2cc92d0321b620241c0241c8104ea6b749ff585f01c0b52441280072e67b8799dc539e9a7155df56817fa2e038000ca00f0387508d97191c0f4cf39727fc3b643ab16f8ef34e6674c0ef11b855ae097216d2c49249c5ba3, 0x40f6500480302cc901c0241c802c07028bd15d7eb4c34500f40000400d64103d9401200c0b3240700907232108202c07028bd15d7a7fb7a41ab2f6c8b07600002006b2081eca74f00603805828bd15d6c2033086163dbeac, 0xc00a3d983026645980d8160000100359040f650048166480e012321b62d12d058401c0a0198031c802ef45753a9d3c21fd00b1edf7f6ac01e0941dc4af12168d303d038c22414a7c008a056ace893dd0be82500001003590, 0x13d3f80189d64757eb0e40857b012800610c1ad402400001007006b2081c140166f2deb008160000100358401c0a019d9040f6500480302cc901c0241c97a0ea321016f73a7db1b40d1012987e01ac8eafd617c0718405a, 0xb28026c21d4bd00eabab49b3f805bd8b1b6580190daf13809012828fac65125228504a62d422a651312c5ae665e9681400000803801806b2081eca009e329854c02c4504d1eac13254162930280000100700300d64103d94, 0xf09cbc8a97c0778679a3edde29385919810619418c10fa0163dbd20945ab0afac3b17200a403b00001003016b2081eca03a6436bc01828d24f71bc1796040ec0000402c02c0359ab64d281d0000080580700b00601ac8207, 0xb08c9f37097771f402c4809feb0c2180000801ac8207b280e99203b01200c725ec558038058286e2c86d4692d63c67a7989de80f40000400601ac820701c0a3497d602d6501d321b5f61193e6e12edc405bdc013d3c125a8, 0x50c9db8e9212f9b81d321b5ec92d403b1c9c6530dec00fac55634908f85c1ebb8087f402c483dfcb2c0380000802c0359040f65004803074c901d8e400ed270bf5c02cc86d792a01c0a1b8da8d257b358f1955811d30997, 0x40f651925a0650c840e816b5e00e8e4160f00e80000405003801806b2081eca324e5202bdbe7b05a0000200701c02c01806b2081ec2575bd57a36b3276e3a4b375a0d620b7020280000100b00e01600c0359040f65004d84, 0xb40dc4ea58465005990daf007c600483afa00ee87c4ab4fbd45eac388b8671aaa16f0c33e30479b65c41d80000801ac820700f681b8de83a96119400e01600eca74ffa0162257b734dab27f4910380ec0000400d642c2007, 0xb2001ed03713a96119400e00681eca74ffa0162257b734cb0f564a70860000200700d64103d9464968184371bd002c0181cb08ca00b321b5e027375a7d261868e3edfa020e256f517aec81e800009e580359000e81eca324, 0x1c00c04f52e105981e80000801ac800740f651925a06e27500183b3288a056c490760000279600d64103807b28c92d0371bd0752c23286420740b5af01c02c01809076984bcfd6c320701e843a39d4b8416607600002006, 0x40f650048e45597b02380000801ac820700f651925a06e37a2c232802cc86d780e01600f8c00932892914298038c226d8e4c6ad101ed1cfa010e255a758618687c7d3301180000400d64003a07b28c92d03713a96119081d, 0xb40dc4ea1a6bd005990daf01c02c01809fad4240e308e2f7b31ab442fab0c2584b00109a5c84b0000100359040e01eca324b40dc6f4584650c840e816b5e03801f187b9afb6ea5549f34a5fb02036cbc2400000800c03590, 0xf13c65151f804c2f81e8e34948a364d1cc6ad10b5fd008712ad3ac350543e2699804600002006b2081c03d94649681b8de8b08ca19081d01c02c0183b08c11feb02607a0702451cfa012e2503b0000100359000e81eca324, 0x9220ec0000400d64103807b40dc6f459a0316500b009061a94018e401d6128e520ea5a4c0d83b0000100700300d64103d94e9f1cf567b704c0000200702c03801f1800d64103d9401361190b24b5e076d03286e27501d823, 0x30dc4abde80374735ba4efad2440e0180000100359040e01ed0371bd16500495700639007584ea5a4cb301b0360000200602c08ecd59040f6500483004d8d40500701c00fdbfa73976800a95703fddbbaf7c3100ef5ba4e, 0x46c09c9320c862da821860bdf4ae9725c08600318b040860000200e01601ac8207b28c936200a0760000200700d612c83276e39bad067b0460000200702c0380580300d64103d9401208ecd00a0603931aea504c0ef3dda0, 0xf6e08ef403bb40ca01e81bb341200000400d64103d94e9fac8c4f0005000c048e40857b02300000801ac858400e81c0180e051653a7989f6e08ef403bb40ca0ea0252bc02c04e56cdd8d2d3ae503ba4f2d15fcbafe60be61, 0x86162f403b04a01c0581ce00059ee0f1864efa39daf1380c9810313300700000400603814006b2081eca74f030627db8233a80940380bbd00700b3dcc31865bc17960412c0000408c01ac858400e81c0180e051653a7989, 0xd6410c237b7cf608ed01d43aa2f82d61827448c788310380000202800e03801806b2081eca74fb0806380189d65edc119d4bd00eed0328086160241d552812c0e0180000100180e05001ac8207b29d3c0c189f6e08cea0ec, 0xe9f668050301c98d40dea504ca5380702a380d9275f602f43c60053ee98042900a0000100e0bde0601c0700300d64103d94b096819444afa14700dd9abd8c841b81d0380000201805001c0700300d64103d94013d3f80189, 0x1206001816014c86d785a00e0b6d03713a803ba7f00313ac8231d517c06c0000400d64103d9401206001816014c86d785a00e0b6d03713a803b5b99717c05c0000400d6400382db40dc6c23280380a00b00e00681eca009, 0xb40ca0018090394701d03d4c20700000402e01ac8207b280240c00302c02990daf0b401c16d8403a5c8955a06500701400ee9ff402c44af6f28b7aeac58722f0ce3508ecba15548b7f05c559c08b40700000400d64103d94, 0xc918200180000801ac8207b280280382db40dc59081b038b96f4009b080771a66ecb5975fc817d2600d9400bcc209c935ca6d5c898bc1703005ad785a3a80385f1514da0380000402e0180b59040f65005321b5f6100382d, 0x1200002804b0801c000050096400300000600802b5000a00002006b2161103d94e9e026770030160580382db40ca1b89d4bd002990daf03a05c0d81ccdd8d172e93cb54732efd07f312a0be61c8809ee536a01c98687ac3, 0x56c0380000401a7536b3715a53d0068000086500580d3a9b59b8ad29e802c0019415a8840100b00000c010e4152d42f5ed61c51240100000800af60013720080000300801472350b2f2bf2b67bf4fedc0500000800ef4a69, 0xdec00c187f4f12b72bdeb6f1c34b01b00001002fb7f701600c00000e018028036500b15080e8ecd4000cb6ce00380071898736d8401700001c03005006ca0712acdac008162a101ced7db670002d423b20217a058004ab, 0x1c037b0cdcce349b273a96aec8d9f1d8c9175da06920340000400c01403803dac02800e70b3438b8d2acf60f7005b286e20340b0ec02e0b15093401d1146f6f5daa06f2b66eb2367c19dafd2698da2bac60416805800, 0x1402c014c39b63780580000c01402003017b5805001ce1669567b07b80b1143b596c37806816c084d40c187f4eee257da00b0d2efda60a4cc08ad80b000018028040068a0167b02683100c187f4e50e57da07bcd2ed1016, 0x7e61d41b3f002c0000300500800c058e2559b5bd8718b340066d8de02c0625787a04406ed8af14c2d169c816000018018050f408bd834b5e754e9ca614616bc0d80000dec1922e180d1c00c0008039b45781600038b6b718, 0xcb303addf800d2095f1826000fc8b0825000019147b07b9203d0f022696941180000a01003806b2f958091d4b4ac9e772eec8604322e49c8e0700000500801c0300b1c5b580b2f5d2965e57e56e5be9cbd4c80bb4a90c79c, 0x1c565f2b7a702ca8416694e5a5e82ebf3f393176aef50859ec0903e451c69564701bd6848102301d79413752d2703b2cf80b762992c5cbba217834b434bf1d2ec1000df7e21253401c0000280400f65c8172d024bad9c339, 0x95f681a5af3bf74e530023000018020050060591402c1c4ab36b00eb340040c6701bd2d80700000c0100380502c0b005ed65eba52cbe56e5be9cbd05d7e7e702100ee00296dc00e0000140200600e00fd800b5ea070766d6, 0x1c4ab36b016058a851400e95ed402207a6fb66a5b0221bd6dc130ec88bb54140a505a038000061bdec1ee77be051c27f0eb1880b5c31d4ee83181680080231c168008cf4aa15028000018ea0236e20980000600a01001fb0, 0x1c4ab36b01895f6800d826000018048025580b1d691e26a4d30200e000024011941c4ab36b11e237813c201804c02c00006dacab00580e0040b1da816004000038050081702e844b2f6639697a02c0000380600a0100180b, 0xdad9c1a6bff55966805bad0ea38c010973a873dd90d517a038ca0e2e35ec1ee0260c3e6d7f82880cc92077a79f9e847abf095d4a8187741760980039b8e20c00000500800e57da80f4088140000060140234db3402401194, 0x1d873e22bb204006c00005006011ffb4db359c004802328389566d601c0981807a0444f9840180360c6d880e00001801809004653d82f14c2d169c83100001403007008ca2cd4afb7dea18addf0600000200500c01c01809, 0x1dbddbba8ebee9df02516da80b2d6448a2ca5d615010000fc88e00e00000c0200500cd36cd670012008ca2ac0160380d9d46e225c06abe1bc08c0580000c389566d6f6181011b245c301bd38cc04600003809004389566d6, 0xf4fedc0680000c014020033a8dc404802329ec1ee4afb40d2cbe5fb6049800c00000a0100180600f9c00d9d46e381005b4db34024011941c4ab36b7b07b806257da0b48d2e775a2bf790d30010a7296cadb0226a0380a81f, 0xeea3afba3ba8d21282c7d0d653f80700000c01c0180400a0276b34db3402cea327cdc0404b80dce0ab1d6818030000020055c3e9fdb81000000c0300400a02da6d9ace0025566d6036751b889701b810080def09e340c2e1, 0xf60f713085a604060000030120080711b01b9c1563ad264651a2b4bc30980bc4897aa14c080000080140380600603405b4db359c004802328389566d6f60751b889764ef1f0266e021682d234bb440609af8401c0540ff76, 0x180180400ad36cd7b0b44c8406897c032bc04802328de5a4b0db5f79d30824a720400000600601002caf0120080711b01ad36cd670328ab3d83dc75a042d13210316bed8b792f985d8126001a000030090040388d994, 0x180180400ad36cd0091c4ab36b7b0b45d3c08189de8040000070060180200501a25da6d9af6168990810b6298404802328f700711b6044aa9c8615ff6819407526402f8d6d6031473db85802000002f4f7bdab241018]
private def sub_c_0_12 : List Nat := [0xf42040058007b0f5c87810000018038050060100480201c46c05b4db346538d6d6f60f725780d0ea041a2b4bb416c594321d2c90bd0fb7a3806006800cacf735610db5bde13063670ddd7ba4aedfd43c0c018000d5567818, 0x1c5c6a954c5dee081f800d7f67ce0b8257a26493c5f90140000180500801c037b001607004ed60020280b01b6a165d56069bb9ea045bc701a0000300300801404802328389566d6f60f71a6d9a0160388d80d5c3019927b7, 0xf40880580000a01001e56cf7a5a57d9a6a00280000600601002fb07b80276b00232802c00d97024071a86562372bfd380af4286121042b71c000100000c00c0200500e02c00b5095f65f2b7a7013b5805016005ec00e1cf, 0x140180600e058017b0002d406c4d4cb370d945e5f100ac30d5d0200000300300801403f2dcac00bd821848566adc34d6a1c02f481c95f9efdb8d802d10a6a3afd779662cdbb0d20951bbd301c002f5dec5ea03400003, 0xe5a041ff8180200000300700800c02b4dbd966bd85a268bcb72b00295e0c26a659d08e058a55cb7d77f4ac2f61e5718e818e2e06e385eefbc186ff5fd6f42c586ce9030001aad8589606c0000700c00bc40757a0eb381818, 0x79afff5d801b8636194788f2c1d60680e0000100280e03608fdb81002000003003cac00bd83dc3a8071b8e9212f9c3027a18204d7c2058f39574118000080140300e005ec239d2af6e058058103a9a4bef47003600005816, 0xbd96df59002a552078bd9ace1164b8cb676a2b41681b00001401804b2ed36f6717ce00087199f868f427e6d517aec8080000080140180e024c85a6d9a01c0000200500e01b96802015edc0b00b9a99640680e03608c0879c, 0x360000180400a01c0300eb6faca9559769b669924afce13b8017b70f4df431bcdfa1204086930eb6f78881b3a990db8e9282f81011c3904af4c0d8007e4600128007e5c5411823001d6b5948e0460000280300803acbb4d, 0x601c0300eb2f9c2db802a55ac80d8250eb041f99940360001b3f004a0000180400a01c0300eb2ed36cd01bef76df5952a6497b338002e30163e866e55169d9c6934aa752c5c4a2e3bd4d34488c7c5d92c81a13e25144db, 0x80140380669b6680177b0b1104cd2a8543b24ea54434c0b4000030080140759769b6680db24ce118e1a02695e00bdbcbb6fbbdde802b001b7781cbb883dec1300000c01c128757e10375f025001041f999404a00002804, 0x869f0a5def505a0000180400a03acbe70004097e801b69b669924afbd80b75f6f5dab419e86c9e2edf62104505a0000280400601c07597ce000812fd0036d36cd324bd918e1a026056163373388942f416bb2e2e0b400003, 0x40c7db85875fc5d68542f120c40000300801403e93cdc0837a80eb6e0b78001bb2ed36cd32495f7b3380026fa8e168434e2f4f1d7858062000018070080140d80eb2ed36cd32495f9c001025fa00b749820cdc163dba38, 0x69b66adb832573dd2fd0490640000180400a01f7a80eb6e0b4af700b2ed36cd32495f7b338002e3008018832fa0ebf8bad06fbe268054c8680c40035557a0c80000300e01002e93cdc0837a80eb6e0b78001bb2ed36f6670, 0x7f305f30a3604e49a95ddf5b60ac0000300a01c0300401d6dc1695e03765da6d9a6492bef66709dc00b7aed5062f4364b7dde9edf8bd008696fd8ba3a5b74420c032a84a86a24c82646af2194fbf5a181880000601002d97, 0x8db54c1b5bfc0e0440000400a01c01f5269b669924af62f59ee67085d04101b000e00754763d426846f9303200000c028070080c4075b705a57acbb4db34c9257e70004fc23182b0b10d33763455018d72b380f562f2d65d, 0x628cf30634263cc76a5a58b7d570ae5f25e806c000046c6d7aef81b000014020070060180759769b7b2cd670b6f3b8017b06492bc0d82de005781882b0401d620cc5f120c8ea643022dc7494171e2722d45a07a84d7c234b, 0x5c3eddffd9dce16dc0107503741183282d65575ea1350360000380300c0140200eb6f3bacbfb0023689a2daf6f56c40dc17c861d5a6d9a5c3edf382be96c46c0d80000801403803d279b99937a68ad36cd67000406fe6dcc, 0x1c60ac16c08dba92aabc70047e100700000601d9934dce0009752ec05b730824d4b7d9bae931405a0000235e1ef77c16800005c035915e7a1b577b99a976354158000060140200700c03acbb4db35ec008da268b6bdbd5b1, 0x95ed15a5db10460000300400601403db7312d36cd7b0b44d16d7b7a6656c570fa78119b92a81b00001c037b0649e9f375ab64e0440000300801403806005ec0075b7b2f9c1a6d9a023689a2dafb3ade9995b15c3eddff81b, 0xa01c11e70005ec1bc841c0294db8e9212eaa2d43b864a16228d202d8af8158000060100280669b6680701b64808edb989d599c0017b0b5f676d8b79083806d83254a6dc7490977712d82c00f8a2af8b600f00001002803, 0x740000180400a01da6d9a01c06d924afb6e627565ecce00092a85bcdcf342c03700001002caf0041e9be86379a1601b00000a0081905b49d20565c8394456c1900000a00a7e520586bce51032000cb99a58b06200001806, 0x90205fc482000000c0200769b7b33800281b57c104bf040000030030080140380f69b6680701b64808e57db7dca627565ecce000bd802b0638641903606e0e82c40dabe0825fef5dab2000780000801c02caf55018f00b49, 0xd586277281b64803c0eda04a6dc4ea0208a3480b5bff91d20663f17020eb43a80f00000c0200500e018075b7d5862772b4db3406d9200fb40dc4ea17103a94d9444a17bbd6f66700040d810058cdd69f49b257652db8b82c, 0xb359c0071c304f73d87ddf9efa180800000a0100180700cd36f659ace0038017b001f95b9680a44c90990cafb4408805b4ba416835f25549494c2dc70703e30e1bd405c1d40780000a00c0200700cd36f659ace0038015b7, 0x664cdb540d9c1ac601000000a00c0380600803e1a4af045cb575010702955a6d9a485013d8321b44d2ed000b5d806ee3dcf630d501514f0360000180400ad36cd67061e1a67b81b0000140180401f0d32b4af044bb17534d, 0xd2718ce78e3f132bdbefb0b456ac11b4b30e02ad00170588a25b4706100400000600a00c0380401ebb17534db359c0017b095f0d011104e5ac86d134569768008381d269540d8201ef77efc8933210600780000e01ae65f4, 0x2362fa7eac01f6fd8bbde0219b8c3caf4719c001718895bd631cd6ea5c23e6918a40b641c81700000c0200700a039a6d9a02203f38338d2695631ef5021d3def1898940400000400a01c0180664e751a680eb3404407e70, 0xb3404407810b8b6fe57fb0642c5c11817d2aca01c5cc25619ee95a068575c13b49be38078db6902e00002807006011a680eb3404407dbf62e042e2cafce005f5f463ea5f36e67396848300b8000060100280769b6699080e, 0xdf8b400900107d6e2d0d3fe04c23ce5033aa03c0000400a00c0700f00365da865695fe9c0700000a0100180600e03bd834db340465780fb7e042e2817b4408da5f2d61f6832cb8165173c1380f000010038050060180734d, 0x3ea2ee00f204908085cba40de9b0b436313a6fa2e6d518280780000a01001d970032bc815cb686c798c60c65ed6ee60100000180380400601407465b2e028010fbe5b70f2ccd402dbfbd801c4ab444d369395f95bd3de9, 0xf6004ad11ecb2fcb40083e0397a6328fb005c62e1e594aac9e6a51102c1b4d300fbcb5ccca22850502a26e000c2cc2a061939003c0000600800c028070040387dd97e5b70f2ccd402c95657e56b7cc53d8012b447b3d380a, 0x1dec0095a23d83ee57d97cade9c0572d0020f807b38672ca32cde5b769a027a424b172c530cc686c62e65d86b63a80837ac013a58680f0000430637ac14c69b4d9e020001bab1d6d982ad037a020000020050060180380e, 0x1404bd800107c03af4efc0391947d802651794085b8b434114115eaa3e06421a60200000200500601c0300e1f603fc006b95f65f2b7a78ca00af4efc5a0028097b07b890a0424a04d1c295784f420400000600e01001805, 0x1f72bda6d9a649689a29ec8320540ff7602290852daf3504240800000c0100180500e0387dcaff61c6000d970240fb2b00ab45e9cf600f0d7e00085c34a70210c24299f55ed901701e00255aa602e0000200600e01401d97, 0x13cccbbaf7c8ca00af66fc5a19c26a66e811418168bdb7e963d18abc180219e174b98f41b187582f17a056433e6020000060060100281001c3ee5780f69b669922e10619c0017b08e17b8308170000100300300a03fd800e, 0x1f72bda6d9a649689a29ecbd9bf1708110619c00137a13d7f86601732892b4940a0107503a81881be70040000080140180700d6dc07fb001c3ee57b4db34c92d1345023064f601503fdd8849a8e053b970810060deaff0cc, 0xf603ee57b4db34c92d13453d9194015ecdf8b43384d4cdc022d7f2dd09965c0b14ab96faefe952e8c3cae47bb8e78d9e318b99834086858bd030c9011ab40200066c1200440040120a0400000400a00c0380602003fd800e, 0x4e280400000a0100180600fec00100e1f71965780f69b066cd5ec060055926fc03f68bbb345eebdf3c38086f642aff61802e92b4922898e7523f1c827269a88c842e80080000600a0100380301c03e0c81503fddbbaf7c, 0x192bfd372d013c6b6b012003d072cdc3b76ce5940f3bca0537bbcc67e0fc7d480858687812baf5f6e3c01029f629ae899244a19008800a2e0500a000e851d40a00000405008800005d0c080000042e00780000439807000, 0xdad95b9697a02205bb3d22cb370c7981467fbdc0480000601002807004038064afb1b65f2b7a60140278d6d6440ac3b678f022ce349e767993477b8110000180400700603c0800400a04407002b1b65c05220561e3f2b76c, 0xf4debb96e956703cf42659ece5600881480630eefa2561f05c5501502fbdc0a800a2e05c0b800e851dc0b800a2e0540a800e910ec0a800d4c5880a000ec523c08800005d7806000006010028070100091000cb1a027a0d97, 0xddd2e00c00000a01c01012b8796749e7620f8ff6f81700004001804018014038020152bf2b7a6f5dcb5a6d9a6487280adbe3e0c518af67b7f77c08b65f1ff3483ed55558fc0a80000e020018050180100134db3402a57e56, 0xcade98090130020fad9110bca333c794de5a5e80e00d030cfc97d5e26846dc1f970c228b004050367a40c00000532c1ad280360000200600a00a57dafcade9805616027d70b5f37abc25c262cb1440600c0008be0600c000, 0x4a07c0d8009d869c0f800005cdcae91b036000018050080499234db34048000040180140300700402257813b5f95b9680af4deb80a8010245341f011b64443c7817670ca079e590316880c00000e010030050056bc054af, 0x180280400600a57e6ecf7e9bd700d0276886609e036056db80f24e574ca00f0000180380201e13030d749d1c08e8c4f01e0000200500c00a57e6ecf7e98098ccf5c03400d9703853796e8403613030d749d1e7cca0f8, 0x9599ec83f01dbe0540001001801c020050052bfaa98a0232b29166ecdf9efb3fae01e0000300800e0300280401c00a57812030ce19cb281e6cc7375fec31e9b3dfae01a03c87011df8537b3f7db359fede9c3ec21901480d, 0x1998609f5e712ff0674528f2e48df600f0000180380c00400c020050272bc0c012b44035995be01e0573766ff4d9ed8a7aeba5d9db336502377fc7b4db2e05f9680d0000100280600e00809caf02568999693cecc9e91033, 0x697cb4050220176832cfae650e050d23904eac2e7f7d61e0574e68602a003b101502a0031dba6c859996be24d6bb633e669ce6679cbec870bb4a99c9c2a005400005006010030026a1668178123bab87d35a2b5f675a589e, 0x660070006a603606c0075f03606c000a303c06c000030080140300201ad42f659a0279b807815b44c86d7d9db62105bce016e225fe0bf760f5a42c137452a7e119f1978c951c01800000c0300700a0100166e6a0006cd023, 0xf5d9fc07de71aed47cb5cfe26c940c0009d8df80780000e01806813030c9c0581201f6ac058000060140300701c0080c327ceda4d9c00d6a000409eab037eef6eef77a12b3be81c01402e5e00b0000180280764e08ed7e01, 0x1dbbde2281e0000180180c00801403802cdc047becac6a1668098125c20bed17aeb8acc86bf969b5200c6aaa0380000180c020018038050080080598aeaa047becac01ad42cd1cab3b6bc00813671a4f3b3270380cd7082f, 0xce0006cbb50cac02a57fa6f5c02c000030200300300400a0080980d6a166805f5531472808db7b5f2b3beee50319b80e015b621041c379c02dc44bfc103deb81e0589878b09b80b0000400100800e0186ba389b4ed4ed4a3, 0x85a8c40900000a0180380b0060240200c00404e57812b44d15bc001b2f95b9680af4c5ebd776702243bc7817670ce594659bcb6ec27b5bba57318a403028d0c61be6b9664a8778001a0000480b0160000100500800c05816, 0xf56f51c350b3404c00b45b44c9031af164243bc781208205700b7112ff041430764a8a40b8150019627881700002c030050120080200301ad42cd013002d16d1321648069bcb5cb4177c9f317081731a101500001401232, 0x6a000578d9a026d16d13216480559c69364f62f00b3085a04927d6981a0480000b00c00c048040180140380201a35da859a026005a2da2642c93a7a3886805408cacefb36bcb4fce05b968401500002c0200500c00c0100d, 0xc635e1985872c0480000b0060100600500c02403802010035a859a026005a2da26481e8318d7643d3ef601286616008b9904bdf66d6e5f2d20206ed5defa4c3ac458203ccca58b03c02000004006018038050160080480d, 0x6428e2dec344720525dc96dee0500000400602c0280700c03801012026035a800168b68ba78083120857887ab34c8592338cecc9fdd9d4bcf804ff02435f56c0a8000160180180400a0080400d6a16680980168b6899207a, 0x2e000020030160180280200e0240980d6a0005a2da2e9e020af7003136699207a0c635dd7cac028ce2ac8140000100180b00c01401009026035a800168b68ba780831235f803af9597b36a2d072c048af021b34c903d063, 0x2bc409b45b4402010f4f31204acd3240f418c0adbd4725780a711830c840d69c256c5ee60170e00400c4290f21e01a60d2b9805b48080000140581000e0080c4be4646303cc290200000100b0208c4cccbe030000faa41, 0x4f3a80800000c0100280900402c0180d6a16680980168b68990b240340c6dfdc5a9019db022bbe2040000030080140580600e035a859a026005a2da2642c900aa38010cb81881d0100000200900a01c0580200601806b50, 0x68b68990b24035d3e775ec020ce349b27b1675300b2e6616fea471362e19e0b95e211733227ae68451309011929920bc010000010028090040180380b006035a859a026005a2da2642c900d01003acbadfdc5a90c5ee95cc, 0x100280b00c01c0480300404c06b50002d1593e01661a4c0859ab44c859201abd96ff89b1725619f81dccc1a525a109bc2404460811001d180881100027de20110000180380b0060240200c0040140400d6a166809801, 0x693681aa5cafb0d09a05ccbe7c186b5f001c0000200900a02c0300300e0080701301ad4000b4564f80598676d26ce00859ab44c859201ae9f7b18b92b0cf73306b42137848a51e0024481f83e4037bdfdd80e0019a0e3012, 0xe00806b50b3404c00b45b44c85925bf86977c0766e0117b38309382fa700c9904442abd739178c1638bc0da000fc078000160140480400c01c0100301ad42cd013002d16d13216480699c693cecc9ec5e0102203807ddf, 0x1c0318bdd2e72d4d94601b416a1a4b51bce01c0000600602c048040180080280ecdc0400400d6a16680980168b68990b240357b2ef80fba57339cb64d0d3a81c69cc328e53afaec3c510bc4940180000580600601002809, 0x1c0318bdd2b9801e754ef6c89ef2080600002c0300300a0240200201ad42cd013002d16d13216480680700c62f74b370087d601f20a3944b87b4ef7d00e0000580400a0240100300c01c06b50b3404c00b45b44c859201a, 0x180b0060000200500300002c00802f4c004000010080165780100000401b500020000380500200400008cac02c0000700a012cb80800001801e7000e0000300501600c0200201204c06b50b34005a2da2648c840d008, 0x10060080280900801bd7001]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10 ++ sub_c_0_11 ++ sub_c_0_12
private def subTree_s : CTree := (.leaf 11 11 2047 63 5788 101 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 480904 1788704 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 1788704 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 1788704 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
