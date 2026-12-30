import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,5,1,6,2,4]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (148, true), (58, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0x2906300019063000230630000b063, 0x38063000620630002a0630001a063, 0x1406928b0c06928b0006806300058063, 0x1802b38b1802738b1801738b1001b38b, 0x1405948b1403948b1401b48b1806938b, 0x3967100051471000494710002d4710, 0x518710004987100051671000496710, 0x51a7100049a710005d871000598710, 0x51c7100049c710005da7100059a710, 0x520710004a07100051e7100049e710, 0x56671000526710005e4710005a4710, 0x494810005aa71000568710005e6710, 0x5d48100055481000514810004d4810, 0x5d6810005168100049681000396810, 0x3da810005d88100051881000498810, 0x55a8100051a810004da8100049a810, 0x49e810005dc8100051c810005da810, 0x520810004a0810005de8100051e810, 0x526810005e4810005a4810005e0810, 0x494910005aa81000568810005e6810, 0x4d69100049691000514910004d4910, 0x49a910004d89100049891000516910, 0x4dc9100049c9100051a910004da910, 0x4a0910004de9100049e9100051c910, 0x526910005e4910005a4910004e0910, 0x516a10005aa91000568910005e6910, 0x558a1000518a10004d8a1000498a10, 0x526a10005e4a10005a4a10005d8a10, 0x5dcb100051cb1000568a10005e6a10, 0x5dec10004dec1000526b10005e4b10, 0x5e4c10005a4c10005e0c10004a0c10, 0x5e4d10005a4d10004a0d10005e6c10, 0x5e0e10004e0e10004a0e100049ee10, 0x5e4f1000526e10005e4e10005a4e10, 0x5e7010005e5010005e6f1000526f10, 0x2d4618005eb31000569310005ed210, 0x516618004d66180045661800454618, 0x51a6180045a6180045861800556618, 0x51e618004de6180045e6180045c618, 0x56661800526618004606180055e618, 0x5ea618005aa61800568618005e6618, 0x514818004d481800454818005ec618, 0x516818004d68180045681800554818, 0x4da8180045a8180045881800596818, 0x51c8180045c8180059a8180051a818, 0x51e818004de8180045e8180059c818, 0x56681800526818004608180055e818, 0x5ea818005aa81800568818005e6818, 0x4d6918004569180051491800454918, 0x45a918004589180059691800516918, 0x460918004de9180045e9180045c918, 0x568918005e69180056691800526918, 0x456a18005ec918005ea918005aa918, 0x518a18004d8a1800458a1800516a18, 0x51ab180045ab1800568a1800558a18, 0x55cb180051cb18004dcb180045cb18, 0x460c180051ec180045ec1800568b18, 0x51ed18004ded180045ed1800566c18, 0x5aad1800568d1800520d1800460d18, 0x56701800568f1800460e180045ee18, 0x5ed518005eb3180056931800569018, 0x514520004d452000454520002d4520, 0x3da52000458520004d652000456520, 0x45c5200051a520004da5200045a520, 0x51e520004de5200045e520004dc520, 0x5e6520005665200052652000460520, 0x5ec520005ea520005aa52000568520, 0x3567200051472000454720002d4720, 0x458720005567200051672000456720, 0x45c7200055a7200051a7200045a720, 0x55e7200051e7200045e7200051c720, 0x5e6720005667200052672000460720, 0x5ec720005ea720005aa72000568720, 0x59492000514920004d492000454920, 0x45892000516920004d692000456920, 0x59a9200051a920004da9200045a920, 0x45e9200051c920004dc9200045c920, 0x4609200059e9200051e920004de920, 0x568920005e69200056692000526920, 0x456a20005ec920005ea920005aa920, 0x518a20004d8a2000458a2000516a20, 0x51ab20005aaa20005d8a2000598a20, 0x51cb20004dcb200045cb200059ab20, 0x45ec20005aab2000566b200059cb20, 0x45ed20005ecc2000460c200059ec20, 0x4e0d2000460d200059ed200051ed20, 0x5aad20005e0d20005a0d2000520d20, 0x460e200051ee20004dee200045ee20, 0x5ab02000567020005aaf2000566e20, 0x454628005ed520005eb32000569320, 0x5d6628004966280045662800494628, 0x5da6280049a6280045a62800458628, 0x49e6280045e6280049c6280045c628, 0x526628005e4628005a462800460628, 0x5aa62800568628005e662800566628, 0x49482800454828005ec628005ea628, 0x49682800456828005d482800514828, 0x3da82800458828005d682800516828, 0x45c8280051a8280049a8280045a828, 0x49e8280045e828005dc8280051c828, 0x5a482800460828005de8280051e828, 0x5e68280056682800526828005e4828, 0x5ec828005ea828005aa82800568828, 0x458a2800516a2800496a2800456a28, 0x5e6a2800526a28005e4a2800498a28, 0x45cb280051ab280049ab280045ab28, 0x49ec280045ec28005e6b280049cb28, 0x5eac28005e6c2800460c28004dec28, 0x460d280051ed280049ed280045ed28, 0x45ee28005e6d2800526d28004a0d28, 0x5e6e2800526e28005e4e2800460e28, 0x5ed228005e7028005e6f2800526f28, 0x454730005ed528005eb32800569328, 0x456730005947300051473000494730, 0x45a730004587300051673000496730, 0x49c7300045c7300051a7300049a730, 0x49e7300045e7300055c7300051c730, 0x5e4730005a4730004607300051e730, 0x568730005e67300056673000526730, 0x456a30005ec730005ea730005aa730, 0x458a3000556a3000516a3000496a30, 0x526a30005e4a30005a4a3000498a30, 0x49ab300045ab30005eaa3000568a30, 0x5e4b30005a4b300049cb300045cb30, 0x49ec300045ec3000568b3000526b30, 0x568c30005e4c3000460c300051ec30, 0x49ed300045ed30005eac30005aac30, 0x520d30004a0d3000460d300051ed30, 0x568d3000526d30005e4d30005a4d30, 0x5dee300051ee300049ee300045ee30, 0x526e30005e4e30004a0e3000460e30, 0x526f30005e4f30005a4f30005eae30, 0x5ed230005eb030005e503000568f30, 0x456a38005ed530005eb33000569330, 0x5d6a3800596a3800516a3800496a38, 0x568a3800518a3800498a3800458a38, 0x45cb380051ab380049ab380045ab38, 0x568b380059cb380051cb380049cb38, 0x59ec380051ec380049ec380045ec38, 0x45ed3800568c3800460c38005dec38, 0x4a0d3800460d380051ed380049ed38, 0x49ee380045ee3800568d3800520d38, 0x4a0e3800460e38005dee380051ee38, 0x569338005ed23800568f3800568e38, 0x496a4000456a40005ed538005eb338, 0x458a40005d6a4000596a4000516a40, 0x5eca40005a4a4000518a4000498a40, 0x59ab400051ab400049ab400045ab40, 0x5dcb400051cb400049cb400045cb40, 0x49ec400045ec40005ecb40005a4b40, 0x45ed40005ecc4000460c400051ec40, 0x460d400059ed400051ed400049ed40, 0x45ee40005a0d4000520d40004a0d40, 0x59ee400051ee40004dee400049ee40, 0x5ed040005ecf4000460e40005dee40, 0x5ed540005eb34000569340005ed240, 0x458a4800516a4800496a4800456a48, 0x526a48005e4a48005a4a4800498a48, 0x51ab480049ab480045ab4800568a48, 0x51cb48004dcb480049cb480045cb48, 0x568b4800526b48005e4b48005a4b48, 0x460c480051ec480049ec480045ec48, 0x51ed480049ed480045ed48005a4c48, 0x5a4d4800520d48004a0d4800460d48, 0x568d48005e6d4800526d48005e4d48, 0x49ee480045ee48005ead48005aad48, 0x5a4e4800460e480051ee48004dee48, 0x5aae48005e6e4800526e48005e4e48, 0x568f4800526f48005e4f48005a4f48, 0x5ed548005eb348005ed248005a5048, 0x566b5000526b50005e4b50005a4b50, 0x5a4c50005ecb5000568b50005e6b50, 0x5e6c5000566c5000526c50005e4c50, 0x5eb35000569350005ed250005ecc50, 0x526d58005e4d58005a4d58005ed550, 0x5e4e58005a4e5800568d58005e6d58, 0x569358005ed258005e6e5800526e58, 0x526f60005e4f60005ed558005eb358, 0x5e706000567060005e5060005e6f60, 0x5a4f68005ed560005eb360005ed060, 0x5aaf6800568f6800526f68005e4f68, 0x56706800527068005e5068005a5068, 0x5a4f7000569368005ed26800569068, 0x568f70005e6f7000526f70005e4f70, 0x5e707000527070005e5070005a5070, 0x5ed278005eb37000569370005ed270, 0x5ed580005eb380005ed57800569378, 0x99462010b9062010b10620109106201, 0x99882010b9462010b1462010a946201, 0xb9882010b1882010a9882010a188201, 0xbd222010b5222010b4e22010bd08201, 0x91ca3010ac883010a48830109c88301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xac8a3010a48a30109c8a3010b9ca301, 0x9c8e3010bd0a3010b50a3010b4ca301, 0xb50e3010b4ce3010ac8e3010a48e301, 0xa20c40109a0c4010920c4010bd0e301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xb50c4010b4cc4010ac8c4010a48c401, 0xac904010a49040109c904010bd0c401, 0x9a4e5010bd104010b5104010b4d0401, 0xba4e5010b24e5010aa4e5010a24e501, 0x9c925010bd0e5010b50e5010b4ce501, 0xb5125010b4d25010ac925010a492501, 0xaa506010a25060109a506010bd12501, 0xb5106010b4d06010ba506010b250601, 0xb4d26010ac9260109c926010bd10601, 0x9a50701092507010bd126010b512601, 0xba507010b2507010aa507010a250701, 0xb4d07010ac907010a49070109c90701, 0xa49270109c927010bd107010b510701, 0xbd127010b5127010b4d27010ac92701, 0xb4d28010ac928010a49280109c92801, 0x728831106a883110bd128010b512801, 0x7ac8311062c83110828831107a88311, 0x73483110730831106b08311082c8311, 0x7a8a3110728a31106a8a311083c8311, 0x82ca31107aca311062ca3110828a311, 0xbb8a3110734a3110730a31106b0a311, 0x6a8c4110735831107354311083ca311, 0x62cc4110828c41107a8c4110728c411, 0x730c41106b0c411082cc41107acc411, 0x9b5441107354411083cc4110734c411, 0xab5451107354511083d44110ab94411, 0x83d65110abd45110ab945110b354511, 0xac1e5110b3985110ab985110b3d6511, 0xb3946110bb546110b35461107354611, 0xb3166110b4146110b3d46110bb94611, 0xb41e6110b3586110b416611083d6611, 0x93944190bb544190935441907354419, 0xbbd4419093d4419083d44190bb94419, 0xbb16419093164190bc1441909414419, 0x94164190bbd6419093d6419083d6419, 0xbb5841909358419073584190bc16419, 0x941e4190939a4190bb9841909398419, 0x7a8e5190728e51906a8e5190bc1e419, 0x82ce51907ace519062ce5190828e519, 0x83ce5190734e5190730e51906b0e519, 0x83d4519093945190935451907354519, 0x93165190b41451909414519093d4519, 0x9416519093d6519083d65190a316519, 0xa398519093985190935851907358519, 0x73547190941e5190939a5190bb98519, 0x93947190bb5471909b5471909354719, 0x93d4719083d47190bb9471909b94719, 0x9c14719094147190bbd471909bd4719, 0xbb1671909b16719093167190bc14719, 0x94167190bbd671909bd6719083d6719, 0x9b58719073587190bc1671909c16719, 0xbb9871909b98719093987190bb58719, 0x941e7190bb9a7190b39a71909b9a719, 0x729062106a906210bc1e71909c1e719, 0x7ad0621062d06210829062107a90621, 0x73506210731062106b10621082d0621, 0x9b5462107354621083d062109b90621, 0xa39462109b946210ab546210a354621, 0xabd46210a3d462109bd4621083d4621, 0xa3d6621083d66210a3166210a414621, 0xa39862109b58621073586210a416621, 0x93948210ab54821073548210a39a621, 0x9316821094148210abd4821083d4821, 0x83d68210bb168210b3168210ab16821, 0x9398821093588210735882109416821, 0x7a927290729272906a927290941e821, 0x82d272907ad2729062d272908292729, 0x73527290a3127290731272906b12729, 0xb3547290ab5472907354729083d2729, 0xb414729083d47290b3947290ab94729, 0xb4167290b3d6729083d67290ab16729, 0xab987290ab5872909b5872907358729, 0x73549290b41e7290b39a7290b398729, 0xabd4929083d49290b3949290ab94929, 0xac149290a4149290bbd49290b3d4929, 0x83d69290bb169290b3169290a316929, 0xb358929073589290ac169290bbd6929, 0xb3989290ab989290a3989290bb58929, 0x729283106a928310ac1e9290bb98929, 0x7ad2831062d28310829283107a92831, 0xbb128310731283106b12831082d2831, 0x9b5483107354831083d283107352831, 0x9bd4831083d48310bb948310bb54831, 0xb3588310735883109bd6831083d6831, 0x9c1e8310bb988310b3988310bb58831, 0xab9493109b54931073549310bc1e831, 0xa3169310a41493109bd4931083d4931, 0x9b58931073589310a416931083d6931, 0x6a928390a41e9310a3989310a358931, 0x62d28390829283907a9283907292839, 0x731283906b12839082d283907ad2839, 0x9b5483907354839083d283907352839, 0xab168390abd483909bd4839083d4839, 0x735883909bd6839083d68390bb16839, 0x73549390b39883909b9883909b58839, 0xbb9493909b949390bb5493909b54939, 0xbc149390bbd493909bd4939083d4939, 0xbc169390bbd6939083d69390bb16939, 0xbb589390ab5893909b5893907358939, 0x83d4941073549410bc1e9390ab98939, 0x83d69410ab169410b4149410ac14941, 0xab9a9410ab58941073589410b416941, 0x5a182000521820004a18200042182, 0x5b9820004b9820006a18200062182, 0x541820004c1820006b98200063982, 0x6d202000542020004c2020005c182, 0x5b282000532820004b28200043282, 0x542820004c2820006b28200063282, 0x543020004c3020006d2820005c282, 0x6d3020006530200064b020005c302, 0x64b820005c382000543820004c382, 0x5328a0004b28a0004328a0005410a, 0x4ba8a0006b28a0006328a0005b28a, 0x4c28a0006ba8a00063a8a0005ba8a, 0x5430a0006d28a0005c28a0005428a, 0x4c38a0006d30a0006530a00064b0a, 0x6538a00064b8a0005c38a0005438a, 0x521920004a192000421920006d38a, 0x4c1920006a192000621920005a192, 0x6d21200065212000542120005c192, 0x5421a0006ba1a0005ba1a0004ba1a, 0x4c39a0006d21a0006521a00064a1a, 0x6539a00064b9a0005c39a0005439a, 0x6d3a2000653a20005c3a20006d39a, 0x6532a00064b2a0005432a0004c32a, 0x5c3aa000543aa0004c3aa0006d32a, 0x40006d3aa000653aa00064baa, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000bc000000a400000094, 0xff4000000f4000000e4000000cc, 0x102c000010240000101400000ffc, 0x10540000104c0000104400001034, 0x1124000011140000110c00001104, 0x11540000113c000011340000112c, 0x122c0000121c0000121400001164, 0x135c00001354000013440000132c, 0x13940000138c0000137400001364, 0x13c4000013b4000013a40000139c, 0x154c000013fc000013ec000013dc, 0x176c000017640000157400001564, 0x178c000017840000177c00001774, 0x17b4000017ac000017a400001794, 0x31d000000ee0000015d000017c4, 0x1d6000004a5000003fd0000023d]
private def sub_c_0_0 : List Nat := [0xaad4584c89900155a8b55b12c25800556a2f56c570ae00155aad55b18e31c00556a2e2cc59800a2b5628d5170015668b515a3345400559a2d4568c5150015668ad17a2c002ab514a2b45a8a800aad4528ad1500155a8a514, 0xab345cc498900155a8b8af15e000038e44c00028ba601c80000380a014002ab55b1c80280052401401e8cd1a00e002add49a34002add48a320029254a014028000b3a31460000c715c2584c8c98b746000556ab432464800, 0x1450b0160000359dc97f2d03d9f9519001452ac8f61ec002acd162d05a000559a2e5fcbf800aad56c6b0d600001d19a3300156119a33001452ac11522a00003a094120028b209412002acd162e25c400516ab073ce7800, 0x5143891845e51a002ad28a51400003a5c4b8002ad28d4b80028ba5c460002ac23040a0028b2051c4002ab55b1c4010000020095229d8020014e69d54800156e9d53a00156e9cd3900035a8cbb9a343d9cad2400001cb051a, 0x270000578992e2624e7bb74668253000a18f464010041c48a5183fa2044d1dc45e35ca6e25d4900001d4da9b0015694da9b00001cd71ae001566ad9ae35c0028a55a2684d000514ab240881000ab156d14a290009812e209, 0xa920000200a18f5289c3b88bc6ad4bc26aba002a4938a942bc4c97131273ddba33412980050c700838914a30771178d5a978975240055a52ea5c00559ab66acd580000e416a5000a295648290500001c9c138001452ad138, 0x5fc2fa8e800ab946d7faff0015728dafea380028ad5ca3b46c00517ab14568e51500145eac515a374540055c6255740018915e980050c739e264b8a0976e45519d2400401071205460a36a4d5d7f44089a3b88bc6b94dc26, 0xab946d769655fa3cc7930d6228fc153105df47a8f000ab946cb2afd1e6c4491a3f64c4f068b4fa3c0028dd5ca2b47e8a800a375728ad1ea2a0028dd5c5dabb40055ca36bf6b00005ff476af55f0015719055e00146eae31f, 0x5b58c0051b5db5717e8f3ac2bc4852ee11abe050b18636852b1000ab946eabafd11ebf17c08e142bd2b08005db55c4688f5f423c0055ca36bb6abb042cabf4e19c06103ce8f2ef242235932fa5f6bb86702b27ad3a8f800, 0xaca2344782a5dcc00855205e359067326a3e00176d57a374568fb045dec144682a5f4bed7730011d58c855205e2d3ab213d64d5940055ca365957e8f31e4486b230dac8002ae51b5dabf890b112460a8ec2f8ac800177b05, 0x142bc98c029428c398d922a3e002ae51baaebb68f9655fa23447afa5f6bb97910a24558978b26a3c4f06713d0575959234009ac5dab0636968fd8297e2f4cf2b30000980ada056500157176d1ba2a5957eb04a3f58977b05, 0x96c7ab40005db55eae08d5f55998bb1e09b59c002ed5f0c5c25d660015728dd1f2cabf577af81e6296b08a15e2c6d89b182124285ed6268876187121484caab080019e34d9e56200157176d1b2cabf68fd665debe079d62, 0x11abed7d08f5fa0a816b00681480bb8640cacc484af119d5919356900146eae1655fb58ab331763c2f6b1000ab8bb68dd6111e5957e8f35e24268f8a114ac4eb131b17ad108502a61c4852132aac4002abaedab82357d04d, 0x5f75a426165ad159eb108fa3ec15a234a0ca48415b243845e978b266303450a33ca3e00176d57ab9454b2d61ad159eb108d5f4c7989d6960ad12b517a0cacb290177ad20017684b0c6d12b5000ab955d76d1ba2a596b0d67, 0x5f4beeb3d68ad21328f82a05b589ab13c0c8c92b22f161c65cef334a3e002ae51ba2abb6abd6111abe97dd69098596b451f0540b6b1356278c02902fdac82f1a156400155d7688d5f418c32b4bac400176d57ab958446afa, 0x5f4bdd9302d3be3389f34066c136b2000ab946d76d571e4bfab0af360ac2c46923212be99302d19c345a75610015728d9671e4bf8b290ba3c485930ce1a24f9a1b2769c6719b3442fc76d8dd6100155d76d1b2cb5844688f, 0x21747890b262783386893ead2c01838295f4bed7bd6b3af59d8c5610015728d9655fa4859313c19ccceb2d6b00145690177380cf99b33065f59ccc313ad2000bc1d964959c0055ca36bb6ab9671e4bf979b0561623491909, 0x11abf17990ba3c4859313c19c4fab2029608702b4b2c64818815b435e8670ecb3667a5fa8f000ad2cd8bf17a6375a40019c330c86b4800a3745576b00a405deb4b360c46559fd6400146d76d57ab859c792fe2ca3ceb0d64, 0x5f5b0ed33409c9bda55690015ace0329654660cb34aad800182b286562f467b4a64865ab58005db55c46d685f4beda504cad2002ae2ed63cc84255640004868f92321242d95d610015728dd575da3c97f1651e659eb0aee, 0x2122859b13e19ed08cba6e648ce4ec89f6055a40055ca3747cb2afda3c4858190b2124f09f331ac2002ae51baae5957ed1fa3c59c91921ac2bc58408f5f82397d02fac95a49e06769e4840055ca3755d7ed695f82397d2f4, 0x32e9bd920646ac33c32af3ad80028daedaaf5728f9655fb47890b032164258716711a0a57e2f317b5a57a3186368519b13e19ed08cbd6c658c90bb02b6555a4002ed05218993b433355b00055ca365957e8bda3f47890b03, 0x643590cd2fa5f6191a002b656ca91fd6e0015728dd57243585a151f2cabf68f303216424b3b256635a590d64334be97daee6600ac69b405e6196b6800ab946eab921ac2d0a8f9655fb4798190bad2be97d82bad95a40004c, 0x32e66ab632f05634d95af305a4f00051bab8bf47909f5e2bd04712100146eae1655fb47cb3d1e242c3981909217585a156dadc9bab493c212002ae51ba3e5957ed1e242c0c8590961cc959593c47ed09953493344f000557, 0x5abf17c0643b6cc995000ab946d7f0cd680cc8ed89f63b4780055ca364f084afe5fac4c790cd13ed00eda4163ac38b3d6e6540028daedab955c84afe4dc9bd8fb14646598b3afd6443344f84a5e8c618dafb5dc85090b36, 0xab84f084afe65547eb69235fb47995000ab8bb68dd15212bfa8fa422cd4788fd61ad20a9a42f817e76184520ada0028daed618c3c149225dd5a40055ca36bf58611fac200181b261a147c005572784259516620f47978301, 0x2780028daed6180a5a430f17e13d78d6f0015728d9092ccbe57f11f05747d78107adc00176d575f2bec46af90015728dafe19ad01991d9142c76b6800a37572ab9095fcbf5898cd13e285a02f563a0acb3afaac8bd40051b, 0x5e55bc00557602d0083864adebeab7000212be6b751eadac16b6800aaf5b980b4020e192b7afaadc002ae51b5fc3368f33260a27c50b1d6540013726f646bd4005572124f195305656bd4b356d5f35b980b4020e192b7afa, 0x5f6c50471995e35b80051bab84257ab2aadabf6b6800a3757084af9278bfab6b2aadc47e8f9c1332bc18f864acccc8edd636515beb6800ab94568daed212bfa8f9c1332c198fb23a415986026d428c39a4b2266a0a4850d3, 0x5fc9b98fb14682c884f84a5e8bec15921ad89b80051b5db572ab9095fc4f2b69662cebf466d6e4dc9bd8fb1464427c252f4630c6d7daee4284859b1c1ad866815b2f69434c16af3278002ae51baaebf97e8f26275904fafa, 0x5dabf84fb1d142bbd8282a3b758ab6000a3757176afd63cc4c7956613e28599aef60a138151db5e3588ccb314de0028dd5caae4f084afe2cc59d7ea6e627592b709f5f4bed92b31667594678655e69b80051bab8bb6abafd, 0xae0002ae56e5f0bd57c88e5e26658fb416460ad36b4866e77eb7800aaebb57a88d11e0a97d2f105a665a2b230975b8005575dabd57788d11e0a97d2f1ac6665a2b230975b4002edaaf5b1990cf5de23432afaad8002ae51b, 0x4dcbd49e2fe1e55b194331adb5b97c1df14277c00557ab946d371095fc3c97ad6c6504f198d6e5f0be537b322755bd7d57066e77d0a21723ec499db0eae277c002ed05212831343ae2001a43373be77c0027009ec8d78999, 0x2129bab69df5fc4f17caf54df5bab7d6e0014568dd6f3b14818430620f5bc0051bac2c3ab78005db46cefa6e2135997c51d0555858756e0015728dafe17d5b591aef1815b40055ca36bb57f51d17c12d91d6d0015728d909, 0xadb5b982b28ae0c7eb9566278002ae10963ec51a0b234dad559113d1a6a9ab921466e76580d6920ec0eb9000a2b46e9033b610cb4bdd720015728d9094dd5b4efafe278be57aa6f09cbc4839995e0c059282bae0002ae51b, 0x65ecb1a22a6a3c002b733064acb6b8aa6ae4d1015a3f6535cc005575f55c80051b60d5c00051b6015b8002fe2eec2000515a40bf8001df646654cda6e4de0028db084dc002ae31f3be0028dd5c212bf89e26e5f2bd5379df, 0x4268e13c1e55b6b01662780009e109a389bcb310b5e223d7a92109cc509e000aaebf17a800a38be57aa6f09cbc4e19c233266d8bb08add5c28f55d3b0d12b98cd660cb55326f000d4597aa6ae60017cd1cae15cc66d1e, 0x668c789197b65642c003346847718f000ab8c618c000212598b3921ac04f28e26f626c86b209f4dabdd7e21466c4f9a13343b45e4be1dd652c640055c632bf00055c63c9bc0051cac03c97888f5ea48447314ae42eeb2121, 0x213472b010b2422ed37d6662627d7e2142788599a31c27acf466b2a2147099792300158085909a3877d8a32313e12d89aef17a484002ed09612c0013c213470b3167ac048485b1917677d8a32213e9b58c31b428cd89f342, 0x5f15c90a0a105f47a909dfa462eda282f000bb425521000cdda48bba3c0028ad21a44ca80013eae442485af909a13191b19000bb44693e001580908f25fe48c0010b213472b00f22422ed37b13acc2857788f246bc490800, 0x61b5cc000f21e6c4691000a36c328f0001a6bd49f2fb00155d7d8d30000bc9091fad35848490b5f2bbd7c0f414b5bd78a6e11cbf995308ae548d945211a6cd45280024242485af9a383c981af14dc47c4788e05cbf9952ef, 0xaf2001a526d670d24eed780003005f34aaee0017fd22ac1472b9b116055d1830f420cbf995310602c26919d7aea0b0e01945eecd57b32827e292b3576000bb414d750015728dafd60c41983000a375717eaf020d5d00051b, 0x276cc8263386949c290d5e0580017f32a1a6bbabd55eaf748c69800a36d198684e3322f978d7b000bf8bb194acccd49fd7a000bfebb577abcc5452566a45580845796575e400106144292bcb1d2775e4001da144cc98a196, 0xac15deaf31514959816336650654845700580017fd76aef5798a8a2af0292b3522ac04ec16340648420cb32b0580017f8f4a455e6b83090587019582c000bfc7a576a45582b83095e0bf8bb02c5ec768510a41a64f97aaf8, 0x580017dd765fe0b29156060abd6b81085de23d7b0a227d5cab304baf05e9a204c0cacc9a30005f60b182d765ff48ab02fe654c2069995accd11a513b2102f980af062a130ed3325ea0017fd5ea462f9a30d30015d97fd22, 0x63abd40012123e41ccc0a56804f832d725ea00084921a3847ced301648334ed00024247c8490b5f241ccc0a56804f8325723b40017daffa45582bb02c60abd6b81085de4f847d725ec289a355e17cccda5064330d01991da, 0x2164848faf560b5ad80d6920e3d052af111e0b000328ad75b2b58000584848f90b5eac5da234620e2949f319ae4d0032af50004849e3016480bc9d17d668d180002c24247c8593c21276992b505eac059202f274cd0be97b, 0xa426558b3356884fc07000ac05997fd6e1e8038693282107018480e000beeb01665ff4797ad6e684d35930c0ad6d109dd6c23c0aeafaf0a42039aa00e0015668b80e01c002b9d77ad800176862ad60012002c5ea00016109, 0x1815b42711e694c240056e5fd5809f13c21647d84af8684c209d0d2650c58ed91f000bb446af8428cf02531627ac580013cac2d1d84800a36c38698005f75b97f32aa3d580b32ff01cc14841c05e0c244702b5ed5cc698a3, 0x330c240013eae413c16d1e23e0017682a09e002b72fea3d5809f00e48248069aef5f047c522145ec13d9a867ad6d34070005db5702784a64013c0013ea3d5bab02f501c34d77af823ec2184b281a4038002fb5f02917b334, 0x5debe05233427434984b283b147ab09db68ec5825572094002ae515a36bf4b35666014802530cac2c390a1775ef58c7a2f23284299ab2627a128002ed09418846b35428be0b3167642c882604a000c22b75703b05e9a2332, 0x3815cc688d06a0d315386365ec01848006104217c300000bb4318630003d2bbaf2684700693282ee0017dd1e01d5c815d7311d5b97f56023e904900d35debe07a0a45e4bb97b10a09547da61670004268e0f2216be49093c, 0x684c30002fb0c83ceb00f42cecd8603426124eab355e6180017dd602ee0ac903506120000756061ec051f9086505dc00065276be0b38005f7582b751e01d5c815d732cebd46997760a70179309684c985f19b6940380056e, 0x1a43408fb506400017db0c11c3cc070a45ec4249e30ea38d08690d06a0d05929d8098bf97e332ae05e18b0001e63d09e30e684349870005f642c84d65056c8e8f301680c3ccc23f650c38002fb11c3ceb030c148bd89e13a, 0x2eec24900d06514718119560c5dc002fb1e60387a02b61e8fda3aee5e4c044756061cbd852566210d319417c1a4c98be0001e7580b31085ecca06913f64ccf0bcb4c00147987d7568e0018b30c1e64249e10b61d471a12f8, 0xa3e2f8cd3492f800007575a39476b68bea425f1913436884fcbe0005f63cc7a30c62c5dd93342180c5cbe309056c05a01972ee00060577694c08ccb0900003ab023f240c3cbe000640c59860f3ac03d069336181578be566, 0x240be0521db62acc89d1db0004f9989c0210cb57c56bae25e8bf33cabe4e9848001a43cc7a34701d5d49f560620341a0b256a0d3ccb1200cebe0521db5eccc89d19a0003d07980e2ef5cabab0468f5806017cae847992b02, 0x3d079d6001c5deb92f027d5d5a3b042f8d086919a23d47068309022c51ab1df1449b58ab436444f4088001a43ceb01963b6d1194011380421863375f05f808800ac15c1831082f45e18eb0c0015668b81102200079d60, 0x6220a8bb800aba3499fb2aa46348000d2212bfeaf1772f8c185e26f6a23389cb2e6a466469000a36c1cbe0001a4426af2ff2463c85f5706a43409cb2e6a265cbb800a3957c9193c216d4c9d351658c6483aef4dc294088d2, 0x27d5c83288f648d02b11c16321302684f5e2bd9a519720d580798bc60a668502a867476ccb800678d38eb9db000c79973396106680051c628288cb8000c64fab9065096135a89960014708f177622bbc9017e00146d76b0d, 0x6a8cbc080100015668b8100200017daf5057488089783340000756017c13c902ef2f00017db05ac0bd415b1117c341a834154e13199325618aa0e017817c0019832f210418bd17863a5e00034264c2f8cdb4a17c0017d863, 0x240017d93e6335c9a002b6080017db0264acac1634aa3e130e1340658669842ff62e42d8100027d5c82782dac465c002fb32c18c9f5720ca23ccb82d056d28263326a26697faf127842c90907acccb10b010668aa008000, 0x4f1382f666e858bc8002f677193012000bec9f57211e1943199602065d8102b609595925625febd8091796728590b8a4678c155430865c040001dc42ac999d2a83b65e4001c22f2c159d0111480499c81200145aac012, 0x1e547177af3210c909011ea444800013921223d7b0105febf99519719c0388fd2368812ccb80032ecc58433e66cc78ee19b64c65c0010920c04980b3e666c20cb328684778cb8005f6bfc5e04e332bd9932173bc5e5a2196, 0x620ca4059c365d5aeb92f711c28d7b00b001452ac80b0160017d9095fec1879d6e272ccc9033e32d5798ab4214085cef34460a9b4beb3765c132b8d722760000813b5de4800051c212bfcbe3061e6418903242ee4788f000, 0x4257f9972f802d830ce2760028e1095fe5f1831061e64789c9202765f80588f2eebd80900b000bee8e1095fe5f1830f35e602d8f17d64c664cdb560160000902e5ec5f4002fba384257f97c60c3cd79aefadcc451fb4f, 0x5ebc6b48f423c0017f32a212bfc058f201cc069190602047c25b4420c00179b0020c00084aff2fc41977af3210c05920ce24002d7f32a610cd8cad5ea462f1a280b0005f89f0102ef5c89db2423cd008304d616cd984106, 0xad29b6b92f6148770eed662eece0325652ee0019eb3e27e5dc000f41e6302b4d5e1800017d82c05cbd57faf124233c839202760009090b27842592346274c758f12000048416240650c148f107602c90678cf000bec17240, 0x2ce00177af3210420002fb5fe3d0088f361ed1d215720585dc473445ec290ee167673594520005f64257fafe6544187a0111e6c3da3a4201d5c9792ee2ef48c473445ed5e852106000bec162f505c4ec7a0f3180d1d7730f, 0xa382ec5eb2317a00084aff20c02c0893901600120af5272000831095fe02c79178ae4bc09f10801600084aff20d5b85200b1e4c048413e11e0408fd725ecd10268a2096d02aed5e27259c830005f6ccc2733e428760bcb44, 0x13ebdd8ea1417a0008490b5f347090d1f64cd409d56520c000efb230962840000b022bfd818d327842c83b42274286b82fe6542f691d6facc044002fe65548eb3308428ca15432f66a6505e800a382f59909f142c7450800, 0x5de4e98cb401a60005e80ba38bfeaf8a41e4c048401009647da20a400002e8e1390222f57f8f22f15c97813e2102f40013902202e8e13c216d097793a27c0418c8a1ae4ccab182d334d10830d309641ce1d5d17acbeb813d, 0x62abd82704c000bec2704e000c4d7a04c0980017d84c0980005213c17a42cb3b196804e99a0101a7598259de6885e0002ef5f0422b01211e6bfcb380017a2906993c14a41da332419e4e8ef3342100005210b2782f408b42, 0x69603c07800678ce15356b4da03da23365e477868b4201e002acd1701e03c002fb0c8654002fb0560ac000f2a3802c84b182fa280bf000ab8c68be800ad06557997900002eb01095ff579378bc09c0007951c016424260a0, 0x32e00069178ac04857f84c01e48eb9b1317e7641734b69a658cb80019d5805213a32c0017d82e05c000522f66268545f8001e63ca8e00b09d5b8bcd732125f999b3961085179b3827c23cca5725ecbc8159951402fd92340, 0x688cd8ec1c3000bfab755d2fcbfd371092164868e2fc2ce27c6689f000bb41556a19a0028a89f6754809d0cd676cb4bd89f000bec4708e000c157984f33200069178ac04857f84c2475cc07997178c558f0a032cbd1a582b, 0x382661971c355076d9e02b14675d8823f00002eb01095fe2397b0a06262f02619532cccda0b1e42a000cb8d22f158090aff1e666426313140bd98a88f11c59eb9521aeb591a4b4327e0b8e1b26336774001971a45e2b009f, 0xac0bfeb908e5ec281898bc19c5f88612427ec9c670001495817fd7211cbd85031b5dc28cbf0001415c82633966c5f8cd34a63c3395433c3b628eb72f2380338000d22f048cbe560242bfc799973334704f8a0626bd10ab2c, 0x3b65f11faf611c1997a33368359ccd0005f61983300033465c69178ac04857f8f33325e5841c3acc33954521aead0ced80032e348bc560242bfc799990987745e3156848fcbcb08accce4671dca435d5a499a000cd8858a4, 0x1431ddba3b46e76d2044b35c6addc24100097145486480002ac23746e00003a3b476002ac23b476001185494c031c4b233398814edc774b8a2a431dd000a6d4bc863b60028b558398730000d22f1580909235fe130cd196, 0x7569c00023b46e76d37800a295689692d001452ad9502a00028a558ab64508a000a29566ad8fb1f60004b0ae7ee908005593706e0000073726e4005593726e400514ab240080000ab345cc618c000775180043122bd30518, 0xce70d9719b0ce000bc560242bfc7997909845057096332c20dd56666cce6358cea42216bab49926d0ca9aa8642c785e085000bb442885000bb41e83d0001602db605e00017685b0b6001768580b0001385324e00028dd5c, 0x10abfc52196ac048c79d1c33213866d712cf5c8bf08e218bd9790a01a228d9e0d200042c9093a2ce2f58cb4010a001210ae12c31e2daf01a40f4bc360ac04857f8f332e66442a3f5ecc544788e17859eb9521aeb591a193f, 0xae4d009db286880b02c84c18048020be97d66f060000334348bc0cdae3580909232cf5c8bf09f5ff470472151e6bd8cc8a0218c4d790bc146d099e13954cc909f9983b0d10668002164fd7f8a466c3d2b41985e64fc0019a, 0x145aac1c438600176830060000054b29de68c6bbbc336002acd1601a034002fb0b4168004d232e65c004d19a6adccb80009c77c9fd1c2a6000918bda46d14070bb27e0006684e3bf472af9232162f46996727c0418c84f, 0xa96bf9951532f04857f8f32f213091d1c0b63ec6391484a028b3d6627c23c0856a428c22b92f617ed58169de6168545003e0b404806b24678a70cd9bb9e13f8a22957350461b8d906060215b713880b4001c338c65ea59c4, 0x60abcd8593e11e042b917e5ec2fdab336056030ee01201a0f82d2146488fccda9c1a26ed793ea9e06514a9448d50ddcd4111ca29e7a4d45600340010b1495817fd7211cbd85033c69c28c922ee47e0028a5580180300019a, 0x54d48597b436aacd5aa1c20b42f18ab1e14077051af46140f8cd9bb9e13fca22967350461b8d906060053c2b6e3350e380d000668cbd4b1f631c8a4251815b97f32a2a65e0071215fe3ccbc84c01e48eb9d1c15c25a2d80a, 0x1cb3d678ab13373c1734b23d1189c6830018000cbd4b2f048e8e1445650466a0303ccdc4cd8003342b84b0c78b69087d91484a302b700e5fcca8a99782475cc90aff09803ccb82da963ccbcd1c0b602806b083806e99b0ce, 0xab6508068003349087d8c72290946056e5fcca8a997801c4857f8f32f213007923ae7470570968b616ccbd4b05a0350a996ae4bd18f13ea435ac501d9178bcd9ab486aabdab230837416817040018cda35b267d670949c36, 0x144a89ae80b4000cd5493122bd3052ea61460638ae12c011181dd482630801b937116d210fb2285421292d4de9c03385b6c00302000c0000b68d3f70800000382d05a0028a55b2a40b400242014030068d673403000514, 0xab3458ba97500031c570968b6fc09899b001452ad131262002acd5b3405480000c00435aa498915f4606398c2009087d91401ae548a92d84a508000c09d13a9620e50013b6764e95863000005aa1d4417486700143c2d05a, 0x5701c4d238317600176888110000918a421659c059783be34c5e8f21764eda284f09e0028e04e236336b99d6001562ada1d38e000039a03400028b5583ac68000514ab04608c00000e5d4c99057e441400559a2e64cc9800, 0x23ef4e7802c456578003b7004ee47b17f18019c2d4119127589180b17a29069978216472ae9df27e59e6eb2a020b1027d6e9b93ad8091f2bcb1883b2868937c44231206f445d9777a44ed6e8bb00146de513b0004fab908f, 0x2314661344b340450e3a5c8fe2ecaf51c21202c272ffac033532a5d0995b8bbd7301f3b8cf54ba989ca1254f2247280d5516e80705d8005f60700e0005f60680d000a36f40bb80024613c058a41a65e0859df2ce9785c267, 0x4ca974eeceea975302827233d53db8c24aa2060891ca038dd00c0005da14028000a652c4ee80000e55cab800a2855cab800335524060021ac2bcc4d18284ee4bf9681ec66c82952a77520728c00ce1693000a18e25a8d131, 0x416833d3b1ad520600e5284ee4bf9522d03d8cd8bb72a454ab92d76f12e12a3b53671c0c12309e5780597801d226ae9df27e8e1955322760300047f20a06208c893ac0600019aa3802eb01095fe130270cd01f5ceb7114, 0x12d16a571cc1904c6419422285c52115e0000328c0c715c25a2d4ae03073098bb790673c8a242284002acd162dc320000c715c2580c0978b42ec00556ab43204b800aad4584b8180014ba9851801431c4b26015e626a480c, 0x3fc82633a9300001cff1fe001458ff1fe00001cfb1f600145aad9f63ec00296a3f4668ee4824100001d1723f001562ada2e45c000af12d12e0328c0ae12d068b73f6200460e63b743a00057096312321fb16e000030638ae, 0x18e2b91fa3b46690641aee318bc0002ee12ebb8003e352cedc4b0d621c3207ebf672aaa098aee0003ec964265500028a55aab64b096000a295647e8fd001452ac10e21c001e63e31aca580056017a29069d6952a002969f6, 0x60cc240052d7ed19c7d92c01a26581c848b43589889772ac18000992e2ed98180000e9a981000a2e9a93500000e64d8000005816a9dd480cebd66ea3e1deba5f75115d0be4000c0058b1070a289d13adf12c35ea00006518, 0x1cbe64482547d375620e145137275be158c231759bf9bee20df30e000bb412825000bc06b00c014c0181309618ec47b19b39f21c8a9cc7dec34000912d0ec586000aad4584889100003057096386438e399b39f2408a9cc, 0x8a114000025e03580600a18e2b84b30e38643987bf23fd169f792d61c0000651815c25816957a34fd9ca81861e0029dd4818019c2d1231a613c5210b2ce47c160106504fab92952f1574059df27eca85eb0120e9b87a08f, 0x140082d53b1ad521782f961ac385c04562137574a3ea22fb5e9962118439b0b0f61c000601231a613c5210b2ce47c160106504fab9178aba02cef93f6542f5809074dcb1070a289b93adf0ac61186fe6fb6d37cc40002fb, 0x1ac0328c0c715d22502a2946ef3241897622001780d6008029323097a6c4584800a5a815182374c921d88800a2e9913200009ea54918a410a4f19a178aba02cef93f6542f5809074dc28c5131c1a642cb391f0584fab90f4, 0x4b476800516ab074ce9800ac02905eb0120e02e8e51f14a33c081da68833c000040143597830d612c44e190e20ac5987bb882246978000a295608d11a0005ccc79027e2c5800559a2e63cc7800ab3458b9973000c2586af0, 0x3f67ec0004f52a48c52085278cd0bc55d01677c9fb2a17ac0483a6e1462898e10b2ce47c67b3d632d00638ae40a8a48d1d361320df8a5c5152a0931289a8c34000071c94b502a5a61200003a293b49a91bc904b40028bd5b, 0x632d000600a15cc3587b00604c69dc31b62d154931289a8c340052d514a154bcae636002ad55b50aa14003006225cce989a770c6800556a2c2684d00000e2e988800aad45c5d0ba00031c57096481168ff1fb8c6c3c00516, 0x9a8498a109725b03a8d1312312122d91451aa340020915c259db9cc7ec981468021acee4bf9681ecfc946800ab26c4d880061cbc00204f52a48c52085278cd0bc55d01677c9fb2a17ac0483a6e1462898e10b2ce47c67b3d, 0x9066304ba5c25aede3f96e4ec0b66a41124ca340019a09e039872f032e48cbc55d61a714022951482149e33401677c9fb2a17ac0483a6e14642cb391f19e2899eb196800328c00a18e2b84b489600c09dc31b3706c63f276, 0x514ede5416e4ec5426a41124ca340000723a47400514ab04748e800334c397819709ea54918a410a4f19a178aba02cef93f6542f5809074dc28c8596723e33c5133d632d000700ca3031c5730d38aa3502a29234c251bc90, 0xa2c7b4f6800ab49f53e8004ae8c120b0d00145eada574ae000cd30e5e065c27a952462904293c6685e2ae80b3be4fd950bd60241d370a321659c8f8cf144cf58cb40019460638ae51a8fc8ea3b46690641b0231825d2e12d, 0x18e259901cf2308de33c5b485039383b83f67306405b372dac2cc9128722195af000065e6a1c54ed1c5958003344b52e0970182b949b1ba5d4c28c0c712d242421cc26319d380e261e3953f1ee8eac800027d3db1d587800, 0xa302b84b09725abc08a41a2dcfd880118398edd780003344b52e0970182b98728d4c8a4d8db0d31ebc00204f52a48c52085278cd0bc55d01677c9fb2a17ac0483a6e14642cb391f19e2899eb196804fab900ea5d4c28c00a, 0x33413d4a9231482149e3342f1574059df27eca85eb0120e9b85190b2ce47c678a267a038cbd4b150f4dcab2b28650c000d601ae554680001831c5709661ca35322f08b52b8e60c826320ca11142e2908a100061ca353200c, 0x2f1574060ae12c57896a1d22850ce646739ec8183002286000cd21d22857896a5c12e03057241526508918bd14842cb3b196804fab952ea61460050c712d240e79188cf16d3805b6c016648a8d0040118d9fb46e50ca1800, 0x1e81319ad2260ace0689dc384c988400017a29069908632489a41080002fc9e10b2420bcb38bd23ecb1a032d000bec0813eae4191a831e54ecb00013a54f579a204b54e0017faf124241d8700018e2b88a92d906bc000123, 0x1462898e10819ecf46982a4e0a342da9c32f0e6a58a8064e55b19451ef350860005f60c8190005db5704682a244bdceb8a3624ceeb502a000c387a1993846619690c33859c8404b63a138840002115809089f5febd90a1d8, 0xa3031c57096228bc08623b39e4614680246e99137a408ef20ce610c0000308a2f0286630a10bba5d4c28c2a82184c486000334451540fb2462f427b0114842cb388f52a0380811f6882149e3342f1574059df27eca883a6e, 0x2dcfd8cc3b73984300023b21850cc63020182ee8c00a18e2b84b16e7ec7fa920020088dd3226f48112cd71ab7706600018c6040305dd1818e2b84b1571fa4b62d1fea32009321423f6fe8aa000a28550a1000286c08060bb, 0x15693d27a0006693f252958bc0000073686d0005593686d00023340a76d4e00012c030571437ec45063c5a21947005d6013ec1990002330000060bba302b8e60c876e6310ec9022850c0000c1774605709628663086154]
private def sub_c_0_1 : List Nat := [0x4c89be259ae356ee0af00025a550af154000030638ae12c50e2d19825a50c000ae18e258061438b49708651c09c2ee97530a30fd87d914330c08c62a82629c1468024c8a5d4e4353686c5780e54f469624198001564d29a5, 0x735006071c69326626a1e6496cd53b198001580f40a76266600015e2a850c8c00c177460c619800435946b952dc3d9dc96e000c091da374c8900cc0002a850d1d80c177460050c715c25a2d15e3fc3218118ca4800802237, 0x19a13079d6eae603cbc94347673c8c1544e05792e16e52687633c5b080a3401197008c6d1b9fb2a152ccc1a54966e4dc3b8018000cd05b19b5b9ab01054ca74b3b6c6aac22908ce496000879279326940019a32f52eb009f, 0x50a8de4ca4b00145aad9e43c8000039da43a000b723b8ff0858019800107e3e98c2dc002ad55b4e85780052d0105500052d00a50c000071764300055aab6a205d800a30028638ae12d4ba9800c1764328e1090161397fd60, 0x25b0a13a00030e921db30316715138000a2f56d242480015668bd5b30e61c00154230400988022bd07d2597f4de000860c733092e3eb021666323fa3f76c548012854c92a1258002184b11d9cf2311fd0eb027ef150f2002, 0xadc5e426356020a98b3af36aac22908ce660001973f665c00190018190ede480b365c00066978ac04857fa8d2475cce61ce60cc800029ca0b4116d306001402815015b6a700000f098a34000fd4e8a200052d23040098915, 0x43203ab984f6820010d218180cfc005584308600051bab8e599d800aad45c530a60004c4801186751f60f9972fece8000cdadc4c4801188fb07cc033a0006b8a91ac87ece40051bab8e9d9c00033402eb01095fe3cc270cd, 0x68e110c836487e5d6388b962a7c84ecdd0aa000bc123a38cc066d60242bfd468c01782e5898bf9ba280330e055d1c05c80000e5d4ba8005da1102200091d060eb347000bec2a8550003946054b48a910271df68a002a5b3f, 0x3341582b0005da1582b0002f048e8e33019b58090aff51b5b8c4a74a5a40098d1aa77520728c00045783385a2184b1300af018d781eb38672f1459899674438e19c78a8920bf8a6676ed6a5830682d1519c82256155f9b5b, 0x2624008c0022bc9bce19c74e019c7292c65c624578551c0938f92ae0004b063a9c6709d0f9000334a18700003129d2969002634eea40e50045783390c2589805780c0aa1599c24e4bb2b2540b92ff0f02a8003349ec5c800, 0x21659c8f82c11e54da7d7020ec6596b707fa05da88005f605c0b80069aca9a7800ababf866d6e69a000cd28b698000cd0586960021443c39854a373036940017d83706e0002732ea382b1a480009c77d9700000ca2063943, 0x2184b15732e6920ddad8566aafd9ab1fe398321a94288e2d31aa800ab906dab00065c019440024de71ce190e2bc19ca19182004c46010c18e62457a4f3e4d29a5b4c6a27f9a94716aa001a69fc6a40002751c24634c27d5f, 0x6c30d4f90561c0ce5af05509d472af92309e42c5ea95ae059c8393e020c648fa6eae4d01943441e816420be47506bdb580069a7b1b08007ec060e60c876f24059b60000019440c72864c480118004579379c338e9c0338c0, 0xae059c8388f020c648fa6e65ad107a31d082e21d44df58ed280034d3e0e2000260510009379c321c19c2d10c696d305c855958cb9a8a5e6d8000639432624008c00200c579379c338e4b1382886c0625a50af0ce394861cc, 0x1558770ee0008cd02c866d60019810c4c14b5182852bb0625612b6aa0028a15d2ba000a19182004c47292c18e00833a6f00c578e19c74e0a21aabf36c062457b4a6d6db0f90561c0d782a84e2a7472afb4f24613c85a95, 0x2f048e8e330242bfeb01ae357121e112b6e8e585e3131273adc69ef4aacd5d38001ca334bc560242bfd46923ae6c558f0a032cc4c55ceb71a7bd9e396000d34f79ef00066940b8d000bb41b036001558768ed00001c7736c, 0x286d28aea852304028d0c02184b0c48af4c09011836b830edda4b6c1dae85aa8001ca300bc123a386253a52d23040098d1a4c02bc8600c460a15aaa4e670159b5c2876edb076ba776a8fd14a40480000728cdadc6101b0c0, 0x7d20009615369f5b9a4bd06c0fd9f9bd16c265dab3d26ac000cd3d27a400003a854522ed1721e4eb265e900000ef45e88001768b8af1c7452a164cbd10008752bc187a0001b60ed742f280012c18ef15db987398fd9d5800, 0x3de9559aa55000a148612c34a25c0c4287ec8cd02a1d4af218d280050a43063bab166f29ab17819a48eb9d1c34a61d0ea576d6ed51fa2990c6940033050a430963607eca4d20a297a27eccbc07a96fa4d2c0134a001a69e1, 0x694575429182004c68d0e5180430962886aa694643f643a95d2aa3f453218d28002583007294334a321fb3d030e6c4da28521831ddb303166f2a2eb5612e5e066836ac0486b72ff3091205cb380acdd1cb0bc62624e75b8d, 0x6ac0028b55b3e67cc000962daed9a5000ab345aad96d2da0028b558ab672ce580028646080131a3443063b4a50a574d28017a25792abb66062cdb60ed6ab07d2597f34a000871c3735150533550006b8d595287e95400143, 0x50c7d238a8600050c8c10034a72da51f6a343946010c50a574f9bca6ad01ccbd4b7d300638beaa3848c278941484f08588566859d8e93e63247df5a1666433d7b92667b35094128000d350a3eb000cc093bea000790af471, 0x86cd12530491380010ea604830d8002ed02c0580034d3a906c0004e65d4705c3fd00019c2d0c0a3848c2789c17a290bc30127842c4295320ecd18eb4f4dc27507cdd9beb11634eb13a001a6a0f41e001a699a50ca180010c, 0x8c4000874012fe5787290c25831da0b451384240584e5ff580918cd51b5ceb71d55fd0fd801b47eb0f21b897846ce05c89c000d34b5c37000bf8ba2fe0010068e12309e2705217801c42dfec1b02c59d8ec186e60408fa0f, 0x334a86350003c87d8874012bc72c639432dac0da50b36d8d562a17f50c3946009c8c4270001f63c85794316d396430960c721202c272ffac048c66a8dae75b8fa9d55fd0fcda4358788cc4bb3817327911b3faa7536a954f, 0x66ab0d074de138001a6a0e41c000270cdadc02eb01095ff484ca5725e42390aaf614028d9e4d1000669512a20006695349300013866d6e01758084aff1e619c72beb61083d79cdf27c23d61d725ed3790a8a08d4cf235800, 0x66859da7a6e146c648f8a268033c9ab3d9a71ac0019a9a534c0050ea22a86690006604da35800004438f215e00c19c2d143396d29b60b318e5b5819f61cad560089d21202c272ffac033479d6e2f227235b36926a8a68cdf, 0xa9e7d57f5529ed3c21fd553fa6d2aa46e3e425c4e0000ce3946051c24613c5e8a42f0a558093c216214a9907668d3d370a3144c718ea0f9beb0e75cde58858a6ece800016a35d1c24613c5e8a42f0a558093c216214a9907, 0x6604ac918cdae675ab711293c68238afe8466121bc596050d89400028646080131a343946010c18e694e596d3ecd29818b32500082d0674de018af1e45111514317f1391adab4e821202c2715f8c4bfeb00cda9753146d6e, 0x2f0a54d01f613c5d58093c216214a9b6020ecd0b3b4f4c09b88f8a21e80b18eaf92be84ddf41395352d1012800157209c130005fc531a588952d103be00146ddf1a5000d350915f00001c4f09e00155a8b09e13c0000584e, 0x52ac387a0d2278d088f82c668008e390e2bc430961a03ec278baaf96c057d09a6077d04e54d4b44084c0009c28646080131a343946010c25831caec6b00416833a6f00c578871c338ea2138128a393a09184f8e22f4520d3, 0x6e72ca610278c4af666cff5b0b825a2bd000b4a314620014eea40c09b8af2310005da09c1380019a13aaf90b2ce4fab954b02cef955b73984231df00098d36d553be0015b86684eabe42cb388f24347027d7020ec6596b1d, 0x566b815dcb59e52da79ab5566002875115a0b800054b9772f556cc0582b8277cf1566acc00143180af1834b39794b960d30a6a77699d345b00002d2e91a43342755f278d0a8e04f21659c8f82c00470c8733f02e88155c9e, 0x2502728d0e5180432b70d219a13aafd1c27842c9084f66859c5ea95ae023d8c91f20ec3996b4019e28d8eb3d4270060da0f9beb0e75cde29c4a8a5c6a9baba5df1dd580b715ead89faacd6a14b0014443385aa967756e2c0, 0xd35031f5000d3ca99431cb27a1198486f1658143629c000bc123a38cc066d60242bfd468c72624008c0024de71caf1c34e0a202d12c50e7d5b00550aa00003143a5d4c0639312004600126f38e578e1a705104383385a, 0x296d3ca997819a48e8e5736604ac890553407d9b02ae4c12082a80018052da79532f048e8e09c19b5cc8914c6604aeb01215fea340126f386438af0060ce16894143263468864015fc7542acf03fa5387028c9ed1b8fa855, 0x85263d4380043a981fb21300052c2755fa3842c2796719e47ca58003fca20ba9f63401544e0e51804309617819a90091d6e7ed472b9a1d25644a4142430852c0009c28646080131180430960c70049bc0315e38671d44270, 0x750ce0dbb4b7c8ddc2ba8900066944a5b0010d61c9894b6fd8eb8003129421d0be000bec7911f27d5c85f3400cad1025d5d0c8c058280e11ed20ebaf766e488bd2f667c288328003626acc7c3590c8a5570002ea68102b6b, 0x66828851b3d638d000702a3fca20fb1a013850c8c1002624b0a68be3aefd914a5790c2f80016702047da23283387f9049f625831c5f3f630f0d61c9d74b6a25db097167174eb8002ce0408fb2827d5c98092c18ef8c59c85, 0x296cc28e04f2462f580a882ea7d8d005550a270a19182004309628755d122148fa4533ac5f4ac4ae8c1b00be0004302aa8550e52d9851c2462908596702013c8fb446505e0a9b4f17ac0483a6e63234d4a8f40ca6704293c, 0x1554292828646080131a344306389e4122f800bd12bc955db0b31dad560fa4b2fe2f8001f6138394962883fc52d9851c24613c5e8a42f0a558093c216214a990766859da7a6e63228851b4067a84c5f38d2553ac5f000, 0x29c001a69c5512000c4a3086adaceb8001ca300ebd1c24613c5e8a42f0a558093c216214a990766859da7a6e63247c510a368033d9e92a71b3ac950006604aceb80050a43063bd12bc95581bb6166db076b5583e92cbf94b, 0x6064aaa5a851ca3008612c3ae539f4ab34aec35b04903e681600c9e282ad68e00e09e5380034d392ad40045e9587eda2c5f5660008612a8b2d1542c753f674cb99f328631ddb0b36064b1b045f4aedae08c8721aa24a756e, 0x258538b698735c6adb04484c09011804e2a757e5651c69e42c90b4509f5c0b38bd1f52a208b199d6d01549269a85380012aa96a14a18e518043063bb616653a1b30963527a3aab57d203a0084f283470a700028631ddb0b3, 0x8e27c8eb855000154a722947e72c4e12a287468989002304a0a580151065c5f2851ca4309618f4ae8c214bf6368060fdc757d2d86389f23ae9000019a4ea75c0009c25450e8d131200460940552960054419717ca147290c, 0xa774b588b006050d98d4071242f8943b42940028b5583904a000559a2c5a85f000aad45849092001450a509c000430960e5287468989002302709405550a2f8a5997002a209514e3968fd14a4090c84d8d0181911d5f4b61, 0x2d42f8941eb4805cce989a7665a8001d750b4b4861f27f51c5322303cb19d2000069a794f280000ea145da573b5178f900025831ea19c83d60028dd5c73e720005163d65a800007a5a53aa114e00001e9fd3ca7c53800548, 0x3e65cc4d0e23f6901268aa3063b9d0c5d1d29e9d5c48368528000071d23a4005561d23a4000071dc5804e0dd7423b8005561ba37400559a2e60cc1800aad45c550aa00145d26a4d00145d28a4000052aa453b29d4b4f6892, 0xab5208612c18f4b69da88a344008c09c50a574a51a03ec278ba9fe426a1d57429452580773a17c636c6d800aac36c6d8001da399f1960001558730e60014b68d1312004602ad48a76574a599750a2714410c2945aa03bf5, 0x7e0fc0012c18e9381e9c86ee159570004ea3e53d00017c60dfa27500155a8b8b616c000550927a0fcd288002ea6809494a2d40007c91184852800514ab044488800a295647c8f9001452ad1292520008111a2690a477000, 0xa6acc002ed0a614c0012d2604b40034d60cace8e12309e2f45217852ac049e10b10a54c83b342ceca93713e63247c510a368033d7b92e67a4c281930000cc097ab3000c194e12c18eab99724f07f539bb9c80acab8002fb, 0xac75dba43f9511b9599a157b5b82732eabeb7069289a384292793c216f3027b422ce8c48fce10588c891000a3848c588bd14877c858a1646bbd368116442949110a20eca48500009c77e8e0a85b800066980adcaf40019a, 0x690002ae41d6900028dd5c758ca400007a4b49991800a37571d2322000d34ffb200009b59056e2a6d3d5700069a7353680030f52ea61f660ca70960c78ceab8969223915392724f65c4880010c34121aa59753ecc194e12c, 0x8feed10c35500145d21a430008752ba489509440010c2ea6807709e3eca146da9c0aa4b063d1a2624008c20929665d28bca7422d84d27a831219da2404524a1db187357120912ae6412419134849c48800323a4eca5a40b6, 0x756ef80055933a674000be250eadd6000600c45da424186eac00556ab430c61800154249f9ba40007d9428db0aa4309612200657928b9f154249f9922000578ba89e3ec6808612c6aafcc5f128768e7c0017513c68121983, 0x65d2a40030653893927b2e874000d031a2ea3b84f3d083b0e5e800076308460c3900155aad0c11820007b1682fefc60e8006006807731a3ecc450ea187569e9df0be3063e4c78b67e6ef0168d4742f40005561a83500019d, 0xa97532a73180007d90e909016bfeb004e4c319cffb182fa280be800229470918d309e2908596723e0b04293c6685e2ae9df27eca85eb0120e9b85121f43501a5e800a975314e10c25831e4c9d739153a1d46755d21d22245, 0x5b53340009e2f033491d1cae65f50d322a9c5f4001a0218154b51222587d90ebac7e660dd5ba42ea3b942b231b6a70639ab31ef40cb803a9746880118412c09e53b64532a65e80b09c5f4918cda4f5cd8c21a95200260cd6, 0xca2c911a328113b0003e39202c85790aa082c800003604824cbd4ba985d54e10c25831cbe84e2a757e8e34f27842c4284fadcd08b3a195120408f9c86500b1a21d74410fe2a4e93045f4003065392e266adb9d200281cba, 0x25831cd01f613c5d47716a2448758d3a4758fccc1bab9530a6243c24522d9e819700746898918604f28becec67475e769c8244000cd2729da00027153abf471a793c2164844284f68459d4ad7011ec648f90761ccb4160f4, 0x5fea3491d736751c4e24fe000c454290c2bd2a4811739eb1c4f04fd001458f01e0000e860389a9ea0018031187e5a0cec7178426a54800600c44912851b6154860ee634eb203d1a00657a389c36185f4002851b6c182a90c, 0xa02000bc123a38cc0912852184b063d1a2624008c15d9fc52e03997a9675c939c8802fa67f000244a146d8552184b063b116005f51f91d9fa65c01900230575e53a19eaed84d0be3571227f1d79da7228000019a5e2b0121, 0x57b0fcd73b643e86aa75509ab544e200017c60df9d04000430af5018ac5fe1fc20a9486281502000eccce8be3070fdfab00a040028012250a36c2a90c8bc63c5b4fe00657a389e02d14061f91aa9501e7f0003865a048bb0, 0xaa4b06397819a48eb9d009fc7ccb99d3135408cb803a975328d1182baf2a823b3250fcce21d739153a82a1a388002a5d4c60ca72a724449c88e43d050004608054ba98334bc560242bfd46923ae64894290c18ece8e2456, 0x10a4f1a12951e81948f82cadccb9918db60c31e8d131200460aebca29665e7f3a239149de95001648da8780053865e5c54b56f3515b4ba5a2b5a6350000146eae3a2744002a5d4c5395390ca2287491643cfe000489428db, 0x5b470cb409179f0f4f51010013e573ae6a10b980052d5394be98d32a674d27cd359f2000912851b6154861733a626a878032bd40a54d0f0004b0f985513474cb9d047664a1f99c409d470a9b4f09f5c2af90b2ce23d87319, 0x3d42da2f3116005f51fbb61646ad1a448644fa676c7120200203d1c09ea554290c18ee8588c5e31eecd14bb61646b918c48744fa676c713d400027a951e80b0912851b6c194e10c9f2b9a7d0032024c96d8eb46c57a81c71, 0xa047a8000b6135178e2000a34575812404c9060a5800244a146da9c0aa430639c409c54eafd1c69e4f08592110a13eb734266859c5ea95ae023d8c91f20ec3996b401e8c7432d0f20346898900230575e514b80e65c5f128, 0x244a142a90c258404490c37491d4f99010004886d85520252c019ea2fb3f48e9010005794290c3887aa2f47131e5a280c3f23552a811ea0005794290ca1e63c5b5023a701e389e0a040025441848743c0010c50a710b99d3, 0x50a488809291383e4888090065792abb215424a2cc756005ce240bb0014b40180801271caf22950a8b85dc99012000912851b6154860c720261d0ea573e474e4323f23a52cf5003200460aebca76c404000aa1872b0a5800, 0x4de70caf0672184b0bec716a47ac2b2866ee8b80026f004860aa09c38e70c8c100262578960c73407d84f175412ed05f1837e661d243b68a82ccbe80000f5089100000e4048080000d5029cd3aa7d4f4808001b6154860c7, 0x7e66cc66a434805f02732eabf15a5392309e0dc85a62ae059e0490711ec6596855000e906eb4a7940000126f38e5508c1000ce4b06392da902729da9c696d31170aa1ba249db34a30efcd170002a95229d901244a704e002, 0x3e8002ac2242fa000338e0004430fb0bb6ac36c0034d3e82ec0010c25831c2a8db538c185d8022a816833a6f45c404af51a2624008c09c38671d0c1224e0f28be9eb0ac3814335b8e3411a93b28dc6b8a93393db0fe1e56e, 0x63247eb930e680ca07a05c7ce6bdd53a00e81d00012c2a95229d9012447ac6dd040041548623b39e5f5fbbab480fce411e04fa7d1120000ce552a453b202488f58e0538008af0552184b1cfc568e290da93f33db02a3712d, 0x8e25499cbf33eb07eb724321c86066a6f756cbaa5d4c02c4741bd4e6e6c88139f40015720826f00070cb441f45c000960c70acd6c338e0004578aa055218325db35f6735b86684eabf4708592109e59c5ea95ae04f847810, 0x3506a0000be250ec9120002a95229d9012447ac6d855258890fa171318fdcfa0002a95229d9012447ac0115e0ce1d1171f43eca18fa00025941063954a914ec809223d6159ad8671c0008af0552187d188b027ee825819ed, 0x6b619c700022bc1682a90c3e861d0ea489509602715365d57e8e34f4b24f08592110a13da1167ae023d8c91f20ecb41622480c069d91a80e873dbc40c0481d0002fb048090000022bc550638744e01d00027045c9c000559, 0x2024880115e0ce1682a90c2587ac700db0e88fce3c9945403827d1cae64257fa8d3aa7d138311600c09863f78e28243a0002bc4309639f8ff1c5219e07e69c0001c747e8752447f3e8000aa548a76404911eb1b64b063856, 0xa3842c90c6e09e59c5ea95ae04f84781063247eb930e680ca1a20f40b810df3be835ef9c00091386ebe8100030e5b42a92c2e2631fbc100003e488bb250c000888f92528fce3bab8ff20921a70001450a0140000552a453b, 0x2428d01384f2cef8db9a95ae023c0831923e0c883b0e65a33da24731e80d07539973cb89f3800a36f69ed000a37571d4ba9000008a91548204b0c38552dafdc59d022bc19c860c70ac3819cb788e35b9a90cd81413aaf92d, 0x218008af27050d040949ae2948eca91402d4446a453b7ce264f6d028b315921be70005520823b23a008a91872da40491306538578338552184b063bf716740a2b0a67ceea6a1d447b551466d23a8c1399755f69f51e8e10b, 0xa04fa0faba90ac3819cd6e1a43360d84eabf4709e10b24213da13342cea56b813e11e0418c91f20ec38678f4146cb432b3d63a2c92da0f46927de2075586e403a0005da1d43a800a36f11e20008e300635be80005503a0c7, 0x5da07c0f800538e612e84e7ce0018329c4bc974efb9800146eae3984b6000af10c25872cfa2707e61d400548a76a700115e0ce5502a90c25831c3a1291f2444b51404e0a18b698735c548a511d477041f3b11604fdc4c9ed, 0x2bc19c2d0552184b063bafa04438e3a18694ed8c39ae794528b511d8b2fa188b027ee7d5d4a5b1c0ce6a5c3fadc34866c1b02c13aafc81a384f0859217ceff427b422cf2420d39aae023c8f81f22e3f08382c70088289000, 0x468f8e4810a0ea002ae4148280002a92c2f03353092392106a8e57322d45c001540045a07b17fa274540018ca2744c00171200fc2898000041d0550920ea5506e8c7a24ed8a95120005503a0dd004350618921555229da9c, 0x18624855154219448dc9a8a2a1d50ec5934145e122180ea000d009e2eaec68b8002a9448dc98c2e20083a0aa1241d46e8c3a914ec8092260ca70338552184b063bf73ec36e2cba9a87512a2d46a8f45c27153828d3ca556e, 0x18f5229da9c2024883a0aa1863743aa3b39e5f64121d600c09df3ab7ee528d41f63c836dd4d43a89052a28cda8d5baa3a618344b6893565311761e51e0e8001a696fa3c001a92fe8dd0fd4c5120006694c2980000083a0d4, 0x2a873d1d87400c3940115e0ce1548612c18e87580260604fde0d0753965b4f20db1fa4b48abb503117e3717f193085d490e531449f443f5fd5b91c22593d47c0019a4fd4480052d2af46a0d075000008af0672a81548612c, 0x1d2ed5dcc10a780021fc715fd4e80005525831c702987534e4003fb8dc4b6930000e8018aa0c7030322913b98214940007400c008af1540aa4b0638b3192fdcb6d227f71b896d24000060e60c876b488001682ff15a90000, 0x9274f99b344ae4c210788e61737e212f643804908c9e509375088003355ae9f00013b3a1cd53d00147caa1cf4761d0030022bc19c2a90c18f084871c338f159240a6a49495fdd262ae3f48abe8a734eab70cd09c2767439a, 0x372325e28181d225c33d398e31585354a39e8ec7285a0aafec8ac1ea7a4240584e660bfeb012319a3cd46d73adc5e4eaafe4233450e3432ec83a6f44155286d2dc9ea248440034d2ec5d8004d166a870000675fc168ea8c0, 0xa395cc849d55fea350d80000547caf10c8ac9203a006a414f0da1543726b91d8e50ce154960c71934e5e2c7112e2bc0c21121d07a4c915836fda0d56e1b6d3dd49534cabc1088000e8018860022bd47e9053c3686b863954, 0xa786b8dc9b41b670cf247f490fdc59bc512e2bc0c41e7ec4546d8000e8018860022bd47e9053c368550dc9cf47619c2d05525831e2b2484230f09689774c2cdfb9cb1b74919c10e69886e4c8db000669a6a8b8e27500704f, 0x21d44c6392d2bd1b864c5315ef1433d39a5d4c0865327524ed9cb39000548bfbb58a62bd548000045511d8db13c5d5089cf2bc154864211ec5fdf847f604a10001c36188440015439e8ec3a0060045782a90c25831e8fd20, 0x94210e0ce550e792c1b67d82a87400c7fa0512d2bc8ec4f1754231b864d391ca431f8302950ce689265883278a9a2569f5b99c800470996b715369f1040007400c550e792c1b67d82a9fe8143f40123b13c5d508a84, 0x242e6827b342cea56b808f206c38315119b828d6231c9ba58846800334188310005f757691b2a2f828814af60c40028dd5caaebb589523654c1c792fd144594b331fa3acd06813a64b5957d0290c4235a72f83b28519e029, 0x470139975323baea68e34168a0582b4826e24a9598426b73f06e0d0000bec21042000d3d7f1532f0335781233bb5cceb03004cdc8680005f6098130000ce235a79902a6234000c00b55b8690cd09ccbaafbfda386449e10b, 0x9bab126e4eb586e366f9be87f100bac718ea78c6d8000e8018aa52ea60394600022bc19c2d0552184b063a3b39e36cfb09e2ea7fa051571fa4b48aa118dc3269ca8421c71d54c3f672920533f7604631dc88d90c342b70cd, 0x2c4438e1b728e20c0fb1fe412776933f75e0c087900084345e2f436604588001753731c5175021923c8000e518019c2d56e1a43360d84eabf4709e10b24213da13342cea56b808f020c648f90761ccb59402c19e28d1f33d, 0x7aaab4b30001e40085317f4901d0031540aa430961a03ec278ff209a2f029fb90e2aec0846c862ca000010a62fe9206807400c552975301ca5783385a0aa430960db69e54cbc0cdac048491affae6759468263aa3ca1f990, 0x87e594790a60e8018aa52ea60394600670b415638d3aadc3342755fa382767410b24213cb38bd52b5c04781063247c83b0e65ad107a31d41f37d61ceb5893757496621ce701a2aa6b2774409f56e2598002ed1022040049b, 0x2ced3cc8a6e11e0408f862650d118e9929bf26dc42478eafcc95165000bfab70cd09d57e8e10b24213cb3d7011e0418c91f20ecb5a231d41f26c1a22e6ca69413a84000d34f3a2e0008cd1fb6c1d2f8cf18000045788617f, 0x3c8010a62fe3403a0062bc19caa10c18f0fcb31c384278d421622ca13866990adc5880010c2a8008af07400c5fc5316638619c7943f84231c681e3508588f21654903942d12ca3848c278bd1485e00730121654d97107, 0x14c5fd240d00e8018af1540aa430960c72c45c4c61b9820fde109cb466904c48af76a5940041f75e324b10000045fd240d00e8018af1542183c8b11b93685964cc2a4663c8001543726b86800218e438e19c7606eda92165, 0x2fe298790e02ca438e19c72cc91c4ca09753495a51f57d055dfb39515e380000022ca71ce190e1e4298bfa482bc19c2ad24a4b4e693247000008b29c7386438792480e8018af0672a81546397182149291539a4c59800002, 0x31870ddbc53030598001544125c44c8e01a01d0030022bc430960c7606d28a95028ac98181360920454b28001c03403a006004578aa0552184b11f9c78fe9818141a90e454790001a01d0030022bc19caa0552184b063a48, 0x3ecc396d166325fbc28230a100007400c598578f22ca3800115e2a8154960c748ee99258b321c70df82470004b063931192e99238001e43806807400c008af1540aa4b0b341a166631a53602cc0007e92d22b2423e0b3, 0xa5a00c700000e8a148615e4a2340000552184b0638022a85783a0061a03807918743a7d2913032cb028fb1e48ac1d0005221fa4b48abb515f14e3e1c32ca0006807400c550638f22ca598c48af48e4b48abe376b041420f2, 0x30e4b0639f23885cce9b5290c8fc8ea3b448a19fa983480ecd23b4fa3c54e1a9b9509122541d79da721548001a065c960c7492910e42840015b8b30cd9fccb923800a36f0cb30000e87d8f99f22ca0003a2091c47c879000, 0x764fd1202ad2a6cb9a7cfeadcab400074646594960551a03807940a538aa5905276313592b90c43aa14d04863a65d4770012d4d85fa43a48065ea597848848e5440ea38fa9568002181d142a1d4ae3400094b538ab870197, 0x43aa14864ac8304a97d0004faa5d4d9b93706a2242f8000340700f22ca1d02a92c814ab4ff1fb3e4ab400165258154680e01e5028cb8744ae874c3a8564643063a9c00252d549a02ea5a9904861dd49e6b2293a68dd3d361, 0x3af3b6b73078906a4d480055a3f43a25721887542b6b25a340700f232e61c639733a67ee4323f476ed61a8af3186e6428c95f03957d345950bf4ebcedadcc1e241a96240028dbe660e0022fc87512bf40007455a508aba57, 0x8bb215573120007c8681a9002380c387418e3257c3b65f40003a25743aa148623f453218f900055a4b4680e01e465c3a25743a61d4290c18edac7eb123e4680ba9fe90c8a51bbb586a2bcc61b890a3257c0e55f4d16542fd, 0x18e7c94329c55a4b4700f232f52ea612c306901d917d5f4c49424a83ae722a743a508000680e01e4ab4969a9538005200c730e60c8607450a8752b94b3e4ec8beafa624a1983197a975314232e49e92aa7550aa335542000, 0xa97532a712d6735b80734f09e54e8e5733006288b21a83ce70002224332519c8001a065ceb90c0e8a150ea57352004a592c18e4a6769c863e000680e00e895d0ea852188ed1bc865f4000c390c0e8a150ea571a06a40094b, 0x17a45c9f3199715c9a02b70af2ddedabc7cc0003a0d01c031cf9187352004d43b61dadb10ea57218a15424ac63e9f54e2ad25a3c8cbb239290d4d356e5131b954b203405d5e58ee2e69e954800a4ef0de5800a36f2de1800, 0x5092b18fca81a0380d48014fa7c8a5b06538ab49699730e31dce3b2350aa5f356e33c69a1e2a900061c8607450a8752b8d0352004a58c73e4a1896284958acdad997a97532a730655a3486684eabf4709e10b24213da1167, 0xe8a152ba84958c7e541871a06a40094b18e7c9433061c03c8cbd4ba985942a92c5527202b2496f0d6c2715365d57e8e10a69e0fd2510b09f5b9b4d512cf5c0c5d5011e1cd870628181cc002fb0e61cc0021d2181d142a57, 0x7a05a8c78b6749411e10f200050c3990c25834055092187164fb16a7e6340000e001250c3987418ea19cf9ea1a00003a28521831cc3a1d4ae340700f255a4b4d4a9c0027c9424ac4fabe839b12166631db073000be90e90c, 0x834c48968f20001d14290c1c0024af2551a00003987450a430961431c0341800f20122a8490c38ea7ccb9bf38903e404800286380680f2600c44af0090e8a14860c750d2a67e97323b1c508809000c01888730e8430961f6]
private def sub_c_0_2 : List Nat := [0x412a6cf9284000a5c7130f3e400003a6a4c9218f50000e831c793024c8594d48f20001d14290c47e8a6431a90002ccc63b62ca0003987450a1548612c18efde0d1cb3ec7ce4835622aa70008f2192be1db0f20001cc2a92c, 0x61e001a69ee5f40003a10c18e0247930347ea1514b0085263c770730aa4b0f541a25af44cb8e24127b54227a8eb215d58c3252aa4ebced390ab40011560c1d1e8997a968a51f9cb50a43238c9997aa24059162475cd54800, 0x253411d9aa93af3b4e400900065c3a28521839400b0f2851d60392a63e000398552581d004a8518e3c981a3f2188a4f541a7a265c71209132c00772ad1ca004abb0f8eb01c952ad0001d1428552184b063be95f51c5d49d7, 0xa386049e10b09ed099a167ae045c4781023f2c187062650d118e98241b260d08000e8a148615e4aa3c8000730e8a142a90c25831c048f2132824713033968fd14bd13d465e0d12d55a6a4e218f8535298f9ed5091d6428c3, 0xe7412243a4a9031ea5d4c3427ace414ea9d3b54e4714ab0fc5c8e041a9f52056e94e33522b2e342001a696941a002a58740126acd707350a1548612c3af1c52ac3f1c06853ea40add068690cd7a4a249684e65d57e4824b, 0x33416cf58000e8024d59ae50a430d09291f3120d08000123c8700743565b439a850aa430963a4a08685fbb024c8900e245e7e674c943b3342000048f21c065cb68730e84b0f6bf31c4684d08000e8a14049ab35c4309616d, 0x2da1cc2a92c18efdd810b34c87125645e352dada29d36c0f8e541ea25a55c7e9421d275e08c28752fa87a9eb5e1472152a92a757da4b4824613c86b4f2162f4075702ce09c7d13e6daf79edd720ee1dc0035f6f025954800, 0x352dada2b607c72a0969571fa508749d7850e85d4b495e0ab4000e032e1d14290c13238a3ab0f55a000d08e50123c8701970e8a148612a0ee2647147561e1dc0007450a024d59ae218684954481e4004728c01c1040cbd4b, 0x3420043bbf78341d44c8e263e1dc001a11ca0247919755b3b43b8011c1040b68730e8a148612c604990d4ca86c0d14ab9428301dc000770123c8d08011ca3007041032e5b43987450a1548612c18eab5fbb02166990e24ac, 0x69e2905eb0120e9b87a10b2ce47cba89e340a147290c18f0924f0fa6128a675c825862b5ee3e27c2f6d660ad000394600741e4381320b36045b5428552184b063ba1830d25293a77521582b0000123c87016d0e61d02a92c, 0x2186ad429ae3410a5148ee13d040cbd4b18e3007280150e581b012d2ae3f61405625512256345951044ebbea1eaea68e3bc854bc09184f184434a9b2eabe2f4698ad69e61485b0164a59c8391e6329b832856000a54bc153, 0x2d41ccfb3a43405d44f5047684a1f9855412901fb8560001cc3a2850aa430960092da6b8d58f21c10403b9a013c824774297ee8a4e9a640ac5a93d240794ed1f99280120003a0091e43809616d0aa1cc3ba097ee99059b02, 0xe61d1428552184b06396d1e400457a60461178d4b6b1c4f8dfb8b315a000048d00e61d1428552184b0639f6412159fbb021669903b9a91e4005438af7c6158000730e8a142a90c25831cd49657ee7d8f9c5e0ee0009610c, 0x6bb5b9e58272c0000960c73af3b4e410d000158680730e8a142a90c25831de8b032cafdcf9b561ea0002b0d00e61d1428552184b0638ad184005e8b032cafdcf9b5615a000048d00e831d302300ee6a5818c2000158048d0, 0x184a705685650a4303bb11600581db1b8350be2240c3252435d947187e795069c8adc2e59c8770001d0f98f532f52ea60c215a158048d050ac8c8612c18e37476a864491d486c713ca722a743a566fd0810ee7850fc8e99e, 0x496a56b810b46841cb38ee4dc0408fb5c1e8ca1a2046304e8e5d2bb3420003a1f31ea65c6129c15a158682852184b0639b9350be2240c3252435d947187e795069c8adc2e59c9600001d0960550e631c681657ee7cc7a997, 0x123403987450a1548612c18e595fb9f30ee63cb034a192db06ea864491d486c713ca722a743a5662e4d0b00a94fd43b8001ea65ea5d4ca9c1d05b18f184a7068285646431e143f33c67eb73cb2f83354492309e13aafc94, 0x35ca148623f4530a46100015a1586807450a430638f532f52c3bb031c47b51fa298ea30c9490d8e32654480e09f472b990938cbfd468770003403987450a1548612c0ee72d1fa297ee7a83b8001ea65ea5d4c184a7056856, 0x2590a4e98f57eec093245e1ea0003a10c0ee6ad429ae85274c770c21e465ea5d4c2da2b42b0091a01cc960c71327b63a8c3252436823f38e30fd26a4041aa718356e19a139974ec21493dd5be3a9c71118ba21ea0003a1ab, 0x8ea30c9490d7e71c61fa4d41aa718356e19a1399710a49ef8d1a527630024000f523a1dcb68ad0ac3403987450a1548612c23474cb03f73db1d6039293420018126423474dfd1600001d03b9ab35c5b42b0d00e6a142a90c, 0x350795449c8a875b8a719e5382e4d343c0ac000680730e8a142a90c258158568772da6acd08097eec093224038852e56129a08fcdd99280120007a8771843c8cb8743566b8b68ad0ac0246807350ac8c8612c18e264711ed, 0x51a0240007450a430960d001273c2a8734768dcf53f73ec7cdab197a971c64ca8901c13e8e5732127197fa8d0ee0003a2852184b06800939e15439a3b46e7a9fb9f63e6d58cb96d39631ea417d93c30c94a7d21aeca38c99, 0x93c8fe1bc228466acaa067358642a1c5e244c0a1b1010ac000940c01caad40704fa395cc849ca5fea342a8002584302a87450a1cc6800947673d1b9ea7ee7d8f9b5632e158600e50ef3b63ac9e56a03827d1cae6424e52ff, 0x2cebce68cba610cd55b1469731a50087700002eb01095fe130270cd01e48eb98c715c25a2d48339c1d00033001648c270cdae75bab009f60ca70638ae12c45897c5a0e65bc3980083d1f0bf98032e1cc0000969e54e3a855, 0xadc5e42600f2475cc4fb065382b84b11401a1d03bb36428c2179b0b27c23eb917e5ec85450012678a5068a90970bca5cab93285165d4684041dc0019a60c4503a00d01758084aff1e613866d6e2f227d4e0ae12c04153291, 0x870a80568005f61742e800334034cb8fb01758084aff1e613866d6e2f248d4e0f8616c20e01a2acccd9854ba19ca996d291a432e62633528a28d90b151781dc000ae0e70680687732e1cc0019a66002eb01095fe3cc270cd, 0x9e6d506ba9f5253bc56800334c194e2915292ea5c2b656f350610003340348a0fb66002eb01095fe130270cd01e48eb9d6e13e3cd8329c428c2179b0b27c23eb917e5ec2fd0a8a03b8048bd8a7678a526a2909705146ccf2, 0x3803095b2b09751316d0c20006680816754c0358329c9a92e55b8a71aeb6a5c4e96a8b6ca34ef9e6a7c61000334034cbb3001758084aff1e613866d6e2f213007923ae6c194e0adacccd9532911853465d31e56c5185e4d4, 0x212bfc79d6e2f21300789f019460181806feebc2d85d9ec2b461336428c2179b0b27c23eb92f617e854501dc0245ec53b3c9a8ad9584e99ee3655043815a000cd00d32e3ec270cdadc02eb01095fe3cd4e0c7020a9979cd1, 0xae75b84f8f360ca7063896428c2179b0b27c23eb917e5ec854501dc0245ed9e0c29a92e55b8d75212e23c2db184000069972283ed4e2b628b2ea74ada1b33ca1c2a0184000cd00d32e5108a0fb01648c270cdae643d98560, 0x66049c878f32f3460050c775e30ab3336020a9979cd138033868ab60dd2e9bfada52216c2ec4c9ecac02d8005da1b837000004c8d4e4b91a0ca56aa61954344002d0a4f3156a8d00006680680bac04257f84c09c33407923, 0x536a5e4c85b00031c0629c09c336b700b2475cc87b3024ece83998a0ee0340111415d2114da970b66e4dc43f0b6000cd00c53813866d6e3140f45680bac04257f84c01e48eb9b062283ee1a9ce5360340115000865ca202d, 0x24a1cc0033001648c270cdae75b80651821e49d9d05b48473cb885d00465c3747d83e6002d800536824b89cf1c47c94bc710025a28106e0003587b3af0ba0019812701648c270cdae643c638ae12c0340105b47673d1bc5b, 0x44693e438d10000080200c002028638ae12d16c201314fa9087d9142a02b611111250e8455457184000638ae12c2f8c1c5715a0028c10e01a174b89004841dc0051809c16ea599721c1cc06b3a48473cb885d0b60028a55a, 0x21659c8f8cf1a60b04293c6685e2ae9df27eca85eb0120e9b85100a18e2b84b457154f7468a1f4351d06880015c31c4b457a3813c918a421659c8f8cf1a60b04293c6685e2ae9df27eca85eb0120e9b85100a7a636054474, 0xb60002dd1c24634c278a421659c8f82c10a4f19a178aba77c9fb2a17ac0483a6e1440318300a18e2b84b07700465c00804a96308f6a849084511fa291a230c94bdd7e72f5e98d815101911a4f90e16c0023fa3813c918a4, 0x1485e0072956024f085885aba77c9f907206cd0b3b2a4dd4445193e23e2887a2e85ee33d8eb3d26e79e3abd63a83c80000b660410919362f91d57f0d900031cbea7d8442b46b800014010a839a0ee0002d9cf2303092100d, 0x468c887c0000143080605b15c258200d618f16c98a420ee0187da7d2282b61121825115d2199ba3035cb43af372c328b8670b4a6d8329c734ef06cd1c1e413c7a80e4692414b10a1e40028dd5c73a3d400067a3848c278bd, 0x539460050c715c25a2d8401844c54d8d64843ec8a0770b419c0327d1ae2b6112182224a22ba4315466cb43afa2e6e5860f21f14700584eac03644fc073f919df3a4e822c89308c2000cc06c9368903640004f1d0039e6222, 0xd21a4002fb0d61ac0051b7ae4100000b24613866d7383521c8b0f800013866d6e0175804fb3000c009219051542b43385a60ca70050c715c25a00bf25fc7f22428c8b493930b221e4000050c7844ed11f8d700016c06306, 0x8b46281e86b2b245a7243576e069ba01c9ec1a582af303c23c0844d17eb6858503218000cd06901758084aff1e613866d6e2f2c20e01a2acccd86701054c1edc5c4c5b41a4002ed0f61ec0054b6eedc0358699ec1ac002ed, 0x2624447902d1f0f9df884e5389388e8cd0144108610c0000302d8c24122b8031ed18e25a2b8022d04442d06715a90c828d91e40b405d60212bfc2604e19a03c91d73adc27c79b302a45c4e7b065394617f20640e7f22428c, 0x2475cc2d80215c308f68c712d15d21d1839e358b8baf2d0414568670b48258329c262a6c6c8f223a0b47c3e77e2430eaa619123e00005a0ce030030ad1847b50485b0042b8638968ae90e8c1cf1ac5c5d796820aa6c6cb06, 0x8ea494000cdadc31c574ae8966288680033402eb009f09c33598002a30308e78d62e2ebcb41520ce16c06306538818fe1770a0430978586e0430000cdadc31c570968b512cc510c0000300311101758084aff0981386680f, 0x66805d60212bfc2604e19a03c91d7366000a8c0c239e358b8baf2d05480600615c7b4638968ae2a92185a41216d8329c0144447c4848fa8fc8610d25e161461258ea4109c050644dc1271ce90e3e00019a60ca714628e, 0x5833c9292746288de9c741c63e00048779842893800a3848c6984f14842cb391f0585e0ef91d022fc8861250008fd0eb02477212480c9162f3086000a3848c5210b2782f4d011d4468d604b1e274c91821075de29408811, 0x49edc22d12e24a4dc0029ca06a4092800018018570c23da31c4b457154009218ad1ac19c2d2092e273c2db06539460053af2a45a0828d72223e28e12309e2f4520d32f00398093c216216ae9df27e41d9a1676549b88f8a2, 0x10b574ef93f20ecd0b3b2a4dc47c510cf26f2413124f8ec4dc0019aa3848cbc55d3be4fd950a417a13d809074dca544293c66828c8596723e33c5133d1a60b18cb4001c474570c712d15d8329c0147340fa3446a3d63b016, 0x909089da1315363eca911d7e44dc8480b09c3657fd602463347940109827eb980f40c81cfe13f4b60f527261a961ac0b9486cb390140d9000bec1402800106a4811627e000570c712d15d8351c24613c5e8a42f0c049e10b, 0x80ee8897a8b27146a93c1a90c9847c00018473c060c715c258010063da3653e8f22532108a1c77e71f5218d9001569388f2000308060063da0086b0670b4824e785b60ca728c00a18e2b84b0ad8ae90c550f838671d0c105, 0x18c194e2dc2f0335222bdac048491d6eae707d7fd1c098cc007a73aa03e1e11aea944359112f0b06d6151ce6ee0726ad5126e000cd178247471980d918e2b8611cf9088a51f9141c401191a092e20318329c35663c8110d, 0x2e216c063065384240584e660bfeb012319a3e13984c13f5bab9bc2aa003cd754a20a4359116925e160dac2a39cddc0e4d5aa25100019a1b2010050c715c308e7a849088fd14bd31ac65ea5d4c3da4a44b1147e660c61971, 0x7e6f4dee8d632f52c9b944a3848c278d817a290699786024f085885aba77ca990766859d9526e23e2881640644693e438d80006686c80401431c570c239ea124223f452f4c6b19726f1f53954ba987b494896228fccc18c3, 0x3460611cf2e2359d797f0b65a18b1051ca01191b06538028638aea3849c9184f2f003aae953654f2d1a3d345246918c8426e1b93914400146eae39b26e0006c80418473c0630601431c570963daa10619299084511fa29, 0x2eb009f09c3346c0d9008308e7d1801431c571971ac5dca248447e8a5e994500038904a9b508a5c72c753dc5100019a1b2308b89cf018a728c0d81ca0053d8d675e548a204e19a4343727e4e45dc6c000334364060d8, 0x28b52c7c29b508a5c600e50031d46b1e22d6ebcbf90562d1204f8003345140592309c336b98d8184364710044125c4e780c538028638ae12d2111fa297a6358009ed8ae2a9ee911a0a3e1dc1aea94435d0b22268a3a3a8f8, 0x646824b89cf0b60318329ca30028638ae3da7b8e49e13e00046b3af2fe4158b1277968d1e9a292352124ec01262a6c168f8940b2886800ab90707c0001b03086c8e24125c4e785b0194608480b09cbfeb00cd09827eb700f, 0x2ce47c678a267ac65a01df01c360611cf0b60318329c18e2b84b54e21b15d27a4590e7362d12525cfda071142632108680013f470918a42162149e3342f1574a9b2a17a13d809074dc2898e96723e040070d818436471004, 0x2f003aae953654360cb8d675e5fcb412720ac59e5a347a64691893713e0004f8d81b2010611cf018c18638aea96434729ed509211148d11b0000cd54ba9827e8e1232f1574a9b2a1482f427b0120e9b94a885278cd05190b, 0x216214ef95343241d9a167655201370a363247d27a45144d0067c5a7decf49292e21a001a699a13e364611cf0b7460638ae32e358e3c84262a112d8e52889f86c0001b2011918c22e273c2d80c60ca728c00a13f4709184f, 0x669a68d8a9627c610d91c4824e785b018c194e51818e2b8e19c79084c54d86e508a5c600e54e51d4f610d016138918cdadd5ccb5b3f8452007da4e27e16c0034d33552d830c715c25a8e12309e2f45217801ca558093c, 0x91c4a04f800018c18050c715c258611cf1b20104f8d8a975302d8013daa124223f452344619297bb2f40584e246336b9a1a43f53aa84d5aa216c0023f01431c570968ae3445500b09cf74918cdae68690fd4eaa1356a88d1, 0x9008fd14bdd13e0002d80c002900010040142b84b0c325227df982d2a0e844f8000b6c080100c0029912012913e9f461804318028638be2503088d23774309aa51ab78427c0048e766474813a1184000570962288fd14bf3, 0x23af746c00069ad06a58d800871ce190e1ac02863b2a2a6910c210562d089de1521b2001a69c718e2b84b457900cfce480eae613c6c00013e71c2d8c715c9010c4801a20002d80c01431c570960040040224013f15c49128, 0x19a48eb751cae6cc095874500fccc503d3d90d43591621a000d7152356ef06c80005a1dc3b80069a27ce39c321d52c2db02018a70050d1180394033230089906c3411b35b86684e3bf47086a451584158b3cb3ff18df91d3, 0xae4cb5a040c28d4642e0fe9653bd5910d0004c464b9528c001a68c715c25a2d48339a5140019a69a3946c09f38e0286b00c00c0106c8c70b66308754a7344693230268270c82b4591c8ee1327e0eea713d8c060c2b84b178, 0x296000cd34d01427c6b00c00c0106c90e0ee16d320e5682a706c27b4e471ce1d4b318c098351818e258bad4a20ae688d15d68b2391dc260dc43427153abecba8e32a2164841904fadc59c5eb586025149f08f6321088390a, 0x13e71c870d60b6630063065394604b04e2a757e8e32a21648427d6e2ce2f58094527c23d8c9072155c996b4028cee42e40c1fd2ca77ab229c0000509f1ac0106c85b4c8631810c77785fca5c264768dddc14b000a6d4bca8, 0x15c258600e500c9c93db410089903b8d921a52cb990262ce6a0eb4523b46a4723784c1b8a732e2f033418123add472b9b302561d1f998a07a7b21ab7022c0c00009f21c3582dd18064d602114e2f15809084c5fe5380034d, 0xb6c0806306538028bad4a68e9743a27b25ea3086bfb51c7f23892b00146df010d00016d2009f1ac6318100a18e2b84b0044c81dc6cbf384c2f91b8c2184000cd34d1b027ce39c321d52c6b05b318c0806306539460050c7, 0x538028c825d0e89ed4632287ea38a58003345e091d1c660336b70c32529f4610670b427c7905b480c0806306538028570964764adda19d17cfcc16b473209743a27b5184361fa8e256000cd34d23073d1d978247471980cd, 0x4fa3083385a1e416d201c3318c0806306538028638ae12c5e066923add472b9b3002e4ad544267e66b8a90be768474d014b8304d8aa94e0e90f0c5074000d34cd0584f6dc1911fc51d1c4a70003345e091d1c660336b7306, 0x5394606394507e429f3b576dd23a0c0433a88c8134a1230e655b38e2aca8681c555b63f8bfb8026c000cd34d2a6caab727d25216d20302018a706389634009dfa92b3da9ecf647726c002ae4192560004f90e38e86061929, 0xb0001a699a1b00c2a587413e358051536555b80b10e6b44d82755f10a4f1a151c09e42cb391f0588819a2952422f58088f61c28c83b1965ac7067b3d1e8041a213e65c71d0c0c32529f4610670b43c82da40386c0806306, 0x23a0b5da3f317c0c00019a69b52c6c0300e813aaf885278cd28e04f52a4845eb0121659c47b0e14647c67907632cb59eb402a6caab701613e438e3a181864a53e8c20ce3c8e180c5380289b0584f6a2c92b2225c539b81ff, 0x2d0fc86c00006027c6b05b604030050c715c25aa511d270ec4bfc7f0b01d0032408af2089407400027c6b11d015529d89380b6011320ee7a7074e9874000668792721ca1600009f0b6028570961b00c1202181864a42c54a, 0x52ac0447b1923e41d8732d68033c51b3d26b348a7000830e845c169000669a68670b431c4b1fc8eea2e4c9d401c13e8e5732127557f84c01e538000c715c25a2bc822504d80007406027c6b05b318c0a8c1a0476ebc2e97f, 0x1ac6318100a26c3c861a7d8fe5fe0fd177ea780a700446ef4ca700069a6681809f0b6c0a3f97f8426b8c641f39e35a8b874018a70050c712c1683394e8e2a2e25c772df5b8690cd09d57d9751c27842c9096909ecd0b38bd, 0xde1400b4962fc0017686f0de000cd12317a29085967632d009f5722f013c30061256f61f0d4e5565ac002ed0c01800014e53616d2007406027c6b18c604028570967e6fd48a2a82eb45cbe99d7685a40005b4801d01809f, 0x35c5d44f9e03da3c8a729b0b69003a030a975306b18c6040314e0c712c48c2796b0162f45217801ca5580b5d27842c4295320e14d9a1676549b99113e02047c510a351cca067b1d67b12e3baa52e0734bf49671ead829800, 0x7ec4bc978003346b9471b58965c00000a008e85e991a2d2000cd14e5361d02d98c018a70050c71865a4f68be250ed0d7053a3813866d6e2d6c89471b589614c0019a69a31c4b27b3d91dcb580069a6686180a2d22f8943b4, 0x15b15cf68922505a6403b40b419c809142444bc6684e65d470bf414454f4e470b80a60006684ea3802aa754fa868aaa8bd31c65f80034d53616cc6302018c194e00a18e2b84b56e01cca827953a38d1d2eb302e0434f6477, 0xa3031c5709675e174bf9522d0414568064804a4ce9118ae35c490b8000028023d37344685680006027c6b05b3180328c00a0a6018022647a6468e9a3783aebc298000e80c2a5d4c13e3582db02018028638ae12c900a7053, 0xc2b82da4018e258299298ae7807c80a222249da1056044d94dc800b42e08c1cfa974609184f0162f4520d32f0c04ef93c216214a9907064cd0b3b2a4dcd608f8a20840b067c7a456108000d80a61d01809f1ac16cc600c, 0x768109e9c8e7fa336b7170320436119ec5171dc210001b014c0609f1ac0c03a0ad00c3e40511115c16d200c712c4a62b8927685d4f005a085470eb10901613a00affac03342657301e7542100069a27c060d60601d06c0ad, 0x91c6baa50927fa336b712f2084da4c9b54faa2e2584200027c6b00c0140c06c053170108a00060088dde9830000d34cd0b839e3602987406027c6b05b318c080629c01431c5709615a168338064804a47c9118ae4d84929b, 0x6027c6b05b318c0806518014f4c0205a0ce0182105375e5fe44bfd19a994bb842000901811182fa96e472657fa14c0019a0b60300509f1acf4c0200648019c2d030318c094e51818e2b84b05d2803d83980d39e5f5d8bf3, 0xa395cd29109224fcd7f9ca09803c0780091cf752904e65d470560ac00014c2109f01486068bdd1861d00009f08471c870301ac16cc600ca30028638ae12c0102d06700c9010c0d10a630d3e92984caa0d73f37682f829800, 0x9d57d974aca384f0858854a691427b3468459e001dc23e0b0298002fe5a1f904c00017487042000d341809f1ac16cc6302019460050c715c2582110e38e14c3a0c01ca019320773b6366131184b62b112d6e01cca827953, 0x63240eb93407bc1502a00069a8ed1f85b3180314e0c712d1de1e4a1364736b705d000669a680a23a27c6b5180b66311d8427348fc1830201831c600e500c9906c9342bb0992da9b4fc14ca2053000668d011d7e496d7827e, 0x23a27c6b5180b66311d8427340c07a9a047ec080629c18e70df917f0a69010c0d11e430d3e92984c309fa9ae0ce7b45f3bc0baa2d470548e35b97f05300033413b680a81500005409c1500055fa3842c9084f2ce2f58093e, 0x252fd4f696b17c8fc63c2635caa0618f243019c2d5027e40c0050f515c17545a8e8e2bfab70cd04e13aafb2e7fb051b2b68a3842c90c1806413c7196717b53580d5127cc6481d50ae523c2a054000bec3b0540006680500f, 0xa300286389601e8fc8e9a04761087a84c75e14c0206700c900688f24fa4a6133f535c7b42a05d8ef0f25096f39b5b807800334a2d4743f0ba000cd00c5394604f8d601e8ec2d98c604474d0042098ebc2980400c3453ea40, 0x4ae158000c009e16833ae8a22ba564cdd1c2b11ed8540000242a8be84508cb69871f66ae401544807b62dbf726214c000098ea1564f23fadc1587289217d08a119ab2a819c079ac7b41080034d06027c6b05b318c080629c, 0xe61d9f924508400004943476394600d219a13aaf93c6854702790b2ce47c1632e47ec0a1b484538c1800c3a262d864823446b49c3b4c148afa62fc716061ccb6c0e8b44b43b800a973303b00043a95e2f07400002640481, 0x30854c3b8000131d42ac9e47e474210d219b48c2732eabed3e8e13c21648427b422ce2f6b808f020c648f90761ccb41631d0a63007294371003d1dc9d93e151918560e81dce245e31e99186a9c60c0061d5019211c51a235, 0x2e67cc8ea3f15ac08599651f62e14e001875404a92550e6305f9345184d4a2d3f625a35c0051b77a308000093e68fd199fb7c625c57c5a17000004a3b47f210648ac466905f18af15a0014e43a92119d570ac00060c72b4f, 0x24213dd0967ae03e84781023f3ad87062586c764fa0f1c60024f11d47e1082b17313508cc194301e8ec71077adc35cc39651b065c00b454667ed7e98915eed42b00043a945245010e6fc86c00001250c7123b01e3946009a, 0x11ec398c8d2278d094a8f40ca47c6782c24241d96b2e47f0887d9872da5511d80fa9014d2053b908a71830c96a42c91ac7649f169fb12d208000aa23b01e19c8e9830ee30072806adc78c6684e65d57da4d1c13b3a0c290b, 0xca83e4fa560704104e88c118000690cd09d57c9e342a3813c8596723e0b09f5722a88ec2d11d18001a744eb69278d6236875b37413828118ba43b4c2556230000090ac19c2149e1c708d7f56e19a13a8e04fae157c85967, 0x1613866d6eac04257f8f32f2394338e343924d9b20f71137c718001ca19d071ef9bc38c000090ac5500786793c8fc210e384508cd72feadc3486684eabf4709e10b24213da116752b5c04781063247c83b0e65ad107a31d, 0x5fd5b8460d219a3502732eabf4709e10b09e431a116702247c1610400146de008c0000242149e47e1583388c90061d0ec228b214c718e5a390dc9184fadc292b80d227842c83b342ce9b80811f144ca18e96c41f27c2b000, 0x2cea56b813e11e0418c91f20ec399682c6883d051b1d0ca83e530494d8538600e59be06961b92208000049540045f50c4848723268abb629c00004954604c010e8670041551dc36908c18031011924450c12276d50cd4448, 0x9ed08b3a95ae023c0831923e41d8732d650d107a2f963a12507b689be618bf0005da0640c80021c1ce4c969000024aa00f0ce1582a8428b287588b0060515ce596d17641214afeadc3486684eabf4709e10b24213da1334, 0x9ed71a13342ce2f54ad702264f84781063247c83cdd61cca1a22e91e828cc94dc0cb29a6f9aa4ad12975aec7db309c90f155622c3b0f1000bb44588b000018728c00cec45804295fd5b8690cd03213aafb49a384f085921, 0x78aed4598c922b16dfd9e43360000489715f0962d1153c8feccd800012eda130c932800004931231098c90006d83a5e29130001082b1042fd218728c00ce1682ac295fd5b8690cd0321399755f692ff68e4e808a4f085921, 0xa44394338b319312c968977f0ed5272239dcceccf0509fed5c111675e6c20e00cea7c87193a0e34c0866f4b544e0840034d3cc698001a10440880019aad46840019a0a0140000e50ceb75604df33c0000499439e64a9119b, 0x24031b42a86e6a517e90d4ba980e50045a4078670b54888999232873ccda4820a70c48c997a74f5fea58042f144b8af84a455fc252a653b811000012300aa19419a02c91d7344d5bab01095fe3ccbc80212273cc9006, 0xaab3e1ac0500a55366054faa46caaa2b4976088005519e93daa9554aaa6c80000918266de2bae28c2cc4ca2389716d2c33869754dabd520a014aa7d4d3520017d8520a40000489715e06225c5a2623252425881cea52919b, 0x600f9e430f100002401169208550078670b41582a8421803940317e90c3c6a51b9368130d7113044450e59c7932305e9d3d7fa02d980cd06c48eb99126e8070d492d4e845625bae8543245781844d16a782588c4ea4cf1eb, 0x74140d702c89de5857385c7331dd589f54de3c4000091323263b9a900013a8e04fabe42cb391f19e2149e34205823c9095369f5c083b1965a154850e87a63aa3b22390e3a8003060ce168bc0cd2475ba8e5735fc45a14c87, 0x43126460b062224112195448060c5517d2d203c2d05525a3c427153abf471a793c2164844284fadcd08b38bd52b5c09f08f020c648f907ae4c3996b40058d107a0ea35249d11a2203e45e0308c0388bdb336f6d33c41c0fe, 0x90c960753fd394f4db60ea000024aa002932304b494639645033b5201ee9a8d10075e5a02610543b0a62dafe3eb5b8e481f036ddce50005da06c0d800a36f1ce4800a867208b80001272c8a06708408aa453b538d4801056, 0x6ee0fc0f8002a803c8202215415888d48a764049111422e3c4e5867084a71a905a1d4fd9f3c866010a57f56e03e06dbb81f000550079040442a82b111a914ec8092222845c7880243126460b0653890d2017d0ce1682121d, 0x1a4335f384e65d57e33c87a386452c93c21613da1167ae023c8fb0e0c40b067c7444607c001540455229d90124419c2129c6a4c1801056430444822434802a8be80f0b4450e58f122e07e43be790cc0214afeadc3340db2e, 0xb45500105608408aa417d4808629dc99538305a901f2da61cd7152872c45b648675ef9cb8c6703e0000486708408aa453b538d49830020ac860822432a8900be96901e1682a81f328c0cdcd15a270a61c9e45fcc46b7486, 0x90ebfab70cd09ccbaafd1c0226452c90b09f09cb38cf23e728005226a4a70788004768fcb69871f6088753525388cd20818166f8c11000012fda2d12d1d4000c396d4768fdf3a4d4662bc600e57c62cc4c8ad04400082067, 0x8be0880023f46678a2fa414907980018915eed4f10000ce8fcaa05a0443c51d994372595818023954ed19d4818039456a483ae62457bb53940022fc8738675c000092a88ed1f8670b40082ab0600cf9cc1a4322286233c48, 0x24213da13342cea56b813e11ec648f90761ccb4160cf146c7008b3d21875c93c1149e0fc649a92071d22d92d3954441d40a7265441d0005f60e81d000334a40e50002a88ed1f8670b4008113032ca3c4e51e43cc019f3a43, 0x122cc64c84394000aa23b47e03c338026065947883a466798f11e48ce75d2403a000024aa00f47e8ecca1b920019c789656060888e8020aaa718300630690c88a188911f97f0731835b9f80d219a7902732eabf4709e10b]
private def sub_c_0_3 : List Nat := [0x3e61582a98735d15e241830ee35c110000ac1080115401e4100fa3f4760881d16d30e3eca91ca3d8019201ee2e2401fb81f00090d0c47e75e304f700047e8ece52333d8f8c579ec00002519a3b47e906418b3318bb8f6000, 0x1c03891d8d72cb120c1877002d16b72333f6bf4f10220000241111d08407c4d1733e61582ac5707460e243001ae38280a437e51583983a0008fc07a3b3726506b80047e7cc600e528603c7123b15a5941d0000121080f973, 0xa0290cb4bf203e00004b1a90c95cb9c2935c268f980f1c47a8dcc5b262fdc8a1503285f4600e5074a7000c3aa025a633bf06a4299a29372080012b9f33f68c23383a0001080f89a2e61582aa3f23a0881d0ae43a3622c997, 0xd342d80c00c9003380f13e358c629ca3031c5709675e71c68aa89424a5f9a313db5ba3b96f3e000005004234e842b00001207caa14345274e3a85517d08a121ae084000210560aa07cb989a044c6a14c59a94410a18e0, 0x1c54d1c32a3e45ac0019a01e27c2db02018a70052401e430d3e9297ea7b4f016b6441582d1f051c86c3385600016cc643c3e07c00034d0ce03c1809f1ac16cc600c539460638963e073e3b96fadc7c91c1f000146ddd9f2, 0x12c5802d06700c9002b0d18aeebc9423b9012088a16ba387588480b09cbfeb00cd51b5ccea9f025e1580000c0b603cb000625027cf00923da9003385a60402a00bfa280e8497bfd19a4bc003af7628ecf800069a48c27978, 0x15c2582b1a02eb45ce3928234168338063ac9010c0d12d630d3e929550ed1f98be0ac0004f8d60ad45ce390e2ea16d8100c014e680205a0ce019200d11e430c94c18296ff49400001e0c04f8d60b66318100ca30028638ae, 0x46e3648d1d384cfc54ba7e5e05125604eabecba8e13c21648442a5348a13d9a16717b0018088f144c382b0000154602d98c13e3582b54a3e00b48e8ae12c9010c0d11864a5da3f317c3440000f06027c6b05b3180328c00a, 0x13e158bf9681ec344032400ce0c06b30253946208bf123a4e28d1fc26c96c7927d40d1ba5428b2500013211a3a6fc468800334d340783013e3582d98c6040328c00a18e15aa5138a347c0871c338e96c688c01ca01802264, 0x250f9c180d6604a728c00a260fbc97a654b7469f90f53fe4bc0019a69a27c2b1681ec16c0797f1a21683380c250f9c983ef00c675201051acc094e00a2a6ff59539a23a4e09b0f21869ee2b3c43fe4bc0034d33416c0600f, 0x2d03d86880648019c2d1520603598129ca30028638ae12c4a1f392f8b44c0a9bfd654e6ab711d2714691894526c96ce38f24fa8e24a128000d34c60cd4cb5b92d96f26312c9800069a16c0789f0ac5fcb40f61a21683380c, 0x90852c98afa1f018800009908fdc9894b000c093245e2880017687c0f800004d1c09ea559a3424528dce511a250c0cb299416440102a9c60c2b21d36146c7e9fc4af25a4c000009845090d712f000d342d80c01e27c2b17f, 0x2127557fa8d0f80000484203e8a48d1d346e4a23a8740ab200979830ee30072d6e1a43342732eabed268e03730a4f08592109ed08b38bd52b5c04781063247d870626500b07a31d2d81964e9302da3ecd7bdb1f4d6c3e144, 0x135ba1bb4f2a65e00704fa384257f8f32f2040d0b36610e2224c4745a5bc000090aa4bc5f0e500d0dc0656e19a13aafd1c2164842796717b5c04781063247c83b0e65aca18e96c93b37c2a0f800019c2d41b01c13e8e573, 0x3aa0000f8620f91d42a85a004038279d62de2f8f04248e352839c012de00004d6e69e54cbc00e09f47084aff1e65e42106203e1f23a8f80aa19c72c37848c00d745e3205bcb3af36107006753e438c9cf7c469bc8b0b7800, 0x61ccb59402c1e828d8eb1c47c754600e500d375c400c1c2b12504df9b93ad741be29ee80dfc525d6bb1f0b946221ea4135b06e1080000c35c6e4da1bf226f84df80003e1883e4750aa0085f3ac3c109241471a9490c39bf2, 0x1644c11996d1f6a721d3611d4150001232f054da78a409e2f5809074dc50c034df0181502a00003e1083105a0ce1f23a8551f0450b78d219b48c1284e65d57da7d1c27842c9084f684cd0b38bd52b5c09f08f020c648f907, 0x19b5ba1bc2230e188d71ab89015000143004018061ec0c4000048422868ec728c00aa4751f81f24613c058bd14834cbc2956024f0858852a641d9a16769e9b80831923e2887a02c63a195c449d0a8468e99602501d0e5480, 0x4fa3c8211653292128a9a8490ec8cc21808400004a3b47e5b4c38fb7e72112004200007c214750a807c001d30f8150000090848fc2a85417d088b69871f66ba404483565511d9ed48052c210000121542123f1ca1528e04e, 0x1fa4561287c000024b4bfb38679048c990b07768947712e2e59d8e1000188ca100a2670c48a116d83a54b39522a1f0001ae372650310002a80091fa3b0840183123330e920f1522606594eb842000024aa23b47e00861929, 0x26052e8d100230131bb3f57e5409b630ca7a3d4da04e0f312ccdb381721e4002ed0f21e4000583ba7d4608542d2385a901867652c001152604c00000925a55c7ec77098eb80c130000026975302d203e9107c39e4607092d, 0x2a94ba980e55664a86005401e1083385a004450e59c77e72642c1dda247d62db024a52182732e7fad26740456b81f00000900c5529753003e3955992a0a8008078422d219d0ea4890c1f08a1cb38e7d1ba0c10b0776891f5, 0x35cfce14afeadc3342732eabed268e09d9d042c27b5c2ce1144401023f21a6fb28688c44bf1867681e4000062a94ba980e503e150078420041e43e52229653c709cf6061e40010032453c0000925a3f48ac2529600004806, 0xa94fd470800a94476148790001500f8022a819c078422d21e6a41294fa3ca9dc9953870ce3a186a41f04e96d1f6fccc384200053e931cf60627400183486eae2b07c00007c2a15401e1083385a180394952b30f25b4c38fb, 0x33600004c778144b4df80060ca711f89a2e6151d9b23adc91c66d271e21391a2fd7c6428cd80087e5be5417e00061ea5d4c57a54d9734f48a92aa7550119544b78000128758145b2c00000f929187404794a9a4115a1fa43, 0x8b6410be9874ae8fc6b94f784db0f1a9c60c5fa7699b2cd49e802dba07334682b61ae000b33a269e540a99c8492598000099dac194e1f38b695cc3d4b336d3ca997819b580909235ff47146b307d49ce0895037ed48fece1, 0x50c710e532e005a2ced9509901d104000875810ad15a000a18e21345ccf98547ea87588b02634581f9c3626254000d0101afc1cd0a61c2000048540845cc3c89a3e6c8c0f8c3252384cb8e00603893e9607ea60d203b3, 0x1ae30072943254388708ad6350a6431ea20895e2d83aa025a498a9c874415fb8b98b4299a29502cc1080009a6a44dcb30000121082a1730f235c0f92a1c250c7100f1ca3004d1f347e2b4820d83d8a721d0b98b520d570ad, 0x8ed1f85401e7285c0b80000242a0422e62685694347e03d1d8621c43943c9f303f4046c1ec394a705cb618ee4c6890d74ab0fcb28f62fefc06c0000e63042c25b1ae0002a8be124ecc568000121500f8423e65cc4d079, 0x60d448a18c91810dcd3d6e3925f066d5124613c2755f17b5c08510b1fc59c70be46333ad593404ff2c88200053940d5d0e100119e2fa481b00002a0422e6268569431c403d1fa3b1b0004fda3317061ca7965296789fc0b8, 0xae6458be0000122b4600e5a97532a7a9c172c1a8914319203c2ac25208eccbe34f31454c82000a975b8e48cd02d5442732eabed8e8e10a31642c9084f18a59c5ed7064a4f87f304ae4f902e2b29645f0000091caa705cc25, 0x170c6a14c863d46b8dca578b60e8988c9a24a71830017ee35db0d012d34806c114933159fd8a64b752c8217c09c54d9755fa38429a783221648427bb96c659c5ed7027cc647f5726803842e4eb964aac1d0002f033491d1c, 0x8dc5b4c38fb35c5485c9608b66fc7553a1669028d1187cf5ba430cd09c4ac852347c6410000671ca38e8e12309e2f4521786024f0858852a641d9a34f4dc2898eb8841f37c5c0000121082a01f3e65cc4d0ad180394a18e2, 0x1700000483a03e2482100232e3803a1440607b53ec5b3965b5120420000e80f9e01e51c42100003e1502103a0042e2a40f2a764111f9c79320e8000090a80e8aa00f0ce1680104203ea71830066a4248949e03da9f479224, 0x2bb004ea80001265cf21c98b64c4821040005a0e78992e3408e480008450c1d1440e82e0cb8e503e956389c33368fd14c993360002d94f20873d8199b000024cb8913c916dfb8c9a240352d9040001087283a03efa676c71, 0x3e00000496d396155d9437adc3486682309ccbaafb71a384f08592106413da13342cea56b808f020c648f90761ccb59402c1e8c760016c47ae82279fa2d8001768230460001695080278c001971821cc64d124b675c0051a, 0x2475ccb69cb254154b3d6611e685843885ec2fc0a30b12a2f0bdc3172c7ea0b81400145aac014028000cb8731ca3002715365d57e8e34f21648462894adc59c5eb1d0464f98cbeb6e35c9a033d064145c6c009d6b056c4b2, 0x30072d4da9f58090aff1e70dc91d1c2da72c2abeb61087179b0ba7ce3447d729d6bd85fac4126b60ee17b8627e0fd551aa4f2443371062ffe5dac1aa7552aa895000bb4430860005e066d6eac04857f8f32f2a3472c37, 0x1821cd2d9cb1ca50ceb92a180154b61f02f0336b01212475b97fd1cae63cd46b302f29cea6d4f0282559b4933eb3450e3433df3ad622835b0d505e0ab62b054fc9f882d546a912491ab3a77cf458354cd9014000669411f5, 0xa384f08592109e2519a167ae0c750b3191fcfad9bd034be4904a800574b566d12400065c398c1286db07abf01ca7c0bc5602474704a8ab9d637849bf97febd018895000e34f7a1c156001b8b73104254002ed10420800197, 0x216214193342cec75b93653bc0404408b94c5b0000090aa108a183a0e85100f8e517066cebc5b3972111da370b6410cb8737e078c0a36c1daf74b68c11810047a8ee6011784acb16c22e5fdc5d896508dad6e1a43342755f, 0x1ca2e0cd9d78b672e4223747665c820737e05fcf18c10b6c8c60055028db076bdd12b5283c8ee31e4de2f5272d94700584e6602aeb00479d6d95418de126cc9ffaf4062050002ed08e11c0012312837c058a41a6c520013c, 0x65a33da20f4146c7432b3d710e366fcde4d624c000b832e108a18e507407c3a1443361cc609043aa0504cafa4b605000009336108a183a2881d05c0e503e75e2d9cb9088ed1b8143726e214814000024211430741d0a201f, 0xa5d4c0eeafa32e0e80f8952081ce38895000026975303bb448061048b672cb694ba44fec4a8001701080a0062874ba981dd0ce3941d01f6051793284e2a757e8e34f27842c9088509f5c19a3422cea548388f020c648fa6e, 0x43a920c90de7e48fce384c123409b630c36912c4b8b96765b0000930843945c01400c50e975303babe80fd1232e2550ea481bcfc0e19e41224c2070af676e55b08b93522540010e1ec1cccc0de00024c210e517005003143, 0x2807c3a14408424c4ac07170108001292542e00015d2a050a0d0950000b43a8930000e9302308bc1080000903e108729431700500352ea60776892fa1262548c16c8b7210e58140000254411820146a975303bb448cb987, 0x7708dd149943640014512952e4d06500c636c085998c7f4476a502d2af469d30181d23a8e596d6944a91b9b177066c000098964a8002854ae9914bcae252002ab55a194328002975148dd02a291262540000994224c0003a, 0x6d8ee0dc1ab254254002975144d06500c25266d0e9877f4476a502d2af468d91de90a73d1bbf8190060953a6370db1dc19b0006c94ba8a194030e62057f0264b8ba62543a4d8bb83bc0014ba8a1940305998c74c4a8749b1, 0x3ec030cd96025a25d439b246e8a5f19ca16661cf114f7f07780042990c63cd90003fc824fb28a52e66c4a800084a294b8953e6388fd99b08400004c773360004aa975144d06500c336980c48af460fe88ed4a05a55e8d3a6, 0x3706e480142770e98768cc00001c4a89500155aad0cc12a000211f63405d5049fe12a778f51b243a98233842000778649310847f9049f60188dd02a297c62bc4b9e330e594a5bf83bc00004c5a3c6000210953fc824ba9a0, 0x4666e476bb83f00012e29b6049822e9f50001092e29b4c88c22e9ef0001092e29b270030b019b3987f8640183f6330ef0b3318990954287f43ec8c14274c330000098b6778000424b8a6c9c09501861d2bbb5254fe91f914, 0x77095c733fa74c574730000849714d93812a030661cb2da7d8f994b29f488f79f57f4540811f88ba2ccc616574c4a91d8e6368ee066000018330e596da447bcfb1f30844e0fabfa204540a794b4b8a6c4a98915e788953a6, 0x1c4398c39f53f0509fd2644607bc660001cc3ec66099018574a13a6284000c396d15e060f19f80009714db024c07bcfa8000132b8f78001985c44c8e241273c2125c5364e04a80c6064a8e5a3f2283f4d89891906d1099e3, 0x3c65c4c4c3c772304a10001267308a8420040318194f8dcfec398e6000330730cc0014da9b8e600033066000198330000cc1cd4e066000a6d4b873000a6d4bc66000084a6d2e0cc46e815148930840002125c5364e066209, 0x12a7306412a373455d8c1e1827e40029b0840080614239e460fa94ba4466cf246e7f61cca100023073c210022da61c7d9f82a466dfb8c81666321e3b91827d40029b12a1080100c0c424ce6233422398b69873f0548cd9a9, 0x22ad821e1893f200004c842dc0002100212aa6ca123f38e7e4d71523eaec4530c12dc5080014222872d4d938084008fc99b3f6824e48fd31284cf1a487e514c399f9000024fd9fb0011de259713f60002100228471d1fa9b, 0x39efec730002841080100c35c61c7d9f82a47d4f61f91827f0e3c396d8f31d7915200e98fa800084008fc8c13ea548fc0fb30e5b4e516e1266308ab60772624fe000018108011873d87d4a90fb35c5b4a142138e5b84998c, 0x2604a8fe8c839e66cfe000084008a11fc3e8304e59f5254ebc641a93fa0028b842004030dc9002e30e474b6c74c4c0980003967d4fc92a312320f19fc000450e59003185c5fb9f90007d42100201870ce390e1cc52ca7d22, 0x1cc7f0b417f1ed454950fd312321f78e60007d4210020187f0a594fa447f4b899b3c8fee370733f8000061f53f9488a794b2841080119425473d1d9b4337084f20737f67f4001f5284108011cb47e450fe21d4907d06f0c1, 0x4595c11780044e8b5168004589b91680069e54c6680e45800084aff44e00084d1c09e424002221a6894005604440010d8d21a40000721b0008189e20f000292b02060007f0eb1fd00013cfe0003122bde29f5000108011f5, 0x6209ac0022d4ac9580024b5f29580022d49a9340024b1449340051c09c3340724b0008b47a2420008188e11c00086c12a3d0008b42504a0008182504a000669a684a09400113a2d4608b40022f4608c00020644441d18000, 0xa3813d35800238ff51e80019a0388e00047e008b40f62fe4169dd488d63a24342911a3a00023f3974eea40670b47f5078d244aa542523d6684712111f49b374160cf4ac8ad35a6c1d03a00024b1d03a0000098f29b00024b, 0x182060000e61921080100c2a5454740c8030f14740000183986484200454a8a9f51ec5fcb413128419c2d3ef8a63f4ab94b18244de29cb22878d0ebf2412fc07439a8228f532a587523a00026b4b09600026b4ca9940004e, 0x15e9b07e9897f02bc00171372060740e61924c4a10420040313614b74c035fd9461229b0001cb47e450e3c0a84245460bae4d8000578e97f052d1f9c78722bc000e81cc324a1042004030e60c8031489e2a3f38e6e610bae, 0x38e78dd79f41829cc0000c15e9b00c0e81cc4c4a10420043f4da1461d30e5389c739e65074800872844873fb4e200064931084008063a6228034ca14639e245fd9460008fd1d9944d80000c0e81cc4c4a10420046e4c6171, 0x471401df504000270cd01ca00004710749fc003f80ce168011e381492006bf212270e3fa7e8d607e890d74fc001cd41147a9952c5329dc9f80000984a9ec001cb2290293a000018398648af3ea06074142084008ca1cb, 0x5791bd4f80050e2ac558005250dd4b000adc3342751c09ea480022d522a440028a51aa44000cd09d47027a8a000a1d98288000a1ca094100147027a8700083d410d244a1291eb344ce47de9a4d5060b119286000a0206a83, 0x2269b0730c93ea0607413128410a9dd481ca3003385a004332983f84e2c08bad4a4e89ed3f1e47f61cc8700d8a62993fc6b530775d4d32a962edfd28628301c7c29f4e60002a8e5180a2148a96156a69d94eb9f8aac621f1, 0x4d6640748003185c5fb8af0003a0730c92625082153ba903940100c0302bcfaa6c1d244d3995722a52ce591438e78e0f4391821ccbaa7403f4486b8180000092421d0ce16a35a98735045d4a3d4b09d00027339e030578e9, 0x1c6001451fcae69d00022c2764ec0019a0bc9cc002ed0bc1780000214c24460c5613d084870c00ce16a1fca81d283d410d244a1286da3d66899c8fa4d2260b0a5a1a7ba6400024b1aa52c0028080044c0022c1b636c00292, 0x18508731311923a00c16d35c61c7d9f83d8e987e95722a2bddcbb714c244609cf842fdc873023211ad39a988227769954b6824ed3a2881d205d4d3729f815071948864fccc2018000a493598430800143948290001438e3, 0x6a23f40019a0c618c000674e71ada60e5180168012745103a532a8c3bb3f2a5b411fa05db90541c70c9f99841c60014394c1fa0007d9872da624640ea1d0000c396d1663244c9de1cc0002153ba90394600670b400866530, 0x23140a8d1ec35c9729dd4818019c2d0cca60298608de8ff158e389e3fcd80c48e387f2a074a8244a1286da3d4ce9788fcb305852d0d3dd1b6000968670b4d3235c111c6a082513b4ce9783191f33c3f5a24ff08238c0011c, 0x74c460989003247d5e29c71903a9241f41bc305f7baf2d0320000184b825c96842004030b68fb2a4399d3118a344c4805021d0ee5db8a61b67306f209426fc86d8002da3ec0c09725a030733a626261cef160084008a9100, 0x8524009da586702340026b4ba4ec000e81fa4008000045840080000a36f18800004368a87e8004368c474000004920968670b4d3235b387350452c23d1cc0006409919236c0614fa446fc718001b60612e09725a1080100c, 0x94cd09ca4227c18ca111f49a52eb9340688958a615f2ae141ab8410b2e5de7190082000d21a2ae06400011c82655c0028063a5300021b33252c00206632508002062164000000249019c2d08d90d044801fd11a0003388d, 0x7f87d40028a3d87b00051b79a7b00026b07a0f40010917e2fc001fc6166840022d140280001095ec664002926106400026b3425e40026b52455cbc95f00002e8e04f2ae001138f30b20000104c18225c96a0f20034912a95, 0xbb41c8390009ae909c0000a48e019e000164af80238e304b40632f2cd8c803e6d2d5c0f0503d8774cf03e000026289ec0004fab908e3322802c95f0c6cd8c81a15106553a02b648a445f83d07c7b0fad4b3460f800157, 0x183468c904c38e7f86c1891cc23420a740b257c1f1675e6640cf0ce03a0f59c25890d0448d81d000a1c8d91b0014f9939c025ada5ab83903a1419c1ec3ba3d45c9f85c2afe5681d0009ad271f8000026281ec0009ac1c839, 0x1b69b00c25c084008640c9166264ef2481bc581b609725b4eea40e538e7d21c8c12eb529d70e639807e054ed2d80f80000c1b69b00c25c084008640c9166264ef2481bc581b609725b4eea40e50ce168665302d04162a3f0, 0x229488a78420040340c09725a6e4c61717f0fecf10913868cdcab0c6d80f8000184b8108010c81663244c9603bc9206f0e338e7d06081d47f4549801d000108010e338e321b60db0309700626c03a0fa1c9b403a0000e80c, 0x180741691401a53e9103e4d8518ca1cf7f658048968386e568bb6c166844ef1b44911fc208f803f16635b9a8228f52c2743082346402180e0740026b50e0841080050e448640000130884680025a2e676b3b082000060db, 0x16679a10d4a192378533f83129829dd481801687c45980ed141f288282a325e03e0008b01f03e00146ddd03e0000306d81d397488a78420047900c12d01a0f9fd99439e084000db0309704b92d0854eea40e518019c2d002, 0x948f59a25e23ef4d26a830588e40c0000aa3946005a4e8a2148a96156eca758c45887c5994dd082a918f0ab0008b45e041000074210670180609682112e008f225c3ec36ce594fa44e984cbfb0e69fda63381771ac7b10e, 0x10043990e1ec37a370a639e264b8baf03a0000604200416833d3ba90060968974b836c0e9cb3ec790a7d22042e99b60b3192265fc1e67f69803990e1ec37a10a7f14d5283134c8d6ce05dbfa07c2e2038ab41ea0869225, 0x37e25c4b8001cad84f98b812f158532482ccfcda28970003067696612e0003990e1ed08421000030a70108542e67cc71501336581573617eb0e81f2481bcfc81080001320c1f000030a7203b6103a0840001d3c8724cd81d, 0x190dc5abb6c6683303191f04693681ba9298b686d8e307800004ca41c6001a69f71b60010d823046001110fe1980014010a1900010d81618800135a923142f0000a64904ddf9b451560000c00100ca702a1733e63898d501, 0x31e2ac0001800c8dce78010840f06d8e61f000231bf04c8398000073262e98b3b88523286d8000300191b9cf1caacc5c3750021089429c172c185317f4902ac9b83e2db3b5a2a7b842fd0c40bc1880f1dc20f2008bc6904a, 0x2f83f80005560ca713d83e1790e94109491c978190fe128001404031fc00125894128000f21c937e3e00001800c3289a297170300728015382e41091d05b46aa504212eacd57361126dd4e7a374e63e0f21c3a0258055c89, 0xa9665e96a60604a4d20c3921c70e0282d0ea3980024b18a3140026b4c237c00128030004030e6490250b71651280000c00149039676a9c1720186030646e2507f2822140c86bcbf1be2500024b1be37c0011c3e04280026b, 0x99531a65ade5c52fcb60005beb926316c000c007731a1b6fc4a0a5e28c0011925a2820017dd65260002a599743a55003302430eac890be3063e6399f6412fcc964578b69f48d8002bc71d0ea187563c8c1c8022400188a1d, 0x502b0c2f88a93e62400300622ed2123ab18c30275aab31000022846a1a5f0002fb1122240054b32e3049f572998c0188cd0116b59b2cb60a2b8a5f16c5c9308b60002d9300be2de9905b0004b6980b456f4ca2f80016f96c, 0x21c36c5318998734038ab86e46284405e94c178004c926e3bcc50003864386db001dcc69888a4216bbc9f57217ac65a0195278cb00833e54ecd10bb3d68812da982c0162868e0176e45f19f9884f43017aaab48b3aa75c8f, 0x16262d2f41d7e22981a3622d8002a59972fe041a256827d5c9800ee63443a61b111825b01a3726ca098448490bc62663888112002533ee194624003001dcc685213c17a42d77b19680a9c08344096d4c9f572017470cb9c3, 0x3ff19c44800020d12b40a4650cf89f5726a00ada310705eccc9813a64d5a48f08f5e202e8e04babac008d8ee63552ccb90e9873318329c43a518bf8898871ccc508900130ea599760ca70fb1ff4248266846707e5b0c5000, 0xa23191741a498c6d00000732636c2d18a37b446692e894c6480005a60ca7214cd2542b4a1dd035aa628002fb0905180001068812eaeb002363b98d33398752e6619760ca710e889a5e01698a187564493d5328e6979051f6, 0x78512061868000bee61cd8a1a1a0cfae86cee16240c60d00018329c50aa2e12c833166d00000717464e1c97f1ecc305eb400165502d0064d4674da1c0849120becd290e4d5cc3f126a0013e8f28fb150e79c0000168de991, 0x1c09c5213c17a42d77b1968047d5381068812da9860872548bf8f6618124058a10907689f5720c8cb19f33442ecf50b305a38c048388f5e24183299cad20a97e19204a8c4ea13562c8a48d3f16e42d8da0684bc9680299d, 0x5dec65a02a7020d1025b530c10e47b30c2fe36ce991a7e22d914b165381f9830493b4c152d52f00b4c4ced327854cc410c31a94d2243d926ea14d206f907220972dba6adee7d16125c0017687e0fc0017d80760ca705d193, 0x632d008faa7020d1025b530c10e47b30c2fe36ce991a7e22d98b06860ca70058a10904fab9064658cf99a21767a8597e30120e4181656925c735194c39b068ccfa238c0f0a122bc18c30e7586400001c5d1931484f05e90b, 0xbec0386860c2e8c980e04e2909e0bd216bbd8cb4023ea9c08344096d4c304392fe3d9860490162842451c62c36c8d1d37e22d83225e9873628699f08cf09b90d57b24dc37846000bec038ba326038138a42782f485aef, 0x29b0b83200022a52616064000ad93b49c090000038a4216bbc0811f6881249e0bd632d015384b6a6180070273262e89f57260241c058a120c23d78d1c872c307b17f08d4b4722f91b68152d0460001a02305aa1d44174846, 0x4421a00052d60498005d1ca9629085aef142c0188bb11502f58cb408424980813c54ed1025b5327d5c8cab2c67ccd10bb3d090bdd0b30511ebc483065338bf0602f5556356754eb9ae785392c38cc6162516374a19207118, 0x346ec4540bd632d0210926278a9d9a0106584fab919567c8597e30520f4b584c2f2e663c811b1370fc4f3cc637c190340ba12030c554247e91987d06400001cc98ba60aed1f10be3066aa330ba0014b43417d8541a000558, 0x900005210b5de0408fb440924f05eb19680a9c25b530c003813b0027d5c8cab2c67ccd10bb3d60a02e8e30120e23d788a120c194ce56905411801197a961226a1a38601925ca9c5aa1180000ba3952c5210b5de28580311, 0x9712e51b2d51a13156a0640d0eac7ca750c8002a5a1943538a734e758c1a00030062263c5b25f770968320006003b98d21d01629085aef2782f58cb40658bf296a60612c082f1c5636a4e389268020b43a85e00068cd24d0, 0x14ce78b21639af42d55aeaa9d39e712c502c0000b54b60ca71800ee634c440834460a6701613e0c8439b917c0d06210c21a180240000681f29d434000180bd5559a79d53adc0aba0d0002a5a2060ca71800ee634c8c01801, 0xa703f30001c09c5213c17a42d77b1968047d5381068812da98601dcc6823049016284a331127d5c8cab2c67ccd10bb3d5eebf28e30120e23d789060ca0b2b4d4ba98058e2a20120ad93b4c68893a4873722f8228443f1, 0x216bbd8c80ba381949f57214222a61cd04981c5f8b7208a2280019721c70d4e00b5f829085aef6334703293eae42f5a01951428800bb722f8fc45324c73d318450889924dd750ca1df1ee6c50c3feaad6ab709af40cac08a, 0xc03b98d04609202c509466224fab9195658cf99a21767ac168e30120e23d789060ca67016569538c183f01632e70c8708a12005db917c0d06210d218180058003065384fab94d099e1c56ad037026d84800032e438e18a4, 0xbc00016d1a7e6fc1378962da7418185e0002f5808a4216bbc8fb05016284a301068812424046278c65a02a7096d4c3000e04e4fab910720d5a447af10bc0580b000600038138a42782f485aef632d008faa7020d1025b53, 0x5e24183299cad20a81604802c008aa05a5f270ce390e604a71830060fc861d58be3063e42f22002e094de9b35c0e0281adb02c0003385a0c009cc502547ce0c128005f812ea5cd01209302f4053ec825f9bf02584c48c484, 0x38e359f2bb57c86bc24000600c450ed2d4c0be58131b526c687732b38643a0082d0ea0940004614842d7781023ed102480b1425189e0bd632d015384b6a618007027600c450e93eae46559633e66885d9eb05a38c048388f, 0x2e3240e6c6014c931b1cce106120003f06e293041cce0bc0005eb4014802e8e2361d657241c9118e4b02bb5e0ae0018329c14842d7791f0204fab90bd60241c058a120c0b00ba2060a23d78d1c7008d96d8eba072ddb12da, 0xfcc18230a4216bbc8f81027d5c85eb0120e02c5090605805d1001643ac65a0195278cb19f2a766885d9eaf742cd1025b535f947047af10ca0382418b36d40e594b75aaa416d1c338e4382bcb42c2b9e7dcb6604178e9099, 0x37a6cdc08d098e15c0004614842d7791f0204fab90bd60241c058a120c0b1103440925189e319680a9c25b530c003813d1c11ebc43284830215c011970c93a55b04800005d801c321ccfddf0066343b9f8b722f815c0029c, 0x7e663c5b02d778e846a05700152ccb9c39a130d4e21d0af1ccfb1ff8ce8250552fa654c42f0006003b98d19721c70d8329c622041a2305338304890052826246d857068329b913711015c0032332ec009f0db8525fc1a24c, 0xca0b0070270c05182484602c0954e0480fd52ccb9c30ae55003302430eac890be3063e6399f6412fcc964578b69f40b000a9665c871c39a130d83300622874083446343b8b60570bd1cd811f600a861d5bbe17c60c7ca7a, 0x27c042b933e688ca1a85680564c05234627441d9302f23c22581005430eac8927a77c63c5b045886db40b0160008745210b5de4fab90bd632d00ca91f278cb00833e54ecd10bb3d68812da980b5f94718090711ebc450906, 0x1821ccaf5601482f580907016bf085b1d428c70071d819ecf49eb2614ac526651c538c180b11d34009d1a4053c870c860053c03ca3b4573062a81bb6800a00188d4b32f0e4e181602c0018011b1dcc6999cc3a97330cbb11]
private def sub_c_0_4 : List Nat := [0x20f57691b2a4dcd009d32623c19417d69278cb0efa1d1cca718301600a8fcd02348e710c489c304a09e4830206eebcc698ea10014000b416b41c1b8005388ed1e52fa654c41380009c77e8e0b1316eb812800622876a5997, 0x1723289a02105b468558f823b52821097646acd8319b7f71b8b68c19da4dd39d276ead71ac89443ac08f7bf01be5fd4104a18a0c93111f00a0580021b00a0140054b99865c9f572020d102684b09d472b455f6a00ad94120, 0x1325c581b4a30e5487516e874c09323f38c6be8530d74b6ebe1e54b17883c8022f1a48954aa300943119a1394844f8a111f6e4934a5d726800b0a617a0be8823644404a0580020644458c128000300040329717030072a9c, 0x8ac114001603bc901f9bf505a0dc0034c04e19c178002683285c0b9698e881380039e264b89ed042d29541872dcfcd20025000026130210002e00c29c180394030011723289a2972500848ed4a05b468210971563e00b1cf, 0x960012596b0960004999b55c120000164fa2e0129601860614e03715c61c228021944d12b846306ec8be82712666d570270002e13e82506e61ca79601860614e3f58ca4741685437f239573522fa24dd10b908c00079248, 0x614e0161860bc5c27d04a09c2404b1944d11b92815a890d58270000614e0164fa2e0128c305e1211d99b55c09c2a96000416833c6b1e41143e2736a44a2904563bc0f9120a6166631f39ae8792382142117812db90c4, 0x30c194e0ca2688dcf9bdd80efd1b654a05a63c948bc41e8bc6922552a128643344844f83194223e0a9d304b296135a20cc5ee6728195a4bf0ec2b80045a134268004961942680045a28c2580045a0a81500040c86c1502a, 0x8cae881696f4e6721b20640ca09c0011c5b81940026b4921900001604e2586196d44853c0c29c05e2e13e8252faec8c19a825415c0105a0cf1ac7946e55c3c42f3f40c80f90e84508a001403980c80014951e0bc0011d896, 0x9024c4b16d3c8ab91216500465e2e96e2687cd2b8453ca87603c6505a722a743a0d0002a5d4c08a0000c29c02c30c178b84fa094138962da890228932ca0855716e3511b90e8f200465c651343e66e12bd4b9da14203c63, 0x4a0bc13868476118010f23c8780e196006f1fd240160005f40c29c1860bd3e8b81944d11b9280ae119120ad356118001281709f4128c306e61d2bbb208c60c230002684a0be9182da891d918335015c950570000940c29c, 0xa01f139ba2a9d0e83e0006c8dc8328750f800143bea0ea0010e81630e118109a811a1562c8aa2222b8b2b0329e1880c29c00419d24042698fc0340570008ecbe92f30720813a1d08c00004c8004e0000c29c17005861a7d, 0x8a1faa7274114868480004d74144500003115a8987332f52c3f0751120005524332e1f8418880009ad220830008b12387e00061c109b84ae4d0650aa3502b8b2b0343a0614e0481261a1891f355d18e3724332f52c2296f, 0x23a8740b18708c084d408d0ab1645511115c5940c29c1944d0dc07c80ed302a3a211024044997a0215c0021d02c61c230213502342ac59154444571650c40614e0571944d0dc07c698e884408912065c2109126e15c0054b, 0x1831584400025e2348e96d30e3edfb9c98acfc83987c0011642a8be04e234c3868000058230572dcc09200278b21542b80002c1180c29c43a2b8c394f606594109a811a15488c5915415c01067490379a63f00d015c00057, 0x150001400110220018329c1fd07a438bc14a0018329c12e9d11927b90e2f05080060ca707409412e001401271280009401853822181bb6112791fb84001b01e08b527ce78c480008ad44c398890005b47d9527ee2bdd79c9, 0x30c194e06848060c552430f815488a1812061d81bb6a2a224489e41422a1f3c8755cfe07f28244a1291ea5923ed728082c19e068c88ab0d000004c451560002ab065392248ec07822d483980d8142951284a1280448f82c, 0xc647da229548452d1294209a6706902a45ea70c18aa25e234481ad1430cc708900008b1e20a100086d1a0900001288f8cf44a0b06920f6689342a9114460444494e2da044000098e8224002801641f0001280ce16801046, 0x7a37c543730d60a0a44e405000035b7097e05c358006227e06fb22150002a5cbf120001453070f80003385a60ca71078d244aa5425334272908a111f49a12da004d19ecf43e4d38d43a169299924b200889004e0440004a, 0x136b4a378b416a1a84d8002af02c5a8002aebd05a00050e870590000b54fa69d7219626d690708de2c4002fb0e01c00028727e2ac002923581ac000904e88758329c3864390c01704edc8c18aa176d489788d3c64747d9f8, 0x3c626c000098ae2ac00002872538a90a50009d18131143a11a359280c40614e0676981680130604e60c5512f11a474b68fb2a41ac578ab75ef0a813e73f02f01e8df183079910a555c8d4a03776e01d9f88b116483a888cb, 0x1920082d0678d6d3139a982501883421d622c0808a880f8a681409b4865fc13c390aa4448e8ab80e2ec0880002c1182b8c952f1ac9406753006031131538d313986843ac45810110f826c2a91114a476038bb1562a854352, 0x60c66c0e9cf606476a50930f854835a3285e1ac001282da7904eb720a429400018538ab82f0934f68ed1b9ae2a46ae1789b0001286791f0d00000c29c6984a5f38570000614e1f31c4d48cd8280000580c29c08c15c98a97, 0x68001a6a021620020e9d5802dc9f891da9429819439a96db12d8a50000a20e8681361ac0ed4b23b52816d1a0843e1f88a6872295b606b000a28528a500096cbb91814a0001409b03a476a504214a6a43586b0009d094018, 0x5a4af26bad70681cc6f24814b1cd228278cc1541a000030a70e49e40905811dbfa0855285280020083c6933449a5302506323ed1112939284d009f5725040614e0a5392244f20482c0d64cda3b46f2241a2ae162f564b051, 0xd0cd12114249a12ca584d298cf4bd46a24940d692bc9d6afe5aa4604f1982a86b000060088060aea5d4e34c050c8e93a73268328008e51800598306b51083c8028245e3494a84a668908a124d09652ca633d2f51a892503, 0x212c5462800522238cc8bf1400c45d83100055e010bb000b75602e29b62e8002d02482d4000340300440305752ea71a60282680040b0de0d626c0e91da941085280000292003323a4e3946030653883c8022f1a48954a84a, 0xa940b68d4391f0c45b93f14900c419831000fc539b720b257d44274538d31835721684f8501675e6314cc9900660b83333618cc99512d38da32cad8fe9e60f8679b01789ec1980001328c67800212ff86580021301063000, 0x7e2724f20482c08ed1bc89068002964d70660000c01100ca5d4e34c0504d0008160ae0d0528310d6fc4e49e40905811da379120c40001860ca70088e500cc8e938b5a06b4852834174a5da60280024d02bc1d4e626c0e91d, 0x2dcec11b8340000c40c29c02239403323a4e2d681b06a514a8602bc066b5e61a976980a1399341940041a26431e95c9496e27673c8c237505405b93f00640c40041d068299ac832504a204d85203a476a54210680000c29c, 0x4f1642a8a5000e69fd3110d6000398f61bc9205303406215e1091d476fe8b73020680002a1737600c4000180220194b9341940054e34c0500c4398f61bc920530340af0848ea3b03a24d5701d000c02a53fa0ae0013218f, 0x7e1528bfc2f03a0000c0060020d09406b2d05fca941da26151364891b61ac000180021ac530c13301ac0001800c0041a0e5180a709b8310ae1ac8e82da350e588b6c14afc644be91f08de32aae75f0e8c64870d600124345, 0x4b6d280a9cf08efec02800444560238004d69480a80004e1540ac5972211d4104a0d00c88f80500a0013584708e001240e568ad04138340000600880652e4d06500102c0741a06b4c863d2b96e39e8ec8c2373bd404f9c01, 0x1f41ac0000993a11c0011c6920cc003f13aa9912b96e7e073c140000300440081d21c70c03297268329918e51800598329c2fe9205303426ed3139d27050d66940b53ab00695503a94af019ad700b0e81f1ef55c2ccc61e3, 0x23289a29703a70c8700520ac58140543e6388b03f28ac47416d1a182ee1f81bf6d8d84b3459682142193596b06101aa8245e8954a84a0d00ccc29394844f83194223ecc6b93406886182f8477bef783c06b6e801400222, 0x3405d44f21108544d049f6030a702419b230119573527e03c861bf1768f9cce83e87817907a821a41a133a59668075268280000263d01d0003294bb167701511b8d17e25b92b8160004d2358110000614e01602230072806, 0x91c0d4002484220614e05a0ce019a624343009c790c34fb1b9da2ae6a40f93d3e7050000940053405d44f2110840614e51302c168338066980a0bea183290e4a9016000680ba89e422109048282629f5f830248120814000, 0x3bc6301aa645506ad3d3ca7840f0000542e6ee01400000a680ba89e422109049f6030a70940162fe92053439050c8c652971b2ef1cd1603bc53cb297305a0d4df8e5640ab9b0d270784dc1a016000631201654d85f532237, 0x4ff0fcb40160000614e0053ec6804f1754120440b0020023294b82807830c178482fa8ddee805000060088160021180296a004a5c652092ea278d01f607861d2b8214f46e097bc20aa2a82383c001161fa13408e000b0128, 0x1f63a835800458694528008b009c2a8780009905b2573bc10098b9a7e0298358000a85ce1485f0006e0d5994078000028ee2346811d8220741d00b1ca0440005c0050306808ea3b0281d0a216e80e4c53e9021ca006890d7, 0x31e1e43c8005382e41d1973c8724821603365122f2ae0b419df383e174000989d7158000d011d074052038a50004a01e0180023946000553807e241f63402790485f08484435c1d7e30e5240a60681e21d184158294b2b20, 0x780040285f0850761f85815824d570ba3367d8f20791580000c0011ca824e48791740005c0050300503a1d54fe160eb8790f20001d1975382e45d4711e4300031442dc7bd1da378741e5800ee852fd0c78790000ea2f3f5, 0x73429863000422108774293d4c58200a673433c00005030a702416046e6c8658001dc2e0028c34fa095d082da342e83a1442dc5f51bbdd18c00191805030a70fb16037e6c990237a4f358240b91740000c29c1ca1ac5c928, 0x2dcc444f131a2433c6b86b0014821f8cf0002e00281818c6808ea3b0281d0a21ca2dd01c98a7d20446872801a034493f8d718c000028185383b8940c61ca0045c8424221e4fb2091964c464d121ae9452a8cf46e594203f0, 0x190cd09c84b27c509ac3c549acf6b9340198e342e4eb964aac2e00018c3b40b0ee16c0143a1443882b13ea7a2dceacbe81600031876816030394008424221e456000250060008e500a0f0358b814a17c5626416c95c631ca, 0x1eac802000003000435a3b0840151bc2931e17cd9311422fc45341d872874d59b83d4460e79281cac194e0b81723180b0ed3ec32e8925b68afd1b0c674e21705e0fe4f6170000e5a2496ea58c041e8bc6922552a128340c4, 0xf8209bf0261033841300041ea086922509432127b3423ef8d2682c0d68c856000501020358001863c9aa85c000060008e51800154e06b39e8ed1b85f0850a4f51b231e87588c1d4230e5f88a60b807c3c0343ed0e8200d8, 0xa17c13046079120c18be4f42ad2b8260005a90489e3ec3b8940050be0618329c18c30d3e8b61da58065a7a3644b45cb4b7688dc2abf4480778c394f3282e8dc02d644c81bcbf80b865ea597e0a02b13a2880ea9f208864, 0xa946e4e201f0740503a14429e2e22f4077ea16cc7950234189361cf7ee088728013c85a43c81600030cc197d766088000050441000b01f3400980b000044100028b84fa2942f8260e85100b16e6228dcd90160007d877128, 0x34027908842412118bf952a2afc1db3024804d82000000a07d0489e3407d80c01600c118010222c00990c4392a5454108400010924118304c00180175a9407c0a0b81e49f5fad204fe90ce19980440000281802cc00ba9ae, 0x72a17c0000502c0080c0061703c93e82506e278d00c3044674a9515768084be8460000513f9e42d070c1b9984900dc0000502c0080c00604407cd009e0810e50c42404c60d0e827080000200c9262058010050300181101f, 0x6689082593e2840a5705115ee1340ea684b33c9f99510b8001168290520010d91c40c0a4148003340a4148005f60a41480044440c3a00013c7d85c01860ca71240a63bcfcc5982d1f653c4eb2055cc885c83e2542f07e0c8, 0x2c0080c0060442e0790c34fa0941b9a013c11a1085c4302f9da05c0000600b0060040145c0f24fa0941b9f62c0170111a013c844210c30ce1694e05687f0850c3b435017e2a4a81d283d4122f1a48954a84a0d099cc8874, 0x51c058000185380140b0020b419c030220802e0790c34fa1182e0a504b0fe1084206e70d0c1f613ced0b01833502f82f82da34fccdf987490d49f8bf01d2a08342673229643a00500002627074000e86878e947a17c00005, 0x270e84940185381683390100e8f4220461f60351209d640d49baab3644118001174b0fce820557681180026b0881100000724401c00007a8201c0024048715020000126121571e48dc0dc000b82702545c8166440b40019a, 0x6245b4b285d0002e09c0951721759105d0003c82005f3861d0000f248090e3e85f000a6c9c095422101fa85517ced02e0001862e00293812ae847929b04a681088408301185b0460000154d8b804a3c84a9a0422100fb0c3, 0x30a709404643ac08b016e2da7d8f223b2308922a4079ea5fc53067762d488752608c000940f200aa6c5c0251864e02305c4761d1fac18448174a904600030c5c005270255d09285360940c29c16c16833a3d7ce3a42e848, 0x8c0002b00512a8454d938030c194e21d6045822a16d3ec299d890e13aab93d9ef1784014129509462d312420c647c1485d6880c9b9860092c887ab9e74aaa824800334180300005010142e8001e40154d8b804a30c9c095, 0x30a70028c305aa6c5c0252702551d97d422ed0d40be33a1263743c0b8c815705e3ecc890790045e34912a950941a159b342729082593e0c65088fb5d49a52d7bb3dae4d003094c71af84589aa1c6e943d374720b34a8cda, 0x38e02c0012801e4682d1d624634c278a421659c8f82c10a4f19a1782a6d3c5eb0120e9b85100c53819c0723165c02c2d8064804049109f0ac5fc638ae12cf9d3394522871d1522b8f950c794148ae270f6c0c016000230f2, 0x28b2901fb570dae19c3acf0200009f57211e1c55c1a47040380034d402030000c7a300302d89f06003c2b128538c08c60d62fe548b411a0b419c031d66a49009184f2f003805c63340c8209938a344d92d8f24fa8e23fc26, 0x38e8a5e980300002d73506a5aa71834fa5b740d6d4fb5ca030050032a80106b0d99f231c2715365d57e8e34f27842c9088509f5b99a16717aa5580a6d4084f84781023e21883b1c61cca1a21082b83d0761bc72e039e71c7, 0x614e0051860b54d8b804a4e0790372fa1198017535c010b41e00acfd5d918300800002a9b04a4e02046e7ea8902b0031ec010000c701402e96954538c18018041ac3640817819b58090923add5cd7fd1e51a73a12a3f, 0x46f3d5da3dd2a0408d40ed2542f107a2f1a48954a84a190cd12104b27c18ca111f054e98a5af709ad106619ca0698cab43b02000002a9b12a0614e05517c891da16d4761200580000a4e18017535c1891217d7eaec8c180a, 0x8c7d8d00482fa8ddda3dd3062da4704600002802a9b04a4e04a8187eb3d5201832a01191d97d7681180004553824c2431255d1b8f29c88755382300000aa6c1280a0164e04a81860ca710eb022c05b8f796d3ec8ec8c17d, 0x5a0100119713e040234ed644028fb32033601000005270255910600201182829b04a02805d4b030a71facf548060ca8102390f085b09a092120b71e58c65bc323650ca0280023b2faed02480000aa6c1280a0162540c29c, 0x6ba060033230c149e94d2b0160413a4c1a96a705c8015367d8d0175412120cda3704a26d9f8b6769238c2025000a281282500146df60250008942513927c50ab93400c20400052ca1202c000b800aa6c9c095030a7061825, 0xc149e94d2b01604000cc10b00c14e0e5172a6c9c1c321d1b9f904c13a5c52416d87878c5e04e0000140c00400cc8c30527a534ac05810982a70728b90022e14d9386c226dfa9c321c20df90460000144a8041caacc5c138, 0xa5602c0802543ac01811ef2dc2f0e7a3b2c0844b6c6e4f6ab8128000300100080512a395598b8270d743000664749e60858060a705ca9b04a1182705c3371b8f20250000154d9cf2e2c0e0f9520b80002300503001003323, 0x160402f27b30e3eca90af878118000055360614e0041ca2e55709339ed84033235662e09c21d604580f796d3ec9edbb0bc0c00429380ba534ac2e000030010033235383945cab30022e002a9b270255ae860a4f30694858, 0x12aab9b085c08cdd8fb3200ba9ec2f20f200348250330c2cd03191f2a0935a23747e65301d8b11c61180011c690184001871f60f9f9c3a0ba0002e0055360614e0041ca2e557093230019918010c011a939f69834a42c52b, 0x12c73d8185c0001180c29c0083945c80100c3005c0055364e04a99b35273d049713923895402130e548f196e874c09323f38c6fe97d0a62ba35cb143c21c1385e35a4b63102700004a0614e0041ca2e5598061802e002938, 0x12a4e07aa9b030a702648e16cee0dc86d2548bc388cc16b40c3a00045830838800524024b806d0001551d8180021cc2c0061cac01813b8864fc076a961ae4283080060d0e81983e1fc0cc0016d12c0154d9652dc1740016d, 0xaa6c9c01853801072801172118271f63c81723707304a875243f2008000020e55662e00293809c7d80c0013c8a6d4e0b908c172370731822542c0f50c0dd82a8063e70048d1022da53dfd8251801751d8330c21d012800, 0x7c17a1d2820d03201398b07ed5c14b2506444d1302500001a00902022301f90a6490c1812c3a3de0f87f20f50434922a5366844d268250000186004c60ca70138780aa2d9fabb0220521a0a7b45e1c47a8cc16b40c12800, 0x912100000735364e0a00407ea0cc0000400a4e1f924804a90c13855222fd41280000a4e1f9248008a6c0c29c180094cdaae6c20f855c3a04a0000c0061800149c3f214c9200229b12ac194e16d3e6174a7a3704afed5727b, 0x538900c1c3a6247bcbe98711a0dc0000400aa6c0c29c04a1cc870f68dc0dd573614770782f20f2003491284a66818c8fa4d058530588e3066300032370800f82343a04a0019a0271568a0fd04608c00004cab08c0012ba48, 0x8a8f4c530250002d8c7bb809c0000217d11a09cc184c000010029380300940100113e0dc260270aa445fa82500001002a9b030a70c3a5708c120ca1f3351194468550980011da372fb2382300032e116a701800201002a9b, 0x30e778388000080149c0610e21d02a9117ea1840002711a61c3a00017c3e5fa87100001002a9b43ac081396e2fa1840000400aa6c9c0950300950eb00604580b71ef2da8ec260c000c0061d1f346e1383c0111950043990e, 0xce1d1a90b36d40900ea598b09e8088790009222a3f00e61d0000464ae1180000400aa6c128e50c2900c187111a5f43a16e43a094000251ca1852005b1540154d8552fa444b703300465c050740004e1240337e40cc0016d, 0x7861f0000ab07d0e83d000030a7002a9b04a7d8240042fa1e4139de4801e4000185380154d8253ec120be918336ab8b000415c61c46a7b3066a05f05e41e401410d244a128343340c647d26b44058530588e30761180105a, 0xaa6c0c29c00c004f21c30908ed1b8400f2000020055364e04a818538094fb1a02ea66cb004855cc803c8c01ca01800b616468de9384e9834a69580b0f461d240404f64382f41162c1f062010022269ad4551820940022c, 0x140000500400aa6c0c29c06e120ef17d48009c240002da17426037000094020055360614e0ae30e1e43e0483287d8f21a80c2008cb88d1540dc8880a014000c3a1d0080144aa3b2fa234c186108c5d4012110f80010e825, 0x5380280b29b39e824b730248001800b231c4990e4d278c7305a282700001002a9b030a70051cf2e21704982155c61cf196e04a900600e587402800027156154128000080154d81853809405048180394009e4336ab9b087a, 0x7706104d010189155ad0c104a000028185380280b24000cc8e93d29a5602e60b45060990008e53182cd4d93812a5943103c2a5408243f2822344d001185eee1a089a865154c20c10a0041ad0300001cc8741f09000002818, 0x140c29c0140581283700cc8e93cc1002790f99f60084e1812647f518c08b450f009c00005030a7005016008a6c9c09504a09cb01de4803940300164699293cc1a52d169580b0608ed1bc89386439a0c1162c41619011, 0x9820952ba1d2702551da3791270c87341822c5882c3291c044c245502031060b5a020000028185380280b0045362541296d0b81741b94f47601800b233e68dcf252798209c184547e01cc1280014c0d1a2bd31942d83c030, 0x6066a04685522211e1d3f855d21c13a1a4e809c0021b43209c00005030a700501664749d8c4d69820952b98729e2b90e92d536040b2b030e8244b41c37d345e3ec650e70ea070100000140c29c01405991d27a534ac05cd6, 0x30e2b802a9b12a09c108623500a1e11a01541841800004a61d0e8042fa1184698304e0001298743a0100c01000209cbe84611a60c0800004a61c5721d0300400083500aa700501664749e60d4b6313592b94f25a0114d821, 0x1541159154e8740340000a030a7033b4c0080182a0536a40081298729e8749680553673c3e3fb066034fb1bf0660001298729e2b90e8055362540c2570201504d0e22e60c000d010e863136489050438828100005cc4d025, 0x2c4b40229b270254c61713514543a08d12270c3e111a2f1f4308731550387ab2208b0eaa703300006003067004094c394f15c0154e00a02c4b40229b270255a90332ca085818747f06a28a8913863e046d1701a444308f5, 0x538fec1a88e32a6645f8a03b881020b4206e2dd5ba798e40f00010981e0dc0026b06a0d4000cd2f158090aff51b5c97a53ea4280d9ad030180d40020f504348342594cecd00ea4d0680000c01000c0081298729e0154e00a, 0x30e53c57005030a700501625a0114d93812ac18080020b419c0310169801c068334d8650e797d0f82343a18317c3e4ce8618b07d8babe70689d1442581d2a3ea1876644351d8bbc0781180680050e43c23000522a213a306, 0xaa20940048985e040128004d6a48c00100005cc813f401a000bad4a7ea0280021d4528fce384000a0000c29c00aa6c0200a02c094c380d490008cb80164695ea582706149c10cd66306a04685522211d2288350401000025, 0x6880b125065064608a60309753367481a1620cd6d1b76e92e4fd81b0760d096b57078721d02bb01a001258dc078001031470680010d81b0360017688006600140406060001404bd04e00022d4b47e9d012a1f43553a6ad50, 0x48a224198000642784ac9e8480442b832000ed1ee9750ae328814230640000200532f52c0c0014ae61d0ea2901e4511f9cb60ca72470552220280682541e4014122f1a48954a84a04ecd12104b27c18c8fc8985e934a5af7, 0xb8001490770a6000c3a1d01e0111f9cb0300ce449c732e0d01dc6313c5d4298010760014100447e06120183154100263b40a60010dcfe0980011608c0800010da890760010da1e068001078d26689343428249065ea5a4a, 0xc80e64485d38d18c1d8000a695c0222947e060008aa0c20c8308000300045524032f52d48a7443a03c0211447e4442e4d63901901cc8938c176318610000108a1cb030a7104b203364b5a5b770ba00022d4b4e95384521a, 0x32f52d2ba1d4528fce583b1345cc56bb3222174198279120cc00045a96874078042288fc0c2740b87203248943e86aa8d500ba0000c00400a0045518348065ea5a5743a8a407b232288fc190552220ed3a2910c2172939c8, 0x47e900c18aa0662e01a2745221741dc8938c11830833000c5882c320c2000418643900ec00045a9661d0e80f0088fc0c29c0772241a04017353a76c3a94e0d00028230e92922d4e081542a883b000060020050022a8c1a40, 0x688330ce5034a056a1a02a0000102f9c70660000222901e4511f81843a95c0299700352c06a403062a81997d0ba0c81a0461700ec068005229d24484638c184230001345cdd985d00001002997a9606000a5743a8a407914, 0x9a33191503068940ab4da052000cd2a506800006a403de011149cb3bc3885518347e0c85c1ed132824fc80f2280618329c02232a03857767468d592a17883d178d244aa54250c86689082593e0c65088f82a74c52d7b84d, 0x4523885518347e0c81999708a2e01502990ceac1480001a900f7804396778f68994122a8c19f945203c8a23f030c194e0952713d5da15d35c4a85e20f5048bc6922552a128340c849e62d9a2420964f8a13a6a9c0a57bb3d, 0x80e0440f89502cc88198000088a407b232280618329c834e98640df3f149e6b032001468aec0705a00006804396900ef0e215460d14a3f030a701902905a0a9d58290000111f8185380b417c8605400006804396900ef1cf, 0x640010d8190320009c54a01a90055004396779048991c47b4149110547bc169cf3f28a40c29c1784a8d582532e90ce38880640001680445203c8a23f030c194e12d834e98190c80547e019d4a271218770ca698e8815000, 0x580c00e3740320e0e432274ae8165033000035200aa00872cef209132388f68292220a8f7a2901e4511f81860d5289c4861dc3281920f200a086922552a12927b3448418c8fa4d6880b01801c6e80641c1c8744e81d1ac7, 0x7072050ba09ceb280c80001a90055004396779048991c47b4149110547bce79f945203d1f8185380ca038112052184a8331784a8d702532e7b8a90250000108a1cb030c190790050434912a9509493d9a2420c647d26b44, 0x4124b643c1a2fe754240290000340222901ec8ce5818538900c18aa3bc8244c8e23da0a48882a3de0940c8df3f149e6b025000c018880422872c0c30641e401410d244aa542526249ecd12106323e935a202c060071ba019, 0x2a08d412250941a01a35f4a647c0e82c03808c0024b1300d0004892fe29a8b8730622564304202215c19000a2eec5e985719440a100310002681882a0000614e004228034e58ea55c71cfca3f622c0181160634c30f79cf, 0x79d5c9a005102a0000223f4520601280138e30072c3a053224bf8a60540c9a291401a72c751f901ec8d4e3d3760255b6102357219d793739e46293b4c3bc96c5a92a02a08e81a2f74c3300a80023073c5980422872c0c306, 0xa964510fa1aa9c722a855102c0000200d3f28a40791447e72c0c29c04a3007280187471c752ae053225a297f14c0a8190151943b6433af12a4e0e79187620c47a9de4b66b8368160c008d17a250944a9ad3a62724f8a10cc, 0x532e96d4b9054698590290006693b02a0008b813b36052000cd27704e000cbd4b41e40069065046cd1f94e949a8b8a60250008b41182300092c6d02300003c021cb03071ccb801a9660c550ad766444138164e805800045, 0x18265ea58250ea8942502327250a5c3405b60a65b82500088893029000304cbd4ba94c01830254e8a214882920a0c65c2db96e9e053832680764128002aec4c1900018265ea5a79062c781880045a2a4188000b257ccba9c, 0x2c0947132347e060cb8010200a45547d766140189110684142731112a6c8773a26e49cc080000b8a0826034000c18cbd4b7d54709184f17a5e1809531eed3e5ba475b749e80031000a49068290000111f81860cec217c1f, 0x39e8240b0251c48fc0c29c0a60428097f1ed1f482861182139888953643b8148316984ecf7810000a281883100146dea0310000111f8180b01401a3721ca1105514a7440a4000530088a4069f902a2d8c79cb4c8778e7a09, 0x62000080d241ecd126a820088a4069f902a2d8c79cb4c8778e7a0902c094710992288fc0c306539404bf8f68fa4146084e128255570ee1d4979278c015a17ca506b02c0014031c0520000222901a7e40a8b631e72d321de, 0x2a0008a1cb156fcc5c0100000340222901ec8c8a1cb030c180a8b64c863cef1cf4122647101041e3494ab340969341481632e004c18aa15aecc3f111a4e0b6802db06340dd303801e0010315c07000116831062001258eb, 0x7a6ebc6517f1ed2063e9d51ae004000a61831f41280002a0600200d01e040f680139271c72afa1c4265049cf0aa7e514a3f16c990c78252fe3da3e9053aa1386bb1112b2080b000008034078100aa8a51f9cb2c077a47264, 0x2eafdc1d0148eaa10370e501a004000044528fc00a975367a86493122872c0c21d634fdd04a840dc0523a8e501a03c001d79da034000044528fc0c00d3f203c0805502a73d048991c47b4728015f471ce481691cc4581025, 0xa9cd66a780faa32247ea2b4e8034000670b49611e80f000004010731820600327d1924c54d80438e19d1f9cf4125c4f69c975e07e2c97f33aa6082c244b60d0068000084511f9cb0308a400a9b262a5c649ea01e76cd9257, 0xe63040c0064fa32498a9b00871c3391447e72c06a1d622c01d63f71570e4e7a0977c07c1a2984b60340001800240403d430041cc608064fa32498a9b00871c3385a2288fce580d7ee921f8168a2e07c08a7353096c22850]
private def sub_c_0_5 : List Nat := [0x604631204820aa5f488c59020ebc0509e33a056244ac1d203c7ebd30140000080200871c0698c1923040c0064faa6d8123f481208bebaf2d01540824820201ea187326219c08a7353096c283726b215007c8902a00000802, 0x2a000008020e63040c0064fa4c54d80438e19c2d11447e72c1101f04c27904d170aa844bf99d7e1121204ac0203a507a821a4cd12ca6749a0340a800501030068000020086081800c9f464a9b20201c021c70ce8fea180d, 0x47e72d202437ef225049c90a918c1300047f2080805502c0000a81100219d398021821cc6493153096c2835908a4a0021147520280c0064faa6ce385a47e72d2400f9130442a0fda94fc53a039294098f022b6e95440d550, 0x7400004c5c072001438090d20d0002872b20cc0029205a0b40034d2e80b400311030a70540330520000c00100c9f498a9b008008e38670b4450e5a9c02a0592024304cfddf39cf1d521d570150000100080238e06003114, 0x43ac45803027587e508c3929416dfb8ab77c548ceba44127200f8114e6d314c25b0a0d61b93521d406414a740b237c168bc07a57db80339c8069ba384068c157981e27c18de4839074820423eb5b5319c52b601400004c4d, 0x19d24c3d8345c0b4951a1065f1bcd181500002626034000164af8010ce0614e34c00872d82af303c18c1c83a7d6b68595039a639c0f0003f8f200a8000300040327d1924c54d80400471c3391447e72d8329c1821cc05015, 0x300193e931004010051f422872d813f741207d4c05a0b68fdd60ab4e1411d23ab032a214d0903f2325801c76230e4a929c178f14bfa11084045f3bf10a80b5dc0592bed4948a746984040391760c0700a81e3206798bb36, 0x925fc0a8ea90eab80a800536060008064fa4c4010040147d08a1cb604fdd0481f0228fd801c76230e4bfbac15616c212114e1411d5ba40ce1698329c7ce06414bf14e837cfc03d6a4055ba3770340ce7201500000433a9b, 0x52a1280db7a02a9083191f55222c4134493805821ab17540500022c3e40580011c25605400004002008e381800c8fd4da7d0147d00ac7f02c90c0500000872d4d801004028fa01800c451383a4a0871d1fa9c622c0181439, 0x166ebc8c1bf6c22485f0550ac19c2d0401fb239e9a3d02a00000867030a7003004004921218103da0288a1cb38e7e4bf8a63bc2cdd791837ed49b0aae1241568b85620201d1fc820282e0178f20229cc8bc1e84217aa5100, 0x1e40540000a008004011c70300188a23f396a71242432fe298fc8100aa248f69de166ebc8c1bf6c20504abb102a05836814000a2886816000004010a600871d1f97f028255d89ae030a7124006486040f680a22872cfc9de, 0x1f20408b8224b0058001fc68e0880000a030004030020088fd4e0160386b8dc81e05a4aa4102205e0700000a030a70dc86d05a001491b503c0000200100471c0c00647eec5da19d0380000a004002008e381800c8fe4147f, 0x7685d4dc8223c07b5b090537e3d82411802c0000a004002008e386747e0412c4898ca1501100002a4e00c00100c19c2d00447e2f87c8100449600e00002a4e04a818002404038060ce168010042288fc0b01c05a359da0be, 0x44a1288f82c1a483d9a24d0300040300422872c88b740600680e0000280600090100e010011c700c19c2d11447e0582a9110202b88ba58912150febf402c0000a00a0300048080700c0080211447e72d4e01512a05aa181c, 0xc19c2d11447e0580e0553c02f80a8957684147b1400ac45c7ec897ba8f40a80002c0600090100e018021140202b8c381ca8645c200f90380000201002ca080a00100471c3385a47e3f40dc8901e9640e0157ba2540e000, 0x50406000806004350490c31ba028021c70ce1691f9cb60ca711ea597a62247403c79873d1c81d03a0004f0958b207000018002018010151a82486181400871d1fc890a91962c5170230740b0000280600090100e010011c7, 0x55c0bc000010ce9605700a0040108a3a90e89941680000219c0c29c02c0180a89200872c618ab0380752c10100f50ea2545a8c2b86e8140044511fc59270fd44e140752fcaa3a1105a0880022509447c160d241ecd126868, 0x6a4c802f0354010a0471950564b5a619917e280ee2040820dda10390ec0540000a008004011c756e9e6394974cc0e40000a00872ccdbef25a0d00027460ca71570307de0cc0028722c0c000004002008e39cb030a706c487, 0x471c8a23f396a71da2110924441782590f1f48b89955c1cc7503301e25de981600005005004002008e381800c19c2d23f396c194e0151ba30c490d4156059f381c03a9d1442910445d504d174234547b02d2300bc19834, 0x7ba9340682c472034000180020192005b154028808070ce0080211447e500241172fa960078fd7ba03c000180020180aa400280280200238e41439c548fa73c0e00000219c2d0187ce0180aa400b62a8c181401440403804, 0xb4450e5a9c7ce0580e1c93bc03643b1255c4b5a59bf6ee2708ba580360340001502c6e4008020385a00c006480028021cb392778079ae0ce169f38aa0284511fa9c2305f4dfc0e25a4a82f20f5043491284a47acd12c91f, 0x2a9000505a0e203cfec1d02c1cc6f454270245fd51701e0000200100471c0a23f01b2242a4117e3529088160000600080648016c5518320201c338041fb50c2000f0000600080602a9002d8aa02802880807008008e3867, 0x6a8ac0d08e32a0aea88163322fea80122f6771020b00360761580f0009e55bc9503a002a5d4d036000fe3c102c0013583601e0000a004002008e3a3f01b2242a00f4127263180d0000100080238e0511f80d9121500c006, 0x2543e02f007000004338185380344a89e00c008021c70288fe3f8f203ed31398111820286f36c02a9002d8aa3064040385a228c1a44c110a952a8d46383b090a50261f0724f017d22e61d5737512ec49e600f4e8a214885e, 0x52a1283423d6684e52104b27c509aca4d296cf6b93400a25326997a5a52215719b8c0724038000300040301548002833a9c01a2544f00200871c0a23f8fe3c80fb4c0b403df39ef30e16c5510100e4512c117138528dc81c, 0x1784e09501f69800400001004010e380743a7e4e580a2c0265811cf04aebcbf914030a707548755c0340000a008004011c70300183385a47e72d8329c0280344f0951bd1fc608f203e04539b4c01ef9c03a0f2008bc69225, 0xa6ca716d00700001e9b50300e0000353660cb6c038005cd4da7d0060000067c804000005730020000614e0043968fc008020ce018e380a00e87588b00604580fc85b39e8244c9ed04aebc0815233a2a82fbb42220340c829, 0xa0606000006024b6c0b00001aa700a800010c8c0a00000203404008000035830120000069b00d000004030060000040380700001e8380700001c06ae500e0000080d01e0017350601a0000080701400003d369f601c00007, 0x38a793c0b43d02810647003800143a1503800116996036002a581a0340000200700c0480c80a01f32260ad35bcb8a64cc75713416cae39b335d5601a0000500a81801e0296ed271a0b416aae29b531a6daaf0320000b00d, 0x1231f23703f052de4168004444c81480001e0100501200c0580f80244a1288f82c46c8bd4aa422966f0431390628c1e73cf01c0980019a24a0940034d4160880001802ab680f8000023800e8000340100380256e06d44291, 0x5eed001614c67a6f01c236044094169c721c70c71bfb05266cb69fa05e0b00000989e0bc0001800c0280781601a074090041a483d9a2950961a126b3d04a400a602244a1288f82c46c4f97b838272509a0086504098530c1, 0x52a908a59bc10c47c31a252720c5182ae38e438718037c86bc3eace70c00c0001501a0180929106a8104719905a0000c00602403c0500d02c0740f80400483c8022f1a48954aa300941a19a13948412c9f06328447d2694b, 0x4842180194b05e6f00701c0000180901802a0580681f03a030168681a483d9a24d67a0942511f0c6a552103155cf3e4b0c105e0000301201e0100501802a0340e81f02c0080602d0d034907b3449acf41284a27d5c84722f, 0x18000078040140580e81200c0600a81f004ab81680c0944f97b83852a9088f90006200d129394608bca59bc10c0bc073ce1ac0ceb908e0fab39c3034000f95d4114066000009430020000100401403c0e22f52a8c02502c, 0x52a908a59001a483d9a24d2985e8de04a10c509129394600bc0748a98e15117464066000078040140080b01d0240180c01503eab81680c0944f97b83852a9088f90006200d129394608bca59bc10c0bc073ce1ac0ccd7834, 0x182509a00d2066b781a0230231f87b29987a0440000f008028010060240580a81d010ab8168310068949ca300948bd4aa422966f04302f01cf38488c147e8a644b1a8fcfc40881100152e6403400003c0200a00406416a2f, 0x540900601e0280200202c0755702d45e8954aa300940c49ca4210c52cde00305e039e701114c0380000f0140540301202c0200381903a0100102d44a4e418aae0068c02522f52a908a59bc10c0bc073ce1ac031f2229, 0x32ac7ab90b40824f808a0c17ebcc1702305e4b5b83fb02e0cea5cc85500841a2d32db325bb86c05c00004ca5068001439190660000e80101070d0c1c701c66e3716d3e63c84698317c3e42382f000a48dd023000bb43f811, 0x6a000cd29d0680014393305e0000e80738e038162914e80b81289305e7441700002401806816522a213a29404ac781a0416a8094002879a20d00001d02a0600200a01e01c01006024064e190e38e038162910b2a213a01b, 0x2e0c01037002e0017d8200400000e80f0140480380402c064e190e38e038160592bea213a02e05ea78f583404acd9f59900442c8d0bfb6e34f81a817ae49eea5cc80565b47dade06cde26386a05c00004ca206c001438ff, 0x3b80d81bb822fe3da458382340e0001098240e00000a00801c2c9bc3766841b8002ae0d81b000ac04857f8f3246708e0b0b06c0017d88706a0000900600801c0c81a5bcb4e64cc756e0b80001d0340480702c4e8438e182e, 0x87c4b4398500740e8001576f80e80000a01eb941c80000801c0101a01c0b148a884e8adc1c0a03b283062999082199a029e4f11c0f40380000100381a004074042b702e038162915109d0190b4082238ca82b06a1c062b24, 0x22281060bf5e608c1d03b8dd1c09683c6e0e247b04804808c002fb0e40f00001f058164afaf3320cd8280277160ec0001802a01c0200f0140e40e81605816544195ae44f97982333d4f85929116883008a9e2d0790d319b, 0x7a0801f21d49118c1e00001e0282803b7122181e00003a1cc1603a8dc0e80000701e0747b2914e87441204807400149024048001a69720480000a818008028078020340740382c522165442740366554f31eae42d02093e, 0x522a213a03c05e7ac1a336320088d0d678de1cc283710780000300400e0580900e0580b9698380460956f2910740f1062073ea2ec1e83c000a1caa83d000018040150240740702c05cb4c1c02304a9d23719b3967d8f983c, 0x240180e80f0140080381a0785a00702e5a60e011ade02e0b02c95f522a213a1eb068a699b3eb3202c8d0d3eae423815999648770f497b06f0b5c12390a52681f0000240180380f0140580e80e0580b9698380460942c95f, 0x5c4b7e86cc69b6b8d614e599cabc1c00000c0480e80f0140100381a00405c0702c0b257d48a745a60b81c02304a0f0b41e407c66ce88240448319b03216924c2082b164d3862b240267a41b42d0700028b55802604c00004, 0x260000e80f0140100381a004790b401701c0b02c95f5229d01299b3a20901120c66c0c85a4930820ac5934e18ac90099e906d0b409800034038162915106545a0383d00f00001902a060078070080281c00e04730663ad5, 0x82c79f58b2a7d5c8471eb05e1cc292790480f0001096fa0900001d00e03c050020340580901701c0b02c95f522a213a1680780940982f3d60d19b3eb320088591a1a7d5c84702b332c90f497b06ee082907092a0c010379, 0x6801041f80000801c0780a02c0680101301c0b02c95f522a213a29e3d60d012b367d6640591a1a7d59eb908e0566659217b06e0f237ab70e068dc103e000028078070080740d0024e8a454429e0b257c1a336320686b3832, 0x58a20128200a4adc0983e07405d48a740642d02088e0560d462b240487701b0370670b4a902125472c8a0051783a80b80000801c0901a01c04c1f03a02e0b148a748dc745064941680c0100706e0080002914e8280ec8c5, 0x366541c0b456e9e05020c8e00140000402c0680900200e0740401507c04c0702c522a213a0250740fc190b402e1044702b06b1bcfab1e6481493c8fe06e0901989385072c8a0051783a8028000340100380203a0200a80e, 0x4c358533e491072c8a2294bc06c56a6902093d2a4e30020000500f0084006920f668934a602244a4e425142680779fb829036000028084ae05c0000501063c0980000a0205b00e000068020070040381628852204c1f005, 0xd1284a272509a00050000700082d00600c0000a00801c0781802a06411cc198e0b96aae25bf4366dcc65c6b0a72cce55e00c0000602a0740b0080020380980502e0480528244a1281882c27218ca111f55c00c06344, 0x2a03c0200a032060032c05853866b4e057cb55712df9c53196a4da98aabc0a00001e02802014032b89725290174ac058000200141b81b00004001b2402000006010056040000054e80400000c00a2d00600000a00c1f80c, 0x5220c8208c53b85e410968387404f4a3a85a08400007008028078160060e40d0010b257c31b360440fc1904118a4f8100b406a09416a888dee30290210009ac100200005e090aff19b5b8bb0a35e40800022d1e007000012, 0x3931c1f8320823142c95f04a0b4109675e6640cf33619d24c1a01116412c0f46f076044000030300740400e02ab553a03f1680ad9203704a244b40d977e4a80f01e00000c0e81301c068050020029d01f8b4056c901b836, 0x3cbcc9f0630de0819b02245ce300780000603c0503956c9d01f8b4056c901b8592be640cf01e66d24c1a02787c078002923440780001900e0480300b00803c050150300580180102936d6fcc25c73615f50a5ab431754d9, 0x2936d6fcc701f30971cd857d4296ad0c5d53640e27407e2d015b2406e0d948832082c781a88e0b257c1282d5111bc608524f20f0150d97042c89517f7d62f23080f00001c0200301e0281c83f064104628b406a164afab6, 0x56c901b8365220c8208c53b8094168149b6b7e612e39b14295f2c15ab382862ea9b203cb41c33c9404f4c2d01278d14a265970ea460090000263c0090000600381200c02c050040320580181a0100380101d02a07c08801, 0x988e081e81c2fe2edcd105050474008000060740980e034008038090029d01f8b4056c901b8365220c8208c53b85a0e1d013d30b51c80a00002c050060240100a8180320740980e0340080181601001c068170029d01f8b4, 0x100381a00200c030024e80fc5a08e0560d4383247040d8040000020695b806000018038040060680b002024074070080029d14429105a0941f8321681044702b06ac799203606e02569ade98402a378c10e61493c9f5, 0x5e008000055100100000d0040180200501c030120020000300081a0e00300000c11c0380000c00e0101a8040000200e8f601a0000480532002c00009014014d08090000142c80a0000200d00102068c0480003601404008, 0x160080180400a0040301f8c20040000803a5fc03000012004040103480040000803a5a002800014014af804000014168030000080a8051780080000200606c0212a0040000401d2a4010000050060940180000401c02005, 0x0]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5
private def subTree_s : CTree := (.leaf 11 11 2047 63 2581 90 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 946323 1788704 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 946323 1788704 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 946323 1788704 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
