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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (148, true), (58, true), (162, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0xb0630006e04b0003e04b0277c223, 0x620630002a0630002906300023063, 0x1003918b1002d18b0005716300068063, 0x1c02b18b1806918b1006918b1005918b, 0x1400f28b0c01b28b1c06518b1c02d18b, 0x1001b38b1c03928b1c00f28b1401728b, 0x1802d38b1801b38b1004b38b1002b38b, 0x314710002d47101402748b1400f48b, 0x59471000554710004d471000494710, 0x4d6710004967100039671000356710, 0x558710004d871000498710003d8710, 0x49a7100041a710003da71000598710, 0x55c710004dc7100049c710003dc710, 0x51e710004de7100049e7100059c710, 0x560710004e0710004a07100055e710, 0x5e671000526710005e4710005a4710, 0x314810002d4810005aa71000568710, 0x5d4810005948100051481000494810, 0x516810004d68100039681000356810, 0x498810003d8810005d681000596810, 0x3da810005d88100059881000518810, 0x5da8100051a8100049a8100041a810, 0x59c8100051c8100049c810003dc810, 0x5de8100051e8100049e810005dc810, 0x5a081000520810004e0810004a0810, 0x526810005e4810005a4810005e0810, 0x494910005aa81000568810005e6810, 0x516910004969100059491000514910, 0x3da910005189100049891000596910, 0x49c910003dc9100051a9100049a910, 0x51e9100049e9100059c9100051c910, 0x5a091000520910004a09100059e910, 0x5e691000526910005e4910005a4910, 0x496a10005ea910005aa91000568910, 0x5d6a1000596a1000556a1000516a10, 0x598a1000558a1000518a1000498a10, 0x526a10005e4a10005a4a10005d8a10, 0x51ab10005aaa1000568a10005e6a10, 0x526b10005e4b10005a4b100051cb10, 0x51ec100049ec1000568b10005e6b10, 0x4a0c10005dec100059ec100055ec10, 0x5a4c1000560c1000520c10004e0c10, 0x568c10005e6c1000526c10005e4c10, 0x520d10004a0d100051ed10005aac10, 0x526d10005a4d10005e0d10005a0d10, 0x59ee100055ee100051ee100049ee10, 0x560e1000520e10004e0e10004a0e10, 0x5aae10005e6e1000526e10005a0e10, 0x5e6f1000526f10005e4f10005a4f10, 0x527010005e5010005a501000568f10, 0x5ed210005ab01000569010005e7010, 0x51461800454618002d461800569310, 0x496618004566180035661800594618, 0x5d66180059661800516618004d6618, 0x49a6180045a618003da61800458618, 0x45c618005da6180059a6180051a618, 0x59e6180051e6180049e6180045e618, 0x526618005e4618005a461800460618, 0x5aa61800568618005e661800566618, 0x51481800454818005ec618005ea618, 0x4968180045681800356818005d4818, 0x458818005d68180059681800516818, 0x51a8180049a8180045a818003da818, 0x45e8180045c818005da8180059a818, 0x5de8180059e8180051e8180049e818, 0x526818005e4818005a481800460818, 0x5aa81800568818005e681800566818, 0x51491800454918005ec818005ea818, 0x496918004569180035691800594918, 0x458918005d69180059691800516918, 0x59a9180051a9180049a9180045a918, 0x49e9180045e9180045c918005da918, 0x5de9180059e9180051e918004de918, 0x526918005e4918005a491800460918, 0x5aa91800568918005e691800566918, 0x496a1800456a18005ec918005ea918, 0x5e6a1800458a18005d6a1800516a18, 0x4dab180049ab180045ab18005eca18, 0x5e4b180051cb180045cb180051ab18, 0x51ec180045ec18005e6b1800526b18, 0x45ed18005e6c1800460c180059ec18, 0x460d180051ed18004ded180049ed18, 0x5a0d1800520d18004e0d18004a0d18, 0x45ee18005ecd18005e6d1800526d18, 0x5e6e1800460e180051ee180049ee18, 0x5ecf18005e6f1800526f18005ece18, 0x5ed218005ed018005e701800527018, 0x454520005ed518005eb31800569318, 0x5d4520005545200051452000494520, 0x556520005165200049652000456520, 0x51a5200049a5200045a52000458520, 0x49e5200045e5200045c5200055a520, 0x5a4520004605200055e5200051e520, 0x5e65200056652000526520005e4520, 0x2d4720005ea520005aa52000568520, 0x496720004567200049472000454720, 0x45a7200045872000556720004d6720, 0x45e7200045c720004da7200049a720, 0x5a472000460720004de7200049e720, 0x5e67200056672000526720005e4720, 0x454920005ea720005aa72000568720, 0x4d6920004969200045692000494920, 0x49a9200045a9200045892000516920, 0x45e9200045c9200059a9200051a920, 0x4609200055e9200051e9200049e920, 0x56692000526920005e4920005a4920, 0x5ea920005aa92000568920005e6920, 0x5e4a2000458a2000496a2000456a20, 0x45cb200049ab20005e6a2000566a20, 0x45ec20005e4b20004dcb200049cb20, 0x566c20005e4c2000460c200049ec20, 0x460d200051ed200049ed200045ed20, 0x45ee20005e4d2000520d20004a0d20, 0x55ee200051ee20004dee200049ee20, 0x5a4f20005e6e2000566e2000460e20, 0x567020005e502000566f20005e4f20, 0x5eb32000569320005ed220005e7020, 0x554628005146280049462800454628, 0x458628005166280049662800456628, 0x45c6280051a6280049a6280045a628, 0x55e6280051e6280049e6280045e628, 0x526628005e4628005a462800460628, 0x5aa62800568628005e662800566628, 0x51482800454828005ec628005ea628, 0x49682800456828005d482800594828, 0x45a828004588280059682800516828, 0x5da8280059a8280051a8280049a828, 0x59e8280051e8280045e8280045c828, 0x5e4828005a482800460828005de828, 0x568828005e68280056682800526828, 0x456a28005ec828005ea828005aa828, 0x518a2800458a2800516a2800496a28, 0x568a2800526a28005e4a28005a4a28, 0x51ab280049ab280045ab28005eaa28, 0x49cb280045cb28005dab280055ab28, 0x526b28005e4b28005a4b280051cb28, 0x45ec28005eab2800568b28005e6b28, 0x460c280055ec280051ec280049ec28, 0x568c2800526c28005e4c28005a4c28, 0x51ed280049ed280045ed28005eac28, 0x5a4d2800520d28004a0d2800460d28, 0x45ee2800568d2800526d28005e4d28, 0x5a4e2800460e280051ee280049ee28, 0x5e4f28005a4f28005eae2800526e28, 0x5a5028005eaf2800568f2800526f28, 0x5eb02800569028005e7028005e5028, 0x5ed528005eb32800569328005ed228, 0x4d47300049473000454730002d4730, 0x4d6730004967300045673000356730, 0x45a730003da7300045873000556730, 0x59a7300055a730004da7300049a730, 0x55e7300049e7300045e7300045c730, 0x5e4730005a4730004607300059e730, 0x568730005e67300056673000526730, 0x456a30005ec730005ea730005aa730, 0x458a3000596a3000516a3000496a30, 0x5e4a30005a4a3000518a3000498a30, 0x5eaa30005aaa3000568a3000526a30, 0x55ab300051ab300049ab300045ab30, 0x51cb300049cb300045cb300059ab30, 0x5e6b3000526b30005e4b30005a4b30, 0x49ec300045ec30005aab3000568b30, 0x526c30005e4c3000460c300051ec30, 0x49ed300045ed30005aac30005e6c30, 0x4a0d3000460d300059ed300051ed30, 0x5a4d30005a0d3000520d30004e0d30, 0x5aad3000568d3000526d30005e4d30, 0x460e300059ee300049ee300045ee30, 0x5e4f30005a4f30005eae3000526e30, 0x5a5030005aaf3000568f3000526f30, 0x5ab030005e703000527030005e5030, 0x5ed530005eb33000569330005ed230, 0x556a38004d6a3800496a3800456a38, 0x566a38005a4a3800458a3800596a38, 0x4dab380049ab380045ab38005aaa38, 0x5a4b38004dcb380049cb380045cb38, 0x49ec380045ec38005aab3800566b38, 0x49ed380045ed3800566c3800460c38, 0x4e0d38004a0d3800460d38004ded38, 0x4dee380049ee380045ee38005aad38, 0x5aaf3800566e3800460e380059ee38, 0x5eb33800569338005ed23800567038, 0x4d6a4000496a4000456a40005ed538, 0x458a40005d6a4000596a4000516a40, 0x5a4a4000598a4000518a4000498a40, 0x5eca40005e6a4000526a40005e4a40, 0x59ab400051ab400049ab400045ab40, 0x4dcb400049cb400045cb40005dab40, 0x45ec40005e6b40005e4b400051cb40, 0x5dec400059ec400051ec400049ec40, 0x49ed400045ed40005e4c4000460c40, 0x4a0d4000460d400059ed400051ed40, 0x526d40005e4d4000520d40004e0d40, 0x59ee400051ee400049ee400045ee40, 0x568f40005e6f40005e4f4000460e40, 0x569340005ed240005e7040005e5040, 0x496a4800456a48005ed540005eb340, 0x458a4800596a4800556a4800516a48, 0x5a4a4800558a4800518a4800498a48, 0x5aaa4800568a4800526a48005e4a48, 0x59ab480051ab480049ab480045ab48, 0x59cb480051cb480049cb480045cb48, 0x5e6b4800526b48005e4b48005a4b48, 0x51ec480049ec480045ec4800568b48, 0x5ecc4800526c4800460c480059ec48, 0x59ed480051ed480049ed480045ed48, 0x5a0d4800520d48004a0d4800460d48, 0x568d4800526d48005e4d48005a4d48, 0x59ee480051ee480049ee480045ee48, 0x5eae48005aae4800526e4800460e48, 0x568f4800526f48005e4f48005a4f48, 0x527048005e5048005a5048005aaf48, 0x5ed248005eb048005ab048005e7048, 0x5a4b50005ed548005eb34800569348, 0x5e6b5000566b5000526b50005e4b50, 0x5ecb50005eab50005aab5000568b50, 0x566c5000526c50005e4c50005a4c50, 0x5eac50005aac5000568c50005e6c50, 0x5eb35000569350005ed250005ecc50, 0x526d58005e4d58005a4d58005ed550, 0x5a4e58005aad5800568d58005e6d58, 0x5e6e5800566e5800526e58005e4e58, 0x5ece58005eae58005aae5800568e58, 0x5ed558005eb35800569358005ed258, 0x566f6000526f60005e4f60005a4f60, 0x5eaf60005aaf6000568f60005e6f60, 0x5e706000567060005e5060005a5060, 0x5ed060005eb060005ab06000569060, 0x5ed560005eb36000569360005ed260, 0x5e6f6800526f68005e4f68005a4f68, 0x5a5068005ecf68005aaf6800568f68, 0x569068005e706800527068005e5068, 0x569368005ed268005ed068005ab068, 0x5e4f70005a4f70005ed568005eb368, 0x568f70005e6f7000566f7000526f70, 0x5a5070005ecf70005eaf70005aaf70, 0x569070005e707000567070005e5070, 0x5ed270005ed070005eb070005ab070, 0x5ed278005ed570005eb37000569370, 0x5ed280005ed578005eb37800569378, 0x9906201005ed580005eb38000569380, 0x99462010b9062010b1062010a906201, 0x99882010b9462010b1462010a946201, 0x9ca22010b9882010b1882010a988201, 0xb5222010b4e22010aca22010a4a2201, 0xbd083010b5083010b4c83010bd22201, 0xa9ca3010a1ca301099ca301091ca301, 0xa48a30109c8a3010b9ca3010b1ca301, 0xbd0a3010b50a3010b4ca3010ac8a301, 0xb4ce3010ac8e3010a48e30109c8e301, 0xa20c40109a0c4010bd0e3010b50e301, 0xb4cc4010ba0c4010b20c4010aa0c401, 0xb5104010b4d04010bd0c4010b50c401, 0xa24e50109a4e5010924e5010bd10401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb50e5010b4ce5010ac8e5010a48e501, 0xac925010a49250109c925010bd0e501, 0x92506010bd125010b5125010b4d2501, 0xb2506010aa506010a25060109a50601, 0xac906010a49060109c906010ba50601, 0x9c926010bd106010b5106010b4d0601, 0xb5126010b4d26010ac926010a492601, 0xa25070109a50701092507010bd12601, 0x9c907010ba507010b2507010aa50701, 0xb5107010b4d07010ac907010a490701, 0xac927010a49270109c927010bd10701, 0x9c928010bd127010b5127010b4d2701, 0xb5128010b4d28010ac928010a492801, 0x7a883110728831106a883110bd12801, 0x82c831107ac8311062c831108288311, 0xbb48311073483110730831106b08311, 0x7a8a3110728a31106a8a311083c8311, 0x82ca31107aca311062ca3110828a311, 0x83ca3110734a3110730a31106b0a311, 0x9bd43110bb943110ab5431109b54311, 0xab163110ac143110bbd43110abd4311, 0x6a8c4110ac1e3110ac163110abd6311, 0x62cc4110828c41107a8c4110728c411, 0x730c41106b0c411082cc41107acc411, 0xb35441107354411083cc4110734c411, 0xbbd44110b3d4411083d44110bb54411, 0xb4164110bbd6411083d64110b414411, 0xbb9a4110bb58411073584110bc16411, 0xb35451109b54511073545110b41e411, 0xb3d451109bd4511083d45110bb54511, 0xb3165110b41451109c145110bbd4511, 0xb3d651109bd6511083d65110bb16511, 0x9b585110b4165110ac165110bbd6511, 0x9b9a5110b3985110bb585110b358511, 0xbc1e5110b41e51109c1e5110b39a511, 0xbb546110ab5461109b5461107354611, 0xbbd46110abd461109bd4611083d4611, 0xbb166110ab166110bc146110ac14611, 0xac1661109c166110abd6611083d6611, 0x9b9a6110bb586110ab586110bc16611, 0x73544190bc1e6110ac1e6110ab9a611, 0xab944190a3944190ab5441909b54419, 0xa3d441909bd4419083d44190bb94419, 0x9b164190a4144190b3d44190abd4419, 0x83d64190b3164190ab164190a316419, 0xbbd64190b3d64190abd64190a3d6419, 0xa358419073584190ac164190a416419, 0xab9a41909b9a4190a3984190b358419, 0x728e51906a8e5190ac1e4190a41e419, 0x7ace519062ce5190828e51907a8e519, 0x734e5190730e51906b0e519082ce519, 0x93945190ab5451907354519083ce519, 0x93d4519083d45190ab9451909b94519, 0x9316519094145190abd451909bd4519, 0x93d6519083d65190ab1651909b16519, 0x735851909c165190941651909bd6519, 0x93985190ab5851909b5851909358519, 0x941e5190ab9a51909b9a5190939a519, 0xab5471909b547190935471907354719, 0xbb947190a394719093947190bb54719, 0xa414719094147190a3d4719083d4719, 0x94167190a3d6719083d67190a316719, 0xb358719073587190ac167190a416719, 0xa41e7190941e7190a39871909398719, 0x829062107a906210729062106a90621, 0x6b10621082d062107ad0621062d0621, 0x7354621083d06210735062107310621, 0xbb546210b3546210a35462109b54621, 0xbb946210b3946210a39462109b94621, 0xbbd46210b3d46210a3d4621083d4621, 0xb3166210bc146210b4146210a414621, 0xbbd66210b3d6621083d66210bb16621, 0x73586210bc166210b4166210a416621, 0xbb9a6210a3986210bb586210b358621, 0xab54821073548210bc1e6210a41e621, 0xb3948210a3948210bb548210b354821, 0xbbd48210b3d48210abd4821083d4821, 0x9b168210bc148210b4148210ac14821, 0x83d68210bb168210b3168210ab16821, 0xa41682109c168210b3d68210abd6821, 0x73588210bc168210b4168210ac16821, 0xbb988210a3988210b3588210ab58821, 0xa41e8210bb9a8210b39a8210ab9a821, 0x7a927290729272906a927290b41e821, 0x82d272907ad2729062d272908292729, 0x83d2729073527290731272906b12729, 0xbbd4729083d47290b35472907354729, 0xa416729083d67290b3167290b414729, 0xbb587290b358729073587290bc16729, 0xa41e7290bb9a7290b39a7290a398729, 0x9b54929073549290bc1e7290b41e729, 0x93d4929083d492909b9492909394929, 0x9c14929094149290abd492909bd4929, 0x83d69290ab1692909b1692909316929, 0x9c16929094169290abd692909bd6929, 0xab5892909b58929073589290ac16929, 0xab9a92909b9a92909b9892909398929, 0x729283106a9283109c1e9290941e929, 0x7ad2831062d28310829283107a92831, 0x73528310731283106b12831082d2831, 0x9b5483107354831093d2831083d2831, 0x9bd4831093d4831083d483109394831, 0xa41483109c148310abd48310a3d4831, 0x83d68310ab168310a4948310ac14831, 0xac168310abd683109bd6831093d6831, 0xa498831093988310935883107358831, 0x9c1e8310941e8310a39a83109b9a831, 0x73549310a49e8310ac1e8310a41e831, 0xbb94931093949310bb549310b354931, 0xbbd49310b3d4931093d4931083d4931, 0xbc149310b4149310ac1493109414931, 0x83d69310bb169310b31693109316931, 0xb4169310ac16931094169310bbd6931, 0xb35893109b58931073589310bc16931, 0xbb989310b398931093989310bb58931, 0xbc1e9310b41e9310941e9310bb9a931, 0x7a928390729283906a928390ac9e931, 0x82d283907ad2839062d283908292839, 0x83d2839073528390731283906b12839, 0x93948390bb548390b35483907354839, 0xa3d4839093d4839083d48390a394839, 0xa414839094148390bbd48390b3d4839, 0xb3168390a316839093168390ac14839, 0xbbd68390b3d68390a3d6839083d6839, 0x73588390b4168390a41683909416839, 0x93988390bb588390b3588390ab58839, 0x941e8390ab9a8390b3988390a398839, 0xbb54939073549390b41e8390a41e839, 0xbbd49390b3d4939083d49390bb94939, 0xb3d6939083d69390b3169390bc14939, 0x73589390bc169390a4169390bbd6939, 0xb3989390a3989390bb589390b358939, 0xb41e9390941e9390bb9a9390b39a939, 0xab5494109b54941073549410bc1e939, 0xabd494109bd4941083d494109b94941, 0x9bd6941083d69410ab1694109b16941, 0xac1694109c16941094169410abd6941, 0x9b9a941093989410ab5894107358941, 0x9c1e9410941e9410b39a9410ab9a941, 0x5a1820004a182000421820ac1e941, 0x5b9820004b9820006a18200062182, 0x541820004c1820006b98200063982, 0x4c2020006d182000649820005c182, 0x6520200064a020005c20200054202, 0x532820004b282000432820006d202, 0x5ba820006b282000632820005b282, 0x5c282000542820004c2820006ba82, 0x543020004c3020006528200064a82, 0x6d3020006530200064b020005c302, 0x64b820005c382000543820004c382, 0x5c10a0005410a0004c10a0006d382, 0x4328a0006d10a0006510a0006490a, 0x6328a0005b28a0005328a0004b28a, 0x63a8a0005ba8a0004ba8a0006b28a, 0x5c28a0005428a0004c28a0006ba8a, 0x5430a0004c30a0006528a00064a8a, 0x4c38a0006d30a0006530a0005c30a, 0x6538a00064b8a0005c38a0005438a, 0x521920004a192000421920006d38a, 0x4c1920006a192000621920005a192, 0x542120004c2120005c19200054192, 0x6d2120006521200064a120005c212, 0x64a1a0005c21a0005421a0004c21a, 0x5c39a0004c39a0006d21a0006521a, 0x4c32a0006d39a0006539a00064b9a, 0x6d32a0006532a0005c32a0005432a, 0x653aa00064baa0005c3aa0004c3aa, 0x240000000c000000040006d3aa, 0x64000000540000003c00000034, 0xb40000009c000000840000006c, 0xe4000000d4000000cc000000c4, 0xffc00000ff4000000f4000000ec, 0x10340000102c0000102400001014, 0x10540000104c000010440000103c, 0x107c000010740000106c0000105c, 0x1134000011240000110c00001084, 0x115c00001154000011440000113c, 0x1354000013440000132c00001164, 0x13a4000013940000137400001364, 0x13d4000013c4000013bc000013b4, 0x154c000013fc000013ec000013dc, 0x16740000165c0000157400001564, 0x17740000176c0000176400001684, 0x17940000178c000017840000177c, 0x17bc000017b4000017a40000179c, 0x17f4000017e4000017d4000017c4, 0x18340000181400001804000017fc, 0x31d000000ee0000015d0000183c, 0x1d5000004a5000003fd0000023d, 0x515]
private def sub_c_0_0 : List Nat := [0x68c3a468b00068e68f6d568e0003a33a668c6d50006536d36d40006ac6ad6d30006520086530006ab6d50086530080006536d36530006ef6d36d30006ef6d46530006ab00965200065365165236b6510000066f26f30006ef6c40056c26c36f2, 0x39866663f37037139e66f6f50006303a63a568d3a50006ae65c6f40006d66d76d70006536f40066ae6d36d300065168e68b6f46d539c39563264236a6f400065168e68b68f63139639d36a6436f400065163163236a68f00068e68b68c00068b, 0x6f66d365168c68e6f46f56d539c63236a65464236c63039a3726686f700068c68e6516d36d66d76d96f46f56d539c63236a65464236b63039a6416f63a037366e6f60006686486d96d76f60006516d66d368c68e68d68f6313a539d36a36b643, 0x6a00006ed6f123b23b00065322869f0006ed6ef22822800065320269e0006ed69d20220200069b6ec6a069d0006ed69c69b69f69b0006ed69c69b69e69b0006ed69b69d69c0006ea69a69b69c69b0006ea69a69b69b0006ea69a69a0000066d4, 0x3d20cd3d00006f018d7010006a069f6fe6ff6fa6fc5527000006533326ff0006ee6ef3323320006536fd6fe0006ee6f13456fd0006536fb6fc0006ec6f12d26fb0006536f96fa0006ec6ef2c56f90006531736f800069a6ed17317300065323b, 0x3d53f93dc12b10c3d770700070541070600031031242040e41f2677050001930413cd3d50003d40410410006eb3d03d43d50cc3d40006f01d27040003ef40d7027030006f01a670200041a4087013d12643cf3d20003d003e3d10006eb3d03d1, 0x7100003c93c517a70f0003d40cd70e0006eb3d370d0006f017470c0003d006670b0002ad2b04103124087077087027093c73f53d770a06a3c97070003d406a06a00012d10b40b70a0003c73cf0ee7090003d00827080004103127064214313f5, 0x7070003d00810810007077062063ff70700026b2b02ad71040841031220970770470c3f53d97067117060003d01277110006f01a61270823c712700070b2037103d93c610671000070c3d970410670b70d70e70f3cd17a3fe2d83e815e15d3d8, 0x18d03e3c771500071241e4237130813f370d3c61900407097140006f03ee40c1a57120007077123123f441e7137070006f01a57130007033f52677014207120003ec2ae3117033f52677047017023f44214313d57073ce0813fa4292093553f9, 0x19371b0006f03c73cb17571a0003d27033123114207183cf7041903f371900071704070d7180003d00cc71700070731006a7143127032af2673cd42041b7150ea3da3e81ea10c3c92092081773fa3c43547164077070003d40837160006f03d0, 0x41f71e0003d412771a15c15f71e3e771f12e43041e0832d942642503f1270003d441f4312d808342671f0006f07120ee3ef40d1a671e0003d03f63d971212712671c41e1270003c93c517b71d00041f40d26b71c00071a3cb3f617b7023fe41f, 0x3ee0174160170006f02ad2643ee40c41f1d212e3c77210003d46f01270cd72071a3c73cb1d23ce72117b3cd3c50ec7200003e14040ec1ac3cd7210003d40cd15f12e3c540c43041e0ee0832633ef4134141ac2ae4167200006f071e3c77151a6, 0x3f71e0006f03c73cb1d271d3ce0ec10c3cd40b12c1ac40d71c1ee3fa18d0003d46f00cd12771e01715c3c73cb7151d241f3ce0e671d0ec3cd4161ac0170006f03d46ee69a1270cd72040d41f43172171518d2d608341415f0ee3f541e2af3c5, 0x71e3cf3f50ee1793ce17a7203fa4001ab03f1913ff41d2060170006f018c1923e77200006f03d40cd15f3c53c915c1d23ce0ee40d4131a61ac12e71e1ec2ae1eb3fa4062690833e741426371e0003d440b4162062093fa40526308312a41c3e5, 0x2633e771e1937214257220003d403f7210003d06eb3d941b3e512a71a0cc0843d371e0003d46f00cd0173c63ca1d23c73cf3f570f15e0ed3cd17a18d3f912d1aa4310170006f01d23f51911924253e82d818d0003d40cd01718d15c15f3c93c5, 0x7021ac72215f71a3cb40417b72200071c1ac7021d470e3c971d3cb0ee15c12e7227233eb72441672526372171e72200040b4162082634013e71937250002691ec1e941d4052087164067240003d406872300071c1ac7021d40174133eb2ae416, 0x1d40ea3c43d612712700070e7227277251d471b15f15c3e719341f70241a70b3f31277231270007253cd3c572615f10c70b3c742241a2d970241f7270006f015f0ec3c73ee1d27260003d003d72500070e3ce3c67097223cd3c50ec72200071c, 0x3fa41e20b3cb10a10e3e812700071706970d72a0003d21272af2674103ed26470742072871770d7230693f57290003c77270ea3e57280003c73cf0e77270007011934227070007072d67192af26726b4207123103113f57043ce71706b3cd71b, 0x3ed2ae41972b70e7163c53f70e92073e53e83cb15c72b00072a70d0813fa41e42920b0163cb3c410a72b0006f069a6ee0160160007013d13cf7290007291277013d13cf1270003d27297031274222d92d842072a3cf1933ed2ae3ec72370d081, 0x3d272831131072c3cd1d371b0ea3e53da15c2063d618d71b0006f01d23f53c915e18d3f912d1aa43118d0003c771b71b00070e70d08106b71241e26b72c00072b2672af4103ed7287077280001273d27037297194222d92d842072a3cf702193, 0x3d17152640ea4103da3e872c1ea70915f3cd7123c91d32091792063c43fa41b35471640712700072b2672af1273d242071b71770d70e7233cd42119104042271b0003113103d17080404214311917161aa3f73f920604000072b2674202af127, 0x10c0400003dd3fa1267280002ad2b041040e31131040826b71b70e3cd1d304001708172841e0400002b03cd2ad4103113104087170813fa1ee2093cb3c90ee18d15e3d672800070d3cc0811d341e3cd06b71b0003d212772b2af26771b7012d6, 0x41771b00012772926440e3d20407127153d12d670172c3123103f57060ed3c53c91d32093f03fa7137060003107123123cd71b1d30173f00813fa20970f18d10c7060002ad2b041040826b40e3103110403f57047013f44217063d57283dd3e7, 0x407063d242272d26a42a40b3ed04172b3c972e0004222d92d826a42940b35572d0001273d22d671572904026470641026a0ed41d3dc1ed72b3c570e08570d0814174183561eb4077060003d408508500071b71317a3fa72b0003ce3f00811a8, 0x3cc3f91a720972f3f53ec7041d43d73cd0eb73000020810b3e372f0001270404173d271270672e2d94223e73dc72c3127112093c572f71670d3cc7171d31d47273f570572e00043140620872f0003d21270407123fa72e72c2093c972e000127, 0x10c72c2d92d83e842010972c0003d212704071231272c72e41770673073231010b40e4203eb7181903c77270ed15e3e63cd7211a83c83f917772c0007063d24214317087027113c73f515e7313e573200026772118e3cc73100010c312716355, 0x7073ed06908141e3fa20b3cb10e10a3e804000070d3ce3c670e0ec3c50690001273d20400697130813ce04000012704070641772e72c42272d2d92d826a42a42041040b3ed3d53561291a83e53cc72772306943106900072e3d2127040712706, 0x4194061eb72d00071972c10715e3e77190003cb71a3fe3fc24b72c0003e53da3d61071783cb7190001271d43d210a3d53d670600010715f3e73d50003cb71a17b3fe3d20006f01d21d43f31270003d27060407037194222d92d842072a3cf704, 0x7033d500070d70e0693cd06900004071770b71241e2d62d926b7033cf70270672d3113f319072c7193d572c00041e2d941d26b3ed72d0ec3c53dc0851ec4194061eb72d00041e26b3cf2d92d60407191903f33d610a3cb71a2073fe1ec405355, 0x72e2d926b7307121063d93e73e520310c15d41d3d81291aa4173f74184061e873200015f15c3c572073000041e3fa1062033d972e00004072c3ce3c60693d572d3d170871c41e3fa1062033d972c0003d006772d0000407097011933d20ee3d5, 0xeb73473310c10641d3e51297100003fc3fe24b24a3e47340006f07122b03ef40d1a673200004072d70371770d7183d172c7323ca73317a3fe2d926a41e42971071619142a7100006f03c63ca17473300071770d70e04072d7037183d172c704, 0x2d815e3e87360007360ed3fe3cd17a7360003e771110773570b71241e71c73600070d3ca70e70f73500004072e15f15c2d93e773400072c7047103cf71241e26b73200004071772d3d171870d70370e7103c53cd2af2b026a7320ed417716418, 0x2d618d26772141442a71671000004072c7047103cf3c773270b30f70d70e7362d673715f15e18d3e872326772140942a71618d0003ca70f0ed3cd18d17a18d00071370f3fa73700004073270b70d70e72c7047103c73cf7343ca7337367352d9, 0x42671935640d71900018d04070d7107293f673373471a72d71840d42608471000018d0407103f673372e7342d926b71a42840c7181064263e73e512971000070d70e7012d63d17153fa71072c70915f3ce70f7100003c67353e815e72c000264, 0x18d71071770b40c41e2d62d926b3f64283cf71a7047347191903d63f315e10a3e73dc40d69b1ac3566a53c51e608540540624a18d00069b6a169b0006f06a46a10006f069b6a369b00069d6ec69b6a269b00069d6ec69b6a169b0003cf704428, 0x3c56a200018d08104070b7177293f671a6a112e15f15c40d3e72d92d84233e510a6a100071718d0817293f671a04070b6a14267192d94233e810a12a40d6a100071718d0817293f671a3cf70404070b2d81904283d63f335710a40d6a1000040, 0x2ad6a569b3e72d84263e54233551a80ea10a4313cc7237100006a318d0813f66a104070b4282d926a3dd41670c2ad3ee6a400071718d0813f671a6a104070b0ee15f15c3ee3e770c2d92d826a3ff4236a240b3102064243c90416a30001ab086, 0x26700018d0866a104070b3ee2b03cd6a37150ee2642d60813e83d62671a84142670006a118d08104070b7173f671a6a36a40867100ed15e3cd1ab3ee3d626b2ad1a83e84142676a300018d6a40863577170813f671a6a104070b6a23c53ee26b, 0x41d3113102064243f57313da3ff12a70f43170e1a73cc2670002b02af4116a20006a37156a118d0862676a21ab0ed3cd26700018d0863576a16a32647152d608104070b3ee2b00ee3cd3dd1ee26715e0ea3c94143551a84073f33cc1797233f4, 0x7334163f626426400018d71326770d70e7353c970f12e7302d64162643f64281e72d84263ff71624a4072d600026770d2af26a1ed4282644147164154071eb2d600018d04070b0816a16a37012d67152642674162af2b026a6a20ed4143ee3dc, 0x3ef42819326a00072926706904072d30f3cf19370626a0000407042643cf3ef72d26400018d71370426770d70e0402647153c73f642872d71873370c2d926a4263ff41640b0847161e771f40772324a4233c910c26400018d7132672d615f0ed, 0x24b3e440741b1282640002d62672643c618d3ce26a2b02ad4161260ee71526b70d7147233f44246a16a20003e70411913c56a10002672643ce3c626a0ee71518d2b02ad4161260693d57183e540b26b10c1097142d600026726406972926a703, 0x2d919320326a7147232d60001ab3573f44311aa26a0001932d918d26435726770d3ff24a24b4004071917163f541b72319300026770d70e18d0402643ce3c606926a26b2b02ad0ee40b4167153541263d53d97183e52d63c96a22033ff24a206, 0x2d819304000026718d26470d70e2d63f673312c3c51ab3ce26a7231273f37091a871842626a00018d26426770d70e73312c3c51ab3c93570403f426a1aa17920440726a00026426770d70e18d0407133ce3c606912c1263d53c93e73d972d718, 0x72d72a42c42335572142b1930003cf3c70ed18d0006f018c18c00041f3fb20b10600018d26770d70e2640407157291061ab3c53cd0ed0400000403d17012673ce3c670910600026426770d70e18d0402d63f673312c3c93c526a30f2031063e7, 0x72541e3fa10626a00004035741f3fb1937170810863c53cd18d2643f67253dd10626740226a1293e819300004040235512942b3c872126a0007042071783f32670006f017526400004035741f70d0693ca73373570e7047131063cd3f618c18d, 0x403fb41f7043c670b1063123dd4053ed7251782074223eb2663d10000407043c671719326a35612d2d671a3de70b2d840242c1783d615d1093ea3ed7210e93cc26a0004264297252d80003d035712d41e71a03d3f62d60000403fb2643f6, 0x20a24c3ed4061ed1eb4193d100004026a70241f3fb3d13d51293f741b20726a0007043d63da1783d500004026a7023fb7041933d135512942b3d67211783c83d10000407023fb26441f7043c63d171241e26742f72540531124c3ed3fe2693d1, 0x3c53e43ed4072d80413dc0184061ec41741826501800024a40501801800001840c4301ec06a3ed01800070b06b4083ed1e60184180180006ed69c0180180003f640340272524a42a3dc04140700006b06a4303e40000403c541f3fb42b0413dc, 0x3d13e43563ed2af2b041743100004026a19370d0693ca73373570e3cd18d4073ef43110620b12d3de40700040c41e1ec26918c3fe4310000402af2b040c4171060844070001937043c626a3c50853d170235601826a00001842742a725018000, 0x3de7044074180eb2ae3ea3f04171781293c83da72140700004071718d7043de35512b4173ea0e92af2ae3f126a2d83f741b70320740700072118e3c426a00026a4077171930853c53cd18d19300026a1937173cf43118d3cd3ed3e41930003c5, 0x10641872d2683fa42218c01800004018d4172af2ae3ef41872a12b41b3ea72108600019371740770e0850863e43ed6a23d14313563cf01870201800004015f0ec18d3de4187042ae3f04171781293c86a20000407171933c53cd12c15f0ec18d, 0x17a70d0867173cf0ea4093cc41710a1d37093f53d71084070003c93dc0413e40003da3c87213d100001835635712d1ac4050863c72497084021930000403de08600004019301870d06970e7043c53cd12c15f0ec18d40c10c08608435541f42b, 0x42972a3cf6a470618c3d63ce0ee6a40003e54267117060004292d87257113e56a400041b6a272a3c63ce3ef0ee6a300004042941b18c72a42641f7086a20007232073ef0171ea7084174142ad4310000181ac3573561933d13f74053e472124c, 0x12d3e41773c43cc0ea4310000181ac3573567214294317172d87253c77116a37106a14310007117023c715e26a3e57100007117023e571e72310a3f56a300035672141b7234070181ac35743108612d3e41776a30176a410a4310003c472141b, 0x3cc4091a872e00071824b71471f7253da3fc10a20442073100070d70e7213c971971f24c7293ca73072e00070d70e3c63ce15f70971d72900024b24c3ff71f0000863c771d7190000403fb71800004041f7140000181ac40743170d7173cf3c7, 0x3dc42b2d77390007187142077311ea3c43d672112c7364064191e87380003c43da71620741b73600004010673400001815f15e3d12077311ea3cf7041d43d67320000184093eb1a873100071871401872e3e424b17b3cf3c77317213c810a0ea, 0x7323c771a1d47383c41294023f70812d74053d273472541e3d20000181d470471871420726773430f73812941b42c7077380003127041ac7073fb26420b17b73973a7212d770d3fe7250813fa70700042b1aa12b3d73ea15f73a0003fb71d085, 0x3d200043171473972a0183d272141b1a873b3f37347173c671871f3fa3e412c73c0000181ab10673b00004008471641f42b72d72a72142018c41e3fa1061060003d272143171871472e7323c77383d13f712973900043171871401870d71772e, 0x70d7257397117123e76a12690412d740b3c571e1923103f473b00070d7174283f60412d771a3c542612a3c83c41777390007187143f941d20a4310000184317143d272173971772a72d73141b4203551a873b3ce3f331273c2634102af2ae419, 0x8641d12a10a06a2064133f726573d00070d71773b73d1d43c47043ee12741e35471d08673e12e12a1913dd41d1ec2064164021e673e00070471d1d43f40863c412e1083d773e00041e3543c73cf12e73c3dd3ee17a73d0002b02ad41673c000, 0x4041f72d72a41a42e42c18c31271642342b72173e0000401066a272173e70841f72a42f40931226641d6a200004073e3fa70c40440224b24a40173e00018c42826626941773e00073b41e35470d71773d7041d41273ee3cc3c473c73e17b041, 0x71a3f603d0006f03d07263de15e0ed3ef1d23ee6a203d26942803d0003d44243e803f6a20003d071a3cb3f640424c03d3dd3de00004001870d06970e7043c53cd18d6a271373e08473f3ef2af0ed4143de1e71ed40406900072d72a42c73f000, 0x6a22692d600006971701842c41b30f26672641d3de10d2d600006971770e3c518d70401810942c40941b70b2663ee72603d41d3f972f1ec10900004070e3c506971701872342503d72170b42642e72510c1093e810900003d2d640d41f0ed715, 0x10971606971770e3c518d7040182d63f370b31242e2d600031172341d41c40a2682d600006971770e3c518d7040181092d640931172342e41d30f3ee7262693de6a215e10900010906971770e3c518d7040180e92d631172342e41d30f3ee726, 0x697250181094280422d60003c53cd03d3cc3c40e910900006971701870e3c518d10971603d1a97182644044031ed1eb41903d00010971670e3c50697172d640a72303d42d70b03d00006971718d7040183f33eb70b0e942e3d610c40a000, 0x6a42d0697170184127097043f33114132ad2af4166a200006901870b06b42e42d0000697172d640a3c53cd18d2af0e97047033d631272640a0002d606972571701870e0423c43f94030863c720a70271440a00015e0ea3e770371120a718403, 0x71510970e42d06a3c44240414283f924c7180860ea12a3cf7043ee3f31ec2063114163f741301d01d00069c6ec01d01d00006971708141e06b7343c53cd70218d7150000690183fa3dd08110942d06a4240413f96a22653ff4232066a2000109, 0x6a201841d0817037027184197360e93c50423fa41e73472f00001841d3ed2666a200001d3ed01841d0697173cc70e03d3c508118d7047023f02693fa41e73440a00006971701d3cc3eb70e3113c53cd10971418d70201d00006971701840a6a2, 0x4283f93ee42f72520a1ec0863dd12e2d600001d0690187147182641784043f624c20a7253ff6a210900001801d41d3ed40a6a272f1092d603d42d0413c441e4234241083ea3e910a12e71401d0000403ea3ea00006971701d3ed40a2af3cf2ae, 0x2d641301d0697173cf1091a90183f742641b2d81e91782057253f908640112e0413e83c50e910900004040140100001d0697172af3cf1091a92d63f742641b2d817872508610a12e3e82d600001d0697172af3cf1091a97040186a2266311312, 0x70e42d06a2d64283f97252d84233112067143c83f71a912a3c710900001810940b3cd06a42d01d0697254240142653ec2d80006f069a6ec0140140000420414242d60000182af2ae03d2d64131096a226606a3f93c51e90e93c81090002af2ae, 0x810183f941d40a4307153cd70e2d87257174053c81a74033f43c77047150002ae1e93ec4051a771500043024b24a20671840142f7111a771e3ec26526500010906906b3123cd7032af40a0000690817153fa2d800001d06971701810940b3cd, 0x7187342641783fa3fc7250e90000e906910908171241e0422693cd0e900006910908101841d3f92d840a71226506a3c53cd0e91e97243c80e900010901841d40a7120692d87253f908101d2657151ec24c3cd08670e4033c826500001d069109, 0x12e26500004106b41d1e900070d71773b41e35473d01d0e93c504141d1092064094111a973c3cf10900041e35470d7173c81093c771a1a940210900041e35412e12a3dd41440270c1e63ee10900001d0697171090810e940a3ed6a22af3cf702, 0x3dc04110900070d10970b1e92657113547022d83124031090002093fa7253e76a12d73f571e3104030003c540b41d2d82682691921913f12d80003c540b41d42e2681917027373f23f12b02d800070d7171091e971970b73942e7252093fa3dd, 0x7276a526a00010970d7170411e941d06a2654037254287117023c715e26a3e51e900070d7171091e904141d06a2653f941e0143544284030004030863c724b24c17b3ff01d01401400015f15e26a3e84030003f47043c73f510d2650001093c9, 0x1440a26510b6a13dd3d770417a18d3cd01400015f7260863c73cd17b6a100020910c3dd40a0001e910970d71726a2d73f94287023c718d15e3cd3c83c417740300070d71726a7117023e53c715e26a00070d7173f642671a12a3c43e51a969b, 0x7233cf1274030003e74287111e90003d22d772143101410900070d7171091e94037250142d72653de40471a15e15f3e80140003547024293c712a15f3e83de00071726570b40a40b42e18d70226500071741e6a13543de3e815e26500041d3f9, 0x3123111276a100040301470e3c51923c63ce40a70270870940a00040301470e3c51923ce2693c672173c4162630e640a4263e571912a40a00041a71772d70d40d72108442640a00001470e3c57217177257191e91911926a341a70b3ee3f473c, 0x3c971d20a3cf40b1ed71500001472140340a0696a170419218c3c74287106a36a20000693c63ce6a10ec40b6a100071708470842618c3c63ce0ec26341640a00001472170e3c93c540340a41d1e918c6a108441b3f72064030003ce3c6722709, 0x7153d53c77047223c63ce70d6a10ec40b10c3114233d500071871472272571f7247267220007177187143dd3fa3ff08120740442371a10e72600071873424941e4040817240003c771a3fc26720770b42072200015f15e10d3d540b18d3d5000, 0x72600041e3fa2097360003d241d3f971f2060863d13f712a72f0003d201410972240342840a7107260007217027103c76a37100003d272518c70d0696a23c63ce70e7147184313d519126972a40b31220a3f41273e410b15f3d8722000718714, 0x41b42373901408471673b31273d4163547407363e473b0007083de7400002b03cf7031a94153eb2ae73d0003d240b41d2b02683cf41570273b0003d271471873431271f3dd40b3e40ec7390001093d241d3f972672f71f73642308620912e3dd, 0x3de12e41e73670b2d82d800001470e7212653c51917177193c93dd3e870f12a3d741b3f71082063ec40b2683de0007172653de40471a15f15e3e826500073b3d201472331173d73c4164132683f91ec2063ff4130003547407363e473d0003d2, 0x3c941371f08672c12e4130003c93fa73670f40b3ce1ec4130003d27144310413d571772a72d70d3ce41b4081067131060003d273b3de71443172a0413d53de00073b3d201472341340b41d2d82680693ec1913de00001472170e7172653c9719, 0x3f126800070e3cd03d72f00070418d3c73cd15e1923e54287113de0003d23de10601470e73d72372f2d80693ce73b19170472a3f51060003d23de10601470e41b42308473b2d870b41d40873d73d00041372c3ce3c770473b00015f72c72c000, 0x41a19171a70b3ee26826910600015f3f470a3d72680007263d201470e1091062d841372c74008671f40471a2641e70843ef73f1060003d21067222687144310413d572a72d4201060001067223d201440370e40a3de71072f428416191269268, 0x3d235472272518c3c63ce72673900070270870972600010642a7220001061093d200004042b1090003d21091067144310413d571772a72d4207224237397343123ce3fa42e7131060001093d201470e7261067224036a240a7103de72f3f6, 0x70e3c93c517924a3da74440b20874542512e3123e23f470f74600020841c42571631231142f7450000404254250001791eb3ec72320841d18f2663eb7440001063f874300010641c74200073b3d272273d12e7410001063e973d0001063ea73b, 0x71170218d40b10d42510b3e93e618c7253c674b00074815f74974a40b41610d4253ef70a2080e73e93e640472573374a0000ed18d3ef08473f74a00070e7047023d61d43cd03d74900015e15d3ea74800010670e7160843f871912a746747000, 0x3c670e72374d0ee26315f72612e41441b4153c942f1e874f10e1ac3ef74100010606970d74474e40b40274573312e74f0003547027083cf74540b2af2b01eb41741871674e0003d235674374774c74d00010674a74c00074a70874b74a00015f, 0x72575500008470873f4024252647233ef4091e72af4167540006ea69c00c00c0004087521eb41635640542f40220375300010624b24a4017520003d27417507517117410001064277510001063e675000074173b7423d274372518c70d0693ce, 0x18c70d3c63ce70e7232634157533c900c7584161e873100c00010619375708640174a7580001937577022644024041a917b01d7570007483c81937543c715f7563e224c75700015f74b40475573375600015f18d40b41610d72742510b3e93e6, 0x10875c00004271742941e06b70b40b42e2667024173cf2b075b00070d71735440475971a12e12a3dd3c470c1a93ee3cf73c75a00006b70b42e7590003d200c35773974174372526370d41541670e1eb0eb3c97530007397417423d2743722725, 0x3563571ac75f3c93dc08504242a76000070d7173cf3c775e40124a1793c84050ea17a40941710a7094253d710875f00024b24c40575e00010675c75d00004271775b35440471a12e3dd3e970c7592d63ee06a1e673c40b4143cf0e92661273e8, 0x1b01b00076070d70b75b70242e41a2097253fa75b00076070d7173c775b3c575f12a3c83c417775b00070d7173cf3c706b40b41d1ed75b40112a24a3c875b0003573c970e75a70d7627630003c93dc70e75d76176200010676076100070d018, 0x76400024c1ec40140b20876500035473c3cf71a26412e4013dd2081ec40b76400076070d71775b41e40c72501b7117023e73c70423c575f12a3c83c417775b00072571741a73c4283f63cf0422692643c540b40112701b31142501b0006ed69d, 0x75300035776375220876676540b72f3ff74476700010676576500010676476600075b35476070d71773c3cf76470b75941a42e71d7252090863dd12e76400070d71776075b35473c3cf70401b4247647654003dd24a12e3c84023ea1081a93f3, 0x71443173431240b42e0813fc3fa3fc00001d0697170423fc3c518d7021787183fc0000697250810e97170422693c541718d7027182643fc2d71097163c815e15d3ea3fc0003d200c35773974174274375376710b40b0eb0ec4153dd7651e6404, 0x3c701875572f3c506a75941d3ee40c04212e3dd76a70c40476b00010641176a0003ee4243dd3e924c17a4010e924a4113c81084110001067557550000e901d0690187043ee70b3fc7021a942e40931231076876900010642576800006970b018, 0x35774376e76375220817941d40b1eb3f170417a3f23ff2af18f76f76e0003cc3eb72376f0003d235774174276c10b42e40b0eb41576e4047523c875876e00076d3dd12e0861e72642043ef76e00070c2033ee76d00010674876c000069717769, 0x3d60820006f03d03d91a60823c73cf0ee2ad2b073370a3e77710820007710427710003d03cd3c918f1922083f34100667710003d273971177000075372276e0003d273935475300000c75173900073900c75376e72518c3ce00c0003d274276b, 0x3e73d971a15e3e510d3cb42203f2043c43fb26b1903cf7710006eb3d03d43d93d373315f71a0674203cb03f40d0003d43f83e608215d2050683c83cb0003d06f03e63d942741c3f808242b26b2d940d3e715d10b4220672043cf3cb1d219015f, 0x3e73f906671c7710cc0673d342003f3cb1a60003d46eb3d06f035735612d41b42f3cb03f3d30cc0663c741a1a60660000822d742b0003d971c40d3e72d942b3fb2d720442040d0003d071c3d940d0cc71a77115e2d93e542b2d740d0003d471c, 0x31008226904240b3cd3561ac3cf17412d3f73e53c91770ea3cc18e0003d40682d73e618f1083c41740003e741d12d0820003d46eb3d06f03d940d71e08242b03f3e71a63d30660cc41d71a10b20815e15f3e33c417418e3d70660003d06eb3d4, 0x3c73547113cb1e93e30423c940d42b74b00010674e42b00010675b40d0000693ce7203e300010674b3cb00076e00c7707420661a60003d46eb3d03d90660683d30cc71a18e71c77110a2690423e53cd1740660003d46eb3d03d90683d30cc71a, 0x10642477600071612870d3c83c47173c717877500077477570b7740001a67397127750007731a677076e3e37740007717723d212d7730007727733c77720007393d27027730003d273970877200076e00c7393d27431a674b771000702708, 0x41e26708140277a00069b3db10971871410715c7786a97272643fd72540073424c41e2670814024043557790006a56a73fd6aa6a90006a76a96a700072973570410d12b18d40b7780007043ee70d0691277233117427763f41aa40b41d269777, 0x71d15d12b0ec3df40b2673127790003db10971840073424924c42441e3e110b12b40b4047120817130ec3c66a900069b3db10971871477977571a3c770477a70d0693c63ce70e0e671d6a912b0ec30f40b1273110e60003fd718714725400734, 0x3fb2491ea3e226b0006eb3d071c3d33c43c80cc18e3cf2ad26b3fb2041ea40e1900006f01751903fb18e0003d46eb3d03d906818e3d371c0cc71a10a3e53c43c82073fb26b1903cf0680006a93db10971871471a3c73fd7047253c63ce70d70e, 0x3d919015e3e72692d92d73fb3e61751284090ea0e83cf3f20cc3d30cd3c93c520a1aa40b0cc0003d43d071c0680663d91900830cd03f4093e626b1d23cf0cc73315f10e3e73c518f1923f31900006f069d6ea1d218e3f33d600f1d200026b0ee, 0x811900001060cc0cd0003db1097187140e66a977906872977806972015f0cc0007187147253d920426441a4213cf0810681e740c7054104221ed18d0423c906800071c0683d90cc3e542015e2043e73fb2d90680006f03d06eb3d471c068066, 0x26b4310423d526b00010610971871471f1a57483da3e820715f41b3ea77526b0007187143f741b2071d20007187143c93dc70e08570d7170427243dd3fa08140420471a17510e1a50006f071a1753cf1e70ee4083ee40c1a517500075275e402, 0x3e66eb00010971643140b2662694094247233e600043171471771a40408140573472440c42f26931140b3d30001061097483c871671801826b7041ab3cf4051ee73440c2d900004073a26b0001061091d226b3551d20001061091d271670d717, 0x4097041e81ea3f273a0007170cd76c6eb71c72400043171471820741b4090e91e81ea26618f40b3c43122673f37053cf73e71c00012742f3f27131d33f37050001d23d271871471776c2d93c871640208140575e7343d340c10d6eb6eb000106, 0x73573040073500010606970d70875473f40142574420840b77a0002b02af41771670d40c70b77800071871430f72d2043d910773b3c77757777247770007170cd3d27181901a56eb72473e72400010673a73e0007147182071090183551aa26b, 0x10640177b0003cf3ef71773f70d71677a00077840b74769b0e76a574f0001e906a3103c93c571e75273618f7357203f370b74700070d70e3c906973571471843171520a18f72a40b3eb26673500010670d70e3c974777a71974f40172924c, 0x40b3cf2b076300035476704201b3c901b00010601b01b00073370b76d3ee76b3dd19274f00074770a10b15f41d73377c70b7470001e974f74740b77c30f70b2033ef3fa7042693ce74700041e40c26977c00006a7473c971120877a77b264747, 0x74f73c77a26477b01b70a74901b00071776c7557047493ee77d26974900070d71776376c3cb3c83c47551781a977b77d77d00010677c77d00015f7487043d61761d43d70e94092054253ec10d0eb40b77c00070d7177667633c941e75906b702]
private def sub_c_0_1 : List Nat := [0x70274901801d0e972f1a940931110a40b41d3c82692057767490001ac7497490007041271d410a3d63c442615f74900010674642600001b08671a77526471770842677a70d06942818f74776f1ea01b00010675474700074735412e42873370b, 0x7682040861070833e708210d01b00076820408610772d7493cf30f77677e3543cb71277872640b73331104271e42f0833c518f12a3c40830003d443042f0830830003cf73c40c3ee12e1927337550423c577e00070430f3ee72d71a20471877b, 0x10675f75f0003550180821a512b71e74f73e7780001063db74f0007140832d91ab72a40542f73471e00010626b0830001060853c912d12b3ea08200001b73b75071115c10742873373d76871770b04277e74f26940b3cd31012701b00001b, 0x41a3f677778378400001b0187781ac78278300075201b35535775f40578176d7820007523550850181aa1ac35775875e40508677b1ec70f77e77f7807177083c677a0ee7810007093cf3c62ad70b41078000042f3f472377f00010674577e, 0x6ea6ee01001000035577878b78c0007520183f63d971171471817b24c75e78978a78b0000181ab78a00040569b7887170817274026a57890003ca3ce12670973f78800010642178700077000c3d97860007747837850007847777117833d9783, 0x43171871471772404271671579179200071878f71612879070d3c87917521a578f00071871471776c6eb10d3c440b17818d79100073b7757900001d271872470d78d72375e4091a578e78f00010b12b41d40b26678e0007130103c678d000, 0x7980007177141d277772a78740978e1a57357527970000181aa79600079478541a75075371126471879500073b75015c69b7336a57177277530001a67534181a60007867937940007837877843d978c71143178f73b15c73d7920693c6192793, 0x71871579c00079801b12e41a75e42b77b79c00079879971715f79a01b3cb41a79b00071826479a2497333dd71779b79a00010606879b00069b15c6a573372771779a00070d73370e71615f3c97527353f779900008673b71a77579701b70841a, 0x79e00079479679b79c79f1281a73c47a000079e71679f0007713d235679e00079879979c3f91a575d3c979c00079879c79a01b41a35475e40d77b42b79c00079879971779c79d12e40d79c00071471877710e17579d00079879971770e79c714, 0x3e779c79f40d3c90423fa77d70c3f17a50007182647537777877987a37a40001d271871479a15f00f1a51757527177357a30006ea69d00f00f00079e77879675275e4057187a170c7813f17a200008671870d3c876c12a40d7627a100079e355, 0x3c77113cb7a93e13df7527aa00076c12a7a97a90007a94044027527a90007113543e140d42b75e77b7a90000180853573c90837a80000817133ce7a70001a67a67a600079478541a7a27a47117a57a60007501a67a079478541a70871a79b799, 0x73540b7257ad2087767ae0001067ac7ad00070b41a42e7252093124004252087ac00074770e71770873f73c7683ef72370441b3c615f3c97357527ab0000867ab70873f74773c7523ef40426474700070e71a7197aa7584047527ab000702708, 0x7167187147342494043df71278d41e42f26931140b7ab00010670d75810971671415f10d3ca7337344023e671274c00070e7477ab74c3cb3543c942b75e77b7470007ab74770e73c3cf7ae4043c926474c77b74c00072f75217b7583f777b744, 0x76c71c74c6eb7257ae2490813fa7b00002643cf18d1e74167ae00010670d75871474806943118f74c3ea7ae3ca7af40b10c10b3113f303f19274c0003d442342403f03f0002660ec3eb3f072a7043c77af00010610971824c7ab7ae0004313c8, 0x20a3e74101747b24091740001ed2ae3f27b200041a7957a07a67b07a73f22ad7b100008170d79f3547183d20697137a726417b7937a87477b000070e7477141d24317b071773f72a06940918f26640b31242f3f37137470001d27187140cd715, 0x3357b50006ee3396d20006ee3213210006ef6c36c30006ef6c26c20006ab6d20090090006ef6d16d10006ef6d06d00007857877b400078541a1a67837b30007b17a61743547830007936a569b7507837877147181d27a42640181aa77835512b, 0x1dc7ba0006ea69c6f10e07b900069a6ed6f116e7b800069a6ee6ef19a19a0006ea6ee6ef1181180006c26c36c46d06d10092c72ca2ba5e97b70006ec2ba2ba0006ec2ca2ca0006ec2c72c70006c26c36c46d06d10093216d27b561b7b60006ee, 0x7c10006ea69c0db7c00006081187bd4f77bf7bd0006ea69d6f10ff7bf0005d77bd7be7bd0006ed69d1f87be0006087bd1187bd0004f74c65537b87b97bc7bd0007ba7bb1695057bc00069a6ed6ef1691690006ed69d6ef1f77bb0006ed69c6ef, 0x6ea69d6ef0f80f800069c6ec2527c700069a6ec17f17f0006ec6ef2c37c600069c6ec6ef2567c500069a6ec6ef1837c400060811819a7bd7c07c15d77bf7c24c75537ba7bb7c35047bd00069a6ed16a7c30006ed69d6f11fd7c20006ea69d0fa, 0x1c000069a1bd1bd0007ca7cb5387cc00069a6f11c47cb00069a6f11c97ca0006c26c36c46d06d10097c11441481365d77c25532317c82164d77c90006ed2162160006ed22e7c80006ed2312310006ea1361360006ea1481480006ea144144000, 0x6d06d10097b67b76fb7c95e97b60006ec6f12bd7c90006ec6f12ce7b70007b67b76c26c36c46d06d10097bd7c47c56f97c65e917f7c75010f87c97cc7cd4b77b952028f29359c7b600069c29329300069c28f28f0001bd1c05387cd00069a1c0, 0x6ea69c6ef0d97d20006d06d100915313a4f27d10006ea6f113a13a0006ea6f115315300069c6ec6f125d7d000069a6ec6f11877cf0006ea69d1001000006ed69d1fe7ce00069d2fb2fb00069d6ef2f47cd00069d6f13053050006c26c36c4, 0x91481364f21360006f92ca5f07d70006c26c36c42fb7cd7ce1003056d06d10097cf7d07b76fb7bc7d17d32167c07d558c7d60006ea6ee1197d50006d06d10097d455b21b2164dc2160006ed6f121b21b00023b2314dc7d40007d211858b7d3, 0x7dd7de7da0006ed69c1d97de0006ef69a5035011ba7dd00069a6ee1967dc0006ea6ef1421420006ea6ee1251250006ea69c0e57db0001367d16d06d10094c94f22287d47d87d97d21185877da0006ea69c0d37d90006ea6ee1137d80006d06d1, 0x6ea69d0f30f30006ed69d1f31f30006c26c36c47b63057cd2fb7da7c917f7c72ba5f07c47c55017b60006c26c36c47b62fb7cd7ce1003056d06d10097d67d77da7c62c75f07da0006d06d10097d11367da7db1251425d42167d87dc7ba4c4, 0x7bb7e34f74c61501532317c84d77e00006ea6f11501500006f97c67e17e30007d75f07e17c67e20006ee6ab3353395d87e10007ce7cd5745f07df7c47c55bc50428f7e00006ed69c1e57df00069a6ee19b7da00069d6f12ee2ee00069d2e92e9, 0x69c6f129d29d0006ed69c6f11e07e700069c6ec2587e600069a6ec1847e30005d77e27e30f87bb4c37e20007e47db7df4c57e500069c6ec2627e40007b62ee2e90f31f36c26c36c46d06d10097c97c72ba5d73216d27b57d57da7e07e20f8, 0x1f36d06d10097e07e52ee2e96c26c36c47e22c72ca7e37e67e158c7b97e729d1c47e80f87e97c44b71441361360000f87bb4c77e900058c1c950462119a7e80006ef6ec6ea6f169c6ed1dc0d925625d0e01e04c71c90006f169a1c41c95071c4, 0x7ce7cd7d64c47c62c75f01360007e07b62ee2e96c26c36c46d06d10091367cf7d07b76fb7bc7e158c7c07e27ea2160f87d31360006c26c36c44dc2167eb2160006ed6f12387eb0006d06d10096fb7b71507d17ea0006ed69c1dd7e20007b60f3, 0x7c62c77ed7ee58d1f32e92ee7df5f05747e97eb7ef0006d06d10096fd7b67d661b7ee0002c77c63057cd2fb5f07ed00069c6ec25e7ec0006ea6ee6f111e7e00006ee6f13417d60006ee6f13257b60006c26c36c47b61f30f32e92ee7e0136100, 0x6037df22823b2317c72ba4c855e7f07c07c55a12e900029d7d65bc7f00007ef6c26c36c41367d67b66d06d10096fd7e07ee5d81f32e92ee6f97e47d758d7e91e123b5742e90006ed69c1e11e10006c26c36c41367d67b66d06d10096fd7e07ec, 0x96fb7b76fd7b67d66037f20006ea69d10510500069d6f13097f100069d6ef2f97ef00069d2ff2e90006c26c36c46d06d10091366fd7b67d62e97b76fb7c96031360006c26c36c41367d67b66d06d10096fd7e07ef2e93057ce7cd2fb7d7554, 0x69c6ef28a7f50006fd7f57f40007d67f47f20006d06d10091362021057f17ef2e96c26c36c47cf7d07b76fb7c97ea7bc7f27d37f47f56035547d87c84f22161442160003326d26217f50007f37b56217f40006ee6ef32e7f30007c96d06d1, 0x7ef7f17f76c26c36c427e29d5bc2ba00069c6f127e27e0006d06d10091362e97ef7f17f72166c26c36c47c52875f05bc2ba0d31d90006ec6ef6ea69c6ed1dc0d92560d31d94c30d300069c6ef2872870007f57f62935a17f700069c6f12a07f6, 0x55220c0006531251d90006ed20c1360006d06d10096c26c36c41362e97ef7f12167f27f41d97b63212790090005d77e37e67e82790006d06d10091362e97ef7f17f76c26c36c41d92ba5a128f2795bc1d900069c2792790006d06d10091362e9, 0x54e1f71f70006531057f80006d07cd6d10001007ce3057c77de27e7d920c4c47c621669f7bc5745502ba7f33216d00006533213210006ef6f16ec2c52d25d632100069a6ee6f119f2ba00054e4c31182160001d96fe6ff4c44d77b77c669f6a0, 0x6537df8010006d17d97de7c77fd7ff8000007fe6ff1f76fa7c65e97ff0005d461b6fa7f31f77fe0007f869e4c56fa6fc1f72167fb7f37fc5747fd0006ed6ef2247fc0006fe6ff7f97fa5d67fb0006537f17fa0006537ef7f90006ef69d6ed5d2, 0x8040001e17ce58880b0008021a07d67f35025d63218097b780a0001007ce4c980900058950380780800065380680700069a6ee1a48060006537f58050008037cd5025881a080400069a6ee1a01a000050158719a80300080169e6f8503802000, 0x69a6ec1881880006ed6ec69c6ea6ab1e50e526225e0e14c90e50006537db8100006537f680f0006537e480e00069a6f11b41b400069a6ed16580d00080480328780c0008028047c58058087f97fa7f880a5bc80b5886ff6fe7fb1003217b74c9, 0x5875056ff7f329d5bc8120007c52871f76ff7f35bc8110001007ce30580e80580f8108010e580918825e4d70f37d97d88035871b419a5052620008108057de1f380d5027cd1005018031e57d84b025e0006531ba1e500069a6ef1ba1ba000, 0x80f8056fe6ff7f97fa58b8140008007cd80c80d8118130003051b417f81127e7d90d37bc5052167c481100017f1b42621007ce3058110f320c8124c45bc7c67b77f37d65d68110000e11e17ec4c48120006ea69c0e10e100081158781219a811, 0x6ec17d17d0006537ca81a0006531538190002ba81781800020f1ef1d57b87cf8161183184c75847bf8170006ed6f16ec69a16e1875528160006ed69c1d51d50006ed69d1ef1ef0006ed6ef20f20f0006ee6ef31831800069e80e814550815000, 0x81e0006532e981d00019a6ff3185057cb81c6fa2b65fe81c0006ec6ef2b62b60003186ff81881c56b81c0007b81187cf69f4c781969e81a31881854c17d81b4a681c0006531737df0ef0cf50081b0006ea69c0cf0cf0006ea69d0ef0ef00069a, 0x8130008007ff80d8048088210e582200016f1e150282100069a6ed16f16f0008007f980c80d81581f7c52875d28207f381500080458880d7cd81182000069e7fa7f95876ff7f35bc80b0e129d7ec57481c80d00481e28f81f0007f97fa81d5a1, 0x7618260003186516d76d631531a8248250006d98246db8240006576dc8240007fa7f98007dc7b628781550119a82300028729d58b8150007c47c550181300080081381517f82280c8087f98000001e10e58220007c717f804815000813815822, 0x31b31665831600079478541a3d270871a77124976e7707433cb74b42b3e77263c973304277200071877b42b40d42b0007717527727710007433d274200c75135471172240506674b35677200077377170e3c97710007717723d282677100012d, 0x43855e03a2176ae63e5812b23143225fb5810006ae5815810003d003a03a0003d00270270006f877380755482700065318b77300069a6ec18b18b00069c6ef27031b0003186518257393163143190007393d235400c77231865131931d6323a5, 0x460003d40730730006ff7423d274300c7397861a63547087027723c782612d70e3c91eb2084103165b156b31b1d66513160007fa7f97853002cb5f08280007ba7c56ff58178541a7948283143186515810005b156b31b20d6518280000272bb, 0x3a2cb24f4354485d05fb0460ae82c3ec11b1bf43982d00074f73b82a82b72518c70d0693c670e17915f3c982c00076873b73d77610e82b00010682a82a0003ea42582918c4243e910e82a0004253ea3f43d710e8290003d40ae0ae0003d4046, 0x7c97d87b600968c68e4cf1366516d36d682d0703233154385b182e20d82f7935fb2bb82f00020d2b279382f00065c82803a59d7941d682e0003d40700700006d76d67f84cf8276ff5547c519a1188246d907331a65c6675b127282859d1d6793, 0x31b6516d36d66d759d66782424f0a00ae2725d05fb83274f82c1f083200019a1180f011b3ec4391bf8320003d40a00a00006ff7947958305b156b31b6516d31d659d8310003181106516d68300008277dc7c78026ff5545027f919a5017c57f8, 0x6511610006f016116100016019456b83000069a6ee19419400069a6ed16016000000968c7c97f97dc7c719a5017c58026ff55482821b8275027ba7f87fa7b668e82f8312cb03a5f055e45a44807083283074f82c1fa82f0008316ff68e5b156b, 0x31682f8306516d36d66d783331531a8243160008028306516d76d68275545027f95017c57f87fa5b156b82e16145a4487930702cb17e6678245f05d05fb0a00ae27283111b4391bf3ec51d30283300074f82c1f08310006f017e17e000160161, 0x7787867712498360007027083543c740579f12a3c88350002bb2b25fb8340007431a61d782f0006ab1501534d75810007f37c78238007dc5021888218278026ff5547f919a5017ba7c51187f87c97d87b600968c68e6d421b4c71505816f4828, 0x7a671835483b00031b6516d682f6d77c57f82721d782477b07032344482e83478583983a00083941a8390006d682f7941d62491743548358368387528390003f97877947957a67722498377983fa3c979904283800010b0eb40b83700079e75e, 0x7170817253c74023dd10e20417517500075224c83f8400003fa40572579f70d83f00031b6516d682f08671883d58e1d683e4047a97523c840279f83d00079e77840275283e00031b6517ba71183c59d1d62714d483d00083432283c00041a839, 0x8441e740820471435712e4167902af41484500071808612e84400072518c3ce8430003ce0818418420003ce3ee70b7178417a875942e4043c971a76c10c7553d67691d48410007527ad01808535535771e71817571d84100071824b24c405714, 0x77a3c818e17b84900070e06901d3c53cd71775818d18e6eb18e0007867937a784284376a84800084670477a78a40475240271684770d76a7ad76a00040475240284484771412e7908470004041ed20a40b84700070477a70c3fa3dd845846000, 0x24f4f75fb4d411a2710006d682f58e1d683e40442e75224c84020a40284a71479012a58e00084878679384a72570d3ca79f74777883e7521263df84a0008487867933dd84484908171372870d3df79f7527477a884a00078683e40473c75271f, 0x6d76d98343233160007f98007dc7c719a5017f38236ff0093195b131b6516d76d66d37c51188027c97d87b668c68e6d450282118855431658156b82f83a2717858286f46d983432327100031b6517ba7c583b83d58e83c6f459d2cb1d6271, 0x1066a984c00010640084b00018c7258433c626383c40883d00084372572606970d83a83c00079f7187143d217474777879617b20a70972d72a4104097b283a0007f87fa7f96d47853166f48283004c95f01881854b054081a58e0006f0185185, 0x7348500007967aa40b84c7343fc1793fa3dd1a57a70ec84f00076800c72518c84370d0693c626370e7167267477180831aa77871d3f420a70930f41072a7b240e84e00077641226341200077b74f84b24924c7784047aa73484c77678f84d000, 0x58e41283983b77b1d72710007c531b6517ce1006d682f58e7f84d77fa7f96d43166f483d84d20e2725f02cb1854c954018881a4b041200031b6516d682f6d76678242fd27276840f3ec1d679641231242e84e85127200084f850851000711728, 0x3c626379f83a74777878158e0006f01c11c10006d678583983b77b1d74120007c97c78007dc7b67f97fa8135d619a2715018052710007c78237f98007dc8027c97d87b600968c68e6ff19a7f35017c53195b131b6516d36d62717ce10056b82f, 0x77878185600071770b41e3ee84470926485600073373d72585500085335485400041e3fa73420370b85270d85300083b7aa7787818520007123fa7347117027083c73cf7aa3550824177520ea3df83b00071471820483900018c72584306970d, 0xfc84285976885a20483900071808677d79f74785a00073983e3577147182048590003fa41e20330f70b83e4047688577653ce8580004047ad17a06985700073b00c85585684372506970d79983a77878185600040884685606970d3ce79983a, 0x6a20877885d3c985e00010675685d00041e3fa7347027083cf2af2b076f83b85b4171a73f185c00070c8463fa7a785b0007cd3055406d61007ce83920e6672fd76877630f8390006d46f44126d682f5814d74b71494d81d6839854856846858, 0x6516d61d77cd3055406d46f441282f1007ce7d283d27220e5814d74b71494d81d640840f85f0fc7a735408173d06970d83a86000085340f85e85f00085c41e3fa7347027083c785e41074f06a20970a3c985e0003fa41e7347087023c785c410, 0x6970d3c683a8640007bf7c24c78630006537cc7cc0007d07b97e74c78620002718007dc7c78027c97d87b600968c68e6d48057d228750359c81a8077ce7cd3055d67f33195b156b31b6516d36d682f4123166f41c158e84d83986086100031b, 0x11b8670006fe6ff80580f5c28680008007dc2717c78615017cd7cc8210f87bb8628027c97b600968c68e52029425950359c7738660e17ec7f34c95de6088198314b711b86700065380618b5d87ec58d86600040886486500085f7a7354081713, 0x6ee31331300069d6ef2e086a0007c98007b600968c68e6d41d56516d66d741282f1d758e86524f8676f46d93163158690008007dc7c78615017cd8210f82718027c900968c68e8671c118550353880e8102941881a04c95de5d81508318684f7, 0x3135865d126c18b50386c00069c26c26c0006537ef7bb5897d97c72165d46f986d0006537ef86a86b7db1252b624e2b15863183131f786c0006ec2b12b10006537db1251f380d1367de58950331317318b58654d24e86b00069c6ec24e24e000, 0x29459c87400082180250353880e1885578730006d76d93163153160006ff7f331956b8720008007dc7c77cd82127180286c0cf8704cf59c0e18710001d586f8700000cf24e86e86f00080e8108014c286e0006537ef86a86b7db12586c86d7dc, 0xf886268c68e32319c3226675204b711a11b75087459d8642918760006f019c19c0008007dc7c78615018716516d67844088748750008007dc2717c78615017cd7cc8210f87bb8628027c97b600968c68e6d424f3166f48737731c15575207ec, 0x4d844244345f0b87267147181a51eb20a41014c0006517127a785b10e3ce7030520df5c768f6320b814c36a6420b80003d00210210003d00300300008758007d87dc7c78028615017cd8217b67c97bb00987255221b5818716516d66d32717cc, 0x69c0190190008657b17b10007c90098007dc7c78028615017cd8218698727b68766080f87bb8625c28757d855221b5818716516d66d32717cc68c68e6d487431618503059d8646f44b70e17ec2910dd2cb4d766773b73d55714907015f02117e, 0xb40003d00b30b300079470c3ce7bb5520f886243e44508d0524f95c723c8770003d008d08d00079465168c8747127a785b3fa3ce7347177023cf2742996328740007946516d60192ad2733fa3dd7036547b03547092757a472a7318740006ed, 0x7c97bb00987255221b5818716516d60f88628765c214c7877947957b10d08741747113547087023fa41e70c87787820906a10b3c914c0003cf2b078087800079470c24968e7950dd1df78768c3ce8770b368d29a0b440e7a12058770003d40b4, 0x6d668f6322cd36a63065436b2cd00065168c2742996328760007a771283d17471174b87779e77840575287400083d78765168e25c68d68f63129a3a527327740e41031025c0000f87bb4c67b10008698758007d87dc7c78028615017cd8217b6, 0x21b5818712717cc0f886268c87514c83d78325c5205c219c14c00083d7956516d60f868c68e1df0dd0d07b14b725c7128748767033124222cd3a51c32763cf40b70879e77887725c00071471875e78a7a73ee41a30f8770006f01c31c3000651, 0x5c219c25c0008007dc2717c78615017cd7cc8210f87bb8628027b600968c86987187214c7423d200c7391a63547087027723c73cf12d76170e3c91eb2084108765205c219c14c0008007d87dc7c78028615017cd8217b67c97bb009869872552, 0x79f3d27477977507970007cd0097423d274100c73977076e1a63547087027723c73cf12d7613e770e3c91eb2084108696ff7f33198726161ef1f06516d68690000f87bb8627b600968c68e5527c225c1df0dd2997b12cd86a313584869000520, 0x3c53c917908670c12a77f20387942c87a70887900071808612a40942c0ea7023cf87a00072310a7688790006516d62112136548750007027b07343fa8740001ef6516d61f077685076871770870d7187341f23fa6327a73a5797214778871000, 0x6161ef6516d36d61f078758e3167766f487187487559d8225038668750001ef6516d61f077676868c68e3c73cf10e2ad3dd7a773420b1f183b65463187536b39c8797a16305b787b3402945ac8750007083cb42687b00024977b7187a175870e, 0x7bb86225c8641df87c0dd82c73d87d73b15c15f1613e13e02084103e00000dd3e01eb3e00007c24fe1fd8316516d687d00069c6f16ed6ef69d1e01fd4fe58b2e01fd0000f87b14b718587c0002717c97c78007dc7b600968c68e6d46ff7f3319, 0x7bb8627b68755527c23e07877941614fe1fd1f06516d63e00008007d87dc7c78028615017cd8217b67c97bb0f886214c2717cc86987555221b58100968c25c68e6d43e02596084f732211b11a6f487d29416116059c6d30e14d83e000058e0f8, 0x63262f2e73e000055287587c0007c278458e68e4fe1fd6516d61f076877631242e79e77842c2146303a53a463262f2e78750007c98007b600968c68e6d41606516d631617e6f48678670008007c97dc7c78022718615017cd8217cc14c8690f8, 0x17e6676f487333729486687d0005c260825987c0007b686a3135848670008007c97dc7c78022718615017cd8217cc14c8690f87bb8627b600968e3e078440858e86787c6ff7f33196161ef6516d61f076877631242e79e77842c2146303a53a4, 0x3a53a463262f2e72e70007c21fd4fe6516d66d72e282487d0006d400968e68c8007b67c96516d63166f48617dc7c75010f87bb8628027cd82187287c2717cc87d17e5208731c187300000968e8003232717c97c77dc7b668c6d46516d36d6316, 0x8672717cc86968c68e78440887c3238734fe87d2e32e30006516d678458e4080f87bb86268c68e76882c77631242e79e08579683e12b42c73f3ec71910e3dd79a0193574172e736b65462f36a2e329a6325205c26d518511b4f82e300068e630, 0xe17ec29173b73d4d755766715c15f02117e0704d84554424430b87267147181a520a1eb4100b80000f832319c33a6674b733711b56b82c19587d2e70006f01951950008007dc7c78615010f87bb86214c7b67c90098027cd8213e08725527c2, 0x7e07e0002e780e8225f85021882e700050359c7737ec5f82e700000968c8007b68617dc7c75010f87bb8622717cd7cc8028213e08722e325c14c7c95527c28676516d66d37d821b58186968e6d458e3166f42e760887c1852cb86459d4b70dd, 0x7cc8210f87bb8628027c97d87b600968c68e14c8693e08725527c221b5818676d32e325c0b87957830dd4b72e71c150353880e8222941881a017459d5d84f80b800007e06f19780770870234f32a4694f80006f01971970003d006f06f0003d0, 0x6161f23e01f065541f0001603e03e00007bf7b91d51ef4fe3e000077440485826414c77a73c2e300073978484284376a14c00077478558e8538547b07a708171303e3c67090670003d003e03e00003e06741f03e0008007dc2717c78615017cd, 0x2cb7c287387d0002b17c98694c75527e08730006538548690003323185d185400068e33f11c68d84200006777478558e85814c85985a73c77a2642e375240279024c3dd15c7bb0f886a6516d63162e14d42e10007cd7bb5527e96ff7f3319872, 0x12e71417b06970b7040f87bb86200968c84287d65187e6d50de39c6325202e536a1b01c153287d0006f01b01b000006777478558e85814c85985a73c77a2642e375240279024c84a68d68f14e87e0007bb0f87c97b600968c86a2b13135fb5cf, 0x6d606777478558e85885914c85a73c77a2642e375240224c84a12882c7903dd15f71d06a40b12e71417b06970b70468c6d539c6322e536a1b065453236b1c163052029c87f00006777478558e85814c85985a73c77a2642e375240279024c3dd, 0x84a79012e12871482c41f21b2e187d2b13135cf0b80007857747bb0f87c97b600968c68e6d46516d63166f487d88087d00077406778558e85814c85973c77a85a2e38627d87b600968c6516d687f68f3a51c32144b787258155221b880000651, 0x55225c21b0dd5814b71c150353880e8222941881a017459d5544f841f0007c97b686a2b13135cf2e10007c98007dc7c78615010f87bb8632717cd7cc8218027d87b600968c68e0b877478558e06785885914c85a73c2e377a75224c2644023dd, 0x4121610f02e26328246d539d23532368d6435ac29a3703980dd76f6667b120d36f5814a01c118653f1d24208352070b80008007dc7c72718615017cd0b874384d58e7850097c90f87bb8632e16d32e741a78374f7cc8218628027d87b668c68e, 0xdd87d0005f86ae8610008191504c941f0002b65575de1ef2120002718007dc7c78027c97d87b600968c68e8615010f87bb7cd8628217cc8630b877b74f74384d58e78578741a7947832492642e16516d36d66d72e741f6ff7f3319872616212, 0x7dc7c70b88137cd7857c66d42716fa86141a0098028212126d37d868c58187d1a08275545031d933a82286829459d88059d00007e06f4448800008007dc7c70b88137cd7857c66d42716fa8617957cc0f87c500968c68e5385021c129d5204b7, 0x6fa7c68137cd82141f78541a59d1a678359d00059d21b8007dc7c70b88137cd7857c66d42716fa86179541a7cc8217bb0f88027b600968c68e87d1a08275545036ff33a8688810dd4b759d00079478541a16b19c57a8810006f016b16b000800, 0x7c72710b81e51b85035387cd2620b800069a6ef1b81b80002718007dc7c78027c97b600968c68e6d40b86fa7c68137cd8212126516d36d659d00c3166f46f56d539c63236a65464236b63039a6686413723733a066e0b80008007dc7c78020b8, 0x36a65464236b63039a37266826d36e86586485885914c5cd73c29c77a5a17042fe53e5cd00031820f56b8830001d98105b18820007cd2621007ce8007dc7d81e51691b85034b027159d87d00065314259d0007c77de4c44c37c62710008007dc, 0x58e84d1d75cd68f6316f53a526d2148658647782e340485a7552115cd00077808679977b71888478410c8438467550003ce3ee70b71708275942e4043c971a76c10c7553d67691d410c0007a73fa72574b8840006516d66d368c68e6d539c632, 0x3327b76fb5548840006537dd7dd00087d7cd2623051007ce0b88007dc7d87b60096d47de27e0d38124c420c7d358b5051882717f331981a4b069f88288356b6516d36d66d741282f58e84d2101d78245cd6f426d5ca8645cd0006516d682f412, 0x7c00074f74121832357a8880008880fc2fd4f34f30001064f34f30005ee14b75082c8880001065ee5ee0006ae6f463e6d76d988688700088674373921832257a88600032357a21721879384d58e8860006fc7b75548850006538848840007f3, 0x6f41c18398604f30000b87cd8007dc2625cd7dd7d28137d87ba4c321b50377380781a80287d3051007ce7b600968c68e6d48194c78847b78851a08871c14b75401494f388814b0fc74207032343757a07c2185644f30001065645640003d407c, 0x87d87d0001697bb7ba7de1f350187d0001187d35d67d05cd0007cd2623057ce0b88007dc7d87b600968c68e6d487d5cd8028137dd5037d27ba28781a8077734c321b4f380980a7b75d64c73198725b13e06516d36d66d741282f58e84d20e6d9, 0x8394f28276fc3214b04c77fb19a3198727cb5015b13e06516d36d74126d96f48282cb2725f027200086269e3057cd7ce68c68e6d41887b751a5d64c77fb81a1e53198725055b13e06516d36d66d741282f6d958e6f484d1c183986083900080d, 0x7dc7d87b60097ce7cd1003052624f37f869e4d77de81382380a5cd2728395d67fb3198725b11366516d641282f20e58e84d2720006fc7b78098390003054f37f88007d869e7ce1004d77de7dc7cd81382380a21b87d2620b87b600968c68e6d4, 0x6d36d641282f26e58e07044403a6f426d5ca86480a0007d97de8608890006537e58600000098003197f319a6ff69e7f92720b87dc7d88238215018728057ba5b14c331b6516d641282f20e58e84d80a00069e7f87f96fa8134c57de4f3000800, 0x21b6516d34c76d66d741215082f6d96f482e8282cb83344883282d2100000093197f37d87de8898124c35b17fc8838726516d66d741282f82458e21084d2100000098003197f36ff69e7f80b87d86d480a7de8898124c34c55b17fc883872651, 0x80a8228128667de50380a0007f36ff2720b88007dc58d80e8895e950218880a0002720b86fa7c65e94480002720b88007dc7d87b600968c68e6d47f97fa7f869e4f35cd7fb5d680a19a7f33192108238215015028728057ba1885b14c355431b, 0x83300019c16b4dc20f5674ca10f8320006ea6ee10f10f00069c6f169d6ea0e00ff58b82e0005d68637c287d54b86081224e59282d0004c355221b8230002720b88007dc0096ff7f33196161ef8721e182158d8893190002720b88007dc7d87f3, 0x6d60210464214210003d00450450001d97f858d88d00086a82e0ef78541a79583388a78788b1a678388c0000dd0fc58a88b00078578741a83319c11a75011b8721a688a00087268e7c07c15048720000dd0fc50487200079478541a8324a0, 0x15c15f89385884584240440275289100000c58e89342e84573606a3c989300084584477a26484500000c58e84d83e3e142e2088930006ae63e89200017d6d788f6d98906f407e03a7397848910004574350cf89000010688e88f00004542188e, 0x17b26475206901d84940270b1281a77764f14b120822c33740b5355675c227c1fa62227c0001064f14f10004b74f71858940006ea6ee11f11f00000c58e6d46f62b681268c68e86658d88d4c58918922cb6084f733a33b11b4b573b82c73d796, 0x58e84d8911a011f89427c06725c62256787c1df86527c00032233662262200032333766762200000c82e58b7c24c727c40887c33711b82c62227c00000c58e73b73d4b115c15f79689362200000c58e84d16958b7c285885914c73c85a77a2e3]
private def sub_c_0_2 : List Nat := [0x3132103194482720b87d87b68237bb20f82d27c27c0002106d40096f63198007dc7b686a27c8135d68637ba16950127c0006d40096f60ef86a8003132103197dc2727cc0b87d87b668c68e7de88927e0d358b82e7c24c017d2b64c716988c00c, 0x16019417d54d8950006ab7e418b7f130550789100078541a25c27b1a67837830000f859d13f5cd7c255287d7fc4d73190002104488007d87b60096d46f631927c0f859d13f5cd7c255287d7fc4d727c0006ea6ef13f13f0008006d40096f6, 0x4d788d20c7dc7ba16950127e7c227c7cc00968c68e31320f89582d88c00c58e07032384d4375675c287c1df86586485885914c41673c85a77a2e370417b26475206989671770b07d7146eb43153a7152860394b282d0000e901d7021a9414896, 0x58e32387c5c227b86486585814c07082e89487d8128607fc4d74c488d18882d6d343707c87f87e69114b0de73d82d00068c06785885914c73c77a87f68f87e1c34b787f0000b88007d87b621044831982387d8127bb5d67fc4c4188891860272, 0x87c27b86586485885914c85a82d2e311f24c71f88d3dd4c50de2cb68d6b22cc27c0006ae6b06906b16b20006b26b16b36b10006ae6b26b20006b469069000000968e68c8007b67dc2722107cc27c7d80b84483198237ba1697bb50127e78300c, 0x27c67467537d44800067067167237e27c0006f01be1be0003d00610610008007b621044880a27c69f6a055221000027c2104488007dc2727cc0b87d87b600968c68e6d43198237bb7ba16987d82e50186081227e78300c58e8943236085c2, 0x20820977667400000968e68c7b621b8878148277de69e7f87fa7f97dc06130006745a6215400701be6706f64dc31313631b16b55758567156c88f67267000069e0614416720000ef10f5856710004480096521257dc7d868e19d33b11b4b5670, 0x7870fc6b300058e84d1fa5ea82c1475ea0001065ea5ea00000968e68c7b67bc21b88758b4b74dc88116b58e84d21816c6f631331b67433a6215ac1fa1df3ec67500058e84d83e67442e4043fa3dd20884476820a67400000c58e84d83e42e404, 0x8814b75400fc0b800000968e68c7b65e97fa7bc7d869e7f84c521b8877f958b8148277dc7de5024f24f35cd6706756b37844086745ea57a32333b11b4f55ea0001064f54f500058e84d1de16b2185065ea5ea00033a07e62157a45a0705ea795, 0x6964f35ea0003bd3be6994f30006d620d20e78679384d58e2720000091361f30060b82100006d400968e68c8007b67d87dc0b82722107cf7d06fc7ea7b75e97f97fa7f869e4f37bc5cd4c54f27de21b0e111f8215028858841b85ea74274100c, 0x37368a68939637468687e00044827c37d69537e6626656755ea67067b62e38238567c39768a6963793a96b380a62c37382d00068262d36980a00044866335d6b30006d66346960006636756950006654f33bf6976750006986993bc670000695, 0x3766d76786e16896da6e03a66dd67e67c39287f00068a62e37635c62b87f00062a5ea67027c44837d37469566537e3a866282d39863387f63535d35e63c3793a967967736482d00044827c37d69537e6626655ea67037387e6883a987f000372, 0x6f16ba6ba0005ea67027c44862a82d6646733bc3a737e66566337588737037168a69662e37635a63b36d89763567a39a39a00062e67b36989700062a27c37544887f63339935a35c63563d3763ac67767936488700037587f36f69635a62b633, 0x82d8876bc69566537e3bc3963a86738986ad8976ad00027c6ac37467a6ad00027c36e66066439c6ab6ac6ae6ad6ac0006bc36e37462d8980005ea36f37d00982d6646bc3953a737562d67a89788700082d6bb82d0006f16bb6bb0006ba82d000, 0x65318b1737b989a7bf89b1537e015089c86632e7b54c97b77c62c77bd3350006ef6f16ee6ed23822434132e33522e57a32e0007cd2fb54089c0006532e97ef54089b0006537f529352089a0006531c089900000739a6ad8980005ea00927c448, 0x6fd1258a28a48a400065316f1888a34c92288a40006531a018816f4c95d87e123b23133257a8a30006536d26fd6f96fb2ca7bd8a200030589c8a100029d89f8a000028728f52089f00014413f4b789e0006537f689a89d0006537f189b341000, 0x6ff80580f8a75c28a80006532938a70006536d28a60001e581a8998a48a400033589e8a400034189d89e8a08a118b89e0006538a47d61a032e7b550717318b8a54c97b77c62c77bd18b0006531c07ca1ba1421531484b78a500065386658d507, 0x30950454058b2581870e04c80d90006ee69a6f169d6ec6ef69c6ea57a19b1196ab3395522ce2d218725d5d82f92ff30950658b2580d94c60d90007f97fa81d7f47f40006537f47f40008a66fe6ff69f6a08a957a8aa0006532318a90008a66fe, 0x2380008078a88a22247f47ec1887b77ed50722e0008a46ff6fe1d98aa7f40d94c91000e11fe50722400014413f1507cb1b81bd4b71fe0006ed6ee6ef69d6ec69a6f169c6ea6ab32e1fe22423822e57a33911919b0d92c32c51832565d82f92ff, 0x44827c7937841da6a569b75017435470871a2d279979b1e979c71612840d3c83c93390423fa8ab00024977b44827c22021e6733390000181aa35677882675275e78140577b70c1db3f12d20008a422e5112382ce0007cb1b81bd8a134158d, 0x8af5548b018852d8b10007cd3052fb5a18b00007f97fa81d7f78af0006537f77f70008a42ce50028728f81e8ae0004485747e77d080f6d429d2ce5bc51168e68c1885546fa8ac00c58e84d20e2186d655e8922cb8ad0004487b38ab1db7438ac, 0x8b586a0ef80e80550589581a7cb4a68b20001507bf7b97e03187f35b15842871e17ec86a81c8b50001d50cf24e8b38b400054b4c07e08b30008b27f38b20001184c77fc8838b200057444827c2728986511d516020f1ef8a48ad8ae80e8058a7, 0x7f97fa19f8b600088580e80f8225541887c64ff8b27cd30519f8b50004fe2ba18758b19f00069c6ef6ed6ec6f16ee69a1dc25616e18719f5521870007f33188b27b87e77c27eb83056b1ef1d54fe8b200031819a8b28197e07b97bf1508b4584, 0x8b58b67b97e729d8ad5b15bc8273181887c64ff7e955e3058b768c8ad00000c58e84d1db1e581a1c15402bb5d21f52ea76877659a3ec3121da8516748b70008858b61888b78b60007ec7c64ff8b27cd30519f8b70008b58855548276fa5008b2, 0x7877b38ac1973268b18b71c17435005111f57f91b85018b80003153276398b70004a00dd0fc4fd8b10005742108b18ad0070048ac1ef1601d58b58b65bc29d8ad00000c58e84d57444827c20e2726511ef20f1601d58986d48858928b168e218, 0x10f7e77b91c920f8856d427c4488ad8862722ba8928b800c58e3153278b784d3262188b95541887c64ff51155e3051e51c12c88ba7e95402fd76877652b31279642e30f52b0006d66478ba0006fa2cb55e8b90006d48922ba27c44878541a795, 0x7f81885546fa03a2cb8b94445d51fa11582c8bc0006d46d689200c58e84d29d7e71e51c18271887c64ff86210030559d5404d711582c2fd1fa8ba55e2c88bc00081a7cb5118bb0007f97cd58d8b80001d51601ef8b58b629d2ce68c68e5b1318, 0x1ef20f1601d58b58b61c97b97e729d5b12ce10f31868e68c52b8b88bb8bc78541a7947957877b31973223148b188b89216b1c14dc51159d13f1b84d70f50d650152b0006d429d5b100c3156d689258e84d2ce68e32307068c7e78858bc500511, 0x7957874121973141618ae1f02dd7431158bd5b188280580f8a78af4d78b01fe5388be0008a428729d8a028f8bc81e5388bd00028729d28f8b08bc0001b87cb8a01bd8a00008bc29d8228ae8ae0005b158580580f8a78b08bc0006d427c4488ad, 0x8c28058c20008b08c28c20005818858c181e80e8105d84d77c62c713f1444f78c20008b058d7f97fa81d5a18c10004486d631527c5b18bf1d71993ec8c00008a46d65b12381d751a40f26d8bf00052b0048a427c4486512726d68ad78541a794, 0x6d60048858ad8311155818c20e17ec8c34d76fa8c459d8c54f72720006531488c50006532ca8c400029d1e128728f55469e5d87cd3052fb5a18c300052b6516d68be00c58e84d1f076877630f4488ad83111527c2720048c080f8c28c20008a7, 0x5834c67c10080006d631431573952b0004488ad88552b6510046d68be00c3152728c28c66167f97fa7d78c75547c62720008857d75f05542c78c70008857cd3057ed7d75548c60006537d77d70002fb81d6168c20008be00c27c44852b651272, 0x18455116a0008620082ba8168c90008620087b87cf2ba4c78c68c80007b97bf5848c60000088be5087e67c07e28c24c61330080006ea6ef1331330004a07b97bf4fe8c20007da7e37c35518be0004fe0087f11183323185862935087da7e37c3, 0xfa1f84ca0fa0007e07b982e7ba8ca1878be5088cb0007ba7d27c57e67c07e24c68ca0008c98be0f81dc8c22ba8162700007c17c07d558a1841dc0006ef6ec69c6ed2561dc27018716a1c95082581dd55118400069c6ef6ed6ec69a1dc25616a, 0x1332708cc0002707ba7bb16920f1dc8cb8cc8cd4ca7c27b85052700007c37e27be5048cd0006f16ec6ea69c6ed1e00e025d0fa1f82580db1dd4c88cc0001f858a1f80006ea6ee69a69d6ed11919b4ca5041f81f800069c6f16ea69d6ed1e00e0, 0x20f1d53138cf7f97fa5847d05cf2b65cd8628d000058680e8605d12b18cf0008ad44827c2720050078981ef20f1601d552b8cc8ce6fa2b65d12720007fa7f98cc7c47c58ce7cf7d05058ce00081d7fa7c42b65cf5d92ba7e33418ce0008c8118, 0x1f30f37e58d10000098d00060b82ee6d46f66516d668e7b65cf8d141282f24f58e32384d8d21d776877640f30f82f0002ee2eb2dd6128d200058480f29d5b18d10000066d46f66516d631552b3d27396f46f531d6d56326f50002107d87b61ef, 0x2726f88018125b18ad1d710040f4c426d18851a8d30006f869e50758d1a08ad0008ad2720097b67d821068e68c8d06510066d66d48850b86f66f582f2dd7687426f72db78758e31684d7768d18123125b11d740f3ec1d6674851272000009652, 0x8d500013f1b84b08d50000f37d95898d300000927269e7d88d00066f50b88d382f6167b71008d482f0007c91f34c48d40008d06516d70096f76d90060b86d66f57dc7d87b668c68e2102dd2db7427873238d37c98348d300074278758e84d6d6, 0x77a1643a500080178541a4121958d78d800069e6f85008d70006f869e8011601d55008d600027269e80182f8d32100096a069f6f85866161d56510066f74120b87cd1003056d18115bc28729d7ec8128d42b25d15cf6fa2ba7e04c750559d8d5, 0x58e84d3a55001d762f86526d1d624f5bc6748122bb5d92eb7687763ec3128518d900000c58e84d6516d668e06785885914c73c85a77a2e326475221440263031e3a462f62f00000c58e84d6516d619516167483e4048582148483a573c85a632, 0x68f3dd1fb0fe0006a069f6f82ba7e05057c41b84c74b059d8db0003d406d06d00021654f7c68da0006fc7b77c96038d900027269e80182f8d32100098d58d60060b82ee8d96fc7b77c96038d50006d468c68e6f869e8016516f76f66d68d800c, 0x55e2336910ae1f15f07cd7e96277e01f219c11b4328dc0006a069f5525d71187bf4c71f20001ef1f13fa3dd8441f21fc6321f10001ef1f11fb6311f10001ef00668e6a069e5d84ed7cd8198db4e511b5535d70fe0861f21fc6328dc0000fe10e, 0x74278758e84d7763128d98da7c717f0272b22bb5bc45a0e128729d7ec4438dc5fe6fa03a55e1f15f07cd7e96278197e04b01f27cb1b819c5201df8653ec1de85182f00058e84d1ef6516d68316d300668c68e6a069f69e06d3a51108dc6fa03a, 0x8dc0008a97c85547f70001488a87d40008015547ce5d87f97fa81d7f71480006532281421531487d41420008c46fc6fa69f6a08a955e8d50002726a069f6f869e80100921068e68c82f8d38d51ef6510066d36f76d66d70b86d92db2ee2dd768, 0x8df78530f58e7768df0007426516d678758e83184d8de8df00078727282f0048d51426516d600527c8018dd8c38c06031802b28bf4ed1108de0006f01801800007d42248c32387f715013f8dc1445547fc7eb4dc8dd0006f869e8011000e1507, 0x8d81618ae8ae00027282f0048d56516d60058df1f074f74384d0f058e7f77941618df0007d48a48c38e07f72388e14a65541448e27f700016f7fc7eb4a615013f4dc8e20006f869e8014a61000e15078e100014814288d5547ce8e0000768742, 0x6f869e80106785883e40414c75221420876573c85a8494023ff41d40b3dd77a76c7352660d170417b71d70b76f5325311a72470cb52545e05f5320003d405f05f00058e84d6d61612ce1d71d686586485884585914c3dd85a2498d8000794412, 0x53217e8e35d14ed13119573d67483e40485875211140265431e5320004b04f21ae17f27c8e30006f01ae1ae00027280165182f0050048d58c38df8ae8d858e84d23869e5d86d627c4482ce7f71d753286526d24f5bc5d152b53200058e84d1d7, 0x7ce16f4ff5320002725321ef8d627200082f2720050045327b782b5320008017ec7ed8ad82b00082f0040056512728df8ae00c58e53284d82b7767688de30f53200027265182f0050048df8ae8018d58c32388dd1426d64486f869e58e8d8, 0x1d55207d07b97e74c06f90005083351c97c14fd50486a6f90005084a07b93350006530097b97bf7e01537bc89b89a3e000515089c33589f5071a08a358d6f96fb2ca6d27bd2ca0008108a55007f88de0008cc8ce6fa2b65d18ae0001e153282f, 0x2702b67c47f97fa0e01dc19f2ba7e07d03414e57e31190006530e00e00006ef69d6ee69a6ea6f16ec69c6ed2561832f92ff30962158b11919b25d0e01e05042581dd4c80e000081a8992ca89a0002ca89e6f21606f94a07c02ca0006f924e31b, 0x1471e00003d00780780003d40790790008ae00982f8986d65ea67019b06d7857947871704ff45605f19b0006d618903645602106d8cc8ce5d16fa19b0003d00360360006f018918900082f5ea6707427437861ff1704ff1830006f0170170000, 0x6866626c03a925d19b00068e82d6bc2ff2ff00068e82d6be6866c037625d2ff0006c168525d0006f01c51c50003d407607600018382f6ad5ea6707c37da5c22ba7e04554fe0797c205945617079358e84d1ff76882c77630f6748500786864e1, 0x24989c00078579578710289b00017078679358e1e084d1e31ff1713ec6850005de52d1891e00008a780f8ae10f3181198de2702b66fa7c57c400982f8986d66ad44882d5ea67018306d19b4ed5d81e089d4fd4542ba0545c24560761c52ff6be, 0x2707c46fa2b68de89a11950019b68552d4a689b00c58e89e6850005ea67084d1e31ff7b376877689c30f89e00076800c89c84f40883e42e31277684326389c00076800c84e77631285084f3ec1e377b84b20b84f0001e240840f84e1e377b84b, 0x10f1d516020f1ef4e57e07bf82e3e01520f87b85dd8df06d07645644504f8e40007cf2ba5538df0001065dd5dd0006536c88ce0006f16c86c80006536c68a30006f16c66c60006c20096c36c589f0002721ef1601d582f5ea67020f8ae10f318, 0x58e84d89e1ff23082c1478e41858c28187c409909900089b82c1478c27b82ba57a07643206d8e58e619f5dd8e70990990001524dc4471400998240990003d409909900045945804f8e70007bf2ee4dc8130f88e60006d66d88e500089b82c147, 0x52029429659a59a0001065e45e400010f3e02721ef1601d582f6850078d068c68e5ea67089b58e84d89e1ff2305bc82c8051478e44a01858e80008d02101ef1601d582f5ea6708d620f50080e80580f8105507c717f7c92b15d186910f4a689b, 0x7b36d68b15e31c10990007735d17c917f7c71e581a82f5ea7687b458e89e7765bc30f80580f8104fe4ed7c22ee03650145645906d0276d65e459a7e92c48e98eb6ce8ec0008ea6cf8eb00000a6c98ea0006cb6cd8e90006d680f8051e581a1c1, 0x1f754e2da2ee7bb19f8e800069d2da2da0002721ef1601d582f5ea6700997427431ff0990006852721ef1601d582f00789f8a36c78ce8d021068c68e5ea6708d609981a7733e05507c77c92b15d186910f8e88ec1ff05f74f84d43458e06d785, 0x20f0996164ff61b52d3188e82ee81a7734fe5505d81c97d07e72b18ec8ed77b84d58e78541a7942491e21743548358367528380990008ec2301e37b358e25f2c88658645d955e2ea2c45b98ed0007431a61e38ec00031819427e7c726c5506fa, 0x8d620f0991701be78679358e18984d2308ee5505d87c717f7c92b189e1ff5d18695bc82c10f80f8104ed1478c27b82ba81857a8e607619f4320f806d4dc5dd15209900080e7735008ee0002721ef1601d582f6850078d021068c68e5ea6708d6, 0x1601d582f6850078d02108d68ef80e5bc5b18e88ef0000997fa7f92721ef1601d582f6850078d02108d65507c72b15bc80f19f4fe8542ba8ef0006538548540001ef1d53188545847f18540002721ef1601d582f6850078d021068c68e5ea670, 0x8358387528f70008ec58e76889c77630f8f60007d97c75502166fa8f50007c51c98f38f40001d51601ef4fe8188f30007b87e74fe8f20008ec78541a7947b31e21e317477b35470883671a3cb8388f08f100077b0cd75e40d7168f00002721ef, 0x2421be52e1794b51c14da6c902702a4588fa0003d002a02a0003d40570570004e55d97c10fc68e8f90007f81850304fd4542eb30206d4f08e50fc8244dc1408f80001064f04f00005ea6708ec89e58e78541a7947b31e21e317477b354249836, 0x85883e40418503014c75243273c85a84976540277a71f76c3dd79012a17b7350e43fc06e5e18f800082f5ea67058e84d2308f88fa4e51458f800082f5ea67058e84d2307f87fa8f85d98f955e0572eb30273b73d7c44f015f06d3e1454214208, 0x2108d65502b17c917f20f8f50997f87fa7f989f8a36c78ce68c8030f38f85cf5fe7e025f2c88654c85d90fb2ea3004da8f80007f98031ef1601d582f5ea6708f68ec58e84d1e38f77f87fa8d620f10f31819f8ed7b94ed8f82900da8658644e5, 0x7fa8f28f427282f5ea6708ef8ec58e8f884d1e21e386586485885914c73c77a7498f800026474908679972570b8fa74900077641e7143ef3578961271d47237633c476c8fa0008ef2721ef1601d582f5ea6708ec58e84d1e368568e2300078d0, 0x68e6fa7736fc8f31c97e78621185cd54e5872ba17f2b10f38fa2301e38ed55e7b35d01852bb0302cb5278fb1e229057745484f06d3028fc0990006d664c8fc0007b358e8645be8fb0008ec74f84d58e7947b31700e34b08fa0001ef1601d5099, 0x1958bf0007c67b72c755e8ec0006fc7d784f00080e32e7fc7eb7c87d47c67b72c755e6850002721ef1601d582f5ea6708ef8f10990990008f880e09909900020f1ef8d62721601d582f6850072108d08f58ef8f75ea6708ec0997f87fa7f968c, 0x6d682f58519506d67483e40485806175214c40273c85a84979077a16412a71403e30d4921640000996f32721e16858b816f7ce8a45077fa81d84f00c58e84d6516d600944820e8ad8d827c76877630f3126748c08515bc5503ec18026e8bf2ce, 0x52e06a4920006516d600c58e84d6f36d46ae1641d77ce1e168588d8d816f8a450700927c1621ae17e3ec51a26d86586485806183e40414c45e4167521d82422087650364026183dd31e6540d18dd4ed1d80001e100c6858d816f7ce8a450758e, 0x4b00ce4920003d40630630000996f36d46ae2721e16858b816f7ce8a45077fa81d84f65100c8d800927c58e84d6d61641d71d849286567426d5bc51a1971d800000c58e84d06785883e40414c75224221473c85a84940277a76c12817b71d82c, 0x8bf6d46ae6d600c58e84d1f01641d84921d78d886586485806183e40414c45e75273c85a84976503677a71f76c3dd7f770417b71d7350d142d0c152f1d80003d00c10c10006d600c58e84d1d700927c8a41621ae17e52551a06345e0368dd4ed, 0xc58e84d8bf1f000944820e88d8ad8d827c5fe4ed52b1105bc55073b73d18025315f15c4b01d83e10ce8c01648645ca16400000c58e84d4921eb06741683e8c00002081eb4104920000996516f327216f1e16857ce8a450788d8b87fa81d84f, 0x4180d61d88bf8d81e114256b1d80008a48bf8d80e18d80008bf1e10e54cf50369e8d800051a50280580f8a77cd3052fb5a18bf0008a47cb1b81bd89d3415031d80000996f32721e16858b816f7ce8a45077fa81d84f7eb7fc7c88ec8dd6516d6, 0x7c58a969f7e67c04c68ef00006d1315a17e67c043e4ca7e013b58b19a31a5056788df0768ed0006ae60f60f0001e18bf5541428bf0000e129d1e128728f4cf69e5d87cd3052fb5a18bf0003d91616d67501318a43d27427513540f5195722066, 0x4cf6a08a98ed7d07b943f4ca7d51398ef27931a07967860f0001c90fa7c07d558a8ef0008a96a069f06d1318ed8ef8f87d513958c7e02ba43f50607916a67831a8ed0007d27c506d13143e4ca4c67e013b7e358c50607618767831a8f80007d2, 0x1140008a417d65117e6d67503d91311611486ff6fe1d90d98aa4cf1001fe7f48a80e150714800017d65117e3d91616d67501311d81156031488bf60f5bc5b124d1480006d67501313d91618bf8e06d419506d41a60f6725d87cd3051007ce2fb, 0xd429d1e128728f1bd55469e5d87cd3052fb5a10d40006ff6fe8a65c21bd0000d47cb1b81bd1fe3418a118b0d400069b8a417d65117e1ae51a0d46a53f61141951d86ff6fe1d98aa7f40d94c95071000d40005b160324d1d80003f63d9114, 0x6511304486d613175024f40873b19982a11670d06970e72371641441b2506542b773d15f0d13c93ce75270f7354051ab14800073b44872570b41e73d12e11615f7147181a567320475232b40211600044827c17d6510050041ae1487d40d40d4, 0x3ea10b40b0eb25074026540470d71a08425000010626941835442772518c3ce2500001061d23563f741b7520823f841c20524d00024e65124f4153d26d62752ae6544162b73577221fe0007423d20180698967173cf76b73c1d800027c19724e, 0x6d613019713174f73b75024f1483d27424151d81fe41476f35612a4161eb3f918f3da25014800010624d7523f91d23f841c20541b25070e70d04242a75a2500001063f824d1d23c974825015f74a3e870d26a7252500001063c941c24d3f91d2, 0x7f52872e92fb32e58d1fe0006538a51c07ca1ba8061737c11444cf1e17ce32e1fe5205067f57f158d1fe0006531c01ba8067f61fe58d7ef1fe0001c90fa7c05041fe0006ba6bb1d80000d444827c8a47d42248c37f723851124e0ce65151a5bc, 0x7bf7e081913b8cb19a6ff3182245055017cf1b51976bc5f460362a1826d766359b6da3866dc13b0006f01b51b50008058ca5b11fe5ac0e32882897da4a66805081c52240006530091ba7ca1c06f90058a58061731fe4a07b97bf1505205064cf, 0x19a6ff3182245018058ca5b11fe1e250356b69e2e90000053186ff7525ea67027c1976031826634f324256d6622b32240000051ef86a7437423d27517113e73547220663e30423c920871270b4181eb4103c57414480d60f55ea6701d827c7b9, 0x7437423d27517113e73547220663e30423c920871270b4181eb4107027083c740d74d3c51796a37414480d63d90f514800524e2b60d427c86a13b2e91dc4155871975011698be4a02ba81613b0007ba8ca1878be3354150000051ef86a24e5ea, 0x1698be8c22ba8166780007bb7f960f80f0082ba81660f00042a7427435d81ff55469f6a06f88a98be50086a1ef1dc4ca7e082e8168ca33560f0006ff6fe8078a67f418450086a1ef82e2e97e67c07e27bd4ca7cf1fd42a0005c258a0fa2e9000, 0x7e74c713b00019a0057bb20f50122422400000531819a11824e2b67b87cf2ba8c67e94c750120f2246780007ba1c91a40085842ba28a0006531a41a40006ef69c6f169d6ee69a28a3095865001a41a400060f1dc67841560f0001dc587197501, 0x2248c97bb16958750119713b00000524e2b66782240087d07b97e74c72240003d27517027083c73547113e77227420663e30423c940d74d7433c51796a37414484180d60f514800524e2b65ea6700d427c13b60f11831828a6782240087d07b9, 0xd00c00d0007417423d27517117027083543c73cf72206641813b70a00d00d0006ea69c00d00d0007414483d27513547427117220664180d67027083c70f574314800524e2b60d427c3e73e30423c53c917940d6a374d13b0ef13310f28a, 0x72376808671700524e2b65ea44827c13310f28a60f66537d0f71326646730c123f37e6786638624f300881856d4750221320007bb69f5876ff8836780005ea3bc2a469758530b60f00010682942a0008077f48a813b5000ef2240008a842a13b, 0x2de6031800278025541e217023f4596970c31320003d40c30c30003ee5ea0f76653bc2a469766430b2de5131705545d869e2de00072376808600524e2b61326a33182701320000055ea27c28a60f66537d0f766423f6788c80f81185876a3000, 0x6656633bc4f369711700084300d13284676a41e3fa73485701808217a13200084300d14800524e2b65ea6700d444827c3ce3ee71770b4088413fa73410c7527ad24c01824d1aa3551931ac7610863f142c4023cf72376842a1150d61320ef13b, 0x45a81b0f52dd2a54ab6620c82b363f0130003d40c80c800024908644810e2a473d1152a40002490865ea27c60318002713b5548018025bc0f72a46652a400024977b5ea67017023f1e34596970c313b0006f069a6ed0130130005ea44811732d, 0x1173f17366030134102530130001327128437a73fa7347027083cf00d83b2490867164170ea2af0e942970c3ce77b2030d41480052b624e2245ea67044827c1e87587624267360134102a476811760318002713b55480169e6f81428025005bc, 0x44827c60318025313b4f324166355437e8026730f62a400024977b5ea67044869766223f37e2205765542a68015bc13b0001327128437a73fa7347027083cf00d83b24977b08670c2030d41480052b624e22427c7164170e92af0ea87b1aa082, 0x6b12a40b3c83c41763f10f673d1150d660313b4f32416635542b480169e6f85005bc81b1ef0e34d20130007347027083cf2af24977b0862035ea67044827c10e76820540e2a419732b6626734f32410f66635542858020f600024977b5ea670, 0x5ea44827c4f366337e2b467337d66513230a17652e0ef1cd0001321574a91760006f01cd13200071870d15f7913dd2490f60000d41480052b624e22400d5ea6704488431327127a73fa83b73424970c70808677b3ce0138263cb40d3f93c9762, 0xf600070d72571701300d0f63558267247182492643dd7090f600070d7257170130d41480052b624e22400d5ea77d7147181d24310f61a575224c20a3c83fa3dd40b10a08110e70926642e1274091281166031cd6976623bc13e6650f6000005, 0x4486976622a337e5bc6638012425542b40007137a85ea67044827c19711532d3296636646732423bc2835546658020f773b2a400070d70e06971871470412771d3c63ce3127070ec40b28500000d70d7170f608671a3c7790724190702082404, 0x72d73f7172857180181aa5ea67027c7137a83c675220a24c7b21264102ad2633f284b2a46032de2533df2b400b2a55bc8015548af42a1ff5d82850006ea69c00b00b0005ea67027c6031800272532b40c32a54595bc1708015542de0005ea670, 0x1aa0831ac35708275275e75840508677b1ec70f77e77f7807177083c677a0ee01300071674770e7180832851a571d24c7091753ca0830000cd2d973e28500071871471674701872a28575e42f1a57340833fa18c08300071674771472a73124d, 0x5bc69e1e255408c0004480d676f0e82ad7185ea67027c8018af5545d81701e224005f10251445666508335908c09537d21f4591826634f34a763f1312aa0c964c47f2a808c0000406110830000d41480052b624e22400d0130f670e716747018, 0x1ff08c0005895bc69e1e25540f600035575208c70d3c876c76171471872475e20408141a08c0007523550181aa24d5ea44878171471871e20a75e17b24c78a7897503d93e711520418f60341a78708176f0f53c67b27094102ad3f20d608c589, 0x41771612a1a770d40d3c83c90423fa24970c77b3f12050d640e13b0f62418015540e70005ea6704480181aa08535577875208c8771ac35719340c75e40520908677b70f1173ce3f171770b1eb3cf7874100e77503d90d60f50f68018af5545d8, 0x41a4315ea27c3d911460378f73b15c13c73d6653bc6976644f32c26631140000e711701b0e70003f67aa11700041a7877117023547aa70875071a3cf3cb1e90e70e70000e740b06a3c920840d77b71675e0e70004480f51155ea6702b02af76f, 0x16f7ce6516d60098a47c868544827c5078b88ad88d20e7fa81d84f8ec16400d2b24c50130000d41480052b624e00d22401308c00d00008c0e708c0000e77147181d27777871142647537a371a77571772a40978e1a57357520e70000e7777787, 0x1f113c5061df5ab3ec2941de62785114800000c19c16b67413c00080f80581a1e550513b0007b77c615013f4c711400082c8312eb5d90e70000996f30b80f32ee2102727fc1e18d12164c38b87b65cd08c00000c58e84d2720996f37fc1e17eb, 0x1483a562f06d1101645d71fa7687762a41f182f14800076800c58e77631284d6d61d75ab3ec1d68516742a400000c11b07613c43216400080f00c58e84d01368e2722300990046f30b82ee6f76d368c1e17ce6516d66168341f02db768776312, 0x1480000996f37b70130040b82ee6d46f66f768c68e00c2721e16516d67c72bb0e71485bc7b631614800000c58e84d01368e2720996f37eb7b77fc7c668c6f72bb55e23000417f1140b80f32ee6d31e116f7ce6516d68104b081a13b7f97e97e0, 0x4c74427c402a5052ba25231a4e511b8df5d71fa7687762561f182f25200076800c58e77631284d6d61d75a43ec1d66748512560006ef69d6ec6f169c6ab2c32c52565d86032f930925258b5bc2a02520000990136f70046f36517c608c2b2148, 0xb80f32ee2106d46f66f768c68e00c2721e17ce6516d65d87f97f869e4c57c77c92b20272bb5fe6f55bc80580f0e71102524ed25200000c0996516d601368e6f36d46f60040b82ee0e711062f3a56f50f321058e84d2727fc1e17eb7ce15013f, 0x16f7eb1e17fc7c86855078ec8b87fa81d7f784f0990002720996516f31e10137944127b416182f08c0046852ce0130006f36d46516d60090b86f62dd08c0002720996f31e116f0130041482526fa80e77308c7c717f51a0130000990130046f3, 0x2dd0991482522568bd19725200022e28729d8bc28f81e61b2560004486516d67b42dd7950f06f327c7b378541a0132ce23826e2525bc1972520008a48d88107f85032520006f365127c44801380580f8018a78af8b056b61b52b1480008a47ce, 0x2388a023800001380168556b2a00006f38a42522a080e80580f8a78af7d41888b052d2520006f32522728a46516d627c4487b378541a2ce23826e5bc51a1972a00008a48a08bc28f28729d52d81e2720006516d66f327c4487b479578541a0f0, 0x7b378541a0136516f36d68a42521ae1952a02382c256b1e151a5b126e25200065127c2521ae6f38a44487b47b379578541a69f6a08dc8a91428d54b08ec0d60f52b42c20002b47ce55480169e8025891972b40005d869e55480b8211972b4000, 0xdb1dd4bf0db0007e72d92de0007d07b94c02d90008b87ce2c58ad7fa81d84f8952ce0990cf0990007ce1e158d2c50000131e17ec0e129d8c32c26fa6fc8c48d58b256b8308b610f86a4cf8cb1dc59d4f72c30001d524e0cf4c12c200027c448, 0x991dd69f6a08a98dc8ad8ec2582f917d0990001007ce2c23054c10ef10f54c2f97d67d05cf2f90003057cd7d65840ef0042fb7f22f900080169e81b5111d524e4c125800009901356b83010f2ce24e31b2de0db8c11dd0006ec6ea69c6ed258]
private def sub_c_0_3 : List Nat := [0x80180e8958af8708100998986d65ea67027c4487b401356b10f1dd52b4cf2dd89b61b2c300010f3182704c22b61dd0000132c309980e80580f8108018708a76857d42a08958b08858b66717c62c731886a4cf8cb1dc13f4f70990002388a4013, 0x7853091ff05f77b45626424004666519b37d3597bb22566467351430b1e72fd5a219b00027c4482ff3753a762e87f37130b0002520995ea7942c317080180e8958af8a78708986d627c4487b478541a0134ff6712dd1fe61b538197309000252, 0x61b5d852b31a8b32b655e7e37e602e4542c30007cf7d003145531a00027c44801356b4cf52b7f861b3090000138d78de56b4cf10f2c30002520995ea6702c319b8f119b0002520995ea7942c317080180e8958a78708058986d66706ad27c7b4, 0x6970c326100079478541a1cc0c17333ce2617262a376e1741cc0006f01cc1cc0003d006c06c00001356b5d18d542600050358919731a0002520995ea6707957b30e38f119b8986d627c4487b40132c30f00462dd44005f30969e69f6a08a98d5, 0x44050303126e43f4897e002e5674bf7d50310002520995ea6707957b30e38f119b8986d627c4487b478541a0132c30cf24e31b2c226e2de0db81e1fe31a2dd42606c44005f52d1cc6972614f32a570d6b376f08118a1d226a4d240d18a000670, 0x5f58d30969e2c30006fa6fc8c48d54cf59d8198c54f71cc00003119b25209989827c44801356b52b5bc5748ac18a00019b2520998986d65ea67027c4487b47b37950138f10e318a17d1948301ae54c69e6f86a08a94260f00462dd2de0db8b3, 0x64135d42a00064366135942600003119b2520998986d65ea6707b479518a69e58d89b4260f00cf10f58618a00003119b2520995ea6708987b478541a0131cc2c330958d05f44006c5b15d124e4260007f869e4cf3090006d64480130462dd440, 0x70e7164a773f5a247e78d42f40573430e00071870d70e4a737d2673df47f21f47e0006a93db71871473424924c3fd3e118c72515d3ee70d3df1ee70e2212673cf47e0c926700037e15d13d4525a200022124b47e4a70003d009b09b000448663, 0x7170c144e14743243e7c344b0000c90ba44b7b94554897b87e246e44b0006534571738a54415ab0006535865008065a400065347e7e06fd4ec0ef0cf5865a20000404ec4ec0000405fd47e00065320210571430e3db10971837e71709b06570d, 0x54d17d88e4a516e26470d3fd7251c00006f16ed69a4350ba43343f16e16e0006531ba1c05201ba0006532937f63773ba71447e17d24e5ac5b07da2ab5084095097ca1b61ca3112f353d1b60005ea3bc6705a217d24e5a41ef0ef88e5ab44b70d, 0x44e2b617d24e0f811813346e0085084a57c216920f7c32641f84e17c11b60001337d20f85051af7c41187bc46e5f07c17be4a05517da46e0007e37e64a05067c146e00069a6ef1af1af0005d12b617d24e5087e37da4f75837c144e0001ef0ef, 0x65324e17d1ef0ef4214571738a54411c00003d40980980006537181093db7756a927c0076ba6bb6bc62a5ea6d642a4f36973bc66535944866235a63f4266be6c025d0056703996873ba37044b7e47f57f67db7df2931b67e02ba6fd1ba1c05d1, 0x6bc62a5ea6d642a4f36973bc6653596be6c025d66237862e4266763814483766866703996873ad67a3a237037e37d35a63f0051b60760980b20586131f87df26721a05800071871471772a0b205847f61321a2211ef56821a0005a21c01f8000, 0x3ad67a3a235a63f00577577971773f70d05809b06c0c910f1940b27df17345743524e1534ec05800006c70d70e6a93db71837e37d26747f21f2213fd3df40518c15d13d31c4524658a50b200065371477972a72d7181093db77527c0076ba6bb, 0x4ca0b200065314217323b7df89006c81b0b250024e1d547e4c07e00b200065323b7df1ef1c047e4c07e00b20006533db10971871427c0076ba6bb6bc62a5ea6d642a4f36973bc6653596be6c025d66237862e426676381448376686670399687, 0x70d70e72918c7303d97330580006a93db10971871437e35937d6d635a71772d72a09b70d06970e7160c973f4090b22673ca47f73010e21f2213ce3df0ee0e870513d0006537186d623b1732312461420b216017d1941ae56847e4387d57e0131, 0x35a63f4260050580e671772d72a09b70d70e7160c973f0b24a778d42f40573405800071827c0076ba6bb6bc62a5ea6d642a4f36973bc6653596be6c025d66237862e4266763814483766866703996873ad67a3a237035a63f0056a905813d068, 0x43112b3c920a72a71640973f06972d6a97203e73ce2634102ae06806800040941b2af26670570331241d1aa3f217b1ac7013fb0680003db1097187144480076ba6bb6bc6be6c025d62a6d642a4f36623766863705ea6973bc66537837e27c359, 0x76ba6bb6bc62a5ea6d642a4f36973bc6653596be6c025d66237862e4266763814483766866703996873ad67a3a235a63f3db0cc71772a30e70d05870e71673f41b2d343112b3c924b24c4050683ca0100100007147180cc71770d70e3db109, 0x7181091a524c24b7140b201835517b40517508141a3f62040b20006537177181091a524c24b71420a37d41d40b1ed3cf70426405817b71d01d70e0421d13c83fa08142e40242d2f212853e3ea10513e4b60b20006f01b705800010971871427c, 0x37d6d635a63f1a520a24b24c2420b270d06909c17917b0cc40b1eb1ed3f20b200065370d7164053ca06963f6d634c1ab3ce70973f0c90cc20e56d19406d31c4774651730cc00065347f7df22817314247846808d1ae8900cc0003d409c09c000, 0x7187143ea12b43103d3d306918f7ab3e27af40b31210b31103f3f319203d00020a24c0cc40b71718d03d17b03d00071603d40508103d00024224c24b20a6d635a70d0693ca71609c17b15f3f70cc3c741d40b72a2664090cc00010971871437e, 0x6763814483766866703996873ad67a3a237d0057147181090100b274803d73a71c71670d3c47171783c718d10d40b0100007481097187143c83da71603d15f10d3e273424924c4027123e601812b26b3e919218c3fe03d0001097483c87163da, 0x24a5797df20224608615f03d7041a93d603d00015f24a3f903d4253ef2050ed70a40b5bf3e906a2843cd3eb1d31923d703d00010d40b62018d2f270842e03d00027c0076ba6bb6bc62a5ea6d642a4f36973bc6653596be6c025d66237862e426, 0x3d00003d03f03d00003f08640115f24a77c75671770873340403f00022124b24603f7027083cf18d3c71ea40b40910d31042503f00037d4042497ae71770d0c909b47f03f00037e32c35103d40122124b24657903d00065335132c74837e220, 0x24b75471d24c3cf4051ed3544164021e703f00070e3c53c924a17974e74612a15a13e3f74527440c940b4162084253123111273f442472772003f00074803d3c819375708640174a03d00037e03d01812d1ac0863c724671708709b70d4a70c9, 0x71132a7083cf0b23df0ea40972310a42506200065337d2034101e628271b2ab5c03328066d25ba51e1841ae0b20004054022034081e60623ce3cf71706200070e2822ad41740c2ab20349842c7230624255a02f306200070e3c903f3f8401716, 0x75940b7117023e13c73cf24912a2b04013c82205797df2285c05730d81184d606200003d37e70e09c3c903f08624b71d3c708475475e35703f00070e3c53c903f35635775e40124a17974540570f77f0621eb1ec3f103f0003573564051ac062, 0x6be6c025d66237862e4266763814483766866703996873ad67a3a237d35a63f6d76da6dc38600501003d03f70d71776006275b3547647ac3ee7043c712e4117254280421923c503d00065376070d71737e3c93dc04275c32c35175a3fa41e06b, 0x42841a3f670b71a3ee26926872f19101400001472170e03f7172652d87193c941d73612e3dd3e820912a4233f720603f00070e37d41372c08671f74040471a24921f0c93ff47f24603f00027c0076ba6bb6bc62a5ea6d642a4f36973bc665359, 0x4101ed2ae41903f00037e0147147184310412d73d571709b72a70d0690c919103f3da0623c971f20a19240b3ce26901400015d06215e3d80620000697041273c63ce3120ec40b0620002464a703f00001470e72109c03f40340a6a27253de710, 0x43001770b01700001871471803f72e0417323c771a7383d11293f74022d77213fe70d7250813fa41e73403f00024b24c17b3c715f15e3e204100071871401871709b72d72a70d70e7210c942041b03f3551a83da3eb1293c971f20a18c3ce263, 0x181ac35735612d3e41770176a410a73141b0ea7213cf70d7170170000183e417724a3ef0173c472141b4297233f51aa19140617a3d615c0ee3e73ce7250170003ef01817737e15a13e0ea4093cc41772320670e09c2ad2b03f54104521aa0c9, 0x43403d0005b124e8b45fe6fc0170005ea67027c4480076ba6bb6bc62a6766be6d66c025d42a4f36976623bc38135a66542663f35937637e37868639962e6873ad67a3a203d01401803f1ac4070170863c724671708709b4a770d0c9014000407, 0x84f89503f5b154d24e03100010f3184c21dc24e2b65118cb81a8994a003f0002520995ea79418a17003119b8986d667027c4487b478541a1ff89b05f77b74384d24066542637d66467337e35a6634f330c63f4223c22d401423901710f19506c, 0x68c7945527e04c77d20624a04ca16b08400068c68e7b47b379578541a87288b19c06200024e31b2de4c203f6fc7e04c00410007f97fa58b03f0001e17eb5b10178b47b703d0007940132520995ea19b03118a17003d58d88d7f97fa69e81d, 0x80b55480169e5890870000163f63d911743177778778f73b15c73d7920693c619201600079879971701679a79d01600079b79c71679879901b1e912a41a7873c83c47113547520167503c91150f504277d3fa70c3f10d680b55480169e589016, 0x5d22f40b20007021ac41a01b0870000160181aa08535577875278b0871ac35719375375f40511578170f76d3f17870d60f580b55480169e58901600001635577878b0181aa24d71471877726420a7877534221150f518f76f2664101e73f20d6, 0x41a7088071d924e5005f80ef1ef07e34f44146901f1050001d980b0e64c91000e15880ed0008071d96fe6ff24e2b66d480169e69f6a080281b5008160cc8e186a4a01b87bf54005743288f89223233a57a0e60006f01b30cc0006ef69d5d3, 0x6fe6ff24e2b66d41000e115010580580f81467186107e34f33a4355c201f2514696080cc7cf4a010500013f1500e110041a8076fe6ff24e2b65117cb1b84b71be19c16b0cc1057f97fa5d66217d03020574fe0ef1ef43e88f0466475151bf105, 0x1157827870d810500000d0076ff0042b67534480f50b268e1391d96d468c0d427c41a70871171a3cf0ed0d60d810569e10b6ae4fb8611000d80006a069f6fe6ff23233a57a10b0008071d924e1054c916f1e17ce4a667110500041a7088071d9, 0xd427c01b71471877726441a7877531151390f50ed0d67a40181aa3557788773f220a2ad2b041001600044800d00701608701801d79b01b79c7871a90d875311501b00044800d00701608775310511508201b7870d808700044800d007016753, 0x27c6ff6fe1d98070d80e619706f3228098214c90e115013f6715027cb4a016b8327e77c21fd4fe80586a1ef59c45a62107e05589243e88f01b0000163f63d971177778778c43178f73b15c73d7923c606919201600044800d00701600468c68e, 0x1e581a79578578727b5083351c987201b00000d00744827c0163d27427417517113540f57220664180d601b2b40160000167513d235474271172206640c7027083c774374b12d3e370b7414484180d63d90f500d68e13900424e0076d468c0d4, 0x5e96fa0ed0000d82871e17ec54f5d30e67de7cd8030d80006ed6ee69a16519654f0e60008206d17d97de5d37fd1888665110d80001be6ae5111c10d40001e577303100400768e27c4487b47b378541a01b5402b40660870002da2eb448066000, 0xed1055d26ff3185b10e128729d1e17ec81c5d33050d80007c62b65d32f910500011f7f35d26fa7c62b62f94ed5e97f80ed0000d81a07d67f30ed5118076f87735507de80d8040d800028729d7ec03f0ed7d97de8120ed00080858780d7cd1f7, 0x7b478541a0132c58ad88d8b87fa03d10f3181940418bb4ff5117731e54c22b60847d07b75050167d20870d48811c163e6d66d752b06c2dd6da5bc0d84414564558ac0630780264426910a00b66dc6800870003d40b60b60000d80040ef1ef86a, 0x7b75055d87fa08700068e7b37951051170ff5084a00dd1050006f16ee6ea6ef69d0ff11e4fe82e2e00ff0002ba81611700068c68e7b47b379578541a19c0ed88b10500079416b8814ca7e00ed0000310077fc1e17eb16f7ce6d400468c27c448, 0x2f90e18ad12700001331856b6a011e24e8b454c7b711e00001331856b69f69e8011185b15867ec0e128729d86a54c81c2b63058635d86fc11e0000310040070137ce16f7eb1e17fc08780e80580f8018708954ff67186a86e2b610519a8b27cf, 0x310070040871270cf01324e2de31b86f11e68c68e27c4487b378541a8272c254c2f90e11501948ad8b858d4c07fa03f7b85051b81294a00cc51a8ac26e5746d63268b74ea77013d0007b47b37950dd0fc5a112900024e01386f7b78852c2, 0x4c01e51af6a04a056b0cc51a8ac26e5746d63268b74ea77013d00003100701300486f13d7ec8b81880871270cf24e2de31b11e68c68e27c4487b378541a7fa7f869e03f12983056b4c22ba7e04a07730cc51a8ac26e5746d63268b74ea770153, 0x10f2de8b815a88d8ad58d4c27fa7735055111b815a0008bb3052f95051881e551115a00001380e80186e8958b50ef15300003100700408711e68c68e27c4487b378541a01386f0cf24e31b2de12713d7ec1888b815358d30558b1292ba7e0505, 0x8711e0135b18b810f19415a7c515e58d3052f91887b75115d66f87e015d5bc5748ac15a00003100700413d15a7c55b110f8b808711e0137fa69e3098851505d615d5bc5748ac15e00027c44878541a52b3268b74ea77015d0005b11948bb013, 0x81959d88568c68e27c7b379478541a4c71690624ca21716b5744a03222ba5c21df1de77b74317424935483583675283816500069f6a010515e00029d0e58b68d715d00013d08703100400701315315a7ec0e154c4c110f15a00013d031007004, 0x32a24970c77271a01824d79e12d7613e770e72318f3c942f87a2084928783d63ce00f17758a0572eb43e53f0473c05161770007b47b378541a29127b29031a8ba2dd1770000310070e100408713d15a17d15d0ef01311e2b628729d86a15e4cf, 0x86a0ef30915e56b8854cf59d8191657b87c21fd1297bc4a00cc19c16b1775748ac21c5895f42dd04c6d645a8920af0a44451650003d00a40a40003d00af0af0003d404c04c0007b47b379579478541a52b3268928b73d2743770771354708702, 0x415a17d13d1658bb5b186a08711e68c68e27c4487b479578541a0f52dd04c2eb6d65401be19c8ba62105f4438ac1f55bc7433268b717700003100415a2b617d13d00708711e6d468c68e27c4487b479478541a0137ec0e50e128729d82715d, 0x2871c97c569e7f87fa7f95bc11f7d67f31875d25d632117f7b727c4c918032e79368c1910040cc31b50816117c19454d19300068c68e29a29868d19100080418a2878088037f918d0008225ea17818a0006702a32a56971780000310073051b8, 0x6fe6ff6d47c51c928718759c7cd3055d23215d617f7b727c0048091800cc31b79350810b1ae89219300018d7f97fa7f869e81f7c51c91936ff6fe22e7fb1875d232168c1917c927c0041800cc31b79350816117c1944c25840ef17c00018d81f, 0x45053182ba81756b1930007a735408106970d7133c683a79f7147b070972a4092ad3d21267977963f218d6d417c5896ff6fe22e68e68c1911935877cd59c29d5c233a33d33b8926ae6f468d6916d72a53376d961c37017c00058922e68c1d9, 0x3d27091267977963f277875279f71472a40968e68c1915c233d33668d37057839e6916932a819b0006f01661660007f37d680f80522e68e68c1915c233a33b33633769119600080181080f80580e7ce7cd3058092625877c67b77ed6ff19a7f3, 0x70d79f3547147133c67b070972a40906983a2ad3d21267977963f217c18a80f80580e18d7187787b220a12c5887d67f31965d417f44827c1807933e716618259f34d34c19b7b58a75c218d00080180f8057a735408106970d7133c683a2ad7b0, 0x7fd7ee1937fe6ff1f75c27c419c52017c0006531c419300044827c28328167318d0002547c767327c28118a0007a735408106970d7133c683a2ad7b03d27091267977963f279f71472a40917c80580f18a19358818d7d67f303f17c0007a7081, 0x45b8fc69f1b402b5722834b553c66c6c96d902a6d75e34ef0f00f00006c40060060001966c31960006c21960007a735408106970d7133c683a2ad7b03d27091267977963f279f71472a4091d217c18a18d0d30096d17d97de27e68c191812860, 0x7bc5b12ba3365ac0f000026c7d97de8600f05d486d6fa7731f73185b132f33019b07b6c965745e5e628303a03b66b0f00003d007b07b0006f01a119b00000968c68e27e7de7d90d379f6ff6fe1d98071f75c27c46fa2b619c07633a33b4c5520, 0x80e7731f75bc32f33019b07b6c965745e5e603a06503b66b52609c37e18a18a0005ea3bc0c26974964f318a0003d00c20c20005ea67017818a18d1960097d97de27e89f00668c1918608a326c6c78ce0f07fa7f869e4c56fa6fc1f72167fb318, 0x72d7787520f05ea6701787187b218a17f2b17c98037c58057ba1c931b5bc33634919b07b69751a5024597730281a15d65723433831a82fd58f0ef1ef4c218a0001065f51a800031832f3305ac3423436801a100069e7f95ea67072d70e5506fa, 0x7522ad3f217c0f07f97fa7f869e18a6ff6fe5873217c57ba1137fb7c918a0006ee6ea4c554e11311300069e7f87fa7f900917c89f8a36c78ce7a708170d79f3547147133c67b070972a40906983a2ad3d21267977963f219168c68e1960061d2, 0x68d3976973bc1b61b77c445b02b0535725223711b600080f8165525207c21af5cf4fe10f1d586e1b70002ad5ea17851c5bd19b1b60007c58051f780817f1b30007a708170d3543d21d27133c612606983a7147b070972d79f72a409797796778, 0x7633d52045b68d1b402b0535725195223711b700017c1960067a708170d3543d21d27133c612606983a7147b070972d79f72a4097977967787522ad3f20f06ff18a1b358786a7bb8076fe00919168c68e5ea67017f2b17c950386819c07633d, 0x6ff6fe1d98071b358786a1b61f77c46fa2b61b78081b41ad5001d50cf4c26a02d95c252019c1b600069a1ad1ad0007c47bb6ff7a708170d79f3547147133c67b070972a40906983a2ad3d21267977963f200919168c68e7787521d280f86819c, 0x3780590007c48037bb0f879f19c1be5c25022ba7e04fe8e702857202b43a0790780591c045606d0590006d66391c000018a7a708170d79f3547147133c67b070972a40906983a2ad3d21267977963f200919168c17c1960061d272d7787520f0, 0x7963f200919168c68e17c1960061d272d7787520f05ea17818a1b658980e80580f5d417f2b17c98030f87bb86a8695d110f19486e1d50598184fe3e07c24c70590008037bb79f1d27143d27c40595207b82ba5c207645b02b05357257e5195c8, 0x86c86a80880e80f86f18a17d2b62b15d41c46ff86881619c50818a0006531b61c40006f16ee3253455d41b600086f80f80e4c210f5d16fe86854b19c7cf5205081af18a0007a708170d79f3547147133c67b070972a40906983a2ad3d2126797, 0x3d21d27133c612606983a7147b070972d79f72a4097977967787522ad3f217c0f05ea67017819600900668c19105980d87d13621b18a7c58057d21c931b8087f97fa1d15d27c95d64c77e00590006ff3185b13361a11d100080200968c8037f9, 0x500718a31b1d118a0000050075ea6701d11d36ff5bc32f3301a167d3371d10007ba7c51878be5081941af3415896fe8a65ac1d30007ba7c500782d00527c5ea6708876bc1d16653a81878be3965241d10001bd81e58918a0007a708170d354, 0x16019454b1ea0007b03543d27a708106970d7133c683a2ad17c79f71470972a4091267977963f25ea1781d272d7787520f005918a1c900727c5895bc7f981d34919b07b58766419a1d150406589945e1d30002ad35432937d2815c11d1000, 0x7e77c21d35005841941f80001d50cf4bf1d300017c0590050077a708170d3543d21d27133c612606983a7147b070972d79f72a4097977967787522ad3f20f05ea17818a1c97d07b97e71d36ff6fe8077f458786a7e92b61ea5001d50cf2d918a, 0x3543d21d27133c612606983a7147b070972d79f72a4097977967787522ad3f20f05ea6701787187b270e18a7e67e27c08ca1f85895bc7f969e34907b34c8036646631d137e16806557849e3c21680006ff6fe8077f48a65877bb86a7b157a2b6, 0x9b37d67337e66320217255457418921f7931720008e75141803594e620200000527c5ea6707788035871801183187933e716618269559b66337d34c66457422718a4c65fe2b61f80001062d424240018a00017c05900500727c4487a708170d, 0x6983a7147b070972d79f72a4097977967787522ad3f20f05ea1787187b220a24c12c1f886a7b17c42b68691d35d110f19417234919b6644ff37d5bb6652f817200027c5ea7187143d25881723bc2f86645bb37d17200000727c4485ea665887, 0x7977963f217834919b66437d6652025518691a124e20200086a8af8a880580e7142b61f88695d186e5bb1941d52f84ff2020002b66fa10f0ef5d15ce81d1f800017c0590071688af80e8a85d480180500527c7a708170d3543d21d27133c6126, 0x43a45502b06d57b6963701f80002ba07805d20651020900062a68c00927c6653592060007146655bb2f820400031886958324e20300000586a7bb0078af8a780f80e27c5ea6707a708170d79f3547147133c67b070972a40906983a2ad3d2126, 0x7d57c11688af8a78a880f80580e00527c4487a708170d3543d21d27133c612606983a7147b070972d79f72a4097977967787522ad3f20f05ea1780f87bb86a2025882035c25512ba7e07c42b61f85d186e1941d54fe20488737d6646733bc209, 0x1d27133c612606983a7147b070972d79f72a4097977967787522ad3f20f05ea67017812c1727c17d51f880358718019a3182037933e75040ef1ef18218f89954d86f6953f317d1a137d2025886641031720004cf4a617020200017c059007172, 0x4fd6f981d81a1c550052d8101024a62090002ba7cf7b88955d41dd5d18c62b64ca7e91338035874dc1801b57934f922532f67820300017c0590077e37c31721f800017c0590071688af80e8a85d48a780181080f80500527c7a708170d3543d2, 0x7c17be1722038187c42b68695d15c210f20419b07b33633745669606d17200058700589500727c4485ea6702ad71472d58820409b37d67337e66320926318084c8e72421895542040005ea6707877502092fd2ff2090005ea6702707e67e37c4, 0x8035871801b57877937506bc67620232f1025880f000017c0590071688a700580e8018a889587080f1f85082ba8af5d481080527c7a708170d3543d21d27133c612606983a7147b070972d79f72a4097977967787522ad3f20f05ea6701784fd, 0x53728d1720007d07cf3051b85051680007a70813547137b006970d3c63d27141d270979f12683a72d72a2ad4097977787967523f217c5ea1786700f005927c00700582d16880e80580f8108018a88a78af5d48958701f850881a1720ef1ef86a, 0x79f41474725424d20900018c72583c3c620400075224c7711f817c8358407947a42030007844082531f800079478541a70871a7023cf7110f07b47b379501824d79e77883612b82675277b3e772383587949218f40942f70c3d628228300f619, 0x83617200027c68c0cc7d078541a0f07b368e44827b0077b479579471117279b79c20379f12877b7a13c43e52051e818668d5a536e2bf67317200027c20317c83821a3fa41e2497347aa20300027c25320420921a00027c2538437252c070d673, 0x847d06fc1685081be19c16b0ed5510fc17277018d63e4fb2c314b6911680007b47b379478541a3d274376e77177270870c24424d79e71a12d82670e7233c940949218d2035162b518d0006f16ec2bd25467320300078541a0f07941727187a4, 0x24970c77271a01824d79e12d7613e772318f40942f87a2833d653b53400f53753f38c1720000874487b379578541a27c82701330916513d03100415a17d51158d17731a0d68ac4c468e27b0073051b88bb86a2b611e68c7b47945740f069f6a0, 0x3100716513d00415a17d0878275111b85b186a2b611e6d468c27c44879478541a01330958d30517731a16852b3221728925d688518d23216800069f6a057a18d00027c4487b47b379579478541a52b1973268b73d277077135470870232a, 0x35470870232a24970c7723cf71a01824d79e12d8263e770e72318f3c942f87a4923d628b00f5371f54790f50a443800f0001650875bc5748ac21f00008727c79478541a21c32657420300068c7940625054a07e716b4ca1770005544c911f172, 0x59d8190fc4b700f00058d5027fa2eb54008400003100700415a17d13d1658bb5b186a2b608711e6d427c4487b47b379579478541a0138275111b816815010088d8ad58d1728857fa3211777ba0842035f421f52b06f1978b78923d2743770771, 0x7cc5c20f52dd2f129627b4364388e51c06e16404590a46da6df0a06de1680005d65052ba08400003100486a16515a17d13d0870076d468c68e27c4487b47b379578541a0135b18bb00f1885116f81e521f52b1978921c101b0841003054cf540, 0x4487b47b379579478541a52b06f19732289288b1681e51691178634c74a05d620316b5f48b73d274335470870232a7723cf71a12d82670e3c94922942a95a14690570a444506f0007b47b380579588b81080f7940847fa7c24ca16b4a02ba81a, 0x4c6d68921680620844ca7c200f00008703100788500415a2b611e68c68e7851e51694388634c70af5d61292034455f40a416800003100700f8010130878104cf10013f15080e17218888556b80f80500486a16515a2b617d11e6d468c68e27c, 0x68c68e27c7b47b379579478541a01300f06f8b88bb8d78b621f1c97b97e73228b188b16b4ca00f0008018b506f00003100415a2b600708711e6d468c27c4487b479579401386a00f80580f8108014cf88515013f06f5748ac2171665870f52dd, 0x5bc69e6f87ec0e113d15a00010f1944c15001d513d00006f3131945748d708700001358656b69e06f0000b81f30f30130cf10f8cf03d69e56b03100003100700408713d15a17d16500f0ef10f06f5b100f00016503100415a17d13d00708711e, 0x7200080180245a04c1680000b81f301356b1e17fc15a1650005bc8f515a0006d600968c68e7b652b3228d20870000b81f30317ce1e103d8ad3138e85bc0310000310b81f301308724e15a56b54c6a07b78b30310000b81f308726c24e313574, 0xf32ee68c7b379579401316569e6f869f6a02c56165867cd1006d18110d04435bc1688b305f28729d1298db5a18157d319a4425050727cb4b08194dc4c72321de0206915a343f0a60bb6de6e16df1770003d40bb0bb0003d40a60a60003d0072, 0x5d852d7cb52719c16b58c5d70dd02f43e20300029d2870e16a069f6f87b47947cd05f1298157d319a5057cb4b08194dc16b2324326910b02030003d40b00b000000f78541a7b40b80316510096f76d46f60878d96d76da68e2eb04c6d66d31f3, 0x6c1957b40b80096f76d46f60878d968e2eb04c6d66d31f30f32ee7b379569e6f869f6a08d72c50d026e8da5bc17f7ec0e128729d1684432037e08db7cd7e95d86fa16800029d7ec6f869e00f0b80f32ee00968c68e7b379579478541a013203, 0x8f15bc26c8e85b121f0001685ea6706f300f7940137dc31356b1708f15b124e26c54d51a77320300000f7b416817708c1680000b82da17700000f0b81f36d40097b478541a0316516f76f60871685741e17fc15a16800000f03165178541a177, 0x2b65208b37cf22100078541a4c35e659d1184b011725c1b92460006f01b91b90002165d46fa24400069e5898027dc2310007de80d8022270001686f30ef00f2da5ea6707b379501320321f7de5bc5898f10e33092210001685ea6706f300f574, 0x8015bc69f6f869e7c77d926c2165b16fa1945d45002da24b00069e5868d719424a0001685ea6706f300f00968c68e7b379578541a0132da86a0ef22169e6f869f6a02272317d97c727e26c0d32447b67dc3135b10e32915ac32219c2467c4, 0x2670001f30f32ee2de00968c68e7b47952167c46fa2522ba5205051be0ed52d4a614b05f2f644344004c8242548e506d2540001066062540007c42de00968c78541a8815c225c0757cf1b445b4c00298194404b006c1c55dc2520003d0075075, 0xe356b30910f1680002211686f369e6a024a24e2688b45d16fc22100000f1686f322124a26c2311f30f32ee31b24e0cf6a069f6f869e5ea67000968e7b379501331331819424b8f10e32912c22547c94c07e02672522680006a069f55254e7c9, 0x7d87dc86050221b87d89b1ff5674b07431e511b5010f886a4dc8c62210007f97fa21f7b67dc58b50119a21f00055080380d21f00080e31310f31886e2b62b18d15d25d47f920300000f7b37950131685ea6f367022120321f1f37de5895bc8f1, 0x2ee6d608c81080f80e68c7b37957940135d86167c611419506c4b082f81a13b0d05277e919c16b7e05d758c02e0dd43e26800016880181080f80580e00f00968c68e7b479579401387020356b54d2b18d18890b85ea67017022f8f121f5d41c4, 0x2ee0f31f38d12eb08757417f16f7eb7fc2687f91295a113b4b015013f4dc1df1de77b74317424935483583675283800f00000f1682216f30b88d17c78227b46516d70096f76d904c17f80178541a0871f357416f4597fc7eb7ce7c968e2eb0f3, 0x8708952b65084c77cf2680002b227c6f72b122100080181080e54d4c211021f00082225e21727c1680008af80180f80580e6f300720354d2b18d188921f12900078541a7947b37b400f00968e68c16880580f8108012216516f36f76d70b86d9, 0x6119a13c6745d58501fa77628b00082225e2184482840008af68e00c58e84d2307fc7eb16f68c80181080e22f16b8ba1684c52681df1de86486585885914c73c77a7491680008af68e7fa7f980180f80580e00c58e84d5a11fa82c21f221651, 0x12882c28d22154d4c231e10f11165428d00080181080e01365163e8708956714ff67204628d0004dc8226d48af68c68e7fa7f980181080f80580e00f00c58e84d0136d36ae8708956714ff86e1772212b627c4c72bb0277cf2be4445054a04cc, 0x6518706712b62b14cc4c727c2be2680008af68c68e7fa7f980f80500c58e84d8642945a12681fa16c3ec2680008af80181000c6f463e69102722144421f06382c2930008af80181080e00f00c58e01367483e40485875214c40285a24c8493dd, 0x1772212b627c4cc4c72be1680008ba2682680007fc7eb16f8af68e80181080e00f00c58e84d0134dc2301682844c528b28b0004dc8226d428b8ba26828b0008af68e7fa7f980f80500f00c58e84d01328d2932681df5a11fa82c77621f850221, 0x1808028094c95880e12930008af68c7fa7f980180f80580e4c77c45052ba03f26854d5553182bb6f728d0002212b665126800015013f10028b7fc7eb16f8226d48af68c68e80180e00f00c58e84d0132301682842686d31458708956714ff86e, 0x67155186e32311b22173b82c73d89215c2ab4380614cc5a32b50a444216800073b00c58e73d15f82c84d8560678644927783f91a53c979935470e75d3fa12a3393c82b50008af68c68e7fa7f981080f80580e2942532935a12eb2ab00080b0b2]
private def sub_c_0_4 : List Nat := [0x17b75224c0694023dd07a32b0de67362d35816800000c58e84d0dd1db28d8212bd00074f82c1f528d00015013f10028b7eb7fc1148226d48af68c68e7fa7f913b81080f80500f00c58e01316828d7cf7c950544827c0047c419a2bb0272be870, 0x11416f10013f1508226d48af68c68e7fa7f913b80181080f80580e00f00c58e84d01328b16860386025e28444827c00407032387089567143886e2b64c77cf50519a03f5511855082592bd86586485806185914c89273c85a02177a2e343f264, 0x7d844832711573b58e73d15c15f82c27c3e16747523263df1c02dd5020d583b8407267182c00007d827c35408132971470d67310a79f0d54090d500000c7d844811573b58e73d15c15f0678581168598458478440693e177a17b28b0007eb7fc, 0x58e73d15f82c67127c1500133261c00462dd3152c343f5022d43540813290d51d21a570d67375203335a4cd0d500060300f00c58e3fa41e70c10e73472632a3ce2d40641586102d40000405ec2d40004411d98107f856b58d7ce2c300028b00c, 0xc58e0136037d844800411587089567173b82c73d4ff86e15f15c2b64c77cf50519a03f28b2c00d589384579e77883642c7527237a10d500000f82210080e6038018af7d80048958704ff80580f7fa7f97cf50519a03f2c000c44832711573b, 0x1a53c979970e75d06a12a4103c82ae20540e2d70008af68c68e7fa7f980f80500f00c58e84d0137d844827c0043231152bb87067182c86e2b64c77cf50519a5515d51fa2d40000b80f32c300011410013f1508228af7fa7f980180f80580e00f, 0x7eb7fc2d416f6d48af68e7fa7f980181080f80580e00f00c58e84d01327c0048708956714ff86e2212b68924c77cf2be50519a2ab2d70f51392934dc4a00d623016c86551267204629300000c58e84d73b73d15f15c4cc8560678644927783f9, 0x15f15c7963268932930000b88d116800015013f10016f7eb7fc1141680d52c32934480d500000f2c327c7eb7fc8af00401382287067186e2b64c72be7cf22180e80189568c68e00c58e29376882c77613930f4dc4a016b6744cc850293000822, 0x21d2d45d207031552b1c089221c3262c06744380612d800068c68e80f00c58e84d28428d1f576877630f2ab4c64a01852d400068c68e00c58e11b5511855082590dd8652ab0002ba80181080e00c58e4c555028b11531532773b82c73d4a31c0, 0x42532bb87011e5f015303f2218923001f88651db5748b73262e00007391f81f800001312980180e0d55547c618888556b10013f1508226d47fa7f913b8af81080f80500f00c58e84d16844827c0048708958b567111e03f0842ba169114293, 0x81080f80500f00c8708958b520367111e44827c03f0842bb0272ba1694f75f02d40f206657443844282c3153271471a86400a62d80002d801312980180e0d55547c618888556b1008226d48af68c7fa7f980f80500f00c58e84d0b850244827c, 0x8956714a60d50000d50131297fa7f913b8af80181080e56b5544cf18810f4b00042c325e0000131298228af80180e0d556b5541882d80046f525e5740d50002e02d801312980180e0d55547c618888556b10013f1508228af68c68e7fa7f913b, 0x85828b85914c4c373c85a16677a2e384924c17b75276c3dd01d3c542d4020de1987761286734a332804662d6723588922e000000c6744081de2595512d800016817f25e0000131298227fa7f913b8af80181080e0d525e16f7ce4b02c3004870, 0x5084a02d41671145d221d3154a350e0dd0d50000131297ce7fc7eb16f0d58226d48af68c68e7fa7f913b80181080f80580e00f00c58e87089567182f86e4a61772b615013f11444827c4c71800cc7cf6035084a050519732319919a03f3272d8, 0x1507c61141172e05084a032750e4a30dd2f30007c27e758b5d67c52e000080181080f80580e00f00c58e84d0137f97fa8af13b68e68c1290d525e44827c0041800cc8708952e08b615356b88555411e0ef2b618803f0844a62ba7e029316913f, 0x28b8ba85914c86085a1662842e324c4cc4ca3dd15c14773b19800027c44852b00c1991970cc18080f80558e84d4b752029440885828b85914c86041673c85a16677a2e384924c17b7521eb3dd01d4023ec0de1981286732d737431762d198000, 0x8b511e10f1887c686a4cf1501985d255028d1f52841673ec2f34ca4a07b819800080f80511b0dd5085c22ba2f300013f1507c618825e27c0cc1804486d480f80500c58e84d19732319952b3158922f31690847c21982ba1b587c6084082c8858, 0x18080181080e4c555028b1121972d82f800011768e25e27c18044880f00c58e84d1390dd8601662841672ab3ec06785883e40414c75276540284a1282f400025e27c09968c0cc68e00f18044880e80189587081000c58e84d01356b885554, 0x82f6715d886a7c67b71148b25524a61177e01e55204a02f42f816730e19800073b00c58e73d15f15c82c7c61177b755225e27c18044882280f84d16628428d3e155e5d27522c82591973274024088c050e32b8583156735b236e32835862d30e, 0x1147b77c668568c68e16f82284d28428d2bd55e50261b2590d207086586485643785883e40484412e84722271403e43177a71517b0394b225e00080e8018958708220d581080f80500f00c58e84d25e44827c09968e68c0cc19816f7eb7fc7ce, 0x43177a68d75220873571517b37067309a2bd0396294a902344143f0bc05a05b07a2f44cc62d67a3612f80001c06816803662f40003d405b05b0003d005a05a0004594370d22bd0003d009a09a00073b00f00c58e73d15f7eb7fc80e0d57ce5d8, 0x86584d32583e42e40420873676884420a32c00000c58e8468457a23fa41e7341e630e3250003ee3ce10c7ad30e00073b00f00c58e73d15f15c82c7e027c44801386e80e0d55d868e80181084d06785885914c84584412e8470de3e171f71403e, 0x8101144a61e580f52082f86a13b17727c44801386e68568c68e1986d400f00c58e82c73d25e2f83323454c55500d23273268211c02dd25e00068c68e00c58e84d2bb22155e8921df29486534500000c58e84d32c4081df25955e33200000c58e, 0x25e0000dd00c11b13980181080e58e84d0fc5d52bb2594c58658641f585850285914c2f885a40484975212840233200058e1da40885885914c84585a3dd2492f800080e0d57ce5d87c67fc8017b78b21177eb5527e08958228706714a080516f, 0x1851c155e89228416b2214c55502c025e0008228707ce67116f81080e8018957eb7fc0d55d81144a61e57c67b78b25527e011782f17727c44886a68568c68e19880f80500f00c58e5204a025e11b0dd3327687763ec30f3122ab2d88658511de, 0x68c27c4488958708b586a18815311e1980d500f00c1141178632e013b5f05382ea0f22d46748605742213268b711400019880e8018958708226d40d581000f00c58e84d01368516f7eb7fc7ce82f68e68c6715d886e7c67b71148b25524a625e, 0x1db2c044143f45607904a0780364364cc6d76da2d40a65486911c11140006dc6802d400000c06d0438ba4590362c000018500c32352b5d56088928b71c13265386742ea15300080181001325e56b10f4cf15088513f80e5547c64f7100203099, 0x1c152b89215300080181001325e56b10f4cf15088513f80e5547c620309968c00f1854f710068e27c4488958708b586a18811e1988226d40d580f80500c58e84d1141690847c215357461b28d1f514713911b76877660830f3126748518503ec, 0xfd5104702e80010003d03d400100100000c58e84d3fa84001921e0863ce51b10e0a20a200031200c58e84d42e40b1eb0eb1a53c935470870e3fa71a70d77d70c21e10e0a251b3450004364af0a20a200087426442e7180181ac33200053861b, 0x5d0001d23543fa42933924979f7a10190007c21f400c58e84d1f577676831233228d80181080f1db2c044143f45604a34508577812b1eb41000184677a0a22ad14c00100000c58e84d1eb4364563127370a27a70812ad01978070d73305d001, 0x3d00b90b90004f727c44880f00c58e84d1f428d1f514713911b7687765d56085513122ba1693327bc0013ec86579642e41d40b8500192660a27a735408171387870d7970010003fa2491e63397a105d0a20004177167433d200c75172235674b, 0x15300080181001325e56b10f4cf10013f15020309968c68e27c44880e8958708b586a5547c618811e8851988226d40d500f00c1854f711416b15300157407032352b5d56088928b72ea0f22eb2ba2931c132643882c1f80b91472c0433114000, 0x2512bb58a78578741a7948330fc73b75015c71179a29300000c31532307080181080f80580e58e1532bb2c84c52938ba11528b5d65c287c82c8638652f116927b1f44584590a01530001064fa1f400052b80f5d56082ea2ba8b7508326294408, 0x8958708b586a5547c618811e8851988226d40d580f00f00c58e57432352b3158921535385027cc1e54b75082940d227b8608658642932c085832785950e73c85a77a74940417b75201d4021a71530001f885814c2c00005d67c25527ba7bf608, 0x7cc61b1e513b1db4b750807052b7c227a0d28658644368582f885914c40441673c85a7522221ec77a8494023dd17b76c12832b0de0693c54ae82c2d76730ad37467a2e800011480181001325e56b10f4cf10013f15020309968c68e27c44880e, 0x1141532842e828d1f576877630f31234511b2f33ec86579687c42e2ba8515080012590010004ca4a07b834500015311480181001325e56b10f4cf10013f15020309968c27c44880e8958708b586a5541881988220d580f00f00c58e84d538502, 0x1480000016516d680181080e00f00c0134480046857d42c71488857c628d1104cf14415013f4f71480000b81f311400082280181080f80580e00f00c58e84d01387089519825e56b8855548b511e20310f1887c686a4480994cf68e68c15013f, 0x8651530002b62b25d214800080100f01300165114815319844827c00452b6855740010006516d66d400c0090b816868e68c6f76f62ee7c92bb22121f82c08c2eb5d919800000165180180e00f0132a054d0042211681530000011140041482a0, 0x71810466521f37d3fa66420019800035435742e21f00027c20120b6653dd37d1036641980000018986d60078a727c44880e8016f38958705ea67081000f00c58e01331810f06d52b1dd86e1fe86a2b214855060328d2db1890364a64560e325f, 0x86585885914c41685a25e2e337d2226952a000000921f22e28729d28f7ec5d87e17f37d65c225e00044867337e6646632a721f00027c00f00189880101380e15354d2b256b0075ea6700d581000c58e84d00d4f25d81ff76877630f312198086, 0x7b14c61981334ca2a00007d21187e082e19800080e8010016f38958705ea6700d581000f00c58e84d01327c89815356b54d0212b21981890362a04565504c525f1e328b86515300000727c4485ea67000c58e84d18903645625f1e389e864, 0x3510f886a4dc8c60010005012f319a14082e4dc3510001065e72f30000138010016f315320356b00f00c58e84d5ea67000968e23080e0d554d2b18d11c45d47d886021b56787d7dc8892b668c8051892c82a011b82c1ff61653886a1e55012e8, 0x2030000010175b17b87e76a021b31b5057bc15a19a7b658b1530006fa2b65fe0d500000f00c58e84d01380e8058108010d50015ea6f367087015300920368e56b54d2302b62b18d18891c45d47d87dc86021b87d5673232e84f25d81ff82c11b, 0x8f65270512eb8242030003d40510510006a07c20017f92c586a7bb01358661624e8f754d6fc8c45cf0077b621b15a2e80000017f92c586a7bb0f800f00c58e20301761689e2030004dc7e000f00c01331810f55243e6fc06d6d6898313873603, 0x7b120303007668c8c45d88f73514dc0177e031857a2030007e67e38c47b86a02e889531810f1844a05c27e035100000f00c58e84d2307b10017f92c586a7bb0f80134452037b87c22e810f19443e8f206d6d68e589800931326c68c5895bc185, 0x58e84d2300017f92c586a7bb0f80132036fa2b65d85fe8691ff10f1944bf3516a04c28193457e318568c3cd0005fe10f00f00c0134dc8197e07bf4ed57a15207643e06d6d65dd8987c931360335100000f00c58e84d2300017f92c57bb0f8862, 0x3d100019410f3187bb0f83d18620017f92c586a00f00c58e84d5d88f71ff76877630f3d38c98c524e4ed3d300031811719400100f0072ab31326c5bc3d30000017f92c586a7bb6fa2b65d85fe8f710f4ed8c500731386b24b15a3d100000f00c, 0x7c100158624e5fe5ce8c43cd0000017f92c586a00f00c58e84d0132303cd11b3d158661624e8f754a0172e82e80003cd1473d100f00c11b58e84d2300017f92c586a7bb0f83181941175513d36fc8c48ee86368c00726c1853135275bc0fc8f6, 0x1178637b15067be3d10000012c500f00c58e84d5d86038f71ff5bc76877625326e30f8653d100069668e00100f00c0137c17c07d53cd31810f19406d1841fe50024e2de5c22ba7e04330796860324c07c25065d97e33cd0003d00320320007d5, 0x1ff15382c2e83cd0000017f986a2c52e868e6ad6963cd3d15866160cf24e8f75fe0176fc8c47c25cf4e57e02e800086a7f90010131943d18ee24a8de1dd3d100000927c4480017f92c589852b10f3187bb0f801324e0db2de3d16fa6fc8c48be, 0x24e5fe6fa6fc8c48b47c25f07c17be1d33d800000c58e84d2ba7e07b64c75d31692268943d30fc2eb4f13d50007fa7f95f05401853d30006ea12f12f0008b35d00ef3d100000100f00c58e84d01361658624e8b454c7c27eb8f75ea6ad670007, 0x7c28632a01187c37e21173353dc0008c46fc6fa5f07be0fa55e3de7b83e20008c46fc6fa5f07be7bc4c619846e3de0003db8b34bf1af7b87c27c37be5403dc0000db3db3188b37b87e75087da7c354a3db0001dc8cb4e53db00067d6dc3d9000, 0x8164c719a0731524366861b53e20005f04c67cf7c37e23353e300068e00944800c7c07d51dc58c19a0732ba7e03276f943a6867e30325f03e20003d800100f0135860ef5d86fa6fc8c43dc7c17d584f5d58631183dc0008c46fc6fa3dc17e3e2, 0x8cc6034f20ef3231473e34c65d51183e30007e37e63357e82ba3e300000103d00f00c58e84d68e0096ad44827c8986d76da3d85b189e3d92263dc7fa7f869e81d84f5fe8952b62b200d8cc6034f20ef0701408623e23e37e37e63357b87cf2ba, 0x11b1478c543f7bd20207805a6743e30007c181d0575860ef04643e3eb00016900927c44800f00c5d85fe7fa81d2b62b26033233e45f02797e32ba3413e60007cf7d07bc3e400000927c4483d800f00c3dc7fa7f869e81d84f5fe8952b62b200d, 0x103d00f00c58e0137fa7bf7c22ee01789e61661b0ef7b64ca56711b3f500000f00c58e84d2e83e223000103d0130096ad3d844827c8985b16d66d78f689e6da3e369f2266dc6763e66fa7736fc8c43eb84f7fa7bf7c25865554c80ef04617e, 0x7c927c0072be82d6bc3fd0007c27e77b87c47c55053fb0002e83e200f00c58e84d23000103d3e30073f50138f689e5d86166fa7732da0ef61b7d87dc7b65033215cd7de7c727e0d319a4c35052267b856707611b32343e8240468e53f8000, 0x79686486585814c73c85a77a2e32647523df4021284060005cd4dc4c313a4030007b87e73fb21b7bc7d34004c30f37d85d34000007b800f00c0133fd2b12e05fe5d019a0ef3fe11b0fc54a5401854000004bf1850302cb54043e3020468fc3fe, 0xef5d343e3230468248e54060000d55cd00f00c01356711b0761532a04038624dc4451851f313a5d33234066fc3218b40738c68240ef8e543e0464030000d500f00c58e0135fe8954f224e1528c60ef43e0468e51c082415107311750850e290, 0x89f8a36c78ce40316987d2263e45d68b454b17d4065848c627e4f74ca18543907212f2cb4c540300000c07658e0726d70218244542904113238fb0720008246c96da6dc4110004071e229e56f8ea0720720008645b540700000f00c0760132da, 0x5d32eb04c5f03d31852cb1b40724360720002e800103d3e30073e200f00c58e84d2303f51533f889e8f668c0134004033fd2b154b3e20002e83e200f00c58e84d23000103d3e30073f50d55cd01368c1538f689e3f840056711b07669e7f81e3, 0x5678c629073b73d4ca86486585615f15c8583e18427524023d50001338b40015867f87fa7f924a01300f00c58e03d01789e3d117d5ea67084d1e38f60d56ad68e00723089f2b112f8a36c78ce3d53e25675d658419a27e86287d2264c54f1323, 0x1e240000000f00c58e00103d15389e5d02b124e5ea6708f60d53e25cd58427e3f85d35017dc3f80000f32eb4f13f80001697ba01369e56b7fa00f00c58e00103d7f96ad00715389e5d017d24e8f20725ea67084d1e30d55f03d31852ba5043e2, 0x720005cd5848623d500001369e56b7fa00f00c58e00103d7f96ad00715389e5d017d24e8f20722b15ea67084d1e38f62307f80d57ba1692263d53f82ba7e07b64fe4ca5d36030fc2eb73b73d82415c6d74008288651e229e4cc0720004074d3, 0x7f903d5ea6700d500f00c58e84d68c0098cc81d44827c89822684f6d73e66da3d93cd0000010133cd69e07256b68e03d6ad0720000d500100f00c58e0137f97fa69e56b03d6ad00715389e5d024e17d2b18f20723d57e07b64c75d31181f354e, 0x6866c066225d3a93e60000ef86a2ba7e04a06f91dc19a3cd00000100f00c58e84d01307268c0090995ea6703cd61658624e3d854c2e81ff82c07200068c00909900100f00c58e0137f97fa69e81d3d856b84f5b189589e3cd3cd0000015867fa, 0x16922661b8cd3d93233eb7bd5d57e03271181f43dc00068c00944827c0998986d76da5ea67007286a3d882d0ef0d500f00c01356b54c69f6a08a98d517d0212b255e00d6037e37e60704543cd5675527d507611819a3353d90734361b56be2ff, 0x7fa7f869e81d15f15c84f5f05fe89500d7e37e62b24c54543cd6032795cd5d607007619a3d90734361663e124222266327900068c00944827c0998986d76da5ea6706d600107286a3d85b10d500f00c58e84d0133e38f78f65d83dc2dd8c47ba, 0x3dc29d00727e3e32da1695875017dc3e30000d57d07e73e37e93e30000d51c97d07e727e0725522da7b65873e30000096ad0993dc00007286a0d500100f00c58e84d68c0093d844827c0998985b15ea6d66d76706da3e63e38f63dc73b73d046, 0x2da7fa3f517d2b15d25d873b73d7d87dc7b677315c5675383231704f182459d6d78e54d304603a4573f500024e3f85d086a3f800024e31b26c5fe5d06fc2da8b45872e07b63f80006fc3e45d87fa3e60000d50011c97d07b97e70722790177e9, 0x3f56ad3d82795b13e68f73d800000101369f56b03d7bb0073f50171537c23f500000101369f56b03d1697bb3e30d58f73e60843f57c23f500000101369f56b03d0078f73f85ea67000f8f600c58e84d68e2302261697bb3e30d50720843d10ef, 0x3f406983e4041791f900011768e00c58e84d1398122182ab06785885914c73c85a77a2e324c26475284a4021284000000d53d81173e30133dc8be2796fc5fe24e17d3f58cc0ff7e27c00ef3453f80005205081af3f50000010137bb69f56b03d, 0x3963a862e67b36940700068c68e00f00c58e84d0132322181df1fa4d05d52902bb2cb8656034c428b40600029d69f6d468c68e00c58e84d11b0dd4002212bb8925515d52321fa7687763ec1f93122d885140300076800c30f1f977618c72584e, 0xc8407a242b41800000f2bb2cb60341300000f00c58e73d73b15c15f82c27c44801356b6a069f68c4065515672bb2cb2596032d732685656c3e13b175267340232b40600037d36e37462d67a4076613b14133b100036e39d67a62d897413000, 0x5f029030586561b2ef40600000f00c68e32358e73d73b15c15f82c68c0010136fc6032be2d74cc2902535892dd8ba2913254197781a53c979906a76242142100000c58e79e84240b85c42100000c58e84d4187a70817b02ad0693f2179419000, 0x67307a35862d42800027c44869f6a088642d00000c58e73d73b15c15f3e175286586411640270d79f4280005515d51fa42400000f00c58e73d73b15c82c27c4480e101356b6a069f69e6d468c68e84d89240632341342155e2321df1fa4cc4d0, 0x106f01356b69f1176a069e82754c68c68e00f00c58e84d4a050840382c4066d62210212dd43f0b23234242594282b58564c431a0d242800000c58e73d73b15c15f3e175282c27c44868c68e8c042886586481285840242d14c79f32b0de70d, 0x4304034ca23316b16c1df5153ec8658642dd04642444032361b14805e56c4300003d005e05e00068c18544868e00c58e84d73b82c73d15f15c42419c3234088568583e114c75240284233f4ca68d21829254e6ac2214d043000027c44829d0e1, 0x11728729d0ff4280cc00f18544882768e00c58e84d43027a7dd44b2a055140340632328d22154e40600023316c1df5153ec2dd44b00068c00f18500103d24e06f17727c44801356b69f11e11717d28729d0ff86a0e169e81b6a068e00c58e84d, 0x4cc1be2be8e14c759d46500029d68e00c58e84d40054f82c32342444e0006a069f69e68e00f00c01355155e11b3236fc82c5d86033052212be5a12d72eb25380243000000103d01354c24e06f17727c68c0d511e17d56b6a001769e81b86a69f, 0x82c7763ec30f3124084108501eb0eb3e146e00000f00c58e84d4241fa3235a161b30546e00068c0cc00f18529d2870e169f11769e8276d468e00c58e84d01343021816b44e2210278924651371498e14381b803a5055d830544e0006a069f4d0, 0x21846e54f4c432311542482c40600000f00c58e84d68e16c68c16b0cc18501356b69f69e54c22146e46547767456c2ea1be5a18e130559d5d88636fc46e00068c18568e00c58e84d85019c77642447700069f69e00f00c58e84d80225346e768, 0x77883642c7527a172346e00000c58e84d5ac4245515d52902911f940886444e0006fa6fc4c355211842800068c68e0d500100f00c58e84d01303d56b54c11e69e69f6a024e17d11701706f81b0e128729d86a1770ff44827c42818540644e4ca, 0x5d27d927e0d37b64c44c30ff42859d5d847f4a05080da06f0005d26a069f69e68c68e00c58e84d18544e19c32319d4794ca23353c4f510247f00068c68e00c58e14714573b82c73d15f46e85885984584240440275247900000c67489384579e, 0x4a58b36a02e021b7b68f55870e600011724e17d2b15d27b65521fd4a50003f840600706f3e30016fc7c95fe60324e7b65b103f8f75d80e60004065ea6700070d500100f01356b54c82769e69f6a024e17d2b111701706f81b0e686a2da231227, 0x1e28648564a70001064eb3f80007f87733d81851be4bf4a63f83d800068c18555119c4793f80007f86fc77300c58e5083450da29020286486583e85882840414c8fb7527652bb4023dd5518423d80000d50133d83f84060070e607286a0ef2da, 0x3dc5d66a023a68e0077e07b62302da21b54e61b8f57f83d81af3d38940fc73b73d3f815f15c04644103a4a74d654a2bb5770f03fa41e83b7347264e100000c58e4af0f03fa41e83b7347264d60003e175200c58e46e4028588424af00000c58e, 0x83b7347264eb00068c00c58e8fb8642bb4795514eb00000c58e18555119c46e8588598458424044027524ea00054e5d31f34e60000e600131b5b12875ea6701877ba7d23e30d500f00c58e84d0135fe54c6fc8f78f61e30722798633d186a0ef, 0x3e34ea4eb4ea0000d51170da4065ea67006f00f00c58e84d1e368e14782c1ff73d23000789f8a36c78ce0010135081af17d5205fe5d07d26fc0ef2da8633d15d66a023a21b7e07b68f53f854e61b0467f844103a4eb1e22886c95770f03fa41e, 0x2a018550829086486556983e40285803241684741d7a979f33f84477a25b1d248417b5452d30630000e67ba00131b5b12870070d506f8f74e12b14e67d87d27b68236fc5d87f84f27f900f00c58e5ea6703e273d73b15c15f8f684d68e23068c, 0x630004e117d0e600131b5b12875ea6701877ba7d23e30d500f00c58e84d01368e68c06f0072308f78f61e32b14e67d87b64c38231f321b3e22278886fc57a73b73d4a75d807615f15c3e17f97fa7f875220819f4f53df0ef06330244188f4ea, 0x44827c0998982795ea6d77cf7d06fc6706da5fe00d24e17d0212b24556030320706766dc0734361970584c369f88322605800027c44800c58e84d16667483e85840414c22273c69577a0580580000d53e30e67ba31b1874e117d0638be8ca508, 0x7c780306f0000584060070010171537c201700005868e00f00c58e84d4065ea67069f0638832302267ba7bb00719a1180d50137d87dc7b63e282c1ff3e60722da5017c727e4f13235677b87c27bc06f00006319a1180d500f00c58e84d0093dc, 0x84d0171e38f68f768e23006f00768c06319a1180d50133fd2b10728635fe3d10ef2da7b86a021b61b3d33fe0fc73b73d4a715f15c4d654a2bb2cb5770f03fa41e83b7347260e60000584060070637bb7ba69f88306f0178f73e60722da5d317f, 0x85884483e84777a17b01d1a768e19a1180763234af4ad44507327900015c15f3e100c58e84d0e68480817b00ee0693f217915300000c58e3fa41e83b7347260e60000584060178f70070e66035d36fc2da0720720000584065ea67000f00c58e, 0xf00c58e84d4065ea6702300631180d506f86200768c19a0010130178f61e30727d87dc7b63e273b73d4a715c1532795677b87c26a021b5054c331b7c72b13d55fe54a2da7732cb2bb5034da7f801700000c58e73d73b15c15f3e175240246e, 0x6300000101300400705803d6a056b0580000010040070177ec7b75b18b40580000010130d506311805840600706f01756b54c69e24e2b15862da2272314c37d90170000584065ea67000f00c58e84d0177f986a2e861682c1ff01700005868e, 0x6f3156f544831306f00000f22168c68e00100c58e84d01305817f7c97c77d87b606354b6f77b87e77c26a00172e17bc7d35cf56b54d3fb1772da7735ea5036701892c87f823051a5fb4b04c625f1e347986406f00068c68e6d600c7c97b6316, 0x6ad6702303d92263167bf7c28634c01330d50008c46fc84f5d986a3160008c46fc6fa55554a7c27d584f7b12790000090010137c17be81d4bf0720ef0cf5860d500027c44800100f0136516f30042b252b2c556b54c7b782b0720006d600f00c, 0x2816954082868594160ba0006d65ea27c4486646733bc37e35a6654266633594f363f3c201437505a0b562e4083712ad2a362b4900ba71770d05a0003d00b50b50007e37da54a27900000f00c58e84d01356b54d6fa6fc8c40d52797c85ea6f3, 0x4665d10ef2de0db8b37cf2cf6be6766c06dc25d2793d15067c14ca7e05673232ff6866623a90720000ef0995ea67001727c00100f00c58e0137bf4ca7d55673cd1af52031b5b125f2898648658580452db14c43f50305a0ba3d100027c14c37d, 0x7c60d515d00001719400186a8b815d0e12c20d500065100909989807200006f00907244806f00000f00c6d63156d700927c2b26da0d569e07207200000f07227c44852b0170995ea1890366703dc82d6d76da2b202718000c0136f86a08a98d5, 0x7ec1887c68b85f05514241f91f82d867451a16b1e550850531b15d0007eb6a08857e77b87c27bc6d489200f07268c2bb18068e65100100c58e84d8270d55543fb42403a5f05511f945a1f83dc00027c44852b8b73263d50007eb6a08856082e0, 0x130173e210f52b5d54d02fc3e30000136fa2b65d82f93e20001884374b20390390000011000e158d3dc0006ea6ee01201200006f65107205819400f00c82568c27c2bb18068e44832307000700158e84d7b87e77c26a07eb7bc88515d3d53dc, 0x24c3dd79001271420a40b28676c71d43117b28b27c02718001358d2c53dc0393e36512b252b54c01200027c44800f00c09968e68c3232bb3e33e30000012c511e3dc00f00c58e06785885914c85a2e324c3dd73c77a26475240279015c27c448, 0x14c85985a73c77a2642e375240232b67327c03909901768e68c31852b31732336e89262d3003286210390007fa7f927c44800f6510042b252b81d5fe84f03900000106744800f00c58e85814c85985a73c77a2642e375240232b6730ba8b8849, 0x137f97fa69e0396510042b252b81d54d84f0390000397b77c669e7fa7f96d444800f00c06758e85814c85985a73c77a2642e375240232b67327c0998b268e68c5d63232bb36e3285d562d3003588920390007fa7f96d444800f00c06758e858, 0x1e51c10123177fa30558d31700068c2bb5d518068e3173285517ba3170004595014580362eb8ba1a80a032800018068c68e00c58e84d1fa1f91a81f84086744591de0365088ba1c90a045831700006f07200727c1f801203901200027c44800f, 0x100c58e84d7fa30558d5d829d03a45a2532c01f885885985a73c4162e377a1eb75226417b50e40201d1a73fe0007e015d06f65107205810f0134c02b67e924e00f00c3d54483272ba0076d489219482531568e32307027c68c0017ec188511, 0x65105819410f00f00c82544831568c27c2bb18068e3230700010132ba7e03273d54c02b624e7e95d53178273fe01245a03a55469f80255e2ea23267401200000f27c18006f07200768c6511f80122ea0393e328729d5385051b801200000f180, 0xd569e69f8b73dc3e25d85514243053e32327687768156743128508514d03ec0d41df50801200006f65107205810f00f00c82568c27c2bb68e4483230070130123176087c57c63e203f0120007d07e72d96082b631700015d06f0720076d4892, 0x15d0122c51e17fc16f7f97f869e0390415118bb7731c14c22b65514242307687768ba31222f6743d58513173ec5081df01200006f0720076d489265105819410f00f00c82568c27c2bb68e44832300158e84d0130127cf7d06fc7b78852be127, 0x1231317f7c97c72b17d87b601754b7b87e77c26a02e17bc5cf56b54d3fb7d31772da7735ea5036701892c87f823051a5fb4b04c625f1e347986401200006f07268c68e65100100f00c58e84d01344827c0070583232bb6d431582510f194892, 0x6f301355506f86a7b15d90fc73b73d4a715c15f1534af06f0007b87e77bc5ea67000f00c58e84d68e2301e38f66f32e07d35f03184c60170fc25f73b73d4a786415c15f4af06f0007fa2ee58903900000100f00c58e84d01306f65107268e68c, 0xc58e84d68e2301e38f768c2c82bb01731818d5d67f92e85895d873b73d4a71f32cb1535771270005ea67000f00c58e84d1e38f66f368c68e06f2c80173185d62032e873b73d4a715c15f1534af06f0005ea67000f00c58e84d68e2301e38f6, 0x68e7c900f00c58e84d0138f71e323006f7c56fa12725f2c82c48645556c96a05b954d31806f0000130175d831810f03f2de1270006f32b10120017c70395bc7c900906f1275fb60831806f0000097c90120017c75bc0396f32b106f5ea67000f, 0x7c754f2030006fa7c50010395bc00968c68e00f00c58e84d01331810f1942de03f58b58986a1f35d95746f86a01e05552fc2fd23382c5e406d1645c229129086515d00054b54d6a012700000989f8a36c78ce6f32b15ea6700120017c75bc68c, 0xc58e73b82c73d15f4197781a53c935406a85c40b3fe0005ea6706f310235114735100068c68e00c58e84d2332328eb8fc06d43211b47973b73d15f4191a531d70870233e4613e300000c58e8648655b92f52e80000170013132da5897de, 0x61031d4068eb4840005ea6706973e340600068e68c39739c68d3e300000c58e84546e8583510006a07bb0f87c56f331801310f2de03f6fa5d81947c45ea6700015bc68c68e00f00c58e2e82900e25c245b02a8e94d46ce3e335173d3fe325325, 0x58e0137c47c56fa12731810f15d2de2c81850302bb03f58b5545d82034c18d35890f87bb1f33252910e35c245b73b82c73d02a15c15f2fd8e94d46ce3514847a733d68d0e439769715d0006f319468c00f00c58e3fa41e73487410e10333e52a]
private def sub_c_0_5 : List Nat := [0x32500015d54d20300069e6a02318d38b41f32da8cf15d0006f32b10120017c70397c917f01306f15d20380258956b7f93185d606f0001f32da5745cf26731820300006f00989f8a36c78ce6f32b15ea6700120017c70395bc68c68e7c900f00c, 0x2ba0132de4fe7e04c000f00c58e84d23a6a083e67440485875224220814c40262940b41d85a73c76579f79071f84977a3dd70d15f12870417b71d70b3f806d31e43307a52c2774a452e0bc1894765d82d507a00000f4a71708f952d2c87735d8, 0x7c94c021b6a07c70392de7bc00968c58986d7f85874c231b3d82030007e02ba6f30010395bc00968c0137c47c56fa20310f2de4c05056a021b7f986a0bc5740bc0006f319410f7e05ea67000f00c58e84d8f78f61e35d832525f07a8640bc000, 0x4844ad2394a720206d8f91471850304324840007eb5ea67023923a1c023900000c6748285772bb2ea5d94ad0007f87f95ea67084d1e38641e22905a12eb30251d7961717aa4a60e23d88480817b02ad70d3cf7974840003fa41e7343d80002b1, 0x120017c70395bc00968c68e7c917f00f00c58e84d01310f1944c06a021b5748f78f61e32302032da48432507a86425f5d877352d1be4a05270fc73b73d15307a0006f319410f2de4fe31b5ea67000c58e84d1e38f64c06a07f97f85054c21e5, 0x7c70395bc00968c68e7c900f00c58e84d01307a01725f2c815d56b1e323020355554a4a77e711b7bc4bf4c613307a00068e84d1e323086486555554a83e8587e740441614c7bc7521ec4023dd8424bf4c613320300006f7e02ba6f32b15ea670, 0x2212bb54c4c111082c2dd2eb5d906f0000011770310310000120017c70395bc00968c68e7c900f00c58e84d0135ea6f36702b106f2ba7e00bc07a11819a31889401715d25f2c856b2031e32304a754a11b06f00006f2ba6f32b15ea670012001, 0xf6512b26d618044800c58e1428d58dc07a4ed4b08c311051a73d0ce2ce1951f82c08580d711167365435a15d00001356b54c07a0bc00082b7b707a00001200100f00c0130097c97c768e68c5bc03906f6d40b87ec0e11e10316516f76f66d6, 0x4840006f30014848b806f27c00f25300423844801257455432589184f81d2fb61b48400006f27c00f2530046f318044801228f8bc8bd7ec28729d81e5d83258d557448400000c58e84d1f51db76877686530f32500006f0040016f32388a427c, 0x73d2ce1951f82c08580d711167365435a0050000050048dd00500006f27c00f6512b20046f30010bc15d8854847ec7ed7c68b858d7fa81d8c715d0000126f306f00427c00f6512b20bc15d5746d618044800100c0134845bc8bd0e128d4c1110, 0x7347027083cf76820b08631230f40f4102b02ae83b40e05d0ce10a3c811100068e68b23623468d0ce00000f06f27c18044800100c58e0136516f30046d62b28a423815d7c82c57eb1e17fc7f97fa7f869e81d51a8ec84f00554d4ed4b01100ce, 0x506f09905819410f31800f27c68c2bb68e6d444801200100c58e84d0132c57eb1e17fc16f7f97fa7f85bc0412535118bb7731e54c22b62218921c154030086540827b5087d055e1fa7761117a73540817133fc70d3c683a0410007763fa, 0x2bb6d402718044800100c58e84d01389203a45a2531db3258648652c02f885885982840415d4163dc61b7521ec3054023dd5f07902fc15c4d021a00027c15d25378541a7a617c15d00015d78541a7a617c15d0001a627c21a85a2c017c85f15d, 0x30355148422d22d00004060a48400001204157400506f09905819410f6d427c44800100f00c58e84d01382755421a6d622106d4c12f90e188d5bc4352531db03a8646ae5ca21a0000415546fa0050d582701257488506f09905810f00f27c68c, 0x58e84d01304157421821a7ec7c68b85bc2531db3258648652c02f885885940415d41673c7521ec22271f84977a4023dd76c71d79012a12873543182c22d07684233f4bf43e68d22102306d06e36e0026732b300200071420868c68e5d561a1fa, 0x84878679318c26372506970d3c679f84474777879683e35717b84e71470972320a72d4094107b24e10003d03d46e74ad0006f06e921a0006a069f7d07b955e4a01fa0fc74f04100000506f09905810f31800f27c68c2bb68e44801200100c, 0xd358b4fa0001007ce6f871451f80251a04e1f31a04435cc0604ec0001007ce3057cd6f869e7146d05895c11f30f304e81144345a06003a4eb7f37d61a051a28729d58b4eb0005bc0837ec4eb0002a834e3c02ad3545ea4063493bc2a35cc4ea, 0x6a069f6f869e79f5384b04b11f32ee8d404e59d8193708157e944257202b4b100000968e7d87dc3234b12ed00000969f6f87147cd3057ce1004eb7b67d87dc4fa1187f327151f8024ec28729d7ec5a181c2ed68f2710003057cd8154ec7c727e, 0x5524b01188194c74b100069e8ad7ec5d86fc6fa29d2870e16a06f861b8d31f32ee8125a117f7e94b08194b10008ad29d2870e100968e69e1d27147f37d61a05c23372ed8d34b15c17c77de8122ed0004b180d17f8124b10007ec1e10e100968e, 0x72d20a79672a4097b24102a834e3c01267523df2ad3f200b82c4e184c00968e68c29a39c4ea2718ad28729d7ec2ed5d86fa6fc2cb55e1fa4b17cb1b852019c1f27e07ee7e92ee5a11f200069e8ad7ec5d86fc6fa0e16a069f6f84b17b67d87dc, 0x37137568a62e2f13762df35c6c16152ed3151f20006d668e6341d86bd6bf2ed0003702ff70d09c69f69e5895c11f537137568a62e67b37635c63b3696824780ab2710006a069f69e3547148487130813c671806978670d79379f74777817b709, 0x730006f069a6ec0150150005c151f1972710006f83547148487130813c671806978670d79379f74777817b70972d20a79672a4097b24102a834e3c01267523df2ad3f200b82c24c4e184c1f244827c1d16732833702ff3b027132619751f802, 0x67c0ab6840aa28c3924931430003d40aa0aa00070e3931430ab4500ab0006a039c0af68d4858a92df0003b070d09c6a06f832319732680245a1f50b907339c0af68d4858a907300009c6a069f79f68c8a957a57f1183764420a407367c6840ab, 0x49347838e14f0003b037e70d09c2836f806945a0b92df1432ed67c14f0ab67b0b900014f3a61bc14f00068c8a96a069f7864dd67e0f81187d21981bc44745807602b58a5517e61bc0006a069f0a43894832ed00037e09c28370e68867a376389, 0x45a14f0000690157c47c514f18102a45814f00039c6bc68d82d0b90003df13e37e70d09c28369f69e0697867930153b037587f0735891f52eb0b918021614f39c36f62d67a8970730006fa7c569f70d68c1424f614f02b02a67c14f00070d70e, 0x813c671806978670d79379f74777817b70972d20a79672a4097b24102a834e3c01267523df2ad3f200b73b10e3f382c24c12c4e184c1d244827c1d167328309c37e27113e0730b967614f28d58950319707300038969f6f814f47855a0a4181, 0x68e2ff82d3b06bd6896bf3766c11f200039c2a834e3c02ad08170d79f3547147133c670972a4090b968d3b000962d67a44827c1d167328337e14f6952718a41bc00037536f89714f0001f207300968c68d39c0730001f26f869e354714848713, 0x89736d21431f3675b86790cf24e23e4788b36fc14f00004060147800029a0b43a46462ed8e56d937066965d3bf39e64865036c39300070e27536b09448b2ed0003d40940940002ad35436a27331c5b82df00039c2a834e3c044827c1d1673370, 0x3be3983ab65f4833b26793aa00062e67b36848300063a6483aa3aa0003547147130813c671806977817b70972d20a79670d79f72a4097b24103c034e2a81d12ad3f21bc1f200968e3a439c3b062d67a14f6614072df6513933be397398648647, 0x47c0a30005c952419c4fa00065f64135f4ec0003b53b063a4eb0002ad3543493bc2a35cc4b10006ae6af48500029a0b43a43aa3936466432ed36c63964763a6483ac39300029a0b43a477875279f3976472ed6383aa21431f57039e65e69435d, 0x2ad3f20731bc1f200968e1d114f3934b165129a0b43a44ea39c7523df00b73b10e3f324c70e6693706d966a8e52ed63863f64939e66f09b37137889762e67b65a67a36d1354eb63a4ec1ca34734c2423864fa1c97b97e729d49a4cc5cc0a3136, 0x4fa65f3b21ca0003ab48367b6813824fa00064147c47c0006424eb62d39c3a163547c00039c6bc62d3b034700039c3956421ca0008483547147130813c671806978670d79379f74777817b70972d20a79672a4097b24103c034e2a84e112684c, 0x2ad3f21bc1f20094ea6d468e29a0b43a40733934856b14b10a33976b439e6406942ed3be6381ca1d836d3476410a300063a6383b23470006433983ab62e1d80001ca6423471d868d68e62d3b03c06496383e36b464a39e65e6943be39647c35d, 0x1ca3be14f21431f35d57065f3b567938e38b6590a300064963f3bf14f35d65f3b567938e38b6591ca00062c6413b514f00078684808170d79379f7474e13547133c612684c14f71471806977817b70972d20a79672a4097b24103c034e2a81d1, 0x6fc2cb8b37eb56b11f7f37d64d06083361d800078684808170d79379f74779635471806977817b7147133c670972d20a72a4097b24102ad3f21bc1f200968e29a0b43a439c0732a834e3c07524e112684c1d10a36d66d74262df2ed6d962d370, 0x6566683824b13960c267b6493971573ab39347456b0467d661556a7c23930002011e116f5074bd7f83930008483547147130813c671806978670d79379f74777817b70972d20a79672a4097b24102ad1262df36d3206515b81d50cf24e4786fa, 0x3e300068e6423c03e36b464a39e36b69447c3be3e30006706d44856b14bd00079635471808106977817b7147133c670972d20a70d79f72a4097b24102ad3f229a0b43a400b73b10e3f324c7526d66d72ed21431f36657082439e1d038b37035d, 0x3c670972d20a70d79f72a4097b24102ad3f23933e347c6466494b139300029a0b43a42ed36c8e565039e38d65d82437047c00068e79635471808106977817b7147133c670972d20a70d79f72a4097b24102ad3f23973aa3984fa4bd4b16383e3, 0x3f21bc1f200968e3a44ea39c0732a834e3c01d21267523df00b73b10e3f301582c24c4e184c67938e67a3b03932df36d3206515b81d50cf24e4786fa6fc2cb8b37b87e77c25f77bc1fa55f39300068e3a467979635471808106977817b714713, 0x72d20a79672a4097b24102ad3f21bc1f20094ea39c0732a834e3c03933b562d2df36d3206515b81d50cf24e4786fc8b37eb23e56b47e7d623e0000a384835471808106978670d79379f74777817b7147133c670972d20a79672a4097b24102ad, 0x2a10be3b949d3e30003d40be0be00071878677824c79300321431f3930030005b80cf24e4786fa6fc2cb8b35567c21fa5da5f086a39300000365035b39e65d6b43973aa4bd0030008483547147130813c671806978670d79379f74777817b709, 0x732ad3f21bc1f20094ea1d862d3b063168e29a0b43a41267523df00b73b10e82c24c4e184c23e65f0036d62ed21431f35d3935704ec39e66f00300065f29a0b43a478677875279f71800336c2154ec6383e31c031f35d57066f39e00300070e, 0x70972d20a72a4097b24102ad3f21bc1f200968e29a0b43a44ea0732a834e3c07521d80033bf3be2436492ed36c65064a39e34c58200300039c3c034e3547148487130813c671806978670d79379f74777817b70972d20a79672a4097b24102a8, 0x1c023e00062c3ae39c1d823e3e33ac64739662e89767b67a3653823b067f23e00070e1c063d3b013509567a44a89714e23e00062c62d3b014f3bf3be6492ed6d663964a3ac1d800078684808170d79379f74779635471806977817b7147133c6, 0x63982437900300070e28c0aa49a28c0003884073880004eb39c67a38800039c3a40b429a1d862c3bf3be3ae23e2ed64639689767b67a3823883b065863837a37766923e0003a462c3ae3be39c0b429a1d823e64663f39639e89764067a3ac3b0, 0xa378684808170d79379f74779635471806977817b7147133c670972d20a72a4097b24102ad3f21bc1f200968e29a0b43a439c2a834e3c01267523df00b73b12c00362c1d82df23e14f64164867a38838e3963896588973ba63867f2ed28c8e5, 0x65828c37b3796843840006466663933ae00064366135c3930006614854b16b123e66937037f66a6576583863880003976b469439e23e0003c064366136036d34e2a82df3a414f64164867a38e4854b13896586b137f6693976b469439e1d8000, 0x3a42a834e70e2df36d36062c1d838467a3b03bb3ad3893ae66938837037166a65a67b34c3860a95cc49a2871d80003d00a90a90003973aa23e4bd3890003a43c064336d62c66136034e2a82df29a08170d0b43893693883ae397667370656384, 0x3b03c064366129a08170d0b43a42a834e3844b13ae6666d737037f6678246683863ad6793840006492ed36c6d664a63962c14f3ac3840003c06436616d479635471808106977817b7147133c670972d20a70d79f72a4097b24102ad3f229a0b4, 0x70972d20a72a4097b24102ad3f224c7524e112684c70e39c1bc1f200968e4ea3a40b429a0a30036431d863162d3b038439723e3896944bd6d609339e6672ed37038848b1d547057021831357800300077875221531f5703880003d0093093000, 0x70e65162a6333b035a8e56da35c37563d14362e37639b3a66776646353648a41b167e5176dc31b0aa49314300068c00927c4263936330a300000927c6952718a407300007334e3c078684808170d79379f74779635471806977817b7147133c6, 0x68289700300068c0093c034e2a827c1d167308170d79f3547147133c670972a40900b73b2ad44837e28307313e09c10e3f370e0690a31433596d62df35a62b63637862e39b6493be1570c44511430003c068c0096730a313e44828337e09c27c, 0x6d44b16641430007130813c612678684870d79379f7477787523df35471471806917b70972a40979672d20a7b24102ad3f200b73b12c3c034e2a800368c00944827c1d167309c37e28307313e1433713702ff6963b037535a68a67b3760ab63b, 0x5020c40007863bc3bf1585ea6914514e48b007c7fc7eb7c85d87c67b72c755e14300000944837e08170d09c2ad7133c67093541d107313e1434262df3590c46491bc62e3783af63b07300037139b6361bc00070e3be1570c44510c400089263e, 0x78684870d79379f7477787523df35471471806917b70972a40979672d20a7b24102ad3f200b73b13e37d12c0094482830738a78af80181080f80580e37e09c10e70e4e14263590c463f2aa1436646498b031c4782b286028d5eb5d47ec188197, 0x68c00944837e08170d09c7133c612678684879379f7477787523df35471471806917b70972a40979672d20a7b24102ad3f200b73b12c37d13e0c489263e62a6336d437537037166462e68a67b3a73760ab68263b3690ab0007130813c6126, 0x4060e0ab00010601001000008170d79f3547148487133c671806978679374777817b70972a40979672d20a7b24102ad3f268c00944828337e1267523df00b73b12c07380e8108010ab6956d46ae6854e411f1448dd15013f8857c62c74f7073, 0x68c0094480030810693541d27867937137148483c671870d79f74777817b70972a1267523df40979672d20a7b24102ad3f200b73b10e3f301512c37e0736fe1d98a622e8a23525ea69501037d13e3756644f63bc2be0a33712bc0ab073000, 0x8108018af0ab18002745918919b4c95d81ff0c40000406070ab00037d6617130813c612678684870d79379f7477787523df35471471806917b70972a40979672d20a7b24102ad3f200b73b6d422e6ae8921d13588108016854e41581576490a3, 0x7937130813c612684870d79f7477787523df35471471806917b70972a40979672d20a7b24102ad3f200b82c73b4e184c68c00907367337d6610a35ea6706626750c21572a50c435242a6d614307300063363439714300028137d3293541d180e, 0x1f20003be3bf6496693581d80003520a31436d48921bc3be3bf6496693580a30006ae6921bc00068e5ea67000789f3963bc8a36976c73978ce62b6c93ab38267b14300000982d22e6736bc5ea67536e3743a839664162d62e36d0a3000003786, 0x68e3a43a168d38800038b38e6593840006d668e3547148487130813c671806978670d79379f74777817b70972d20a79672a4097b24104e112684c32936e3581d168d62d80e8013a414f0ab21431f2b254d2bc00066964935823e0006b66b7, 0x7b24102ad3f200b73b4e184c70e68e1436d46ae8926b06d66d76b16d96901d86923c16916b91f26b523e1582bc6733843886791ca3b22df36a27331c62b80e8108012954780b44e42b202148b7eb0ab21456a7b60a30003841ca67963b3b21ca, 0x36665f6793b22bc0003be3bf6492950002ad35436a27331c5ae1ca0006610730030a300982d6736bc36e37467a62d35840763e0a300084808170d78679379f7470030736610a37133c61267787523df35471471806917b70972a40979672d20a, 0x44837e2836956d48a422e6ae27180e8108016854e411f1448dd15013f8857c62c74f70a300068e1436d46ae8926b06d66d76b16d969037068d62b3a333d2983761ca2956923c13883b26916b967962c1f238e2bc4836b56836493af38900035d, 0x3596b162e6903756bc82d68e3896321d86923523883846793b53b262b63b29a27331c1ca2df19c80e50c47817d14400007300378684808170d79379f74779635471806977817b7147133c670972d20a72a4097b24102ad3f21266610a3389009, 0x67a3873816c965837765d65639f38c67b2df00075268e68b5ea67023d3463b93a969739568d3a433f58023d00024d1d23c92652650006e46e62710005ea1433bc00966414300036f37d2ad08170d79f3547147133c670972a4096ae8926b0426, 0x3c43ba62e36d5b310f1944495130fd1be1c654745f7c203439b1c600004056339b00068e68b3950c168d3a43972df36b27609663f48e3b339e39f2a662e67b65f36d38c36835d62d67937a37766e6593903890003d409609600064162c3ba3ad, 0x67a62d3873813696c968067b37165633322b57c3890007177023cf2b07163c712a3c41a73f110e2af5ea6d368e68b6703896973974f334b68d64165f6d50b336b27609635d48a29b2592911c66793668246d74833b364b3c034f2a95cb2a9000, 0x1c02a938968d6d53950b36974f334b64165f36b27609648a29b2592911c66794833ab64366135f1c600065301400923d1c071689f6c66c76c868e68b5ea6703a439733f6973953bc0c16436614ec2a638962c36b27609648e3890007523ba3ad, 0x39b00075201400968e68b5ea6706413994f362c6973ac3ad39567a68d38738133f68067f33322b57c2a900065310624d06b40b7171d27597023cf2b02507163c712a3c41a73f110e4012af7523f901400989f6c66c76c85ea6d368e68b67023d, 0x2b036d36c2786383a631d2915ad2780006386d627609648e3a600001400968e68b5ea67039b69765d63f39536b35b68d6d66d865f3a43706398243ac3866793a300001400968e5ea6703974f362b67765f36b3833646d66d8824639372379679, 0x68e68b3952497176d337b3bb67a62d38109735e6c947513621147d00a09e3c066e4070003d409e09e0003ae36b35d3666388246d73ae0006d664c6383c036435b64f67f3aa35e3ae0005ea6706776593973816973aa00064366135f35f0002af, 0x36b36c3873866d66d862e67a8243b764f09747513616047d4640981be4613330007525ea6703ac3ad67a38738168067f33322b57c22b00065300968e5ea68b39568d39e3a43bc89f6c66c76c835f3ae67940739f62e4070003bc35f23f0c1009, 0x37f65f3994f369739538168d67a3703ad65a67938645100068e5ea6703974f368d64165f4ec6d562e37b3b362b67736b3643836d66d867982437244a00010600968e5ea68b69739568d33f3a40c13bc4017173cf2af7166d36702a622b3a6679, 0x4ec62e37b3b33aa47869739738362b6dc36b6d66d86d96da36f0003b368e68b39538168d67a3a439e3b767966e36435d6386d64780005ea6703994f369739538167a6593ad38c67962c67b3923643b36dc65a6386da6d739200068e68b5ea670, 0x3aa00001400968e5ea68b44a69739568d39e3a436f6703aa64162c3bb37b67a3873816583aa00036b6d664c6393c064f39267936436765968237c3aa0003ac37b65f39200065301400989f6c66c76c868e68b5ea6706c937d36f45139264165f, 0x40764365f39f3332a622b3a66793aa36b3863706d66d88241c60000140095ea68e68b44a69739568d39f3a436f3aa3b362e67b4ec36c36562c6563ad38167a3aa0000140095ea68e68b44a69739568d39f3a43aa62e67b4ec36c36562c80a3ad, 0xdd29144910f5b336d64362e3ab22b00010642370b42025071671775224d1d201400968e68b5ea67075a06b7593fa40b7117027403c73cf3e112a2b02af24970c3c43e840e4011a70ce3f11c62a939b3a36973953bc0c123f68d3a433f39e278, 0x1400968e68b3952496d367036b27609663848e2912a60e34ec44c47510f2115ad2780007165ea67022b2a939b6973bc0c164366136c4ec3a62a622b0007165ea0140096d368e68b67023d1c038968d6d53950b36974f334b64136b27609648a, 0x1a73f171701400968e68b5ea36f44a6973950c168d3a439f33f38964162c3ad67a38738167f65838c37b67b36f0000140095ea68e68b44a69739568d39f3a46702786d66d86396383aa36c37f37062e65f8243923866793890005ea69723f3bc, 0x65301400968e68b89f6c66c76c838970c7163c41a73f17175ea6703950c168d3a439733f65d63f27837f35c3703716d66d865f82462e6393863926792780005ea6706413994f362c69765d3ad39537f67a3873816c965838900070c7163c4, 0x6d61c067964c3793c064f66e35e27800036b27609635d6383a66d72910e36d944c66c10f3c05ad66e35e36f00065301400989f6c66c76c868e68b5ea67036f3892786973974f368d62b67765f4ec6d536b38336462e6d66d882437b372679278, 0x3c064b2112760007165ea67039733f69763f3950c13b339f48e62e2910e336d44c5ad10f2a90001067173cf2b02af2494010140090ce70c7163c41a73f122b5ea6d368e68b6702782a939b3a36973950c123f68d3a433f39e39f33365f36f3ae, 0x67022b27823d1c02766413994f362c6973ba3ad39567a68d3873816c965837765d65639f38c67b22b00070c7163c41a73f12497175ea6d368e68b67036b2760962a968d6d53950b369748a4f334b0dd29165f44910f5b336d35e62e4716603b3, 0x10624d7523f91d22651c675c1c600010675226571725024d1d271675a1c641e3fa06b75940b7117027403c73e112a24970c3c422b4011a78292051c60006531067173cf2b070c7163c41a73f10140092494010ce2af89f6c66c76c868e68b5ea, 0x41c10822b70d70e7547191080007177193c77047021a97593f322b00010624d1d27523f92501c622b0427253c974826a7067161c600024d3f91d270d06970e1923c96a140a22b0001062507521c670d70e7163c941b72c7230864252071c6000, 0x2c82650000406002500000405fc23d00032031f64f6d664c3c022b00065301400989f6c66c76c868e68b5ea6706413994f362c6973ac3ad39567a68d3873810b429a6c968065828c67f6563771c60001061d224d1c63da3f774812a0863ea775, 0x23027664322b5b426524e0cf11b2502782c826a0000404e927800010610935571836c21563856d6d631f27600070d0b471824c26a36d36c21547063809326a00010639e10964339f22b5b426524e0cf1d511b2504bf2c826a0005b424e23d250, 0x70e3b33ba0bf63f49d36b2a11c027800010671410873510935570d70e3c971824c40571d0691ab7883e70681aa3ce20a3ca70972d72a7317b24102ad3f23ea0e83df73f5ea0140096d368e68b67039b3a36973953bc3492a368d39e26a235, 0x27836d36c21562d63f39e2a91c02a10be3b949d2a900063f35531f56d24265f35f35d3b339f48367b67938c37a37766e6593902a900001400968e68b5ea6703953bc68d6433a43970b429a27862e39f39d65d63f37036b35b6d66d866d6d9278, 0x64247439c09364b2af6613853826c96560c700039c70e0c939038c49e6592aa36e66c2af00036b35d4833663ab82435f6d73b364b39c2450c74870c70003d00c70c70001c635524c40570e01400968e68b5ea6703a43970b429a6973953bc349, 0x3c971824c40571d0691ab7881aa3ce20a3ca70972d72a7317b24102ad3f23ea0e83df1c673f01400989f6c66c76c868e68b5ea67006826a2a968d6d539533d6974f30c32a53a965f1c035d31f36b2145682372300c76793ba37762e67b36d4ec, 0x62e48367b36d21567968164256823721933338a64b2af0c92c149e7e47df2aa55c21900062e67b36233300065f39524c70d3ba37762e67b36d2154ec64256839c22f47409364b2af6613853826c965626a00065310671410873510935570d70e, 0x35f2193b32f42af2c182465b6d738064b66039c21900036b35d3666dd67937366039c64b6d76d96db2c100038a64b6d78246d96dd6db2af0006531061c65ea01400968e68b68d3956974f365f6d539b4fa35f6703a91c036b35d2a50c370e108, 0x6531060c771410873510935570d70e3c971824c40571d0691ab7881aa3ce20a3ca70972d72a7317b24102ad3f23ea0e83df1c673f01400989f6c66c76c868e68b5ea67068d6d539533d6974f30c32a539b3a965f6e21c035d6df31f36b26a4fa, 0x65f6843ad0bf49d7d07e75dc5612b601e00038139536d62d36c35570d70e31f56d22f22547048108e0a965b65a4ec28c3ad2a10be49d0be00065b68437c28c0003d408e08e0003e31c06c96802f436628c65865637726a00069c6ec01e01e000, 0x71d0691ab3ce70973f67001400968e39769734968b39572a7311aa20a72d7b24102ad3f229a0b43a478810e3ea0e83df1c689f6c66c76c86d32a92786a936d36c21501e62d3e31c031f56d22f47009304826a2256173810be48130835d08e0a9, 0x2ad3f21c63a339e5ea6703976972a373f3493bc68b3950b43a46d331f36b6380be6435b439f24e1d527325056d18a62e63b65f3bb3ae6790be00071824c36d21527609322f4700be0006531065ea10873510935570d70e3c971824c4057143ca, 0x39e0be6d61c064c63836c2b864339f22b3c02455b425064f0cf1d50bf65f18a56b12533a4c223d2cc01e0003ae35e67966e3790bf00010601400968e70d10873571470e3c971824c3ca71d0691093554051ab3ce70972a7311aa7b220a72d410, 0x3618936b6d664c33a56b7df17345e0be00010665370d10873571470e3c971824c3ca71d0691093554051ab3ce70972a7311aa7b220a72d4102ad3f21c673f7885ea0140096d368e68b67010e3ea0e83df0c72193a43976973bc3492a301e3a3, 0x2a368d3a439e39f22b3ae62e5b467924e26c37b2505bd1897dc51c0c700010665371472a7311c671820a72d4102ad10935573f24c4055ea0140096d368e68b6704f334c2426973953bc2a327868d6433a339f0c939e22b5b426524e1d554c56d, 0x72a7311c671820a72d4102ad10935573f24c4055ea0140096d368e68b6706430c72a927868d6976d529833d2a53a962e6e21c03ba3b36df31f36b35d2f42655ae2af32f31b5c50be0001066432ad1095ea0140096d368e68b39b3a3697395349, 0x69739534968d0b42a927663823009347001e0000140095ea67039b0c70c700035540570d68e68b3970c33a968d1c039533d31f5682301fa4746130460c700071472a7311c601400968e68b5ea0be3bc39669762e39b3ab0be0001060be65f714, 0x1e3563571ac40575e17a0863ce3c60ee7097263ef73f01e00010610873570d70e3c906901400968e68b5ea67071471810971d24c20a3551aa3ca4051ab3ce78870973f72a72d7317b24102ad3f21c601e3f43f318f0683e70be36d36c2150c7, 0x67012621a7523df00b6e84ad82c4e184c3953492a368d39e27164c6e301e3523474b121431f8108014d356b0cf6711ff06800010610870d06901e74875871410974c12b26b3ea15f10d7333e93df19218c10742201e00070d70e0691083c9735, 0x68d0c70001c06ba0096bb4486636b36bc62c6863720be00000307384808170d78679379f74735471806977817b7147133c670972d20a79672a4097b24102ad3f20a31446d45ea88700789f8a36c78ce6c96ca6cc6ce6cf68e37d14342664b651, 0x14364342664b88700789f8a36c78ce6c96ca6cc6ce6cf6380686974f30be4ec0680003c23b25ea6704f33a91c00be68e68b0c739768d39510836d4fa6426613a167938b36638e48368337837c6590be00062c63a3a136a64210800068e6d5397, 0x6616434ec0be66b37f09d37849633328365765866c38d09d0004f364b8ea0736616434ec0be0a30003ab38267b07300000378684808170d79379f74779635471806977817b7147133c670972d20a72a4097b24102ad3f20730a337d1446d45ea, 0x6cd09d00065c6f46d467027c00968e69739762b2a50c74f32611966c58a36c78ce00670e0a309d1573ab07362e0931094fa4831430730003a96806583833771251430006c965612500048f44d0cf10900065c6f46d46702a527c0090c74f370e, 0x1966c58a36c78ce65c67068c68e6974f30c739762b3a90736cf09d6ce6616434ec3888e90a364b1443b266c64c67962c2bc38e4836833b80730004ec3c166b64b35c1440006d63333b83ba67962c38e3666830a30003a86cf67b6ce3826c96cb, 0x66c37029a70d0b43a40a33a714463801e3473e33b26791733680a30001c06843661730003a737c3bb01e38467914400065c6f46d467027c00968e68c39568d39763f1966c58a36c78ce62d67a36d38164d3478e96cf6ce0a30006f46d427c009, 0x3f200b6e84ad73b24c12c4e184c06827c65c6f40096d468e68c6700733bc39534966164368d3a40b439763f39e2716e30a36d609336a62d3a701e3523b54b162c80121431f56b47023006800027c00968e65c68c39568d6f46d467039763f39e, 0x26170e6616433934ec36c09566b3c148f2756d664c0a300027c00968c68e65c3bc39539368d66b3a40b429a39e2ed6d664c0730000037130813c612678684870d79379f74779621a7787523df35471471806917b70972a40972d20a7b24102ad, 0x49e09d00027c65c6f41960096d46c568e68c6708a36c78ce0736972614f30c72a53970a309d1446d664c1c03a967718a18c63a3643a06790730001c064c3b418c0004f339b64118a00070e27536b09448f14400065c6f46d46700736972a54f3, 0x1570c41090c738809562e62c3a818c10900008170d79f74735263e8926d467036c6431570c40c73881aa1aa00036c63e8926d467063762e3973a83ab18c6776793641aa0006700090c46640c40005ea69763f65d3bc3930a300070e2aa0c83c1, 0x74777817b70972a4097967b272d20a4102ad3f264c09d0a30680738e56d96511267523df00b82c73b4e184c70e3522471aa10966164339337d09b09567348f26c49622332d5781090001aa08170d79f74735263e8926d46706517133c612c70e, 0x63e1267523df00b82c73b12c4e184c70e10965f64d35f32d2221570c41d907f4530c40003d407f07f00065f37e08170d79f3547187145780c480169e0075aa8d361f20104c4430c40000038926d408170d79f3547148487133c6718069786793, 0x70972a40979672d20a7b24102ad3f200b73b70e0c43bc66164336c1340954ec48f3521d524e4b186e0950000038926d408170d79f3547148487133c671806978679374777817b70972a4097967b272d20a4102ad3f264c09d0a30680738e56d9, 0x364c84808170d79f3547147133c671806978679374777817b70972a40972d20a7967b24102ad3f263e8926d41786700950c20c36616430a34ec3c109500000363e6510687130813c612678684870d79379f7477787523df35471471806917b]
private def sub_c_0_6 : List Nat := [0x8300084808170d79f3547147133c671806978679374777817b70972a40972d20a7967b24102ad3f21786704e112684c4f334c2426973bc4b180e8010838301890364560c40000038926d463e06864c0954f36970a33bc3c164364d36c095000, 0xe11e144d0e51345b85171950c20006ae0c26d414417809500006800378684808170d79379f74779635471806977817b7147133c670972d20a72a4097b24102ad3f265189263e6d417809527536b09464d3520c41442610360c207b4b108380e, 0x36b27542600b73b10e3f312c6413520955ea6d46b06b16903c11d06916b91f26b50c205f07c0c45962dd61c32d32931559f6735b18827c77de7d980e8014c509500008170d1e10e51d167300968e3882910ae2ed0c40006d609436b27570e144, 0x20a4102ad3f20680730834261267523df00b82c0953be3bf6976d46ae6d66d76d935a66932965d2433523c11d169180134c57461c28d0c20006d608170d7133c635471806977817b70979f71472a4097967b272d20a4102ad3f20736d76d935a, 0x3f20680730834261267523df00b82c0953be3bf6976d46ae6d66d76d935a66932965d24309436b27570e0c20c434c6912aa0c84910c200057561c28d0c400000308170d8487133c635471806978679379f74777817b70971472a4097967b272d, 0x6976693293580c27cd3050604741f020e5757f37d61a081545619517e5841090600007d01095cf1090006531091090006fd7f629d7d65b110900000308170d8487133c635471806978679379f74777817b70971472a4097967b272d20a4102ad, 0x3813a767a06800065d63f2ed6d68e564d6d935b66d0680000037867937130813c612684870d79f7477787523df35471471806917b70972a40979672d20a7b24102ad3f200b82c24c4e184c0680730836d66d74262750946d935a0953be3bf243, 0x24c4e184c70e3be3bf24365d6976690c96d46ae6f48923296d61d835827536b09447449120e8015754e411f0730000686d46f48926d96d706800044800968c68e70d5ea4f369789f6703958a339968d6c70b429a8ce06839e27166c6e36c901e, 0x7eb1e139e68d33d36e57a6732180954c55507d80950007c702749509500065d4f33bd6b46d44bd6b16b00830007130813c612678684870d79379f7477787523df35471471806917b70972a40979672d20a7b24102ad3f200b73b06015b3c3003, 0x6737d90b40007130813c612678684870d79379f7477787523df35471471806917b70972a40979672d20a7b24102ad3f200b73b06015b0034e184c1a334c34d6986d411f7f37d66ae6f46b06916b16900c92aa43d8076f87738a44e468e68c7fc, 0x20a7b24102ad3f200b73b15b3c310e3f34e184c0b40c216f1ce0c457510028d1db2224e45a069e0c20000c245e18c80726e5b148d06d0c20005bc45e80718c0001e10c20c20000e17ec43d8270c20007130813c612c70d70e07032d329452498, 0x4102ad3f200b73b15b3c312c4e184c70e6d46ae6f40c28012aa6912423bd4e41000c407032d3294526737d80950000036d48926d66f46ae08170d8487133c635471806978679379f74777817b7090600830c90951267523df71472a40979672d, 0x3f200b6e84ad0730830955ea6994f369766289f0098a368e68c6c73958ce68d39e2716e301e6cf3a76ce67a3816c98e907300008170d8487133c635471806978679379f74777817b7090600030830c90951267523df71472a40979672d20a7b2, 0x6d46ae8926916d634c2423bd35a0e54e447a10028d20e58856d3140c20002ad3545ea1784f36976753bc3497d85bd0950000603c30037130813c612678684870d79379f74779621a7787523df35471471806917b70972a40972d20a7b24102ad, 0x50025024e18c0007130813c600b73b13e0950950000030603c307337e66d08170d79f3547148487133c671806978679374777817b70972a40979672d20a7b24102ad3f228309c1267523df00b73b15b12c4e184c70e0c945249813e8012aa095, 0x310e3f382c12c4e184c70e07309c37e28366d0c26b26d45ea1784f369767063f3bc34924235a6d665164d64c36c1b109545206507f6285828016f85a05bc19745918918c00767501088737532663463d3702fd3233073766240730002da313, 0x6b20c96f41267523df71472a40979672d20a7b24102ad3f200b73b15b3c312c70e0c407032d3294526737d80950007130813c612678684870d79379f7477787523df35471471806917b70972a40979672d20a7b24102ad3f200b73b06015b3c3, 0x21a3df00b6e84ad3c306807373b15b82c12c4e184c70e34c24205f09509c37e28335a45249813e0e50c231456d6171f00950006d608170d79f3545bd5882952dd31c6170c200008170d8487133c635471806978679379f74777817b709060003, 0x35d22218c04606c09423e34d5756177ce0940006d649144f2752730cf65418c00070e09c37e2834980c200008170d8487133c635471806978679379f74777817b7090600036d46b20c98926d66f475271472a4097967b272d20a4102ad3f2126, 0x2aa0c20b40941a31db2816736697d934d45257504c7ce61c0940006d46f478679349804c0275a07f969e1a37f35d25877c51a30006d46ae61c80b1004e41a300008170d79f3547147133c671806917b70972a4090c26d672d20a41075212c70e, 0x4f604c09b6fa0951f77f31a300004060509500008170d8487133c635471806978679379f74777817b7090600036d46b20c98926f46ae75271472a4097967b272d20a4102ad3f212621a3df00b6e84ad3c306873b15b82c12c4e184c70e095691, 0x4606c02109325034d11f7d61a31aa4e469e6a05995e51d76fc54b0370007ce1e15e15072737fa5841091aa0008076f877354d5d11d77fa5841091a300071472d4101a349804c02709b5a00957f97f35d25877c50950001db2532816737d9452, 0x70d79379f7477787523547147133c671806917b70972a4097967b272d20a4102ad3f212621a3df00b6e84ad0030603c306807373b15b1d210e3f301582c12c4e184c70e6d46ae6f48926b26d60c90943be3bd1ce0376912aa0c20b409535d18c, 0x3c300321a6e84ad82c12c4e184c70e0680730375ea4f367007b24205f08300966267509c37e13e4520650c962863f07f35a6d664c0370004f36975ea78677875279f70e79368e68c00739568d3700830c40c907032d7d8452083000786848081, 0x66237e01e00067000989f68e68c8a33956c768d8ce39e2716e301e6cf3a76ce67a3816c98e901e00065d63f35b0650007130813c612678684870d79379f7477787523df35471471806917b70972a40979672d20a7b24102ad3f200b73b06015b, 0x7d906800008170d1bc6d46926700c379f3547147133c671806977817b70972a40972d20a7967b24102ad3f217865f64170e0c909d49e22b06535d6d664c06500080144866c0096d968e68c8e539721468d56b33d29886806500069706501e448, 0x66b35b64b6d61ca21447404631f5686131fa0650006d78e564b36b0730001bc6d465f64171472d71878677820a4102ad75279337e35d32d22266b6d665164c06807f57480124b5bc67328106800049e45380115757847a8a802709b0078605bd, 0x603c30371bc6d469267078684879379f7477787527133c612679621a3df35471471806917b70972a40972d20a7b24102ad3f200b6e84ad64165f01e0c317873b15b82c24c12c4e184c70e06506844800968e68c0c739768d39533d2980736d9, 0x6800067035400989f68e68c0c78a339762e6c768d8ce33d6c92656dc3ab3836770830003c301067337d35e37466562d3a83a262e01000007377875208170d79f4486d900966b68e68c35b39723064b68d6d633d21431f56806800008170d003, 0x12679621a3df35471471806917b70972a40972d20a7b24102ad3f200b6e84ad0030603c303764169265f1bc6d401e1786704e184c07306837e35d66b6d66da65164b36c01000989f08368e0c78a332039762e6c73b78ce63c6c93a96dc677383, 0x79621a3df35471471806917b70972a40972d20a7b24102ad3f200b6e84ad64165f01e0c317873b15b82c4e184c70e0651ff0680c909d49e8018fc21435d42a66c1966d90066d74d30cf67106500006508178684870d79379f7477787527133c6, 0xb6e84ad64165f01e0c317873b15b82c4e184c70e0c909d49e22b8fc80136b21435d42a66c1960096d900668e68c6d73973374d368d5680ef0cf2981fa58300600008170d0030603c30371bc6d469267078684879379f7477787527133c6126, 0x30000737787524486d982400966b68e35b39733764b62b6d637721431f36656867923706800006508170d0030603c30371bc6d469267078684879379f7477787527133c612679621a3df35471471806917b70972a40972d20a7b24102ad3f2, 0x21a7787523df35471471806917b70972a40972d20a7b24102ad3f200b6e84ad4e184c0030603c30376411bc69265f6d467001e06500607306837e35d66b6d66da64b36c01000989f68e68c8a33976c78ce6c96ca6dc6cc3836ce6776cf3a91c0, 0x1f88651db27b57400b69f6a023255155e19c7d050800b0006a069f0076d48928bb68c68e27c44884d6a769b4d00d45085407d07b904155e4cc1113b100367366000600b00068e68c37039568d0060007130813c612678684870d79379f747796, 0x8ad51100b1b800b0000070018bb3058b86d468c27c00f00c58e0135bc25300b0678582c085985a73c2e377a75226417b4028967907141074d02fc0d454000b00027c00f0015bc2530076d489268c2bb8bb8b800411e68e44800c58e84d0136aa, 0x6a769b50846501000011755e5517d019c50801e00027c68c2bb68e00c58e84d1f82c085885985a73c2e324c77a7523dd26440284979012815c82c4d042433f68d3956ac01000000f00506f09922124e2b600269e3dc0012c56f805819410f012, 0x69e7ec6d42218920276f81800132c53dc01045a03a5d83055051b88e159d4c72be68c2bb68e44800c0374cc2325512a001e11b42101e00011768c1494774a00370006d489269f1176a027c68c2bb68e44800c58e2530100678646aa27b01e232, 0x1942870ff10f00124a86a69e7ec00f6d422189227c0276f81800132c53dc01045a03a5d83055051b88e159d4c768c2bb68e44800c5512a011b43042103700000f06f27c0052b60026a069f24e00b29d0990583181171942870ff10f00124a86a, 0x10f31868c68e6d400f27c02718044801200c58e84d0132b624e22111724a89286a00b7ec28729d0ff01058745a03a5d83055051b88e159d4c72be01e0372326744cc2ea1495a14a044b00b0000052b60026a069f24e00b29d06f099058318117, 0x7d567600b07643e06d08d5d144586a1980100000076ad82d6be6c025d5ea6704482ff6866623a900b00000506f00101309905831810f00269e69f6a02c53dc00b4c17b77c65524c07e000200000269e3dc0012c56a069f6f800506f099058194, 0x2be7c17d567600b50618d6dc01e1946f93cd1dc1b91e04a62f614782c01000006f0020078d58a96a06f869e27c00f8982b20132de0db5ea0050271800175d11890363d146601e0000078d58a96a069f69e27c8982b26d66ad00c7e055218d2be, 0x6d65ea6706ad00500100c58e6a08a901019a3180172798b32cf7cf67600b5206dc31b01e5b150628925f3eb86576877630f01000006f0020078d51428a96a069f6f869e27c00f8982b20132de0db4486d76da5ea6706ad0058be1170104c04ca, 0x7bf0600000410600410004bf4ca8c48194c20600002de0db7b87c27bc8be5067c14bf4a08c48194c20410008c57c11dc4c23160f87bb6fc86303700054d6fc8c48b37c23167c17be4bf01e00006f27c00f0028982b20132de0070db4486d76da, 0x27967600b3182c46dc1dc4ed5d81472f682c0650000db8954c28198c50416f97e37c34bf0600007b87cf4c004100006f27c00f0028982b200700501301001e3181940370100000370417c37be0604c28194a07cf7b84c00370006fc8c43164e5, 0x26d0f640b08366421f1032f72fe85b4b90830003742ec68908300000c58e2531f826e8640730008a97da27918d31806800006f00200701300527c00f8982b20107c46fa0601428a96a00db2de7c581e4486d76da5ea6706ad0414ca4c06f92be, 0x18d82e7d50f886a43e24a1e00763d900b2f61c576882c7764a615230f1516e16e06dd4dd0735bc0e35a686508325f0120000025ea67006f44827c8986d76da0076ad3d92f676800f00c58e77630f31282c00b0f86fa7c40120010e33ec865796, 0x8982b20070050130db2de0107c47c56fa0606a08a90121948b32797cf52001000006f00200701300527c00f8982b20107c46fa0601428a96a069f6f80db2de7c581e4486d76da6d65ea6706ad01200100c58e0657e07bf0686f97cf8b331806d, 0x7b87c23de0120008c46fa84f5d57c27da4ca4a08cd11716901200001031810f19403701000001e0ef0cf5860100007f97fa81d84f00500000100f01306f27c0050020078982b201010f0ef0cf58624a7f97fa81d54d84f00200006f27c00f002, 0x7736fa00100f00c58e84d0130090990725ea6d667000501024e17d02150045786a0ef01231801756b5b11e325f8f686486585885914c41685a73c2e324c77a2422083dd17b42a41d0ec3c503c0100008c46fc6fa1dc8cb4150127be0fa4c8, 0x2c81896fc7736fa86a2da0657fa7f88285f04a656f0573030212e543e48c0da06800061b5387dc06500006971701840b2b03cf41d2690e901d7147031a90120654140ec1e63dd0120003c501d0690181a976675d0650007021a9404402752012, 0x6fa06806f6166184a67f97fa2b80230e45f069705739746f0680007f881017d24e50006f00001356b0100580315ea67000f00c58e84d00124e5b11e301725f86586485885914c85a2e373c77a17b8f620872f0120697172648f717d68e23068c, 0xef12f06f6167fa8288f256f55e6d787d2264da4110680000100580315ea01700f00124e5b125f00c58e01356b67084d1e386486585885941614c85a2e324c3dd0ec73c77a17b3c572f8f620841d24275271f8f717d68e23068c2c81896fc773, 0x20015cf7e07b621615a12f1e325f8f62038f94a70730000100580311966c58a36c78ce01356b00f00c58e84d68e5ea67023068c0172c86fc7736fa00124e17d5b11e325f8f786486585885914c85a73c2e324c77a7523dd26440279015c068, 0x1892c823006855554a7b87e77c221b7bc0730ef4bf11b08315a5b17dc26c51a06800000c58e84d68e23068c2c85557c27b81e325f2034a708300001356b00f00c58e84d01068e0580315ea67023068c0172c86fc0685557c27b87e77bc21b6fa, 0x6fa00c58e84d4e509452b3153230703278925513f803a2181154c344459d09500000c58e84d5d254e21828d55111b0940000017fa30558d0830000013135bc7de8e807300001068c68e6fc7736fa00100f00c58e84d01305801756b0315ea670, 0x45a03a5d855410069f2c209d0b400068e00c58e76882c77613930f4f22ab59d86209d00000f00c44832342d09b55409c0006fc2cb60809b0000132de6fc6fa00200100f5d62ba7bc0951852cb89252b5bc5d254e32527a26d5080950007e06fc, 0xc58e73d73b15c15f68c68e4483180662fd5d23153d58ba46e2fc0c40000018124c458d1000c20000076d427c01744852b89200f00c0700012c58273e268c68e19410f31858e84d0132181f509c7687762ba7e08b73d530f67421c2f81664ca, 0xf01359d13f5cd4cf30569f5d812c15100068c68e00c58e84d6fa2cb42412c00000100f0d854f28d10700000727c4486d652b2dd0d80fa0006fc0076d468c27c4481943181003057cd2c23215000c45f02cb8926d652b2dd0d80c90000077cd, 0x44882701700100f00c58e54f52b3238920c211528b73b82c73d15f15c46e3d531a15115100000768c01719431800f01315109b5d855418c69f15100000768c68e44800c58e84d1002f92c22b642411786218550825927b86418c00001710f318, 0x8276d468c68e44801719410f31800f00c58e84d01373b73d0c915f15c58d0e12c250086a0fa8922cb03a45706d1073235d509b12c0662ba7e03273d569f1691514a346e4cf19985828b59d12e1f41a522c2221794ae0c90000073e26d468e27c, 0x73b73d4a315f15c1995032f83e14d07523b140267332b0fa00068e1390fc4f254059d1b88625114000fa00000f00c44868e3230073e20012c501731858e0b40c211528b73b82c73d0c92eb15f15c5d846e3057cd3d56210b40006fc0010072c5, 0x12c67483e40485875214c40285a84912882c0c909c00000c2f816650312c00000f00c0173180073e25d268e68c1516d427c44852b89209c3d58b73277e02ba32331558e84d21882719410f0010135d855410030569f6a02c25514ca18509d0fa, 0x3126748510b40000070043e20012c511e27c44800f00c58e84d09c0b254f5bc1f51db7687763ec30f31279686542e1da8510b20000070012c50d50b409c09c0000076d427c01744852b8920012c58273e268c68e31800f00c58e1510fa09c3d5, 0x7344827c0076d48b80835d60952ba24e51118816f1b80b27f83d30b452b3d507089203a8286aa4086746a86a669b0c944411573b82c73d15f46e07300000c2f816645a0c900000200100f00c58e84d5bc5d25742ea2eb1db3257687763ec1da, 0x4088462f877a79e7787961e72ad42c7523ec08614c3ce7a110a3fa0a21f667360451e37004b2dc00668d0c94d10b439c2a569104b0005ea6d40950c86b06906b10b40003d00c609500006819410f31801068c68e6fc7736fa00200100f00c58e, 0x11b0dd09b3f52ba04b0000076d427c44877300100f00c58e16604b0190a203b45704345a1da32503b00003a03b6b203b00070d0813fa3392497a10a200000f00c58e84d4481f576877630f31233227c1660071e10e17ec68c68e00200101342e, 0x5741f521876877631230f03b6748513ec1db04b03a6ae8926d70216da4400b418519c0cc4f760855113914b2ba1696917bc4330790782d404a0a043603b00034511b0dd5c23f52ba0b40006fc7736fa00100f00c45788f04389245a4130cc4f7, 0x4ca24e06f8ee3d32eb0fc82473b73d4a76d715c1534d36748280100001f380d7de5d28087f904a00007306819410f31801068c68e6fc7736fa00200f00c58e84d01344827c0076d47ec28729d0e11e14cf3094c12c20d559d81906f09c1075d2, 0x7f859d8195b18cf4c38f70ef2da7ba22653881a1fd5674ca32311b4f103b00000200100f00c58e84d0136fa7736fc01068e68c06831810f19407303b0313135ea67004a5748e854e1f72301e38f60397bb7ba1692262da5d60842ba7e07e72d9, 0x67018903625f1e38f70ef86486543485885914c41685a73c25e2e324c77a37d7522423dd26417b6654026b30e40ec84979017669704b00000201055089500100f00c58e84d0130090313137d87dc7b668e5ea01754d56b4c56701892b624e230, 0x68c68e31507058e84d1e51c18945400731150fc14b4434c37687761a864031230f0a042e08577832d12b45022c07300082c0c40730002de3f87bc1154c306800027c01089500100f00c58e84d01305801754d56b09907224e5ea6d60215b1586, 0x27c44852b8986d489268c68e00c31510f58e5d62ba3273d506824e5111e51c107389454019f1491c907873b82c73d15f2fd46e8ba2fc06800007011514b0fc4435986401a80ae0dd0a045b07800000c3d54483272ba81959d27c52b8986d4892, 0x25f1e386403b00027c44801000f00c58e84d01310f52b3d54c20728982b668e5d63237b78858393e66217eb1fa57a07300003b27c44800201055089500100f01304b10f52b07289809c2c53dc7b77ec1884cf88d8b80830687c606800081959d, 0x2262e324c77a04b5867522422083dd70426417b7dc2da40284906953950112870b2864f153a0700e443703b00000201055000100f00c58e84d01303b4480687f97fa7f84c511528b73b82c73d15c15f46e07305801754d56b09924e5ea5b1670, 0x3dd26417b40272f8965398420122222235677b61c40ab30d56f5be6d76d904b00001000200100f00c58e84d01355003b11819a31801754d56b2b624e03d5b15ea25f8f76701890361e38f686586485885928b14c4164c54c385a73c7f87bb7ba, 0x3b0100020011f380d7de04b3183135d404a7f981304b0000315ea67000968c68e03b7de87d21b80d1f301000200100f00c58e84d01301754d56b2c81892b624e2302a05b125f8f71e38f686586485885914c85a73c2e324c77a752242208, 0x77630f3121db3253ec1da67485107800000201060310f31804b27c44803b00100f00c58e84d0137f97f84c22b65d228d1f576877631230f0685bc1db3253ec1da67485107300076800c58e77630f7ec5ea89867003625f8f60214408650e3068, 0x9c2c53dc7b77ec7c61884cf8b808359d8195d62ba3273d58b767416621c51a4c71e51c17ba54032807300010f31804b27c44803b01089500200100f00c58e84d0136030735d428d1f50785bc7ec0680070370607c406800000c58e84d1f5768, 0x4ca8bb2ab8620730007fa7f927c44852b89800c3150707b77ec1885d68bb5117e03273d58b71e56743d316621c3287d27ba4c707900000f00c58e84d04b44803b1f576877630f27c07806852b8986d489207268c68e31507010f318002001013, 0x7f87fa7f900100f00c5548092b41e116f8218bb5110cc1661e554067430008400000f00c58e84d04b44803b27c06852b07268e21868c89810f31801089500200101328d1f507811576877630f0737f84c22b624e0795544f27eb1e17fc15013f, 0x67416621c7dd4c77ba07300000c58e85885914c85a73c2e377a75226417b40284901d1281a74a308400007304b27c44806852b8986d489207268c68e10f31803b01089500100f0137f84c22b624e0847b77ec1880798bb5113001e53d3079000, 0x730b42ba7e03273d52f80846740680000795547eb7fc8860b40000017b77ec7c68b80835d607900007304b27c44806852b89807200f00c31510f31803b01089500200101307909c2c53dc7b77ec7c64cf8b808359d8195d62ba3273d58b7084, 0x51a5bc52000b1ae19a3233cd57a03b00000100f00c58e84d01301003b04b44827c06801754d56b24e03d5b15ea67025f1e386586485885914c41685a21f2e337d22269501000004b27c44803b01089500f00c31810f06852b31507289868e68c, 0xf00c58e40885885914c73c77a85a2e317b89671401005801707a5ea6a069e0015b158d8b430a2cf5cc01424803d00000f01701005807a5ea1898d58a907227c4486a069f6f869e00100c01325f5b10cf24e31b8b426d2792de5d10db7cf2cf, 0x31206800003b00f01701005807a5ea1890726d627c6f869e00100c58e40885885914c41685a73c2e324c77a3dd70417b0ec06989671d71770b71443103d26021f04b42a37d09a24866549930a3bc0cb54903d00027c21f37d28669504b00003b, 0x86406877807341e3d87aa70871a3cb7993c906b40b09a5b126e51a5bc19703b00000f00c7785ea6700580726d658e84d0131e32a609a09a00056e6b309a0000817130733c60730007a735408106970d83a07300000c58e84d1eb492410768776, 0x76882c03d0992c505854f09c03d00000200f00c7c607954e3d505800070827c4486f869e00200100f5ea0078986701428d552b06c31d6031890364a64640e310458d03d00027c4480106f800100f00c58e01705807a0725ea6d618903b03d067, 0x7e059d4c707200001069e0012c509903b19444800209c05810724a0720000012c501324e2c22f90e158d05800003b19410f31801069f69e00200100f00c58e84d4088650730683fa41e3d87788747aa70824971a3cb3c970e0a27a11e840e205, 0x79071482c0725ea0078981428d56d652b09a6035d454e1892dd2f22b64a61e066510403d00027c44800c58e84d85885914c85a73c2e377a75222226440269584937d12867328d32b5d409a00003b19410f3180106a069f0727b77c61880798e1, 0x4ca03b0006a069f7b77c61880798e17e059d4c707900027c4486f800200100f5ea0078988d552b60318925f5115bc26d09a00003b19410f31827c44801069f6f869e00200f00c58e03d06785885914c85a73c2e377a75226417b849402896128, 0x57620582c0e34434344d208a05800004a54e03d00003b01069f69e0020010173183136038d36fa21604a0170000106a069f69e00200100f00c58e84d01344803b31810f19403d09a0992c507268e07909c0580b23e254f28729d1172184000ff, 0x5ea00f01703618900989f8a36c78ce67001069f6f869e00200100c58e84d01331810f1943138d303d7c56fa2b62c45d46c91f32da24b1e050025f89e26c5b90678640730683fa41e3d87787aa70824971a3cb7993c970e06b7a140b1e82a640e, 0x82e59d4b047f3f50da4ca2335ee4f510208a00069e24e26c5d12312da07900005801703b0315ea67000968c68e0106a069e00200100f00c58e0137c47c56fa2b62c45d10ef2da2de8b32311c47cf2cf26c5b125f5c686425c29107200003b031, 0x4e008a00005803b0106a069f00200107203d7b65526fc07924a08a0ef0720000720106a069f03b00100203d7b65526fc7d07dc7d811705800f0315ea00968c0172c818967068e6f869e00c58e84d01324a5b186a2da44e2312270653230d34c3, 0x106a069f6f869e00200100c58e84d01307924a5b186a0ef2da25f2312271c40657d927e0d34c389e2b62c41277cf2cf5057bf08a2913f55ac19c40885885914c41685a1eb2e301700000c58e8658648588595af14c04585a73c44077a101264, 0x7b688d4284c50310000106f30012c30021148128b80b82ee69e69f2c50c28da7c67b64c35cd01700000200101069f6a003b0580721180176fa6fc8b44c724a7e013a2da42822701000007219a11805803b0315ea00f01703618967000968c68e, 0x1356b52b5748857bb00400200100f0835bc0780315545d42c77c681d5f003b0000106f308301700400184f0052fb58d0310000106f30020010091142c38120170316f557415a7fc0170000170106f32c300211481200101356b1657eb7ce7fc, 0x5f058d81d06500001001700427c4486516d66f300f00c58e84d0137ec0e11e15541cc56b11052b82c5742561f505800001001700427c4486516d66f300f00c0137fc56b52b57403b7ec0e12565541cc28d11003b0000106f37fc01727c448651, 0x106516f301744827c00423801369e1428d507a8dc2c56034f252b00d0bc00100001001700427c4486f365100200101303b0588b80310657eb7ce7c888d8ec8dd6034f252b00d54d0130000106f30010588b80310830170048855542c77c67ed, 0x6f869e01724e17d03115e86a03b0005de52d17d0310008d61ef01700078541a7946d46a069f69e6ff6fe10b8617b77c655201300080122e00f8ad00d0100007d67f329d28728f7b55c200d0006a069f6fa6fc7000017d67f3552002000001002, 0x6f61140b82c308c2ee04c81252d58b17f7c71611958e30f84585868194dc02011b3d274377135470870233e24977271a3cf47112d82627470e4923c903b0008018ad1e129d2877ec00f00d7f37d611f1a06a069f55203b0040b82c38d403b000, 0x6516d61950d05860100000ef08c00405800080101068c0138ad1e17ec00f11f7b469e03b4c15de01708c00403b00078541a7b47b37957946d46a069f6f869e80101300f8ad1a011f7d67f300d7ec28729d68e86123218d07503b7c42b6651004, 0x29d00c58e84d6d46f880107c33743418d5c288f29144b8924a02321494034cc73b73d2ef15332c0130000b82c38d40100006a069f0106fa6fc70000f7d67f355200f00001068c78541a7b47b37956f869e80103b01300f8ad1a07ec05852d031, 0x27c44868e00f00c58e84d01306523307218d82c28d3232dd2f154e1c02be0130006a023314b4ca07200003b6402dd0650001065f903b00000d11f7ec1e17f369f6a07d65520100040ef1a00174c117d8e128786a82e8152c227c44881668c68e, 0x6f869e2b60310720780000170ef4c10720008018ad1e17ec0017f37d611f1a000f0026a069f6f869e55201027c0135e95381800130008018ad7ec69e6f80011a000200d11f1e17f369f6a07d65520100040310ef0174c117d8e128786a82e815, 0x68e1e17ec11f1a000f00c58e84d0026d46f869e2681800275de0720046f62c308c4b043782c59d81907c06523314b08a08300065308a08a00022823b4dc08a0008018ad7ec0011a000f0026f869e0b85e953827c1800830001142c381207a000, 0xc58e28b7d01ef32311584d5675ac73b73d2d81df8643fe1530990000011d94ed54c0ef8d608300080100122e27c6f717731301754c24e17d8d70780000028010018ad1a011f00d7ec1e10130780046f707a0830130000830130018018ad00d, 0x6ff8860994c409a0040b80637857b441a08709a0006d66a069f69e80168c68e0018076fe6ff2c20832b617d2215521178d77857b37b441a8817d02dd19750850327b09a0006a069f80100122e68c68e6fe6ff2c30042c20832b617d0165528d7, 0x14773b82c73d15f46e09a0006a069f00122e68e68c6fe6ff8868016d48071d90994c409a6518922c20832b617d8d71ef86a09c00c58e1800272bb32384d4385d556742407e2321f967409900078579441a10b09c0006a069f00122e68e68c6fe, 0xb400069f01754c2212b64c30b400024c3dd75269e6ae6b08926b28fc6916b16b90a26b547b0b269224842615823e5fa66936b14f35836e62d0a20003d40c50b20001f26b46b80a200000c58e84d2336aa4086746a816b2326a64b76ae69169b, 0x8010e110019313f1506a069f68c8866d409a85885928b14c85a73c2e377a75223726417b40284906972f79032b76c12870b71d82c0a20b46510bc01754c5692b63b15524c36737c90a200065156c0170bc00000122e68e6fe6d60b40040b88d2, 0x3ed79e77816d75263056d36b0a20001eb0eb3e10bc0000670016ff6fe18d00c58e84d69f69e80168c68e01754c2b624e8625925ac86a1df8651de2594247687763ec3128510b400000122e68e00c58e84d6ff6fe32318d2330700998dc1b869e, 0x122e68e68c6fe6ff8866d48071d900c58e07032384d18d2330a20671970b46510046d36d60b82c30630872ee4384c376882c77603b07e7c53121478506b96b06b25a74b76b11f218516c16b6b53ec1df25c7d05fb5d717e24f8d71f10bc40b, 0x70d0b467470b14c40c09900000c83e40475240258e8071d985a73c84977a12817b4ab01d1a70b40008071974f807e3d80817133290034680a200069e00122e68c6d40991000a278509c8610990000998dc1b869e8010e110019313f1506a069f, 0x22e6d48076fe6ff4486f61141772670172b654c5de13d10009900080100122e6d40780994486f617731301754c24e17d8d707800000122e68c68e6d46fe6ff0996f510f19452b89209c00c58e07032331584d18d2332320a283e40475240279f, 0xe11e107a81501017f0f85524b07c42687cb1a05de4ed09907208c6516f782c6d66d70271106da44343843654c83407f02a0440760650a06de6df0a20b60c21bf3ec2910d04890c200052045f2911623ec0c20006e16800a200007869e801001, 0x15082e5204ed04411045f54c16167487407e8715a73c73cf0f12996320ae00000c82c11b58e84d1bf13c19c3ec4c85556741d77b982e1610444550c40000b82ee2c31140138aa68c68e1d96fe6ff00f00c58e84d0026a069f6f869e7ec28729d, 0x26f88010c250718816f1a009900f0138aa11407854f6ff6fe2672685de0b800c1d917f2c31776f702743807f0657c57c71b845802a0a068e68c6516d76da6de6df0a20b60ae2bb2db6d658e08c77682c7686d37c919384d6a011b0c443b7b9, 0x18816f1a009900f0138aa11407854f6ff6fe2672685de0b800c1d917f2c31776f702743807f0657c57c71b845802a6516d76da68c2bb6d658e08c77682c7687c92ee68e6a00a06de6df0a20b60ae18d5fb5d711006d1f14ed43f1500a000069e]
private def sub_c_0_7 : List Nat := [0x68e1d96fe6ff00f00c0026f869e8011140b82c30c250719318816f1b81a007809926754f2687c917f5de17708c6516f782c6d62db0272bb43807f0650a044315013f1470ae4e55fb1100a00006a069f4dc4b713c0ae00069e0026f88010c2507, 0x45840285a73c25379f84924c79077a41677d76c1283dd15c17b71443171d82c4cc01d20a25503405b6d62db1a761a4a44ba3660c500069e8015de24e17d8d70c40006f869e8011e116f5070c20006fe6ff6a069f7b77c65520b60000138aa68c, 0x84d7c52de80168c68e8076fe6ff0c606733a07e25c18d45a1df2538650c600068c2bb00c58e6a04c02de68e6fe6ff0c523218d4bf11b73b82c73d15c15f3510c60000271802be00c58e6fe6ff7c558b6a069f83e67457d40485802a75214c45c, 0x9a0675a72535884582dd02a82c7761478504dc4b74e016b09a00022e68c2bb00c58e6a01504c013f2de1d98e11b87cb68e6d46fe6ff0c509a18d4bf11b73b82c73d15c15f35109a00000c58e09a16b8584b784514773d09a00002718000c58e, 0x786a022e68c68e6fe6ff7c588c00c58e84d09a5e954f28d21818d4ca11b09a00000122e68e68c1941d910f8e17cb6fe1b813f6ff6a07c588c00c58e17727c86a0171504c00e110069f69e8016d48072be1800270c66ae8926d606d43507f691, 0x6a069e80122e68c68e6d48071d96fe6ff18d4ca33b11b4f073b82c73d15c15f2dd5034d625335106733a6ae5a70c600000c58e84d6a069e0016fe6ff5e954f28d21818d4ca11b0c500069e10f0011d94ed1005de13f1501948e11b87cb017099, 0x17727c0c623368c2bb18086a1941d98e11b87cb69f69e8016d48076ff73b82c73d4f015c15f4242dd06d5034352530c94d63e18c04b775286586440285879f33f70d68d70b08036e19e53e0c900069e8012323516ae0675a70c900018000c58e, 0x6d740b3ed6da24d79e77812b31f16d6dc7524e862c3df0152d30e857e50d3630fa00068c16b2bb18000c58e84d69f69e80168e8076ff5032530d519c0f04241110e400000c58e2c083e85a4048497521284020d500022e68e00c58e84d01710f, 0x4c02be86a1941d98e11b87cb69f8016d48076fe6ff4b716b0e40fa19c13c57d0d52db45a8924cc0a40f44360e400068c4b716b00c58e84d68e16c6a010f0174c02de19469f6fe6ff4245d57687763ec2ea3121df67425c47731b4e04cc0bc6d6, 0x9a00010f69e00122e68c6d41d94ed10009a78509c86109a00009a69e10f0011d94ed1005de17727c86a0e113f15001709907869f22e68c68e6ff00c58e84d0c52bb0c62330c90e411b14742403b09a00017727c22e68c2bb0271806a010f017, 0x36e2bf6730c900000f00c58e84d0a04480138aa68e6fe6ff18d2180040ef86a27c68c1d90026d469f6f880109a17d2b68e11a007854e1800272bb2214245d589276882c7761f923231267407e85143845a3ec0d60c600001700207211f09a54c, 0x58e06785885914c85a73c2e324c77a7523dd2644028420b484943e12804682c0e40006ff69f6a06fe8aa0042b655217d44800c68e32333b01727c68c58e84d21854e2212be89233a23267483e40456985875214c40285a0b433f31e71f68d638, 0x6ff69f6a06fe2b65527d081617d24e00c8aa68e3230ef86a01768c69e8010e410419c33a5086ae8925a72210fa2590940940006aa00c58e4086746a86a669b0fa11b73b82c73d15f46e1040000176a069f2a01852593350fa00000c68e07633b, 0x10a00003052fb7f209a0000b60130010940007f37d66a069f7b77c65520130000026d469f00f00c0136ff6fe1d98aa68e68c0a04480040170b60c20c486a0ef0c609a32324e17d2b68e18160c90e409410428733a82e8922211a00c500f000, 0x9c0756ae8924fb88f11a43e09d0000ef17d1d98e11b869f2b66ff11717744824e01768c68e00f7cd3051000026d400c0e433b07610419c33a5406ae8926912fd22188f09d43e09d00000f7cd3056f88011a07d67f35118150c20007cd22e09a, 0x3ec43845a0d609d0006fe6ff17d0ef68c68e6a069f7957b409c8810fc05789243288f0c50001d96fe6ff17d0ef17768c00f1000026d46a069f09d0c978541a09c8810756ae8924fb88f11a43209d0001d90ef01768c00f1000026d409d78541a, 0x2214c420c7c60014c37d65cd09d00024e17d0c20010b609d09d00017727c4482b617d0ef68c68e00f7ce7cd3050026d469f6f88016ff6fe1d98e11a007809d18d6210c500c58e84d2181fa54e76882c7761f918002722131289223267485107e, 0x82c58e7760130016ff6fe1d90b620c4ed07801017f2bb1102674b054c8347c47c57cb11b82e4c81f113c5400b60002c311400f7ce7cd3051006f88011a07d67f38150134c417f7c751a01300000f7ce7cd30510069f09d6510041142c308c7b4, 0x6d66f768c68e1957397841102bb3a574f82c5555d91fa0b600000f0a009d0947ce1000028012c28d717d19408308300009400f7ce10009d0b607209d00009d68c68e00f7ce7cd3051000026a06f86510046f76d61140b82c308c2db7687427b4, 0x1140b82c34c42678117c44b07cb09d2217b48812eb54000200000f0a00830042c31007ce0941144c40100b86516d66f70011d96fe00209909d68c68e3056a06f869e8014ed5cf0b65000c27957b30d009d00000c2bb1105d982c2eb0c2000651, 0x780002276a069f00f4c342859d4f20130002278017d97d82312676ff00f0006f800f1003057cd7ce0940a00021a07d67f30138150040172582f917d00200000f0a068c68e0947ce7cd3051000026a069f6f80010990786ff6fe1d9083651004, 0x5381288441eb80505e82c17b5044562fd01d04650a1a705e00050158980509900038738167e0940007397842b708338736167e0830007396835e83302e45b14082a30830008010026f324e6f869e17d5002b669f2da2b12270136fe7b62168d3, 0x79f1288440ec73b82c17b76720801d0124311a70995b156b1e466337e2226625501cd01200019a1183303374b80990002ba7b85ea67027c0f014c7397845d41802b209925340885941673c04b77a7494e14045697521ec1c54023dd84a84b511, 0x75209d0005ea0f014c2a369773978425f6700990e31221563ec0f684a83e4047650990000f073914c2ad77a7047842635ea67073b3d70991578440f684909900054d5ea67044814c73978440885941673c77a7494e14047521ec4023dd84a84b, 0x14c7396f92ba05e7fa7f88af81d7e87d50122ad77a0995115b11321c53376652ff37d6730120000f073914c2ad77a7842635ea27c2a325f66469737d2816651324a60e209979609d73b73d1578448492640990005ea6707391221560f63df404, 0x54d00927c0f07397846ad39a2b25d481d8af7fa2b66d686a5ea67044814c6646733bc3a737e35a66566337535962e37187f62b39937608362d0946833305b16032922cf0125f07e30120006f20ef1ef1fe31854d19a86a5ea67000927c4480f0, 0x44814c01237d37435869567566562d35d42a3bc3a837362c05e3793c30ab35773c77a7041320833346843306030362cf4635f00b17e37e64540120007397846833305b160325f0362cf40846372570b5f608300064266035805e0006f21ef318, 0x6d76da6f21ef5ea6700f014c73978431854d2b25505d48af0126766dc3305b160325f40885973c41677a21f74937d4e14046951ec22284b0120000f07397846f21ef31854d0096ad39a0210ef27c2b25d47f844181d8af7fa2b66d686a5ea670, 0x39a6f286a1ef0ef5ea67027c4480f014c73978401214886e4c27f88a55d458904b25351140818985955773c41617077a4e14041321ec66584b37d24267366337e01200027c0f014c7397845d458925304b40841685904b00000944827c6ad39a, 0x39a6f20ef5ea67027c4480f014c73978401280169e6f81425d458904b1802b22535114081898594ed73c41677a1327496654264e140437d7521ec6646734023dd84a12337e84401161b66317b24882c30c53d0110006ea6ee0110110000096ad, 0x7d781d5890ba6646733bc66535930b4320760110008c48a26fc80e6fa0096ad39a27c0f014c2ba7e04f74337c17d77fa58905a37d2816954082868594160120000096ad39a6f286a1ef0ef27c0f07397840116ff1d98aa1484c20110000096ad, 0x4f217067485828b2db0110120000118a40121a07d67f300d7b551180580f8a75c201100022e2562ce80580f8a78af8b061b01200000927c0f07397845ea6f20ef1ef86a6ad39a0116fa80e6fc8a28c43db0211485ab1180127bd7da7d54f77bf, 0x7845276742fc05e00000204b0076f30176a069e8014ed10f0cf12f5864f26fe7c954b05a0000026f38018aa1428d54ed0ef0cf24a04b0000026f30175ea6706f869e80124e17d81b50007827c0078981428d588f4a619b73978407c58e2b2440, 0x5e09409900c58e07c84d4342301ff06d4ca82c5e414b0940006f31945ea6707857b441a1ff05f34274343434306d1c009900068c68e0026f36a00837857957b341a8330dd25c0940000025ea67000c58e33784d18d23008300019b1be170739, 0x6fc7004c02317e07c70130130000120026f30176a069f8010946fa6fc70024a0cf8b44c03187e055209400000201204b00768c68e6f30175ea6706a069f69e8015de86905a1d959d81924a5d10cf31b26c2c23131944c02d90410397c903d7c4, 0x89b0e319b5070130000026f30175ea6706a001204b68e68c0070940ef0722da0134ed0997b631309d00c58e33784d5672300120000026f30175ea6a078579441a22f33656709d0007f88101d95d45897c709900000204b0076f30176a08016fa, 0x4b00c58e6f30175ea3fa3d824934a66537d35966409423f09400004055809400027c5ea3490f03296640720005ea67000c12273b58e73d15f15c82c46e3518583e114c84412375284969740212104b0000025ea6706f869e8017857957b341a, 0x73d73b84d6f30176a06f869e8011530e63490597a70033137dc64266056750326f1df5ac0ab0002276a069f6f869e53817f5e96fa42800f09d00000201201304b00c58e5ea67012273d82c4488986d62dd0720e609409400000289827c012013, 0x19b00c58e67012273d6f30176a00092da68e68c33709d0ab0b13fa41e10369739768d23418d56731809d00000968e00c58e84d0026f30176a06f869e8010590733137dc3fe5675031df26c5ac0b10000025ea67000968e01300c33704b58e122, 0x7c41f35050f82f64ba68079602a44204c8246d74cc7990813fa41e3d824910342b69776234b0b60006530b10b10007f16fb7c92ee1b60b10000026f30176a069f69e8010ef2d90942da09d2276fe7b62318d37c72440940000025ea01201304b, 0x69e8016fe7e034224a0cf31b2d94c06fc5de8690b644827c00789800b6ad0db6d73372fd67658a6da6dc2f60ba0000026f331b0cf01304b5ea34200c6703437e06fe2ba12273b58e73d15f15c82c0176a069f69e8017b626c7c90b18d303d231, 0x26f30176a069f6fa6fc8b35523180c60000ba0940120130025ea67000c12282c6f30176a069e80144827c0078986ad8aa8a98d56d724a5de8696da0cf31b18d7d53374ca3d982e2f60c500009400201201304b5ea67000c12282c6f30176a0, 0x5ea67012273d82c73b6f30176a00940ba0c500968e3370e210f0cf54b5677d00c95ac09400000968e0026f30175ea6706a069f69e2d90c65de8692fd18d0c95c258c7c57d22ee00f8732274c30e200068c68e00c58e84d1df1538641de0c9000, 0x120000026f380109424e6f869e17d50086a2b669f2da09d1c97d08624a511809d0008010026f309424e6f869e17d50001201304b5ea67000c12282c58e44827c0078982b28aa8d56d62dd0725d43d832a34a66501200000201201304b00c58e, 0x968c68e2ba0125ea67069f6f807b19b34252d0b643409d74274374100c1a62fd1ff2545270dd0ed0b600034306d1c009d00069e8018d369f2272312447c70940000026f369f6f869e80109424e17d2b65000122b12da09d2276fe7b68d3216, 0x73978407c06d04b1894340ba0007e06fe0120026f30175ea6706a069e8017b60942da24a0cf24e4c06fc5d11940b673978407c04b1892cf43409d0b60000026f36fe7b60942da69e80124a24e0176a00cf7e04c06fc5d11948697c92d931b2ee, 0xef4ca7c086a1dc3cd3182790e20000b644827c0028986d76da6d60078d51428a96ad7e06fe0126f30175ea6706a06f869e80124a0cf24e31b4ca0db5d18697c17d519458a0ba19b34252d4a600b6760131476dc82c2f60c50006f31945ea670, 0x175ea6706f869e4b013982c0462dd4405381ff0f60000020b689827c0070c50e21ae6f30176a00ef7e04c08a94ca6d61424480125ea6706f869e73978407c58e04b1892cf84d4b000b13982c0462dd4405381ff0e40008a90026f30176a07e0, 0xb0f67950131394b00e20000b60025ea0e434200b19b07b89827c0070c50e21ae8a96f30176a07e00ef4ca6d61426ad4486706f869e00c58e84d0f614782c73d0462dd0725383fa3d80e61ff24934a7082064750f600000c58e84d0026f30ef, 0x176a069f7e00b644827c0078986ad8a96d76da0c586a0ef4ca0e217d2b61dc1180f64c70b60005ea6700e47397843433302cf2d40f600034232f6760e40000020b60078a96f30176a07e00c50ef4ca14289827c4485ea6f80e21ae0e419b342, 0x82e7c531b5524152cf1ae7857957b341a01328919b51a4b00d60d60003373303d90f60000028986d60071428aa27c6f30ef5ea6f869e80174274100c7391a62dd01319b31a4a60d61ae4b00e20000026f30176a018d5673180c50000120026f3, 0x1de10400022700f2674430700fa0000026f30175ea6706a000c58e08333784d31856723008300068c68e5ea6703363377390e20000026f30ef86a0b60120175ea6706a069f6f880127c0078986ad8a91426d76da0c57d54ca0e23370f63d900b, 0x86a6f88014400fa7c55c21df86425f45e1074437d97d85871070000700890948fc07e1070003d40890890000b60020d60090e218d68c68e6f32da0ef86a0120175ea6706a069f73978407c04b2c80833170fa7c52b62c45c282e4c02cf57d5c6, 0x8020ab0001040b60020d60090e218d68c68e6f32da0ef86a0120175ea67069f58e2c884d3171071220ab73b82c73d16b4241fa0c97c47c55040ab0000d600968e0b60020e218d58e84d2336f30170ef0125ea68c2c831708310419b07b2da227, 0x20d60090e268c68e6f30ef0b60175ea67018d10407b0ab74274300c7862302330132328fc4400460ab0000025ea10407b0b60d60090e218d68c68e6f32da0ef86a0176a069f0ab79401388122f0fa7c47c52b682e0622d90414a07831ad, 0x26f380124e17d8d70ab0000b60120026f30175ea6706a069f6f869e80186a0d60092da68e2270e20ab6ff11819a3182310947d97c727e26c7dc4284c30d35ac2b627b1271a67b37cf2cf07c3300701892c450568043753812230782c094, 0x5ea6703370c50948a90070d66a06f301780124a0cf2d931b5c20fa0c607919426c2310f31f307c01269e58e18908384d43444323306d04c5e41040008a90025ea67001304b12258e73b73d0c90fa0000026f38016ff31824a0cf24e0790c60d6, 0x19b1076d610b81b4a610b0000020c58a90076f36f869e8011941ad8d25034b07d910b0007855e31070000b60940025ea6703370c58a90070d668c07c6f30176a080124a0cf31b26c2d95c22311f30f30fa1047947b422f04c4431040000b6002, 0x1220fa2c874f82c2181fa5ce10f1212d97c55c21040000026f33183132671210001d90020b60c58a90070126f35ea6f869e10b18911e1ad81b4a610b0006f84b07d90f380211e0007001d90b60c58a968c0940026f35ea6f869e7857b441a09c, 0xab0b60120026f30175ea6706a06f869e80110468e0096ad8aa8a91428d527c89869624a0c58695d16d70cf31b7d51946da0ba4ca3d919b82e4a652d0131222f682c1040000b60940025ea6703370c58a90070d668c0126f30176a010410b013, 0xc7397861a677435434a70870201303819b77271a12d82670e3c949212768e68c0070e20d60c510b1de24a0cf31b2d95c20380003cf0ab0026f369e8010098aa8d589824a5d106c27419446412700007b07c0384270380003d4038038000094, 0x125ea6706a069f7423d274300c73976e7861a67713547087022331df23270c2490ce23477271a66c7a168d79e12d6c970e72339732f3c942f6972088783815c467a7c52d15520940000b60120026f30175ea6706a08010940ab1047423d2743, 0x5c210731b06c5ac0d60000b60020384480090e20c568c7942325ea22f0137b47b378567009407c68e6f301769e2331df1fa66c8fc6d96d71044400460ab5e30c610b0000ef10f0cf58310400003844800900289f8a36c78ce0b60e20c568c68e, 0x8e58243306d92da2327856a069f69e2d90c65c25ed7c57c95521270000020384480090e20b66f30176a00ab0d610f0cf54b5ac7d00d60000b60384480d60ab0020090e20c568c7942325ea22f01378541a67009407c6f30176a069e4402d90c6, 0x8380130000b60020384480090e20c568c7942325ea22f0137b478567009407c6f30176a069f69e0d60ef2da4402270468e56d91272b62b100f5ed4280130000025ea6700940380d67b444800968c0b60e20c579422f07c6f30170130ef440046, 0x4cc12c0000026f36f880124e17d51112700068e58e84d1df68c8651de6740d63d80e67aa85273d12b76110b00068c68e5ea6703497a769729839768d0d60000940b60020384480090e20c568c78579441a10b77b2490131de174073835836752, 0x5114a626c1d92310792da06e5da13d0000b603844800968e0130830025ea67009407c6f30170e20c50fa44058e84d10b06785885914c85a73c77a2642e375240224c84a12882c1fa7903dd15c01268c2c81896a01941ad1ea5ce11e2cf045819, 0x5ea68c2c81896f312713d0ef10f5ce13d0000120025ea01318912703844800968e0b60e20c509458e84d10b06785885914c85a73c77a2642e375240224c84a12882c1fa68c67034b69739517b06970b0fa0832c807c6f30176f88014400c612c, 0x15c17b0690fa2330832c818907c6f30176a06f814244012c4a94a60960978196d68fc64f62d4cc3b012c0000ef10f5ce14200003844800968e0b60020e20c509401358e84d10b06785885914c85a73c77a2642e375240224c84a12882c1fa012, 0x26417b40284a01d1281a782c12c24e17d0ab51581b0464400830000020384480090b60e20c509401310b06758e85885914c85a73c77a2642e375240224c84a12882c7903dd15f71d06a40b01212a43113d26068e84d1fa68c5ea67034b697395, 0x5ea03844800968c0132c80e20b66f301769f69e24e17d2b62b10ab81b2da22700f1214c35ac11831700f00003844800968e0b60020e20c509401358e84d2330835ea67007c6f30176f869e8010fa1df10b06785885914c85a73c2e377a75224c, 0xf01310f0cf54b5ac7d000f00003844801200f0026f30176a02d90130790130000830020384480090e20b66f33181215c27c50790000b600f0c66a00026f30172d90830384480090e28015ac31b0795c26ff0130002271f3012000083012002, 0x18aa00712f01269f6fe0170ef0ab6a010f54b7c94c37c50cf7d05842ee7cf69e81b1ad1af8c668c68e1d96ff5ea6706f825c3f55c27397841be58e11e53884d4790ae4dc30616b23057d54c2c40130000026f30176a00b60384480090e2083, 0x54b7cf69e81b1af0cf8c61338aa68c68e6ff5ea67069f7958811474b705a00001300f0016fe0026f30170ef0ab6a010f54b7cf8aa00769e81b1ad1af0cf8c612f13368c68e7001d95ea6f805a4b01891be7957b34b70dd0380000026f313300f, 0x12f13368c7001d95ea6700ae11b4794f527b8653fe0830000026f313300f0018aa00712f01269f6fe0170ef0ab6a010f54b7c94c37cf69e81b1af0cf8c668c6ff5ea7942cf2c457d4e00671450ae07900000f0016fe0026f30170ef0ab6a010f, 0xf0018aa00712f01269f6fe0170ef0ab6a010f54b7c94c37c57d00cf8c668c6ff5ea6702cf2c40830674795c64dc1de07900000f0018aa68e00c33b58e0130020076f369e81b1ad10f0cf6fe0ef0170ab6a054b7d05842ee8027c97cf1af8c6, 0x1ad7cf7d05842ee01303805a07900c58e0c584d2301df54c1892c85385ce1fa0f93ec4b716c0130000026f30ef0cf00f0016fe10f8c60ab1338aa68e7000175ea67069e05a00c58e07984d5de54c2301ff08a82c11b0790000790130026f3133, 0x7d02de5522b607900000200f0018aa0070126ff69e7d90f37d81b358705a00000200f0018aa00713a0126fe6ff6a069f82e1987c55524c37c903800000200f0018aa00768c68e6fe6f30175ea6706a06f869e0ef10f1330cf81b0ab54b8c61af, 0x1894ed07807800001300200f0018aa0071d96f36f811e4a61ad0ae00068c68e7857947b341a1de1df07377b74383617479b8387088f009400000200f0018aa0070126fe6ff6f35c27c531b1215ac08300001300f0016fe6ff0026f30176a069f, 0x130026f34a04b71af0fa00000f0016fe6ff0026f30170135ea8aa68c2c831718900701268e67069f24e2b60ab12712186a44e0c600000200f0018aa0070126fe6ff6f369f2b62b12674c37d80b600001300200f0018aa0077001d95ea0ae, 0x6a069f0414c02cf0fa16c16b1273ec86a4242c457d4e07118507287183d87121ee7b03f212c00000f0016fe0c58aa68c16b00c58e84d68e16c0025ea2c81890070126ff6706f36a069f6f869e3ec1fa5ce19412152d2c410257d73b73d153127, 0xf0016fe0c50138aa68c68e6ff0026f30175ea6706a069f6f869e8011892c83170830c64c012c2cf0da14714550773b82c73d15f0c946e3514e02c42f542412c00000f0018aa68e00c58e84d6fe0c56ff0026f30170135ea68c2c83170831df, 0x2fc7687763ec8653127961de85142e15100000200f0018aa0077c768c6ff5ea2592bb2e814f0000025ea67000f0016fe0c58aa68e00c58e84d2300b612c13d12c00001300200f0018aa0070126f30176a054c4c03137c954f13d00000c58e84d, 0xf0018aa68c2c818900c58e84d6fe0c500768e6f88017c917f7c75d751a1fa1f925f8651560007bf00f0018aa68e00c58e84d6fe0c50136a00026f30172d90831df5ea67023000701268c7006ff54c31312154f7c57c982e86a0c414f5d71fa, 0xc58e84d1df68c1fa1f97687763ec8653127961de85142e15e0000026f386a00f0018aa68e00c58e84d6fe0c50136a00172d90831df00768c6ff5ea6f869e8018b31ea5d73138d752d1fa1f926c2e87687763ec1de31267485115a0000025ea, 0xb62d90830941274ed18911e4a61ad11e0000136a00026f30170b62d908300f0016fe0c58aa00789f8a36c78ce01268c68e6ff5ea69f00c58e84d1df12c7bf13a1511892c81564c37c52c482e6c986a15a7cf2cf12715e5ce52719412700068e, 0x84d1df0785ea67023019801301268c7006f30176a069f69e13d24e17d2b62b10ab1211175d55e91852594a08648651470da85685885930673b82c73d2d712e84771430a2e55b40ab00000f0016fe0c50130028aa0077001d96f30175ea6a06f8, 0x12125f1de50757d1271517963ec10273b73d0c90ab0007aa1d23d808112c15100073574c12c00068c1de84d68e75223677868d7aa2983d87a712700000c58e6fe6ff8645c612100000200f0018aa0076fe6ff11e0f80c515e6212ee68e00c58e, 0x2677c93224f40ab00000f0018aa6ff7c47c50620ab00007900f0018aa6fe0c50830940ab08300007800c58e84d11e0f81987d200f0016fe0c50138aa68c68e6ff0026f30175ea6706a069f6f869e80115e1df0ab1892c80c63175d54c02c42cf, 0x54f0c600008300f0018aa68e00c33b0780020070127001d96fe6ff5ea6706a069f6f869e5522677c97dc7d83234c34f50f85cd1402ee2f31025e95381890c500005a08300200f0018aa00701268c7001d96fe6ff6a069f78541a09c11a0ab552, 0x12125f1de50757d1271517963ec10273b73d0c90c600000200f0018aa0070126f301754c54f31311e00000f0018aa68e00c58e84d1df0025ea67023015e01300701268c7006fe6ff6f30176a06f869e4c08b31ea7bf82e31386a1e05d92c814f, 0x6ff0175ea6706a069e76882c77614730f4ca4bf43e82e1521852590f886a4394085e402a08e33a6c98e96806ce6cf14f00000f0018aa68e00c58e84d1df0025ea67023007807900768c6fe6ff6f36a069f6f869e8012b60c67c911e1892c42cf, 0x68e33b00200789f8a36c78ce6c968c0785ea67047933a66c32311b73b58e73d15f82c1450c57c50796fe6ff58b2ee5874d627b3fe1211560000c57c50c60026f32b67c408300f0018aa68e00c33b07607858e01300789f8a36c78ce68c7006fe, 0x1300f0176a08b354c15615a0007cf0c57c50c60026f32b607800c08307901300f0018aa00768c68e6fe0175ea6706f869e8011892c82c42cf4bf11b4790da82c19c5072fd15686a2f66803075271941ad58451a26c15600008300c00f0018aa, 0x8022bb04c66c17600000f0018aa68c08333a19c14f0025ea67068e2fd00c58e84d1ff6f30c52b67c407607800789f8a36c78ce0176f88016cf6ce1652c402a11e13d54c43917f7c77bf1940da51a5271c516d0006c98e91650000026f30c52b6, 0x73b73d15f2fd7c50c607600789f8a36c78ce68c0176a006719c33a16d1766808ea3075277cf5552598650681a570870233e31d46116d0000026f30c52b67c408300f0018aa68e00c33b00768c0175ea6a02c402a11e13d7c917f7c713a555436, 0x6f30170c57c50c633b2b61d970014f1024f058e84d1ff15a06d43e4790073131940796fe6ff6f869e80150026c16d58b5872ee0c60000025ea67014f2f60f800c08300f0018aa68e33b0136f30c52b61d97000781024f058e84d1ff15a06d194, 0x6f30c52b67c507901300f0018aa0077006fe6ff0176a069e82e58b4c02ee7c91565e914f00014f0026f30c52b67c500c58e84d01300f0016fe6ff0175ea6706a01ff0c686a82e4c013d1560c600007800f0018aa0830025ea67068e00c076013, 0x7543e09c7b489f8a36c78ce01270069f0f886a0b64450c410705108d6d614f06c1650898b36ce7c96cf4c368002915244308d0006d66d708e82414f00000f0017006fe0026f35ea6a06f869e0c52b60c614f86a1e00c41ea1560c60000c6002, 0x6a069f69e0c67857947957b37b441a09c0940dd0754ca43e13a0380f886a08d0b644589b05f1070ae6d614f17008944308d0000025ea0c67946f880169e00f0018aa68e6707b32915071700070136f30176a00947950dd4ca13a08368c78541a, 0x6c78ce68c7001d96fe6ff6f30175ea6706a011b4794f019c33a25c45b7cf02a8b31ea16506d6ce8eb0c63d808171333d31c4600c600008300f0018aa68c19c70870233e31d4610c600008301300200f0018aa00701268c68e7006f30175ea670, 0x176a00380ab4ca08d07900f0018aa68c68e6fe6ff5ea67069f00c58e0c584d7c47c52b62300414c013d52025c2c42cf16b57d13d0000026f30ab0c50c62b60ab0000c57c57c408300f0018aa68e00c33b07607858e08d07901300200789f8a3, 0x5ea67069e7947b409c89b10705f2f60ae6d66d717082444344008915a00001300f0016ff0026f301769f0381561170412b61560006a000f0016fe8aa68c6ff69f13d88178541a0ab03808d0790130026f30fa4a07d21af25c1560000130026f3, 0x7c47c543e5207cf8b306d4f05e41020ae0000f80b60026f386a08301300f0018aa00701268c7000175ea67069e7857947b441a09c89b10705f2f60750ae6d66d743e1708244430890ae0000f80b60026f386a01300f0018aa00701268c700017, 0x58e84d00f0018aa68e2300c57c57c40780b608d08307900789f8a36c78ce01268c69f7cf7c952011e16b13c2c41016c94d40c50000f80b60026f386a08d08307901300f0018aa68c68e7001d90175ea6706a069e4bf0ae00c0780c518503033b, 0x8aa00768e7001d90175ea6706a069e7bf13a15a00c07833b0c60ae0c58b316d06d4f05e41020780000f80b60c600f0018aa68e08300c0760026f386a01368c6fe5ea6a06f869e1ea43218513c5d911e16d0001be2fc52d11e0000025ea67000c, 0x69e0f886a0b60780c67957b409c10715a2f66d71398240780000026f30176a00130f80b60784c004108300f0018aa00789f8a36c78ce01268c6fe6ff5ea69f4ca0fa88119c16b13c0c52f57d86c95710780000f80b60026f386a08301300f001, 0x2c45075c625f05a00008d08307900200f0018aa00701268c68e6fe6ff5ea6706a069f6f807803805a0ab13d7857b441a88189b2fd0ae5521172677c95060fa7dc3222ee7d22460380007c47c55040ae00000f0018aa68c68e7000025ea6706f3, 0x15686a0c40f80b608d0798aa68c6fe6ff5ea6a069f6f869e80152025c8811be1e02c45071ea25f2cf5c60780007c57c40380026f300f00170015686a0c40f80b608d0790138aa68c6fe6ff0175ea6a069f6f869e8010414c052025c8811be2cf, 0x7d84c30020000380026f300f00170015686a0c40f80b608d0830138aa00768c68e6fe6ff0175ea6706a069f6f869e7c505a7bf13a0787cf8b31ea52d1e01be78579479541a09c10717007506c2524321470130007c57c40380026f300f001700, 0x7cf5571ef4fe05a0780007fa3055de7ec1884ff05a0000021d524e55703800000216017d5570170000027b76fc1147c955b0130006fe7d60010120006ff7f300100f00069e69f6a00026f300f0016ff6fe8aa7000070121560f886a013267873, 0x14c12e84477a75271f76571403e84971513212c70e08d5653c00b966137037d67308d00068c0060c139547b68d14608d0003956ac08300068c68e33a73978411b58e73b82c73d15f3514af0790000026fc7b716f1a000122e0130040380177d0, 0x72f0a50154ac0a500000273978458e84d7d07cf7523c83da4db72f0a517967f4ac4d50331d47ba45d77a5c60dd2ad3f10ab00073983e4047524023df12809c00000227c55b73978402758e68c14544868e73b82c73d15f46e3518588598473e1, 0x8368d37067337d6fc1d94c91451be55b73978458e1802be02708d14713944443607f0af0a409c84614d0ab7783f90a50b670d7170956930c13bc47d2e326440877a1e708d00073977878458e84d79f74771c10c0b60000027397843c83da4db, 0x8d06707e02600c58e1800270984440a50d245a29486506808d0007d07cf5c231b5ac5081940a500000207e1d900c58e18002744413973b73d15f1a570870234f4690980000027d07cf7957b31390dd44409802645d02600000227c44868e68c, 0x2bb0274441390d273b82c73d45a0c98058142942120735513d87bb4f85d55872eb0260007d07cf52050831b09800000216f7b76fc55b1a000122e01300427c4481d94c913f68c68e88441f8271b86d47cf6ae1be4b714507908368d37067337d, 0x58e84d6fc0011d94c98277d01390d273b82c73d15f35146e83e3e185828b75220814c76784758840b7657141d20f72eb1eb12c5bd15856508045a8058142944582121215d50500ab0003d00500500000026fc55b68c68e1d907e02600c58e180, 0x1802be2bb0270ab44443607f0a40b627a2940b903f2125030c486a0655d51472eb82c0260005de59224e0c400073978468c7c57ba31b5512d815e0615d559286a0b90007397844085c60617c58057ba31b59255186a15e5d50b6000002739784, 0x7b30dd0260000026fc55b68c0011d97d002669b1370dc6a56a77946aa1802be2bb0270670c54444360b60a402600077478558e68c68e33a11b85873b73d85684215c15f3e14027520c50000026fc55b68c68e0011d94c98277d0079026739784, 0x1fd2532d70b900000268e0c500c68c1d96fc7d014713911b44443607f07e0a40b627a2940b903f5030c40650b60007957b30dd0c500000216f7b76fc55b0781a000122e01300401727c4481d94c90e113f68e8098841b86d4098026892221795]
private def sub_c_0_8 : List Nat := [0x5924fe7fa0b60000026fc55b2b603867101768c68e0011d94c98277d07cf0c500c58e2be2bb02722184d63e0b673b82c73d15c0790b94fe7fa7c20c48052945932d706720f0ab5c64244360500ab00082c00c58e84d86a1ef5d54242eb7ba501, 0x7cf0260cc0ab09c7857957b441a0fc19c25c58c7ba7c288102600000268c0cc2b668e1d97d000c2be2bb02722163e0b613911b4444365c207e0a47ba55116b57d67409c7c20fb58c09c00068c2bb2be00c58e68e7d07cf73b73d15c0798680b9, 0x8500bc07e41045a2530ab0000022b60011d96fc7d07cf7857947b441a83301616b19c7c25ac58c8f305743e06c01f63e44407e09c00000208d16f7b76fc55b0781a00011d94c90e180922e01300403867101727c44813f68c68e88441f1b87d0, 0x10a6731ef2b35900b90004ca4dc20f0b600000c58e84d68c2bb2be0cc68e6fc7d05c28687ba55116b16c0ab7fa7c20c486a1ef5d54244cc1f94776740ab0002bb7d05c27ba55186800c58e84d0272be7cf58c4fe1fa0b97681f97763ec312674, 0xb97c23e48f34c616b13c83e56c85840414c75285a73c0b440277a06d79f33f31e17b48a0e909c00000c58e84d22100427c68c68e0b616b13c83e85840414c75285a73c40224c71f84977a33f7903dd12812a17b68d15c82c7140e936e4cc1fa, 0x8f34fe4c686a16b13c1df58b83e56c8583ec80540414c76551575273c3ff06d2dd40277a12c44167233f70409570b68d53e36e0ab0000027cf4b76fc55b0042b603867101727c44868c68e8270017d009c00c58e2be2bb22163e0ab33a07633b, 0x21471d63a0340c600063e00c58e84d27c68c2bb2be00444868e00133a19d33b0ab7c20b616b13c1df83e8583ec40414c7657520b43ff40233f68d29836e5b267331e2bf6380ab00000200168e00c33b19d68c63e33a58e84d0cc1d97d07cf3e4, 0x27c68c0017d02bb2210ab0c63e44fe55186a15e5d50ab00063e00c58e84d02768c2bb2be7cf4b70cc68e7d07fa7c20b615e16b1df16c5d53ec86a59280529412159386405085883e43a45814c40405b0d585a73c2084a373b73d2d777a41d15f, 0x1727c44813f68c68e88441f8271b87d07cf55b08d0264b70cc09c0ab7857b37b441a83309401627b19c7c21fd8f34fe80586a0c605706643e5035880460d58808fc0260007f97fa3026210d50007c27b862154019c0c60007cf4b70042b6671, 0x1661db80980209c00022e68c68e1d90b827c4486d43d274300c7397861a67713542181661db33921e77280282167379e4c93700e18044f83226ae63e6d620d31435a56808d0000021a000122e16f0130040782b66fc7b71d94c90e1809038671, 0x12d7610ab00027c4481663392498028797a12d287b0f700069e27c0ab1662f88020ab00068c68e80727c67483e85840414c75285a84973c40271f76c77a33f73570417b68d70b01d36e33c6735ef53e1810ab0001d90b827c4487437861a608d, 0x73570417b40270b89677620861d0fa84233f08a68d36e33c56553e7f961a53638708a00018d0fa1375517c521203f0fa0007bb20f22d5572b61370007d07e75530fa0000f08591f80f700084d22e0b80ab17c3fa41e8747347083c70f77aa852, 0x27c0ab4c98090e111f13f08a5d37c41691b81af18086253803f81431b5110ab0000b822e00468c68e08d8076fe6ff27c4480e111f15013f5d35888ab58e2bb18025384d2181db8658648582f82c00f785a84973c40424c71f76c77a7522223dd, 0x8a58e7948ab1668028044c90e108a00022e68c68e1d96fe6ff0b827c44884d2180ab18d4c98090e111f08a5d35887c41698ab5512bb08a00022e68c0b827c6d40ab78541a7948ab33a16680c6ae7f97cd2e70ab0000b822e0048071d96fe6ff, 0x12801d3c582c1a706a52553924208a0005387f90b84485d35d211f3372b64b00fa6404ed1311370001064fc0fa00033b58e84d8071801675e95d38143375250f700009c08a7ce6ff0b827c8211667931805e97f95d25877c50ab0001d90b827c, 0x62124e05558567143e0460f700022e68c68e6fe27c4487eb7fc8860ab00009c0b822e00468e8071d96fe6ff27c44808a7ce16f7eb1e17fc0ab8ab58e84d2181db57a33b0f75388141372538642c02f883e40473c15d75222277a84940217b76c, 0x27c2e635a67359e36e25a68d13d0006fe18d8058145015e92127bb2bb5511370000b844822e68e08d32307000468c8071d96fe27c6d478541a7947958ab7871972171158028214384c907e07f0e111f6ae63e8616918fc20d3147f97fa147557, 0x7c224e17d2b67bc5856715ac1fd55186a80518525962145a4b786507e07f0dd6ae63e6b06b26916b982c0216b11f213d6b514d0000041ef68e05744813d14d37025a30459e13d00044868e21868c27c62b68d16e36e46f67322014d00068c448, 0x44807080727c68c00468e32358e84d21813745a07f01907e8fc14d1d224d7aa01900058e44807080727c01914d6d68924f807e7182493fa08171334e32946801900006744868e3236fe58e84d21818d07000468c8071d931520e5675577e7, 0x7f97fa07f8135016217ba1c931b88655121d1850194b713d21c1c03155ac2594088560611476ae69101900000467158e84d44868e32367483e0618584046ae6b06b26918fc14c6b16b914731520e85a1f282c5855ac55771f6b504617d13d13d, 0x20e5675ac7e706100058e84d44807027c2f867483e85840414c75222285a84973c40271f76c77a12873517b71d1164ae4364b60a706100015011f0e10b844822e68e08d3236fe0f758e84d21818d07000468c8071d927c6d45027cb13759c45a, 0x58e0701d980743811573d73b15f15c82c84d1db3236fe21818d86425327a1da5e93e10d51378fc4f871884008171300332946813700031520e5675577e724e5ac13700044858e84d1db8071d96fe27c07f06186407e27a6ae63e8fc31426d, 0x32b6d61ae73571467331520e30336e35855762d24e0216715854352e508062e5b45653af01900022e68e0b844808d0f758e84d21832307000468c8071d927c6d40191db06143811573b73d15c15f1372f832c83e3e185811675212e7351d2019, 0x8d22e68e1d96fe0b84483230f758e84d21818d0ab4c901901900011f0e10b844822e68e08d3236fe0f758e84d21818d00468c8071d927c6d40191971801665e967483e7f97fa85840462114c75230085a84973c4026ae63e24c71f76c79012a, 0x6fe1d980722e68e68c00408a0ab42d4c98090e113f0f70610191807c41691b81af5e986281403f51131b0190000b86ff08a0ab44822e68e09c3230048071d96fe0f758e84d21818d4c90e113f0197c41691b81af86253803f81431b511061000, 0x7d07cf00c58e28d84d14713911b2181f576877630f2ab7ba20f03f5c21fd03b0dd56707f3ec43516706d4385950430800007cf4b706100c58e18584d2180b64c61fd7ba0610007d07cf7857b441a8332eb19c7c26214fe86a0610000b827c6ff, 0x7b76fc7d07cf88401703850819c58c5c27c27ba8810190000027b76fc1b81a016f00182741f8841d922e8094c968e68c13f0e101344827c0040170386710782b60260190610807947957b40161661471f504c56474343807f01600068e1d96fc, 0x618701d50cf24e31b4c21d97f859d88d8955de5077f388c1e50190000021e17ce78541a7b76d46fc7d002616017d1948955ac1d933a11a4c26ae4fb67111f0610007fc7eb78541a7947d07cf82f5081ef16b19c88156731802600000278541a, 0x6f66d61140b82c37c90138121684c57ce1d97f888d55011f6f57dc3230704378d207c82c03b14b0610000026d46fc7857b441a0196510046f76f61140b82c37c90874c55501d901900000279568e7b40fc0c568c0167b76fc7cf0197eb7ce1e1, 0x89568c0166d47d008a44827c1394c42bb02744307c03b7cd30581562158b3e45117c58f455155715e2210a58921c108d0007f88107b76fc2c37c90131778127ce0c408a0007eb7ce7fc57a03b23007800000201900c68e0167b76d46fc651004, 0x27c13921809c03b21207c2ab7bb7ba20f1fd5c25670dd10f3ec86544016727a06d4377dd59804308d0000020017f30616fc8950197d07cf7cd30558b3e47c52ab09c0000026fc7b706168e01900c58e84d0017f37f882c11b14b07803881011f, 0x73b68e00c07633768c11f17c3364d08ba04645427b85515f83c3fa41e70c2497347263f13ce79642b76279f12a1a73c409c0000027f88100017f311f0616fc89501900c58e84d68c68e0167b77d07cf76882c77611b14b30f07803808d013448, 0x7cd3055d609c0001a07ec5118a400468c68e1e56f880781a7b77c67f37d611f27c4486d40d80ef1ef86a5d67fa7bf7c25894c05527ba7fc4cf59d29388a00c2bb2531484f789211b1c114909c85683e4044d075240233f68d3956ac09c00082c, 0x15f83c17c3363fa41e8ba70c24973406d7087260ab33e4333f13ce46105c79650f42b36d3c94d24ce0b701d0003ee3ce70276910c1ac7ad0ab00074f4cc4d00b507b43383e40406d7524a84021791a701d01d0007f37d61a07ec7c67b709c4ff, 0x12a1a73c40b50007f35d209c7d611f1a027c4486d45d67fa7bf7c23055a450055259281a8076f87731e58a47ba7fc29d58905a68e68c0044c910f20f59d29388a00c1800272bb2531483370764f789211b1c114973b50827b0d243701d855856, 0xc17c0b779e77879675275e4057a17180827813f10b700001808217a0820007aa7147184310b73e175224c83f0b700073b15f10d73d40b8432690b70003d009f09f00073b00c85585615f83c17c3fa41e70c2497347263f13ce79642b76279f, 0x1e56fc7d07cf7f35d211f1a027c4486d400c1800272bb2531482be8921c14a050814927b0d243643707c0f714b11b03b5d50fc11600000c10f74f73b82c0b54cc20f4e009f8ba0b783e4047522142084023df63a41d31e7a96381d22d30f7000, 0x3f4c95006f81160005114ff6f880911600009c7f37d611f6d45d201d7cf7d06fc4fe05a7fa7bf7c23055a45005928076f81e58a42871e158968e68c0044c910f59d11678578783388a8611495c27502510fc5d501d00059d8a400410f68c68e, 0x6fa7f85008a40042b605a7d67f381a7c51fd5a410f68c68e59d82e7c478578783388a12a62174f1fa57a12a0007857877d67f37c582e6fa7c47f859d8c55a450068e00481a0fc10f2b61fd05a88a62112a0006fa7c57f37d611f1a011629d1e1, 0x7b27b6914541c101d0007d67f37c582e4e500c58711f74f73b82c1fa0572fd55313706d0b740885683e4040fb4167522084023df41d79f33f76c7a92557147181d203e61a7152c602c48002c00019c11a45427b0b50b70b70001064ee137000, 0x76c78e3df40e20702c00009c7f37d611f1a027c44801d7c56fa58782e1161d97f85a45d450081a6f88a468e68c0042b610f1fd05a5de19f7ce2f97d020f12a00c1800272bb2534e55d902c0fc14b13911b5e443757a06d07c0545641f940840f, 0x1800272bb2532b22be8921c14a050814927b0d243643707c0f714b11b03b64057a05106d43305b52368079605040817c02c0a970871a7997250a83fa60923402c0003d00a80a80007187a323571a4840a90a900040800c7aa7147181d28401a5, 0x5de68e68c0040ff4fe4c910f1fd02c78541a79486183317c1c114950875027b27a1a617470871a7a07a579e7788267527814053f170c01d0007d67f381a8a40041fd0ff2b67e910f68c68e7f98077735d41e57cd7bb0f811f1a027c4486d400c, 0x79579478705068c68e7f37d66d458901b16b19c0d41c163e8616d63050466210fc05743e0a90001a08a400d51105000011f7f97cd86a00400d18b02c00009c7f37d611f27c4486d401d7f90f87cd5a450059281a8076f87738a428729d1e1589, 0x1f88f0466400f757a3373363d274377070871a77201824d82612d70e0223e73c96461821eb2420c349601b00079478541a78768c68e1de1fa77b7432642491743fa83570875271a7783f985d3c97990420f70001a051177380778541a17c7a6, 0x82e4c17c227b2b65c207533619c4545080468168ba1693378725047434ca1fa01b00078541a17c7a67957947871ef0ef0500d868c68e7f37d611f1a051181a6f87731e50a97fa7f84c24c92b67eb7fc5d67d088101b5405088040fc057302432, 0x7d07e75530a900017c00c68c68e7f37d633619c3378ba01f04676882c84e11b7763fa30f20b40f27b33577b7b81871114ca82e01f00019c07500c4320b711b01f0001ef0ef05068c68e7f37d611f78578741a17c7957a601b28729d1e1815587, 0x49b0b700028728e5115361e50a900000c1ef0ef68c68e7f37d617c01f2043fa41e7347087023c73170a97c57ba18755185f27b50816b7aa85282601f00000c20485368e0a95c285e27b0a900000c68e76884e7763fa30f20b40f77b27b1115c2, 0x401b27c18080c68c2bb25301f20900c40885814c85941673c77a7494041ec84b75240284a12882c20876c79f76643125561a70d70b3dd84471d70468e7d61a067337068d6d50b30a90b75367c41e522d51133881553a3050b70007170ad394, 0xa100001d02c27c0500d844809c00401b18080c68c2bb25301f40800c20985885941614c73c77a7494041ec84a76c75240279f76643125512882c3dd84484b1ef0ef68e7f37d60b736e68d33f31722d5c27c50b70007f301d02c0500d844809c, 0x84a3dd79f76c12884470d76673b82c17b71d70b43115c20825561a0b70a16730a937082e68d0de0c322d33853a6ac7ce2f94d014801b0002b62c64e56772bf0c300020861a79f76668c68e36e0d768d4374b233f0a122d7c46fa2b64364ed59d, 0x68e7cf2125e92be2bb1805517bb7ba16920f5015d51fd5572530fc5672212d710f01d0007f37d611f1a027c44809c01d02c05068e68c0040d80ef1ef01b00c1800272bb80c25301f40820985814c85941673c77a7047494047521ec4023ff84b, 0x7bc31344827c0703233156216d68921c15084b714902c55b21d1c021c4d03b167337000668d6ac00600000c58e84d1802bb2bd55107c1fa64082c14b02c00011f7f881000d01f18b7cd01f00011f00d09a18b7fa81d7f201f0000026fc03868c, 0x2dd55b82c2185514c611b05000000c58e7c27e77b87bc5405084b72ea2eb76882c77631211b0dd3ec86579625942e5518511de0500008002da02c00000c58e84d1946a07c27b87e74fe1ef10f4cf8105111e568c68e86a31858b7c58197d3321, 0x7c27b87e71944fe1ef6a031886a7d632158b7c55d67b755710f11f4cf01f68c68e8198108151a06d400602c27c05000600000c58e84d7d67c27e758b7c55d67b78151a05111e57d33217b84fe7bc7eb6a06d444801b0501851c10d463e6d62b2, 0x12e4d004679f76571443470d2e507d5b856515b02c0007c27b87e71944fe1ef86a31810f7eb6a06d41a011f7d64cf81532158b7d381081901f7c551168e68c5d61e57b755700678541a7947957870c60fc0574b71c116b89243e88f0060007eb, 0x208d01900c58e84d1144481f568e21827c8197f88100017f311f0616fc89568c0167b77d07cf03801b32301d7cd30562158b3e44fe0fc7c58f457a5510ef73b73d21d00615c15f5ac2592b53e17528c08658648582fc08483e84740214c, 0x15f15c8100167ce7f81e15071e527c08d0017f389568c7d07cf59c01b4d625331b3510b525c27b05000008d7f88100017f301900c58e84d68c68e7b76fc11444827c2181f502c7eb7ce1e17fc5e959c57a88625311b2b573b73d15c15f4d602c, 0x1c08920833b168d67337009a00000201900c58e73d73b15f15c0616fc7b77ce7f88101e10c41ef0ef7eb02c08a27c44808d81900168c68e3233375502be0502dd6d68ba4cc33635105000000202c6fc01900c06108a44868e32355058e73d73b, 0x7ce7f81e15071e50616fc7b70c486a7fc7eb02c08a27c08d59d0017f301900c58e84d68c68e6d47d073b73d05057a2301fa62109a5e959c2bb2534247c55c20c90d209c0500007841800272be4365c602a09c00027c44868c68e2dd2f16d68ba, 0x1de8645c60a100086a0ef1ef5d54c12b609c00006102c08a27c44808d59d7f88100017f301900c58e84d68c68e0167b76d46fc7d07eb7ce1e17fc0c450786a1e505011b0fc13957a62123009a5e959c2bb2534247c509c88b864050000810016, 0x1df2f11491c11c00a98641272531de1514587960515230a100000c58e84d68e1fa68c2d885814c85985a73c2e377a23720826417b5284cc2140a90007bb1e581959d84d68c68e7d07cf31552b8e51c08926da05b1491c143a0980511df6dc4e0, 0x15c15f0a919c0c95080a10004af3510a900000208d01900c58e84d68e1fa06102c08a27c7b76fc05055b18002768c2bb2be0384488197f88100017f311f8956d47d07cf09c5865004fe10f0061e530505a2120c45d52877bb0a12215c201b892, 0x4610d75c750f3690d80000405600d700073b00c58e6804ba7967990810a841e68305c0c600073b7bb0b70516804ba7967990810a841e68305c0c30004424580d20b70000026fc7b706105003808d89501900c58e68c68e7d07cf0a111b73b73d, 0xd800000c58e84d01824d77834031f20822c63a5f10152d376f63829a3636770b70007d07cf19c50800c58e73d73b0b70c60d870d79979f0f70aa77857e7520aa00072371603341b0f700019c7d07cf7170813d83fa41e70233e72670c24905c, 0x4927a73547521917143df15173110a0060007cf10f00c06d4337d068c58e68e11b73d73b15f15c0a919c5080761800272bb2be0c30aa20f2d72533fe4580c60b77997170813d83fa41e70233e72670c10e05c4610d85c750f3690aa0000405f3, 0x5d52eb01d0000020a102c7b76fc05055b06103808a27c44808d81959d7f88100017f389501900c58e84d68c68e7d07cf11b32333773b73d01b15c15f0a92eb06719c3365088ba2dd5865004fe0061e530505a2f12120c42212870aa1530e63e1, 0x7d07c52b603f5de4ed0ef01d0000020017f30616fc89501968c7b77cf02c08a27c05003855b2bb0a100601d57a5511fd7c50060000020060a101906102c08a27c68c7b76fc05055b2bb44808d8197f80017f389568e7bb20f3e45573052b601d, 0x6fc0061721e18090017f311f06189501900c58e68c68e6d47d07cf11b33773b82c73d0fa15c15f0a962219c3368ba02c03f05024e53250886a17758b09a01b4d62963fe0b502c0005de4ed0ef0500001e180531b53217744801b2dd02c0006fc, 0xc58e84d68c68e6fc7d07cf1852bb5084f25501df25928b86508d0000020017f37b76fc0061727fc7eb57a06111f80901d1e189501900c58e84d68c68e7d003f5c215e1df05024e53286a1775d54482bb2592184f255086528b0500000027b7, 0x11f7f30068091727fc01d02c05027c1147c91130060000027b706100111f7f30066fc80901d1727fc1e17eb89501900c58e84d68c68e0166d457a05080531b51153286a1770ef4484ed21808d5d542415e82c0a51391c14f2892221050000002, 0xa15077f97fa03f62131b15e5115ac1940aa0000028071d96ff00c58e84d68c68e81486803115e1df86a5d52bb2594c554e86528b0a10000167b76fc7d07c52b603f5de5070ef1ef86e0500000026fc1142c37c94c502c0000020617b76fc001, 0xaa0170384c911f0e16710504ff5111ef8148685570b755b5e908008000086a00c58e68c68e2bb1802215d55388920662ea29482c8650dd0b70000020061d902c27c4487b76fc8098076ff06101900c58e84d68e0167d07eb1e17fc57a218050, 0x15c0796ae8928fc6913370aa1e10b76710c316017d4c20060001e151167153286a1ef2dd86e1480c30000021d50cf24e4c20b70000028090170384c90e14ff86a1ef2dd5571480aa0000020061d902c27c4487b76fc8098076ff0610190166d4, 0x1ef0ff4a08e20cc53806110506100081468e00c58e84d2302180a106533b0610000026fc0b77b78090167d016017d1944c20ef5840317fa01900000268e0167b76d46fc01900c58e0610066ff1d980780902c44827c08032311b33b73b82c73d, 0x21868c0cc8051d919c13c0b90f41df2944444361210a40a100000268c16b8148070cc5381d96ff0a147713c57d0f44444420a40800000021d980702c0040196fc0b727c4487b78096ff00668c0167d07cf7eb1e17fc05051153280581486a0ef, 0x7b76d46fc7d07cf6ff1d980780902c44827c0040b701906141f4c911f13f0e16710505114ff4a080581486a1ef0cc1fd5574ca53883316b00c58e18584d21855b2be0272218924cc0801690a18685d515e01900000227c02744868e00c58e84d, 0x5320ef4a686a02c4487f300668c6d47d07cf03f0ff58b0654a009a1c27687763ec30f1df13c5c206100000200c58e84d1ef0ef86a4486fc89568c68e7d07cf80513b0ff4a04ca1c123021889209a22182c5504c511505000000200668c68e016, 0x7b76fc17202c7eb8951e153201611f0ef4a64ed05000c58e84d1e586a44868e7cf2302180617d20804b73357bf15e54005000000200c68c1c10d48928ba2212dd5504c582c1150800000020197b76fc17200c58e84d68e23001689500111f1e1, 0x7f301d00668c68e7cf05057a2a04ca0763231852bb7bf19844533555054025928d1f52ea8654080730687687763d83fa7783127081f67aa40b06171a60279929b3c94df0ad0500000eb40b10d31231108642f7900610000026d40060190017f3, 0x6d47cf00c58e84d05008021808d0a12218921c14a03357bf15e54005000000200c58e84d5504c532311542482c0a100000c57a2a03232bb5d208000000200c58e84d0160196fc89500111f7b71721e15320ef4a61e51ef86a02c27c4487fc7eb, 0x68c68e0167b77d07cf17202c01d7eb1e17fc53227c86a0ef1ef4a61e50507857b441a8810261054a00948057bf57a54032206601b01d0000020160196fc89500111f7b71721e15320ef4a61e54ed1ef86a02c27c4487fc7eb7f301d00668c68e, 0x201d81959d7f88100196fc8950017f300668c0167b76d47d07cf78579441a86102683205050809405000078541a79481959d4dc8321694b70500007c20268f286a0260007c28158f25110ef1c14a00260000020196fc8950017f311f006, 0x6d921808a6d66b20067cf8190196fc8958107f80804a016c68c16b00111f0167b77d01ef08d2dd2db76882c7763ec13c6743128501df0bc5ac40b06c77843475207c3df06515908a0000026d76d900101b5e952b22154d08d0000ef10f5a4080, 0x1e186a1771ef58b44827c55708d2180cc13c19c33755b5382ef0b909a1df3ec0310005c209c15e08d00000205000c58e84d01d7f80196fc89568e7b76d46f48926d76d921808a82f5de55b22108a00000201d05000c58e84d68e6d46f48926d7, 0x4a01850260b67c27eb3e42124c601d0000020067cf01d8190196fc8958107f80804a00017f368c01608a0261c103102600000205000c58e84d68e0067cf01d8190196fc8958107f80804a016c68c18559d0017f311f0167b76d47d0511031287, 0xcf24e31b2c20b754d03f7eb1e159d8195de8330b65074a017700c58e1c118516b44827c84d6ae8926b22182306d652b69155039e68d36e67335a62b2bf1d224d4e77a915973b01d0000020196fc89500668c7b77cf01d8107f859d819050080, 0x668c68e0166d46fc7d07cf01d6510046f66d61140b82c37c901302c8d107a7ea5507eb7fc7f859d5076f54dc4c31e57c54b788100c58e32384d8d25c216c3ec1df01d0000020190017f311f00668c68e0167b76d46fc7d07cf89501d8701d5, 0x20167b76d46fc7d07cf68c00601900111f7f301d7cd3057ce83981558b41f0138107f87c54480048f38950382f919f5110804a01c189288f43402643e07405462101300000268c68e16b78679458e22184d55b2180260000020190017f3, 0x7bf0804a00190000136f37d07da0197c05ac31816a5c20190007da7c37e30136f37d00167fa7bf01910f0805ac8a70190007c37e30136f37d07cf0167c24ca1ef20f0080190007b17d03e47d34c60160000026fc7b701322e00132e01f172013, 0x6f36fc7cf01d1af16017d1948956ff1d98a60b74c20a50ef1337c08c64b701d0000136f36fc7cf01d0cf0b78198c54a001d0000136f37d07cf0195087c42b68a77e67e27c03410802ca4bf01d0000136f37d07cf0195088a77e67e27c00167fa, 0x8f37c257a6ff8d055001d0000136f301d7e37c37da02603124e2b60190190000136f301d7e37c37da0266fc7d07cf0311ef1d585420f4fe57a7c203100001d7da7c37e30136f37d054a31810f16a0db5c203100016017d19454a026000002013, 0x7c97cf01d0310507ba3e487d1fd2ee1f75673130500000136f32b601d03117d24e0190077c97cf57a1fd21b7d254e4c37d80500000020130190077c96f36fc6ff1183185677c221b3e45504c37d80310000020130190077c96f36fc7d013620f, 0x17d68c1d98107f886c0010806215d507c10b2c82590675e904b3064405af02108a00000211354e59d7d84c307a0000020130190077c968c68e5ea6706fc7d07bb7ba87d5c209415e00c58e5d584d2c823055b0740000136f32b617d24e019007, 0x185a73c2e377a75226417b8964028493fc1287764f54f10d507f5e905f2f647262102130656909c0007687763ec31230f79642e8658511de08d0000500135ea67001968e7d06f324e5ac09400c58e84d23015e0072b60747c96fc07a1f3210, 0x1901300789f8a36c78ce68c5ea7d00672f53068ea5af2940a40001022f64f10a10000020136f301900731308a68e0507d024e5ac09400c58e84d1df2b60747c96fc07a2185ea67023015e7d81f321021b68c2c82594c986586485804b14c859, 0x2e377a75223771f2082644026140aa41d34b2b847303600079f75273978474712c14c40c7ad0aa0000020136f317d7f924e86a5a401968c09400c58e68e84d1df08d5ea6702302b60077c96fc0a12f64c98241896d74b00a480710b0010a4000, 0x360004f55ee10209c00001968c0507d00136f324e0073135ac09400c58e68e84d1df08d08a2b60747c96fc07a2185ea67023015e7d880d1f321017d09c5d57f986a8670a45e91890362cf52d4ff80725f0018658648585af14c85902185a73c, 0x86a4fe0f82b60077c90a40a110f4cf08a0000020130190076f32b60500747c96fc07a1f321024e68c68e5ea6707d03137d85ac09415e00c58e84d2302181df08a0360f87d21336215d503f4cf2c82595e986586409c30604b5af00102107f441, 0x5e952d18903600000201968c09400c58e68e84d1df08d0135ea6702307cf6f317d24e7d086a4fe0072f68246d708a12f4cf10273b73d15c15f0c935146e4cc30608a00000201968c09400c58e68e84d1df08d0135ea6702307cf6f317d24e7d0, 0x39b3a363b62b6386973a439e6d66d73bc0c109647324265f35f3ae35d6796d937a66c66e3c004a0000500136f32b617d24e0190077c968e5ea6fc7d07cf07407a21b2101f380d03604a0995d28057f986a5c20ff5d409480700c58e84d21808a, 0x4f30b224262c6973ac3ad3ba3951c067a68d62d36933f13567b30314e1c34a21601941b247361404607400001400968e68b5ea67004a6413994f362c6973ac3ad3951c067a62d38136a68067f63836304a00001400968e5ea67070e36d36c215, 0x64c3463c00956614ec2422a747349f02380e80f8102a84f010f0cf5af08a00036836c70e09636647324265f4ec35d65b0a10003ad3b93ba65f1c035f35d37737a39f66e67b38c39065908a0005ea0140096d368e68b67070e3c812873b641399, 0xa16793ba37767b0a438312538233339135f64b65915b36e66c35023356f4d310f04a00068039168365a37a0a400036836665b0a100036c36d5ea0140096d368e68b67070e3c812871769763f3953bc0c168d62d3a439e08a6790a16d61c064f, 0x89f8a36c78ce5ea6d368e68b6707183d26eb1a524c7147177154310423dd70e3c83fa08140212873b15c7592d620a40b1ed3cf7043ee42e1d22663cc18f0cd04a07436d36c21508a3974f33a968d65f4ec1c06d53950b335d09664246f39c237, 0xa40006437172422a709236b6d664c3c064f2770974900a100070e6386d609621447309200001400968e5ea68b18a69739568d3a40c16d367064162c2422a73ad3ac67a62d1c038168067f36363807448e4731d508a0003d0092074000014009, 0x6703b93ba1c062e6d539668d6433a439739f69763f2df36b0a100001400989f8a36c78ce68e68b5ea67070e18a6973953bc0c168d6433a408a3a339e39f62e0a165f3ae6793bb67a62d38135e6c90a435d66c66e3c008a0006d61c064c0bf3c0, 0x64165f6e21c02f46d539535d6df36b62e4fa6433b32af2c182465b6d738064b66039c0ad00068e68b5ea6706973953bc68d6433a42df6790a465d63f37036b35b6d66d865f8243860a40003b339f62e0a400001400989f8a36c78ce68e68b5ea, 0x7591ed3cf7043ee0cd01400989f68e68b8a36c78ce04a08a0a10ad0a46e33974f33a968d64165f1c06d50b336b09621435d62e4fa46f6432373b36793668246d764b6e46e501400001400989f8a36c78ce68e68b5ea6700a10a43974f33a968d, 0x29f0a400024704a3c108a6d66d81c03b93a965d37644882400938d68e6793a00a100070e36b09621447608a0003d40ca04a0005ea6703d27187146eb71771570e4311d21a520a40b2663cc24c0423fa0814021a721a3c81283dd73b15c6e84ad, 0x3bc3966974fa08a00036b08a63f2486433ab39662e08a0005ea6700a11ed70e7176d66d86551c065062a64c3463b93a93c33c224839d69765d64f6373953bc0c137627709748644882449023a2300092262a368d3a433f67957a36731867a5af, 0x63f64e3a939727768d6d53950b362e66046f48c1cb3ba3ab1542372300de27d2f46434bc6792481850a738f3663675656832d02c437c4f77d21184945bb0710710005ea3b23c26433bc3966974fa0a40005ea0a46b300968e68b08a3b23c2643, 0x64c3463b93a93c227709739d0a469765d63f6373953bc0c13762b84904482a300968d3a467936767a29f5af10f1944f05158100710006f01cf0a40000cb5ea6707177183d21a51ed3cf70e3c824c3fa3dd0cd1d236b0962146b300968e68b0a4, 0x63a3b908a0005ea6707183d21a51ed7170cd0a10714f30b26973bc2a76433c33c263f36b64f2770974900710007170cd3d21a55ea6700a170e3c812873b1d22663cc1a718f71824c0423fa0811ed3cf1eb08a0cb03c0716d66551c065064f62a, 0x9e62a37e67337d3582866653bc6422ac0cb49709e0005ea3d212873b4317187141a520a1d269763f65d3bc64531e35a44800968e68b39568d3a433f62c2d33ba62e3031c314e61486a1ef0ef4a217d1af47e7e02ba4c05407c20a10006d61c0, 0x3fa0817591ed3cf7043ee07108a5ea67042e1d270e2663cc18f3c83dd0cd0a14f334b64409e68e68b0c739762e68d3ba3ab3950b362c63a29c2373a164207448c1d50d124e46f43e31e11c54a2502c80740005ea70e6ba0096bb27c4486636bc, 0x5395031897c75e90a100037837c6590740005ea6707187147177153d21a524c4310423fa08175920a40b1ed3cf7043ee0710743b23c262c6433bc6974f33a93ab62e0c700927c44866366487e0710004317187147177153d21a520a40b24c042, 0x62d0a164f09636647323005b2f468438107405b00034623a56731810f57a7ba7bb69f82e55943f24e05b48e58b29f05b0003bc62c35f6796610c112873b7173cf40b2ac0cb38e49f2a70744833031c314e1733466257bf7fa2ee3074bc81a1b4, 0x817592d670e20a40b2663cc18f2d53c20be6973bc05b6ba0096bb27c6bc42662a05b0003c25ea0be6973bc6610c13b23c167071771524c3fa08175920a40b1ed3cf7043ee42e70e3c868e68b0076d339568d3a433f62c67936d36c21538b368, 0x3a970e3c840212873b6610740a139c64b42666b37813e37f3336806583830a422c38d48066c21832b5714d41180740003d40ac0a40006426603600a100066136c3931083ba67b36512539165936e36066b64239c0740005ea71771524c0423fa]
private def sub_c_0_9 : List Nat := [0xc739789f68d8a33950b36c78ce07430a1321573ab67b3823856c96801250a400a39c64266036d1350a70ac4a932b1ad61d4b20f30740000a765f65838d38f66c66f39c3606420ac00037737362c6793680a70007042e51b036a52f0a4000397, 0xa46180a40002fd1ff61433b3245740a400056f4d31d90a30007147183d21d27170cd6eb1a543124c7150423fa0814023f601407105b5ea6703dd70e3c812873b15c75920a40b1ed3cf7043ee42e2663cc18f0a34f334b3a909e68e68b0076d3, 0x1ff30252e5a41be8104a24da13804a0005ea6704f309e68e68d3970a70003c35ea67015c08140b6976426604f334b3a936d36a13509e1c064463a62a68e0070c73ba39789f67b68d8a338f36e6c78ce14338a64b66b35a31e66c3a00a31361ef, 0x3a433f6c76148ce2ea0563036c967b38138f0ac2fa67a5350c00cc7dc17f1b44a246a13802a2160560006f01bb0ac0003d00560560006511ef1d564b31e62a39563a70e3c827c00a66b00913638135a68e68d67a66c3a439733f3ad04a486614, 0x3dd3fa0814027591ed3cf7043ee2d670e3c812873b0143f607105b0742480a40c167015c42e3cc18f36d36a13508a63a65162a64b3951b231e0a304a05665d4f309e68e68d39709e00020f1ef31e5ea3953ba37735a44800989f13668e68d8a3, 0x5666c3a433f04a62c6146d73ba37730382433338d65804a00008a35a44800968e68b6d96d763a05605600044800968e6d72e56d982466c38d3a062c6143ba3773036583330ac0005ea3d27170cd7187146eb1a520a7154311d240b26624c042, 0x4a0a304a0001ef0140743c37147183d21d27170cd6eb1a543124c7150423fa0814023f607105b09e64e36c08a31e70e3c812873b13420a40b1ed3cf2663cc1b25ea3dd7597043ee2d62480a40c167015c42e18f0a765d35a44800968e68b68d, 0x38a6c96580140007147183d21d27170cd6eb1a543124c7150423fa0814023f601407105b20a40b2667591ed3cf7043ee5ea3dd2d670e3c812873b0742480a43bc2063950a765d3c315c42e09e64e36c13408a31e35a44800968e68d33f0ac631, 0x9204a0000145ea7187146eb71771570e3c83d21a524c4310423fa08140212873b7592d620a40b1ed3cf7043ee3f63dd1d22660cd07105b0742480a43bc2063950a765d04a63f35c39d36c66500989f68e68d8a33a46c762c8ce3ba37767b38f, 0x68e5ea6707d00500366ff19a3180015ac09415e00c58e07c10b84d0678582301df14c85908d85a73c2e324c71f77a7522372083dd12c0aa70426417b40240b41d0ec70b7633c534b69739533167a3a701404a61486a5f25421850140007522b8, 0x68e05b19c5081df8651271de1517960363f22ad7a783b05b00078440867413c1de50805b00068c05006719c83d50809405600073978458e0500007b47b37947a73540810731917a470d73172304a0008747b041e0360000136f32b624e01968c, 0x14c85973b73d85a73c15f12e8452e324c71f77a43175223712c0aa17b71d4020e933f68d39533c6976425652d02cf62b2b862c03445549c02106e2985af07400076e78506785814c85985a73c2e371f77a7520aa2644023c812807100076e68c, 0x1824d77812b76172b1eb3e70e829a18f68d3956972614f314462b4a10f70ef10f43b8c60740000140136f317d24e0197d07cf05676e84d0740560000020135ea67001968e2300140e20016f317d24e68c6fc7d07cf76e07605b785067858071, 0x3e506b39540b69729b4f324108a62b2132b856e31e0740000020011d924e7c96fc2d02d355b4c962c21010202367143e08a00001976e7d00136f324e17d7cf01468c19c50804a3d871168e5ea6707b32910c57b47950e200133b33a8fc07684d, 0xe2b087849273370a06b3c900e0006ea69c00e00e00079401976e7d00136f324e17d7cf01468c19c50804a3fa24970c3d871141e68e5ea6707b32910c57b47950e200133b33a8fc07684d0560073ce07479b1e979c42b79f33f1283c97a168d, 0x24e17d7cf68c19c50806707684d0562b67783f98377aa3c924979970e06b7a140b2051e829b40e2590167bf7c243b4e30340740007d00136f324e17d7cf01401968c19c50803606776e84d7947957b37b404a3d83fa41e70870c71a3cf0742ad, 0x3b37fa36d53308a0000367083cf3543fa00e7d00136f324e17d7cf01401968c19c50806768e76e0760562b611b0747520688407a12592ad85205d01687929a7bf7c243b4e20f707400001401968e76e11b0367083c735441e3fa00e7d00136f3, 0x7d07cf45546c02306d62c56e3ba21362b09200068e7d06f324e17d7cf68c19c5085ea67029170835433e0e200176e33b33a8fc03607684d8072081eb42b40d3ed34072b29a68d3956972614f314462b0f745546c02106d0463ba64b5b34fe62c, 0x24e17d7cf19c50868e0e200176e33b33a8fc06707684d0562b65ea67007473d0e672615f10e70c2493ce08a7783f93c976270e06b33f7a140b68d2051e829b39540e6972594f324109203462c67902346136d36850f0d705c3e40740007783f9, 0x24e17d7cf19c5080e200133b33a8fc07684d5ea6707783f90617aa79985a40b3c970c76229b2ae70e33f1283f07a168d3e83950156974f324109203462c4bc0237bf3e043e4fe0ef0150000367083c735441e3fa01968c01433e00e7d00136f3, 0x7cf01401968c19c50806768e76e07684d0562b607476882c20b31211b0157520681eb0617a12592ad3ed24d72b0160e829a7bf7c243b4e20330150007521eb40b20a77e7a106100068e76e11b35441e3120367083c710e3fa20b68c33e7d06f3, 0x7cf19c03650800e0157143d87a708171307370d3c62ad79f70974772a7967313f219100e00000e03606776e3547083c73cf0158652ad83b85b3ce3fe7a23f13cb4183c976270e1281a73c40150000367083cf35441e3fa00e7d00136f324e17d, 0x33c6603240742c85651ff5d34e62ee3e40610000560130190140e20016ff6f32b60077c97b10165d22ee07400071801879e77817517b06100014c71871478470e79f73f74728577883e71d17573384501500076e0140136f317d24e01968c7d0, 0x25933501600076e78479e08a14c40c30e3fa70c85709200079f79e76e85a77d79008a00000276e00e78484d0130190140e20016ff6f32b60077c968c68e5ea6706fc7183d814c01570d06173c77a26467440472407124c33f82c73d68d842395, 0x760566f317d24e0077c968c6fc7d07cf8583fa42940867442c8462491e610c08630e0ab41775212d7617a277a0ea72382c11b0167fa7bf7c22ee4475ee0333234e207429a1855080160000560136f32b617d24e01968c7d07cf4fe0160ef185, 0x6702910c57b479407533e71170870243c82678105d3e783587929a18f68d3956972614f314462b4a10f70ef10f43b8c601600076e00e78406109201614c35785a73c74777a76326476c84900e00000e06109276e78401401968e0130e200133b, 0x79f3c940d01600079479b79c05600001900e05006783d7d00136f324e17d7cf01468c19c50804a83601671801600077800e05006783d7b30197d00136f324e17d7cf01468c19c50804a83677b1eb75279512b24d0180e200133a68e33b8fc5ea, 0x12d70e7233e73c973187a18f4921eb29a3d619168d3ce3956972614f304203550f0242b948f00e0003ce43c7d07cf45546c43b02415550f04200000e05006783d7947d00136f324e17d7cf01401968c19c50804a01679b7987a41e9799056042, 0x136f36fc7d07cf8193e00140b74c21940ef8c60140000020b77bf3e04fe4c20ef01400001968c68e0135ea6706f37d07cf24e17d01400e05006719c07583d5087947b37b40c52910163d274377077133e35470870224970c43c77201824d826, 0x78541a7087023cf79471a7117b47957262ad2b041070a06a3103e73c542040e18f1920ea3d604200070812d3cb03500000200e0136f36fc7d06ff85431854d0240000020161368d055001600000254d10f3134c25500991f301600000200e, 0x4de44502b0310000130190077c96fc01d03107a01d00001444757f0330330000560c57cf43b06106100078541a7113e50c579470871a7b37cf24970c77b74b01882612d71b3e729a18f4bb03306100078541a354794771835752778838755056, 0x3ce03100078541a7087023cf79471a7b301968c68e05624970c77b74b01871b29a68d0b30310ea03100001968e7b378541a79405624977b74b01870c71b29a1e870871a82679e0c509471101401300768c3e506119c0337c221b3e401d3fb0f8, 0x19a16957a07400000200e0136f36fc7d01601948955671d97c20b74c25840ef09e0007cf43b4bc0340740003ce3c672606a00079478541a3543fa70c41e76e84d7087023cf71a7b47b37952ad2b087849270a06a3c906100079404205603170c, 0xb78076ff01401968c5ea7cf1be19c09e5118051fd44758003403400001968c68e0570b30a468d1860a700009e00e0136f36fc7d07cf1d31424bf1ef85420f4fe57a7c20a400001401968c0136f37d07cf07407509e4a00ef1330cf4fe4b77c2, 0x2b00078541a7113e77943540313fa70c06a41e76e01968e0c57b30135ea6702910947b479500e68c6f37787623c979f12806b3c43e540b18f29b0741be19c09e0a703400134b69739568d1861d30a42fd4ff0ef1ef4bf0340006fc0136f31d9, 0xe0136f36fc7d085431856703100003106178541a7943543fa70c06a76e01968e0c50947117b47b301468c7cf3e703475240d8793da18e05d18f29a68d0b302b19c4bb43b0f702b00079f3da0130190070337c221b3e401d3fb0f84de44502b, 0x41a00768c5ea0310e27c58057ba0016ff1d933a03d7d83224f40330000023360011d91bd6d33f51d50cf4c203100078541a79400e01301900768c6f36fc7d019c16b0317c221b3e401d7c53fb5c27f986a86901d0007d00315c257a7ba031000, 0x200e0130190077c96f36fc7d07cf78579441a02b3d27147187a477824926479e83678a75278904a01d0330a56ff19a89509801d00000278541a79400e0130190077c96f36fc7d07cf71170871a03502b01d0330a56ff19a89509802b000785, 0x10f12f5844c57c287d57a23015e5571422c80330000026fc0136f30190077c900e0161d90b780702401d00c58e84d68c68e5ea6707d07cf1ef16013620f4fe4c507a7fa7c22ee7d97d87c51e057a5871df23008d55b3072f62cf2c468002b000, 0x8071d968e73978433b58e84d03405d1894b04794dc2184f55ee10203400000273978458e84d68e5574f22304794dc05d0005de5381890340000026fc0136f30190077c900e0161d90b702401d00c58e84d68c68e5ea6707d00a502b4c20ef, 0x20da14758574f79582c1891ff55707400000268e09400c58e18984d5572300610000020011d94c28075384b089b00c58e33b84d09c3232180f04dc3d841e0da11b0f933e73b82c73d1ff72610e1035b313555705d2c805d0000405db05d, 0x7d97d812f7c51e05874a011b82c3071ff2f655b2cf2c46800330000020130190330e26fc6f30077c900e0161d90b780701d01468c68e5ea6707d07cf4c20ef10f13312f5844c57fa7c22ee87d80d7de0345038053f505d0611894dc4f207405d, 0x2ee7d97d812f7c51e05874a605b02b5c202b0000f87c200c58e84d68c19c4790b605b16b1013062f54e005b0000026fc0136f30190077c900e0161d90b780702401d00c58e84d01468e5ea6707d07cf03305d1ef16013620f4fe4c507a7fa2ee, 0x7c96fc00e0161d902b4c20ef7d00b710f5847fa80712f4c57de2ee80d50380587d7c268c01d03318502457a5c214215e01d00000201968c0135ea0331be6fc6f30077c900e0161d90b780702401d0146707d07cf1ef16013620f4fe4c507a7fa, 0x130003fb6fa7c57c468e5278c22eb06274282c14b11b5e457a06d15e4344540540130000027d06fc0135ea6f367001968c0077c900e0140161d90b703302b4c20ef10f13312f5844c57fa7c22ee87d80d01d19c03400e0000020136f3019007, 0x1700000e5cf54b1ef0140000021772b67c66fa0b82ee1146d400968c68e8695de7cd1007ce8093fb2620102c241f55755b0171d908050058620f8d07c717f19f0017f081a29d1a00138811851c10d400c4e55d96f42eb02782c45914b07c691, 0x718076fe6ff68c68e14711b64062157a06d15e89007e0af67445416b02b0004e58c21850240007bc20f7d05575d62b601d0000026fa0b77c689517282f0190000026fa2b60161d96fe6ff7c57f97fa03f3fb27e01410f3134c25871360f34c5, 0x8076ff7f87f968c68e00c02402b33b07f0d544445782c08914703302b0001065e003300010f6fe1ea68c68e02b6f48fc0332bb0e702b00068c68e6f46ae2bb6914e514703300000c58e6fe6ff68e02b73b82c73d2eb15c62107902b00000c58e, 0x7b379568c06258b81562180f07519c5274328bb0d001d0000027c66fa7c57c40b82ee2c31146d400968c2b61770137f97f80173fb0b702c8090196ff6fe8145cf82e8151ea10f5328bb4c24ed01d13f02b0628330130000026fe5cf10f1ea814, 0x11721a011f3377eb1e14ed4b003b11081a0a654b6de2a46df0a20bb02b1611626743ec8500bc40b3ed77834016363002b00045545f7b913c4dc02b0006d601268e7b42eb2dd5de01d7f901d00078541a6d600f5cf19506c01d01d00078541a, 0x85205d0000020f800c7c66fa7c468c05b7eb41f5574b716119c67405d0000027bb0f800c58e84d7c66fa7c468c68e03441f4dc4b713c05b0007bb0f816f2304b04dc15003400000200c68e07682c11b76858e77631284d8096516d66d301268c, 0x21463003400008c76884d7c500968c0368711b73c73d80f133e63206100000280782c00968e00c11b76858e7763126fa7c68097f95de84d2c31144c517f7c77c505d7b87cb0344b05570e11611621936743ec0368508711b70bc3c73d840b826, 0x68e11b02b07f06505d0347b87e77eb41f5574b719c6744088751d602b0000028076fa7c68097f95de08c82c00968e00c11b76858e7763120b86f76512db84d2c31144c568c2bb06317f7c702c6d603405b41f5574c94e50e119306142e778340, 0x68c2bb00c6d601268e7f95de08c82c02b5fb1104ed11f1500014e507f14706502b0000020090b82ee7c47c56fa7c601365102c80901d7f95de08c82c6f72db2c31144c517f7c70274580447bb0f802a00c58e84d4440636d76da6d601200f68c, 0x3fb00c58e84d2c31146fa4c50096f768c2bb02c6516d60b82ee68e08c2db76882c77603411b4e54c811013c54b1f10ae1df08d0340000026215fb5531101f14c20340000021142c36fa4c50090136f70b82ee7c47c57c665102c80901d027444, 0x6fa7c68092c31144c502c0136516d60096f76d37c57c401200f0b82ee68c68e01d00c0272bb44402b3fb82e8150345de5cf5d90550c206d2eb2ea4c24ed4e582c3a511f14711b0012a455307f15e69145407e16b67401d00000200f0127c582e, 0xf87bb86107e0af0011721a011f7eb4b088181a5271951618d202c11b4b77b98c625c0d009443e01d00078541a7946f77c568c3d276e77135404233e70c3ce68f02d36e5ba02c0007c57c401200f58b81562180f19c54081a7cb51a02b000002, 0x78541a79468c04233e05668f23403400078541a79468c7187a423583668f33d02d0000020136516d60096f77c66fa7c57c401200f0b82ee2c31146d468c68e4c58097c717f01d2687857947957b37b441a2eb04c2dd08745844402002b7f9, 0x87108c3c77687760f110e6323dd33e73402d0002eb2dd5d902c00000201d81959d1d90090136f76516fa7c57c400f0b82ee11468c68e7857947957b441a2eb04c08719c5507c717f45802b02c7bb11b4b77b84dc02d35433e0343fa68f23402b, 0x8100136516d60096f77c66fa7c401200e0b82ee11468c68e02b00c58e32384d5507c717f2682bb02c76882c77607111b3124e502d11042e54d77834021463002b00000200968c19c03684d01200e00f0b82ee4e54b781a51a8151e17cd5575de, 0x1fb3fa84a03400000c58e77682c7681d900111f1a08197f86516d60096f77c66fa01200e0b82ee2c368c68e17f2680272bb8344375d711007c4e514b03b7cd3fb55302d0340000fe08620b1fc3dd68f0fd02d00000201d1d90011a081959d7f8, 0x6fa01200e0b82ee11468c68e0342eb8d25d76f52bb55003400000200c58e84d1d90011a081959d7f88107c66fa7c401200e00f0b82ee2c31146d400968c68e82c77603481255b7ce7fc7eb07819350757a14b4b71851c116b5d76b239e15968d, 0x1d82c02b0000026f300c68e0046f711b1142c35814c34f72bb01d00001200f0b82ee6d400968c68e6fa7c60136516d601d1d97f80011a002b0347857b441a2eb2dd8d21956217cd86152d1c181a52701300000202b01d1d90136516d60096f7, 0x7bb4c317f7c71178627cd7f968c68e60858c8d20c509406c1955274fe4120d043e02c80e77302f45a02c00000278502c0011d980744452d0af1885f802c0007851a011f43752d02e1c15f802c0006516d66f700e5d67bb68c68e2212bb60802c, 0x3fa70c06a24941e76e84d7b47b349276279f7a101c1e840e01c0006ed69d01c01c00078579441a26470271804400078541a79477071104a7187a48360340000026516d60b87b42dd04c78541a7b37950096d32c300f01200e0133191142ee5d6, 0x2ee5d67bb5527eb58111731986200968c68e7857947b441a2dd02c19c5275061950c55844f701c24977104a05b01c00078541a7942498368387a475283505b00003404478541a68c08671870833e0353cf3e78762cd01c01c00078541a794354, 0x2c00002c3d271805b02c00078541a79402c23c70c06a0b367a62605202c0003fa05604202c00004a3543d202b00000200f01200e0130b82ee5d67bb5527eb2c33191144c300968e02b7b401c2eb01c0000026516d61142c300f01200e0130b8, 0x5d0005d952718504a00000200f01200e5d67bb5527eb5811178627cd7f96d468c68e7857b441a2eb04c52744219c58c0c503402b02c8921c152d45a1a007e00102c0007b405179416b78541a19c00e6d706c43e02c4f96dc6da6f41c10af45a, 0x1b80586516d66d70612e208c82427c0042dd32222e7b561b06100052d5cf1950610001e51af86a52d0580000027b40677d06fc03f5c25201e50315ea6d47b71b88615de7e133a05800111f4ed8105071e10105570041ef01000000e18519c608, 0x1b989f26c31333a33b8a303d8fc6c717f06d8ce5034326c911b66c82c2eb0630001177957b40105527e77c22e003f5c25205060750615ea6f36ad0073363f51af86a05868e89f0010cf5cf1b90fc8a333a4326c706c8ce8eb1656ce0100001e5, 0x5575071e10100000046f71142c37c93222160610000101175527e77c22e003f5c25200f80636f37eb06182c01d22e7b50010100000021175527e75201e55c20757c250603f2e001000c3f51af86a8f30588700cf0375cf1b868e0e25ea007001, 0x100315527e77c22e05c25205067cd0755ea6f36ad6703363f51af86a68e0010cf5cf2fd33a7427b482c33b11b8fc43206d0100007d06fc5c20315ea3057cd58b0310000021170107d06fc03f5c25200311e55ea7b71b85de7e10613f51ef870, 0xcf1e05cf1b90760018a33131d933b6c78ce6c95712024794324a006d8fc2cb4bf1fa82c5dd1520610000025201e55067397847cd5ea6f36ad6702fc3f51af86a8f368e0e26740cf5cf2fd07600182c1d911b2024324a015206d5dd031000117, 0x7397841175527e77c22e003f5c25205060f80310616d41b87eb05806368e01d0046f682c0b82eb01d00022e7b50010630000021170105527e77c22e05c20315201e550603f73978458e84d5ea6f36ad6700073f51af86a8f305868e0e289f21b, 0xe68c68e06705d4a011b87c8650100dd01d00000211701073901d7d06fc03f5c20316f36ad3f50e21d50cf0014c21d90100000027d05201e56fc7b71b80313f58701d55577ce1e150703100006368e6d40046f61142c37c9323216031000010, 0x46f76d70136d900400000200968c68e1140b82c32ee00f01200e0133195d67bb8625521174c37eb7c717f58101c1778f32b15cf19410f4fe86e31b02c00c58e04a2eb76882c01d03177630f40811b87c0130004f74a018503100000c58e117, 0x780006f300401c07400001200f22e0d900101f01c0616fa7c606501c00000217206500022e00101f11f06301200e00f5527fc7bd2c78c401d0610000024c901d00022e00100d11f0630a001200e00f7e72e07f918b8058a75c201c0006516f3, 0x20540e0a400009c68c68e01200e00f00c89458e11b07187c88b8650a200000468c01200f83306209e00068c68e01200e00f7427b482c58e89407111b5c287c0dd86509c00000221208c00000241f0870000a022e2724ff0011a007a0007c28f2, 0x15f15c74f68c89409c5a41a011f5c260887c0a406785885614c85984784412e4048490de41677a71f71443175210a68d26625b70417b10e4023f314a1a759731e2b84a808462c4a93ac0a500000c58e46e8650730683fa0e63c924970e7a11e8, 0x3fe0a73fa3d841e1e670c70806a11d10e05c46150f60c3690d80fd68d33f29a4170650007a735408170919171479972a7310a700019c0e64d008171333d31c4600a600007a00f01203f50081a1e559d00e0787e900408009e0a273b00c58e73d, 0x255708c0000011a011f07a00468c68e82f07801200e00f4ff0e57ec28729d03f8ee5000805a40650875de08c81a1e559d5527e94fe20f09c09e00c8940a258e74f73b73d15c15f0a50763370a906703619c25c3360a48ba25906d43f0a6, 0xf3057cd5d67c62b668c68e73b82c73d2fd1fa05715c15f13757a06d0a906703619c0a44540a50e61533e17a735475270919171415172a7310a700082c00c58e84d73d73b15c15f0a90670a403668e3fe0a73fa41e1e60fd68d33f29a4170a5, 0x59d8bb10f20f09e00c04a02458e0a70aa14b11b5e457a06d15e43407c0540ac0d41c16910540007767686fa7c445443202d2b60981d50b74c08190ac00000f01200e5527c48f90aa8811850aa0004b75400fc0aa00000c58e84d00410f01200e, 0x3142eb20e54f5874d625327b0b50aa0000028090a700007a00401200e6fa2b605a5cf08700001200e00f7c57ba55206500007a00468c68e82f07801200e00f6d400111f1a00653057cd5d632119f8157c47c52b67c601908780f10951108c7f8, 0x4a02407114711b03357a06d15e45707f0550ac16b0d467469107e01900000f01200e0785527c66fa82f7f801d13f0e068c68e7f905a5cf7c56d40aa74f73b74179558e04a02473d1fa05730215c15f57a4f00a907906d19c8926f44546d76d9, 0x5007bb16920f80f8225d682e06225c30509452d4ca1a067105500005480707a00482f6fa2b67c608708c10f01903300082f07801200e00f6d420f3e05526fa2b67c605a5cf4fe80f29d5005117f80e01a00190a701d68e68c0aa7427b482c58e, 0x1900001207a00401910f8c613305480707800e7fb7e90a250080f08c0000548071d907a00482f07801200e01907e1000e115013f4ff4c01b82b67fb7e90a250080f0190000024cf07e00078541a07806505480707a00468c01200e00f7fb552, 0x84412e4164317522088490de77a71f71426625b40210a68d17b76f1461a759431e2b84ab08453162c3b40a200000468c00f6d40670a42948926f46d72213141486d908c1f50a200000255b08c00007a00407801200e00f01910f08755208c169, 0x18801d13f8940a225c5c20a901900003300f01207806500e5527bb82e05516907a68c0547fb8ee1d982f8075d630552d18801d13f8945008220041a067158501973b00c58e73d15f15c05a82c74f80f0a20a946e35160887c85883e40414c847, 0xf07807a0040548070197cb05510f8c60877e97fb5d652d3050190000338107f85000550007cb4a61000e14ff0330000780650548071d907a68c82f01200e00f0337fb5520558ee5007bb16900c01980f5d682e58e73b82c73d30515c15f52d, 0xf202104314b89203b14907c4371664d04cc0833b168d67337001900001200e00f01901f7e77c22e05847f97cd19400406322e00111f00d18b8058a75c200d00001205400422e00111f01f06132e6fa7c601d01f00000e17d1ea05400001200e, 0x9e03100c2bb25958e08c5e928d0710dd86505500001c00400d1ef0ef01200e00f86a2e006582e4c02b66085527fc11f07e59d8101a05d63057fa16901f17727c44868c68e6d45c258a29d19309e03100c2bb18503058e08c5e945484d1f528d, 0x6582e4c02b65527fc11f07e59d8105d63057fa16901f17727c44868c68e6080190558bb29d0610620944ca01900000e60800c2bb87c58e08c5e984d28d2180710b68650dd06100001200e00f5d63057fa2e05527fc16906582e01f01c68c68e, 0x1900d01c0041ef00f01200e86a2e00ef06582e4c02b65527fc11f07e59d8105d63057fa01f17727c44868c68e6d400c33732307a01b2bb09a4f782c11b07a00000c58e84d08c5e928d21811b0b607a00000d01c0041ef00f01200e86a2e00ef, 0x7e59d16909e00c68c0318105d617744868e6d411b33732382c09a01b07a00000d01c0041ef00f01200e86a2e00ef06582e4c02b65527fc11f07e81016901f17727c68c68e01907a7857b441a08732219c01b5040660190000620944ca087000, 0xce70e7a10aa00000c58e77676831277840b0360863c720b7083fa3dd1a57a70ec0aa00000c58e84d0fc04673b73d15f3510670a43fe27f2801c00a700080f29d59c0a200001200f00e00d01c00486a2e001f06582e1ef0ef4c02b65527fc11f, 0xc58e82c07177676831233207084d16968c19743707c8ba5a906d08e2805670aa0681eb27f40b68012b0857370ad3fa3dd7a78442ad23522a5220af0001691e62342295210ad00000c58e77676884d7780aa10e3dd73420b3540357aa3c9, 0x9e68c07a6082c80301854540210316d48921494d045b58a5c217727c2bb00c58e1a044868e0a25d20700a776882c77631207113914b3320af2f840884677a4431e72ad28207c14c3ce0b28ba0473c006d5b70700000020b20b200004055d0b2, 0x2e006582e4c02b65d601f17727c68c40842e84677a24d79e7781e72ad42c7520867183ce10a82604702250b4cd36e2f06730a200000d01c0040ef01200f00e86a2e001f06582e1ef4c02b65527fc00111f07e59d1695d67fa8103050197ec193, 0x1ef0ef01200e00f86a2e006582e4c001f2ad1e63cf3dd7177080480fd70d1d250c51468d02239864602200001200f00e00d01c00486a2e001f1ef68c7a785b3ce3fa04750b23439c56764f06d0a700031233201200e00f00d01c00486a1ef0ef, 0x2b65527fc00111f07e59d1695d67fa8103050197ec19309e68c07a6082c803018500c58e0311a017727c68e6d458a4540218921494d00700662ea76882c77631214b3320a20a70220738644103fa3d80680eb70c06a08a76202200000d01c004, 0xc58e07a6082c802225904806707185885673b73d14c85912e8448490de4164317141d210a68d26614a2c95a801900000c58e84d8105a78654081490dd07373b82c73d3d80350a404800001200f00e00d01c00486a2e001f06582e1ef0ef4c0, 0xef06582e4c02b65527fc00111f07e8101a05d63057fa17727c4480212212db2e54405d207d52b5495b815b02200000d01c0041ef00f01200e86a2e00ef06582e4c02b65527fc00111f07e59d8105d63057fa16901f68c68e0197ec19309e031, 0x1c0041ef00f01200e86a2e00ef06582e4c02b65527fc00111f07e59d68c6d406707173b82c73d15f15c02289209b2cb0a94f702200000c06758e85885914c73c77a70407173b73d12e01570d71410e01977300d01c0041ef00f01200e86a2e0, 0x9a27a31a07d00039e14b15944907a00000c58e3c771a03667407000000c01900d01c0041ef00f01200e86a2e00ef06582e4c02b65527fc00111f07e59d8105d601f17744868c68e6d409b2cb3373234f701b11b09a82c04800000c58e01900d, 0x7e8101a05d63057fa01f17727c44868c68e6d400c58e0220486ae8926b26d602144045707c6910b039e0c868d70d36e71767335a07007a82c73d09a07d5384540cc02200000c58e07d76877610e07d00015c15f00c58e84d7fa27c68c46e0a4, 0xd01c00486a2e01ef0ef06582e4c02b65527fc1695d601f17727c68c68e00111f1a007e81059d01989129d0227857947b441a0620878325c250432206601b01900001977300d01c0041ef00f01200e86a2e00ef06582e4c02b65527fc00111f, 0x5d63057fa55216917727c68e3f55047cb0665385d218002200000d01c0041ef00f01200e86a2e00ef06582e4c02b65527fc0191d907e13f0e116901f68c68e6d47857947b441a06209e0878328bb50486805733a43289288f01b00000f01200e, 0x7ff89233a6740a204800000d01c00417744801b00c68e32358e1ef00f01200e86a2e00ef06582e4c02b65527fc0191d907e13f68c02218505d4f711b73b73d15f15c0a902200001b01980701200e00f00d01c00486a1ef0ef2e006582e4c02b6, 0xb611b87c8650dd07d00084d1df08d07a00080f01b00c58e84d00d01c0041ef00f01200e86a2e00ef06582e4c02b65527fc0191d907e13f5d63057fa16901f17727c44868c68e6d486832302276882c09c77611b7cb4ca4f728413c1642bb021, 0x4807d08a8651df09a0b604800080f00c58e84d00e86a2e01ef0ef82e4c02b65520dd27b29673b73d15f15c0a487c2943238fc6782dd09a00080f00c00e86a2e01ef0ef82e4c02b655287c29427a32333b8fc6782dd08a00000c58e00e82c07a, 0x85812e1a584485914c73c77a17b82c84d20803e7147150044c02b668c68e4ca4f715e2371850305414394324a208f07d00080f01b00c58e84d00d01c0041ef00f01200e86a2e00ef06582e4c02b65527fc0191d907e13f11f17727c44868c68e, 0x19014c84982c80f80e84d01c0041ef00f01200e86a2e00ef06582e4c02b65527fc1d907e13f5d63057fa16901f17727c44868c68e07d8420de60806168d2bb18814637065d3500b42dd5d228b31586056728406100000c58e07173b73d15f067, 0x1ef0ef06582e4c02b65527fc1d907e0e102251118801b5d63057fa17727c68c68e6d460858a2bb1850300664545e902109b89204800001b00c58e01900d80f04807182c06186802202200000c06758e85807173b73d12e01570d84484515f1a5, 0x37067303b00001c68c01200e00d0041ef00f86a2e00ef06582e4c02b65527fc0191d907e13f01f01b5d67fa0e130502219303100c58e68e6d404807611b73b73d15f15c0a907905d89245402104800001200f00e00d01c00486a2e001f019807, 0x86a2e00ef06582e4c02b65527fc0191d907e13f01f01b5d67fa0e130502219303180751118800c58e84d16917727c44868e6d404882c09c11b1391473172bb18503045402189209b08c5e903b21804307f56743806d1668ba1450834cc68d3b1, 0xe00f2e006582e01f5d67fa30519303100c58e6d460805525909b6ae5a706707185873b73d14c12e0de1d268d0480550002cb2cc6b204800000c58e01c00468c68e01200f82c09c07111b0dd31786525904300001c68c01200e00d0041ef00f, 0x5520780190006d400f01200e00d01c68e68c0041ef17786a0ef44827c2e006501f82e4c02b65525d61697fc7fa3050191d980707e0e113f01b00c58e02251119318803103b04305532333b11b73b73d15c0798928fc1482dd00d00001c68c012, 0xe200133b8071d907658e73b82c73d15f15c4b54f519d8ee02207933a43235146e0468580b414c02200000c68e0768fc0220460a943202200032332266c0220008d10096527e51f77d801f00000e5d65d22ee01b0006fe00e6ff00d6f37bb86a, 0xe6ff2e05d65527bf20f4c054b10f04300000d6ad0e20016fe00e7fb00c68e33b8076ff00758e84d6f317d2b10192e05d601b5527bf20f87d01f08002250007111b4ca1df16407a8650461de8fc67433a03b00000c00d6ad68e3230077d87dc]
private def sub_c_0_10 : List Nat := [0x68073b73d30615c15f46e06100068c7c27fa1be19c88152d4b04794dc13c16b1013062f54e005d0000026fe00e2b67e71ea80f6fa1d90b78075000801ef4c205500000d6ad0e20016fe00e6f303b0430f87bb86a01986386219458403b0006fe, 0x2a6c906176882c7765e407131240867442e1de0187960857783404540653ec53c1eb21408908e1c50e362c6801c837949606600073905084d7844fd4541fa2fc76882c7765e431208e42e6577960893ec4590e30650000507397843072f6102, 0x13508a0001656806ce6cf07f00000268e8076fa05a5ea6707c27fa73978405033b1e084d0664dc11b47982c4d71ff07d00000273905084d6fa05a5ea7fa7841e068e0760074c57c72ee17f81389f8a36c78ce68c6707c42304d74794b743904f, 0x1654d766c6ce1023238eb7760598501113fa4da70c2341e62111de50b08a00000206783d03600c84d7fa6fa5d133b8071e033a4c57c72ee17f8137c57c473b82c73d2fd3071ff2f64d707f2c402a45802766c3230593d841e33e10e10352a5ff, 0x6708078a80070e212f2ee1364c517f7c781305d08a7947957b308f89b0e358505a0000024b04d717008f00000268c7fa6fa5d107d07533a06705a00789f8a36c78ce2ee0e268e8075ea6707c47c200c1e083d33b84d08a11b4394dc02a2306c9, 0x4a043209415244505109a33b06d8fc08a00010660b09a00078541a1ef1601d58c258543281818706c6fa03f10708a0000021d96ff00e86a1ef2e04c25526fa05d00000200e0ef10f1330cf5cf8c67fa7c28631ea54b6fa08005a8545d18105ea, 0x8fc0a700082c4b52eb0a20000028a668c8071d905a78579441a33a3366ae6d400708a4b008f1702104cf09e0000028a668c78541a19c07533a7b47b379568e1d96ff05a00e1470e308a4c286e6fa5527fb1177c22e00f886a5925cf31b194010, 0x5527fb7c252d5cf1940b00000027c56fa03f4c21e01600af00000200c58e84d8a668e33b07668c8071d96ff05a00e4b01be1894ed6fa80e5527fb1177c22e08f386a4cf5cf7eb1701712301940074fe52731326c8080a207111b67443e33a06d, 0x1be68e33b3370768071d900e5d01943130b273b82c73d4ab15c15f06d3e14327522082424790794d61511532ee1f30a231f1e31eb4da5d95275962bb7b80b74280b20008a668e00c33b07658e68c07111b67443233a06d8fc0b20008076ff00e, 0x4790790da0366ae6d400789f21b31382326c8a35886c70a22eb8ce79666c6c96d90272bb1b96d74364d305109f7997170810a83cf3fa65a0df24937d0d747d38209f00000c4324bf06d2cb8fc0b30000028a616f00700c58e84d17117018968c, 0x6ae6d400782317f09f00005a05d8a668c68e8071d96ff00e09e00c07633b0a70af5527fb1170b07c21be1890b25cf8f35de1948ee52731b01015e0b311b09f09e00000273b00c58e73d15c82c8a615e6ff00e5522e00f868e33b33768c8071d9, 0x560000028a668c8071d905a09e09f78579441a33a3366ae08a6d400780d1ad4d74a617009e00005a05d8a668c68e8071d96ff00e00c0af58e07633b5527fb1170b07c22e01be1895cf8f30f85de1948ee52731b01015e0b311b73b73d15c079, 0xd273b82c73d58815c15f2912900a986405600000209e05a05d8a668c68e1d96ff7857947957b37b441a33a19c3366ae08a6d40077d90f37d813a5880598f12914cf1601d55084fd7b81b41170fc8130f84dc1fa77b74384d2498367a4042056, 0x52d1ef0590000020591ef4c20376fa0590000020597c46fa0af4c289a0590000020372701d505900005a00e6ff1d98078a668e68c05d09e05600c0af58e07633733b5527fb1170b07c21be1895cf8f35de1948ee52731b01015e0b311b0f2112, 0x41a33619b68c7da7d506301e1ef1d58c24ff8de81a0e34a603700000206301e3180377c46fa06001e00000216019401e06300000200100c33768e0090637da7d544827c89800b6ad6d76da0f605916019401e0590000597f88198a54a01c5041, 0x7957b37b40c58b12fd10409f0000026f38695ea67000c18958e4ed4c984d10f2305d157a6fe09e0007bb7f96f35ea78541a19b0016fe80750080586809457a7b81fd08a0007cf7d000e4fe0b10590000024c205600005a0560010597857957b3, 0x81a18750080f8105c209e0c50850007f98ee7bb68c5ea1be0076706f368e09f4fe5278f280f2fc2fd5005a40807687427b482c80758e09e00177614b19b07c3125e442e06d12b08534c31f44d0850007f98ee7bb5ea6706f37bf7c22ee86c09e, 0x8052ba08d5c209e0005ea67089b00c58e84d7bb68c68e7b82ba1c557a1df08d10273b73d15c15f0c935132c57d2f508d0007f98ee5ea6f386908a1895de7bb68c1be07868e09e81050008081a8c20850850007f96f38ee8697bb68e0857b82ba, 0x58e84d09e1470f973b82c73d4fd1ff2f608d5573e05277c28633077c44ba1a20016fe57a1df0c932c0612f508d0007f968c5ea1be6f309e50008081a8c209e0007bb0f868c5ea1be6f380f09e4fe09f8637c409e00080f8050ff4b709f00080f, 0x1c54a604b0360a23d808171334931c46309e00070834a31d4640a200078541a89b19b4a609e0004f05e410208d0007c788908a0007f96f38ee8690070595ea08a08518908d5de0850000027f96f38ee8697bb0f868c5ea1be67068e89b00c189, 0x6643955b7d802a04f2bb5b90652590650007390760a706d4320a700073978418519d4e57bf5d911e2fd13c82c8e43ec0e30a700068c68e3373367390a00000090a07da8a67d501e8980011ef1d56d68c28ae8de81a09e00c58e33707c06d00b, 0x1879e77834077a42c21401a60f62c7180661c835364101a0000405660660006ed69c01a01a00000209e0a00018071d96fa0b705d50008a4c21367c473905084d68e07633b7846ff68c00e4a647908d0a75cf8c62ee4e52c81858138e60f8230, 0x9e68e0760a000133b78405d8071d96ff68c00e7b81171877c46fa03f0b74c25000330071b413608a0651be1891c54ed47908d43206d5cf8c62ee8e64e58132300f855b43907d2bb02a08e7d85710615c668076882c7761c70713123ec42e332, 0x5c5c705c0002ee0f87c97bb8637c200c58e03668c33a68e07633b6fe08a80f8c211b11a73b82c73d2f630715f4ba07f79602a45844602766c3231b74d63d841e79970833e72605c46b5c739103300001a4798c201a00000273905084d05a037, 0xa6573071c73237763ec1b78501df1113fa4e070c2341e621150b00a0002ee0f87c97bb8637c200c58e03668c33a68e07633b6fe08a80f11b11a73b82c73d2f630715f07f02a45844602766c3231b74d63d83fa41e70833e72670c46b3ce391, 0x73d0338f305c1b73d841e33e31d10e52a00a0004fe5d91c525959105c0007bf05c03300068c0e200133a00c58e84d68e0766fe6f32b186e1367c97bb0f889f8a36c78ce5ea1be67008a5cf8c67c28630331c505c4324398e64e502a08e2bb680, 0x16fe6f37bb5ea6707f980750080f03705a0070590788ee8695527c57c417f00a00a0000e20016fe6f32b186e1368ee8697c97bb89f8a36c78ce68c5ea1be67008a81080f68e89b00c58e33b07608d01a06703600a31306d43245411b0f973b, 0xf868c5ea1be67068e4ed1897947957b37b408f2fd13a4fd8b10940c57b84dc01a0000020076f37f90850e20018075006fe7bb80f05a86e1365ea6700371d98ee0f807868e89b00c18958e84d00a4c555b13a1ff23082c4dc14700a0000850e2, 0x5716c903300000989f6c78a301a0000070596f30780f87bb00a2b64c77e08c655231800a0007f98ee7bb0f800705968c5ea1be6706f307868e8690850e20016fe1d98075525007c480f05a03786e13600a01a4ed1b418909f5080c500a0007bb, 0x2b67bb7f905505a6fa05616086a00a4a65000071365ea6700370f800e00c68e33b01a8ce0765848670338fc06d05c43218519d5d92fd15e3ec44529104f45603300000d5ea6701470da82c45605f05c0007bb6ff00c58e33a2944080712f5856, 0x84d2f61021ff30773b73d15f15c08533a06146e2f50850006fa7c57c407f02a2c408c17f07d45866c0890850007c57c46c902702a45807d0004f05e410206500000d6ad68e05c05d05f0004e543218505d00000d6ad0e20018071d96fe6f303b, 0x6ad0e20016fe00e8071d900c68e07600758e5ea6707f90f87bb86a05503705a05616000a5000784a608a0337bf05f08582c07a11b4dc0330005ea6706ad0e20011d900c68e33b6fa6f32b67f986a6fe0557bb03705a06500705613601a8ce58e, 0x9e0004c78637e08c65d631809e0006ad0e20016fe00e6f31ef5cf00c68e33b07658e84d5ea67006733a8fc66c06d05d14514773b82c73d0e715f2590a408d00005907880580f08a19f2ee5873137dc54b81320f55205f00000d6f303b2b66fa, 0x11801f09f5cd7fa2ee5a45d231309f0000026f313311859d00707805900a09e87d20f1697ba2b12b668c5ea1be2ba6fe7b68c20015d255006219b2ee0f37738ee00c04b5272026740fb2ea8284da09f0002b12b609e1187d25524a57b61f354e, 0x786f305900a09e87d1697ba2b12b668c5ea1be6700a05d62ba6fe7e07b64b70015d206219b0f300c18904b0501a23434c484d1702266744ba0710a000007805909e87d2b62b101f7fa2ee5a45d23130a00000070786f305900a09e87d2b12b6, 0x200a00705968c5ea1be6706f307868e2b62b109e16920f87d09f0a06ff3180010e219b73978404b0501a233018984d0a756723055b4c48ee12f30909f00000200105968c68e2ba7e07b63434b74ba5508ee7fa3d31a80fc0a700009f007, 0x19b7397841890597fa7f819f1c927e0a85cf32110f4ed0a80000027f87fa00119b7397841be2ba7b65275871f30f34d71706742ea3005770a80006ff11819a31800119b7391a23300a07fa5cf2ba7e03434b74ba5275430fc0a70008ee5d10a0, 0x84d78407868e5278c247914757a82c1fa0a000068e5ea6f367068c1be00705900a09f0a700119b73978404b1a207c1890a88ee0a05de01610f3137c74ed81086b0990395008d381a5278c205e2fd44382c3ec04914b0dd5e445406d05e000001, 0x7397840501894ed0a01c50a80ae5d962125903047933b40843207106d4f009f0000507397847c57c47fa32168c68e0a84e503043206d0af07140862325902a45b0a800082c4f03020af00073905084d78468e47914757a82c1fa0a8000739050, 0x1d96fa0561ef05f50003f27e01717f81301a8ce07d7fa5cf82e00c68e33b07658e5ea67008d09f47951105d29006d4084f007108d0000026f305e1d968e5ea67068c1be00705900a09f0a76fe80705f5007fa3215cf10f4c220f19f7b97fb078, 0xd6f36ad0070e20016ff6fe80700e03b2b60332e01ea08d0ef10f05f5cf5007fa03300000d6ad0e20016fe00e6f303b2b66ff0332e01ea6fa8071d95ea08d4a64ed18908d00003b00d6ad0070e20016ff6fe7c500e6f32b60332e01ea807, 0xf606317d2b67b18cb08d2703451ef03300000d6f30ef10f1330808ae4f77fa3e408d0008a700d6f308d1940a00630050ef5860630000028950a00007e68a700d6f303b0db1ef1198c250081a08d00000d6f30ef10f0808ae7fa81d3e45d903b, 0x7e27c00a820f1ef8cc5513180a800000d6f32b60a81183184c60af0b65677e00a80007c20a70af00000d6f32b67b117d5518cb4ca7c20a70a80007b87e77bc0a700000c00d5ea6706f303368c0097da8a67d58a77e67e244827c8980016d76da, 0x84d5ea67015e2305d56ff11800110b06704b30907e8194f76fc00e1c40b300000d0070b06f32b617d03305907809e2a00f87e915e8637e05d70b200000d6f32b617d20f1ef05907809e0f80b08630b000020f8f38620b000000d6f32b617d7e6, 0x40471403e43177a23771517b4a20230b300000d0330a80070b06f32b12b617d0b27bb0b815e0b35d50591185f04f77bf0b20000af4ca8df7b97bf7bc0b800000d0330a80070b06f32b12b60b20b34c65511180b20000076f32da86a68e00c58e, 0x670368640730683d841e7783f97087aa07085d7993c906b02340b4cb29b02300000c58e40807185873b73d85685912e84484715f40441671403e43177a25b71517b4a20230b800000c58e84d1df86486507185873b73d85685912e84484715f, 0x5af0b800000d6f32b12b617d1170b20f886a8620594fe8630b30000b27b600e5522e00b20005d203d8d10b200000c58e84d0678640730dd3d873b82c73d7110350a406b00000d0330a80070b068c68e6f317d00c58e0b21850302594320b30b8, 0x15e23054208c3812cb1658eb6ce0b80002b12b60b90be01b5673130be0002b12b66fe7b65d20bb2da7732cb06f0be0be0000024d30be0000025500bb0006ff31800156733134467a0b900000d6f32b65ea0b36ff11831800186233167a3443a7, 0x84d15e23054254147308c0be38736b03c6410be0000024720be00000d5ea6700330a868e02300c58e68c25906b40807173d85814c0de68d39769785685984777a70473b12e71410e15c2c81850070b001a8ce6f32b184d0b87bb16987d0af0be, 0x15f71471510e43141625b82c84d2081d28492c81850076f37bb7ba16987d0af0be0b90c008c22682437065d14a0c27d90f37d85870be0000024c50c200000c2cb2cc63f65d31e35a5676d96fe7b60bf0c00000025770bf00068e68d39700c58e, 0x4023f33971a76970c10b86d66d70210be0b36ff11819a00133004b82444037023065d0b92cc7b823a7d14ba0b800000c68e68c25906b58e40885807173b73d12e01570d5ea67014c0de68d3976970c185685940475240284484777a17b70403e, 0x3fa3d84080921e641730e29a7a209200000c58e14c84573d3dd0711e64080b900002300d0330a80070b06f32b168c68e00c58e84d5ea6702592c806b40807185873b73d85614c85912e8448474048490de7141d201577a75210a68d10e70d704, 0x330a80070b36ff00104b6f33180b80b068e2b617d00c58e84d5ea67068d3976970926740be07185815e23073b73d33107e30912e8105a471486a10e5f20be0006ff00100c58e67483e40407185882c14c33176555f0be00000c58e8460b9858, 0x24880c300000d6f32b60b311886217d0594fe8630be00000d0330a80070b36ff00102368c68e00c58e5ea6700be39569734b0c040867442c2988460b94173d80e930e0ab10c75f7a27230dd82c0ab00000c58e07185873d14c0de0c000000d, 0xc60006ff6fe00e6080ab00002300d0330a800701a8ce68c68e6f317d00c58e5ea6700b36ff31800107c0ab03606b32f19b0d62901654563fa3d841e6ce02170834a8eb3cf2942ad51183b81a70c24906a0be0475135b723f0953c00c3047000, 0xd10b0c800e5530c800000d0330a86f30072b10b004787d0af0c67bb02368c68e2b617d00c58e5ea6706fe7e07b63435d20bb11833080e6fc1f40dd86529051119b1a267432c8463dd3f11e60c800000700c6f38077730010bb10b7b6313567, 0x5d267a3310ce0000ab0010af7bb00c58e3e45f015e5625533440cb00000c58e06707185830f73b73d71412e0ca00003300d6f32b60b80ab0010470af0a800787d0230b02b117d0c60c82da8d105e06f5114a60da0c80000470af0b80330a800c, 0x4c761287d7fa8600800a800000d6f310f0ef7e08c604700000d6f32b603300c58e5ea6700a868e0072b10230b80477bb0af0ab0010c80670718588590c00ca82c73d14c84468d2e33977656970cb2ee0ce00e60855333115e5f20230007b6344, 0x6976f317d0230ef0782b60092b105968c3950a87e00ce7e90cb00000d5ea6973bc44827c8986626656d602135a37d48e21f0c800000d6f32b603300e0a80077e67bd0b800000d6f317d0230ef05912f0b02b100907813310f2b60335678c615e, 0x58e84d06707185885904b73b82c73d14c8440b912e0ee2e301577a75220817b40240b0e934b0c82b112f0590a80cb2ba7e03438d11f30be1f45a42267f80ce0c80000024d70ce00000d00c5ea67006758e8580b985907173d8442e375240234b, 0xd6f317d2b60230470b86fe0010c80a80078a77e67c008d02300000d6f317d0230ef0781332b60335ea0092b10b012f0590a868e68c2ba6fe7e00be05e16987d8948600c651129006b4080a800000d5ea67000c07c6f302313310f0ef2b617d, 0x15e1185d50a800002303300d6f37e77c20a78f308d86a5f015e54a55131808d0007c202303300d6f30785d902615e08d0006fc03b03b00068c00e0120073fd01603b0007e06fe2ba00d6f38a77e67e27c002603b0db4e520f1ef7d0008008000, 0x3302300868c7e000d6f36fe03b0a825900768e00c5ea6700013432ba58e84d0ef10f13312f4c716987d8948cf06b7f804b4080ce0712261f40b800002303300d6f308d0a80a80000a810f1331424c715e20f54a0a80004c07e920f55e4c7, 0xa08945862cb06b7f95b55be6d72bb4110b23300cb0007c27e700d6f30f81187d25055871af2da0780c80000028f50c600000d5ea03302300868c7e06f36fe03b0a82c825968e0012ba0b84c020f1601ef4c702405e59d06b04b4ed4a67730b8, 0x86e0cb86a0d12cb0d206b4a04b71af0080007b600c6fe0013437e058e4085be0712bb1f40b23300d20001ef2da0560990d10002ba00d0330230080077b60b821b6fe7c20a70c60c868c7e06f303b0a825901a8ce68e00100c5ea6700781af194, 0x703cf76882c0ce0352ad10e0dd20083b73341969776234b0b80006fe02300d6f30b87e77c28f30080ef10f0cb0a880e00800000254d0a80002ba00d0330230080077b60b821b6fe7c20a70c60c87e76f38f368c7e003b0a825918568e5ea670, 0xb800000c58e5ea6702fd2fc76882c7766743120dd0b942e7a20c80007e06fe00d6f30086fa0a007802310f0a820f1338ae5d17fa03b2ba68c04a15e4dc00713612f05e68e7f800100c58e5ea67006703606b0d62903fa3d841e4ff7082fd0f9, 0x8590840c082c73d8440b906d68d2e30bf5d13a42082143006140cb0006fe00d6f30086fa0a00787c57c47e02ba0235ea10f1330a85d120f7f97fa8ae50568e68c00703b05e80f27e04a01a7b601615e8ce17f4dc07d0b80c84ff2904085be300, 0xcb00000d6f30230086fa6fe7c000701601a8ce7c717f07d7e00b80a007803b4c01367b605e68c68e00c5ea67000134307c2ba03358e04b4340cb4086742908460b90924593fa68d1e63953ce51b51308b0cb0007c068c68e00c58e84d071858, 0xd6f30086fa0a007800c5ea67000134307c7e002303358e7c068e68c00703b05e0164c07c717f1360cb06703606b3420d62592901c03fa3d841e4ff45645906d7085d15ce0703cf7f97f82fd0f92ad81376883b0f310e70c0ce73320004d4b3, 0x6b40833004b0714c11f423a06000002300d6f36fe7e00080601ef86a0ef0db3fb03b4c00080006fe00d6f30086fa0a07c47e02ba0230780b80cb0d268c8a77e206089a0b650011811906000000206006000000d6f36ad02403b0d20000b86fe, 0x5404c315e7c717f2bb0b843e04519b86451a2910600004085b50450450005ea06b04b40808f0fb08d0b80000024da08d00000d6f30ef0231ef0db68c68e2de86a00800e00c58e84d5ea6700414c07c23fb08d2e07d30431852592c819a0014b7, 0x7738c201d0807f80d200000d6f30b80780147fa5d18ee0cb00000e1940545cf7c20b800000800e02303300c58e00d5ea6706f31ef86a0ef0db86e68e68c0070608197bf13a1980566fa77332104319a3180015fb8b31850302592cb7b80a721b, 0x80b807800e03300c58e84d5ea67006719b10b5532598640732910683fa3d87787087aa0703cb24979976279f34b7a16971e823f40e0d220512282c0d200000d6f30230080600b85ea1852c80d20d20000d280e81001d0d200000d6f351181a, 0x4b0d41852594080718588590ca73b73d85684441615f12e84740471403e01543177a75271570d25b70417b40234b6973954344a20d70972fc5290d20008c281a52d4a67f80d700000e5fb55310f15e4e55d97bf0d400000d6ad68e0606f3023, 0x12e84701577a70d70406e52915e57a7ba20f82e4c00d200000e55360815e6fa5d90160397c70d200000d6f30230080600cb31810f0b80d268c8a706389911950006300000d6f30230080600cb10f5ea67000c00107c0b807803358e6ad0d209f, 0x8588590ca0c004b73d8440b968d4348472e371f23677a12c70406e5da52918506300000d6f30230080600cb0637c00073130b805e68c68e31810f5ea67000c00107c07800e03358e05f0d218525906b04b4084340718588590ca0c073b73d856, 0x80b807800e03300c58e5ea6701851be5fb55310f15e07a4a65d91451470da73b73d4ff0c915f46e05c30630706d1c006e00006000d6f30230080b807803300c58e84d5ea67000107c0cb10f3180637c068e68c05e0d27bb57a15e10b067071, 0xda2a74344be12f03c4b04f217f03c00000d7c000768c68e0638071d96ff0606f30230080b807800e03300c58e5ea6705fb0ab55310f6fa15e07a5d97fa7bf5001e005f30700a4a605c14706d3f805c0007c068c68e0638071d906000d6f3023, 0x3a439720871570d70417b6970c103c0ab4a60da4ff0c852952809703c0007c068e68c05c25906b00c58e40807185600d0070638076ff0606f30230080b807800e5ea10f01454b7fa20f0808ee1e005f3062f557d0ab00000d7c00076f3462456, 0x970965290b43950d564250029701500000d6f38a711950005c0000638071d900d6f30230080600b800c58e84d5ea6707c068e68c06e05c2592c806b09f4080718588590ca0c073b82c73d85614c84412e84741668d15f40471403e01543177a, 0x4b07185801582c85614c5d052d06d0d50b401500000c58e85885907182c84d73d8442e320840b0b984777a17b70473b12e01570d03e15f71471543114c0ca03c0638076ff06000d6f30230080b80780335ea6ad2fc68e0d418503025b4324a2, 0x8076ff06000d6f30230080b807803300c58e84d05c68e68c0d42590158641df57a20f03e0150000af7ba7bb4ca7e082e56731803e00003c00d6f30230080600b80636ff80705c68c0330780d40301854325ea2c825968e1d900c58e09f4a6408, 0x54b7fa20f08080f86805a01500000c58e84d00d5ea6706f303302300800e0600b80780636ff1d903c01510f1335fb01454b7e67fa20f68e68c0070808ee55257a1850302592c812f13605f5de7c41df07a2300ce43986402a06100800003c063, 0x86ad6fe0010e21045ea67000c07c05e0077b612f68e04713307858e84d04b0ce4372304dc0230336748460b91e23fa41e4564ff2001e651351b3ce08b03c0007f800c58e8580fb3000b908d0330005be40830002300000d6f310f0780cb014, 0x70c41e00d6f310f0080070590156fe5d17f80a813601617f7c70010e21045ea67007c05e12f68e1e60604ff1e225f01d14773d10e0fd0405ad1350610000405e20400005ea6700f92fd0ce43789c20004d51b0600002ba7fa4fe80f7f800d6f3, 0x155ea6706fe0013436f310f1330470784c76fa5d10167c717f0a813601a8ce07d03c3421c00677c57b67f98030e210458e84d3fa3d824970c34a08606a03506186406876279f34b7a16971e821339540e63f68d30106100000c58e3fa249086, 0x6ad0070590156f310f6fe1330470784c76fa5d10167c717f0a813601a8ce07d03c0360010e210405e68e5ea6700610737a73540813491e62ad71470d7336977283cf39772a79768d7317960fd3f27761782fd4ff06100000c00800d6ad007059, 0x3d87087aa85207082600300000d6fe0010e20077b66f312f13310f5ea6700737a73540817130033492ad3c66971260c74d408d5c55ae38a0a15c100300000d6f31330470786ad0070594c77c40080152ba0614dc4b716b06100000c58e00800d, 0x45b08e8fc00300000c58e84d5ea6702268f61f40fc03c00000c00800d6ad0070590155ea6706fe0013432ba01a8ce0476f313310f0784c77c56fa0160a85d17c717f1367fa7f807d4fe80f03c34206100333032f68000300006700800c58e003, 0x5c30630006fe0015ea34267034333032f68006100000d6f36ad00712f05968e04713310f07800800c58e84d5ea6700152ba6fe00105e0e23431040037ba16920f87d0a88cf6fa80e7737f889451103c0ce14782c1f41fa0573025551852cb454, 0x5673431f404b0610631692ba89412006715f0a42fd0363fa3d841e1e634a10e0fd5305ad13508b00073d73b0367ba6c90cc4b57967997170817093fa41e2290fd5c407a0001697ba45445b08e06e00000c5ea6700e61231536972a534b397383, 0x5672ba7b63433420618941f41c00635d22eb06e07a66c03a08b08171334946d40608b00000d0086ad68e0070596f30032b612f2b11330470784c787d8600807fb0010e27ba05e7f80c27735115ea67000c12273b58e73d10f0b010484d82c1fa, 0x5e7730e251110408b4b00ce1b423089456703c34300300000d6f30086ad0070590032b612f2b11330470784c787d8600807fb0010e210405e7f80c27735115ea67000c07c1697ba7e90b001a8ce68e10f58e84d04b12273b82c73d1fa057302, 0x4c80322d42266868050081ba2b207c6d68de01d18952d4562fd25f76882c7763120711314104088650c24b08500bc16603c00004700d6f313310f07800800c58e84d5ea6706ad68e00705912f0032b62b10b04c716987d8600807f87fb0c2001, 0x787be4dc16980f80500800c5ea6702ba34389d1ba4557e34c803268603c04b12219b82c52d2fd03c00000c58e84d04700368c7c100d6f31330787be4dc5ea67081d0808a800134300927c4488986d76da8ee10f5d102180f2ba45516989d7e3, 0xb3d93f51c522681a1b552d45630608b01d4b025f13113073b82c73d15f0a401d00027c44800c58e84d5ea67004b12012273b82c73d15f0a425f08c28d0725010e61da08b00000d00368c00989881d8ee6f310f0808a85d10210010477c1133, 0x4ed03c0007c37da57a01d00000800d6f310f00368c01d5834fd7da00300000368c00927c44800d8986d76da6d68de0476f313310f07800800c58e84d5ea67081d7c17be0808ee4dc80580f8a87bb16920f0015d107c0212b203c5675843377da, 0x2fd0320000021dd04700000927c44800d8986d76da6d68de00307800800c5ea6706f34fd7da7e37c38995838df31806d18427011958a6fa2b65007bb1e080f8a801d45500134307703c43404b12234282c2d42f601d0005ea19b73978404b189, 0x34931c46300b00001d7be7c181d00300d6f30325a48a88ae20f03e03200001d81d8ee7be7c100d0098986d68de6ad00307800800c5ea6706f331806d04727020f7c42b657a89a1e02ba6fe7e03350014337e307c03c3434e543403212268682c, 0x58f2fc2fd13c82c3ec4450e304f45601d0006fe6ff00d6f32b62b101901b01b00000300c58e00d5ea6706f30096ad8de44827c8986d66d76da01d81d7c18ee0327da8a68c200181a07c3370f600b2701c52b64a65d104b06d0360a23d8081713, 0x1d907668c00300858e5ea8fc4f033a07111b09f4084e551129e18562345b02a03200000d00b0070e20016f331301b00c68e33b8071d96fe6ff07605968c0030085ea6708ee50080f0561e005f20f0f800a4a606506d45419c19d1854794e57bf, 0xc68e07600705968c0030086f35ea31301b01d7f97fa19f7b903206d45403c1be4a601d00000c68e07668c00800d5ea67045405d19c47903c00001d7f900b00d0e20016ff7fa19f7b90070597fb7c57c46fe3218146f331301b00c68e33b807, 0xaa75200c58e7767686fa7c57c484d10e3dd73424c3540357a111142b85278125908273323445b5210523fb0ae03245443202d2b60981d50b74c081902d0007c57c45216fa02009063150b0981d50b74c081903200000b00d0e20018071d96ff, 0x2bb0b97a26570e30894590140000aa75200c58e77685082c7686fa7c57c403668c84d18503002d0863c784071f71772a0737a706912c7312592ad17945b3ec0e83df2355220533fb0ae0ac02009163250c0981d50b74c081902000068c030185, 0xd0e20016fe01d8c600c68e33b8071d96ff07600705968c00307800858e84d5ea6706f301454b7fa1a420f1368ee5005521e008a05f7c40f800a4a603c06508576882c77607111b3120244e50b61b41852c823002045b08c67442e02a04f08e, 0xc58e84d73d82c06773b15f0a41c003600800d5ea45406e0216804cc3fe01d7a735408170917871479972a73102a0007bb7ba58a3fa41e1e62290fd5c401d00000d00b0070596f30e20016ff8070142b62b10b37fb87d50001f01400000b, 0x4b1201220f306703634273b82c73d15f1fa0573022eb0a44ca02a02d3fa3d841e0e670c70834a72606a1e207a24966c03a0350c33c004d5c002a00000247a0350005ea6707a73540813497090ee71406970d69772a10e79f7977317052a502d, 0x76f32b12b60590b37bb87d01f02a8077730bb7b63135d65a47fa02a00000d00b0076f32b12b60b387d01f0080147bb7ba58a0b001a8ce05968c68e00307800c58e84d5ea67006f5007fa7fb19f5d600105e7b927e7b607c3434a65115870bb, 0x7e006120f04b4c74a66fa7f85d103c0008107f850003a00001400d00b00768e00307800800c58e84d5ea6706f30b002a6ff31800105e58303506f4a604b12206182c5671fa02a00000d6f32b181a7730be87d0bb7d80c28cf7f803500000d00b, 0x3fa3d841e0e619f8f425f70834a72610e0fd1e224980f3cf04068d5c45ad39721136d36969763a3811418ea4c78b97c40475442a23483b65b60400000020660470008107f85a403e00000b00d05e00102a00705900307800c6f31183180cb8b3, 0x45443546418506455e5c051601704d36017f46704700003c00b00d05e00102a01400701a8ce05968c68e00307800800c58e84d5ea6706f35830cb8b32ba7e020f02403e4a604b1201220f906703634273b82c73d4ff52d15f1fa02d7f97fa0a4, 0x76234b03c00000100d00b05e0034a604b5ea12000c58e84d67012273d82c06773b15f0a40366f300704031303c07c02a01405968c68e0780087f97fa19f80f1c92de27e51158a58720f02d29e1fa05757a3fa3d841e0e609d70c70834a72606a, 0x5110b97a20e302000000d6f300b00704031303c05e00102a01405968e00307800800c58e5ea6704a604b12273b82c73d15f0478ee5001e080580f2fd5c258a58f2ba7e03430f87e92f62ee7c40f04ba3fa3d841e0e679670c06a10324942b697, 0xc58e84d1fa23082c0ce12203c00002a01400d00b00705968c68e00307800800c58e84d5ea6706f303a03c6ff6fe8685007f97fa7fb5cf19f6217c53137b92de27e58720f1360f357a1fa23076882c7761f90ce3121474e502009f67442e, 0x4344ed4370ce2c80270490898f655e4ff2c41656576ce08e45b1c18eb04003685008d0477a735408171387871873304e20110e4b40400000363fa3d870c2002117085134aa7090470005ea67000c00107c58e0236748460b93fa1e63ce060040, 0x68d5c43976973811416c94c766c1c145445b03203200000d5ea67000b68e0208070010076f377300302a05613668c05981a7fa04a0167c77f917f8d08f48030f303c13b3e002420f00c07c05e1e501a8ce07800858e76882c7765dd312071122, 0x5e01407800c58e57a3430400fc2fd3022eb73b73d4ff15f15c03246e0332ea03200000c58e68e0fc73d73b15c15f05700d6f381a7730563e020f8070011e500701a8ce68c00884d5ea6700670360a402d25f3fa3d841e0e64ed70c1e606a0fd, 0x5e00101a8ce05968c68e07800c5ea6707f97fa13b04a0321183184c70cb07d34306102304004b2fd4ed4ff25f02300000d5ea67000b68e0208070010076f377300302a05613668c05981a7fa04a0167c77f917f8d08f48030f303c3e002420f, 0x2080702a7730235d100d6f386900b00705968c00381a0563e002420f05e00101468e07800c58e84d5ea6700fc2fd1fa73b73d4ff5de57a15f15c25f3430a43f80670ba03200000d6f302081a77300302a0563e000b0078078d020f01617f7c7]
private def sub_c_0_11 : List Nat := [0x1a8ce05968c07800858e0324fd04a1c12ee0391b380f58a5c20f87e934307d0330670363420f009d3fa3d841e4347080a21220703cf8ea73d15f0ee2c40e685b5de24906a2f61034ba69779634b42b76203200000c58e61e0bf8580b9033000, 0x711224344ed06d5e403334303c5dd4082ee03925f59a45961e0270230005ea67009d34203c00057a5522307c50ce5c28d380f03300002080702a7730235d100d6f386981a0030563e000b0071368d001617f7c75ea67000c00107c05e1e5014, 0x73b82c73d0675de15f25f0a40030008197f800c58e84d03234357a1fa82c5e414b0330005dd3f80fc03200000d00b0076f302a02080777301617f7c75ea67000c00107c05e01405968c68e00307800858e84d05620f8d01360238695d103282c, 0x58e73d73b15c15f82c84d5ea67006719b0f00a451a0e62893fe00b00000c58e84d00d5ea6706f307800300b68e68c00705901402a02081a80777300105e01607c7c70238107f881903e8694c002431320f03904a03306d45643412204b1200f9, 0x3619b6c90a451a06302d01d01d00000c5ea67033018558e73d73b15c15f82c4c786203d21b5202bb66c08d2eb35100b02000018500c58e73d73b15c15f82c0015ea6704c02de0a721b5200c67d21f433054e2bb66c2eb00b3510bf01400000c, 0x6f30a00050071ad1af6fc6fa68c3d30010e268e7f87fa7f977380e17d16000c58e84d82c1fa3020261852cb01413312f1f401d7c727e0d352001400000c5ea67033089458e73d73b15c15f82c01a8ce84d0207ba87d2265010ce2eb04b66c067, 0x5867f97fa7f800568e68c0070e23d31ad7b601407112201d0237bc5057d28944c70fc21b1a802033012f03d07e2308f602651a2cb2bb19b1700bf0030006f35ea1c92de50112f1f302002300000c4b008f19b6740200007de27e0c67bc01d000, 0xef86a00800c58e5ea6701af17d1940a01ad2de03b8b36fa7735ac7b80a73d37e03437b65050c60147d207112289407e0fc8f651a19b17067401400000800c58e84d00d5ea6706f30031601af17d1940b82ba6fe7e00010a03436fa80e7736fc, 0x100d0090e202327e01d0242ba02a0006fc6fa00d6f300386a0085d65ac3180240006fc6fa00300d6f32da86a0087b63137dc5d65ac19a1c927e5010230000ef1ef0562b10bb0c27d802000000d6f30031ef1297f87fa0010090e268c68e, 0x20a303900000c4a602d19b67403300000220202d00000d0e268c6f30030ef00800c5ea6705081a11be04b4a602400000d0090e20236fc7736fa68c0036f32da0ef86a00800c5ea6708037d21c90242ba7e03435081be4a612204b1f400b00b, 0xd6f30031ef1297f87fa01a8ce0010090e268c68e2da0ef00c58e84d5ea6700140206fa7736fc02302a00b1b417f1f711819a3183303d30247b97e789403312204b82c0611fa5670140007f800103302d0670fb3000bf0394116d7033000, 0x58e84d7fa7f812901421b87d80d7de81300b0a00560b311819a3183308625011a15ac04b2ba34307e0245081be1c143407f0210450232888460b95023fa3d81ff1e654330e79600b00000256f02300000d6f30030ef1ef6fc00b17d1948b300b, 0xd6f32da80d7de01480e77350301400000300d6f32da86a80d7de81387d21b00b0010090e20ef1ef00801403b0564c081901400000d6f32b10b31c41183185ac86201400000d01a8ce0010090e268c0036f32da5ea67000c07c0ef86a1ef008, 0x230006fc77380e6fa01400b00100d0090e268c0036f32da0ef1ef00800c58e5ea6705037d97c727e02a7bf7c24c017d0245ac2ba3437b65081f71be3301a151153804b8f74c425f1181f44080710240003130230240000028e802300000b003, 0x2da0e200b0140230208100997b63137dc5ac1c927e7dd00b00001400b00100d0090e268c0036f32da00800c58e5ea6706fa80e7736fc0247dc1b417f1ad5898d30231f701d27e5ac1183301a17bf5083431f404b1be07151140867425f1e24c4, 0x47535900b00000d6f30031ef0ef00b00701e17d8980214485ea67000c00107c58e43444019b17083e40467475285840201134b32b6620110006d65ea67000c07c6f30ef1ef2dd2db82c12243444019b17067401400000100d6f300386a008009, 0x1b7fb7dc7dd02000000e7c57ba5520140006fe6ff00e2e00548a61842e901100000d6f30030ef1ef00c58e84d5ea67000107c00b44827c00789801e02117d01401112204b12073b82c73d06719b07215f0e64563fa3d80a41e2249124708665, 0x7fb01a8ce68c68e00c58e84d5ea67002033b32302207111b4ca13c02123050466c0ce1fa2cb2f34f714002000013c00c58e6c93224086748460b93fa0ad02100000800b86800d6f30031ef86a0ef0110076fe6ff00e2e005482e5c24c027e2b6, 0x1400782e2ee4c05d62b600b0006fe00e6ff00d6f317d2b62240195d60072ee00800000d6f30080031ef86a0ef00b0110070202da00300000b1d900d6f30080031ef86a0ef0110076fe00e6ff2e001482e4c02b10b387d05401b7d80c21692b6, 0x4ff5dc1c500b0006fe6ff00d6f38a805f00702100000d6f36fe00e6ff0785522b68071d90035ea6707f95000558a886803700a89b4a602000000d6f300b7f986a01117d2b601900b0008076fe00d6f386e0b85000110006fe00e6ff6f32e0011, 0x1ea86a2e00170000086fe00e00d6f300b0ef0150b800b0006fe00e8071d96ff0037b47b379579478500d5ea6706f300b20f1601ef0780145527c42b60200215007fa7f468e68c0070628811f30f30170ae8c217f2fd0572eb08f45b4540e314f, 0x801700b0220786fe00e8071d96ff00378541a7b379505c68e68c0070940340dd2ee5cf02320f55288157a6fa07533a4324ef06c0230006ff6fe00d6f300801700b0220780142de01103f0230006f31ef0ef2da0db0070220006fe00e6ff0b8, 0x37b37956ff00d6f301700b80705c68e0dd0940787fa7bf5000b60210f801500000d6f30170786fe00e6ff00310f0155cf54b7fa20f08080f8a805a09457a00b0006fe00e00d6f300800b01702202310f5cf7fa2ee0800078a800800000d6f3, 0x6fe6ff07801400a7f97f400700b7fa00a00000e5cf31302200b00000a00b00d6f301780750001102120f02000a00000b6ff6fe00d6f301707801400800e8071d90035ea67005c0070155cf3130227f900a4a652d89b00a00058b58727e022000, 0x6f36ff6fe80700e00800a17d2b62240197fb68e68c0072e05d60b32b101b0b00147bf16987d3137dc06201f50150008027e0874ca5ac16b07533a5044541fa0467438fc33b0080001d900d6f300a1ef86a0ef0560436fa00a00000d6f3017008, 0x1a2da2b18ce01132f5e66c901100000d6f30072da0080010e200e7c27bf0ef86a1ef0035520145d21693137dc0875015ac27e0110007855e66c900b00000378541a00d5ea00800119b07b7b37956704564340e300a00000378541a7b479400d, 0x5d68cf7fa01500001100d6f317d00378541a5ea00800119b7b379567089b0e34ff01400000d6f32b617d00800100378541a5ea86a0ef00a88f89800901a2da2b18ce00b32f5d27b600e0115d601100000d6f386a2b600800100378541a5ea007, 0x728de2706d610f1318cc28a16901b8f10ce8ac16650101500001401100d6f317d00378541a5ea00800119b07b7b47946704564ff0194371660ce1831ff05b77b01b0003d008801900000d6f317d0110782b60080592b109e5d287d7b63137d8, 0xd6f317d01107800378541a5ea00800119b07b0447b47946708f11834564ff1ff77b24005b0733541e70cd51409389800905909e68e0e202b7ba2fd58a01b00001401100d6f32b617d00800100378541a7957945ea67001544827c007898, 0x28a6d60e420f8cd1315678c64ca7d501b0000037b479501501b01f0f30f544801500001501400378541a00d5ea00800119b07b7b479401f44827c04c43744316601f00001501401100d6f32b617d0080592ee1f32b15d60ce7b67f80bb8ee01f, 0x1531803e01407800378541a5ea00800119b6700592b109e03587d0ce8608f151101b00000800100d5ea00378541a01532f6f32b601b01a0f32b18ce00b00b00000d6f301531819a17d0110782b600800100378541a7955ea4480078986ad8cc, 0xf87bb0140070590be0b34c72ba3188c600b0008c98cc31801400001400d6f317d0110782b600378541a5ea00800119b01511819a31832f03e00b01b27c0076ad8cc28a0e467620f8cd8c65677da7d54b781a1b54b000b00000b01100d6f317d, 0xe268c68e03e19b07b7b46704a64370ce1c104c0198f166c4ff1833021ff58377b02b05b01b0004a01334c74b77c40150000037b47950c50fc58301400000378541a00d5ea00800119b7b379567089b0e34ff01100000d6f317d2b601107800b, 0x70e205901401516b01b4dc17f1330164a677301400000379400800d6f38ae68c16b00b0cb0077b67e00110784dc0f81187d21330ed01b1365870c601b00000b00d00705900300800178541a5ea0cb3422ee5dc6f37e00784c01360f38cf00a, 0x10f01577381a00378541a00a06c89800968c68e31807800b0080017b47b37950563e08b18811c103c4ef77001b00001100378541a00d5ea00800119b03a4a601500001107800b00378541a00d5ea00800119b7946f30cb03e8ae2ba7e068e68c, 0x80e7738ee4a65110058f100787d12f0ce00a00000d6f300a20f7ba07800b00810f3180152de01e81a0ff0074c005901400000b00378541a7b47b379500d6f301410f00a06c89800968e68c01581a77301b7f88195e38b11c100a00000d6f3014, 0x7e7d98f151a0110007c70d300a00000b00378541a00d5ea00800119b7b37956706f300a1601940b80a02ba80e7735867fa7f80050071ad7b601d51a8f10e307e4b012f00500000b00378541a00d5ea00800119b6706f301100a20f01403e0a8, 0x3095ac7b658901d00a00000d6f30051ef0ef00b0080a86fc8b37c27b877301e0072da2de86e86a00378541a5ea00119b7b37956701af1ad50500a50351a7f80e301100a00000d0086f30051ef00b0ef01e00786e00378541a5ea00119b6704b0, 0x41a00800119b00b0051ef86a0ef86e01e0072da00a1943183130d16fa7735d25117c717f8f10e380830900300000500d6f30081ef00b0ef01e0072da0010e268e2de86e00378541a5ea19b7b37956700a87736fc8b37b87c200a5118f10e3291, 0x2de26c31b50519a58b5877b600d00000300a00900424e1d50cf2de31b7b87cf2ba0418b48193180b758b6fa7bb11700b0000030090040cf1d524e7bf7c24c000e0b100a00007400324e0080000740031d500500000d5ea6f36700037857957b3, 0x2c201400000300900424e6fc00e7c96fe01601100000300900424e1d50cf2de7bc00d7f986c0110b777300d0000030090040110b76fa26c8705037dc17f58903d6ff01100000300900426c8701d97f85895037dc01100000300900424e1d50cf, 0xa401b0000030125ea67000424e1d50cf4c068c01501b01d34303c06d0507845dd08484d8f96742392c82c20150000125ea00c73977434206c5dc01d00043443307701b0000030125ea6700cf24e74107c3434343f806d0150000037ec0e11e1, 0x1a0e26708ce5c22912572907b34e560807d06b2c45b901f00000324e0385de7eb8f701f0000030040cf24e1d50568190125ea67001501b7411a60e301b0000035ea67000424e68c68e12274f73b79582c04a04b58e2fd06712073d5de15f25f, 0x26c31b68c68e8690561d90010a00a801652d3137c917f7cd8f701b5ea01a0e20386708ce5c22912572907b36082e807d01b00000300900400d2da24e1d50cf2de26c31b68c68e8077730010a08690a80160563137c917f8194c001b01f7ec5ea, 0x8654080680aa55154a31802100000300424e1d50cf2de31b68c68e1af02652016b78679458e25f84d1fa16c1f93ec4080680aa0210005ea00468c68e2900c50da15e06b4b00c81d952d0010260e202000000301f00900400d2da24e1d50cf2de, 0x7b45ea67000424e1d50cf2de68e2fd2f658c8243426d75dc0210005ea67007c07b7390200000035ea67000424e1d50cf2de7bc4e55d90200210e20016fe1d90170374a60f90170000035ea6700041d524e68c68e02152d2fc2fd7427b458e25f, 0x7947957b37b441a8f10e30ce1d900102043744002504c02105852d5200b816b3425dc6d701914f6db82444514b66c1496e44f96e36dd6df6e23433d274376e77135470804270c77271a01824d82671b0282a51e80e84d90180000030e278541a, 0x1d902200000300424e1d50cf2de31b68c5201857958f10214c102200068c68e1470e38947b30210000035ea6700f80040cf1d524e68c1af0588f74c189b03104a0f90190000035ea6700f800424e1d50cf2de7bc4c331b68c68e0172c8257785, 0x7b48f90180000030040cf24e4e55ea67068e00c58e84d0230210f982c52d1fa1940265d00e20210000035ea67000468e2c24b08f72301d952d0010260e202300000317f6fc6fa00900426c87068c68e0222912901a67b38942cb2bb0da8fb4b0, 0x145ea67031b68c68e0f801b6fa6fc4c317f0188197e04b00b85cf52d31889b00c58e04a2fc2fd82c0e38653ec29087c01019d0180000030090040f800d1f30f324e1d50cf2de7bc01b6fa4c32e117f6fc01f2da5ea6700180190225d9021795, 0x42da24e1d50cf2de7bc0145ea67031b68c68e01f0185057c419a1af04358b0b252d0017e07c917f8f70192c20172c82577b45a12fd01700000300424e68c68e89b00c04a1222fd82c01900000301f00d1f30f30090042da24e1d50cf2de7bc, 0x5cf6fa77331321651a17f0180000030090040145ea67024e1d50cf2de31b68c68e7bc00d2da0177f97f85050b77c41e519a1af6fc0430b24a60010e201800c58e04a12284d82c4242eb3022cb2bb66c0170007957b30e301800000300d0f3009, 0x2da24e1d50cf2de7bc68c68e7857b40c509404c4a044543e1c114f5e301f00000300a00b01700d1f30f300900424e1d50cf2de7bc26c8706fa77321651a17f01b00000300a00b01700d1f30f30090042da24e1d50cf2de7bc26c8708197e00b7, 0x1852bb0104d825985606b02200000300a00b01700900487026c24e00d2da5cf31301b0cf1d50561d901617f51a00131b2de31858b0f803f0b801868c68e5ea0e20205c260845902501f04a03187c2c806b5de0c802100000300900400a00b00d, 0x300a00900431b24e1d50cf2de00b00d2da5cf31858b0f80b868c68e00c58e04a0310570fc73b73d15f15c0226083370a925c3360a58ba0a606d02200000373b00c58e73d15c00a00b00d1f30f300900424e1d50cf2de7bc31b68c68e2c8, 0xd2da31b8e74584590c402902200000300a00b01700900487026c24e00d2da5cf31301b0cf1d50561d901617f51a1e500131b2de31858b0f803f0b80184c068c68e0216d40137cd11f7eb09c0c402278541a25c0c54a01c18926f46d76d9021, 0xcf1d50561d901617f31800a00b01700d1f32de7bc26c31b68c68e5715b98460b90923fa41e68d1e63952ec51b02400000300900424e0cf1d50561d901668c2c802501f02300000300a00b01700900487026c24e0cf1d50561d901617f51a1e5, 0x1e670834a06a0863cf04d0df5c051b51848223f39539060d0c30bd02400000300968e0c500c58e0f800a00b00d1f30f300424e1d50cf2de7bc26c31b68c06b0d60dc3fa3d841e4d470c1e606a04d05251802600000300c58e00900424e31301b, 0x31b24e1d50cf2de00b00d2da5cf31858b03f31301b02102201787026c0561d901617f51a1e50010f80b80181f30f37bc68c68e7c65ea01a0e20208ce5c20234e55d90c515e04900c07d58e2c402403606b0260d60dc43a3fa3d841e4d424970c, 0x58b03f0f801b0561d900101617f51a0210220240385de7eb5ea0e20206705c201943402602501f00c58e04a18506d84d4a003223a01f0000030090040cf24e1d505600a00b00d2da68e4e55d90c52fd00c82c06d14b5e402600000300a009004, 0x210000031e50090040cf24e1d505659d7f86fe0160a00a80125ea67000100a00b00d2da2de31b68c68e2c802502379479552014712216b43e01d01d00000300900424e1d50cf0184c000a00b01700d2da2de26c87031b68c68e5cf0b8318313, 0x59d31801517f01951a4590c41e501d4e55d914714574f73b74179582c1fa58e02704b55173d06734203c2c415f4d40a40218ea1c15200d63fa3d841e24970c1e670834a06a04d5c051b15b09523f0c30150000360a27143d810e71334931c52f, 0x4c117067483e4040718580ca75273d84740277a34b70469739534467a5463313812ea57101600000300a00b01700d1f30f30090042da24e1d50cf2de7bc26c87031b68c68e01801f6fe0127b60015ea01a0e202001b6708ce0560a80a00167f8, 0x1600a00b00d2da0115cf31803f3130b80151f368c0011a05ea0e21be19b52773978404b1894c11706742fc2ea5de0bf6fa09b01700000301101500a00b00d1f300900424e1d50cf2de7bc68c6fe0127b60015ea19b6701be73905078404b189, 0x30040cf1d524e68c69b6a72590dc4bf01900000300900424e00a00b00d2da0110165cf3181d50cf2de7bc0171d90b76fa5520f31f30ce7eb6700b880702d68c04a00c58e0712fc73b73d03715c09b08d01800000300900431b24e1d50cf2de, 0xc58e84d5521f33130f321668e0ce7eb6700182bb4bf60811b03782c1ff0180000030171d90090040cf1d524e00a00b00d2da0160b880702d68c01104a5cf3180b76fa2de7bc31b0151be01015e00c1f30f30186aa67401908d33a09b018000, 0x400b00d2da24e0160b804a5cf3180171d90b76fa1d50cf2de7bc31b0151be01015e00c68e4bf6080f911b33b03782c65e2eb01900000300968c00a01100400b00d2da24e0160b804a5cf3180171d90b76fa1d50cf2de7bc31b0151be01015e, 0xb00d2da0115cf31858b68e2eb05182401b00000300968c0040171d90b70192cb6ae6d467024e1d50cf2de00a00b7bc00d1f32da0110165cf3130f36fa2162bb31831b0151be01025901868e14506b14708d85601a00000301800968c00a011, 0x258101900000300968c00a01100400b00d2da24e0160b804a00c0171d90b76fa31b1d50cf2de5cf31858b0f80157bc1be01015e0180190302cb6ae6d467001a4a043244506d8e501b82c5dd15201800000300a01600900431b24e1d50cf2de, 0x89043e02f0180000185ea6d401301a6f48926d96d701300000300968c00a01100400b00d2da24e0160b804a0171d90b76fa31b1d50cf2de5cf31858b0f81f30185ea0f37bc5527eb01903168e0151b809c0fc73b00c58e73d15c09b07901a000, 0xc50940574a043e44515005101b6708e515206d09a00900000301378541a7b479500900424e00a00b00d2da0110165cf3181d50cf2de7bc0171d90b76fa55280731b58b0b80151f30f387068c68e5ea7cd7eb1881b85df01925c06c8f90c5094, 0xe65124e1d50cf2de00f31b7855dc58b86a00d00000927c00b00000944800a00000300968e68c00424e1d50cf31b2de00a00b7bc00d2da0f31f30110150165cf0b831831358b0f80171d98070b76fa21617f0137947957b40181be08f010527, 0x300900a00b31b68e00700f01403f58b86a7cd0b859c2eb5271be1c10cc51a0150007bf7c24c00130006ad01c01100000300a00900b65189824e1d50cf6d401201c6ae00e68e68c08368d3706733b100d7bf7c24c000d000003009898012, 0x1500000244101500000a0037b47b379500d6d641226e0d001500d00000301568c01c6f324e31b01e2de0db1bd01500000900301100700424e01201501500000900300e01100431b0070146d46ae00f86e2de01301581a7cb03f58b5077cd015, 0x5cf7bb0f868c68e78541a7b479579459c0f52eb04c5275d98810cc16b19c7eb5c20c501506c5df5dc7c621c02c01500000301c00431b01200f0cf1d524e2de00e01358b7cd01487043e01588d1a011f4594c102e0150000030cf1d50b701502f, 0x8a201500000d00c00c00000300a7857b341a00d5ea00f01201c00e68e68c00424e1d50cf31b8700142de01303f58b7cd19301527b25c1b805800d00000300b00a00d5ea00f01c00431b0120cf1d524e2de03f87001400e01358b7cd19386a0b8, 0x4a7bb68e0184bf4e515e1fa8195c21f90b713c6fa01001000000300900d89800f65131b01224e2de03f87001400e01358b7cd19386a0b801c68c6d48921852cb4a005681901800001600c84d01700000d00c58e01600000301c8c56f30b701e, 0x3f87001419301c68c68e00e07111b5c257a0dd7eb86587c6fa7c60020020000027c47c52127f97fa50500200001700d00c68e15e1fa5c282c11b01800000901700300d89801c68c65124e01200e01331b00f2de58b86a03f8700147cd1930b8, 0xf24e2de00e01358b7cd03f01401c68c86a1930b804a68e7bb01001800282c2eb59c73b73d15c15f6d489227b27a8640a48568588590c03e114c12e84468d7651d284937067326f5562cb0565de14a2c965d01900000301600c00d00f31b012, 0x480565d41d900200000900301600d65189824e31b8700146d400f01201c2de89200e68c03f01358b7bb86a7cd0b819304a01001800273b82c73d15f15c0195c20790a900125c1a005800100000b01700c00a00900301600d65187089831b012, 0x200000301700c00a00901600b00d2de86e0016d601168e00400731b0146d400f01200603f01358b7bb86a7cd5cf0b819300252b04a73b82c73d2eb15f15c59c26d26e0a48640b58588590a93e114c12e5c27650de1d268d3706733585562bb, 0x31b01400f01203f00e01358b86a7cd5cf0b819306d04a0061d343e03000100000300901700d01100701200f00431b68e15e1fa5c282c1f916400600000900300d2de86e01568c00400700231b01400f01200601803f01358b86a7cd0b819304a, 0x10740030cf0010000050080010010000032de00168c01c0db6f331b01e1bd00100000900c00300d0022de86e0016d6011004007]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10 ++ sub_c_0_11
private def subTree_s : CTree := (.leaf 12 12 4095 63 4584 94 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
