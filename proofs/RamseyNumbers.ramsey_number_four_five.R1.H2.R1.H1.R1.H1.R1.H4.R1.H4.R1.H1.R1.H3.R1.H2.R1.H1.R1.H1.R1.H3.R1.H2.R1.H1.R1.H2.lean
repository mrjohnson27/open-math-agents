import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, false), (86, true), (72, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x6e14b0006e04b0005e04b0003e04b, 0x7a24b0006e24b0005e24b0007a14b, 0x4306300023063000130630000b063, 0x4506300025063000150630000d063, 0x31063000490630002906300019063, 0x2c0630001c0630006106300051063, 0x5806300038063000640630004c063, 0x1406928b1c06918b0007c16300068063, 0x1801b38b1801738b1c06928b1c04d28b, 0x1405948b1401b48b1401748b1400f48b, 0x4d471000494710003d471000354710, 0x5d4710005947100055471000514710, 0x55671000516710004d671000496710, 0x49871000418710005d671000596710, 0x5987100055871000518710004d8710, 0x3dc710005da7100051a710005d8710, 0x55c7100051c710004dc7100049c710, 0x4e07100055e710005dc7100059c710, 0x5a4710005e07100056071000520710, 0x568710005e671000526710005e4710, 0x494810003d481000354810005aa710, 0x4968100055481000514810004d4810, 0x4988100055681000516810004d6810, 0x41a8100055881000518810004d8810, 0x4dc8100049c8100051a8100049a810, 0x4de8100049e8100055c8100051c810, 0x56081000520810004e0810004a0810, 0x5e681000526810005e4810005a4810, 0x514910004949100035491000568810, 0x49691000396910005d491000594910, 0x418910005d69100059691000516910, 0x5d8910005989100051891000498910, 0x49c910005da9100059a9100051a910, 0x51e910005dc9100059c9100051c910, 0x5e4910005a491000520910004a0910, 0x5aa91000568910005e691000526910, 0x5a4a10005dea100051aa10004daa10, 0x5aaa1000568a10005e6a10005e4a10, 0x55cb100051cb10004dcb100049cb10, 0x520b10004a0b10005dcb100059cb10, 0x526b10005e4b10005a4b1000560b10, 0x49ec10005aab1000568b10005e6b10, 0x4e0c10004a0c100055ec10004dec10, 0x5e4c10005a4c10005e0c1000520c10, 0x5aac1000568c10005e6c1000526c10, 0x526d10005e4d100051cd100049cd10, 0x5e4e10005a4e100049ee1000568d10, 0x5aae1000568e10005e6e1000526e10, 0x5e701000527010005e5010005a5010, 0x45461800569310005ed210005ab010, 0x4566180059461800554618004d4618, 0x458618005d661800556618004d6618, 0x5d86180055861800518618004d8618, 0x45c618004da6180045a6180039a618, 0x5dc6180059c6180055c618004dc618, 0x4606180055e6180051e6180045e618, 0x526618005a061800560618004e0618, 0x5aa61800568618005e661800566618, 0x554818005148180045481800354818, 0x4d681800456818005d481800594818, 0x458818005d68180059681800516818, 0x5988180055881800518818004d8818, 0x45c8180051a8180045a8180041a818, 0x51e8180045e8180051c818004dc818, 0x526818005608180052081800460818, 0x5aa81800568818005e681800566818, 0x59491800514918004d491800454918, 0x59691800516918004d691800456918, 0x518918004d891800458918005d6918, 0x45a9180039a918005d891800558918, 0x51c9180045c9180051a918004da918, 0x4609180051e9180045e918005dc918, 0x56691800526918005e091800520918, 0x5ec918005aa91800568918005e6918, 0x45ea180059aa180051aa180045aa18, 0x5eca18005aaa1800568a1800566a18, 0x59cb180051cb18004dcb180045cb18, 0x566b1800526b1800520b1800460b18, 0x5ecb18005aab1800568b18005e6b18, 0x4e0c1800460c180051ec180045ec18, 0x566c1800526c1800560c1800520c18, 0x5ecc18005aac1800568c18005e6c18, 0x520d1800460d180051cd180045cd18, 0x45ee1800568d18005e6d1800526d18, 0x568e18005e6e1800526e180051ee18, 0x5e701800527018005ece18005aae18, 0x514520004545200056931800569018, 0x516520004d65200045652000554520, 0x3d8520005d65200059652000556520, 0x55852000518520004d852000458520, 0x4da5200045a5200041a520005d8520, 0x5da5200059a5200055a5200051a520, 0x4605200045e520004dc5200045c520, 0x5e65200056652000526520004e0520, 0x45472000354720005aa52000568520, 0x456720005947200055472000514720, 0x458720003d8720005d672000516720, 0x39a7200055872000518720004d8720, 0x59a7200051a7200045a7200041a720, 0x51e7200045e7200051c7200045c720, 0x5e6720005667200052672000460720, 0x454920005ec720005aa72000568720, 0x516920004569200059492000514920, 0x51892000458920005d692000596920, 0x51a9200045a920005d892000598920, 0x45e9200051c9200045c920005da920, 0x5a092000520920004609200051e920, 0x568920005e69200056692000526920, 0x51aa200045aa20005ec920005aa920, 0x51ea200045ea20005daa200059aa20, 0x5eca20005aaa2000568a200059ea20, 0x59cb200051cb20004dcb200045cb20, 0x520b20004e0b2000460b20005dcb20, 0x5e6b2000526b20005e0b20005a0b20, 0x51ec200045ec20005ecb2000568b20, 0x5e0c2000520c20004e0c2000460c20, 0x5aac2000568c20005e6c2000526c20, 0x460d200051cd200045cd20005ecc20, 0x51ee200045ee20005aad20005e6d20, 0x5ece2000568e20005e6e2000526e20, 0x56932000569020005e702000527020, 0x496628004566280049462800454628, 0x49a6280045a6280049862800458628, 0x49e6280045e6280049c6280045c628, 0x5e4628005a4628004a062800460628, 0x456828004948280045482800566628, 0x45882800556828004d682800496828, 0x49a8280045a828004d882800498828, 0x45e828004dc8280049c8280045c828, 0x5a4828004a0828004608280049e828, 0x5688280056682800526828005e4828, 0x45ea28004daa280049aa280045aa28, 0x5e4a28005a4a280055ea280049ea28, 0x4dcb280049cb280045cb2800568a28, 0x5a4b28004e0b28004a0b2800460b28, 0x5e6b2800566b2800526b28005e4b28, 0x49ec280045ec28005aab2800568b28, 0x520c28004e0c28004a0c2800460c28, 0x526c28005e4c28005a4c2800560c28, 0x45cd28005aac28005e6c2800566c28, 0x526d28004a0d2800460d280049cd28, 0x5e4e28005a4e280049ee280045ee28, 0x5a5028005e4f28005aae2800566e28, 0x569328005ed22800527028005e5028, 0x554730005147300049473000454730, 0x516730004d67300049673000456730, 0x458730003d87300059673000556730, 0x55873000518730004d873000498730, 0x51a730004da7300049a7300045a730, 0x51c7300049c7300045c730005da730, 0x4607300051e7300049e7300045e730, 0x56073000520730004e0730004a0730, 0x56673000526730005e4730005a4730, 0x49aa300045aa3000568730005e6730, 0x49ea300045ea300055aa300051aa30, 0x45cb3000568a3000566a30005a4a30, 0x55cb300051cb30004dcb300049cb30, 0x520b30004a0b3000460b30005dcb30, 0x5e6b3000566b3000526b30005e4b30, 0x49ec300045ec30005aab3000568b30, 0x4a0c3000460c300055ec30004dec30, 0x526c30005e4c30005a4c30004e0c30, 0x5aac3000568c30005e6c3000566c30, 0x51cd30004dcd300049cd300045cd30, 0x5e4d30005a4d30004a0d3000460d30, 0x568d30005e6d3000566d3000526d30, 0x5e4e30005a4e300049ee300045ee30, 0x568e30005e6e3000566e3000526e30, 0x5e5030005a503000526f30005e4f30, 0x5ed230005e70300056703000527030, 0x51aa380049aa380045aa3800569330, 0x49ea380045ea380059aa380055aa38, 0x5a4a380059ea380055ea380051ea38, 0x5aaa3800568a3800566a38005e4a38, 0x5dcb380051cb38004dcb380045cb38, 0x520b38004e0b38004a0b3800460b38, 0x566b3800526b38005e4b38005a4b38, 0x45ec38005aab3800568b38005e6b38, 0x460c380051ec38004dec380049ec38, 0x5e4c38005a4c3800520c38004a0c38, 0x568c38005e6c3800566c3800526c38, 0x460d380051cd380045cd38005aac38, 0x568d3800526d3800520d38004a0d38, 0x5e4e38005a4e380049ee380045ee38, 0x5e4f38005aae38005e6e3800526e38, 0x569338005ed238005e7038005aaf38, 0x55aa400051aa400049aa400045aa40, 0x51ea40004dea400049ea400045ea40, 0x5aaa4000568a40005a4a400055ea40, 0x51cb40004dcb400049cb400045cb40, 0x520b40004e0b40004a0b4000460b40, 0x5e6b4000526b40005e4b40005a4b40, 0x460c400051ec400049ec400045ec40, 0x5a4c4000520c40004e0c40004a0c40, 0x568c40005e6c4000526c40005e4c40, 0x51cd400049cd400045cd40005aac40, 0x45ee40005e4d40004a0d4000460d40, 0x5e4e40005a4e400051ee400049ee40, 0x5e6f40005e4f40005e6e4000526e40, 0x5ed24000569040005e5040005a5040, 0x55aa480051aa480045aa4800569340, 0x5a4a480051ea480045ea48005daa48, 0x49cb480045cb48005aaa4800568a48, 0x460b48005dcb480051cb48004dcb48, 0x5a4b48005e0b48005a0b4800520b48, 0x568b48005e6b4800526b48005e4b48, 0x460c480051ec480045ec48005aab48, 0x5e0c4800520c48004e0c48004a0c48, 0x5e6c4800526c48005e4c48005a4c48, 0x45cd48005ecc48005aac4800568c48, 0x4a0d4800460d480051cd480049cd48, 0x49ee480045ee4800526d4800520d48, 0x5e6e4800526e48005dee480051ee48, 0x52704800526f48005e4f48005aae48, 0x566d50005e4d50005a4d50005ed248, 0x5a4f50005aad5000568d50005e6d50, 0x568f50005e6f5000566f50005e4f50, 0x5a4e5800569350005ed250005aaf50, 0x5e6e5800566e5800526e58005e4e58, 0x5a5058005ece58005aae5800568e58, 0x5e70580056705800527058005e5058, 0x569358005ed258005ab05800569058, 0x568f6000566f6000526f60005e4f60, 0x5e5060005a5060005ecf60005aaf60, 0x569060005e70600056706000527060, 0x5a4e6800569360005ed260005ab060, 0x568e68005e6e6800526e68005e4e68, 0x527068005e5068005a5068005aae68, 0x5ed268005ab06800569068005e7068, 0x568f70005e6f70005e4f7000569368, 0x5ed27800569370005ed270005aaf70, 0x910620100569380005ed28000569378, 0xa946201099462010b9062010b106201, 0xa988201099882010b9462010b146201, 0xb5222010b4e22010b9882010b188201, 0xa48830109c883010bd622010bd22201, 0xa9ca3010a1ca301099ca3010ac88301, 0xb50a3010b4ca3010b9ca3010b1ca301, 0xac8e3010a48e30109c8e3010bd0a301, 0xbd4e3010bd0e3010b50e3010b4ce301, 0xb20c4010aa0c4010a20c40109a0c401, 0x9c904010bd4c4010b4cc4010ba0c401, 0xb5104010b4d04010ac904010a490401, 0xa24e50109a4e5010bd504010bd10401, 0xb4ce5010ba4e5010b24e5010aa4e501, 0xb4d25010bd4e5010bd0e5010b50e501, 0x9a506010bd525010bd125010b512501, 0xba506010b2506010aa506010a250601, 0xbd506010bd106010b5106010b4d0601, 0x9a507010bd526010b5126010b4d2601, 0xba507010b2507010aa507010a250701, 0xb4d07010ac907010a49070109c90701, 0x9c927010bd507010bd107010b510701, 0xb5127010b4d27010ac927010a492701, 0xbd128010b5128010b4d28010bd52701, 0x72883110628831105a883110bd52801, 0x7ac831106ac8311062c831108288311, 0x838831107b483110730831106b08311, 0x828a3110728a3110628a31105a8a311, 0x730a31106b0a31106aca311062ca311, 0x62d4311083ca3110838a31107b4a311, 0x83943110bb1431109b1431109ad4311, 0x7b563110ab1631106b1631109c14311, 0x628c41105a8c4110ab583110ab56311, 0x6acc411062cc4110828c4110728c411, 0x7b4c4110730c41106b0c41107acc411, 0x9ad4411062d4411083cc4110838c411, 0xab1441109b14411073144110aad4411, 0x6b164110ac1441109c144110ab94411, 0xab584110ab5641107b564110ab16411, 0x9ad4511062d45110ac1c4110ab98411, 0xab1451109b14511073145110b2d4511, 0xbb945110ab94511083945110bb14511, 0x7b565110ab1651106b165110ac14511, 0xbb585110b3585110ab585110ab56511, 0xb2d461109ad4611062d46110ab98511, 0xb31461109b14611073146110bad4611, 0xb39461109b94611083946110bb14611, 0x6b166110b41461109c146110bb94611, 0x62d44190ac1e6110ab986110b356611, 0x83944190931441907314419092d4419, 0x931641906b164190941441909394419, 0x9358419093d64190935641907b56419, 0x941e4190941c419093da41909398419, 0x828e5190728e5190628e51905a8e519, 0x6b0e51907ace51906ace519062ce519, 0x83ce5190838e51907b4e5190730e519, 0x83945190a31451907314519062d4519, 0x6b165190a4145190bb945190a394519, 0xbb585190a35851907b565190a316519, 0x92d4719062d47190b5185190b398519, 0x73147190bad47190b2d471909ad4719, 0x9394719083947190bb1471909b14719, 0xa41471909c147190941471909b94719, 0x9b167190931671906b167190a494719, 0x7b567190bb167190b3167190ab16719, 0x93987190ab5871909358719093d6719, 0x9bda71909c987190b3987190ab98719, 0xa41e7190941e7190ac1c7190941c719, 0x8290621072906210629062105a90621, 0x6b1062107ad062106ad0621062d0621, 0x83d06210839062107b5062107310621, 0x9b146210731462109ad4621062d4621, 0x9c146210a39462109b9462108394621, 0xab166210a31662106b166210a414621, 0xa3d66210ab566210a35662107b56621, 0xa41c6210a3986210a3586210abd6621, 0x9ad4821062d48210ac1e6210a41e621, 0xab1482109b14821073148210aad4821, 0xa39482109b94821083948210bb14821, 0x6b168210ac1482109c148210ab94821, 0x9b5682107b568210ab1682109b16821, 0x5a927290ab988210ab588210ab56821, 0x62d2729082927290729272906292729, 0x731272906b1272907ad272906ad2729, 0x83d27290ab927290839272907b52729, 0x9b147290731472909ad4729062d4729, 0xbb947290a394729083947290bb14729, 0xbb167290b31672906b167290a414729, 0xbb567290ab567290a35672907b56729, 0x62d49290a3987290a3587290bbd6729, 0x73149290bad49290b2d492909ad4929, 0xbb149290b3149290ab1492909b14929, 0x9c149290bb9492909b9492908394929, 0xb31692906b169290bc149290ac14929, 0xb3d69290ab5692907b569290bb16929, 0xb3989290ab989290b3589290ab58929, 0x5a928310b41e9290b41c9290bb98929, 0x62d2831082928310729283106292831, 0x731283106b1283107ad283106ad2831, 0x62d4831083d28310839283107b52831, 0xb3148310a314831073148310bad4831, 0xbb948310a394831083948310bb14831, 0xbb168310b31683106b168310a414831, 0xbb988310b3988310b35683107b56831, 0x62d49310a41e8310bc1c8310a41c831, 0x73149310bad49310b2d493109ad4931, 0xbb149310b3149310ab1493109b14931, 0xbb949310b39493109b9493108394931, 0x6b169310bc149310ac1493109c14931, 0x7b569310b3169310ab1693109b16931, 0xab989310b3589310ab5893109b56931, 0xac1e9310bc1c9310ac1c9310b398931, 0x8292839072928390629283905a92839, 0x6b1283907ad283906ad2839062d2839, 0x83d28390839283907b5283907312839, 0xbad48390b2d483909ad4839062d4839, 0x83948390bb1483909b1483907314839, 0xbc148390a4148390bb948390a394839, 0xbb168390b3168390ab1683906b16839, 0xb3d68390b3568390ab5683907b56839, 0xbb988390b3988390ab988390b358839, 0x731493909ad4939062d49390b3da839, 0x941493909b949390839493909b14939, 0xab1693909b1693906b1693909c14939, 0x93989390ab589390ab5693907b56939, 0x9ad4941062d49410ac1c9390ab98939, 0x83949410ab1494109b1494107314941, 0x6b169410ac1494109c1494109b94941, 0xab5694107b569410b3169410ab16941, 0xab9894109b989410ab589410abd6941, 0x390820ac1c9410abda9410b398941, 0x59082000510820004908200041082, 0x6b8820004b8820006908200061082, 0x648820005c082000540820004c082, 0x5a102000521020004a10200042102, 0x6b9020004b9020006a10200062102, 0x649020005c102000541020004c102, 0x4b202000432020006d10200065102, 0x6b202000632020005b20200053202, 0x542020004c2020006ba020004ba02, 0x4bb020006d2020006520200064a02, 0x543020004c3020006bb020005bb02, 0x6d3020006530200064b020005c302, 0x64b82000543820004c3820006db02, 0x4190a0006db820006d38200065382, 0x6190a0005990a0005190a0004990a, 0x5c10a0005410a0004c10a0006990a, 0x4a98a0006d90a0006d10a0006510a, 0x6a98a0006298a0005a98a0005298a, 0x6498a0005c18a0005418a0004c18a, 0x4c28a0006d98a0006d18a0006518a, 0x4c38a0006d28a00064a8a0005428a, 0x6db8a0006538a0005c38a0005438a, 0x6b992000639920005b9920004b992, 0x649920005c192000541920004c192, 0x542120006d9920006d19200065192, 0x6da120006d212000652120005c212, 0x64b920005c392000543920004c392, 0x6ba9a0006db920006d39200065392, 0x6da9a0006d29a00064a9a0005429a, 0x64b9a0005c39a0005439a0004c39a, 0x4c3220006db9a0006d39a0006539a, 0x4c3a20006d3220005c32200054322, 0x653a200064ba20005c3a2000543a2, 0x5bb2a0004bb2a0006dba20006d3a2, 0x6532a0005c32a0004c32a0006bb2a, 0x5c3aa000543aa0004c3aa0006d32a, 0x6dbaa0006d3aa000653aa00064baa, 0x64bb20005c3b2000543b20004c3b2, 0x40006dbb20006d3b2000653b2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xcc000000bc000000a400000094, 0xffc00000ff4000000f4000000e4, 0x10240000101c0000101400001004, 0x104c00001044000010340000102c, 0x1074000010640000105c00001054, 0x10940000108c000010840000107c, 0x10bc000010b4000010ac000010a4, 0x10e4000010dc000010d4000010c4, 0x111c000011140000110c00001104, 0x113c000011340000112c00001124, 0x12240000121c000012140000114c, 0x12440000123c000012340000122c, 0x12640000125c000012540000124c, 0x13340000132c0000132400001274, 0x135c0000134c000013440000133c, 0xee0000015d0000138400001374, 0x1d6000003fd0000023d0000031d, 0x245000002b5]
private def sub_c_0_0 : List Nat := [0xc91a4322e4ec8a00322e90c9b92000647d1b9172664500191f46e45c9791400645d1b92b23800d1d91b22e49c8a00347646c8b92322800d1d91723e46001a2f22645c8d9140068bc8991722800d1791322000d23a48f9e93, 0xc9392b25993778fbc83bee00191724690ca4fb9ddbaf79041325800c8b923486527dceedd8bca20f92800645c91949f73bb7daee882649001917293ed7da00322e91d2594722800c8ba4749650c8a00324690c8b93f22800, 0x760f25f7bbc5d0fb5dd10479000322e90c90fb9e43c9761948ad107774fbd743ef00191724690ca5925e43ed774415e53ef32af2000645c91a43296495d0649f7baf790415e4000d21921d8bbc32b92400645c91949ddbee, 0xd17918700e000192cfbdda3ee003493c83ee7dc0068ec8e7db25800c9479aed64a00176aedb67bb400336b676ce003496913cc7980068ec8c797250007def4b22800d26fb9efbef001a49e42087dc00322e90c91949f73c8, 0xd1d918f3e4d001a3b239f8c980031f81903590b2ee4b0019672de42001a2f479092120032268e2b656c00015c7f9040a800ca790720800cad95320800cb00731f80001994c06000c7b9072139ec7c0031ee3fc7ce7f1e800, 0x3f87f000644d1c5972c800ca394b28800d17a3c896520003407a521ca200345e471e83d00068bc8c3406800021a3bc66520ca000345e461983300068bc8e3bc77800d17a3c8690d00193326e4e95b93c00644d1c57b27000, 0x48ba5e3aac8d3000346ac8590000662458efa5c00646d1a91522800d1c84108000d164b0960002b7a534b109ca3a580020dd2b2134b000d164a74a800d1c83506800cb396f4a0003f87a65765b001a3b231e93d200347647, 0x6d76e2e33846e79031137fbd3a74003706ed6cf11000d22a4949000c3d87710800c3f875cae1d00188b0f61e00187b10b94c3c00323af55ea0034ce9ad371dd6469c0013a23ae52d360032268d301a6800644d1e66f4c800, 0x721902e238bb90d6f4ee22bc8e4dbfdbf71a00320385c7ce131fe3dbc97a5c73936eb87ef76426f797717b930019b71f63dc46e55c9620c87719c738dc8171dad69d707795ba371b62e340063ec7b9b737db6b556f738378, 0x75831f50800d3e25f5000075825c4b80075b87f4f69f001a31d5e9e000e806361f001a31d73ad000eb049092001a31d03ac75a319d6000740f202c058001923483a074000348aa354600009e41c7d8f736b8d728e3f10643, 0xc89a38b8ea700191346e4631a95a57ea6000f217d2fa001a453ba77001a68cdea5001a3b47e442bc66e7419b00191b46a4cd480032268f33fa8c00691508a10003700b107c496a08bb174006a28bb1740061f75ba8751000, 0xd32cae56af55f5663568003ef92b4a651c9ea13525a9d4a9de56af55f5aa6cc1ed1b0caf55eac0013a23ceaad5600346ab9d5400347b2b65600345e461b03600068ec8c7b4f680095fa9b53ea89d9aa400644d1e69b54000, 0xd60fe000648779ac0003a0099abc003ac7f0fe00068c18eeac280517f0fe0003ac11e23c003ac0e3ab8000150198f7251f7d5948756eaeb52c1756800790c158280002a033251f7a81a6595cadb30bd757000c947dd3bd40, 0xc3eeb759051d70fc75c8007581435c000d43a7828eafd6dadc0061f75a22c483f6d6c001d008b11600348e923e9ad400691551ad0003de7d4990c9ba7d66001d03c80dbac800690c90ec758800c3eeb44808f7def49fc6af, 0xd740035e3add43a79903eb120419d1a40416f55f56b8d7a001e410620c0034920920ce9883000790c8190000740f20376bc001a45316bb000f130fbad121ac932baa364f9d322a97d4f8b576ba000e81e43a97881b5e2000, 0xd6fac9f86bfd800035f904764ef5051287aae991febf000ecddf20a250f51d323fd7e0034923f47e003593df76a4a1e9bdb7fbaeb5ebf0d7c0030fbadd6eed4486a1d65ae9f0ba7328e89d5128d6baededeb6d7bae5feeae, 0xda130483ebd840034f3f8d6387dd6eb27d5acc28ebe7d6fc3603e0412f6f5eec1d7a0034997a789b04006927908250480075ba874f6b4d6ae9b593dfd6e2435ceaed7cf79e217a7b7b00c9a6474faf8003add43a7b5ceb8, 0x75afadf8890d85ae1e882374641882ec3d89ac7629e42f2e9c128e479ef5092a3f773b1800691c8da3412825000f35e61b2d8a001fcbe0d77b10006917c6f89546c3001a3b4964779008c11800759a31e43a018e141d5bea, 0xd43ad3646cb755b30006c9d94e8cbc1af328f4f65800c90eeb65000d21921d7ec9001a7b0fbadd64f7df5bfad2614763bd8642829f53d911fb200069ec3eeb7596c67d6fec2888fd60f45f5105416e8f63800d3d87f596af, 0x7d5b1b5704c000f4f0fbadd42ba35c9937ac131053a309800324690740ec4ad105776efde504c0daef9f5928098001d51b27c0f4d04ecf001921ddece001a7b0fbadd71b09f56b6d99b20926cd000fbde961fd65abdd6bdf, 0xd2391b4682604c003596af7d7ad35d84cda0001e261f75ba8767eb5098e9b64ba71cc1300061f75a24350eb2d6ae98263e11ccf29d1bd77d4903573d67c498c260004c864dd43c3d43abb4f6b97940030fbad121a84266b6, 0x7bc145df6d1da4003498e876bb44003f07c2991df000d3d87dd68265d1b09f56b6249b2013000d3dac8ad6ced5fb41f5bbe24ef79f50e81ca099f0826001a7b0fbaad72eb75c6af208419df3e0d7e4a0133bf74e65013000, 0xd18eb06306e09aeadf606f11cfa36a000d20eb3243c8741a3348bb1778141743ae77431837104756fa0471237faf80d72a8782ea4721b17cc4100069ec3eeb7576bdd9a099e83a3d98828486d2da60034f61f75bacb5ebea, 0x75e41c272e8756e8df50c60da499d70907beaa0f9baa7b2650bc2407ae41000691d25921d668c740f20823210e2eb9d20c60dc831d584eda8fa1dd12311cf81ed1f40e2001d668c740413613ae18db51d584e208001e43a0, 0x7c0aa1d49f47d8135d5bb1748ef0cb3d27a86c5203fd7b482c46be877800347692c8ef2012024000e91ed9245d0001d608d3e6001d004d208003466480e256883904775b0b6a3ae0e200348648758f21d068cd25a443895a, 0x7d841027924778fa1743d97b4001d606f7b2001d0648d20fa1dd3f42b4414463b07d8ff5fe197360f3974000c3fa7b50ebc3e6239fe3e0da9ad35aeca788f69740247fa49358bbc2f449000692d23a31d0690c90eb1d70c6, 0xe241df51267a1b575a6d635ceddd2a0ac3fac9fd3ad755a87659ae001ad0743c37c86bb5e6c875ba84d7000d229876b000788f7f59320d3cfcded6c2daa00350bad11c2308204f7e9b08003a0118230003ef7a5a85d6ebc, 0x761b640026632aea36c000d20eb3243a0d18eb8ad0c6756edddd04d7d8ec9d7ec31ceea0f26d879af30d91967d6f3400690c90569d79e42eef31e89b124cfef6c000758edf6b800d1831dd704e09efc9db8007def48ad6c9, 0x76814028bf10a000324690d18e81203c12ecec0ad3a4762ed063993756fb42886d7e0ec4003e879ef49da927db2ff5ef3592503a1fa26278a6c9e2359001a4b489f44c4ed93100075992348108416c85f8ec37a21436c3cd, 0x1ae70fbadd64fc75beaf0dbb38d70002b5b334f6a175baf1f7ba535db5de69242101436a86d001a47243ac6b2fa1e7aa84c2ee8ad1057c83a072ba577014028000d19923483a0762829200c675c31dd3976760f24ad06d, 0x1ca98df16c37bbad349a0911eea9f3bed365b640069ec3ee9b596c87a46b764bcb24a65de9bed001a43243b07980035ceb2c3fb2766192d6cf33683aad9e651e4800d3dae70fbad4c3b1dd8800d43a78486b67d5b1b57261, 0xc3eeb7593b17f6fc35bbfb001b4df4bdddb298dfc3f9001a7b0fbf875baf7576b9d61acb57bebd62ed360bb5db4ec5f83a77b8fe5fc00035e651fcbf9000e89d5128d76fe76d000d3c6b9d8e1f75bac9e495a798649d3bcb, 0x1cced9fd80075813827000d3d87dd6bf97f7abb69ebd0e2569e83a3d98828486d27f2001e669ec3eeb7576bdd9a099d9ec97465db69800d3d87dd6eae2b409b6982600187dd6eaed65b3b57beb7e02435f9067fbb4c0069e, 0x75baf35a0e878af81f21b211c421fd3d8417b74006a175baf36b84f7b2fcdf626411cf736e000d42eb70fba57defb91fe93743af36b84f7b2fb1f09b278afef64bca7e6f5f6d6db001a85d6ebc09db5c27bd6049b68006b5, 0x75b87dd2ebc7b4ff5de12718e001f9bec32c6c9e908d000f7df09b27c0fb1329977a81c0003ac0de1bc0068c18eeb83787076ef3c4688e7f81bc006c1d42eb75e177481b24ad3cc766138ca9247d0d64829977e7b78006a1, 0xd821c1e26b41d0f81f208e0a013b6b907048ecc38000d83a85d6ebc0e0f175aa65db4491e78237d01c0006a175baf132ec209e31d328007e6fb1db196250f4932800d83b7750badd79b78378702102376104f18e1c0006a1, 0x7c823884050dae41decbcc79679046800d42eb75e3e14cbad5e2be011bb08468000e1a85d6ebc210f50923590a0659efbd124ef8400108d42eb75e04edae13c83bd97d9b38473b77f4f50001b2250f15313b7001a85d6ebc, 0x1a85d6e1f77cfb9043a57a5b7493bbe001a85d6ebc7bcff76e08e7d1b74003c8d24820843a541000350bf0db61c1d46d177cef8006dbdb81c1e1be10001c046a3f7de49dedec2250ed838000d42eb75e08d789ad0743e0, 0xd42eb75e3bed62e9013993d8213f64bc17aa991fd8247c8aa0006b1d42e9360badd78491de3cf7d1b08463d9046fc9f9bf40dc65413bc204e00348e46d1a09c13800d18e81e469175c1b8633de7c8ea1543a932c6c5fb86e, 0xd79b5c273e120e41c002a8d42eb483eceda9b5b6dbd478841c006a175baf1543a9d62e9013ec109ef55f9824550001546a175b87dd4bee410e95e93ea24eea4002a87b3a85d6ebc7d6fc027edb7d8fcc9410777eea4003d9, 0xddb7c003add7987cad3cdd94820823f3dbc0035e3f277e410ad6ca7a0003243a0776fc826bbf000491f43be001a85d6ebc09db5c27907550f41f63a9118fd5d7000d63abf6b69e789a84cb3ad749af1063f375200350bad, 0x4ccf8f61a627dc4a1d29f400082c82ba475e0035e04d77a4a0fa000d21921d0692d22ebddd3b209aed8fa17878a134003f3416ed1ebb5947fb8000124d7987df720874a141f5127dabb54003add7987de63c279bb7873a08, 0x69a001fcbae76400350badd78eb89202777cf65e86df7baff36c08cdaafd1333ae001b18fa2e7d42eb75e3f2dacf11f606f7c4f7f629b2db0f15f9eb5416f5d33000d42f6437badc3faf0823ecdaefc8473f7dc07d1d786e, 0x662cc31f3dd001a3d98330000ec998b310019db3c3ba7ae001dd6797740033b5b2774003251f795b8f710a92c3ce371f3676bd88dca38fc40e43205c4546e2ee435b8bb6a54237f97379351eada80d3599557664001d934d, 0xbbad9dfb80002a0331ee4a3ef904ad909c9793f28651d29a580e92c421a634e4ad5eaccb413f7509a92d4dbe0b1035fe6acd52f74f68d8d56cc8003b20fcff0003ac0fc1f800682c952e751eada80f75fb800d0576f29bd7, 0x1ba00345e471ff6c800691548a900069242684c0069241c83800557bb4fddb35d2d04d9ee863ec7b781c05ae6e96aaf8b81720e4705391001769fbb66ba5a09b3dd0c7d8f62ee796e2dcad75aa70755c00682cef174005dc, 0xc95b165cc68509b1400648d211a2340003ef92b53694d5ba8e3cea93dbb1400644d1a61356800d16524a4800b643748f5dd9084607d529d5800345e471f43e80068bd1e4608c000d164f6ee800d17a3c8f11e001a2f230dd, 0x6754a762800d1ece99d000a272108c6e3001b8751ee2001ab72cce8dc2003246908d71ac00644d1c5ccb9800d1d918f79ef001a3b23a0440800349211422000fbe4ad2993f4e48695a5248c0fa5ebb14680f4ca549f62800, 0x1a356b2d60007b500cafdd0003476474028040064437bb9c003b221642c00652dcbb980010d1e8343726e50003bc66524dc800345931262000fbe4ad2993f566c5422810f79738d7a674d69bdc5a92570f4909b8c8c0fa, 0x624c480064761dbb800644d1e6a0d4000764c9d93800c8ca654c800c8ec0580800675baf754795bbbb40068d5bab7400644d1e68cd1800764c8d91800a27ba775c79dd80019d2c8dd5bac004eaac681375000d54b5a74ee9, 0xc9fb8b4dea45912ee3bee7dde84635ef0001910edeef001919382700007df25694c9ea4907682d8a43477e50263b9a5690bd35b9de66e2dd1bb1919a3ddba97522c8dc92ef75301532c9cd44b6bdbbb9891c49adb14003c8, 0xd3dbd4006f3d79bd0003add43bcc006f0216f33788007646677800052483b251f7c9fa5362a451989c3566f0d32caf78c759f4343296f25ac806766c50003d329528de4003256a4d5ab225dc77dde84635ef10007df25694, 0x409bf000644d1c5acb5800c89a34c518a001ab751e599d9bec00646d1a9592b000de8825d3158defbe37c92f76bbe80069fd6fbe40069ec3eeb75eeaed72ed358ec97465df7c000dedb337b800d3dbd8006f574ce980061f, 0xe0600323b14e0400195e994e07b52b6fb8f31a3522c870130ad76fc6e8cead55277021737f700e02001d9700e0000086eff81bc00003ac0f3bfc00679dfdbf8006fdcf7bf8005e7cf9bf4003a07901702e0003145aeb34ed, 0x347bf2a233ae0c0032327f4fe0032368d4b29640064cc9b93a59705001a390b216000caf4c9f7c95946421492303eb80d22403c0b81efb8f3a91645446754a77e704984917808001ba7be3bf04001bbb812f5d54b756b579, 0xa41c2000484dc64607d33aa2d4a4f7f06000caf4c9f7c9594780e4d42dc1a910d84aca663cefbd48b226170731468cb99a89dbc040064c3f12cd80f0700191f2368ec887e0f395e9627e00064dc99c0b77539e0a9654ca7f, 0x3d400308e12c26e1ef3000d25a44f51ea000f80fbe4aca2e7a90d31d46ce9c03407067e2f35b66e5c26fb5f0721821bf347a3e810f7a239084607d529a3e00347223446001b6374b91c24001f7c95944fe301e03c1b2664d, 0x20003251f71c18f71f00c02accaed3f7026042abb9102da0a2eb6641cd6909a926cf77ee95d071ea9362ef1df547f286120007df25651e1147cf5701c2321371f06230ce902516a3e003251f7c99936906110007a4f55e6, 0x79857385800c7ce7f21e3dc3d88762b9071ae3db3e6ec4188debf0a6bf78785b81d8a0033b5beb85705c370b0019c1bc70a0019b73766e0018f9cfe43c7b87b10b9071ae3f106236bed7b09ec500000f4161300004325e41, 0xd487a63c70d00191b46a514a20032328de1800345e461ac358001f7c9594406650c7ce7f21e3d02b97721641722e3eed3f7426d690745dbbd746abd1fd68f1385e4fd2921380918dc7c199d204a2d47c001bbd624bc973b8, 0xc85906ed3f7426e45075dec7ce7ee8e43019928fbe50ca347c6b70c4a3c3b87f0b789ad199c848ec7f122e116660029752c5eb844003e002a033251f7c9993708d2d656ccea4b33001928fbe4fd29213878001a1c3787000, 0x54064758f3aab898003ef92b27e94d583407a65295dab4e5ea58d6846431181f549f89000c8872ce58003ee0332564f02a35b86251e1fc3a3b0f448b84788800c947df53ee8e20001d9074a3e001d60740e80000ae5d, 0xd4ba91646e4977c5775301532c9e9cded62471258333001c31344bbe2a00348a684d00000af103ef92b4a00cc9f9772164172376907557e23c4b879492303eb89ea4d5bc52103010b9c1a34699e24003251f7a4f2bb51f14, 0xc8da3520a41001a0b3c5d1000033251f7666058ad909d2a83728651e1eccc0063e73f90c0a80cc7b84b251f7cbb90b20dda7eee46e8dde41c84f7d333a3e42f78bccc9fa538871221a3bc66131dcd2b74d6e7dc5bb376b23, 0xe3000238c7dd547a8fec733da8065af17001a49e41fd3fa0012b1ed8e7c5800659d5ba8e72f15001923484618c200345e8f23646c004e6abe8077d00057b39eb0206dd80034764740c8180068d57aaf40068bc8c322f6800, 0x1a1c6b8d800d1ed3da7800c8c9ad35800d0576f20e3fb537b520e4aca7a6922c61e306cf8ce42cba06b8acc21a1c6b8c0003d5a923971a00191933f19001910d99b30000700ceaae2bbe88dea88e7c5900a16e2e3407a4b5, 0xc7e90729eaabdb9288dc73403c5b5469a48bc780d715e372d6610f436718b8f800e3ad3d95a1646a8c28b71e001a3918230001a391aa35001a3da471d0017b720e3fc949048df16d500740ca6b69fc578dd2696ac078e000, 0x8c5c900068f645c8c005ed48392b29e9a48a0740ca6b64dc6e93301a492c751f22001a3d93326001a0aed909e4118790800c89a3ccc720001a0aedded48392b29a45c83bb31feaadf446e39a01e303bf8e719e3fc6000641, 0xa492c751f2500194f255ed26a9063a219c8396391a32dd24c649ee9001a3919232001a390ca19001a2c9a93500194c77ded48392922e41c7faa898c73d4fc8b8cf24e4800320e3fe417b520e4ae4790b2e81ae3754351e52, 0xc538b316b9ac52001e42f65ec00329abdbda90477935e4baa898c93e4c00080a068e9c600068bc8e40480800d0576ef6a41ca7a6b8c7211dfc909aabddd3c9755131927ba4005ed48392b29e9a48a06c0ba6b64dc6e93301, 0x46521b95000d1652ca5800c89a38ba174001a3912a25001a2c9f93f0011f630659e52003552bbc53ca00064a4837b729abde315c316725c5a3f393800d1791c7e0fc00124e399014035c3168005eabdb14e2ac50e6f16000, 0x7644688d000764d29a50002e9cb119c66e5a003246908cd198006924668cc00204b65ca8ba1012403800b81127e89576f2bac04279047d96192b960002f89065872b0019134697c2f800323aed5da00345e8f2404800014b, 0xe4b9635562dae03f392800c95a0aeda41bdb94d5ef18dd9c8374e9a7af87b0ef26e4faab9462903605f92a6b64d9331652b4096cb94e5227f1d112f2da27219a511aa552652be28c54e6f92800d2295d2b800c912664c800, 0xe41c89932faa56c06b6ead9a5a9f54473a5436391000c838fef6a41c9594f4d245e3390b2e81ae37cb790724e4754351e528c1c9000719ca79071feaa48392b7d71fe5a001008fc8e7c9c00682bb77b520e4ac8394d5ef18, 0x1a49e420740e002825403d5c880068fc892b690198330003415dbca691720e4a4837b774f25c7b8ff55727e480740ca6be37c8b7d715237aa38e34fe2cbea95cb5603ba40072403a9ac0ce4a4837b720e3fca7aab93e3d, 0x1cbb97f30001b7dd6bd077daf1f03e3119b61fa6d54cdcbc006a1e5c001d91f3e5a00392bc5de9c94006f5755c9400691528a5000692d227b0f60007642179200075821442800d1da3f2217134d434b8800740f2034869, 0xe72001d8e9ed7387dd6eb2798f0b9bed90dafc35bf38001be1fc0e4e6e001ee3c1e6bcd8003b235bcd40069f76423f9a000dedacb99800d3fbd8628c5001cb798f32001cc083bd97d1cc4006f4e5bb5f98730001cc013f30, 0x9723bf901b6ca319ca63cc375ac7996a0da6315d8ed9d97169f40211afb241080076408410800c89a3c10821001c95f06f4e67cd1d8ed97cfcd9f43f01cbb2f9d6cb001bdb57f3a000f739b72de71cd369739e6c0034feae, 0x63f4f9008fc8e6084006b1d827d5323d87804a39f000de613f9e800e5ce939e000d62d9f500c5d7bce79c1e437478e19432001c94acf32799ccf69bb1db2f8df13f0413a4f7c9b6e76001d93ed36c001c87256cfa6922998, 0xa56812d930190c7e14780076448490800d68f135a907db7ac79e17a4cbb6932800039aa809819c7aa4b1f3676bd88dca38f52988321b90b89901c5dc804392920ded4d3cee1972dde9cc39e0277c0f679eedbe6dcf947be4, 0x708e179ff40afa0e1478007400e01c000ced6fba0000d3e17f9f800790c4d89800d22a4d49800dedb439d8007580cc19800d2294929000dedae58f800e5bbd39e027e7bb5f6d84e4cafb1ecf36e7cf91063b329848481136, 0xdb3cd9f86f97def7cdb293413881f1a9552a0036994c2424089b52b4096c980c863f1d04003d70338f5491ecc7da6922a8fe66fe35ef39762c7f5873a4a4fc5f8033e7698e11be37c4a4f1039572188f2038f62790dbade3, 0xcf0eeb50badb7dd19c367ab856c44b7470019db3e5bee8c00336b62e8a001d60b116200350badb556c6da0b26ef797a2000de630ba180074030861000de6f43a10003d9ccfa0bb1db2a55f86b4df2f7fa0800e4bccdd8f38, 0x2eef01ec12851e003992952b3b4c548000338f54963ed3491410e827aea3fa0f2d20fcc9f46b4528f6711f4272ae4819e20c8708dafb8ee87901b95e1bd9d10588a9e8b707a3c5f8b69a810800d4516e2d800e5d17e2f800, 0x15e0034f8b9172001d60b91720000c8d03d98fb1eb9f72590311b8e52988054f417f1af77c7391aec7f86eb04a5d04000d004fcc22fbd9d93cd86ba53e1bd04006f4e5af83617307b3cd9f4107db6a3f9e45f001ac760bca, 0x1bd626158000e55ebb72bc2e07102933d856399295173d2369c0f298530003c4d6276ba4827e6117f9e84ed92aa0ac196780560003d7e67af45cf487bfce61a6f9066fc7a4800dedd13a4000ced6fae08afe88001d00af, 0xbdb3cca6461d4e560989da001923484652b00039015be2a5300038d0260671ea923d98fb4d0213d4343a0e4371ee7b11e4072ad7b106827aea4dafb72bc2e05c1dc1299ad4ac743e8f16f25241bdbc6810800173d20ac158, 0xbc6e13a35b7cf4e2ae235db90e24ed198a803bc84f208c276800019cb3a8f56b8d039aa809e3ec7ba6922e2372ad79c9620d0590dafb8eb8ee22dadcc701795b89da3319317ad1369ad2ab2b0160b4ae26000cb3ab725241, 0x695c90f6a99aa90480e01c000e34098190398f5491ecc7da6810eadd47964e5c4c728e3d4a620c87c9454b90e83900ed432de9cc22f8277c0f6764f361ae94e3c4ebdcb774d2c69038001c8395d47aab4d245d04f5ee8b75, 0x3da3614cead39f4aeb2bcc409aa0a095890008519d5490c4680e000d22a38108000320770f61dd0576f29e9a48bba4cc641c7ebd75563ec7b931ebd23e4481d7d0695f9a8d9d171b52c166917cdf539eb691b581a92b8d2e, 0xbb79071fe42cba06b29e9a48a6617ae3dc983bc84f20e43c8f94afa1a194a99550e182a400682bb794f4d245dd266320e3f5ebaab1f63dc983bee8bd7c3d8740e8190384279072164dca73d2fa1a03d3295dde8d4ca584b9, 0xc838ff1ee53c983bf2120dcba06b4a6968c2bea91f23a27a8f29460034003415dbca7a6922ee93319071faf5d558f7260ef03990b2e81a15394691f2240ebeb51971b52c166917c34bbeb8b91b038000d9e958ce69400682, 0xacb5b75415804354040b4a8b8a3a6c6808999f458bd9b7b16c16465001bcddf45b0019db4f61f75afe447eaeda7af5f515a05db333687500313000676d037314700076420440800758204408008f3183569da001a0aed95b, 0x9a5a9353ea88f34886c019001a5356ea3aca46f54479dd1360006e9d0576c0e15bca7a69229980340674a01dc3d87720e3f5ebaab1f63d1df745ebc61cf41617d7467fd48e994b064c7b46c299a56c04ed0d0ca52e7569cf, 0x69f3b2b3a01e2e00176f2bae11940068d55eabc0052aace9597c800cb005c0b8000391825c8d039a003221cd03800323af9034003415dbca7a6922ee93319071ee3fd54bd40e15b0340674a46521394691afab52c166c4b9, 0xa2d2e49534e375ac476731e69b4f693b169c001d934e69c002aa4c2349d20003b2348690000eabb4fddb35dfd04f307592ee7009f7a6d7e8200345e471d43a8002bdd55c5eb4204e053c17c974237aa25b9ed8f3c5c0033a, 0xacecac8dea896e7b54cc65bb4fdc06e826ccd689fa25bbf8838bb5ed49ab711b4e9adcc7a4b23a2d550f634e00038080d23e920034164a4da9a23f3c4e906ede66b125dcc4006914da9b4006823ef1fba0f483d8a5134486, 0xaa86a5a8bccb8a5071d000764d45a88007646a4d4800c88760ec000d22a694d000c6d8df1c000c758edce6370018db1be3873b8d80065364cabda7717001a69228e02404049aabdad0812d94f02e88679561ec3bcb355702, 0x1df9300cabd03548c84f20e432c33d62c2e9d1a991cd02faa97c9ed1b15c23dea82b1c5f1b638030a6b919d8e1852eaa63a677540f5484c768340c800c9f1f4778cc95b8ec003b2676cec00682bb794f4d245c6d8e14d4c5, 0x9b11e65cea49b0003415dbca7a6922abdc75ba69181a95a56cbe4e7c74000f8a06a47ba40068ec8c7c4f8800d0576f29abd0324374d245c824279072195b8b00d4b039a05d7cb2bc74003415dbca7a6922e41ba2f5f74998, 0xe2d8e800682bb794c0c90dd3491720e3ac7b8ff5532bc9736084f20e432b74a62c5f54c8f68d83b43407a65297359756cd8001a0aede41c7592c0ce53c7ecaf5563dd3491691d4940e7b46c50d2b72b57aafab52c174a651, 0x712da5cd623be18adcab976d57b00c800c5187b0ee29718e6db6e23c577b9ca3687337bf96000c538a31539bc500032990dd359075532bdf5c9f9063aa55c5b25abde31ca80063ae4fc6f797298c085b56e599e7c58000d8, 0x237aa3921582992d61385ce96003415dbca6f5e6c305e623bd7d721e2a5c65af4a0012c751d24a51cab98800764cbb9500040c81f1ecd8001a0aede53d35905eb81921b36325241bdbcab14e3fcb1bb30f61de438a39662e, 0xe9a00336dc4b6d6e2e3382e9c00336b9b6db6dad6387e9a003415db0323a8fbe41ca78a355727c75d2f25abde98be48dea82b12df901749cfd2c002bde31d30000193efa0aed8eac518eb29eaae4f6d6e1e9a48bc6fa552a, 0x1a0aed8191d47df20e537aee29b55e1bd8deb1c2edea18f71f65d70390b2062071dd44006aae4eaf78c2f969f4aeb4259ea0003415dbc82f5f2c72cc5ce25b4b9ac477c315b9572edaaf674f0019b7a6db8e9ce1db55aa, 0xd248d91b000d248c518800d0576f20bd7c7dd4f2165d73b8bdb9381bc2e7400638c5f711bd66ebc3c2b17800c718f9cab90c5ee76f76306eae740063ec7bd4b1039572188ee238f712d76e4753000e51c438ec4771daff52, 0xe8b9b711f52ba99b1c9633c66002ea682ba800320e53ea18f72ee4271bd4ba9e20715d4400682bb6064751f7ca7745ebe7ae8dd37a7eaae4fd45ceabde30be59591b6951cd0b231c5ebb7a839d0018db1c2366a345b17800, 0xd0576f20e3fe3005fab47444b44f2933a8e55a164757001a0aede4102f8ff2993527fc87aaf560011c63eabd44b1d273920eaa003415dbca739e3a72126bd5000682ba99b1c8632ba7d17190007afa09c536ac417b2d8b94, 0x8fb4232975b001a49e4202404001e430f61e003415db0323a8fbe53d34f5eb3d2ae507ba4c759e431f729508eb4003415db1d47df29bd72671fb296e5eb2003496913dc7b800682bb79071fe53ea8865ebf2a695d5fac000, 0x3ef94f4d245c82f5d76f51c7e05f2c2bdcb5c632e65ecc199333668cd58cf15b88735883173956db88ef763271f721aedc4721d510ca25467d5bac75a61e80bad90d1dfd67abbcc9306915dcb2b0c0854a325ab6c9400721, 0xc97c6fa8d2aeac81d03800d056a40c9f7bb794f4d245a54c16946a39632d477971e43d580032b236d2a39a164638bfa88000327df415db1d58eb29eaae4fa695ef18ea8be4ba6a896f56c006580372600039dd0576c0c8ea, 0x64a0031d727e37bcb29a164628daad90de2d1f4a61fc963d4400516677492899fcab600329e9a48a68f91cb2a93c65ce80065646f8ec7342c8c717b2500191d74ae9001a0aed8191d47df20e5373ac964c6aae4f8eaade3d, 0x237c7639a16e3c8c317b25001a0aed8191d47df20e5340f87b2c64264abb72ef5040e0000c9f7d0576c7564140f87b2c63aca7aab93ae9d34916e8bd7c6d8e192d2a9b1d331ee4be37d5b3d2fae8ce77a8d0d8e7c8098f16, 0x6746a1934b3a809fd92800d0576f20f4b40f88592e5840e003415db033d2d03e215d23a8fbe53d3491720bd7d55c9f1d325a55363a663dc97c6f7974aeacbeb989fc8e5ab631f203675265971964a003246908c718c0032b, 0x9dd2008081d5d3c338ed25ea2003298ef21a90522aaf5dac96934f03dfd2c006a7d513bba5000d0576d2097c1d594f4d245c838fc0be58c512615ee1ec42abd76f4f8c24347793564b5a2934d83de3763e62f00194f4d245, 0x21baa8be0ea48b49bac1ed5353b8ac6a8eb0003415db03281e6c74bc5f94c988ef21baa8be0ead34915ebf5703aba6cff1d73bd60004d8203d5a3da01d4fcc6320d003918bab800c8ec13ab000ca64c47790d9b03a8fb9ed, 0xeae075552e9eb3c76928d63d74590b75a1a1c37ac000973cc756e591e91e7ad000d1d918f59eb00194c7790dd553b9cea1646145bac800d1aaa955000d24f2102a05000f218ab15001a0aed81940f363a5e36c5f94c988ef, 0x338bf299311d5aaa6c74a2b03bc86e9a48af5fa5e36c71d47abf58c7a075a8aaa5d33b9cea0142c8d9185251adc3b98d5b60bd02ad800eb1a0aed81940f363a5e362f98bf299311d5aaba515862a8147790d483a6922bd7, 0x194d0b4f0eb6abc0c75c001c7518516eb6000f6f57bcc906a4f59030abd934f0eb200329a163da3bc86ae9460e77acf58a267f6ce759000c999de38eb0002f3751eae0030ae1670dd440023546d8dba5800d0576d0397c, 0x501095ce800d22a0140000765bffb0000790c098100076447faf8007642204400075822044000e523437975e000d3da8e38eba0000ca07c5fa0aede53d55363a517c1d5904869312b156f259018f7d2facf5c69ed471c55b]
private def sub_c_0_1 : List Nat := [0xe6d16c1624eb976a9b539d0019db4f61f75afe447eb2899ae5f5057cda004178757d6fac00692448890006381118db415dbca6859009ed033a6922e417af79b2581a030ba5181d873b2c86b486ebef30d4cdf60567294760, 0x73b3b9ce80003281f17f5d7af747415db1d594f4d17cab71873d746d55363a52413ef904f6a0142d2f6a4f5864d8db1c75e03179b25b9d554ba5181d8e464040d236448816e1c7d9d737c34b05353032943cc7d6349e13d9, 0xde61dbb3000764683b2800ec84fa3e9ea3fb4a3b2000799d8cfeceb592b2f67764001372941cc501097b180046c89102dc38fb59a6fb059b860fb0cebec4001d9761ec20008a1a0799d84004d8d0576f2981940f8bf5575d, 0x812fac156f4ec9daa5ccdced6a0182b027992ceea19060fdb015000de6effb6000765dafb58002281fa0176b001cb7b2bcc2a2563b43e804ef67b4f6a001cbb6ff69001bd39ea657d9c94d1766ecfda0005aeb74da7b3800, 0xa4dd880039dab606503e2fd0576f29eaa9b1d292097cd34916771ed97b524152af46b3c015000d0576f29e413ee3a8be1ed40285baf64b035799ebdd18c39eba34d84838db1c018554ba5181d8e472c86b7629e145a43760, 0x9b0904be0ea3ef905ebc8020392c0eaaa5d3c7692d9f1adc30f5b15e1dd6bad0009e0abf29b2b4825f0f6a16eb9d6e5e9cd03bdb4004d81d47dfa5c802038f57d762ec8003b163640a7c293762001a4b489f03e0001769ef, 0xca685b1ef5bc3c07710b4a5dac4acff5a0012e6926a3ab6003415dbca63bd7d46173a0026c682bb794c0ca07c5faa8be0ea3efa6922f4aab7185ce82a65646cac7649e0abfb6c80eb44057d63d0540031b11bd0576f29b2b, 0xee1dbc0068d599dc000522678bd6904add33dbc0068fc8ccf13b54967800347b3cedc002ed3f7569db40017c2fefdcbf800d0576c7563d73b907259f7ca76a630b0521a4c7b155b3d5a906847e403d6ab2ea7d4718bb2000, 0x498003b7ea833e7b500caf33e003b7ea8236cafb7749dd3a8f2de52c9fdc7b9256d4c4497a8cca4067c0068bd1f91346e4622467e3acbb498448004798f7dc3b9000d54af63df71001dbb74ea3cb794bb7a561b07b63ccee, 0xee8001e430861000346e44309798c3615c2ce1bb9800cda905265e6ea26803f114840ffe18287260e1ed75bab6d6a9b676f001a4543a87000907299f7c9f9532b76ed4794b2dee933f9600da10674abe782bdee13aa3a90d, 0xe80580b0001d470b946eec002f3751cdb9bf50ba8eea2c42e038b552bb381ea4f7a9656c1f0b3dd4005e6ea39b6103ff860a1c98387b5d6eadb5aa6d9dd4005e6ea39b737f733a36ab0a6706109ee909ead4b07e56859, 0x9609da274ad0b2162d8f770019193b2760001702edbdeea00036bef7a4ae0ad6c9d99a7b50badd78e95ef908788659e73da35ef95e56caeda9072997f75039f6a3e3785b09f93e87b05e1db5e6ea3dd3ba946eed0c058774, 0x79cf68d7be5795b295a76d48394cbfba81cfb51f1bc2d84fc9f43d82f0ed9f3126edfdd3bb9ead48a0f52f78eac06acbcad9a2a253ddaa9a200258523355de000644d1e6a8d5000c8ca0d41800a427f3ab775841dcc0e6a5, 0xbd2e1268800c7b9031163e7276b2dfb756ff7a4589d1841ddc0066d5096f6dfa89ee80031f76f96148cd5f6f0018fb1eb1d0d3902111e1ede001e431d63a000fb86d7def495c66d2b5b276669ed42eb75e3a57be421e2196, 0x86630c003ac18630c001f70dafbde92b8cdb9bcad6c9d99a7b50badd78e95ef908788659e73da35ef95e56ca569db729e54cac904bfba81cfb51f1bc27cd3471ee3eedea9321f7454d71320622eef6aadee706f0dadbfdb8, 0x49bdbf4d1c89f9dd00041f95a167b7800d2293526800cdba85d463dc7d8ff4e8c3b89900f0b1d73c7abba28951590ed65b8b7f85f1137553cdfc68532bd23f100864163040f0800d3b8f72077773d90cf0800d4230dcf9e1, 0xef3deb079dd17b0c7bd8007582f45e800d42eb4ef0be863de8006a175ae6d4f60f3bc2fa10f79000e1fbbf770019b737ea1750eb7ba2895156e3bbb9b53d83cef0be843dd0006a1162746187770007ab27daab7b9c13da87, 0xbbdd0004b08441abbe800d43757ba4ae03936e19869ee800336f56eeb36e1001cee800350bad3a42ca1076f0019b737ea175baf1e73a8ee9df2d56704f6dafb79be9b30c4324d9001a85d6f77ef674859420ef800350ba8, 0xd42eb75e3a57be421e219679cf68d7be5795b295a76dca79532b2412feea073ed47c6f09f43d82f1b0a689093c3366db5c4eefdd144a8a50b85fbe8d0038ffe6a05d3c200350badd78f39d476fc2ddd1c12a6efa072104d4, 0xd84fc9f31263ee78416e780041d9dd70a9b76c7a367a3c200336e6fcf0eeb855aae9b71668f7d70e746e9e72b7f351bab059b766cd5cdb0019cdc3f7d0016dee2b819a2001d602d05a000fb86d7def495c66d2b5b276669e, 0x1a4b489f2efc00347e4497b524d31a60019b737f0ab55df73937570e6ace25118c08988a50a9b60034922644c00036bef7a4ae336e6f2b5b276669ed42eb75e3a57be421e219679cf68d7be5795b295a17f75039f6a3c2, 0x210f10cb3ce7b46bdf2bcad94ad3b6a412feea073ed4785b09ec17876cf98931f5cf0009dd130e156aad8e7ae8dddfa6f7d70e7443b629b8b347395b8b7f712e9b75274a7a6dd1167f428f54bba89aa26d80034d447bf511, 0x514a162060f158a705e456ef6001d00bc17800348a9c538003bbea1751de7be28aef200336e6fe156abbbea175030dbadc4b8dde7be28aa22003bbf7cef6a2a850003c21b5f7bd25719b73795ad93b334f6a175baf1d2bdf, 0xcdba85d43adefea9bbcdcbef7dbf07a9c17914a2b0acef200336e6fb71719c15aace0dcfbf800c53ddf36ea1750eb6e35d5ef3712e5f7bedf85b07a9c179087546a7a887cbb777c001a474950da927c8f9000d42eb4f5289, 0xb6228e0fc4e3842b219a74001910e11c2000e80518a30017a8631c883eeac003a0d18eb0633ab148296f50c6000cf25dc21d46216a278000069cdfd44679a8e5cb3c0019b737f0ab5542ba75c4a238f9b6f7cef344400777, 0x75baf1e766fe156aa855c41878fba75cbeef94dd4511b58a25c176fee9df30b154f007b93a40b1d49d0006a175a2f3b7e0f4e96cc4ca7183f138e10ac8669d0006914e29c4003a01322640076fcdba85d43ad4e8db5d5dea, 0xcdf94f50ba83eaeb75e3ce2b5b27855aab63dde855c4b97d393a109d196b1b6f79ef7756228ac13f44627274001a85d41f5512e0aeac4515827e88c4ed18003268cc813444003a013e27c0043388a5d6228002b5b2736ea1, 0x7507d5d6f77a1571061e3e184e08982a6b596fe206711602b2d8dea84428d3c9c283e308006914f29e400382ce64c00066dd42ea0fabadbab114560c2bb24c220289d19dbed8db34f6eac61000b7f0c220751cb31000066d, 0x788659e73da35ef95e56caeda9072997f75039f6a3e3785b09f93e87b05e1db1f57ccae15a66dcde7866d82d4e830adb5aad3b3673827b1d4dafbd62e26026a0f95f3846fa049352631906100086310cb91300019b737ea1, 0x3a884d20bdaad000676cf0eeb29bc2b6d6a8521c76d507f14dccb9c9c2889be1d54ccf0800790c5cdf000758290520006ceadedb5aab819bf3836bb7171bbfb85bac4c0003ef7a456b6486dd99a7b50badd78e95ef908, 0xa666fa6c800ced6d6d4de6cf0eeb29e9ed42eb5f7ba5dfe0ce20099c9a9c7714586d16b68314821318e21800ced9e1dd033dff9bb855e1bcd6a7a0058146ad18bc318c7dcf51d8b8800008a0d41e949218800b5d795aeb17, 0x1469e5bbc50862003a0676b5379b29e9ed42eb75e3e3784f11ed6c27e4f99efc4387b07e28699d359397eee25690c631c31000f217eafd0019dadada9ca6f99efbefc9b44538c3d1d4425b44d9a9716042c3d0019dae65ce, 0xd33bfdff0ea21336cf0800eed9466d80048a0ce28458000f120fc503951400066ee144e89e5eebc76b7a2b7dbf4df40024dee60e210443001a7b50bad160e1943c5487a0033b6787759bb855e1d3da85d6ebc7c76a618b17, 0x9b27745ec214e80003695ad99a7b50badd78f11ed6c2d92fbdd2bdf210f48cb3ce35ef95e56cada8fc861130ced9e1dd76d48394cbfba81cef8de13e87b05e1db3e64e87873770abc2d7218c3d62f10dbec58939ddb2958b, 0x8b114218800cddc2af0e9ed42eb58bc50dfe28ec5da9ca5dda28000ca71413cda9eed36f29109b16ffb4cc500010f4a45a9b6b6b6dcb68a0c003b9c43bcc3407a4ae8620033b678774f0adb5aa4e8290e3a7283e9d0003c2, 0x88779ba06a4075082280007580e81d0002b5b2436eccd3da85d6ebc7dee95ef9087a4f10cb3ce7b46bdf2bcad95b0b6a3f275039de117feda904f09f7862f60bc3b67c630898676a0d9e1dd6537cd9b73770abc2d718bb7d, 0x79cf68d7be5795b2b616d47e4ea073bc22ffdb5208c2261140f0bd83ee9d33b6787759bb855e141f9b5ae431ca793cbc3b67cc498fac58d33a6a4e13a6fb1268bdf710620c006ca83e9146649cee710e0174007516000773, 0x7be421e219679cf68d7be5795b2bb6a41ca65fdd40e7da8f8de16c27e4f60bc3b67cc4c33b678774784fba74cdb9ba18f0abc2d72280830672706637d880c5e1e88300056b6486dd99a7b50badd78fbdd2bdf210f49e2196, 0x21b9db4f3c47b5b09efea175baf1f7ba5cdb9bb3977dce79d2df5c15124c21eb08bd8786bc36241ebbc9e63cb4350993130000d9db1dc241e000660efa587840066dcead7098000184fbde915ad921b76669ed42eb75e3a5, 0x8ea83c00676cf0ee8ad6c90dbb334f6a175baf1f7ba57be421e93c432cf39ed1af7caf2b656c2da8fc9d40e77845ffb6a418a020c616537c6fa1ec17876cf989310d1de3309d2b42616c73d746162745ff93000194c660ef, 0xca6f8dec17876cf989820fb7d6dfa8aefd479658bc75d4bbff26c1f26000351ee1c9993eb09f71d41707a40a62e00329a741d51834ce4e37fa6e311ea2a92ec6c0dcc5cbbc0064fcb71d53a000ca62c4e8bff8403a8f564f, 0xd78e95ef908788659e73da35ef95e56caeda9072997fd85b51f9676cf0ee898245d340ce0f9300019db3c3ba2b5b2436eccd3da85d6ebc7dee95ef9087a4f10cb3ce7b46bdf2bcad95b0b6a3f275039de117feda90628083, 0x39db8aa0433c9e424561f7815100006a1d33938e16e2867080564310009174d2c183ed8819b63000d9ed8daaceebbf3db87dfad8800676cef9ef7ede8b5978f3eb5e41ebbc0067fbe483c003ef7a456b6486dd99a7b50bad, 0x1cfb51f1bc2d84fc9f43e6260d9d5bdb4eef42ae25cde9c30db763eb58a25c176fc2cd8e18c2d8b01e6f53628809e43c8007581ec3cdea0f2002d6382ca7a8616eff881934666e28411802e8ea95d16000653d432e751e59, 0xced9e2283ba14871e0fa45c9a3323abfe3d4598ff0ea95c1e4006a1750eb5b3ab7cdfddf85670ce29ef39bab513dbc61800106309f7bd22b5b2436eccd3da85d6ebc74af7c843c432cf39ed1af7caf2b6576d48394cbfba8, 0x784fc8bc3b61879db3c450a0cee9bc0a438f07d22e4d1989f1ff4fcbd63a8f51fe70f4bc61800106fbde915ad921b76669ed42eb75e3a57be421e219679cf68d7be5795b2bb6a41ca65fdd40e7da8f0b613f27d0f603c8c3, 0x863082570b13ef6dcdf8da81226c6e00075826c4d8008430006c0dc1b58b86d0003a3b8b0b431001af230bfe1461627e5783fd0b40069e0ba3e22a3ab0003a8849306c60026de51bcc4c000241ca7a7b50badd78f2b6a3e3, 0x7cd9da285066c6369448d0c2e36800676cf0ee9db506ca7a79d58dc1b507e5ceff066744b35bec2cc5c6d000ced9e1dd699d3593a18c2095c2c4fbdb7c2c6ff290dadc826e048da0019db3c3ba76da85d6a45c9a33216e99, 0x1061e4618da6ceadeda50ab89737a736eb58a24a3b827571505643388a738fbcae0f20003c883184fbde915ad921b76669ed42eb75e3a57be421e219679cf68d7be5795b2bb6a412feea073ed47c6f0b613f27d0f60bc3b6, 0xb90e68f01562b01d8005c38ccda0e24611b4002ea5d7bb0e786180070e51ee0883000e801582b000309f7bd22b5b2436eccd3da85d6ebc74af7c843c432cf39ed1af7caf2b6576d4825fdd40e7da8f8de16c27e4fa1ec1f5, 0x2b5b31d28c2d3da85d6ebc788f6b616c90daf7c843d232cf38d7be5795b2b6a3f20f20b441e730579e1dd76d4825fdd40e7784fa1ec17876cf9ad6db9b827448a5472121d801e6e0abc2b394ae2743d2f36171865046d380, 0x784fa1ec17876c1d8a40f86c785f290c312c373a367ab6271e3090ddc81d800678775a85d6ebc1627446d5b4b62ddd60afdbd75e167db56d1736e736d3ba2f61c8dc001a85bc0a438f0d46d000b8400ce885595c30c003ef, 0xdafbdd2bdf210f48cb3ce35ef95e56cada8fc83c82d184ea073be31061d9450d0c2e1d8003ef2b5b31d28c2d3da85d6ebc788f6b616c90daf7c843d232cf38d7be5795b2b6a3f20f20b44182bcf0eebb6a41ca65fdd40e7, 0xca65fdd40e77c6f09f4363c2f948680f41079b73705512dc2a571e1b5d787b9e59122d7352e0b8c27654ba7914709061800cf0eeadb5aab816f5bc36a59f7aee65ce6d86f96fd80106000ad6ccd3da85d6ebc788f6b616c9, 0xa8e3d336e6e0aa427854ae3c3787b9e596b9a96f1c6158cdb9b42fdb17733154ad65c9c29451b4021d8000762b5b334f6a175baf1e23dad85b2436bef74af7c843d232cf38d7be5795b2b6a3f20f20b415e7877430bb6a41, 0x7e41e4168c20ec518a3dc10ec0003b15ad99a7b50badd78f11ed6c2d921b5f7ba57be421e919679c6bdf2bcad95b51f907905a0af3c3ba185db520e532feea073be3784fa1ec17876cf98931f5186350a4116c29702d6db9, 0xd43b26d6db9b82e1d6a614b819b737055e1593ef08916b830e4e2c6d340ce1bc492d830c00653c9e434778cc2692b55a69a381b8a310c300056b6669ed42eb75e3c47b5b0b6486d7dee95ef9087a4659e71af7caf2b656d4, 0x75baf1ef90879db25ed1af7b0f95e53a83eafa3616cada8fc8bff6d4823083c82d0579e1dd076186b572997876d6aaf0e6d0aa25848b5cc9e3524e10d1de331bed8b5696b8d13868c63e0002c6d340ce1bc492d835000653, 0x7a456b6669e74af10cb6a175baf1ef90879db25ed1af7b0f95e53a83eafa3616cada8fc8bff6d4823083c82d0579e1dd076186b547c70acdd6dadeb6a70cc22e65ce7346f96fd801f000036bef7a456b6669e74af10cb6a1, 0x1f00003b15ad99a7b50badd78f11ed6c2d921b5f7ba57be421e919679c6bdf2bcad95b51f907905a0af3c3ba185db52097f7d0ea1ec1f5186b547c387b7dd1adbb866119eae1096b62daae6dcb7346f96fd8018600036bef, 0x1f1d1ce8e730ed9e1dd76d48394cbfbe859ec206e66e0ab9cb27e5b274b1a3a8dc0019e1dd0f82f16fae0acf6106f87c000cf0eeb8566ed42eb75e0dcb6edaae6dcb7346f96fd8037c000589d11b45e0006a175a748590da, 0x7caf2b656d47841e415ec27e40b4610c31f1d1ce88b11b96a6daf6712d6d1b45cdb9c7745eb9b872370000c3c2e56b64eccd3da85f7bd20daf10cb3a81ceeb75e3a57be421e73da35ef95e56cada8f083c82bd84fc8168c2, 0xe8e2c4e88dc514e1af3463b536d475109c9f96cbc66ece44ea06eff0b0266902719b32edb6b3c89b8ff538dc001a86da368b9b738ee8bd7370e4bc0002b5b276669ed42fbde906d788659d40e775baf1d2bdf210f39ed1af, 0x6dca29c04aeb907f8f040d87226cdf000b536d5b417800056b64bef7a5b334f3df0daf10cb6a175baf1d290879cf6b611af7caf2b653a81cfb51e10c20f20adf902d1863e339876cf0eebb6e53ca99592097f7c6f60fabe6, 0x1b96b6dcdc1162744df5b1cdc1544b672c9e4e9b71c081a765cd62eb9e26e26c39d4e370006787757331509b89b0e7539d90007a8ff4ae380000bc0b1ce79e1dd6a175adddb45ccb86dc2ebb81bad9b82a896ce593ed713a, 0xd4236ad55e1cda15448b5c8705b2251eacb72baf3614610368000c30ec56b6669ed42eb75e3c47b5b0b6486d7dee95ef9087a4659e71af7caf2b656d47e41e41682bcf0ee86176d48394cbfba81cef8de13e87b07d7398f8, 0x38193fbab08cdb9baf370ad4978448b5cbc63509d2743b2000df64fcf0eeb50caeeeac2336e6ebcdd038503a0fd787528916b92e46a0cc4e8700001eacb72baf36146106f8006a175b6b6dcdc02f0258585aeb74dbc7c000, 0x775a8764de6b7bd035266e0fdc2b52de199e245ae0ef1a9270ff0002b5b276669e0daf7df7bd278865b50badd78e94843ce7b46bdec3a81cef99f29f5794fa3616cada8fc8bff6dca69043c82b05a1d86e3c2cf0ee8618da, 0x7caf2b6576d482370df653c9ef61d41f57d039f6a3c20f3b09f902d0579e1dd0c31b41d8613e63807666a1fe70cb3d4b8830fd9bb52f0a99f784778916b92706a1be0019e1dd6a175bd1adbdc2cf425ad8db66d4a5c00678, 0x75baf1e23dad85b2436bef74af7c843d232cf38d7be5795b2b6a3f20f20b415e7877430bb6a412feea073bc27d0f60fa8da1f06f82adbdeea20dc30da000f7df7bd27885fcad6c90dbb334f6a175baf1d290832cf39ed1af, 0x75039dd6ec9d78e95ef90879cf68d7be5795b2b6a3c2d84fc9f43d83ea5ffb6e534823083c82b05b9e1dd0761863706d7731079b737055e1593ef08916b978c6a13a9381d8005c0b7a755840831060006e0c32b5b334f6a1, 0x9b07dc8693126dd8a4040c3da80753f5aa92fac3cb07ab7a90685658c5a8c41800de9cb76b8760f20003b0270ec001d972e0ec1d8003add7987de695a24cfb90404d7fae94281280ec1d80015ad99a7b50bef7a41b5e2196, 0x1a7c618c30000b82bbea1860036763d0d38fa6c079204aa1ecc0c8b60b083a65d63ac22f996796c77203727036a8610007ae0ab415dbca6af71f2c0c7a9174d01940e5f120e2fd55d915f6ceba39eba30ea73a1a720e4b, 0x4028591875e21b4946b70e973bcb56e598f03e000549a1a7b46e00083e26e2b4423da368003d7055a0aede5357b8f96063d0d33600ca07c5faa92097c1d47df4d245ba3d933d2bee8dd34418c2e6830dff09b8ad108f6883, 0xca7a6922e41ba2f5e6c02a57b8f71f64b0d2b01ce883eba3686e3267d6075552e9e463e0d7c61cf4afba30c2054003415dbca7a695ee3d73af5f1f2c0c8392e6c24521a4c692c801ac7ac9b70ed9d56d5f305b526bc001ed, 0x7af7473d746e9ba0aede5303281f17eaa4825f0fbe9a48b3b9602bed9c309f5ef40f2aa1ecc5be7a41c163ecd61d995c0031840020f8da140308003ac140280000d0ca52e756e599d820c0001940f8bf415db4825f0751f7, 0x70f07c2adb6b54da8d78001068963f0f8001a0aede5303281f17eaa4825f0751f7d3491720e4b10630898c7e3d59665c8c2001a0aede5348ba690397c48206717eaac8392c41e3e1d47de30f2918436861000d248686d000, 0xd98f7f641d93fc345d3a1a0019234812335aec0ff000bcd850e01d9001a45431c00007df96ef435ef6432f368b702f6df3d20e0b1f673c51fb2468db6b54da8df00075819432800de9cb7abde6e61b5c3ca877d1db30b833, 0x58c003799045be0037a3f2550f647b45bd9cecc83ba958c00396f7309cf303b0f60ec003415db4825f0751f7ca7a6922bd737cfad4340b0cab040069ec3eeb50d6b7d64ec5f8bf0793b65fc0d14c6765f1286000fe74f6b2, 0x570bd3583fa796edd9700021ba6922cb9ec33b37207663a0003b2fd62e1d800738d3dae759317ee7ac1f8eaf62e001d8e9ed7387dd6eb235db67b9bf0799adc36b17001b4c7b2fd0001d963076000b1b9eadf04fb2b6715a, 0xca606503e2fd54904be0ea3efa6922bd7184af6b3cee5ea3f10c8f8bcdd5d1374d8fcb065cb1dec33b03b524ec1025f5ef465c1e5e676cee6308003ebde9cb7413d9e6d16f6d84ee7a41d3282c550fb39e28fecdcf801be4, 0xba6dc9c0daa1f000015682bb794c0ca07c5faa92097c1d47df4d2457ae30b1edc357b59e770fc0c65d07c40b8cd79babbebe2fd377a01865caa974f230f26bde676c973dcfb2d649d87f461000740f20318630000ab415db, 0x4827df4d245c8392cd7cb9ecbdcd913482e92f632717c6c0614d71de1955191000c8392f29a45901c5c0c2aa583542759eb69000320e4bbcc3a8fb9fd44d2038b818554ba560d6464400347b22690d2e86ac1000f5f415d4, 0xd50563aee536560a920e9a48af5c680f4ca52e772363c7cb00e7cbd6dcabd76d686de0031b01d535c77865546dc000e693f8c8d8c00682bb65f07511be49aa2003ebe5bbd1ebf4d65db5df40551f01e7b63cc2b1d7729b2b, 0xc5fa0aed97c1d47df29e9aba2f5c6111bd50c8babf46cf5185b7e52dca3080047e8c5965b780040e067415db2f83ab178c2237c93544007d7bd0fbbd7e9acb83cbcced8c89b7c7e8c596591000d0576d0397c0338bc8d8ea, 0xd74765dd000d3dacb663dfd9076489bba001a0aeda411d47df29bd7e4542086f6044d0247c0c3e5a0b02abe87600039a0c3186001bebab8fc20dd5800657aa1b78d0ca5501d58003d59665cb7d00046c6c5496440000ca07, 0xd54309913abc96af5ebf57e9b798150dcace865d81be8fc89ae18f80c702c61f2d058155f41be001d5fb0cb937cee8df000eafa7b0fbad7f223f59114799b4f5cbb17a2eeb5beb67e2fc1e4992db3b41d3bcbd63b3c68ec1, 0x85a002f3617c28e19f9000eae7ddd83d2ec32e4d7bd98b613b9e907551b39d9ba97cc001d91147a40037a7578fd18bb2bcc0f2f662df3d20e995f66b1e79c94d1168c2eec000682bb794f20a45d34064fb8ea40e5f120e2f, 0x58367061000eaf79a16f2d58c139f40277b3ccbb4a87c2e3dc69bc37bd0c6168007646c218800eafa7b592fd7630b757bf17e0f276cbf81a298cecbe285a0034f61f75afe447f575fbae5f56b0d6c3df666c87e47f868ba7, 0x2f98bc150c23da8050b6a7a54cac8df5d2b1d2fade1ec42d2918d16054003415dbca606503e2fd54904be0ea3efa6922e417ae309913abeaf92fa6abd37ccaf54724ebb00061be6e45503262193d5d8a7847e55f0b40c2e9, 0x86600329b2bc8392d5e974eb90cc004b98c4341f3000c53a9cf6e82bb6904be3cc97e6fb96ef40f2f679b45b1c9b6f9e907d92fb39e28f40e001e60e7e706f800734e6fce473bde1ce00341684184003415db0323ab29a07, 0xc96af4ba433eb359e3081acf59f61ae1ec43a02198005d27626e435001a0aede536570cda7e386760638ea30a270cc00682bb794d95f4bd4e904be69a48af5fade1ec430cdf301cc7ae37a9620720e572039ec86dd5c25e3, 0xca7a6922e41ba2f5cf6a01d4f2f5039cf9730cc8d931a551863075ecf50b6f364bcfa06a1ae1ec43a0219800d0576f29a452f9a692082ac53a9cf6cbdb8b6dd039cf9727aae674b403aa9470191d5906e8bd78c4f9a16de6, 0x50081695c4d0013c28b2af3d78daaa280894001a7e36c70a00441a984b12400682bb794f5569ac82309ebde6c97a215e974d0d3ba3091b26b202228009727a9f30d02631f620000d0576d2097c055715475b7c52064751f7, 0x2f994c15629d55733455c5b6e064751f7d3491720cb988179b25c4557a5d27711b8c520216935283185e6449c3d88744c490003a8ba1f7ca6af7554ee23720080b2b48a5f34d241972b061a85889312a26e3655ed3a24800, 0x2c8001a77388b00034f61f75afe447eaeda61c75ebeada409828ec9746599053d569c002f322a2cd850b3000d248a915000ca659112454c6c47957b4e2c8003246908dd1500067fd131340061ec43a2625000867a0aeda41, 0xb1025f5ef40f2f659745bcda00b9ef667d8590001cf799a0aeda412f994f550ea3efa6922e41ba2f5ef364b88aaf4ba4ee65646e401352831863f67a3d47f73ec4a5d2b04ec14b89a5922c3b0e4549f8b9ebc7145a4375f, 0x812faf7a445e60a72e7f66060fb224800de60c0180007d7bd3413d965d16f36802e7bd99f64450010cf415db4825f32982ac53aaae668ab8b6dc0c8ea3efa6922c4939ef30b237dd5ba8e7632b237c8b558d01e9b96adc61, 0x788f94d94d9001bd396bd9e6d16f6d84ee7a41d32becd63cf392f3e7c88336d3b32831fa314bf9a8000b4968c2f2fc0041f84428237000c52363415db4825f2e60ea3ef94dbebe6d5ba8dd5b6f9d83407a6e565756e30858, 0xcdf6b338387b5545c0066dcdfc2ad550a0019b737d060018a46c682bb65f2e2dccb6fcb77a4d4e61b5c3ca9c79ef3240dcf2ec0c364bec9b336c006a175aef81390575c7cdecedf7a1af36108c7e6fd0ca86e3e9b59e70e5, 0x9b6001be8838fd1f498cd10010cf415db4825f32982ac53aaae2db70323a8fbe9a48af5cb24bd1b119224c6e9b7cd1f58c3cdb41a85517a67c2a68b75b895394f736a9b2e9d8f35da65063f4628b0590005b8b8ce1299800, 0x4825f329eaab6e064751f7d3491622b227565c6f3542e5bbd1ecf368b7b6c2773d20e994163ece783e39f2267c91fa8420c7a4ecdd580088ba0aed8ea3ee30f69e6d1f089a3f5087a5508004eeace81903000d54af4ba74a, 0xa85cb77a730dae1e75abe879e09de64810aa8f920176d933026c8e57b752e18964001cb9d454b001a0aeda412f87ddf5a86e714225cf65a84002e2db7d0576c751f745089a408f80f39b461a280000ab14964d510cf415db, 0x10718356ea39d88f80065342daab4d245c83aa11464b6fa20e3f1318c1ab751cec450003552bd433d2914000d0576d2097cca60ab14eaab8b6dc0c8ea3efa6922e417af0ccb26a89a379b25abd9b7d290346e1f8ead1447e, 0x48b904613d72f8904b2216c988a1d5de6c96af50ccee65646e401358c3a1b4444a5d2b0692f0c97af9a3f4623d47f4e7d248b0ec061000c8392ca0bcc39f2e61ac2d7cc0011f3e66dfd84680f410749195bab000df48d931, 0x187b415dbca794b72e3d73b2dce7bcc03b7764311a9b60011871da270cc004908c5ab5f30002364c78b2280018eb29eaae4fa6b20c732364c6954e6e99c8325f162c8003415dbca60ab14eaab99a2ae2db70323a8fbe9a, 0xa9d538003d7ced87dd6cb10b908e030a61377304c8bbb677384c54e000e805d8bb000eb0530a60014123e90da840038df4bd4fa0aede5342d8eb55727d34915143e61e994b794b565796692433c428c689cdb57a4fe49cdb, 0x3fb21a5af5f39ef300c8001d47df29aedea170000629d4fa0aede5342d8eb55727b8b732dbe9a48af5f8dcdbe405325a9fc1e91f6a10ef262ff205406846266d4d4e178292e7db1b016d0006f312d600006f31782f0006f6, 0x21a4c49a82a8c85d0614743220032268d3223080017ce4056e7202a001a0aede41ca6064fb8ea0558a6dbdccb8baa861727c745910b6a7e976d2f364b57bd32e056796f8e00c32b2365d3ada30e3b24e73f58a264d4a59ea, 0xad13c1025fa0019040bdeb031c096ed6364cd3e86deb00190725817ddcb056b562bd6000665cdbb200122e4d8e373400191c8392c0be538e2434989350551ce4018d2e9192da000c89a34c698d00190725817ca685b53c71, 0x11a650183c54003abbf9d3d87dd6eb2340f30b36b9762f0b9bed90dafc35b966000fe7ab9a079979b4f61f75a23f57071d7afab693de04c14764ba3d99b45053c47aa6851f966c28f5a3938730b85f652d02cc0016eb4f, 0x185d5273dfac6d8e00c2c13b0b58a5d625d26638c8deaa9315a8f58353716a83cc3d45063f0de001a0aedf20c8392f29db44326464013502f1ccc6e4ebb3d5ef3280aa130bb0f652cd269e662a1bcf0a6a5c5e49daa058de, 0xaf30d695a8097260ebac8b3fbd8675c35001c8256e41c96763abde6eb06a5e675f86b2e7155759d67f61a800c8392cf547e9d70b4c1c3586a003415dbc8392f29819b68864c8c8020205e3998dc9d9331d5d9eaf7ae5bd2a, 0xa3b33653f2da2b4c265fa001c099326ba5735000641c9794eda21932320080c7302e30a1a818e04b759356886a00390641c9794eda219323200809358e793b265d902fd5ef36ee5827616b703297c171b638e327ad8acdf, 0xc986440be3abb3d5ef33d78e7200c69011bdd8195d2aa1bc80ac43597b3531b638030c57772c15adc66bcf05a72b78b5a80a6c7f42e47e847d8675acb58cc5efd0de001d5ef369ec3eeb5fc88fd5db4f5ebea7bc56bbb146, 0x7b316f9ebecae5d9b17800d3d87dd6bf911fabb69871d7afa9ef0264a1b27653f230a61400575af2c461acbde334e69b24b622003221d686a0026fcdc306c440068d5b0b6000647622b7800682bb790725e530336d10ce4e, 0xa610317dcce9ac5cc2bd917bcda2ddcb4dc41d2754bd60fc8c3a6e000c5f96ef4dae09fa1769ee6c5c00757bcd8bd8be73e5bda3b2827ed38bc001ea62fcb77a0bce61b5f5aa877e947739673001bcc466720006177a0bc, 0xbcd2f614f19e0b4d8b5a6e9405431b63840a19d404ed3ce6a7afbcc3ce0032368ec8879caf4253ce001d03c80ce19c0068b2a054000721d0576f907574dd34a302ed0a78db1c20559704f6713e4dc00125f577afa08c1c2a, 0xe3030a33069819799828171f84c48de4ec986471d5d9eaef5d6f149582b62bad6259bd81889e786bc166e62ae32c5ca84adc6d8e029900799d97b1853001a0aede4102f94f2664ee40c45ebd62ec15d4a48fc26246f25a19, 0x966f3125a6b1a55e5e14c15b57e9ecaa8e6d16c83a4ed60fcb0a2d5496003abb1730b4a3b0966de8f662df3d20e995f66b1d61c94c39a2c2e79c001857b3cda2d90749dac7583f230e61400682bb790725901ca76d10cf20]
private def sub_c_0_2 : List Nat := [0xe8494c00018c4387b415dbc8392c61653b6993b26017c75766f32cd3cf33e6e1f88c0bb525cbd4d74e65998faf294d43730528a1f0224b0017e9ecf368b693929e014a60032268d31e63c00682bb7907258c202fd5f779d7, 0x5b294cfc528ec214c000fc237d5cf54f331ab5e14ece7a494d372c10ae51b5ea53001a7c2b857001a7b0fbadd5daf769bf911e4707f154b48b040072dde8f645ef368b768f6df3d20e345f673c51fb253700050dbd36b827, 0x4dc002b4a4b4a60017aea6ada92c002f5035a9a5857018437800682bb790725817eaf7980ce53ba2f5f1d191b69933272191bc46c988fca1b4ab90721e304073d0c2cfb1998286981814f0f621d00c494774d4975d645d69, 0xe61b5d88eb47d009f023c44ccf7f17bf4d94cd082d6b7d4ca99a000de6ba317800de7b5702000e5db61888005fbcb5633d909cfa16d000d0576f20e4beaf79880b05ba9198e7b074dcb5c00738e5bbd36ba6e4dc003b4827, 0x2fd5c0cbd7ec3a967410dec0cae30bfe5f28057a8fc9d8634ac2da4dccd0e7f4db8acd000682bb7907259f7c9456e580c2ef1d5ef326e39f752b9d35668262ebb686fecd0005adb72da1b4000d3fbd84c0980009bb96ef4, 0xa6b2c080b058cccd0005e63fb93ce11741852b4662708eb0b65d98de954d4000533efa0aede532b792b27e41c977980cbd73fa1716bcb066870a45f001de330cc334001a0aede41c9614cfbe4a2b6b5e580c2bcc7f729e4f, 0xc8392c80cd866994c0b8533ef928ad8debcd19982869ae72b667a7062f2f75398de94b34c2d2e1f904a4a063bae0032449492800373d358c8362b9800385b9e5ed35001a0aede53c8205f258533ef928ad8debcc06529b34, 0xce80018bde649a614c280099f1825dc2dbae0019a682bb794f20817c9614cfbe4a2b637af34d820375ce10c295a9c339cafdd03f0ac0638241a6ea4960d69358bcbb92c001d606b0d60032449692c000c6f4ace6003415db, 0xe5bbd1ecbe8e6db6f9e9074cafb358f3ce4b2ff9f6da7c8d3800684e69ce457b687d41d743645d080034fef60a3a18006f60ea1d4006f615e2bc0072dde8f673abe8ecfcf7b33ecd08003798b0cea003abde63fa1716d410, 0x821a274ef33e69b4f9cf3a7bdaf722ed1eec1d6983860a60037a2dfd18fb132f66e4b4c6ba1d0d3a00379ed4d180018bf579337eb96ef47b2fa39b6dbe7a41df66b1e78a3f586c930e50df9689001a09e6499ee72640034e, 0xa929c19a000033a0aede41ca605f258531d4426f6ee9a4606aaee996575246e2702b72b429800d0576f20e4b02f79b298533ef928ad8de66925bbc4b03845d0614adce6331384afdd11847e1580c7086ebb1730b9d34234e, 0xd29a0aede53c9f9064b4ad1df4c31f9ed1b0958ed0d01072e595ee2d3a002568ef03473658530001a0aede531989c230e284e325800053d29a0aede53c9e06720d23ca39423aea4d5b2bbab63dc7ec16d4afaabba6595cad, 0x602841936fda4c9679c000ca72b74d6999d5481936fd00006f2c6e726318b7080003a06ce1135dce4c63201b001a0aede53d3baea568ccda9ab6458f4ad3b600046099e3d36a000d0576f298ef8c38b29901a73b8f75d000, 0xe9d904fe0f49e3b85932c8dd5d4000699e9dd380069ac9d393a70000a6067415dbc8394f27b34213b634cee2e71a92570f4e8b8ff73cbb8c43619a000385d5a5874500194f27e99dc44274a6419e3a6e740ef19994ab4ee1, 0xbdb92b8de41ca7d44fe0f48c0437acf5ac7f263ab3266029ae95f500004c63147ed4fd68004e4abb933ac80099e7e077c71ea2002f6e4ae3790729e99c9db8a388efea15a7726ebca5b87a8000ca792af6e4e8e23bf4cee2, 0xc83ab751e599e31cb52e4c1e9b9692750930caf1d716de46347e76303bbb96b575ea00000e13f8c9d8c006adca796751ea53969ad76cb3ea000029819d0576f29b34c957b7a86adcb31cba88f466800278d69c99d4400750, 0xede000751f7e3794eecf50ec91c4868ef3edda7b5652dcbd400064193194c77ee1eb52c4fe76a0009ad76b26a4dda400647d1d392ae9f63ec0038de41ca7938fc1fc1e91823975ac7fdc09aa198e9d90000ea3efc6f29dd9, 0x42dc5b7918d1f92f5b1e3eee873de63340018f71f0da283203ba000d0576f20e29cb18a30f621e9fd3c007501d594cfbdd9c831c4868efdc47dbb7ee6dc2bb5936eaa4c96770800edf948686e5973737b78008c1c68664b9, 0x8e27e0fe0f4917dd31ff4f433dc3aa7770018e90b47e2363f286d2a9b1dd000653e2da678b000ca7a6b2702ae2c00029819d0576f29dd17aecd0fb8eabb3c6fa86e1c9993bb237dd5ba8e390f4dcb56e30e7ae8dd3d95e3a, 0xea83aaf6f59a4736273f79c7ecac6e33400006bab777ef2003b82bdad3ddc00682bb614d9a14ce2c56f90019c8394eecf1beee43477ee60552c4fe472ee98ffa7a19ee1d53aa000d0576d9a15b0a7c6ca6716e4006720e53, 0xea8003415db66890484b221d548e6c17c033907298dc2e2caf7419fc9606ba4ab44e069a578c2bd71eccf800d0576f299091d594327e94dc5a6e826a433e44a5763d4e0c155a5a95f467c00019d0576f20e530a6cd39015b, 0xc9606baa6996572b6a4a70ea8003415db66890475109a4794f20e4b035d5d9117c5689c29a9a6a93aa3744afea933ec9f61ecaff13734e821c9031dccea8003abde6d0576d2097c3fac142e5d4b86c1c31a6e82073e16cbb, 0xd0576d9a2412f806720e531d442727e50a4667f1f817eada5328c75d49ab65719f001a0aedb344823a884d23ca7940be64f03267faa694ca3a5a3aea4d5b2bbab01d55e4b10847733e003415db66890475109a465f320e53, 0x6ff7071adb3668abc0b99f4825f00ce539b006bab1010d3d50fbaed81826049f7a8c3a67271c2ac7c10d442a126000868ccac6ceaa0561d49de8006f312624c0064102f8fd2097cca793f28694ca31f63aa4cd49487aa000, 0xca7d3e30e4ed339040bf54ca5413bd800d0576f29c7d8c393baa000d0576f20e58c3d8a310e29e9f8fe4c65acb997b30664ccd9a335633c56e23103957aee6b1736dbc788ef763271f721aedb670f6a5ccb98b63711b9634, 0x6699064c2af02f8fccfa412f806729893ef07dd76f7c21a3bc666e6ef558cfe33a35150aa064e4ff2cc49800d0576f20c98c7ecd0be241127de1769f755fd3c0b99f03394e30f7bd33938e1223e092e2751a8ef8003415db, 0xc7d92f2eb9d5f4bf371223c85b9ed4a6eea987b10b051a0c4a5a8d82b008694cb4349df000682bb6cd12097c03390729e3f931d3d5789364ddeb90e99c9dc13754ea0348129589300194c868efac7ba976e4fef4003415db, 0xa5c19431dccf060034a6d4bbbab63af82001a0aede5373a06b1ef8100194d022edb6593e3bf80001a0aedb3455e904be019ca7df1022ed9d593fbe000d0576d9a2af12667cbe019c8394debd63c98bd7824eaa568400d63d, 0xbcd92c808c28cd2f434b05d4e63777c1299fe0f421ea69d4b937063ecb733c22aadddc8eb268400187b109d762537fc2000f06f5ee8e7ae8da1276761d08002f3682bb794debc75e00c5cc2e84a5d73032e84001a098b985, 0x2f890557f80e094ae6c653ef9a644999fc831de78150d087dfc264b20230a40464d4fa10005dde53e1000093033a0aedb3455f1dca83262f8907c0704a573627819fca7df34cf817af74630e7ae8dd81ff32bc832b538782, 0xdb48331016e766536070290005b8b86232dc00310e1e4dc690c5d294a5b383c9ae63fac3c3800dec6b8d7000d0576e22beb4ddcb77a079dafdb1f40551f1e170f6216255e66f98bf0c001552e9af3e1400682bb6c980cb34, 0xf03e1b29cb34e136120e210525358906181d8f6e18f961f19b534af185d2814800740f2030861001a49e420029a0030f682af337c14f87899cb77a3d9e6d16f6d84ee7a41d3282c550fb358f3c51fc97b373ed9200df22ae, 0x1f8c3ee6158b962f4eeb9b6d4e2b64cbab557b072b87162a047c970001cba2f0f9001a0aed8196685f120aaff00f5d9377cec194f4c89333f9078252bf03a10b9829c84aab2ed795bc0a400682bb65f1ff3d7ba31873d746, 0xd0576d9a2412f806729dd17aeabd9377cd33d8195c617fd9eba378005393326e4f88afafc2a6ee5bbd03cf30daf87b10f6c7d009c2a970af262f82a944a988f61adcc080a4000f812667f415db668904be3d76254ad4cd2a, 0x9bf370e645e0012f40e460976341b1800d0576f29b342f8904cf8937af74630e7ae8c8000ce9d4e07b46c2563eedf63f4d16c7aa140800c9993727a162e0734fbbab97a95900000c9adf50b6a831a8f8ed0832e00004999f, 0xa40e818c3d8e04999fd0576d9a2412f806729b2b8bda774a6bada9ab75181cd532f50098d9d917800682bb65f1ebf607fd94d95dd18c39eba32413ef115f5f294ddbd03c8f4ed91797af5e4e07b52b4d18bc002bc98b, 0x347c295e9d0018870f682bb6904be6537af93327d63af3d81ff4457d69bb7a079e61b5fb6027317c154a254c47b0d6e604d3a0001481812667f415db668904be019ca79317ac5edc5180680f495d2e4fba70ebd2ef54684, 0xbb6cd0be461cf5d1814e38d3acec4401d03187849a4103394e2f6e2da9180680f427f56e6e786b389c0409a4976f31376732344fa2297483908a3309f838003b82bdac3e180002903b8d8cfb34033a0aede53d3b17ab1cea, 0x1107c21b4779fa27fafc227d7bd3980a3ed9ad55083aa038621325511000348aa1542003798a31460001481d030f5ee8e8233f76d9a17c8c39eba309348394f4241cc9b93d0b1cd3ee5c1d5cbd4ad070006847af7474119f, 0xd4faa0c6888d29aeb6a6add473b044000126637546a7c430703094d0520600ea81d0576f29b342f8904cfbd7ba31873d74640187b1c6360327df94f5e1a19489f8fc61f202e1dcc9b0894ba3109d89bb56f703ae772b44b8, 0x40b1dc3398dd51a9f10e1ec71180680f4ca44ff7913e95cbd47e3157987de405c3b9875cee2252e88cd8b4dc9d93f430c3613f08a153ebde9cc051f6cd6aa841d501c310992a8880000a40c01d50224ccfe82bb6cd12097c, 0x6c7a9f5418ddf7180440d01e99489fef295c3f0fbc8044a5d27646659695622bfe84427c4400035dbd03cf6c4aa003999ae63efc75873a35c0000ce82bb794d9a17c48267c49bd7ba31873d7460520600ea00c6ca05b1888, 0xd60a3f649437e58516ac1c001a0aedf23554904be6537afa9356a819723d326cae62111674bfeec0c58001eb3fe5ae5a310001a3b239ff3fe002304b9198a04003d7ba3a08cfddb6685f230e7ae8c0a71c0934820600ea81, 0x2f91873d746c718d920e535969558b5e6593072302ca898ffbb005aac47fd74ce9c9eb94003ac0b416800636bccb2796bd9550fa083eb1d6061df9617594de71ce3c5cab28006cebf5cb77a3d9550fa39b6dbe7a41df673c, 0xd080016d1ff621591e93bad9cecd5468c5beea483e18000d3a2f7615b53aeb21ffbf400329c368c117b2cd010011d64d64f42c524fbc7e8bc0007a65262d5907d1ff8ed0d800653c9993ebaae962c003415dbe46aa9ebdd1, 0xebfd96b20fa3ff1dbc38003fa7ab29e84972c4174a708ed2ec6b435969d7c005fad3b7e800071da7cb5ec84e7d1a7400682bb7c8d553d7ba25f230e7ae8c90729de6bf51816d61862d3a67d760d08ffa22dfa0007a8fecae, 0x98b2d93cb02aeac402c2877fd3f2d7030f12003986b4789bd36b827e5b8e31b25a4b78bf61b597dc96c006914b4968005e6d0576d9a2aa12667cbe019ca7d96c54eb6567fd1816bac93b16bb024ad37e952f5f10000feb16, 0x33e5f230e7ae8c0a71c6361269040ce535cb406f35fa4dc954c8787f11e2a2f286973935384fa3fe5ad8805c6050826fbebd74b94006384aa9b8c82aac6c904be653e6096fc4cfac999358b4b3605e28006b53fe7acb5f05, 0x1a0aede53032cd0be24133e24d553d7ba31873d746a03799377878bd8e31b788f170b54328062dcc27d789f100025ce4d4e13ea5d9ff461aa0c6d669d8cefc5800ca63e8ffae98ed93f5d000d0576c44723668aa9ebdd1, 0x8c39eba3029c718d849e41ca7406f364bbf49bbc3c5ef10c098b564aeb3ebb0f585ea0691920d460c42c6a86500caf7a730daf4a9438271b185e4037c22a34ca155c28400137682bb60659a17c482aab5d638f11598d4f88, 0x8c39eba3638c8379b25b024653c06137cd3b114804b0d9c40566c668bc002f326e4aac5e3031049aa1927e49e5bbd3986d7d87ad1fa3ee410f13390c76f800351208410003415db032cd0be241110aab5d2e5e46f5ee899f, 0x9723d326b109fb40400029c6c814a1682bb60659a17c482221556ba5cbc8ccfe539da834f596be0b17b526ade52c407a45e00006414e3640ab97415db6685f120888555aeb91ced3d794cb5f058ee67debd8dec0ff8a15d1, 0xe8c0a71c636ca681433c5e677406f33025011de7e9eb6f949f4ea4d1fe3fc0068bc8f9207fe36c6eeec8011f7d23fc003d7ba3a0aed97c8c39eba333b48394f2664dc9f673b03fe88a9b98b9a93f109540280001a9356a81, 0xc9850b1b641c9647e7ece93e0cad7c8c2971cacd4c454dca00005e64825f329a0d23e7f63e87685b2e5384bba55aa08f8003d7799be527d3a7a926c7d83847c00142d0576c0cb342f8904442aad74b9791bd7ba267e30e7a, 0x33fa0aedb344825f00ce53ba2f5e30e7ae8c221557235cbae8a10ffaf359b2633b501a9356a811e949d880d68ec2200019fd0576d9a17c8c206520888555ae9728ffaf2161ff3d7ba39eba3029c71c8eb333bf0394c49af5, 0xeaf92e9a9c24e0362b9958296a6aaa33baa07a926c7d3d24fa502cb4ab070a1000bcc937abbccd9da7527e4950dcc883ef450fb0f0be045a87a40016b3d7a93568ff6211f47a1420007f07f8ff001964f4cb41fe00014e38, 0xe47aea749eb2d650ac528086cb94a1000e0a3fe3aae5001a0aede53127b9f4c99f668904be641eaf92fac5354e0362aa158534a0000019d0576f91e53111a67273345553a4f5a0d2f89075d093dce0a71c63633f904a15e6, 0x1a194a5c9424e1aa2a4ae500193b73ee28c4343291425000025da709735034c94200024ccfe82bb6cd12097c03394c14888d3393b7394203007771535384362b9c6227e22000682bb794c4464ed320a71b3344825f00caaa, 0xa92a65be1f71b9360ba52b9706a1dd800127a0aede53110cd120b2ba929c34ce410325f0cfae5c97de256f816f8001be699656b96a4eadd47964f6a569d8b9400322500b9756ea3cb3b8b2664f42d584fbc7e1e8df000460, 0x48267c49e53110b9725f786f806a9037c001a0aede41032cd0be24133e24f298885cb92d57f80777df1a791e3515254cbe91b87dd0864f8eeeec004d82e92e1f4800d0576c0cb342f890557f80c8267c49e53110b9725b2b, 0x761161d80004e0a6b91554676a6800682bb6cd00c97c48267c49e53110b95dd81855590725f57bccc89ebd494e07b5be1f71b85d10ca328ec52c8c5738cd3a5137608fd4227d3d27f9d84f4c236f8003415dbc820659a17c, 0xc96eef1b638030aab5d37c657aa38ed622b19317a81a9d2834f5a9aa6b185d811fb142200017c482061556baac416329e4c9d28c106e38eaf7999dd8d761183aff6b976ee8f4f8a86cec000618d3b0d8007577f9d87b2c0d, 0xca13a79191f00194cf6a169d3c7791d4951a0008faaa4825f329cd82e886795c64ae73a574c35e472c933a6700191b29e54cad96146a914ce6993380041a8c11948023e0004999fd0576d9a2412f806720e53110c8972f57, 0xdcc43512a19eb5b894d000ca64c4660ef21a904be2afef4ce9931a8a819414027f5db2cd338004825f320e53c9647c0c2afef4d3d931a8ca1524fbaed532371f491f00194c9a9311983bc86a412f8aa88fa6751b200fbe4f, 0x1a0aede53032cd0be24133e24c4410d1984c48fee64cea695528d5ca7dd06e4fca13a7918190011f9b7b7ddceb940023051aa34006531983bc8681d036a68cc1f7534000988cc21a4d54d4803da85b53d35dc51014d000, 0xd62efde682800191b4682805000396ece7e813946800764cfd33800ca63bc86aaa126ba6b111f001a3da5893000904be6532623bc868cc569b9933a9a110b950b6a7dc518844000554904be65321a7dd06e4fca13a791888, 0x7d009d4385566985dc3888000ecb971b0668003abf2fdbeeb5df6bcc3f851f914774afbb61a66051b2882bea360a69d41b0000aa545b8768b5154d00075a491f43cfd79ad1e26b57be99b61bf4d94231d7bd37fa1b8d8828, 0xca64c47790d198ad00ce417ae222f3757c96480d5464ae719b539983ef2026c21944d1f88fe1ec4206119aafddebb7754b864c478f7d049fa99dfe33b67af4bb0dc57992e4ebbba9bfcb430c4613702d46ad9959a7427730, 0xd34660fbeaa2f84c55a641bcdd5f25920355192336a7d51dc51347e63a47e761e949a6bd4307923e003abe9d8386bc00757bcda0aede53d34904be3d74cecf5e93bab8aa34d7adfd3ba31543b320eea48f800d0576d2097c, 0x973c816c800d0576f299311de434662b4032f5cbe241111a68cc1f723fb99beae5eb47b50b6a7d472f7911aac7c228d5bcc4dc81c90c4583f0604d888000ec8d59ab000ec84508a000eb04508a001a0aeda41ca63bc6610d, 0x198ad18eb3f3ef928aded8c9ed2f7131d001b9c98c626960018ee53dcc4c47790d198ad38dee43f91ca3f6ad42dd681533f00194f731311de434662b4d35aaa486a4d5bb90fe2d9c951cfad216e415098e800ca633086d40, 0xd4eebc0031dd47a0aede53dcc220988ef21a3315a37c8c4d2f5398dc951cda580063ba8f415dbca7b98440ef21a3315a34bdb1dbcfbb4b00194f731311de434662b42b60ab8da163f11f8fe37c001a0aede53dcc2207790d, 0x110c7725920354d2dd85b43228664008800194c7790d198ad0fbe4a2b72b6b9bb0001aa95ec9369600044682bb794c988ef21a3315a0197afb998ef6ed478f933f40b6ed2f4d6aa921a92589fc0b908dd789b63a00203410, 0x2664d04c47fdb7cb4520b879e8d10f446268001c41fc0b91fa0523146e261d80b8776001d60b81700035144b7600034923746e0015a653a487ab8d6a44fe90752d61330bb69332563a003415dbca63bc868cc56806720931, 0xc3d886d4e5ccbd98332666cd19ab19e2b710e6b1062e72adb711deebc76cdcc632732e3ef7dc86bb6c6db5c470edcb1a37f2687df2515b421a50cc64fdfba9564088001707415dbca7b987790d198ad1ebb1d3f8171ddc0a, 0x8dd2c3a3afc63bccf646c3762c7cd77367d0c7812825001bdb5b31e000f218f31d000ec9ac23400004006612c947df62b336cfa0aed8882b7a5b27934000067415dbc8394deb90d1de33044629c7e05f2c628931d3f2d76e, 0x1a09adb67b91711c5b33001769fbdd26cc4d000612268096ed3f76cc0940063e73f90c0800cc7b928fb95b21393f4a650ca3a5b0f62103ae41c6b8f25884310623d31a71afb5e95ba09eb8196e44851a5e1798e04d5dc1, 0xd34efd42ccfc7dde00d4180019e1c0dabe8cdcb3d5b177e002d5db76d4eec003990fce64003d916217acb399000eb02f05e0010360164e730001eceff0b4292ca3880001d084e76bb6db4000541d5769ac000740f202a054, 0xd4917800676b7d7085844b00194e1b6ff0b5a6aaec40001bfc2d41c86c00329998aba9160e000ca396c83ea1749b6dd684fd78fb1d71f3daef65ee28fced76f29e50cf0f5dc43987336fba305ccf52ba69db1d48eed3a5c4, 0x9da8483ba475baf36bedb09efb1d71f37b2f739f28fd92fedf220c767941c44ac732e6280800ca31ffabcac00050c7b114b2d1fc006a175baf36be76bb794f283d775d96f28c1805825a203988961f82f45e830002af521, 0x9efb1d71f37b2f739f28fd92fedf220c766aa33b5dbca7941ebc18bcdd5f4250105825a2055c730170580b1b5785eb7e14d60b556a800d7817058038adf6ac007571ec450a1d5ec28fcaae2d5d61570005e6c28b3eae000, 0xd4a9165685a81b06016096abd12c2f4180019daede53ca196728e4f7afa8f56ea58ea9165685a81aeb8f9bd97b99e1ccdbee8d6dc2e67a5f1486cb5b1b2aeeee24d777ea14d3e3e9820720c00009da8483ba475baf36bedb, 0x5ab062f375797f35c160968815720687e0b82c2d5d5ec2fac0c3987000f65d71f37112b1ccc0d9ae0016abae3e7a85d6ebcdaef65ee107749b6c27bec51fb242773e7f6f91063b31c99daede53c9f941ebe59d5ba8f28c75, 0xd51aae579ed52e00350bad30eefb3b6787af6fba30b0cf4a5ed8bbbb88efd7de3eef0a0d4b8008eb03419ad50019daede53c9f941ebbae3e7a85d6ebc09db5c27edb20eaa1ecbecd62e91ee28fe7db25fdbc57c88336d3b3, 0x8eaa5f36e6e12c4b78544bd93b28268b13c8411335e1750fb1f76d5122d71d28d42507d5f28910019b49692d0019daede53d4b94327e518ea91656bd7d42eb4c382777cf65e82d5eeb4854b8b1b6d6a97bb6ab2b8a59591b, 0x12c003251f795ae39cf5c8712e2edadcb6fed9ef23d7032dd890de3798e10d5dc1b851ba580985f8247984b950e244006a175ad61d736dced76ef698704eef9ecbd03e7b7fb9f2fd68f3f29e4fca0f5f5e61fcb3a8f28ad5, 0x17aafdb7952e0004b375bc6e11c2e0fbc9838bc370b623521912e799b4c826a02080039a64a3ef2b60fc6e1206af6952320641000059d3db1b0feb275bb1c458907ec1475c3f11200033a8a481a350003d7b6edd5c25e3, 0xb88e2dc5096208eef9a432183a8097422799b4cd5bb1a47b4881825001bd8608c1000e80608c1000a5ed4dbd0b1034588b2c1eeec006f31642c8000966ff791bb3706c57baf1b647097e54be0f6b99d606a97001bcc52b5c, 0x74a41000109bb4fddb35df12284c85bccda6c7cd73d142aee09790cc939179d103000ec99489100184b251f7c7b8f80601004b901cf64326856c84e4fd2994328e96c3d8840eb9271ae3896210c478834c69c95accc48b5d, 0x7ee84c8212fe7809d0a84e766e940064a3eeca72995b21394327b5d021a5b0f62171ae380064a3ee483a4b5d001769fbddf6ccca40064a3ef84812920e9267c8490bbb4fdd09b66bbe40c8212fe7809d0a84e766094006a2, 0x77e40daee3dc7ddfa919217986ae5815b374572ed3f7d6284c97bb877e00012cd8c947ddd2b5dc7b8fbbf52377e485df8003eee9725523798eff996b47886ae5815bbb4fdd09f0b77e0039e02742a139d9bbf00042485dda, 0x665c4328e94d2c0670f62103af75a692c421a634e4ad5eba99c71ec77f543524799d846d99000d46cea5cd544feefc00513a2cce9c7000c947dc12cd871ceff415db2b6425aee3e66548e58121356f301280004b363251f7, 0xcc8d53dd3efa0aede53c9456f27909ca1a534b76ec3d885a6d1329a7b1dfd407b9a9352bbf001928fbcada8006941cb07b8000fbe4ad2993f282454eda6fbc6a4eadc51df8003efa0aede53c9456f27909ca18f80a810, 0x896001991aa7bba0aed9092b790729825c947dc453bfbcdd5c0ba67e210615a01a5eb0ca586a6d50970f8d228f6361df800c8da352e25c0000697acd68640038864a3ee9c13b77897b3600d6a8b27489828fcb8704831c18, 0x77e003abf6569c9ba5f800033a0aede41c966abab8ea2132c290cae4cfd96ea26e9821a4df4227b261e2d987001c43251f7034bd6194b0d4daa12e1f1a451ec6c46e000cc8d53ddd0576cade53c947df73c325689c13b535, 0xeadde1df800665db8fbe4ad0576cade94213944d53ddca793f2812c421a634e4ada8006941cb0830001dfdd46646a9ee9f7d0576f29e4a2b793c84e50c82096f375702f12e372b448a9dbbc06960b060c3ccf97fd84c2c75, 0xc9456f279097ae09728e94506f734cf0095b2e75181ca431b82e74fb52f70003bf33ecc941e82bb794d3b25c21256f251f75695000d24cac0f7000332d0576c8495bc8394c12e4a3eef74d53bfedd0624c44b8dcf72c9a76, 0x8f646dd280002e03b2080e00194ed433200067c81ba520600012e4a3efa0aede53c8256c84b3277e67f74a5c4ecf700bf10830ad17aea640d1ec8d99f001c43251f7d32cae56cee5eba9a0c000d0576f29b3277e67d3b1f7, 0x48a9c13b55def1361df80d5bcf7225c7b184b60d35621266980000d01e0399964a3efa9b81c4b001928fb91b1f9489ee000664915df818d2a8355547677e0009621055fa5ddf800c947dc0d7783e29738846e5ea6ab53206, 0xb500032329152200012e419304b1082af8f96580064a3ef48256e998dc000fbe4aca193f4a65148a9da3af78d49ab7ab4ae77e00012e4a3eecc8073a534da659832b95a9c13b54934c00012b3201ce94fbe4aca1c4327d20, 0x34e97bc25c50765aa076ed475825ccae499a680a475602b219d5be498003b7770ead5a2df00034d928fbbbf8dc06bbc2833e297012ba5d29a65984b9ac1ab751d96028044e5a91b513152c8dd8f87becb00031468cb5ceb, 0xb96000fbe4aeddba59d6a3e21a5328dc295ca0fbc3225bddc92b6a65ad5278171dacd7080033aedd928fbf56603de2b425cb840006c3dc7b800329809b820032980ab2c0032980b016000fbe4a34da5328825c9f941dfc6e, 0x269a804ac5d41dc2388895001bcc4a895000e804a895000097251f734d9474a24c01765ae0f107b970bb94d83e3de012800c947dd2b18dd4cb756b6eee0570ae5d44e3ad3eb35c2001928fba83d49de25ef56355592a4f1d, 0x3ee09406010c9f9404a81603ba584a800206094081f7c9403327e9402bc43286517b9c4f56ea412a04c96210d31a725c895001928fb90304a0400664fd2805788650ca2f7389ea4d5b2bb1f63d33ed9f4b712bb5742abb91, 0x33e00359320d3db5c81800d229084a800c947dc4ab29ca656c84e4fca009408696c3d885c682500067c4a903d625735e9bae729b84a800e5c570ae000d62e90ae95c000254addda7ee84ccf92e25ef31dc15c20600081e4a, 0x90522329ba400396bd9b84fa132dcb001a7554320edb708003297efcc39969d551ac15c320001a7594bf7bb49b4cfa42de89300069de66ec4d33e2e6cfc131a42001ccf7cbdf34c001376824862555bec3c93ccc81e04, 0xad0d3f19800b828c19971b01986100ea73db2d40e659d5ba8f19528e31c756c4ebc6600353a0196f8c8001f11c09723a61800194f2ae12001769fbb66b609e6fedfe6f17ec00241bc37e80024c4ab72f9a7397bcfaae95e1, 0x931a5328e50c9fa674d5408eb95b32000675a8f251f7d48b22575be603958001f7c9456f4a651ca79432782502bc41ee713d5b182316e7ca8002ed3f742684c002013da03005b32c318cc7a1fceacc0639632ee0b20d552a, 0xc949da9ae548389172864f420abf7547723d990003306575272a0002b790729e4a3ef951aebbf8dc069d2f78930970f8a834219925cea3a4350180b30ac0abeb447c23cefc00654c9456cfbe5377f1b80d778507905aeba5, 0x9763d06c462cd0001df9f72b792b29e4f55483791ce9ccc000ade53c947dd22e9a95b990001f72b792b29e4fca0efc0800e6bae96372454ec9c29ae548399900c2aa41b3a63b11877e001df8106ba56f2980e74a7de37270, 0xd288f8e69da86420f541cd00194c0d8efc83260fb95bc9593c12e660300774a6e2d37a92570f48c1b9ce1432ccc000ade5304b928fbe64ccd9a06601b95a06c006419307dcade4aca793c12e66031a537169bda9a9373cae, 0xc9594f2781b1debd75366648ba68e6a0de4676bab8100348fb34758a27540f501b00145aaa1f0cd0003251f7e18a469923e00056f881f7c9594f27825d288f8ed513ca47680015b3ef92b20c98ca6bd7530efe200940c01d, 0xccd45b341f040b49b350ef021c47330002b794f251f752237b35000652eff91a0dc832631c1f72b792b29e4fa0d9b593e827af747855b1cf5d18ed758a267a8fed50c23c3333000cdb6fedeb873b400320c98c6cefcfb95b, 0x3fb49e976ee3b400106bbfe467dcade4aca793d22ce94a39064c2701998da8b1f040b4a7350facdc0413b2dea659b8001f72b792b29e4fd29c3e89e52cdc0017aeeeb3f9a80032977fc8d0681bc832631b1f72b792b29e4f, 0x3b998fbe4a2b7a5329e4fd5ba8f716a5cc8734e68003ee56f25653c9e095228cc4e09db715351bdb53330006539064c63877e7dcade4aca793e8366d41bc8f332454e13a528e6e64fa09ebdd1e156c73d7463b5d62899ea, 0xc9594f27a0de4745b3c00065256f20e5304b928fbc980367680c01dccc7373c0d84ada72574b91e9b9e311da00034352490d38000ade53c959e34b283cf00025ccbbdcfa580015bca6097251f7a614d73c000c832600d818, 0x77ec99081f7c9594f278d84adae80d6c555f3ab8bf713e25d2586ba00056f29e4a3eebd40d0deae09736280053236329a7077ec98ad825c947de56d26dce70b814d68c84075d0006539072ee42c3d885c6eb6000efcfb95b, 0x3ee56f25653c9eefd936c7d8b99275259d75b57815264ed2c2959aadb0003251f7a655c12e6d5001ae8adf1077ec99081f7c9594f27aaf9d5aab8be6457abd40d4afa65aa0f8ec68f85436380057bdc677120d8c000adf10, 0xdb04066c664d7456f883bf64d94c7e7028f630b7ef0860b33d29f0bdfa002f34d877e56c12e4a3eec1434c0182547fc1f0b0018870f32977e769932103ee56f25653c9f9b4128f88ccc8d07516e1000329f23cd5bf400210, 0x4b928fbed820399b739c295f1907e66600076b5b329db04066c6c7d8bae8adf10420efd93678c947dccc666bcdd5f7ecafd51c3d82f0835430a77666001928fbccfa5d5b4c2f0f000ca4ed6b6d8fb14fbe4a33199babde6]
private def sub_c_0_3 : List Nat := [0xc4399b2d38d01d9732f660d75a6b320efdfbd3c2c51f7fc76800461cc5bf4001f7c9456f4a3bf64c84329e4f9d4abd64738d363bc66198d7400194bbf3b4c99081f72b792b29e4fccdaa96eceaccc001949dad6dae8ade53, 0x21a56f20825053bf73065ecf19632e65a05200194e5357a769986642b7c4195eaa5ea81b3c00065394d5e9da66199122e9921aefcad8250b0ffa8ff4f053060f88290000575b666000ca5df95bc8394c129da420c9b3c61e, 0x3efce2304cf85bce000757bccca5df95bcdb928fbcae0b8c16100f8a3fce000329ca676b4c90d2b6094fbefbda9c68004ee9e0b778a000c947de6c174961c440015bca7928fb81a5eba9ab3a5c1852c38400065394ced699, 0xc9593cfe85ce8f14baf86ad02c1d37317ecbaa7a3800c4ba074080017a122e206a001bcc2404800187f4f06a090fa09204800027050dc6ebe0034f8a11420034f89c138002f31fd30b0b63af47000ca7299dad32434ad825, 0xad34b122f890011d676761f10000f51858eb3b3b0f7c000ca4ad825ca676886e998c3175dff21a3effbb06fe3ef92b27f47a5c7a8c2ea98ebd87a3800bcc1a736b292b6097299da21ba6630c5d77fc868fbfeec1bfa8b9f7, 0x8a5a0432f470007dd9495bc9594f279da21b99814f106560974cc618baeff90d1f7fdd837f330e112b53827697a6378d4b0e71df2f3641dfb9832f642c4283b0f32364c843c41fd69c92d2aaaf5593b7c4000497e2525800, 0x2021a7b0466d0ba0fa3800d05a0f41800653907330252b794ced10dd33bf73065ec858870f4618baeff90d1f7fdd833defec947dd9832be112b53b270e200a7278c29612f61118d0d3c6af367dd01ce3a3f7cf10c5c1b86b, 0x4a84333029e8e03b14658d2996b2e65ecc1bf7a7d1f7fc163b009995be0b6a6794e29db4c01c8bb1589fcb08cc1a4148003b4ca729e66660efd93210d32434ad825c947df8832be112b53b711e2806461747a3f2c2113fe, 0x18e18bacb594b28004faaea7f7a3800652efced653661a67251f72b790414c98657c2256a7603347f88a7004b9986167395f0847e0632b1a6000025c947de584222021a633666000ca7299dad32435df9f72b792b27e41, 0x3b40959495bca7a6486bbf661928fbe4105326195f0895a9d80cd1f7fdd834c45ddfd45f1b211c70c9f88a70cf1c43278c2ce73ba7836395f75e10de603010106eee3b0b5a3b14be8ec5cc1acb592b2a6feceebe40209840, 0xca4b5ab2cec402400001da65394f20829930cacadf10c6da6486bbf3ef92b27e6d04acc33c70895a9c13b019e2347dff760d3117508efea2e102584bd84463739f1abcc0639c20d5bcb63be4fde8e0dd65452ebe1000066d, 0xd0c829ea90000009b9cebd08000012e4a3eeca729e412b676886e990532638832b080040802f5d4dbee300d01e92b8148006520a42001d41a7df2515b021a50ed653c8326195e9921b93c12e64da8403569000011d67d0f4, 0x21a446d8108000ec81102200191347822044003508707503a1e23add78421ea1246b2fa1eca665d03a0001dae5bbd083b5959200399bb1db2fc0ed0002b684c149002b860dec95c00041e2d983001a779a739080fab693a3, 0xceaa1e11bd4001d5ce9387c2eba0001f7bb4fddb356cd04d9c12c8d595577257096e9726e43dc65f2552b522596cc80780de06b2c00651917a9356f709635d3ab2cb00176b41367269741ba2ca001bcc3d87b000fdeed366, 0x24acdccbc8f596000fbd5dd629baed6826cefddb321304b92b96ef4209cc083b590a03a1e20c779d8bf614d904498ab66c97ca4203dc8d4f8b2ee236cb74f5328e78916b2c005d0ee125ec4920cf0002ed6826cf79addae8, 0x4a0400735d7b8d2f9c000bb5a09b3dc9d54caec3f1a001ac537733763b679b3f0df3bddef8e5d68f1e969b6413a60006b14dd76b413677eed98129f7abab2f99f34763b679b3f0ad4fa37cf35deef7de58e521dad1f3bc7, 0xb61a09b3825b957215ceaa7b92424ae780c8789538c424476daeb4b24400322647026058eb30e3b6c526f9db001cb891122000ed9d44294ac360f6a9e9f10221d1e6244e7fa4e3e244003798c418800346d72ad8ae55c800, 0x17c79a48a8a3a42ca139e6001a9356c273c42037f5446d4caf149e6001bcc40080000ec8f11e2001a85d69241620e83f5853c4003798be17c000fbe4aca3ac483a13e5bbd0283c42083a063cd9d93b09e745bd6b769fbb66, 0xd31cb77a104e6041fa10501d0f1063bce9b208b64be5e35ce0911e653e7785f5aa51474859427244002ed3f76cd6c0fbe4a48b48396eb120fc6b7a2132083a1e705078831ed76826cf17412e51244798f30009b3b254f9de, 0x7eed9a2e8253cd72ae45bad54f71c1c90cf079800245a401ef28e50d84cbd4f9de17d489019e653c7477defee50798006f480417658d6fd48a780028a3a42ca139e6000b2f58a6ebb5a09b3bf76cc84f251f7b616b922d20, 0xc187980028a3a42ca11a8a00176b413677eed9adb491e139e101800d42eb6d85af14a294004d9e5b76b413677eed9812e4a3ee9179c520ca3c68f35aa923c273c1e6001cb4fbe4a48b4838d738ca336764bcf8b776b41367, 0x597ac5375dad04d9dfbb668ba84c12e4a3efcb77a104e6041fa13590a03a22dbc418ef3b17ec29b2089316c97ca7980600bb2cccb095c114b6bf28e574f990a9065e22398331679cf480d455ba53dd9d97b6c3a361f3e2bb, 0xca2a7f7f033e510515cc6862fa8e48584237cab149220001f42e45e572001d007d0fa002905dad04d9d4452c53d8fae838153e001982bdead5814f00049092922dff4940037b094128002ed3f7128250003a012825000122, 0x24b23d9bb358d0ae60a05bec0d894f800d3e16c2d80035c41fa11e6001ac5375dad04d9e2ea1304b928fbacb24479b99f34128ec4d731fdb3cd9f83e8df3ceb7bbdf7ec3975a3e778e6d904be34954819bb35b5f6ab28738, 0x53fcb77a10420e60c7405079cf10cbe2f18f36646e780b2bed5dacb8d155d98770ac0a7c006f3b56b2c0040d8059655d800ca322f569e64dd769fbb66d05ccf9a094762c7f6cecd34dbe79d3e8d69bddfb735e4bb2de5997, 0xca29baed6826cefddb321304bc97986cbe67cd04a3b163fb660ac1461cfc1f46f9e75cd492bf6796ae59a9978d17832cb17d46839ad492921612421d522f4698a000deb14587000c983bf28eb159376b413677eed9a45ead, 0x8041ec02000bb5a09b3daa24593077eb17eed99099f7067ca18a6b4788ea1d8bc7e5bbd0823591d18bc63bce76f365f2ec95156badd32fabebd40ab3057b61a04000763a876bbadd78f1c00183e67b64d33f0750000fbe4a, 0x84f58ac92450200200400176a2ee79d04d8b7f64c1de7df256514dcd9d09825008253669a60b7ad20a3140fdaa94f015008001d907e0fc0001d07eabc1f8005aae5bbd0821073c4140743c418fb0a6cbf3d92b1ce8804, 0x48a010020003ef92b28eb13cc84d64922bb4fddb345d008c504a3b1db3b34d33e8d68cdb65e7966ec382d83500a010006f606a0d4003b266ccd80064c1df76b413678bbcb483983e341657babb3c5bfb9436aabf8a595b14, 0x57616048033b55bf9b11d170eb1e3420f6bc6d2040b8be37d1ad2c7001cba1c4080019e73da0fcfa83c000efbb5a09b3bf76cd174f12cbdfdca14fc6862fa8e48d5e0bac5000557c58af40d57053e0009121304b928fba9f, 0xc1144e421190fc0020bb42456e1a8a417001a4915a2b000fdeed468bc0755ad5e482e0018a492074c50006f582ec500064c1df76b4126e375ac4f32c9de0d9e2ebf7e5bbd0821073063a0283ce78865f178c77e736764b14, 0xe67cd5e5f3463fce9fb7363ef92b28dda8ba0943f6fe067ca15dab98d17832cb17d4683a48584a272108b87e001be77b92534dad3929971287df25651bb4fddb321304ac520b8355761f9fe2b93f9502345e05107550735a, 0xfc000fbe4aca1946421181adc078338e4084640001aee1dbab011700056eed6824ddbc0149ba00848b260ef3ef92b28eb13cc84d64c5d04ab1dd8ed934cfa35a6cb0fd9e54ff280fc000d36b47629b909ef9e4a6d904be3, 0x23d4a60b80048ba5f8217397105c000d63d72118a0004ec06b251f74e0bd6992c700056eed6824ddbc0149ba00848b260ef3ef92b28b677eed9a2e8250fd22f5254022f8f71f01502755dc8816269741072c867446675223, 0x4a3bc0207e48b22f52417aae46402000c9976b413677eed9a2ee4a3ef8f71f015026e440b134ba09c17aa0e2334b8fe1190003bc129f7c9594522c8bc9806bb81174ed5822f1aa3f8b1c0a011590c0449b14dc7c120b9ff, 0x19234846c8740037b69f1682d00067ccfcbfa1c000c0d9fd7f000d24f20fc9f900176a2e80c01765ae0e12caf90b2f660cc59e741367b5f7ef983e37629eb9b119000f217f07e0007df2515bbb5a09376f0ca20a4dd122, 0x7d1ad37bbf6553cd59b725d96f2c929978a27ab5269c5072492b18d8d917a8a7563807569946d5ed14400648d211b6368007d1db9a2523addd5a36000d05bc3289baa8113b51bfc5733121c0b46bc6d2f24c76b435a1d451, 0xc5e31ccba629b2edf64a037caa2add7676d97124ab745f6636ba25c185dc291c6fedcafa45d8222201000648d211be37800bb51773cb78cf4160fce824ddbc3289bad62b25b3bf76cdccf9a094762c7f6c9a6df3ceb61f36, 0xde8413981073063a0283ce78831e6cec991af504828a00056d09829bb5a09371bad62b27781226cefddb3025c947df2880401802ecb612b836c2d7b5d7b995f2165ecc19882c3770fc46628f2d209cc0839831d0141e73c4, 0xbb5a09b3a13052097251f74ddbc0dd6b1244b2402757664040075bbe700697aac7515ccdd8ed934dbe79b3e8d68afb929b6413b0e28d40660caecc004001d5ceca888a2001d934357c001990efbb4fddb35bcd63a09b3f2d, 0x3f8bed77d216e645f21aa768148c280002b776a2eefe053a08ae26e375ac483a132083a37a72d0a0f1063cd9d93cc1b3e4abcc040075bb50e83d639d170f139af1b412502145000ca7769fbe826ccd9ed85af3904880015b, 0x54b901450002b80101495bbb5a09371bad6279909ac9de0d9dfbb668ba097251f7e5bbd08273020e60c7405079cf13178c732f365dbbf3d92f949169ad3393b2848daba71ce4090dfd9e6d71e25159477148b731a933c2d4, 0xa069b5a725763ccf6cbe8e6af2ccbef9defb2c929f7de192b2848fd33577271b6412f8f9b0e5ca322f521b982e45ea01b9001ad3929cabb5a09b3bf7c7ce440b134ba0a29cfb5a59071af7f04372d96671b90018fb1eaa3, 0xd7aa9c0026e35c605528002b684cae029bb5a09371bad62b24281a6d68ec77cf2536c825f1ed97d1cd8026f06cf928fbe9ad33574dcf5702003addc5157cb1ea01b90005700269a04a56eed3f76cc84c14e824dc6eb58ac9, 0x128ec58fed934dbe5e8be8d69bdf9af25d96f2cdb12532e824dc80c016ccad85af233944cf1ca2c7482ffaa76f17f82c67a425a9141c92b051b00200005392aa044e674ff21c35ebdcd9509518424000e46c954ba779c826, 0x6e2da6e4211001923484705f60023118d8f3dcbb8120e94b1c001f1e2284800025c947dc77af58c1b9e57c621b06e40064a3ee3407a4ae0a0000ada132b80a6ed6824dc6eb58ac9de0d9dfbb668ba097251f700814399f34, 0x8bad9b2f5b0cc198b31e79ccb9e9092c71b03f1ee14995f47e1abff423dc16c6a98f0ff10767c874d00000250a1a08fbe4ad29c41092c77b947dff8fc1b12bf77ea62a046d03120355dbb54ea45912ba3e05c4230e97de67, 0xd3470b4dcb0d492b9b9b40000dcf20eba930dcc000153ef92acb64fd29a6fb8014022b232b301523c11b9ee3ad07fcb59a896cdcc00093660a0d3b291aa0dcc000503ef92b4a025e206e40665301784ae0dda7ef95f21682, 0xd4a0690901c8eb2c122abd82f905dfc6c8e1bf649000b2c3bfa7858a3effa3800002b9624c65acc19732f46c000054706a3d5b65b5281402272d48da898a9646e9ef8f905c001f7c95a50128506816580ae4f1de06a30699, 0x41cc8e89d6e000d0388495c947dd2b6a65ea3f0064f8a34001a01f7c95a524971092b3392b6a61f93e17a80c92400012e4a0392f4704649f000356efb8f246e67000d506377dc95000d0351ead3ef92b4a025b2c057278ef, 0xd038851adf609649495237d8c0632bd5a340fbe4a1e892f4a6a3d4a3bf27e3ec7b94414e1ec435b82c3fea3e1ccac752ea7881c838a72b9004b39ec86fd4006760560b43a0737ea1cc003a00e61cc00621c3c09630f21, 0x1c040658492001928fba45d352b5fa80004b928fbe94681ab751c92ca2fd6cb0151dfa940d2120391c2586fd4b89da36417c82d00004921a0d0351ead3ef92b4a025e212568d6fb237d8c062f5657aa5383f5e3bc32a83f5, 0xa0094fbd848c5b9f6a585b0e000660efeb47df254adb0a00012e4a3ee4c46c0fcda92bf73d8400003acb69a3ef92b27e99dc41400ae9bd492bbab7456e6dcc0000e020cc812e4a3efb9ce14928c83607e4afa34003251f7, 0xbb27a8fe4b1cffb08001fc3d593077c71cb405512abdcb99fc004e78e84832e0001df93238af5c75aaa5aea7d5139b2d0003ef92802340c9f9434a6518dcfd63ad98d5bb532b0003ef92a8d694c9fa64666e26e761ecc000, 0xe98af7b976e029d7fc4000ca643720f5626bdbbb8474ebe8664c1f6262d2fb9000674c06935684b3d7c004e48e2437a1000cadd3b8aec2e37c04fc0151e9d6b88f1a00118356e598e5c440071b4327e32e0f4ee11cb80800, 0x8c25f23a4e5ee1e2c00682bb794e8272164da6b52eea591e2c00682bb79040b819c7fdb8d5653661d3e4c0883ef928ade9496193fab01ab27c859369ad4bba96478a00195b8d742e9dc57615d91e9c463954221a3bfad015, 0x21357bc6800ca71f09611e8e93a8be241d352e7c68004468972c9eaca7dc16447c25847a3a4ea2f890522e9a973e3000682bb794fc59eacb27f112a23f0c7e292245ac2b237547c23de2c00682bb794fc5e4dc9c8655a721, 0xe9e481981aaedde2bc5e4c035e3282109e41c863ee9ad4b77638ac84831df827802e72e00b800ca67ab2c9fc44a88fc678d48be3957e979d447bc6000ca7e355ef8e482abea04ea64de3400471b04427c7000f1aabe3a0ea, 0xec88e11c001c923240b34e1593778b000eb02b056000ec8d39a7000f21792f20000578ae41930bb564780ad06a3c5000c31c6f29dd94d7c1e59be91df9731fabdf0000120ded8e38fc00088033a0aede41ca78fc0bc98, 0xd3a10369e826cfe3fc878ef2251a0b78f001a7c59f91000eb0598b3000b682f1fc815e4000734e73b49c3b0af1de3c005d9e69ce5f51f89623be38c090b016bc6aeff1c0034f834f1a0037a3b3d9ddb16fe8c55041dd4f8c, 0xbb5a0b69b29e73af49771be2bcd1f569d080251b3c5de9d767c7efef247f07a40a8e41701df936f1e509d415f2a0034f8a6f28002ed45ddfda0994de3bd0d7b3d438f260034f83b076000fc4b11de16a04f92001c6f9cebd, 0x1e976658e5a02a4fe3a174c3005f295046618a314ce5edfe2aed3f7652bc936bc47bf0b8f7202ebd2d4d3a6e5e7e55ec983dbbac4d89b10017682a45dcadd3b8aec29cb4239272af16471e61a7dfd0b81d78c35de5617000, 0x4e14c00018dd51a9e984d13ef4c00011b1b1d7bc40005eb9331d471a50d2c8df1a00195ba7715d85c6eecf1ae85e22588efcb51f40ae52e98af6821b1f146c40042e02acc37678a001aa995efa85c0032b715e37d3b6147d, 0x96ae777169af2c0006811b1b1bcbc5800d0576c0c88802f4c31f63dca6bd7260ea2137b728ea6a092c351a67e80c16574d2d49a9f54479a44363c4000ca6bd726120355dba82109e411f4680f4e34906b9f888c9aa29875e, 0xc7d9300cea82b0dba5ce9a89387b10b4d043541b7000555c8d884e98920000bea80338f845682bb6906112563db94d382f5c98f5f56ee2d4be0795c45892957aeac06dd1954c9cb970db800682bb794c0baf5c994a3544b7, 0x33a0aed9edc7520120c4595db8854e1ec42d3519d13152003415db0322200bd30c7d8f729af5c99e223e8d01e994a8278bf2c9c0f6e3a4ac905b74d1df7a6b73c492b187b10b4d043541b7000d0576d20817ca78f7cb270, 0x8f32bb520a9001a0aed81911005e9863e7aedb8d5a6e5f8169e6121ca6bd7265d18fb024680f4ca5e2e820a9a51aa25a958d5bb8b52eaae439eba34659e736c54800d0576d20c45a65194000888fb94a820f41a18fb1e817, 0xd51d779212c36f01a3585c1515b6026a40b58453752f532a43a40a9000e80540a8001910db9b7001c58d2b6e001a0aed81911005e9863eca6bd7263d76dc6ad3705a5f82a475109bdba9a82651a65a8d33c0d3da363a005c, 0x3f9964f56535eb93075109bdb9472dd21a5cdbbb7270c3d8840ee3e69ace911a99a2d550f6290001a0aede5302ebd726088033745ebd30c7c2a79017ce2c5301550448baab292678fbd03a35b71d57b5b767adf58780e91b, 0xd51203af0fc9a2003415dbca605d7ae4c110064549eacb27f14846596bb9f53ea831bd7b9017c9cc2a4001fccb27a80b819d0576f29a703da3631d17c482df572e9adcea03294492b187b10821aa0d371f1203555ce32800, 0x97787b10caea6ba9f5418d8c3d7b3d0fce8d1efa6a33a26205a64db4dc956981a40750821a0c31461e79828dd6aa516fa52a00d30000814dc954d203a84d4c0004450cb02e6d800ca67ab2c9fc44be1a3a17c4832eeb9ea7, 0xbb6d3075109a0964cfe34c0000671f1aa240f7454817d0576f29b4c4e07b46c63a8cb1f8be2411a03d2add736980000ce3eedc6a8905d4b8af7454817111a0aede53ba2f5e68d048fbc80680f4f0d49122dcdac3b8a24a41, 0x111745eb9204332008d8fca11e2f90721e239e920f46400800000197ba2a40b888d0576f29dd17af8f89076e69993727216432ad24011b1f9e2e68d08e41c8788e7a483d190034c0007a8fe5249a20000ce3eedcf7454e82, 0x7ba2a7415dbca79355a64e111c83908da2e1c6f88d241e85c0003d7ba2223415dbca793b90e7ae8dc800cbdd1539355a01742cd3045241c9e5c1d5a5697a6ade626e24311606170000065ee8a9d0576f29e4d56805d0b64e, 0x32f7454e82bb794f26ab402e85b2734c110f5cb8652d4699e3f460e816dc8d8d8e405f27371b4006342e40284e26cb80003f12c638a454000000cbdd153a0aede53c9aad00ba164018f4b85082371f8680f4a485c000019, 0x15205c44682bb794e58a454e00aa678eadc3ca520e52977a9f5475ea883f224e1ec42d36ce30fb876d51348027e075932afdd5400006533d43435247d8eaad122bab000065ee8a9d0576f29e4dc9c5c0f56593f92c4b8000, 0x9629141563f99e3ab70f29ca556e24e1ec42d36ce51329b96c00504a81936ad800ca7a6b8b6e7dc58fe574bb1d49c23ed24ca540000170032f740b888d0576f29e59a01a6b8b6e7c7fa525d8ea8cb194006592e0d300cbdd, 0x111a0aede531525c1d5b4c3f83d23e909bdaad2822454e1dbb51e9b05444a5deeb25207454800d17910949d68ce4a40068ed1b910af18037a448890002e0d300cbdd15205c44682bb794e32d00cb7a8f7152448ad3000653, 0x7724e4fcd5d5e45c1bc377664ca4f50d0d49c6d3fce51d84bd9d6cd7c26f5dc526e5bbd3981839b20a1f7b014ccff6bb62f68d278eb000e5c0a014000d44e84de800d24874c0000d25a44f4170000ec8ce15e000065ee817, 0x14b3675a1054cd139ed3fdc5e78893c386bd78da349ea6eb22df30143a00364f34763b65d3be81ca39892be73d0001375dad04d9fa75af8ba03005d96b8384b2be42cbd9833167938fb25fbb66b60568af1e6303390b0180, 0xcbd983316792bc604e3ce4d925c0fc96030056aaebb90a8bc89c9d63d1bd39854bd87ad1e226f43b500b0000016cc99d652bb5a09b3daf8ba032cb5c1c2595f2165ecc198b3cb787eed9ad8377cf479994f2dde9cc083983, 0xd04d9db3698a58cded79d602a0394f34c000252ed6826cefddb345d0741737f76066cc3ad7b3521b1a187000664038eb21d000caea21ed4ad398eb000d62799375dad04d9dfbb668baca7a700c01765b095c1b616bf2be42, 0xd04d9dfbb666642978ac23962175a60002c1ac4f35dad04d9dfbb66653cd04a3b163fb376c9da750fa39d6b4d269b5fb6cba808778acb13f83d272b0e8143b34c34c66f5a987000bb4fdf58bb17509b6a06b4d97a4f6cbe8, 0xd6260c83f30de9cb7781e62fa581b395a9b241472bec18eb7df728dd869bea05456987588680e742e8400682de11778acb13f83d02eb980f1d82346fe41e6d261467530359d0800c3d8754c294c46a60003a00f01e0005da, 0x9627f2728f4bb5175a605da8508c19efe7038fb767704324823a34c001bd3652df7d813764f2dbb5a09b3bf76cd576b607b223235ea71596308c7a05d406f50005da7eed9ade3d47a80037984d09a00194ddad049b8dd54b, 0xd94999f72085e4411e712f7a880d01800406cc80800e57baab1691b1f957d01800de9b296fbec09a1bf96ddad04d9dfbb66e2b2c4fe0f49cb9e1a65b6b5480ed85424311fa8411d23772901800bb5a09b3daa40680c00715, 0x6cefddb345d653bd398107a96466eca45c9a32a7221d3adc5714e28b957245ea9ca89ca8d3efe84e7890e8004dd76b41329375ac4f317dde0c3b98203d68f1101800bb5a09376f06526eb589e62fa581fbef4e6041cc1ba1, 0x7966d8cba097c6465255d9c9a3b27256cad4cdd250004dd76b41329375ac4f317dde0d9dfbb6640687799bb1d9bb64ed3a87d1be75a693e6bc9765bcb36c65d04be323292aece4d1d9392b656a66e80c006b13cc9baed682, 0x4e0e871ee3e26974152381a93bf998c650009c13b654742002ed6826cefddb32ca6609daa6f09b939513834c000ec98730e000680d0ea3c2ac38001e64dd76b413677eed9994f33763b376c9da750fa37ceb4d27cd792ecb, 0xaae4d329468700d30005dad04d9dfbb668bb8a40ae28b957245eb304eca72a4f2a34fbfa139e28ca0006672dbb5a09b3bf76cc9e5a65aa8cb8a40a80ec5172ae48bd6609db2929ca931a0d387d84ed30005dad04d9e2eb2b, 0xc8597b30662cf39e9bbf606f108dfe05c870d78da5ee984d946b5ef874d6a800002c1ac4f326ebb4fddb368265292b7a73020e60ea5919d69765228ccc9af106512f25d390823ef7dcc39336c351aaa5a65ae8cae871e810, 0x9349647d579c5a00007014e2acea589fc6033c6df2c8c5a00195e154b9950f6a569cd8540032b66139ec31f14ad9530a800bb5a09376f06526eb589e62fa80da61606cefddb345d01802ecb332c25706d85afe2b94b2bcb1, 0xcb6caf8ae528d0858fc05c9cd08d2b7603e5bf933e2d000436ed6826cefddb345dc7b8f8085572697438ae528d12c42e3803f9c02d76fe594e06d565b0004359861501c05008e2de2b9499d2193f139fab3014b9dc16c52b, 0x688d06a3c2d858006b1652fdeed0ca4db52dd43b1cb600316e7802b96f5532b42d39b16800c5a4355eb30c2b39c0701402286512a32e2b9499d3149092c6611181f4c077e5294b39e0005da8ba43716e3dc7c05408557, 0xd62798be960c3d88406b5e369c5711cc2528a568000052bcc14a800bb5a09376f06526eb589e62fa80da61607ef40316a6dcb6f11d43b178fbd39854b4dfb0df72085e431de74d9c2cf5258c2e02a0394f3d4000ecb0b616, 0x3e25d10cf5fc6d8e0092ee6c0d90dc232e3b8e71e4b85427c398516763b65abbe8df8001d93576ae001e42ee5dc00007014e2bdb99d4b1eacc0693259ac75a15ee780018b46b62d0004607d525c5a002ed6824ddbc1949ba, 0x9cd7e500ea75dd2de6fadedf8003c3516a4c813c40004b27be76f86001aa95ea1942d3dbc08009cf61a6c174d50d3f8ecb7e059ab94800bb5a09376f06526eb589e62fa58101b4c7a99e3552bd7efc57b74b1dd939ec3756, 0x1e035a791e3513996ead6ac43ea3d2043df2cfc400001a0499d72900176b4126ede0ca4dd6b13cc5f4b0203698f533c45d57baab7e5e6eae03c06bfcecb08c19e7941e6d261251523c30f5f2935424fc0f8869e6a19defa, 0x4b83096c562b1bbb96f4b7c75c3076554d9a9652df99001c7449d0df3000272216433ca7c471d127437c4000e53e23cbf880007fcf5d25f2e00272216433e232976ef2ccea73812ee0b623c62df10000f56593f87e3cb000, 0x3cc5f7786fcb1bd66c6800bb5a09376f06526eb589e62fa80da65007a85833c6fc9c9e210ca16b1b6340026e653e63cbf99355dbbab80fecbe6928a91e1958ac6eee5bcb765bce6d5163400554985e18c579a00079a73971, 0xf52ed6824ddbc1949bad62798bea0369940316960b1a05408016e2acea58b01a4c966b1eaacf1bf0c52519856340001002dc572933a9627f180c78a4cb206e9ef8f5bf000230f2f39b8ee78000f51375dad04ca4dd6b1, 0x3cd769fbb66653396826a4bcccc80800eb79e050b287eb34239811bd9aa1a3f0ec698002ed6824ddbc1949bad62798be960406d31ea500c5b6340600bb2ccc99d715edd2c580f56a4dd7d2c8dd3deb623d230465e5fcc203, 0xbb5a09376f06526eb589e62fa5830f62101a04b949b4e2bc6d3fe5ba4d48180aea9b9bf0003c85d4ba80058dc3d884da1ec29b2cb3c0003fe7acb5cb2b1a002ed6826cefddb35e6eaf6f2dda8757dcc3641dadf2f50001ea, 0xbb5a09376f06526eb589e62fa5833c2033d4d9dfbb66df98b5ea715ca5c6f8712ecb662928d208cf2c9790ec5d5b35f0bc3875cb77a7303060a361eb550e999f9aa9b5ca37655410fa4e607c8807e0fc006f307e0fc00203, 0x6cc03005d96c25706d85af14bdb941e57a9ac8b21374cbd72289660dd286f310549e30edb4abc0fb2910d800c91292520004067a9375dad04ca4dd6b13cc5f778367698f501fea4495223985afbf60fc00245c9b3c644000, 0xf1855cc628165d9d5e000208fbeed3f76cda0943b410fb6ba017600f00d9b149e672ce4006f306c0d80010dbb4fddb32bc8d0a1c3edae804d715e000bb5a09b3c5daaf9e70ae29b92da95e000e5ba93291eabb5a09b3bf7, 0xe6ba60db3cb66e824cbdafb555a9a242eade0554f24a001ac5ea71bcb776b4132925cfdc97ea4ca5c54f51606ced9b5a6b5788ea1d8bc7e5bbd037d4b208fbb618284ccaa76562f51b36482ee07fa86c86abcb54ce634557, 0x3cc5f7783677eed99019ea07e92a72ea4bcdd5d9901001d6f2dda4d49f85543ad1d94f8d36f3020cea01f800dea41883000d62799375dad04d9dfbb66652f535271bcb6af392f30d97ccdd8ecddb2769253a87d03b37ce93, 0xdf3ad349f35e4bb2cdb3b8796825201979e8af9a26feade93c0676e507d5a91a4f0003bf264f15abca02e29f8d093c001ea3cd769fbb66bcdd5d9901001d6f1ea2879cad339824fc2bccd36be2406001375dad04ca4dd6b1, 0x9b3b80480f03f541d0db989e2b29fe07d57bdb94181adfd1a273d89e518b0ba7099e7724f6ea796e80c00488232a78005dad04ca501f1b25cfdc979ead49394687153cc9b9b3b668bbccf9a3b163fb376c9da7a2ea1f40ec, 0x8d01f527f30ceaa7b5acf557800146adf53c0039a31f3b4fdb9d24f000583589e6bb5a09b3bf76cd175949ea407c54686a4e373949792ecb693f96ef4e6041cc186fa966f48229ed69ad55e3ee7c40a1332a9d958bd46d41, 0x7f89715ec38a47390da0ecc2b19f66be102235b98465984ce40003fc983bd375dad04ca4dd6b13cc5f7787154065822ece591194a803149846d15e3fc846b542c20f8d0af0005dad04ca63e92e3ccfddb345ddfd0e16ae7a, 0xbe3881ad42e000ec9f0be1000f877fbe1001a85d69241480cec1be1001769fbb660fa93f96907306fd16fa66596bc9a6000ca40ff260ef4dd76b41329375ac4f317dde1c55019608bb55f3ce7a0b1db80d225eaaaee73e5b, 0xd04ca4dd6b13cc5f778715406581fbb66ca4ce63434c5770204a3b149eea35a26dd970b9a1339001bd62ac2e0011a2ed6822faca4dd6b1de0d9e2e907306f842cefeb5483dc3b5e369022338b885c3587d0ff810001fbdda, 0x4cc9bde26cac5f500eb4d9dc0057145ca44acc05e29c9cf4492e04b8ac12c006f309612c005da0a9930779e6d04d9dfbb66652ec7669da7503b136dd98e3026a01d606a1602d833b95725b10056d80140003fc983bd375da, 0x57996d37c71d86bca040155ebaab7d63a96baa15e000ee0897aac7427f020005403ac057b822566139d5e000bb5a09376f06526eb589e62fa0fd01bf76ccaf0fe339abc15179005e5bbd3981073061bea5a1dd87ad35a828, 0x1dfc55019603cd76b413678bb8faabdd081075b29468698e61f0859dfd6a9c0be1001410eb1d6000e4409ddacb69a2ecc7dc753087a4b586b02000329bb5a09371baa97bd02583fc983bf589e62fbbc38aa037ee7f19ca1d, 0xe61ad1e26b5a97ac4c1907de9cb7260efe2a80d375dad04d9dfbb66653854eb4e4ca5db88ba45d551f673d895e43b2c312e3e25d361a667bef388dea8552a34114b7a8341c483747317203ea9c8da240002f5d6260c83e4c, 0xde0037983d07a00396ddad04d9dfbb66a89516861a716509e2a8008bb94b28d04a8815395452dfc0ea04000bb5a0994bf7cb69be3ec71d8794979504f14f840064c1de80df0890cb71f7290f427fc68480007c206bb82f5, 0x7010b8480000960ff260ef4dd76b41329375ac4f317dde1c55019607eed9b96ef4e6041cc186fa97ad35abc457824314815c517285e29c7c30223e92f25c411f76c305099954ecac5ea366cee08aa45c2a4520fa0f634767]
private def sub_c_0_4 : List Nat := [0xd049bb78329375ac4f317d07e80cb03f70961bdd8ba84da240fe339a4201402800bb4fddd8ba84db930485043ac0140af70034cc2b0090001769fbbb17509b75a1e6d9a253260efe2ad9994e528fa3b08be3daae4d23434c, 0x406581fbb66b601f88cc236cf6be2ee796f0ddcfce7a4db96de23a8762f1f96d4b3c49bf3e438d86d78da04b7dc822f1cc2812b24820c71ac9a07862f76f0e826e5228e446a984b001cb82584b000248da35e86e12c005da, 0x4cc2400072e86e44400378d6376b413297efccdd8ed93b5b0f9b3a87d1be554e9366d312a0791168ce837d18bdcd94480006bcd7f0486f0009baed6826526eb589e62fbbc38a83f00a03005d96b8384b2be42cbd98331058, 0x6f041cf167c870d78da5e3bdd30888b654a23585c5ef6b50eb02e52bba511bdce5950b2088800846de1375dad04ca4dd6b13cc5f7783677ee240839833c59f21c35e36978ef74c2222d946b0b8bded6a1d605ca2511796ca, 0x6f04661184b1207bcb9c25223ccdd8ec3e6caa6624c91540140069f1542a80000501776b4126ede0ca4dd6b13cc5f4b003f407c56e0b67b5f17406596c2595f2165ecc198b3ce7a3f2161fbb66b60ddc3f11909624111c23, 0xecabca11ec30b2aa6a08900009b9fbdda763b64ed3a87d1be75a6934daafb929d636c8ac25800bb5a09376f06526eb589e62fa0fd019606cefddb345de2a0140600bb2d84ae0db0b5f95f2165ecc198b3ce7a3f2161bb87e, 0x7c80fc005dad04d9dfbb666529bb781bad62798be96007e80c02de6eaecc80800eb796ec77e4c034bd425ef420e60ea59e212196d37c71d87aa95eaf2ae0014006f4e5abd40d64c4dd76b413677ef85672245d54af6a0570, 0x3f97b59cabceeed30001ea3f94840d2bcedd48d2e3390007f112d219cfdb95e00057a2408880021acc23ece743224000656c302a7a7715d85c078ddd9ca5dbbaac72dd83bc1fcb1ee412c0032900abcfcaef47b316d32edc, 0xa0919400472121dc22a80069994cfc408bdb766588efc7f1f7c5652a090dc0065302a03941f1bd497b672c08edc86691ce7ef3094006537c3d66046ecedd0200074ea0907326408001e29984f1dd339fb83e100194cf56c2, 0x3686cf0f4a800004007618e98af5986aa656be793c65001b0b8ddd9963d587a4728abdc2adf6eebf0dc006419300380ae536990961bf568cb02326219838cc273d234b8d30004376023d1a6653bda9aeecc728abc1e59917, 0xd54cae734c400194c8697c1d57678b720c825338de521e939658e5ac52057146589311b30c01a57acc3109b75db775640a9cb95a2541747d330935821a9269f924b784f0a716662b531ac1c0ab6a1622620007402ac55800, 0x1df931374710acf6604c5b0b00cb315b186e00329f202f9c580714cc83260dbb4c1d5b0b8d81586e3bf26471eab3132955b9920032997c1d57678b7208ca5338dcc43f99fe58cc400194cbe0ea8ca437904c48fa4440aa16, 0xe03c6eec90df144447a4b107f9061bcc4cb1cd0df3cc4dd87b4e856081e4b9cc09df130df5146f1fe341a5e36bc0d00069f0680d0000340b16cc1a000e2c5f390641ca6054074988d8530dbb4c1d4bb70c0a96cfe021bcc9, 0x2003b0c74c57b8eb5565ce4e5d25bea7d5139a64800e405f329e15c31c5b8dec2ab794bb77746440aa3eb4b26a444004739cc46c25800cadd3b8aec2e377678084ba85413730f427e0d258f1a0680032b618153d3b8aec2, 0x87d030245c413410ac1d89001392ecef4e5b500fc3fc4ce7f582c2384f751b3d000a902a062da091b5ee258313554c005c3082266465000019224648c000e802084100003b1d010c306475411b8e720090101bd72de7a800, 0xa5a60003cc3672a30f621ba86918933dac549546a52bd6000f5589bd760e14869091752e9b67b060028033d60b60debdc513760c006f4e5ad9c2b730daea1ec1bf46b8b7d26d78b060021f40ca001a6f5800e5ba082a367, 0xa107ab6e000ca64363881001c6450cb30657436a98002f83ab0c437c7594eecf16e4185488de6eaf32672191c988672e0c29eb39a8698d2412007e13196f54cf55087f899ec1f6b8050b6f5cdc869a603040c2220026e434, 0xeaf94e649919003f36e131a1b6d326553bb3c58300c8847008f542da11a6133f6bbd61800068bc8da38641e5818320007572f9c80303fc06f60830000115d5ef3716e4108e011ea85b423b5deb9b90d030060000ff02e528, 0xe4f970ba4b7d4faa2730600005f1be4712220008897c1d58621be3ae4194ef375799354cc8db4c988672e0c29eb39a8698d2412007e13196fb70300c83d542133d830c0000fc4273fac16c4d00190003904372f83ab1d5e6, 0xb13175776fe9be4d8d4bcc3520002e775b7b16c1cd8900108dd7c0a0a815a1a26e6046e26fd830016d6d48998680026c010c7d8f70f62103a8cd9d235ebf459a69e50010dcbe0eac75c5b90653c3018361701223aa95ef4c, 0xd4f2dc080a9ca7c5b6171b96a3d23e9311de436a163ebb324cf29a9b0c6ac90bcc352001b3e5386e3ab9017ce2c180086c2e4f8eb8d84bd4f2d47a47d2623bc86d428e58faecd8d367c7b8eae9c6d8e2c1bfc0b91b7a5d16, 0x2f9c5b61727c75c6c25ea796a3d23e9311de436395d9c838b6c69b3c84ba66165dcbfc671b638cc360c2e037b131b61d054cc5d2e2b0ba16a266240ba000e805a8b5000e805d0ba0001831ef7e9b10dcbe0eac75c9f9004b, 0xe2c180086c2e4f8eb8d84bd4f2d47a47d262436a1472c7d8f6ecf7e152d9c5d61ec42075c6a336748d5af516c46205ca38fc40e4199e40b126a611baf7610d1bf8ba001a491e1a90006a430010c7bdf854b67ca70dc75720, 0xd843d23971bc7d76720b673526cf212e9cbb8db1c5837f96262e8545ddbfa6f9b87984da3a40c06e0dc003670203d31f63dc3d885c6b5ec46e51c7e20720ccf205c4b1308dd789a8696c5bfb70bc86a40065386e3ab9017c, 0x7ae4d8442677f939e11baf8146a45209b9282f04cdcfb636001b800d22974d4800eaf2c47a3d7e816dc5485c847d804dab4c300571d13684e46f5398d9cc4d8004b18467f44dbaf26c00329c372623bc757202f9c5830010, 0x5f390653299c6cfc0f48e42e90cf70cb86cc0063dc7c0550b47e23742133f74a1bdf85d0001d50dcbe720ca612c1ba1606e000300101d50dcbe727c75c6f9004bd4f2d47a653e2db0b1f63dbb350a3e8ef2622e81be82, 0xd54df088e4c42c6ccfc1361e8d9e3947e237421198567b302a2d85c0731a2db0da0854362108a06e00329f202f9c5b61472e377661ba6ee612a2614673ca5270f6216bca5311a330011f6338d6c3d885c6f6eee0866739e5, 0x1853d6869209003f25bedc2228f28425dec299e395d43ceb341b800a11d97b0a6e8141592e8003d52fe9223c00018182d08ecbd8533a6e8157502b111001964fede60c00032997c1d57661bf16e401831ee3e021c6f61037, 0x6ce6ea5435ed624bb69bb163fb64ed7367515a9e8be8df3ad39aef7e4bb2d4a9e87963959b99798f27d0fb449e8df0003d7e81d802e4024ba0021b97ce4194c755d9c740df8ade6eae04264e18aa6646da04bc98864c6e5c, 0xbb29146664d1d57b4fb6516dd87b10b8dee0cc273ee9760000be757299c5b906539cb223294721d57b55a650f14dbab4e1ec42975be38deaddbab05234b8df000621c3dc80be6539111c95a0eaf157b7284759cbcd399f16, 0x95130b9a720ca7120f290dee40575b131c6d8e00e9b8e3307174cdf604bc1775b5b52ec76905f846ebc4c85f001a7c2f85f0001702fdbf0be0007a17c299c83298eabdb941b761ec42e37ab76eee1582240002f853390653, 0x5691200af56ee0cc2b005f001178fe4e5d4956d95d08a887b6240002f85338b4c2e4194ea11e58ce35b0f62171acfd0cce78e8480f2800f2ddc272b3f0005f0a6716c8394d6cb3f9309acdbf073ca000be14cd49c5a588f4, 0x18fb1ef16e4187b1081d5246dd80b8e966d3535d498ac0000a8f42364c63ec6742c35a844e603baa96eb3a60358dd80006f9d5f36d0676017f413d7ba3d1b8567ab62794004a8d485f0a6716e4194e588f40be794755ed, 0xeb70731b6386a0ba4dc24f9bebc03e000ca60579017c3edaab1f63d0b9a838b678950d9c7a14ce67906afc56e338b7212e987597549636c71525b21b83561f31e6309bee718db9f5e019f1cec38b50a951067000f218db1b, 0xe4194f1ee3e02a19c86b316571f6342161b5434338002f80571d6a01e90282e1bad63c5b3c4a8299c8329bb08fc85b53a01a091b7a58670f987b10f1c03b070dbb0171d37da4aeb49e19c0074bca685a547162f9c838cf1e, 0x780f00035ee4194c755ed25d94369b6ec4388d4aa940f8000dd6b16ce5f3906530ce3a95a12ef15b4dd8ed9ad4fa19b0670005f0a66a4e2d2a2614b11e9c8329867ee02432e2198fb413b9067001a807a40a0b85f0a6716, 0x10da43fe0fc21508aa1b88fc19c0069242e6e0006f60fe1fc003fd79c6c86b8000b9d5c7a6a4e6994dd8ed93b5cdb693a87d1be41e73fd69bdf03808d962414ab445b3c6448000b9b19e610d71ad8830f61d526240006f6, 0x4137aab61bc120ae41e5e7b6ada0480008050fc3c344b5342dc3090000797abb7cd485f0a6734e2dc8329cb11e84d9b3ca8d406ea616b10cfbfaf145d6bc1f20505cbcf6f6da890da7ce4803eada4fbf4983b78835d85dea, 0xe549db1e815efc9c286d2e40219c006530ce330be757299766f6f201d5945b761e48bd67269e56f9cd399f166cf2a3501ba8cfac4956d3762c7f6c9da49eea2b53d17d1be75a693e6acdb92ecb797bfa429b666e65e2ea40, 0x378000be757299c5b90641ca619cf51fcf2d2c4481f6bb2330755edca3e25b71979300770a86700194fcb12c59088f4b997001a6922cb1120000be757299c5b906536f9a9033dd948a330755edeb3944483d7b6e2a52ebdd, 0x22e45c007573f87a83397ce4194d9c8155eb4b93863a37845c8b800ca619c7797ceae533906516dd8870f1ea3f94872671622f8f40a81d71abd59d12c59088ccbd2e8eea67c5290e90a480c9ba0f9ac48b8005eb846b6a56, 0x7af747a0746cf51ac42f00ec02a20208500130adb9d7e81d5e2433aca3d67a46aa53357f0891b10bc902e0988a4214003b2dec21442800b6fd1042c0610a000be14c5242a4dd07cd626f0000672f9d5ca6720ca79fc755ed, 0xca2dbb0f6218118f40a81d71a216241b74fe6f35233a9113c662f8a34955042800bda19cbe720ca60557a88548a9c3acd2265621400757e417b728e530ce3bcbe14c6dd87b10e3d71a6f00e92c36e0557a917c99c5a614a8, 0x9318600d2bd661884dbaedbbab2054e5cad12a0ba3e99849ac10d4934fcab924b7dfd09e14e2c8bb6a635838156d42c406700045f29867c983bfab97ce4021638c7df1594a8208500045f29867c983bcbe757299c5b905ed, 0xd4174e8bdd5efe2844e42922e000757162f9c832990d9891c726553299c6fcb2001e91571ee3e02a85995d084cfdd286f7e10a0038b17ce4190729f5729819c77e4c22e214755d9e371c63ee521e93968265ac5205714658, 0x219706100ec75862844e6a1a99cf298d24192613c8008210c7e62596ec14f280075810c21800d3d87dd6bf911fd5d7eeb97d4ec76c8f77d0fc9a19e50001731d7748fd0288d8fc262152844e6eca99cc6b9896ec16ea367, 0xecaff13398d2412007e13196e45e58bba814e60f28549187daea5c36cfa804cd17bab0a4508a1001cd19e8697ed0a58f8567af7144d9f60007a926c723ca002847650208672e0c2c3003af31173ca45c002da35d0b6f305c, 0xca508e3ec728143bc2a090ee405498c7e75fa9e1a54e0bfa80428000ce2172997c1d57678b7209c9930509eaf2d798fecb1a49d9450800ca7c80338852f9393260eabb3c58d9de6020038c8e184338eb2e0c29eb4227350d, 0xa9d0d10b800e689bb9cbead3a1037c1007def30df0f4a84d9c2b79081530c2e07f07628636de8b58da0d9a170004ba3ed422741fef186f366001bc794275054508000cfc58be720ca63aaec885143324a66c2e366ce823fc, 0x42e0032b74ee2bb0b8ddd90680571d6aae4e12d0b6a796a3d23e93142fbeb2829002605b8f03400194c7790de39c678fa900019590bdda07fa090b800cadd3b8aec21e91f477c72e377641b8854dc85f411360bde4203423, 0x2a039f0ad900194c0800e5457b664f59aa6ae400653c2bd660e6aa5eaa4d51000034af6b8293001bfa2edda4dd30cdf72d06f625ecc278b76642129000195ba7715d846c41a742e020578d9f81e885a3f11bc7bdd286f7e, 0xf99430f36e0be001b38850ce5f390653a2e27299e3e5fb1c82fcc9eb354c2f800ca60417ecc9eb354da4800ca77b55a6155fa0002f3fc35d3941d2d900194eeca45c9b7b7acad97429c0eb32bc7b8f933d223e4804eb000, 0x4b817c007202f819f8b4b15b2215a48f40bfa9f5418d9cc17c0005f75f09c6c05f001c5a118670bfa09ebf60f2826d5a07cb990284c0bbb9c17c006f61762ec0066da2e1f000716846217906539513082fea037502b58ded, 0xcf7ff596d0000be63a10bc5b9063d021945b761ec42075c6b3a5326f3a435000179a346515fa00329af5c983bfc532bc7fbea912565b200042f162f9c8320e5396217c0a80e931d58dbb019669ae0441c432cc273d23, 0xca57b63e96d00194f9017c0ce214eb05fc98b66822f5eb3aa949e3e4ce0431ef167f908c2c55fd503bd7eb50ca384613c7d60bc91b7523c3d8840ea9236e4b19d4c28d72a0d2668d04f5ee616d462da27b96d000ec9b4368, 0xc7a0438d8d0d49121b74887f987b1081d730e34dba7f6746f262ca8348f5eaa7600ce000428672f9c83299d60be3bf2616d02a03a045edc7f1f7c5652a0817c00653e405f0338853ac17f260ef5eab67acd04d54a4c0816d, 0x194f9017ce2c2155c94c0bfb0af6e50ca2db8fe45e3d4a880e867eb291708b500be0015c9fcca7b08f578a5b35a6589970ce0004297ce4194c2fc250cf7b6ecf1b6933256cf590be0039017c10a17e12867e2d94f282a2, 0x971f898a172dbd671f08a2374231e83f32e0dc908854dc15a0540c0b836a3403f000f302ff8c467a74cb8001e98f92eb312da5b40036702a3f08d98d1e9bfa2edda5212a02fc6706e5269101d2da5b4001b74d6c065996d, 0x18448080d0d96f3d40780de062e8004c901c04086b2b8e28581f88a0008659850d07e0032b5d9e9dc6f8aec23620d3a164ce027e07a0ba07fa0aed9360680032b1b1069767a771be2bd0b266c2e027e00ae3a1e91c85d216, 0x18403b1d04b31b8625bde6eafb728440a0a80de30466222b34f3837000152ed7574ce0406100ec75862f303710a599e626eed615aea2cd3ec0dc0064cbcc7a8fe9f84784d80000e02186264e3a1153932621643212f2e480, 0x116c13ef49b2415fe8c80000d0074c9e848582598d17446eec88a26d423abf4eeb20410ce5c1f84c6868377a4f332608524030b1d61896f79b6e4233f03208b885001d5fb0d8262e616922da10a0024583706e00008120, 0x6800007010034bd7bc6a64b8380f88853da3623d88a0012be916a810a0001a00e021d5ef35d9e9d32445742eb28650b65c0966345d11b1f84c686936a100dde93cc10aeebc669d09dcc013a87c2e454698c8a97b24f2037, 0x1758e80661866402c7a1fceacc0639770591970ba632222ceadf1150011fa8411b2220001a332b2c030fbe4a008849ee710d299441bac71740038849504bd8e7c4ce4ac0dc000340200381b9f7c940128d7381152b6aeba1, 0xeaddc09ae328e85d025800069659990bae37c571d115097a9d00cb50680008a834b2c2eb1d332e2bc6ee080b01812cc6add5ad2d47e702ddc45c9b2259014349004b0011fa8465226c002e0d96016d3f8ed6622e0001a596, 0xc3c45c000e04b924c8a800a27540f60ba0018cd0b6a70683d0fe4728fbab486931eb5c8002ddad05175b3d1f815e402e6fe8dbd2c25e3dc7c04dc88162697411838e71edc991daac14e0c25800c66858fe0f48fb1c8f6e18, 0x1a062e011a0018ceeca16403a9cf6834e3612e5ae59d5ba8f52c729e34a37378bd54cae92433c3d8845d34a647a0aed8a9b99c808af4bc7a0748d5dd09600191881d05c84549580b0a4918c2490c6908bbcc2340008d118, 0x8c936002c0c0d31bc9b100de8f64b69838b6bcf9e73ddb55c8cb9b1001a491c197000f676e96d000fbf4999a7884d80004b02186319a164027b41a465d55d315ed70c646a80cd2a235c7b1b63864fd6d029f0a5646800010, 0x1928fb98d897a9b4a0fc2340dc06016e0604cc88000a11888d0000960138804b0018cd0b04b2346440780d46a8c0d8add5ad3f4258000960430c63342c46a3888806864594891bb4fddb351f26a4c500ea73db24c61632, 0xdce4c4a4c358d26f000004323928fb84b681a508d495b0e1400621258e3607e6d5363d588d000a5d5b7521b1000013251f72343607e4af234000fbe4a009a50c8834bb5a0a8f91a7cc0df5180c363b948d00002605b891b1, 0x2e66a2782330000108d51a020cc8c8e4a3ee3613811595a3786f00023403407804a34041995e6323928fbeef86a6f08a8de95a331381f69bf6cb81469dabc3ca5b0260b24d7d8c242e003772dedaa7d8006ef378540de000, 0x64e734006535eb9907e1f700992b27810d2846b56ee24a64347a7133ec000fbe4ad2990729825b0f2635d69921bb508d000009928fb991234cc80851a01e035092171bd2bcfb2f51f9c088acbd3b06a8614df31e8cc6f000, 0xec1a0f42efd4a79832f25d000d9fabde6c6d8e1b263c738d85bce39b74de9cbdb64a600274c762308e0001aa1859cd0b8001bd94c0264a3eebd47e115a6b2b4662120960d25eb6335430aeb8199273b880b2bdb18e0e6e6e, 0x5b319a67d69e16d2400682021798128535b2480d53058ccb6400010c947de58053354b6400621c3dd5ef30296cf47daf666c47809ca35b70f80f105b670ce2edd2900007df25653c9f90414a0dc84b611c33003347dff666, 0x4213c0e6800cc846a7c34900037b29af5cc83f00264a3ee12ce6810d2846b4e4ced5be247a1cd0003f06f653009928fba1222a7350bc9296124da4f7939a003250043ef2c2490deca6bd69acad1999907e04b06897548682, 0x5ea3f0e6a564e12b68d69c3ec7340015bca7928fb9f61e92b925ead3ec0012b0d82b794c12e4a7cd24373ead5027d800004096378fb2121f994d7a829c947dc1a1cd31ad268d4ad4ed2f4d50c203347e000632b094d932dd, 0xe42aa3b43a94cf70e7cacd39a000258343ef928148041bd94ce6ea63ed7980851a425b1656e641989d9384afdabc3d0b9015b2c15484664ba94e499bc1bc000021f7c95a99a0694b0f33b568f4ada7d8000deca6013251f7, 0x62eda00033201c37aece3aa50caf725248e3931a800001c37825f5797fd863f349001a9cc6c733ec0000800e1bd8631d034665d5ef311b1f84c6944bf7f9d87b29668fb1ca0526ee5af67272193cf47f4ebe8306b7f41019, 0x2b56d9dcb7c6f4000a2b87c2edf00034e4dc6b9bce496f4001d8e9ed73d5ef33f9c3eeb7596d97e1addf7bdf0dbad1e63aa2cefb5dc22bc2ee1ca3e146f2001d9199332000cc8747fc6640033201c12c6f473d551fa45b4e, 0x3a6e1b0bb7a000d9d9910dd320397af57bccd3937317332de9ce733e68c7f9d3797a39175887a2d15df0bb866f20037b07a0f4001376f4daeb7e2dbec0c9366db6c93a2e700075769c9b8b3b7ade9cc36beb504f16f65064, 0x900d9d95e99c749b8ccb7a739bd36bc5bd94192db5c4280de40026ee686b9d8b1fc93cdb6931e3b4199f7ef708a3968e51eab1569c2b9c001bd822845001a7c33066000c5d3700e664bd7abde6739ccf9d6453b41eb58d77, 0x7dfa4f64ef8d94ec3696b3789dd9f90d770074713ccc63473ae21ce001e45c394682cec0003d9e6c60e2deb0084f2adb5c4d92501d5000068cc80704b1bc73639eaa692d42ecaf5a480430c33003347e0590d6d0de638a19, 0x39a000e73cae5bbd1ecadfd19cd8c1becdb610b9e28fb6d7136494039c0034ef57bcdcd369900081ce51fec9df0e8dd86d2eec829f91d27adc975dbca0001974e8630200386f618c75d5ef36ce283895d57341ce40020739, 0x900034f844088001ec8488b7710210480001ac348417958943506b0000d00800e1bd8600cd1f6ce6371d10139d4a8e70000200386f6186657642583439a7da39eaa692d417ad2421acc238819432d9e8fc80816da1bc9ce, 0x7881200069deafd8769840f2234b64bf2582746660ad000eb05686b001a741a01001c37b0c33239a7a8259859e7aababc72ec33c7265616600668fb676568671d1ce9011d2060fca541af67048e681039cef8760faad2044, 0x1bdd5ef31cd3d4616390484dca1b7a730daea1c13e173a634ea58480000d00800e1bd861991cd3d412cc2cf3d55d5e397619e3932b0b3003347d95a1931b8e82444287d02c358fca55c60610ad7b22c4c1e147e4767589d4, 0x39dc879051fd2cd25a861ec04d79b400086bc6661350001cba183490000399900f01a6f0e7000090040070dec300d1990ef11034b781cd000cc8fc00e1bd764080909631c4e16e72624d6320d200079218ec91902b40000e, 0xbcce1ca361428e411f7bee6f299b903f4d94d0464431a9634cfc0d2b683bf8d164240d04006f4daf16dfbdda7defb99426651ade400010354480243323f1d5df90b101c37b0c5d9c740d238e9ad55d304834b847c9e5b858, 0xdae09cf30ada96da0f5287c2ed0545c72d86b53023410009bb7a6d715a1200800e1bd8631d04b068cc8fc1cd8e3a6b5574c57bc9e39cb52367397cf206d1181a0b68001bd36bc5b04fcb5370480200386f6180960d199757, 0x69d5d373416d07e0e6c71d3519755090e4f1ce5a91b39d4a3907587f9a5a11b500b187b10818e4318591a684d7550e680035c0386f04b068ccbab9ea50d1fa391310751f60564e129183903680009b8070deeaf79b7a730, 0x3f034bc63411de4c4481f68e76d25a80f01bc0c69000090cc8fc1cd01c3781a6d3200d04778901a56d09b3f71a4000243323f00386f63a0960d3abc71d35aab93c7396a46ce7528e40f4a303410001219900e1bd7671d04b, 0x49c0019964ec98fb358de6c287666eb86788658d96b07b0935105786d0000f500e1bc12d995e68e31f7554f335e935a58003d4040070dec3012d9913126a2224047e696d9d0c8d1b696eda080039ba742400e1bd8e825b32, 0xd54120006c101c0419964cc9de06bbcde444d04001ea01c37af34723ca943653f2c2eb4d280001a47a8e6e9d0900386f010665cb77a3d9550fa39b183db7cf532eb1e78fb392c5fd83cfb64be4db4d05a5f816d093868c72, 0x7d5a188023fd3a101d1ef77bdb49321f51a4f6ce6800debafc6900001cccaf304b1bc120e6e9d1a47a927733e69b4c80040e72fbf49a3fd93be1d1beada4f7b7cbc4414f59280d3eece1943f253286cb653db49b3cda0cf1, 0xd7a5187b5971ec000806c1df3ce79980e665aa9286a74035fe71a3a4740019900ed549177cea5e69ce5f5100e66122766a8236cae8224e81621adcd7f5ea4d831cde2b1e344ac1f4a00037b08610c0028fc4c49c0039a739, 0xaef6b5ebaf5034d9eb2da44ac6342252a84315cf893647343422000e69ce5f5757bcc1d017019cdaa107c02e001a7c1702e000ec83a0740001d34f61f75a25c2b0f60e80034f61f75a23f698f62283d80069ec3eeb7576d3, 0x3313db382e0009703a097000380f8c7b0e800024734e72fa9ef5d22008ff49bc443579b69e9d081be3bb287e4a6c9eded2746829eb6c9329b2bab9467e4ba1c36f9774737999ea01c0419923a9d04359832b05d0243d760, 0x66593326b689bb07c19044001a74f504801c04199757bcdccf9a6d32001039c9cd77486b49a3fd93be1d1bea7bda977cbc4eec519c32877e5c95741b27b7b06e9044c999350ca169bc87d11577d55e367611b12f2009002e, 0x6647ab52f3dde8038222224733a086b2b7fcd72bc2f5acb68d2b18d0850842200048a0ca0fa390016aa6eb67434f5d110001df9302d4094340030a183d62fc8ecbc43a9cf396be8de89976df36e7afb39f3e4db5b062ff25, 0x550fa39b1837a5b6f9ea65d63cf1f67258bfcfb64be41a3851f91d97885fcd91d47f4110165aab6d34c2b3d71f1429b537f5e9716eb37205c0002469d550f64c1eb13b2f10cb6b0eda9070a3f23a85fef3386e5afa132c5f, 0x8c9594d51748660340c2af46ac9a78222001d958bce82fe0012b0d31a6000f68d88f234c0075a8fb18327044000122f302e4dc9554304ee6009c56a87a9785c6982e001798171af49a0b80069d091d5ef302ee5bbd1ecf8c, 0x31baaab0b3047203520a504b830a5ea22000039992168fc46c08219c9b93024241c768e80c2aa62c940002af64cbb78a2333df2cd1d0005ac5264d239001d5d3700e664113b284802150a3e90d2624d4bfeabd54af753a01, 0x57a6a8ba56586606157a3564d3c128000665a94070d3090904be0108fc4448d9319d91f4c6eaac99585982504b830a5ea50000121110052f88880026e05c7a82400e020ccbab84430bd9469ea54459310b47e22246c98cec, 0xa8159ebc45a1a480d52678cd7154274d98230f96bd97d1cd9328e48bfb25280003d403999757bcda9d0b6e88fa159eb88840ea13a68f81860b1ecc5b5e80002417c01c04199250d4e8050b5428fa4347793126b586326aa, 0x201709110003d412007332eaf79817222d3a942ed3f7653a09b3367b796ed43f25b84400206a0d93028e93fc0884daa111142c0b80022205c7a82400e020ccbabde62f8904221854a0ff3b2c0a798bd23f11b2631f50ce4f, 0x800d0431a532b00b80021064cabe78341001b1c0db160000a7251f73d403babde6bb4fdd09e826ccd9ede5bb50fc951126e4abcc0beab7e66ec543710323cd9446c34126d98f24d1a71e5281ce95ebd0002011f91e528000, 0x424cc195f08cc92b53b2700334ba8fb4b4a6d046125d520a400000e1f80410966642f000ac0636960002400e020ccbab82e3ef92814af42b6efd8b710a3484b2790d660caf8466499f2b7be2764e06375301997a3f28f8c2, 0x533c304bcad7b806a3dcb02407626298f466da000340020cc80d64a3ee970614b07b800007010664bd47e702ddd2b44ba706972f4d50c23b137cc7a336d000377c359bed2c0064a05ccc8fb9e1052120070102b6efd8b51a, 0x80e8d053d6bb5a0b69b29d7a4bb648946cefddb35e6eaeccade5bbe9ce1d851d1f1c7a943f25329b28f2ad0775394f2800090a42ed6826d0571372552faa400029001a03f251f705c03808332e21469091916d14b86c270, 0x962b17c8368870518005c1e2ba748023fe69ce769040746829eb6d3d7a4bb64b67329b28912c26d10e3c84def22e1ca341628c001af1b49c23e975862aba43fb04036d0001d910f21e001d60620c40034e90047fcd39ced2, 0x39703e3c0aa4a301e140dd3ca0039a005201a4de269d081bdf9cb297ee6ec6ba3fda4e8d053d6bb5a0b69ebd25db244a3676cd174f2f15e37e540600bb2d84ae0db0b5f95d80642cbd98331679cf4de0a31c7e4baeefdeca, 0x4319e2844ebe3a794005dad04d9ed7c5d01802ecb5c1c2595f2165ecc198b3cb78d3a103649c77eed9ad8377cf5cd080693789bdf9cb2937635f6930066466b3e438f26d78da5ee9c2d947d1ff5d618af7e516b50eb2cead, 0x1cd002f397bcca5f569d081bddfb900d26f10cd1464886ec6bddad05b4f5e92e747b27690946ced9a2e80c01765999612b836c2d7e5760190b2f660cc59e4e3b783cbe41d84debc796756ea33a2ab6cedb621fd8204970, 0x43537b4d699c9c71eced417f8f486640a3d4c4274c7623066c0045dcf2bbdf0800da7a7420739d7aec0e6bf2f20da2a2be13d5a934d19b336002a29ea1a1a92a164c7c33af871187c2002c69ff48b5d5f0800ca4ff20b368, 0xd04d9ce891db5447400735bb5a09b3bf76cdd94e8bf2b6d5172c8d0a8487d0c3dba111f88e91bb94474005dad04d9fc830ab76f98006826cfb4f4e840e73af4973b039bcd1ef3ea489b279aed2bc6d7956e1e336c28e8be1, 0x84a0018823831494556ce284c184315f284a003246908d50900035a627792f7e0b6cadfb0e3130006d175ce2838002ed45dcf225107bedbcc29e04e4e3f11a068408001a7f7b0a714e002ed45dcf2fdef95f56b4fb4005da, 0xd26f10dd9b49c43ec3142681300f27403001b4f41367d3a1039cebd25cec0806937886ecda4e21f70722eef733466c50e79e6835df578d14ec4f10c2484ba66c9c260019e5fe3d28147a8fc425d331a107b5e36938a338fa, 0x7db7997513b77ab12134e29b8ab7275759fda91882c4000628d1d6284c001af41c838002ed6826ce25002ed3d3a1039cebd6524b9fb900d26f10ddef7334518f299b143021af40380600341367da7a7420739d7a4b9d8100, 0x6bc6d20e78d14f389898fbc4309212e99a09484f50fb0000144a734e73b4aed682da6ca75e92e7cd175b3e9d080fdc806937886ef7b99a28c794cd8a1cf2ec0e6bde7d491364f3574682b4340321a3332854183987907df2, 0xddc03f813325ebb9da591d000016ed6826523ecdd3d9d6260c7d80000a734f2f34e72f7994bead3a1037bbf7201a4de219a28c910dd8d747ee9aed682da7af4973a3d93b484a3678baec0cd8a1cf2f988eac41df93204409, 0xe69ce5ef3eaba4fdc80136eae3ecdf329bb5a0b5000d01e0b807010664bd5008fce05c0f7740b12e1948e9464e0a678653928c0000680f01c0419965428c668a300069fc76cf99a000043abd44a926a933ccc28c0000700d]
private def sub_c_0_5 : List Nat := [0xca42429000b72f9a7397d45f8803efdf376b416a0e67d5c7dbcc6cf6edc3de67eed9ade38601a0b8073323da3612b40bafe218605657f8f4a0534e33538ccd800dce9c386435984668006f6d3e30060000090a4002dcb, 0x814d3a5a98d12f4a89048044c89d6262683212881000d3e12825000c912a5620004dcf326c48020240b1f10200012148005b97cd39cbde7d5749fb90026cca6ed682d400340782e01cccbabea7e3d2d6a234eec2ff2051b4, 0xbcc66cda10223673aa26dc96af4a0534e2040002429000b72f99de6bb4fddb35bc70c0b880693d04d9edde9d47fcd39ced2080e8d053d6d94b4ccdd3b7bcfaae91367deca7507571f6f300701020502c430bb1815136e3d2, 0x81ce5f7e9347e4db64ba37d5b49ef3c4415749eb146205aed68725336748d953b96baa0f054c204002ed6826cf6edfbb66b78a4002e9d09172c8023fe69ce769040746829eb6ca5a6f79f55d226cca7507571f6f301700e, 0x4da254da3ff7a4f336769d56e90f24be2e6640f0219b001d5e5ff618fc6d0007577f840aed29005d4b82a42097fd860519b00176b4102d128956e594600179aed3f76cd6f1c36826cf6ed4802e09003802e9db97ccf9a100, 0xc8a6c9f03e7de841954f333a4fc1d399420c0037aecf3a40037aba239c0037a730dafad35a8278b63226ce04788eda411057b54ec2357e6aa118006f308c1180004828c40aed682652fdd4802e01dd5f53ea839d4a1fe19b, 0x96bd5fb0b3201d4a195ee40905194800d01fc788dc0b20576b41367b76e1ef33f76cd6f1c33294dc9558b9d156fb25be046e67cd1d89ce74cf2f5aa0947e8adf03e3d4a088833fe62629c1ad8c08c0028a59ec98c4c00725, 0x4aac5dd8b1f3a2e9b9b3d1d92398f4725d6392760f6d36c21abfeaa5ad62873000eaeff25fc0a39c0001719b96a120a35e6bb4fddb35bc70c03407a9001cccbabf61a5046f8f40b08d72f999007dfa4c4353b08c0001719b, 0x8c73a9432be3a39b7a5cb4dc9558bf30dae7455beb404f16f026c97bf4ec828c86ab5fb552d6b1411800734e661181719b96a120a35e6bb4fddb35bc70da09b3dbb01a03d4800e665d5c8db2be3dc76059b48fcd3a2c22b, 0xceb72f61c204aa90d8980008c398072561b07b424146bb5a09b3a903695958bdcb69d1f8d7bca3360000700de1803d4cb324e0cada7f1daa83980004828dd5eed6826cf6edc3de67eed9ade38601aca54802e01ccc8cdcb5, 0x1cccbabde608c3612b0e633666a694625e4c4dd15657f8f4a103ccda69b44aa55762ea324846001d5da5a556aaec568a6d7e0699d100062e0ea10355001cd2f369d2001039c9af47ee8f692d0414f59a580028d76b416f4, 0x127a695eec69bf360c79a8ad066c0000e020cca9b52748a3308c71d34624ebad615b1a66774df76d360d456876c000c7a598d32dad93b6000ccaf33103f0243a398a4a32d0cd800090518815dad04d9eddbf76cd6f00682e, 0x204518230fc23a66ddb462745bd2e5ed70f2c4fb6027c08adc23000e66e89d1000336038230fc403769fbb66b78a4024317b96d39a5c7e76c0000700d08dbb807b32e07c087e2015eaa40170103366d1db251ac95d78e9a3, 0xd6809e2de047888216485518f8bd5c1764c400ba6c8122dd9b5394233600396bcf9b25db64976001bd396f57d3af64d7f8ce6c60e2dadf287cf1f66c951e4740005605a9548100005c120075e6bb4fdd94e826ccd9ede5bb, 0x23a9bb986d7337ad013c5b15af11042c90aaf3863e2f00208801a62a8e458cd8004aa13813f2d7d1bd3412df4cc7d1f6604eccae001803000fb8240464820b8be4aebcd9d6101027ae1537a72d520039997574ddcc36b879, 0x4c400054de63fba0aed888c7e065ee82ac8392cd57571d44265850460a99eea3b6001cba23b38000ec93ea7d0009f59c27d000aa53eb78a829f40066d004a3c0004808c9041717c95d79b3ac20204151c3614de9cb5f7104, 0xe601393cbe80ab00d6f8037d800bb3002001cb5f47575b5cc35ade63faa37656721eb4570a3868060012abddd0576c15757bccf5d33b3d7a5d86e2c20e9a30f96ef4e6013946eb54f298b5dbe804efb133116c0985e7e2d4, 0x1118fc0cbdd05590454e4b354483abde602f94cfebb68fa00a38d73973d843b4e8004003415db1118fc0cbdd05590454e4b355798903b68ccc16587573fb1f56d05c02f94d38535b9b1852aa62a093a18bc207d7cb77a079, 0x8069c25eea7d514a17ac1962f1240c32655fbaa01800033a0aede4115392cd512002e3f2404d896194eb98887af1166dbfe84571450419001a08445dbca605c0c9aa2415ce30bdda492e40d05862f2c1ff445806003415db, 0x5a0aed888c7e065ee82ac822a7259aa241d5ef3017ca6f5e38c7dae719a30c034cecf5fe3d2ec371657420973d35310c3d3af655428d76716d73ba920e988000888e200b415dbc7e065ee82ac822a7259aa02f94e824e8, 0x8cc98913176752008003a93da362403a90012f753ea89014a07e3a9001a080cddbc822a7259aa24061e335e644d94c0bd73eae221eba677f8cf6e2f4d97f2ba10460186f4b7a28d79920d6fbec2ec13b6b907550ea4bb000, 0xeaee1f7a72d020cc937255e61b5c3cec3d69ad413c5b79e2b4143c47be1553354bd958bd54b7c191b81dc83045890147e136549f59c033ec0290015414ec61c00019d0576f208a9c966a8905e67ba05c4402ac7e008c3c71, 0x30f85dc3e14336955aaf30dae0b56a6b404f16de7bd7c08f11ef8554cd4299a6cac5e3237032a06184cc3800bcda74d7aa859e66c0004808c9041717c95ccc8fc290bcce1b3ae1484066cc3bd923b16f6d987000409eb854, 0x840408008000901192097c05c0399900150318b738010001202324105c5f257757bcc61c00e9dda6101a5f76df0004007334aad55d882d0a830debe6d00342817ad17e0004006f605e0bc0004808c9041717c95dd5f96ef4, 0x1f84c69452eec273a3e85420593326e4e43285a30bd788b43533dc5e9a30f96ef47b2fa39b183db7cf532f3c7d9c979f1a27c94e36d18005e000240464825f14802e01c041997573f12b80091b1b03f34b52848a9d9fe002, 0x8cc27d6780005e0058bb4e09011920a9005c039991b4ab742195a62000040c3bd70901192097c520cca004643545d0e10198189da0f89b141715160001c04800c9870000058bb4e0901192097c5200b807010665d5c8d8d8, 0x399955ba50cad9a00005e0058bb4e5200b80733259ed9d6a1ce8fc7b500a16a511f595ee459e0018b9af79466f46614db64756a00005e120232412f8a4007010665a08c3a2c31ba9f7389790098844174433c8604c22, 0x62ed396782f3c393e3ef6135f4868fc4c337a330a6db23a0040002f002c5da704808c904be29005c03bab854204f5e22a623dba9d00958669d9503f4d187cb77a3d97d1cd8c1edbe7a9979e3ece4bcf8d13e4a79b68cb82f, 0x21a65315204ec9c29aacf001b9ce14324c4000240462f89059964f5200b80818723a9153b00233600024046482a401700e020ccb08d2c3da3612b02f03425cba72b23a000f68d89000bc0004808c904be29005cccbab801, 0x1a7749900550eab6b3480000b8240464825f25775766478727a908fbd869080101c04308d2c23a7b46c2565ea06870565e56cacba4e86904740019b0901192082e2f92b948332eae0b68fa55a42b3da7761c76d2c0000e, 0x1a74240464820b8be4aeeaecc8f0e4f5211f7b0b4b81266db380101c042f32454ec9c27452e656bd5008fc9d902cc6cbd2e9201a4143e67b4c201a67bfbe03d776aeee19a4000d3bcb5ecf8c7d09942145fb6db24a1943, 0x696000f5060a42d200011b1b03f2941400001202317c482ccb2782e3c2a41a5c09336d9e5700101c043abc7dec247522a764e0d227452e4dc9559832b4023f27640b31adea5ee492e9201ce6f4dae60f65064b6d710a011d, 0xc3caab91f8773800191aacb14de80029069702c240464820b8be4ae23ad392aa6e97ed219964f3c3024cd80101c043abde64ac637556a6c22bd431a76ac25629acbd661d822e97418483e40323558407c381855ec9b81568, 0x95c4765f940337a9f7411d0001202324105c5f25711d69c955374bf69066d991e1002a400834b12e892404d82e9caccd80001c041995e62404079597418470a7732b739c5f1b638448c9d58cf04480012097c01dd5ef337a, 0x44861d163eb9061e4b3800664040240462f89040702e2807b75399b3852eda72554dc8069432bdc88588e801521d5ef302d812e7122833a4816230c5d41ec8d565645d2bab10a240012f6320e0336000240464825f01700e, 0xb1c9230d3d449cd18fbea0b61f129aaf69ed2cb38009d55a10234b000065b3a6eeafcb77a6d78b62b42cd4bb54aa5c39d1a9b85e5f38317d89d120000901192082e01c7b4be6a7976d3937757020500cd9cf2e859c8ea90, 0xcd64713229452000b380e05c5008e84808c5f148010bcc150811879005d1134667380000702e280004240464825f148010665d5cf6ea740285a944bb656d3b7226e4aa66cd50c238473cb3f2248a9dab08190340b604c00, 0x2cf02c00f3463efa914d4048bb91d53aa00003817140458004240464825f148010665d5ea0561c9a9d9385115ea0682dd3597b4a02c07c35430a30a5355ed3da5baa001cd1e8bea01c041995e6660cae86d4444c95ab2863, 0x44f501122454480013704808c5f017332482038a1001520043abd40ac29d9385115ea06a5ed4435473f9253d4488900000e020ccaf3330657436a22264ad59431864b6d89113a270001202317c05ccc92080e284d38a0290, 0x1c0b8a00010901192097c520cca05a2431baa373d65a88bd5384b183f491a77607aed9d13a2400089d8fa2944e00396ef4daf16de7a2744e0000702e280a40b3c0b002120232412f8cc8a122c69cd9dd572dde9b5e2dbcf, 0xc4206191aea55ec9976eefb392e086b30e095a15ebca000958c6cbb75400086ee4554000701f19008b0004d820320114800e4689d13800554ba6b222700059c0702e2801202317c520042f368230f200ba2268cc89800167, 0x5c50148167816ccbabde68babaab22ac4aad39d54201561ade52f54355973ce7be499f740e8079400310aea030bb70f3234825f007010664f2ace4bd66100de5000532958f6d2b69e6a1f4cb89dc30a0180001c0419961e, 0x7946a861568794001ce2906640b9554090901180091d44889c0c00e28059e05a412f9089e54198c22644fdc37940008e8465da1212097c01c04199535ae700c90419000e70240464825f2112264480048ea27c3cc8f1080e, 0x97f080811872ec9d8f8e9605e59c0011d0021194802e0900380833228059dce22444c89f0f621030c8d932ed4528b1e564cc9a864fc524900d39987174ab4ad56786aea534b380023a11824001738891138185dac9957810, 0x1208ea9008c5f1990104ec038172411c07c417e96eafd84e71027ae153b2a6e369a9d00a072b1d3461f2dde8f65f4736307b6f9ea65e78fb392f3e344f929e6da32e5d80011d0901192097c5200b807010665d5cb3bfc, 0x7b3cda2d8e44cbb262f9ce00059c8e84808c904be29005c03808332eae9d8701f105fa5bb2f614dc738813d788a5d88d9318fbd5326216a1a99ee2f4d187cb77a3d97d1cd8c1edbe7a9979e3ece4bcf8d13e4a71b68c0176, 0xd04f5e309ceec01629222400091726d119d1d80e70002ce120232412f8a40177577f85da1040aec25d80017623a120232412f8a401700e020ccbab9027ae61c0c9aa4cf5cee2f4d18673bb29f897200922976000f31374c1, 0x2f8891556a57fc904e7760ab749113e4cc3d885918ba8320029256148af280000e05c5d8a016723a004240464825f148010664cc195a26a5195100a274533b00c18d55ec9976d6897a309ce0003da95a76226000aab52bfe, 0x42ccd29422765787a0e2240005d8b380105ccc9ce3cac99066742458320019904805ca402300123a59cbb4192f8891556a57fc03808757bcd9317a81a0b11862ea0f838cc195d65a5495a0c80048356d13b23c422ea0e000, 0x2ce5db529405548902a1028c2f5ee8e7acfa89d95b9c44c8b2942010020012080e66556de5227c98bd70f6219d1a0122eaa51c2eab2b4a44e0000702e2ec500b391d002120232412f8a40083324490653b0e03e28b017a01, 0x5db5a024000bcc004fe80e3ef9286f6a928c56c2300001ccc995810661a657a82e3ef9286f54428d47cad81995a9d81700001c3f100b32656041985e60027f51650803347c1700001c04199757bcc1201729008c5f00091d, 0x5c0419810dd33d5ca317c48351354d1f033115f5a764b89b92aef4e61b5e5c82715ab5ea5d67d541231b638030475811cc5d2a46d464c96c96cf82a18ef8f06f8df001798fef57c6d8e00c302398ba6d44df23a00157b26, 0x8c066950434dc4078c30545266606760a001262ee83c4b9e73de87d159f74444a89b6a0a4c241be001d60490920016d2c635c1180000e664caef30013fa8980833005c1186f834c3147c0c82e0000399932bbcc004fea26, 0x84047557aedf0a8900000ec3d88406818646ab120aaf64d3af5494d5db598e60003ef92b5495cde09b8bb000d04f5eedf602f8ff8b380001ccc995de60027f5130106604374c85ceae0d0258de8cb1c6394f3c310f90cada, 0x379982b32020068170df01ccacfea2621ba642e7575b41193717d333d8113a0f8bb76a30dc34822662925b001798fef5708cb693717d398d9d993235593aec6a45448ca6ddab7122d79c3d8f44e002f305c3fa03920ea9, 0xd32173ab976814b682325b4dd4a8be9994b8733b0567d5489f20a24c8416230e6254397b301760018db1c30264eac6b42a1001d5c23367bcd76994dbb8ba2455bb8741efa9e8be144ea402da27001cb4273e879e08d48000, 0x6828900000e66403c06f03398002a2508c945d80002e01ccc995de60027f51310dd32173ab8df2ce5daa264a48302aed3f7652b68230954daadd37243c92ea1f13b178f8106f80005c37c07332657798009fd44c0419810d, 0x4588a5ff2da08c18c0cf604dc5622ea0f64689f1b638030c0993da8ddcb5a6fd663200b8001cce40038c68fc020c9b812dd9a95a0cd8c244e000070fc6640419810dd337980085cc940a46f4522ce18cbe21233656061253, 0xd32170be2418c1aa4fbc0aa111f881239032b5c0c25c09037c005e60027f4073324023f12847ed54730fbe4a8eaeff9064f1be00007332657798009fd44c0419810dd32173ab82e1bebd5008fc9d8634bb1cc449c820543e, 0x483c423ec2d0ed2ec6f80001ccc995810660436f30013fa0ba168df09685a3ec755e9c233202e0000041742d01ccc99590dbcc170fececd5522c6faf428d0286f8000020ba16b3221a03995de63fb3b35548b1be89808330, 0x4dc954be8df000038f6a011bf76b410763ef92b885222b9bc13707600037eed6826cf6edfbb66b7803825946652cc90b5e60027f7abc7d5b50b42307600aadd68ba204f81189876000cc807216097a9cf6de60027f7ab97c, 0xa1147c48c0a5b50b4232d400ab45aac2b4dbd8107be16bcc8d12465b9b1c72658da3287f99bb134cfc10f800e5a321e7c8d43e87c003a212a3236522400176b415e60021700764a1bcbd1099461bf0818bdcb2006400015c, 0x44efcb0baa15a2e1b61bf0553560d36f9181a4e8e22700096c7a617542001e43094b60039a2da63ef45d8ed270e3de1fc2fd625dd138006644340732b05c1db4cde6002170fef57bb4fdd9480dd05175b3367b796edc3990, 0x8b609c086188cba65ff43e660e1c7ae17693b2a46b861227d13309a7dd811045c420835d83023ab34aa8dae3e4e1c00072d4caf3df402304fad1e26f40e0f0cfabe524e35c11800eae11a16adabcc7f42e43ee67cd1d8f36, 0x21a0399582e0ed798009fda11c834c85ceaed9e8fc0a87cff96d42d08cb51aaa41c7489c385aab6c26838000eae006f305c3facc88680e6560b83b508a3f0296d21fe40d9d6a42d08cd5520e3a44fcc35a3c44ddbd36b8ad, 0x2a12be9a6ef86a70634cad19a8500069242849c007575b50b4233550ec0010fb3221a0399582e0ec04198699bcc004fed08e401c1eb987033d813b25c3e3861163fece60bd208fc95f115f5b170f21125c9e90e00010fb32, 0xb957245e1c12a500012000c947de56d1a58dc9729d96bb449e96a1433c58f712f40007df25694cc8fd6ed00cb2c49f8821406f2546c0fc95eb18005dad04d9c281f7c95a5392825e2161c0600bb836c2d7a1258e5246c0fc, 0x19b6a0a81498d249c00725a34b1acc653b2d76893db0428678b1ee258c0034ebd98b641f9e6f44cbb6f9b72de7afb39f3e4048ecf6d45fd93c9412e4a3ef2b68d69458cbd327c6ed33b888d587bb58a71468224ed9e8fd2d, 0xe7afb39f3e4db4b1893a764249c066025c947deed46177e28d7a6668a46a861099ce72bcac0fc20e0022da658bfbd39ebeca3fd99ebd6c1480b2682f4001928fb80cca602ecb332b8376b4a68224ed9d0a5afd5ba8c1b9cb, 0xec01da3018562fa7483927e7305b6930a05c000d704024e000adbbf664043251f795a9d80cd1f7fc0a448a12cc80386f5e6002173ab9072db17529b0c41ed05af0c2c0497483800049bd1ecf368b69962fec920fcf36df2d, 0xc94d00073325eba9b880104243bf278259d9a948dea86570ca741aaee2d7470019a3eff82c461add6a38e94ba27091070700017980085c01c04199757d324359832b05c87c381f7c940a7843bf2b72b53b0196cf47c48bfe, 0x208480d52e1b11ec704b020e708838003ef92a90b40020039992f5a5c363886a6424f723d9201c00668fa708300697c8efc9e095ff058adc41f8e907000d00073325ea7df2552e4e14840801a1df93eb755047c41c001f7, 0x236cae57c7b4e0d7591d6eaa08f8838000e0c5da075730a41d6d1f7c94ccb278efbcc1720685a04a1600800e4c51862ea0f7aef717aea642406a194b0e943813b33074b5b991a3eaa0838003dc3ef929a000e664bd753710, 0x41dd28d54b04ed2e4f4a4d35ea183c870000d019900e3727dc082625eb92a694af85a9c25ca0e0001c0fbb40664040072627b99297aea6e208480d0efc9fd5ef302562e61483ada0b90342c05a7af1862ea0f41c6aa7774a, 0x69b49ef9d4a9160fd8d0660d507d14bc8c8fc0aae9d66bc006a5c9f2b674245320000175e60027f4070106647df250de62d768c86821be1c1fae4f9d041c001f7680cc80800e4c59297aea6034f72b8212bcc1c0839b9, 0x1274a9149312a1280dc800bcc006ed3f76cd6f12db86eaed9eddb878ba03594b323fba948382e0b8038081905e4152052da85a119376c3ab7080e8891d923d79b2637e116f431af9d163326c1fb1be5107b23aa13ad289af, 0x48b0b42351f7fc0cc2c20f6462eaa84241ac254003297ef76883de6002170fef5735e9b4dc94612b0296d0464dcadd21e497c5ccf0210312a0000680f20e0baf30013fa0380833209722279e18c758b7551cc5bab5ac571d, 0xa27884f58ba001c8d91e1e3d20008382ebcc004fe80e665410d7a1685a6e4e600020f7980085c3fa03a05111a3e6e40010705d798009fd6640d2ada4135e001995e60027f75290705dd5eed00d8bb6a04a8efc993a23ed04, 0xccaf31fdd4a04120990972475932af5dbd8a935631baaf78bc7c23a0008382ebcc0042e1fda082ea8fc2d81487c00332bcc004feea520e0bbab8efc993a23ed0448b0b42351f7fc0cc2c4618ba83d918ba41c0005d550, 0x4860027b5709b08f8007194d38790700005d798009fd664254e61e941c91726ce812a0010709520e0b80080e020ccbaba1f432858dcada85a1193755035e477c0d8a4a387b10a544a59254aeb4528f8b11f33206b730220e, 0x3ae27e34c13295b3b24a95d68a51d46237621a1ca8a4bd81a0005e60b87f599131236043abd1f7fd0fa052da85ac5da80184871844cdc360a27e9540124090c0045d262c9b779bc2a09af0f621966c8d34302aa91afb0679, 0x146bd051800eafd3710e1ebcc170fe9ec81e2d85c862103cd39cf94b402e400621c3dd5c5b0b717188f00b8c4d4e1c7c8b6001bcc5b8b7000e805b8b7000eb05b0b60018870f5e60b804199219c9dd5e302da85a9ba11f48, 0xc9dc86e8e7acfacc02e1fdc9f7671d326dde6f0a826ba4d87b10a04d00a3ba686862e61744c9981452a349d714706831081a4a2db99898200fbc5cef9ad6188006924382e400332020cc2937576078785cd5469b334df3d9, 0xd0001991311bc0415ec71c9f93861618bb379b1d04b06890f4101924119966862c7006391c35292b638c8688c0d4216862000cc808330eae6164ce2aaa054533dc50d0003410101bd8600c9208cdd5ef33d76644c41a471, 0xcf79f74004659da043573416cec58ff36da4f44365c6ab4d78fae0287ee1c31000d3e1b036000d3e2d85b0007582fc5b00064da0f20f23c856378ce5ef35983b0662d0a28c00010bcd8d80c068605c656f53913000348a6c, 0xa51d84b340ad1947f41721b87da03100066412c6f4732620411f2bd8e393d0ce4e18446f0c5d9eaf79b1d0343fa172798629ac40582c66d0517741b67a3effa1f40a818b6a16b17130c99358a3c3d88591a68aa8cc3b0685, 0xec11a1682e01ccc8f4a41bb287ea864ce3283b0f6210307b19326bed3499027020c4b7676a52c92a575a2947c588f999035b98103500066412c6f47326246c08757bcd8e81a23e57b1c72706299f5a4f3b1730ab341c34e, 0x5c0410fd50c999390cf814a27ae15d62ddcb783620f1362fd37d52f282b6a586c00003b1d010c30ccbabbe2a7bccd670c81491d24693517e00134b5e7c4f8e8cf337dc08c8206c001d5c00907bcc170fed1f814b6937095, 0x448e1825e3a0d9c7513f308b609c640add947d1333ee411810820d70475668d9555c71cc1180020f47ef30013fa170070950d5769fbb66b78d9eddc0a85aca448876eae11968a240970f9995d970ea8536c5d01ab69372d4, 0x2221a800107bcc0042e1fdeaed9c4a823068730a35da7eeca6ddc0a6cd0b4232d4b78e895bad104ec4f02023000255b3907bcc0042e1fd01dd5e8fc0a5b50b4232d40ec9b8355da7eeca406dbb6cc9b448b875a36f1e22a1, 0xdae09d37757bccfb984208c2831ce8cd9d921d800023d0576c35107bcc0042e1fd01cccbabc2d814110c2ea58e49071dc457d69bb7a730dae2b75a287a9785d45b877c58518406c00041c175e60027f407332a086bd0b42d, 0x88b5f415db0209062282cc77368e102c000e05c1dd817e0037a72d20e03af30013facc82205c81408f415db0d5a9639241c77117986d7d6916c13bcf7881543b3df05099b6562f191b801828fc26ca84a800e61ad1e26f4, 0xd63cf36df3d4cbb05f673eeccf91866dac2ee181604bc318ea3f01911046c7e1aa8fbd5233781300e0247d3e25055a8e02c001d5c00ef4e5af65f4265307b6f9b73de78fb39f3e4618fcaf305c3fb02bb361717f17c07332, 0x8817205023d0576c3501030e12e396188fcc5c0c888236400d547dea8fbd1fc66f022e43aef974d6b64712870cdfe8edc72ac1d40002300241c075e63facc8222d70b902b415db0d4040c3f57e5bbd04ab177b3cd8c1be8, 0x3fa1d4bfba848a0cf5a0bae461cb0f62152b1704a800763a7b5ceb2d62fe3586af7e2fc3682637c6f09509d30ea00011e82bb61a883de6002170fe80e6650282202c0ea905273eb62f8ef5282c0000b08380ebcc004feb32, 0xbb212ef30010b9d5c5ce96c7f93327219847203ca0fc0f92dc2b98d0c415c007570020b02306c047a0aed86a02061deb90705d7982e00e664905f5e4f12a2e4012763e3a58178bf001a69228338462e4002da7629b82305c, 0x39cea07beb4542f8d54d52f28ffa1d93111085916075001cd3ab801058b69d8ed208c1b011e82bb61a8081877ae41c175e63fa039990bf0978631d0191106aa333050aec5c4acf3432636404b71f815c0000ec740430c332, 0x136126e2875001d5c0082c08c1b00802330fa0aedbd720f7982e1fd01ccc82b8758402e520db40977672721987d08e3a40c136126e285700015f9a7570020b16d3b1da5cd8360237ae41c175e60b87f407010664c5c3aea5, 0x58b69376f4dae2b6a5c5be5a118360237ae41c175e60b87f4070106641d58b876d4a73b61a66553b287ad51148ffa1d93111085916075000040c3e82bb6f5ef30010b87f4073328402e520db40977672721987d08e3a40c, 0xd808f415db0d4f5c175e60b87f5993170edb0c4ace848a0cc5d7230e4a622e057001d5c0082c5b4c5c11ad74dc1b3415db0d4040c390705d798fe80e66593326a1942c0bc8ec74901862798c21f86365b89500015fab801, 0xeae08f413d7bb661c3506c0581182b8b90eb93326e4e43285a5c82f9009047e6188e830a3330596e635a8062031da41180002061f415db01cccada0024829d8f8e9605e1d4000750afd5c0082c5b49bb7a6d715b52f98046, 0x5c5f39003405c000075dad040b86f0df05c000165e6002170fef5700b0296d02e00176b41146a3e0d016000bcc0042e1fd01dd5c8382305976802e825b46e60504b28c08c000230d5c801600020e0baf30010b803808332, 0x97a6a32eaae98593939aa96ed43108184d09aeaa051001d5fb2a6e04dcb77a3d930716f9b73cdb7cf532bece4bcf8d13e4c2ec30130007f3d5cd03ccd3d87dd688fd5c1c75ebeada4f7813051615b3368e1478868413000, 0x18440582843803a04248490014e65994d2e663e7686c00179b1b0986041a29586a00003808057147c671b5540d015c006210309a135d540ae0001a51fbcc0042e00e1bc7f60542d05c08fabf618407a7ac63a021861995d9, 0x203c61828c28cc14400034a3f7980085c01c378fec0a85a0b811f57ec30816d26e08c12e1f1e9eb18e8086186657662e851b699332721985615d9832bec19e73da0fcfa1a9358a3c429a3404c23161b1022ede05c5295062, 0x20ccb2721985615c901aa9010323313113f1842b8000a3d5c11834eb00386f010c3015e9585700004199219c99d5c11834eb00386f63ac300b800de6408bb78106231ab76780c296e40582c660ae000070de05c004085e6, 0xeb0ccaeca6b0af552da4650ae00024834a3f7980085c01c378fec0a85a0b811f57ec3081995d90960400c0578776d34d465d54af79372747d187b48580d40001a51fbcc0042e00e1bc7f60542d05c08fabf618409ac2484b, 0x9847625b8fc0c6560248000037982be366041a82485106947c2e00e1bc7f60542d05c08fabf618407a7ac63a021861995d9097a6a329646a19a8d54b70ae0001a51fbcc0042e00e1bc7f60542d05c08fabf618401ab8c9e9, 0x30fd5c11834eb18eaec84b05d93327219f032023a0fc96e63431057031bbd76cb3ac69640c000e46b6174d620ae000070dec740430c332bb212c1a02e0477980085c3fbd5e8fc0a87d0b7b0c20092144357190af6d327350, 0x4c0baf305c01c041997573eec5a8d10d660cae3070885a11a56c200929d80c8510000b68f83409200011de6002170fe80e020ccbab8dec30125eb8880311f6da42d08dd845c818000040070dec301240c9aa664cc341051, 0x665d5c2b84485a11a1007509215c000184820b811de6002170fe80e020ccbabe9ad54af42bc0a0898ee3ef650a84088693111047d6b9b43e39cd00a072b159fa5f5deb815c0033248ba6babc2dec32e42b80003090400823, 0x85a119e95bb4b70815f26d78867c1a04de66ec761f367d098c00800bb5a0994891daede4138c82083a0268c722c13400001046098175e63fa039990184821442205785b937274b90300000c24100208c1302ebcc170fe80e, 0x6d44df14bfe1bc11204db02c6134003fc0bc08c1d02e08c000d71e6de9b5c1382e000004fe0f48e47df250de0e1659fae4f3211d4868230005f390034030002f37570021701182e04c062ed3f76520b3413667fed9ede2da, 0x2001039ca13df0fa85083b0ae1340023f129769fbb66d04ca7c9de30de2bd153860a215c006f58821440002ebb5174008f4058ffc236fed04ca41a0916cefddb31fce5af64b6f8c7d060d32839e79c962fdaab6db6b648a4, 0x3649e9f2809000004fe0f48e408cfbe4a1bcd02cb0147eb93d80b3a8ea434666eaa4c964268000027f07a02e09b1c8fbe4a1bc84da0596200fd7278248ea3301200005d76a2e8011e80b1ff846dfda0994834122d9c26ed3, 0xd68f137a6d78b609f96e4a3ef991fadda7ee84f41366208235acb67b603a1e762fb5e31c04cd995bb24e400900194eed00b01802804e55caf90b2f660cc59d9b3ddc6cd6c13ce77cf3a85ec9f475ab9f6b6bc7d8f11e2be3, 0x42794c8d64fdc4188003b20d41a80069933a672ff86a0007df2551ad280277a6d78b609f9826ed93b28f22df4cc7d1043ce24593f4cee223561eed3f7eda057143663855b2e529c3820283100001c0565dcbd50602800730, 0xc9565b2780e02a0974ce9a385b8a4946401436c6ce2b0e200358e4a3ee7ab4a5e6eaecc8fee8430c7869616848afcb0bb7c3ab276bba7e0e00037b3c90d800004f30d68f137a6d78b609d3764a3ef468314d920af686386a, 0xd48a265288d00070a49736c947dfab7459b4971534aa12a000fbe4ac9e9b812cad48a3336a31761d1d6b28f411a001e43180ec0031400e02b65b9b025c947dc38cad1989d80bb636ce1d66862b4e41c4006915361d4001f7, 0x1463404a8004dc097251f7a894bdb39999a1d82f537414600012e4a8c92f4708e3c80260007576f874df9095001ac79b26ec947df14d9602a03b1464f0e269cef98ec5c7803b62b2a62374ce9a37fb89eb8506ce256574d3]
private def sub_c_0_6 : List Nat := [0x6e871851cda1720016f2d814628c00647d1ac11665751460013764a3eec5d87095018cc81b8d81f9aa44a80062fc439b26e04b928fbe4fd4b2b5228cc4e11d6746a96563f27618d12a3d3b1e3dc7c260e79e3c86e78e8640, 0x3ef2b6678cc4ec172302868402501681966006f6381b000094fb850173612316e7da96145c8000a1c4012e4a3ee0332980bc25705092c7bb595c6c0fc293a095ae4295ed9ed865e86b6bd62e6027398b6a663383996e4211, 0xb61a9ad7ac5daa4e645f56d492b85c800e669b8d731fdb21b39a3d1762649e5eb0e75cd931be2e77c9761a0974d914113e70e074b58ec176a097251f712a2e599010037b9ce14928c83607e4af03600008332bcc6b812e4a, 0x66579814825c947de5705c841a816ca7622ba592b0bf000041995e6052097251f72623607e6a695fb577390195b33e302760b8c1543420d41a0829c6635414c0071004b928fb850b0e03329a12bb4fdd63e826cc3607e367, 0x6ce004fbe4a1bcd0314d96b92fd540b6a0c4ec40dd6a0a60039a73304a9b9d89ae63fb679b1920d8f4758eb04c6f2f60f3ae77b0df164576bc95048223a4e99f387011bc404a81b173798298bf50c9363147931a06c00010, 0x3f81131481402372ae4b6ab541c136a42e5bbd36b85d7d01c0000011e87f022015ee18a314dd9d49a7537034ede6074c9c237f938054628faa70998ef26bcc375e2d8e8ec58f8ba465cd9e8b231b321dd1a400e0002ed682, 0x6cefddb345d6527f0236fe049a7426ea40a61c006596b836c2d7f56c3012f1d3788fd7f88d8fc2939e9bbd2a8706a9af4b7bdd0d5b2c3abded68120000023d2ed45d058ffc236fe049a7426ea40a7a0994834122d9dfbb66, 0xe7fe4dbc794b5f4460f84437f8a426800bb5174008f4058ffc1d6fed480912669d4dda09b3bf76cc7f2314bb1b165b14014b9572540a9c303a67277308faec477f36dd6366a16f7df0ca1278460000047a02c7fe172ed682, 0x58ffc1d6fed480912669d4dda0994ab76ce11826f2dde9cc36beb48b609c56bcfc08f102ea66a96f8ad55b6d958bd54b6a20bb825e3ce07b83cef04600176a2eefe0489334ea6ed04ca55b8011e80b1ff85c6ce7f39a3ea, 0xdaf16c1382904b364ad1057fafb063adf7dc84d46ec3ca6efc66091d0525b90f4f0a779808276032481981aa8cd2c19eb0599f5858b809000f5cfbe4aca793f4a11a62fa8f716a97ba3f00c8374f18f829800bb5174008f4, 0x8c7dd09b400a7ccf9a3b1036909f53d1e6cfa1f86b4e7e8579aef9e740f392f93d93924379b66f018b03a099a1229ad2146e64eef2046000ec891862001bd36b8098b609f026ca4cc14c0064a3ee18a56809e61ad1e26f4, 0x1802ecb612caf7072165ecc198b3ce826cf6bdfbb66b6084f99e4a3eea9e56870d9449f4e88d4909b9d8b1ed866d904895001a7f5c08d001a4523070001a7537024bb5a0994ab70023d0163ff0b8d9dfbb668ba7f01d6fe, 0x634c76291b60031401597602a10a8335418e950bf001ad392e93763cdb99a6ebb4fddb36826527dda001b42a255f43f0e6bbe7649b60c4825dc214b2d72838a741723305c800e4b928fbcada5a7045c800cc976a2ebf5, 0x8803005e12b836c2d7919caecdf2165ecc198b3cb78f26ff2c618106707c26800d3aec79b2637d00047a024498119215dad04ca55bf347a22e53702c7fed9dfbb663f98a40ae28b95727ab1976a8a745f8db09b3b1fe04d, 0x7e00047a02c7fe092ed682652adf9a3eae7ef44233677eed98fe5b0b5eb149cc9d8eb180b08bf0000047a69d04893023242bb5a0994ab7e68f445c82c7fefab9feb4763cd93705c6cefddb345d3f8f8df02637d0495d304d, 0x23d34e824498119215dad04ca55bf347a22e75a725058ffdf573fd26ec799a6e6cefddb31fc09a825d31b6df2769f80bf0898a6e55c9736b84a9ca509a00026a0974da75d8a6e485ad392e9336dbe5da9287a676b58f33, 0x196c052919e12db20fdc824471a5e4c0506118005dad04d9edb5aa7eed9a2ee29c51729b536ccf2386f00e1001769fbb66b5cd69c4df0bece5dc561ac10df870800c9129c5f800d3a1377bef811693c26800dec22c45800, 0xac6ce85f800bb5a09b3bf76cd6c2d7dfe5feddebe2c5585b28268000480047a02c7fe172ed6826cefddb33293f9a755ba6e49811826f2dde9cc36beb48b609c56e047881753354b7c56aadb0bfc5eaa482ac979c84c70844, 0x8c002ed6826cf174163297ee004fe0f47fe170120464aa17ae5efee67cd369900081ce5f7a3f427b277c3a3da4fab7c8a1415e4deb0b40761bef7364564d971c30109a1110d0bfc53726301338fd188b9024001a6b4cea5, 0x72d86c69000d05b4f9cebd25d1777f21aeae7379a3de7d49134310047fa74206f7da4d9daf06f55b8785a0df3d47f117a2af2d14d883dbc0c34969090aeaba87d6508ec3480040aca5b94680f43f156e04f601be000020df, 0x47f833070bb46ee686f8df001bd6220df00176b41367b92fddb35cac5165b14f34049174163290027f07a3b1643a74ae3e6da6400206bd815bf9f7e9326c2842e36a7880d3c98e13763486bdee616d91bdf67bd97e1c5b8a, 0x2001039c9cd7dfa4d1f936df0e8f693de7d5be5e2034142828691bbba5e4deb0d71680ec378d3bdcd9159365c70c04268df1c76dae245760ce0b920b60cb69ea533ea844450b0d2000daad530b6f76eaf638b71582871800, 0xde972decf8c7d00d38dc72e6c60f9ea65073bc048eb18bf6aadb0e12da6ef64b786d412f1d2f3796393c9e0c9971f98698d1f983ab939a048002ed45d0020b01268208c017c86fe1e87f20505cd3ad9dfbb66653ccf9a6d3, 0x712da715df06d4e29cbdec20e00000824c823d0fe6530301124c30102a0d38dc72bb3d930c3265911f40bdbe21a7a45d0e800194da03f5234348000013f83d2ed3f76520b34145d6ccd9c1204600b02bc869d0b9bf86972d, 0x9303a157a41602057bd81721a3bd41916ab62ff4d64edd62fc002765072e48b000c8326157a4103194d9351f88bd3f1df54d35de88a800049904008f43f994c0c044cb18870f46cc518a6057900b918e2ee62dfdcb31739a, 0x4126411e8060691fcca61124c301cb18870f1071d095557a4164cce85fd4205aab2051150b918c5f800c9993ebcaea22a00012018ca6004fe0f40883a12090722a2fc2b650c9f1f483800049904008f43f994c0c044, 0x23d0fe024ca79040c0d20883a24c2416022ff4d2458c0a04868ef4fec9693024000093208011e8060691fcca61124c0e855e9045ff7a20f1f7260bf000004126411e8060691fcca61124c3011d0abd20f7aac71834c907, 0x8e3b84868efdccaabb5569dd641c000011a590729e9a48a2fc77c601a12e5208341d11b2386fd17e0034d001d543a07400045012e398e800194d22e9a00234b2082496333cf50d0e361123024193043576a7f64b4985f800, 0x8c1a672747d75646a4c6e78c52ec6c115000abf7522323d1dc8d00020e9045f8011a59072982421a454f56a40895864c33a55fde88a800ca63308690717e004690243f1493b533a55fba88a80017e00469653049c6eecf64, 0xe862c713db617c48c00638c6d5a102af09da0b95611f0010d574cdc23a000009151a009329641930503299f820e9045f8d2a489c25dea7d5151224e2103a4fd3b480152894f4d9ca265348d00020e9045f8011a590729915, 0xd4ecaf79652a88090a03aac712b8fc6e61a47a68fb277fd08205f6084447c9291f0007b0a6d2724a00031b67c718d88fab14aabc032d2b3e096b672c413e2aef393e90c48d7592523e0039a040e73e477c5a229e4940006b, 0xaf29488e800c912ac8e80004841d2080122a342576521a590729c987545008d6996572e5384bbd4e4770f01d27e9d914b309005d3108a944a47c93f702340007a652acb3b1009270019064c0011a041d20e53d332e5384bb, 0x27c00000ee67fd02c8f93f4ecfa64013b0018870f63dc7ce35af623728e3f10390c80cce30c346e0dfef211f000007733fe2e77746865246b8a40ae288d84fd3b3e93dc8091b6fd818d8e9409f34ed297da6e184bac8ed27, 0x22a34083a41ca7a665c8bf234abc124ae5dbe1710e1e3f1b9aeec772e7c13290d2c82409ff76023a4eca062902b8a23613f4eccc1f4efd8199e44ca7113f17610c661844f975b0f4dd4a0d391d001372bc9d7310f327711c, 0x1aa003244a1294001ebc454344f80051324a474000013d43423e91a00041d208bf00234b2982422b948686e63f046957ddd8ee88c8eeeaab6c988a800ca60048aee61a041d208d2d332e48ee821531853b277c7a47400001, 0x4dd745ebe82ca452ba7e7ac5850373f4696a5629802129400056d4b04f6c5bc1c7b67b24640e56492f2f19442940001726e7afa0b29915c983bc83a4117e00469409840d5628058b6fd023094a1366fc544bb8010a2038d5, 0x4ec8b34b1ed27c00000e5204841d20caeca6457260ef17e34aeef048ee88cb9e9bab71270f62123a7a44093e4dc6906abebde9b5e2d8552952e4a78d50002a790a764ef8f4a7800de994c008d220e4541224195c7a49f6d7, 0xd51bc8a500000394b29915c9841d208d2c823564c2f5295c88a1270d51bc86a800048007296411ab260a0638c6d94c8ae4c20e9045f8d28938840e81a27e4f8549e964e476752253e0815d4d2b3545280010748200469653, 0x1ab1823e93e931b9e314bb1b02fc002af4473aa3b91e27c000121074832bb29915c982fc008d2c839486aaafc6d8e24c2f528052a24e2103a0689f93e1527a593ab124a4752ad1644abc0f83a9a566a86a800ca5c88a1270, 0x4625280011588a4f80002e22a00098ae5dcc41c001f7c946406900004800729e411a441d209151df9308d4ae17fa665cc60ca43540ac6c22dbf40b858204ff85f8005eacad385281aa00329915c983bc83a4117e00469641, 0x2a3cc0b30002a200c0180022acb8b2000803028559560005476b955001a74a88000020b00c0bfcb394f736ad21a3bf518d28e5a9520e3b204221eb8541998f40aa8426241de554042da9c2e13edc42e8ac033e461cb10c46, 0x507501f593ede85562d8550616c6d9b78060002ed65319843477ab40020605feadcb3a8f52ee61a51c920e3b26a0723315620430c446f4507500b20032aa5983ca8dd95ad3390c8788f69f632a06184c180002a21e43c800, 0x1100c3a7e7a26234c83f4642da9ea13eb27dbd0619552cd16c138ad0ab52c7c2a42958fb219cf1c519018000002070cd94a000545370c30000041601817f96729ee6d5a43477ea31a51cb52a41c76408443d70a8332d494a, 0xb51636594784a22200000c02a85b1e8881527a45d5134618840e9ec29abb53fd391100010b088869a08f4d1346188575292a4a220002840b8f28440000020b32981821a3bc666e617f96756ea3d4a34a39241c76409ebdd1, 0x1f03e000115da63e00015100a3880000c02a4c400ee61107ab2c8d211000140c62dce34800001019b987781511161c220880000300a931003b98660ef21a0c356ea3d4a348c841f81441d0b6a7a85000445da72204d7562d, 0x492d437efe9b89fc9d69a1037bb7504708e0034f84708e003abd04675499025b271c2060891710200040882c12204006f6104208001eaf2c7f32ccd11214db75a51aea5a000115e725900011520040000115b965580078c, 0x8e71f9b79fccb3c825a81302dc0c2380008f7e82380001805498801dcc3307790d060220be5da7eeca5c881302da0a2e8461c43e0ab734200591f7936d7afab282ea2d102a3f2163dba9d00a3046b509c76a36741fdfe1a3, 0x1983bc86dda08e0051288202804444082000004fe1eacb2c4316cb138424268f964465a375b3a5bd5a68b6ea3eeba8d198f4b38625c5b25dd1504400008e4d4988de097200410000020300aee626211c1a0de0978eb8d9f6, 0xb3850d91c383360008a9432860008a8f11e2000a011b1f9dba9518700011c0090d1de333731351042238dc7230dab50c8241214937581426212e3f0820000063a472ee0618000013ef928023f5c9fb881256995da9044000, 0x8e53cc7a65231ab58c3c649d702c711366464021c143286000239749b176a2e88201765ae0e12caf90b2f660cc59e73d0011bdc6f0c63a097a09b3bf70680c3b86ad04861e3f4933ed02f294b58c9bb8711361f03c48010f, 0x2860006f618c7412e3f1862363f090101a54618000011056586f71b08f8631d04b9b050c9fc728fdab4c382428600023882b828c8ba4d8bb517405d96c2595f2165ecc198b3ce7a00237b8de18c7412f413677ee0d01819b, 0xbc79f1c3db6265b2648b688be99441000b2c030d51741859ccce00000237b8db10c318e825c803ec8a6399202972d56b2dde051e86e91ea5666c00001ca44fca048030c00000882b2c37b8d84b08e50cc30f4ca44fca0480, 0xcb3ab44447210400023830003769fbb29d05175b336710402ecb612b836c2d78de0978eb2be18e3790b2f660cc59e73d3776f050cfe65944a88cc319b1f8540a49872812d480f18339bbe1ac0cee01a57db60bded69afc3a, 0x2b4000a881b036001d919f33e001e8bb424c67c0015163e674000c30f264b9a9437d05700015176250c000821104c909956200220000016807dc415faca62ff3210dc9fb889900022a5704400000220b2981817e43477ee6, 0x62e7df25694d929b814e29b2c0571464fd4bb8a5690d4ed1d40b8f442aee0389a731d5977da020e2000a8be333e000a88090120007c3ccd93cd4c93e8d9450cfa76d2ba000148792b8674a1ec933e568316b17d0575a001b, 0xc9faae3a90d032003519f7c95a500c80c06e3607e6a903200388495d467df2569404b93f52ee295a43595a708eb513790fc06f8f84c1ab39ea280c9990f1d8230efe8ba0640063d0539284c4bd7709dd0af2113000351e9d, 0x22084415a1860a4fbdfa6804caed2132bba0804ab7e67cd0a1a42036f475a3e87e1c979aef9e74254db3f641267c0c8240a12b84c6a4012000a88b9130000fbe4ad29b279b69d4dcc5f51871e20064684ced4c3f01b80c, 0x3753fc69ab643444000003ab751ea508e0709a8cc1de434415fac82060cc019930abd769cb966374f7a7fa80c9bbd2bd8f87c50c8171747a40d80008e4d466082bf4004989078c9a9c0c800104024be046bb5a0804800, 0xc5b6a2c6cc58f09444400003776a2ee82003ab751ea508e070186e68144d4660ef21a20afd19083e0640a0113978b6d458d8f09456c4c59649646e9ef4fe2217547cdc95410c85c6473a2f0606cf2178198190004542f05e, 0x504ac8556381028d59d71e1733ab0f69a20f3704080022abac838002de5b0b5e201720008a84012a0008a9cd03600000ee61983bc86882bf5ab751ea5036fdc0c8e22ac4009b722a8022088a1603200351ead028044e5a7f, 0xd3b72e05840d92e8cb904000176a2ee82652fdc0c8240600077340a1983bc86882bf411c988448fc3890b1edd4e8047c15696bcd0801640362577bef8507a4c9b3de7d4e9dd1bc4ca1c8bb73fc0ff5277f06f3664eaf7364, 0x172c557341540005f82c84009257629bb5a09b3dc97378a22ef60dfcca65d840a51525010911549b81735531cade77beab22a43c884000176b41367b938a594af363372f690aa00176b41367b938a41607734ef313711c, 0xd32ffbb06fe003180686520a0ca41276f95d0808b0405387b89913a5e772f9a791583692058772d8002ed45ddfda099482ee60adf9a7917d4f842d93a001769fbb66b958a14e2f2d04d9ee4e290ec2ab61f3053aec79b132, 0x158e1ccc8bd001cba1c9990003bc2cbfe3300005fb29bb5a081a0918ba434166997fdd837f0018c0141b3bf76cde3f96ef47b25b5f42f3e7a996ba45f189368c7000c522feed6826cf725cd815660fddb35cac511748682c, 0xca41405f82417abd5958d5a512e71d5e117a0005fdda8ba434166997fdd837f024003180681f80a1a09b3b297ef8a40adc90344fdcd96c4db7841a471122af63a1748026393702e485bd36b8bd8b62b464198d9325ed51dd, 0xbb5a0994dcb5e7cd3c8da41aa0005f82c0024374cc601a0140120bd401786104b1bb5175ff760dfd949959404e0eaa5def2d4e76e0593f0c7201129749d90041d06b4ab72c32f91c4af845589cc1a2ac0000121ba66300d0, 0x4ece6c201ee264a706a87731d02c8e02eb97b4c2000005dcc1d8f367d03643602e000ec9a998e001c95fbdda5e5787413291aa9b8177302d8adc1d3b1484826b2e9336c95d8f0d50000b9aaec3e60add2c734f23644b6000, 0x455798bd000544ed0ab000f307c16605c50f9af36d923643b800e4863a0591c05c3e0280002a20b81700017f76b413677eed9a2e82c0480074c90d8c0ff8286521a1d837f0bd40133e58de18402af14815c5172ae4b30, 0xe682545087f7d41bd595ee1aa0008aa221aa000619662866ff9b4621b20bb64f3505c000a31ee0a0e6eed45dd04ca5554091abbf84dc0b0ee54b64c5fe69bdf7c6f91562f4cc1997d4f281d8500004550d19900045560998, 0xa765c83f8b4a506639240b1aa0008a8aa154000a34200492bacb1f808176b41367b92fddb35ca0298a3148018ba4c94e050ca4ff140efed340b87c0d50a0002ed45d7f9bf800b3a28da09b3b297ee2f4cc8d52adaf7753ef, 0xa0000f52233f0c437251623d2186b0faa4e6bc00596c52007293fc503bf8df9ae000547619a40012ef149a7b2c09000ef2a50a05fe1bfdfc4c8003f7bb4bcb14366b94e6b41367b938a4a31561544000d8957dfa4dd3ba3, 0xbe4ab06a800c5376b41367b92e6f143f76cd729cd5960800440a02400251a2e9f895d081882f20a12ec6a8c334e7776493240418c3b40b3483f79b2a94c716df8734485be7499ae555563c88b4dfd470dfa2335fe1243118, 0x2b8a47e9c237e0287e8008ba7a8008d0814355fe6fe18610341460c763bc6641fb1b8b69309be1cbba10a5155862a62cb23b8bab0c8fd000007520d03d41001245dd05a96d4460c763bc665619b907ec6e2d066bab87679, 0x74ee8f7c8d51faf589957f0fe2d2b2998e4918a0597205c001702e2d944c8001154143f400115632354001ea0023420527fc5165b14c5d1aace9fe6fe1fa7b94e47e0ee0b899c6005c0022e9ea002342055961aaff37f0c3, 0x747be47e8d52fcf5899050affa92a01f8121bac40800e68593690d512ae8c0dba7deee6c120b40ff38ccc1728fc1400002400251aed6826cefddb3629c5005008dcab92e68281ea1a1a920502e2ac4000df3312afbd1ff36, 0x6bd7b9b2def6b42046c1498750d4c516b977c38998008fd18b538810000644081817e064000190480c000ee68143307790d1057eaed3f7653a09b33671038a71401405d72ae48e273455b99f342005904aef747e4db693ea, 0xa54970d9800ca776ae0d96016a67863e9968bb87d2ea8a86bc004649765d0179ae001706cb00b1b046c7e150292503522834ff6a2b298d5acb765ef0e3545d0611ff3d74a919cb62028123e198001a0800e52814ff21c67c, 0xbb5a09b3daf8ba02ecb5c1c2595f2165ecc198b3cb787eed9ad8377cf4ca4009333302046813fbbac41d54ae35da9f546ef86a25e401275906be941b3e052d1f4a511ac7be3d081000637546a7b82cc8066ee5bd4a3b7206, 0x1f03c4ab10f26fccf9a1002c9bddd1e9347e4db696f97883f5eb1338146bf521b4ac35dc3f933000b0962eca3680022ee79cf46bc3fbfcbc99f1ad1b58743587d4b435e002825242e06bc006521a14129217026600012653, 0x1c4f32ed6826cf6bdfbb66653cb77a0a52aa5988c82779e3235a6b583f81048bc47beee43550443c6bc0015123246400019ca7769fbb66b6002c23d96b8384b2be42cbd983313778bb9e741367b5e20afd030002090408e2, 0x47fb49eb0fd37800000933d4606729dda8ba02c23d96b8384b2be42cbd98331679d04d9ed7bf76cd6c194882bf40c07c2b71c45749c9af286909d3736d68824c00cd33e98df4336dc46e419c1f19a000a8aa5372003298f8, 0x26e6f3648f4603028ae1560bdccf9a1002c9bddd1c3847fb49f56f96bc3f6f73d66caac8268190004542684d00176a2ee7926fb24de0c30f21b39a9437d06f0001510d81b0005da8bb9e49b90f1e255ab0f34200591d19b4, 0x20672c9fc3d56c09113c9635dc6722f9bc4cc006bbe4b769fbb661216c0912c29637f9248cd001bd76004d000208238300020672980bb2d84ae0dda7eeca72be828bad9b21367b6197ad7e60cc59e73d378267ab7518cd, 0xd04d9f99b668ba0040ce593f87aafd030266434666e4a872c4e51c8aef6aa27a2f57dbf82bf942b80004117c012388ab10047e255d1f342c9b487ebd6d95aef92bef7d4135edef977aca4bf3a6036e9def6bde67769fbb66, 0x36e9def6bd7ee4db99dda6cd1747c001033964fe1eabf54b0f0d2119c02ed8122bfc4f26f6792e08bc87eebaee6f0000822f8024711562008fc4aba3e68593690fd7adb2b5df257defa826bdbd26f137c81b74efdc9b5da, 0xda43f5eb6cad77c95f7bea09ba4de26f97ee4db99dda6cc0040ce593f87aafd10d199e5b72543963bace56366c0bb95857c3780004117c012388ab10047e255d1f342c9b487ebd6d95aef92bef7d4135edef977aca4bf3a6, 0xdd7514670001045f0048e22ac4011f895747cd0b26d21faf5b656bbe4afbdf504d7b6ca4bf01b74ef7b5eddad04d9c00819cb27f0f55fa060570de12296233a6f22d07714cae000378208be0091c45588023f12ae8f9a164, 0xa87506589c809a000048193d4004fe6591045f071156e68591ef3ea036e9c8023f12ae8f690fd7adb286695cd77c95f784d7b7be5deb292fce9b5ebf726d76b413676cc3e2fd00bb604889993c9637fc6710fbfd378b822d, 0xcbd9833167921f503b733a2e345bcc1ed4032d467000bb4fddb30cc19f6c0668001045f0048e22ac4011f895747cd0b26d21faf580dba77d4f79fb9367df76b413676cc0040ce593f87aafd6ca09baef928cd2b8338868cc, 0x8e4d4008090328972c9fc3d44c77382f9012d5008cf000004048193f87ab2c8822f8388ab10047ee984aba3e68593690fd7ac06dd384d329c9466cb17ee4daed6826cf1747c04744b7e805d96c25706d7a23caec40afe42, 0x20240c9fc3d59644117c1c45588023f74c255d1f342c9b487ebd6036e9c26994e4a33658dfaa58fbf7cddad04d9f99bf76cc43773796dc833f1401402372ae48aa264e6911968dd6ce98862dafebaa8b22a3470e826800, 0x403c0a4022930c8b09014b8c53b8ce2d89711e92c8ce000006b2d28ee07b417a06240334000091045f0715da7eeca4ab366e68400b23efd268fdf53c474c5f86b84d1de3ced804d00000404819cb27f0f50ce12013426800, 0x1a53425e6266000268010120672c9ea1057e85f82e75411d129fc55450005dc1446c40670cfd510d466eee1e72d128922000807814804528b09014ba569646ec7a1e600000c6235c4fc67800b82c400594023c6a1a78cd, 0x86bd28a81496f0972ff1878459e9bb9010d39f17dc3a6c0d6af78090000072c8bfbb51777f76eca5a09b39ea7544cd129fc1a433c05dc1b5fa9f54435e9488d9d3106f120114a2c5b17f8a58f3cf54ab3e70c8743fd750d2, 0xbb51740580cb2d70709657c8597b30662cf3a09b3dafbf6ca40492e26fb277c45f0320000083008e20afd0090327a8fe65944a136100bfbb4fdc176828bad99d536724594bb73fcdfc3486c0fc2632d405dc1b616bcce6ef, 0x9a0000482521a3bc660905697687168208fbc4f0d5dbf4134000eabb5a087c04708e0008a8eb08e00066653bb4fdf413666cf6c2d7dfbe4a065e60f823259904a42286e9b4993936dbe045830032000a8a4f06000066653, 0x653a0885f8cd3a13813c5b25e411f7bee650999468eb0017b6ed3f74dba0994a421f0590976bd1040000482509a0332980bb2d84ae0dda7eeca471657d051747c6426ce4bb2f5afd63980dde627899e75a69326e40364c5f, 0xd63cf36df3d4ca65b60bf3780fb22feda25042364cd37b08bad7139b5f650779ae0004555415c000455ec94b0017b6ed3f74dbd04239224844d40015119448800329de9b5f2d8278b6792188cad92f78828ca000426ed3f7, 0x6b50e8e380015e2d3c99c60003aaed682652fdfa08eb2162447c19d484fa9e8e931d9ac724979e74ee32290c37800004ded1046b86192235c000048821d7bd396935bdb769fba6d789a09b3b66653964fe0f82965709745b, 0xc8afc08306f3a4088d25ee7cf53db22f13eb8e20190163b1ec612e68df7128807531d838c7000d3d87dd6b7839229a160a600176a2eefed04d9dfbb660120946c0fc2632d6e0db0b5f0d4b89496f03aeff1c6cf4ddef267c, 0xd69ad47654b79c721e23df552fd01154d0fb4486246d88421062000740210420002a2998e4000e686f0129eda1a25cb88eabb51777f6826cefdd79366653d05ac19d286909f53d1e6dad076725d63be3249e414dce9e59c6, 0x31e966935b25dd15062000cb2024998eabb431006391026058868ef198ba8b40c40000272c93308e6f0755dad04d9cf5358840ff1fbaf26ccca7a0baaca47f012a25edc71cb8cbb3da25e8698ee5bbd0aa96604e2b4d23e8, 0x1802ecb612b83769fbb29cafa0a2eb66c84d9ed865eb5f983316792d04677a209e6850dd36d22723b37c0c40012e6a015e2d00032c9fc3d4024d71331883aacb014023768868ef199e5848168446ce98862da2dba9751a3, 0xe7af036def47d84a1fd0ef1e4332ff8f10003e0788cc00020861922188000048253d4312f37576647f4868ef199b911e4b17f8134c75fa105d387584d0007a899c206b0638001ea0127f32c84d35c31099aaa1d5d04de047, 0x86efdd94dde37642de278a1974809100002a8655ee28c9993e685edb937295d1979ec4880064dc983cb902b4f143c80064dc99769fbb29d046ec85bc4f1432e900f2000026f68c410452f969832b9ac6ed3f74daf10cb45b, 0x9db5f9ea65f18fb22ff3ed92f936d0f2c9f342f6dda7efa09b310b24471c7900042de075563dc7c4d2e86fa2ae6b95f91b8f671c0069247a6b80064dc98f64c1f3c8b7bd132edbe6dcb79ebece7cf936d45fd63a77c6122, 0xb88e29c5e0f244172138420c916c320001f91b6de863164ebc91000c9d9372612295a3cb902b4f143c80064dc9d930914adbb4017413d96ce3c879000c9d7b6ed6826ce3c9eca6e1944880064cde9cb79b1838b7ac79e6db, 0x2b8a2e521966065d97d0d00a00195e15df404c0b256e07488e3800c9d9372672086f7b55a2b9545c572844842ccafcb651c7b8f8d2efac3d8840ea5631ae34dbd223e5c0998a677bb2cf7f3676bc9fe2ee233f0e5310390, 0xc303c1f800eb24372764dc980540701402286598715b1b39e67a5c5b1dc3bcb3f1e8c064d33aa56463c30640003cb266f4e5a192ed3f7652017413667b3bc79b1838b7d6758f3cdb7cf5329bb7d95b1e273e196f936d1c7, 0x1960008ab0c1940008a8640c8001d947f0c80008a83f0c2001d939907e00079005c9f7b6ed68207e42de678c195a7402800c9d9372675921a1910b32bdf40fc08013aaee440b796e2b6356b2dda1133f293018d15e42e0fa, 0x29716d32c5fd9260cae6b1bb4fdd36bc432dcf5e06f47d8421f9e826ced9a2e8f81d7cb594935bf413412d5db280c89c937b619e77f005e9c184324cf87632865e1ebed7cb16d8d16f03c5b800e5c32c658001244a9af41e, 0x39800338138210000a8ed91e40000c809ca63a8848ef1963c4004ada41a64658000137b6fd135104312ed3f7de83aca595c4dbcda2d983789cf758996780fb3581081e35745b8ca16e00122a470e17f06500001220af68c4, 0x6022cdb600bfc601bbdda8bb9e59900b7ee2ac5b81909a02412cad30276a78ce8675ba8ee259409498ed0009d5461599dc00050c61a42d69c97499b6c017f8c037766402f521cddd7080e35143b4000a8b5539a000a8ecb, 0x485ad392e9336c2ac5b81909a095995c1bfd8033ce7a6ee600ed05883f0ecc09dc7f81f4f0f939e3cff524ae3b4001fbdda33bcd3293fc0fb0e0e335e559792c735a23068e1d1e10014527403c3b8000a18c3485ad392e93, 0x3cc420002ca385769fbb66e8b34da25ba6d8706e4cbd1a6798004ae8401739fbfcf2678c00143e6c908ee451d4878400143e69b4a5742039a1739ff933b8002ed45d06022f7b908a0da8004943e69b48760f27d04389c0c3, 0x3b40001808bdee50c793e803202487108ca6ad0779080000c045ef721141b50009287cd3690ec1e4fa087138e6630d216b4e4ba4cdb2093484b79a9cce6c2dc0c84dbb4fddb31da1df93e56d2dd34b28f0ce83c714541ee6, 0x21b6ab999a41e4fa0e60abe6d174269e19d078d5f344dfd6e8e09e695f0843189bc5183098ee84a07024484508a00069e29b92a74f3000e6650c61a42d69c97498301166d9049a41e4fa04a736bb51777f3ed510af9bd1cd, 0xbb4d980c84d04a422d55af21a3bf278cb95b4b74d1ca9e50f0ed7943c21167411308a0005b809287cd3690f16523b01808bdee4b6d7e4f128094cebd10da90b49bf725eee12043c0323be56e9ad69769b30c3e4a6d904d2d, 0x57c1fc28c2070ca33c9913000d9ed54b951378daf35f5d987afa42652d2c884000585a69b141f0661b40019de68f441808b0da90b498b71e2ca404bf725eee120143da43b3998c3d69c94db209349bdc968f27d1cd5e5894, 0x4a1b48464ee9dc8a82abe0c444fabeebc6c4c5b02eeaf81b400676c6d8dd582b1d9c4c40010de682dc78ddad04ca5fb81922793a5ca89b1978d5f06ff267008980016e3c5fbe45013a4dda90c129769b301909a097914fb]
private def sub_c_0_7 : List Nat := [0xbe3381751130016a88684d012097276a5a0aaf88400016e3c6ed6826cfccca18c308bac4f23cbdf090b5a734c93ce8831a4412e99fbe45013a4dda90ce4a0880cb6621b50c9cdaa2783bc65f3633af45f39f53a425369329, 0xdf090b5a734c93ce8831a4412e9b9b19d7a3917928227ce7d5fb809d26ed4863f0128d9db345d652064868ef19750c9e139b541b453679dfcfb5c3ad16bc4225c8d122728f16e21c464c41100072853b1013100030cc5adb, 0x1d61341286d670ff0f11af28c420003b25341b400151c5e114001510500a0000c316e3c6ed6826cefddb3733e68908a1eb408bac724ef83c9ce9e5906348825d3022b5f6c09c822001ccca18c316e3c6ed68208bac4f23cb, 0xc5bbad5614e1e0003244a229c00078ddad04064048256b00b656913262000a8960226002ed45dde855796be8652025fb82725e411f71c8d95a09b3daf2717fb3cbcf2cdad497366b604e5dca1e4802946402834830c56d4b, 0x2aa2b413f2d7d03c5948097ee4bc823ee391b2882bce79e598146b4788117705dad044bb5a8eb6ced9a2e81909a09405b32b836bed80a52703c09cdfe7739e73d37743c4221c67c6bd7b9b2def6b44c4d7c1fca4578c1113, 0x348aa486d412703bc82bce191365fa166050fbf5a3c425dad5e7b6609a0974d64ea0fc889cb5c394ee61da407f81f7c9b460de53af22ac6b55ea7fe213fe580003f7bb581b04b5a29c003413678bbbf9f086d21000061ef4, 0x440005b8f1bb5a09b3b297ee0640482518608b96ef41d6555f402715a4bea59047dc690e42a9d943207810d1df504989382102920ff4e2c0088006f42abcb5f4329012fdc1392f208fb8e46cabb5a09b38eb03230c56d4b, 0x1211c7c04d04b769fbb29d04d989710b199bd0ab027e2bcf532b32b78fb39290d00a68a820f10002577c0cc000026f68f116e0000c80916e3c6ed45dd040887c0472179400600bb2d84ae0e57c8597b30662cf233087d20, 0x7690c5f5290e67cdcd220974c79364bf76cc50de5862d90c39216b4e4a6c826825217431b3bf87ce7d6849453aa58272ec1c93ce9da8941891740cd43a804f144de46b4d7c95e07bc728c532acdfc83cc10002a2c5cb0000, 0x6be4aca2a89c0f78e518a6559bf90790f00176b413677eed9ad7db02724400002216e3c461ddad04ca40492ed63924cac313c8ed1f56c9d82a403173ad90ed4c110d21e442ff90f0000885b8f1bb5a0804b2925c30f58995, 0x9a43477990220000110b71e290b5a725287cdb4999de68f444a73321f76b413672c0024620c37eed9a2eb2903213412eb1c93be0f2179e74f2ddc64520c6c88630e348f9e72a0974d430ea91021b50ea013c273792d535a, 0x545f110f0002deed6826ce024110f118830dfbb668ba06521143129ad349f2521e3c8183e8117bdcdb1106656bed813821d7fb3c980dc460419c1f21c000110b71e230d216b4e4a43ce6616012ca4cef347d43b0b00c4, 0x569769fbb291c5a087c04725d94358a6d376f100c8000321340482216f769fbb291e3a08618c42c0d9c8772dde83acaa9661e0fa0138add6843477e50a96f1098af21d8f7c141c821efa9876ca553a96a0c1f27029084022, 0xc82d324c1b703200011009ca7c800c8090001341100904b769948e2d043e06612e0120001100904a3ac0c80cca602ecb612b8376871657d051747c14bc84d9e2de5eb5e9973045fcc5b273c93709a00011019012094868ef, 0x6f6134000090305f38b15be403aaf6ab9ca2531b761ec420642fc48544075c692c36e08861822000026f68ea1f0330973d7ba208a0176b809d1ba00a8cf51ac1100022a08811000765100110002f9c800c0ea2b7c595c94c, 0x6bc2a1d85f76d78345b9076d03bed15a4e3a134002011f818e058ef00002400e5182cff2909ea2344450b0b7000455f30a8000e471e93471f76b41367ba18f99492e7eed9a2e894b5cb2ad5381dfd82850b5e72015ef75ec, 0x16e46a04d21a8829fc6b2b7dbb8883b5e9c5688bd8b922f1d878000003e590ca16222340c30b70003e2ed68265233097001e68591ef0347d574b69095200d9e2e894c7b8f89a391027741c784d700e0ed55b6594dcafb6fe, 0x760f84786a37a5db99d3fc815050f579644be362917113938f812011f88a51652b4b3c105400001208aed6826ce250230e21f03319492e12b1777f3b07c3cd0b26d2150fdc8013609ba4de21bb002f781a3eaba4e8c0dba7, 0x7d446a04c7dec0894789715652d6d0f02210000f51fcf2c88c480f121bb937533a1e200204c77ec047b750f1000024115dad04118713f72004d826b29d26f10dd8f81984b800f342c8f781a3eaba5b484ab678ba2537f0a8, 0x1f0ca46612e003cd0b23de7ee4009b0347d57484ab67128134540a13324205b91a813d82a055b48a7f32c8f1ac2b2054000003e590b0b72223d05b800003dbb29108f2c8650b47ea1a46c840000120075182467594bb7034, 0xbba438001151ce39c000091f176b413291984b800f342c8f781a3eaba4255d181b74e401f7b678ba2508d409a884739240b2e44228247d0f5d83288f47dbbf883b5e694ec2d107a0007f32ccb521000004822bb5a08230e2, 0x25c007cb23f12ae8f690fd7ac4c9cd3de068faae96f91ce253998fbd489fc685a8aff028281cb21d315288500000272664ec9b637cb5dad041187145d3f14b3989cbd5bbf8875a81f69466353620e3ec005a89d64623c469, 0x68faa2e8940f5e5b2664dc9d634280241f7ab77f10f1437b82b8e30a0001af2ada0443c00115f203ec0000904576b410461c4fdc801361518a5b3dc96cd728b2734d26f11f7b2937635f140760f593327011c9b6347c0cc, 0xd47dbb290240f446a3ed3b96a8943f9728a54379205000000751824ca5be799f963f102b5207fafe1e800022bb4fddb30a8b95a08230e22c9cd080693788fbd949bb1af8a03b367b92047148f81984b800895747b487e936, 0x2103bd008fca1b02fcc46d657c904366a454cef0707a000024115dad0411871164e6840349bc47deca5fb9bb1ae8fc4aba3da43f5eb0f81984b800bde26c0d1f55d2036e9db3b66129ccc5462902b8a2e4dca0ece6899050, 0xda4f79f512e7880d2e900137635c28636c70058090146c0d931ce3c6381e8780b71426648d409bdd513b02add51c76a055b210917775620a000000f6eca41ebcb21942d4363f11b0f400004801ca5dbb51bef2351f512971, 0x1c63ec2e1c61be38c0000916f63799d379622d0e5eadbc6439568e30007a8fe6599622dc00009235026a2760d51c76821083f9bbace0a80004557f87a0000279a022bb4fdd94894d04d9c230e21f0400b2095198fbf49936, 0x7dfbe5d181b74fccc541702bf6345b8e3d4834088c0a4303c2b0d7766c2d2a55e3e3aab6758a8000a0d3f824eacc04e581c9703c0000941f176b4136765233097095143cd0b23de068faae9100d26fddb3544a81cabb044e, 0x151a8c120b71c74debb970813bafb00500000272976ed46fbc3fc1481514912a2a1325c6369081f838c006a304994b7cf333d5a92055770fe2dc007342c9b4aed45dcf21e84a0f8d04d9d948cc25c25450bde068faae9100, 0xe5532c5b80022b35c540000120b20489400002799f340a00332980bb2cccb095c1bb4fdd94894cafa0a2eb66c84d9c235b0cbd6bc716601f0400b2095199989f7e9347e4db693de7d4e8c976796efbe41a0fdba41e9eb1b4, 0x30025378e511467ab5228381b3944076eadf48fab0a300052e2df3616fdbb74f491465c6738c24b8c8a91f565f54ba37af614600374ce74b948fab0a3a5891c51800013c547c14be6d16d32c5fd923922f5443f9aa2820a8, 0x1a80037676e1c60008a8b716e001d94ac16e00004850de9cb40665301765999612b83769fbb29cafa0a2eb66c84d9c235b014b97ad78e2cc0558a5e62e6d16cc1e79db7cf532eb1e78fb22f9bb375cf9e23cb7c89b5796da, 0x788f54cb10800002412805bb5a08759ead491d6444e5f15480718151a805b553144feceb7d554e3a3c000621c3ce371f63d6ced7b11b9471f88321b90667902e238a7163506a000776dd6f1b8470b83ef260e6e05e2d88d4, 0x1bcc43887001a85d682709e13b5e05c1615bc376a4118003586b1d42eb5d26bc210491f43f479e82c461770dcf81de1f5d685e9e306e001a85d6ebc7ef769b35dfcec64c27ed7d92f65e0a647f6f9179a0ca62f5936a3f, 0x4b9de69188c000024280a304a388ab0477ef769948f8d044bb589bb7889b5b3f2d2963ae2da658bfb245b8f0e2a5736b74e6cc056ab9c75fbd64466aa10fbe843800d51aa922ef48b7cf5f672d84709c19087b295c97a887, 0x7d917de273ed929b5f20b7db421ef375702003ade06138e8ae06f59065aaaca2f55260c8000251c576b413670a1cb4a58eb8b69962fec908e3e1fbb2925dac4ddbc44da2dcab0a31e021c46330eddd66a024510e00374ce7, 0x7989badbf6b1602c0003b286c2c0001fc10e35043800236f5c43bfc576ebc2d0331375c443800237d02db85ce48ebc4380001214075825147bd396dda7eeca4716826cc3e0ab14b08ed9c97005e6d16f58f3cdb7cf5329bb, 0x5737b6242a203aceb10e1e71b8fb1ee51ca1bd122f8ad54ad37d64c5ebaa08d887ada6c752299160d9daf623728e3f10390667711c538b16eff30783d100fb0438005770182c09ab622dc00653ca0ae5eb8a9525553a434a, 0x2af0303380022a5b41900001228c280251d60c8be7161d57b61b805572a8a2414cca38f71f1a5c3d8844381d71a0a833b2ba45be90098d3e4f7533b316ced7b7f6238bae3dca643c40e7f205c4716e2b07a972440a800653, 0xe3716cc18914cbac79e0328be6ef6d0bdd92f1136867c302c2990b70978447e0f43f91f8150001f176b413677eed9816629c51726e51520ca65e058b7000454328650000078c779160002ed6826ce0b31ee3e269743a19ae, 0x130140005dad040a4ab2b70a614c001510a614c00009002d034a65317f99327ead8ea19c000090540074a47dc9e0332982c103ab751ea94a08047e18d6de140000090a028c15001031769fbb29d04118710f82ac52ee6834, 0x4ec05e5eb67a3e245ff666ec11773ce628d990509853b924006195a484674a19dd0e2f44148000120a800e940a165b27c7d6e6d01fac608ebab4280000540074a0501bdc41a0067426646670532000939a24233b2b9e8ea4, 0x3e39060b8290000265700102a07356e94b2da9727e28a589d92294f96147e009ce0d319a2ee79cc51b32081402272fc15a85bcbee6fb150a6000048010a0340150f495c0540e652d5ba52cb6a5c5394414b407eaf2a96789, 0xc22bd752a45794caf7d853026077812af39619f8247742053e8f93b05200345e8ed1b9109ec622ca6123a867001bb96b5750a6000048010a0340150f495dab697651ca5a52cb015d4a4fc0e0290a71c00d6fd9611b13b25c, 0x1802ee084b8e48951199b1f934ab698d0ce002fd04bc940078de5227e618a01743ed190258000960078de59d5ba8e4a8238e55a4a07631d003028000012004156940a1948686511e92ba976ad05250100c9529403327a4b, 0x8e590912a23cbc66f3015029398a431f913000004824c94006fd71b3f03a23886700002414e4a0037eb8d82a0a0090338710187e0744710a00001264a0037eb8d82ac3012fb871830f188fb07100192afd050048006b48e8, 0xdfb1b32081402272eeeda88d71a4340d698a1a0005da0311844c00005392800dfae360a828098cb3ab751c72046500258a301814000751d551ceb6a0114600004e4a0037eb8d82a0482feed06701802f095c10961c72bb10, 0x231c58869a120af630470ca44fe3a225a26460d1c249849a0148000137e81a64a02b8600bd1fb2d73400f1bcb3ab75181c8e408f5293f7fd0043405813f492337608bb9e43400001200756d96cb3a8f52e4abf51cae6898, 0x96aff16f679cf50d73e0ff8749a033800012006fd71b0696580a868b9a0905f8403f176808c71621a68482bd8c11c32913f8e889689918347092612680a0000048010540a7255fa069c6c2859602b7343402417e100fc5da, 0x120a4fb8010557e828067cb3ab751c7204612c060e8b9ba9638f50c99769c88134d0baad44b2096000150293ee14000dfae360905f867bb40b00600bc257062ee180e212f2bc727ff90912a23cbc66f300fc28061ca4e62, 0xac150001150ac158000090541a1ff11f0d000004829055a082a0687fc47c2a0000960a4fb82a84302f5386800034351e590a6bd7266f2657c77710ba48a14c000f41a1a8f56e59794cac93ef2d5414c2980092ba9c33800, 0x127dc00873204fac4c0a927cf7796ef41b4554b323a04fad0d4a5f788114d20687dc1c4001515921a0000010cfa8f56e590960a4150d01e8500a563dc7c03352853c3d8842a38d2b1d4fa962072ae2b11b8fc8625834049, 0xd04d9c00e79dfc2587d84108789491f91bd18344e0410019224d8960001ac506fe0d600004dc10021532c8293ef1f50b4ced540a833b6f237a8c88e4dc99ab752c720978f71f01303abb557b26ac61c4b3c217fc47c38800, 0xa96f13ba8436f02928bc5c0060f82907217011675f05c401a0b7803000eb01f03e0016a8e8ec9974394218000120a4fbc72096004154217fd02a0605c869a0991841ec026dbd58a1f6aaf06096132104000090b90d22e86b, 0xd47ab72c84b055707528716c600d4180300002438801d5ba8f2cdc1d4a12c150676c6380149f70a91f50c81c42d33b5536f22393710e1e8e450020873204fae330987af7449f72dde8554b3292cf430df402715bad3a3055, 0x1f8660a4c0a97b90bab3010b8970f88e052397a06660cc598f3284199d59d1a9b88f999f34c54cd6ac3365900a400c003a0112148002d65bb1e23e1ff3df2d8208000120072cc7d0cfab50b36f99c8e75503e00002400867, 0x6464742080086bbba6e05400194b546e7a5020d3805200010012001089948686a53f12e6742450820005f82c0182041f00001212c149f70020ab2ceadd4619c2a4728fa00ed403e01994c05e12294072ed02c3965432b91b, 0x3f07985400002c06024002ce86705200002415003096104f54bbd51a9c5f8240527dc00f96dcfd7a302f53b6619128440000a8018bfbb5a081204b0527dc0083e082110206a4ca556dd54bb3f1a9f738525ea1530f621, 0x960a4fb80105400c120bfbb4fdc1645d6cc104f53aa97708353ea808803005e12b836c0ce1b344bbbd11e576210d47f986c84945488d6cbd08b30662cf39e9bb8520a94a3b73fca559f0691010d30e8a82fb6b4d82f7803, 0x8d36c86ef84c99936598540003e86b118a4e11000009003ab6cb659d47a94fb91ac999342081402272d3fda8b1b3148725108200356d96cb3a8f52e4193072d76a7f96610400009b2c004120bf05dc6fb79f8d351c417000, 0x13e158000490ac12400009e9f658fbc70c981601a4092041a4000090060a8008293ee12c176adb2d96751ea50a9906366fde9f96310e1ec518a587907a5030c24f2434f0842a80001200756d96cb3a8f5281402272ed4044, 0x1bbe132664d9661c4000090020a8149f709600c176adb2d96751ea502a073146290a99072c46c93187b7e9cb5dbd3c2a86979537c24bfe133d8210e793af175e60c30ac4fe3e9b881647035d280aa0008a8fe0d600200c66, 0x311598118000120a8148030027dc2582ed5b65b2cea3d4b1b37ef4f0938a1ff09984396310e1e02a1042af560398a57530f20e158618e024069e95072000026cb0011e91f7266a502804580da80e337e348fa0e200004801, 0xa8008293ee12c0182e04672c2a8030000524c6410aa00004803b2c004150293ee12c176590821547a47dc99a8f56823d4b8a314871c8396236498c3dbf576aafe9e6e024c7e7fc266108729be75de611c2edbed93323, 0x2b65b14825054458051a7a93dbaa25043d412c0000326a6f1ac015c520a805421355c92a480a000024018eabb51749a847379d05ac00e02b65b1482ad3593b4c9c2dc4028d39bfdfc08f4d9ea31d511fe029001a90e6823, 0x6600a401935379d04076290544580554934e0280000905200c7501126a6f00759604a0a825f96c99936c6e2d0e52e46870e8ce6282580001d65b51d5b1a0220390000066f00702509796751d040960001480326a6f3a080e, 0xb812c0000905402acb64f02a0380e6adcb38a31480348a9da3a81797a343288f42174b9e60f840469c6defb05200007015b2d8a4018eae826f09a84b6600280e6590529d92e1f182e0280002a97b524d38290016580a84b, 0xd4a154e581c0158a4018250552b40d4b0506970f88e082f9048492c8d994446521a88abd80f24e551f2b43d73ded44259a779830e641be297cda2d8e44cbb262f84b00002b14596c520aa57c21c5880816e621f01aed4c10, 0x45c3e6b78390e400025b30f153c7b85609cf36025800a09d647184b000038018250537e8417151d60a40000ed5b65b2cea3d4a0540e00a0060941564f0532b42581adc5412582bd2127c60b8290016580ab3001dab72cea3, 0x3420400116ef006bab4cf0e60001480ac500380ad96c5200c1282abdb7e8415da7ee31002f2dde852cae0ebd04d9936f368b660db3dca789b6f9ea65d63cf2e48bc7d9c962f996d82e6f9f1b27e6f636d04b3d47f269a2d, 0x48b1d44480000620484ddad0442c7c3cc6cf7262e8831d61c81480a01d8a4156a43b87365defe3bade0dff94858220003b26da20c0000905402acb072c9e03b4a0290aa05401825ca21cf4d6994e9413b82c8edcceb75b4b, 0xd48050000090060aacb00e0140a439694c9e20484888029a6b4ce9b014000075961120500a00001205068014001a913a24595b93c998150280448b2bd0349fd8a4b03545d0ec4c52e663cd44f002800004e4fd292ba5c8f4, 0x338206583cc12e42c7e085102002cb3aa66402e57301019d5ae0933d4faa37799c960970701f1523d2a3df6e1260a4a84ec2bcb22a847c2e07bc39081000c53719ff2d72d83900086a526338290000240502a225b9f52cbb, 0x3b0b596ea3396c358f5f0e1100019900b603c0a6908c0000241569401400cc6ea7d509423ccec10a527b710b40cf307c2d83032684400001394eed45d016030055c1c2595f2165ecc198b3ce820060aa573aa9763d3ab6a7, 0x1a0a0d3f898102000998294023f3816ee8f26365e9d88ce3588c52996c6a04c000267a9a57ea70531e414800055a500501401994c05e12b8376b2be828bb90b2f660cc59e440ea41a0a0d3f88895e2325ea50ddc6a8ba0c2, 0x258f304c1218d32125016a3131ec50000d2a4ab0f0980000a814ea49772b84088801445bab4b02e885c448000122044402ad28028018891a09d122eaa95a9404282921204c8b01aa640a4000091100281500c01770440ea4, 0xd49a5922cbbd512b87a3aac9e2234a00304a2a4503058d155d7d109253beaa4d44c3d8840eaaf69ac499d301e095e694aac3d83e24209814000004e3e015aa35382ac9e00c12cb0a643f17a9db2124a77d54903aabcd5eef, 0xd492b9d54bbd2c3d353ea848a2271ee3e141df93bc680b908041885147bea86d441f8bd494e1ec42075a6a92674b2180eede08f769482d29a3e2420980520025c87302a9c042cbb5ea76c518000122271f63d10202815029, 0xd47aa401825c9ebd65699048b22195c75a103407a05329e42f0f6216463e092aac9f414c0000a1f819f51ead05403005dc1039c08e5eeeb512f52e1f11c025d48add96c374f7c7c1020000482ad280280182511020727829, 0xb82296d85afcae8832165ecc198b3ce7a5ec2044455e072aec3267cc1820400009ca5dae36e7c1100008aaf81020000500304a637546fa0a60000502ad280a756ea30cfaa774081d4a14c148000120a8050290cfba34a6ad, 0xd42eb75e3d977c13df608e7336af3f2fe09e00004829bf400c410eb0a7cb6f68c429660f58f3cd83769fba6d788fa132f25de9cf5f61b27b117f6495c32cfcf6d6826ce0978a8f86cd1740502a99f34e690fc5ea03005e12, 0x6cfcb7acb2bdf46344488e0f7bfab603f5eb09ecc84207e001d938811c001ec983d3aaa358996d6116d32f25e7bcf3c610b6cfcb6012cb07f1a37f67a09e4aa3388881d1d85c18a319880448002d65b84400076413c27800, 0x22a238210000120a6fd00304a20802ded18852cc1f3ce5afa37a15cd63769fba6d78865b9ebf3db43af8ab668bba080502a9cb4135232bf154201f8421e80fc006a74033482100022a0fc1f800de8f662df3d7d9a77c610b, 0xb817a346fecf413c954848ce5ac1f80022a13c278000120a6fd00304a20802ded18852cc195cd63769fba6d78865b5872d7d1cf7413671d7c55b345d0978f71f134aaf7401fe528d0b2dc02bbb5cd70215aadfce041f800, 0xe5d0743d800e5c1782f0007490360d9fc45b34c2f00001200c14882e5b7b46214b307ac79e6c1bb4fdd36bc47d099792ef4e7afb0d93d82b8659f9edad61a09b3dfa04a3af8a8f86cd174408f43f80fee08a5b616be01220, 0x7ee9b5e20c4297cb5f4265e4ad9ad81cabff17741367b5ede2ff67a307cf37a15cd6265b9ebf3db458c52dc1d82fb0d93d8d6117f8a8f86520a82f2cb0c213fc9b5e2557b83db651717bdad43ac0a628b583945b1e01c800, 0xd513981c80001200c12829bdb7e8415da7ee31396ef429657075b664dafa0c1f15789cf532eb1e78659f63f3e4bb681ff4e017706d816333c0e7290d01e9776823100892191182900002414dfa0062087582507fd3af6dda, 0xf6003973cd0f60000182908e3a8129bce83bd0aa8ad2264d4156521a12e41f85e00000c149bc04a13cf56a49ca13c0000308e3a8129bce83bd0aa8ad2264d4154b907e13c0015143a0fc0000326a6f005025054eaa5dea7, 0xd68f13a0ef42aa2b47532904e3b1e75da7eebc9ef9b234952d548287e61ef96be8390a34129bc227ad5e7e826ced9a2e9356b00a8f56a41022250dc88a8307c5235ccf36ba3428709e000a8a4a112000a8a03102000a887b, 0xc93b5b229b27ce7d77c106348824de0259cba09b3b6626ad60153fc85e1455f07bba0a0fb74bda205d03d8000063aaed3f76cc4d4de02a50ae05c1cbdc7d53cd507b0000280182531ba9e7985e0000242785e0060a423966, 0x102a3144daab6cb0db54f1c1c21aa62e21133cd0b03900176b413677eed9ad85af6d8224005dad04ca5fbde3f261bce00810000a41c9ead481780184709e50f9b19de68f45216b41d5769fbaf2e82ca7690ecd62791e5f25, 0xc1c13c2f54c10c13c006f58b2178002e211254d0b47909e000018291d576b413677eebc9b345d6524d4239bce82d60050250540e4f56a409fcd121143da5ad39b0ece4bac7249e4dacf2f22bf03a46c9f385e8421ef7f0a6, 0xa861ec00009d63275bc1fb2c39e6b0c680b81ec0069ec3eeb459b876ce790be9d385e1780000900611ca18eabb4fdd79741653cd3690ecd62791e5a42d69c94d91d2df1a09b3b668ba4d4de3580140ab7f0a6586da8e3475, 0x1d5769fbaf208e50fa0b29e69b48766b13c8f2f7c242d69927b6906348825d3736d04adde8f25c8a6c9f39f53a4fc1b3b668ba4d4de35804a0aad55b685e13c2f3fca121ed9b32d7c3531b5ae22a72943d800a081ec652c5, 0x56ed9dfbaf28ba4d7a0b58055cd121143da5ad349f361d9c9758e493c9db5e5e4576afc0d93e70f6a2440efecf2f86fe8148d070107b5e55928c95de44fc29e0f87b000027589e4c9250f9b0a693a328dc83383e20400003, 0xde800c148471d576b41329072adcaa8271d8fcc3c95d9b259b5a8d0d487a9fbb668ba4d4de3580140977f679bfa05234287b5d6ea863fc7302381b43e8ea8581b000de627847000012343521ea0060a4238eabb5a0994839, 0x14107cc095e0291d405dc1bfc28cb127fcf58b64d18a4a2ab21c06dbc75d9afb01a757be932ea6c0478d4454028000fd1f9bf828c0000923292326c7514000004f2dbb5a09b3bf76cc29419f601491d6a0e4d13c0000487b, 0xfb528f079368c1bf0714ebdc0d83d8006d4e2ad55ec6f60d8000090060a4238eabb5a099483956ed9dfbaf28ba4d4de7416b00a8f56a41a01ef96ef42aa5983c9a47d0f3c138add68574978eca96f10641045520d93e89e, 0xc8a6caa61e0c1c1bef75e31120d851e09722d681b000764cf0518000063aaed45d7f9bf8056a8d4fa09b3bf75e4d999493508e6f3a0825e5bbd0aa9660f2691f402715bad35a95d3903b2a5bc47be3226ca8d79caa53ed0f, 0x38d915f806f36578df3d4c3ea783071df06d6dae250e704cfaa4d924bc050000290720a8019350292edac42037802b545440f6ff0755da8bbbfb41367e82ca423943e69b48766b13c8298e33f75e4f2d216b4e4ad9b24f6d, 0x20c6c8431a4a90824eaba6c1c17840945b54b0d9b58c06c000018291d576b413677eebc9b345d6524d4239bce82d60050250540e55b8147552ee106a7d51511fe6fe0f7cd121143da4f475a7361d9c9758e493c829bb6bcb, 0x109514e8cbe17d7201c9d0ba12f4702a48de0e4005c8b74e0c1c80005400c14b5826a0280a0678426f351d44e4811c755dad04ca412f1556fab5b3bf75e4d9ba0f2de6bcd121143d92f2f696b41d9c9758e4914ddb722bf0, 0xe6cfa0767253241b131881796690d92097cf521d31f528b4243d80001400c149bc26a05351d442360a9ac0678420978ae591d576b413677eebc9b332908fd077a1552cc1e4d23e804e2b75a95d3903b2a5cd951af3954d0c, 0xe83cd0a1ec8da4fa0430ec32583b58bcb3a828c0003602800c148ea65211fa0839e6850c3ded23a63b3588390000d80182908e3aaed6826526f012814e2aadf51eadcb2d9dfbaf26cc4d7a0b58055cd121143d91b49e8eb4, 0x2aa5983c9a404e2b75a6b52ba3b2a5bc4191365e727da1978cea86f06c000755dad04d9dfbaf26cc4d4239bce82d60128a3de8554b307934809c56eb52bb52e6caa9a19514a20b214027a270a3001c90755da7eebc994847, 0x2aa5983cbe8d6a574e44d912d4314383900005351e590060a4755da8ba4d4de00a04b5101b679bfb56d9583600000c149bc26a05351d44054d60050678420978aeadcb23aaed6826cefdd7936665211fa083607228c3def4, 0xeda1ec1c8001d576a2ee79dfcfdd7968265211cde7416b00941cf34287b23696f91d9ac43d85e07200023a42d26ed475329287cd3690ecbb5a095bbf75e4f8453bed6bcab03d87b00128c7492baf61ec00009bb4fddb36f4, 0x1340e4000eabb51777f32908fd079a143da43b3589d37c36444e07b00005356ea3cb200c148eabb51773cdfdd4bbf81b0d03780978ab2926a11fa0b580140a88db2ba0993326a1683f1e755039e5bcd0a1ed21d9ac7249d3, 0x348f9ce9a093eaa25d35aab6d0fc278430000241b0d00060a4238eabb5a09949bc04a0538aab7054d609a80a0cf08751eadcb2d9dfbaf28bbd077f679bfba941cd0842d1d522eaa83e1ef96ef42aa690138ada96aa421d4a, 0x8a411e750c2c47564f014001bd0aa9a41402b60fd4b13caa4278000720d86800305211c755dad04ca4de025029c555beadcb2d9dfbaf226bd05ac02ae68908a1ed27a3ad39b0ece4bac724ef83c9db5e5e457e0418d9081, 0x4ed769fbf226ccbcbb2836b78c4c1c8002a2f501b000bda3101480001200c1282a0523a9ac74137811c9adda7eeca5b32f202996756ea3e2a0d868039087cb77a1552cc1e427be804e2b75a6b52ba604e412f1d8f126cc75, 0x691a96f364fca013d6ac750b82c522db6b552b57bd9595ecac8d9edd5613c006dfeae682f372f75aef8d83873a385f64a871eb48427800d450f421800de8554138c30063ac0a010665d5ef300a04a0a967f4e2bd4d7270ea, 0x187bd0aa8ada9609f96be80063ac0a010665d5ef300a054690e43df553b2896905190f3836bf2c2e2c543843841149872e8a89aa19584f97d500750be4ed76a5eb663a172021800d42eb413bbe7b2f41d71f3dbfdcfab9a0, 0x6b231de704f0413644564f95a9143693399f1d42e42d840080001510da1b400757bcdad1e23ecd94eddf2ec94dcc5fb2ae87e5850a3b083aa1b6bc27c0da002c5c9c21a1b400644d1a080100001d43b5fb84f00059b5a3c4, 0xb7841143bee8412ed89b580a614c000c30063ac0a010665d5c050250540e41035811593e56a454ece867202d004ed8f54cf0da080001512fe1b40000907259b5a3c4187bd0aa8ad04e00c75f2d028ccaf302a086fb904104, 0xc9e52e2df57bcc097424cfa02ed9b383900000c75ef4e5a05008332eaf7980502505430caa96604fad1e2029072080b003a0a63a95108ac9f2b667a454eced816843886fb822b59040000018eb029798155da7eeca5b312f, 0xecaae0390000241014b8b69962fec930600c238f81d605008332eaf7980502505422b27acf95a9153b3a19c80e4218a8a099b5b3ab67a400b5847549a0080011569c10c00014020cc80182008e0a875acf1152b53b245, 0x8f76994a4233a50f416b47d4d9c765bbd639277c3873c9b5a21bcb7e0418409a46f8825d30200000240a332eae00c12f2d1d60807c0472965739b45b3069962fec90057e864f4e0720142106181b008218020004541c839, 0x455838530004573a042000024018021040280a0106640a96788a95ae85228851f880727f5704a0e6827657f809bb0bcc1870423ac0d199e0fca12e6cf45c130006912fc1c80000600841734e66053abde60543a9ac741, 0x21376b4110b1f090b49bf7219be5da86100000c01082e6605008332eaf7980502505422b2788559f2b5008fc48a9d9d0f78eb209a6785c76c1092114305bcda104513b2691c3a5bc2e098005e660bd5c210530ca18f12842]
private def sub_c_0_8 : List Nat := [0xc92e9f92b236bc394db209349144e6d56b1e94410000028ccbabde601400c15002e662081002621220eed3f7d04d99b390bb796ede60f848450f5a693e6dc9430bfa36dcd55f209456692289cdd53a957acd095a9e801000, 0x7e534c7b86300000c4173404005199757bcc0281282a70eafaa3617a883b115b2bc9f41013000004f5db3814eaf7980182a1d642441861217ccf9a082bb4ca406dbb7df917646f77bef307c45d70fceb4373557dad0a1a0f, 0xbcc0281282a41269131c51552fa1f873ac9209b0a5bb15e3ab2788a59f2b5512457420b4e6c200c60e413000eaf1d674063ec218c003b20c618c00757d3d87dd688fd64451e66d3d72ec5f53e87e0d0cd6eaf0c7ac031800, 0xeca19400733e6c06c61a42d69c974982636dbe5f81927962af58803104080013d76ce05199757bcc0281282ac28fc8ecdbb15e75075684841a58eb02d0c600004f3603690861f34da400c41733040009ebb6702804199757, 0x7ae00c4173603630d216b404ce9b92e9336dbe5da9287c0052f37570c6e1f0ba5b0ca3a994dda8ba83daf00d6b0e1855ef86f9ccdf82d133a0819900a055510226a865728e10bca5ac2197ad7f0da00010014eae0aa90cae, 0x7aecc801dda7eeca406c5d7c283c5385b6bd5def269a25719e5198a0b6000100146640a8452cf99e1b40073603690b5a02674c30f92e9336dbe5da9287c0052f37570c6e1f0ba5b006208150656b01b7b2bfc84019400002, 0x4b62af7c37ce66fc168f347ce64801882004f5db3b320541b475358bb416df0b987f9a961641f4f616c00009e6c06d216b404ce9861f25d266db7cbb5250f800a5e6eae18dc3e174b6e1855ef86f9ccdf82d133bcd369002, 0x250649f03cb0c6e1d68b7cc2e96c329ea0b6c3b52ce50f23a84559395ae8413000004f5c0a757bcd7699480d8ba83daf2ac94763c8c079000024329eae6c06d216b404ce9861f25d266db7cbb5250f800a5e6eae18dc3e17, 0x59efbf4992e95a8047e3c40b61f13b3a1ef010836d93072ff0d0c0d8218504e387b70098001150b616c003b21ec16c00003105cd39982002804199757bcc0281282ae6c06c61a4233bad349f2504ce98db6f9156ed5f86f8, 0x737b6fd00f01a01672d0430acafc56fa2ecb756b2354613f42d8000400519902a59e0e41c8000400500833201400c1282ac9e22a824ad7420e400009040009eb814020ccbab80a0060a8410262863e02390019993c45085, 0x2413020004f5db3814665d5c0500305410dfe4bfec216f0bb87b776aadb5edc9e21606a011f826a0804300009b7a014eafd946194b8b7cf532bece4a6882d8000400500185b086d20148430000981001466402801825, 0x2979b3a83f0060a81c98e0b600013014bcd9d41f803054d60239358405994384300009b7a020004f5c0a332eaf7980500304a10c7574108e4d6ed3f701bd94aa966ee7175b30ad41f6f143d44657c76a024507f6295603f, 0xb785dc3dbb1d57b41ce840720000483f04dbd396820004f5db3814665d5ef300304a10c2ddedbf40a6ed3f7653d38028f82965722ea6d25d16d07bc4d63cf39ea65254659f9f258bfb6b64a2b0c9212338880b600021826, 0x743de2720422cc0b543c200140001c83f04dbd396820004f5db3814020ccbabde601400c1505b70f852dd8eabda22842acf0db2b5008fc6109dbbc0422aafa0646ca39016c003b268a16c0003f004f5db3814eaf7980182a, 0xc2e10c055edbf40a6ed3f7652037a70051f052cae45d4da4b9e945b41ef1358f3ce7a4a8cb3f38cfb68b5a2b908008000140b785c21f57072ff01f826040009eb8106657980500304a0ab2788a10ab3c36cad4023f122a76, 0x1c58a09b26d6ccf12e51bb041ac4807320140000129c0400000163a028002f6829bb4fdd948f8d049b4973c4d626ec050000057eb2500e00295af68821cc3af7d0030000240182502979babb32004f5c10026de80fc1c85b, 0x1b07b40600b6657054cf0c1180e41fa5c0e80e40070c53300cd50939ad2e3771a8a520fc004d8203d596f47b969dc0151a36754a41c80031468cb5cebac87f0150000057eb2563a0a0098005fac940280c014069769fbb29, 0xa0810b290390009c06c5da7eed9b1e81002755c0b134e18a641fcd23f8c04214680b8e02013afb5d6e847042001a67270426746a039042001a6a3aac8d33baa752622e604d8a7063fe5ae5b042000bd7816eea720fc00256, 0x1d76580a8e100a8b825842000098410eb0720e4006f40077eb25034bda0a6ed3f76523e0a595cd049b49745b789ac79e73d32cfcf6d22b0736580a8050960e4000090057e81a5ed007928f6a56df53cf546a40720159584b, 0xdad3c32f1da52b7b770749ac6a81c80000500c3a0001d616f7d0430c601595ce40c804c0b065e3a1b5a7d540e4000012990da0000170c0ca00025abd44b3d8320000049c0318000049582d800004360280000047b421800, 0x245407b00010c2d85012e4cc214f3d481e40077895dd5821000c957e80180a04c0e6f68820523aeed3f7e5bbd0a595c4db16cc1bc4e7a99758f3c32cfb1f9f25d83b68d93d808410c2805bdf5aa03900c01770446097, 0xcc198b3ce7a0f23887c14b25dcda2df3cdb7cf532bece4bcf9f26da3001ecf51fc447485885161006784087b0000260108100052e2da658bfb247c02508616c28097152d9f28cf30f7dc21c4f62548c83e07b0000264207c, 0x942defa0739443d805e9ccac394e410e2074a9330f82143d80001221442800ca6834b5f4e8ce2140000934a20400039ca20942defa0a010f7a72d01994c05e12b8225eed3f7652d3f2bf1d153175b36426ce296d865e, 0x12608899cb99e7a9032000c7a0e54f934126e0049800012bf449800b2c0540774e0e60647108811e0008af95110000128390f76580a80e00a12cf51fc578ce7bb87b0000941c85bdf41ed9901010bd395107b00000873085, 0x6642286587b000094be5da65238b410f82ac4b8660790000941c87b11e16f7d06466404042f4e5441900003904a1ec4785b0a010c3200cca61e44bb293ca38854bcc1984b83200007223c2defa08618fa732ba41d6726064, 0xc7d8f5cf640706dcad509e00025a1005a05a270001150b41680000981a2580008a0181ec219330b614328c79d4818e5cee72858fa572677f948e1005305a24c0007b0864cc2d850ca31e752097084228003320f618c3d800, 0x26616c286518f3a9031cb9dce50865e4fc7c2704f64373f900520a5de82001ebec148001cf8c58b50880d9c41862940002d14148e580a3164401f7e93358f10520006cf6aa8507ad4116f7a0804caf805180022abf050000, 0x26616c286518f3a9257025152d9c498a4dfd17452c1012d0802c434b62e19c05e9c86e7f205c4c4426b500a4001bfa2eb67b121739a5e75f548e581ab79830c6616425cfaadf83b14a0001c8640f21ec128a96ce22806043, 0xb7a16055d8915f901c1b9fc862a000733546dc1efde90fe2bc000097302ac0063ec7ae19c0305bd390e6b39fc80a8ce2bc41500031f5da28c4d2e845d840e0dfe5aadfcdc8528000721903c88a01818c65e4fc7d8f43d843, 0x160e37500920000246a0b00018fb1eb8670083f21892724e7dc2405bc7900b5b76c4388ef2394124001b3e3ec7b0d2d8b80c86e7dc25c415e26b500af0016c737db3b719c5b5f7db6c2bc0000cc7d8f41c933dfd174545e7, 0x78828c3d6f41000f5f603d001cd12105a2c806f6944f0f41e80063e6ce27b21b9fc80dd4168a0147358591c5d40e4ed60a30000e43cb6714a03327cae2662a1fe41012d0802c02d1f02603e0af8ba24a36de016b014b5e1e, 0x4e8200000390c81e4998430a016c3de518f3a925708ac7b8f806063c9e32e5caf5dce5085203dd04f5c3d41012c16a1a0c360a7126b03d000171fe7400f40003c83997203327e3ec7a4cdb38a5c822484e09ec86e7f202a3, 0xec028e9064d14800004c7d14600004c1513c000120012672b8326a41000b849092000025b989200000869880000026300640000e4128640f24cc1ed9602a0382ae4f0e79474d699101413b82c8edcceb75b4b0340f400009, 0x181341e8000028b114f6ea462a0000340039444917c65376b410461c455b9a1647d45f880693788255d181b74fb491fbef1983e1b3bf76cd17416024c5365b145cab923541039be4a6c8ef3db9c6ec37f1996d56a84f22d, 0x17000099cd395c34628880d482dc0010925efdc5a8007647f859800124062ed68208c050578b10005f1fb8e226c558800af00009000cae124340490000720f4008240699444917cbb5a08230e22ac290218508fc7aa908a8, 0xb62c4128eb21220f99f340c376994befc8bb237bbdfd044039d686166428316b4de230ca1e497a2fd9d3f253984cc5a9b6770824d20b717179bab8858a2d08e6cec16e00120133bb51747a080d4808cee6fef28de110c3c, 0x1882480c5da7ee0b34136626cd9c235cab923881010029717c5e736d9302c628390000086c8c50018a475909e66185f7ec8deef7c800b3215ad06194374f727928c236c691048c40000094e8c2000008f70be0000f41c843, 0x8fc191b7bff3d5b9c0622519a349fe084001be7290d0b4b5961003c17a000ab100178000009ea1a11f85b80004c0b817000bb5a09948917ee7dc7113607a4001903200176994e8217a0f40001817e0600003907a2df140be, 0x7eebc81902e0282f341329122adde8bea521ce9fb08428630d216b4e4bbe4db02c08614205826049831c322bc1c0f8201f81294504e89d001bd84e89d000d09fe60c1760000c02c05c10c2840b0b6098120011de2ec420bd, 0x7d4a40a1f36485ad0cfa637e1ce9fb084187c977c9b67c00b02185081616c130240030805d89d075e445fa2bc1b290330c017baa06780c026058318400cbc7436b4faa81980002e04c0f831ea59722fc000393ee6f00c5da, 0xe6c90b5a0c304c0b02185016f08205b677eebca2e99f7c098df4066e482d8615b6b88d11c1884269bf86789d37f2e4330000049cc4e800004210420002a25b0420000727dcde018bb4fdd7903205c0505e6826522455bbd1, 0x28adde8bea52030c1302c0861405bc2081616e2ef2416c2ef7f03af23645fe0b60000b82185016e0601640b04c0904d8941087e0df80c19e2ec000097fc21000039378060fb83205c0505e5dad04ca448ab77a2fa948143, 0x3176b413291227dc1902e028adde8bea52030c1302c0861405bc206ce09000bfc075e445de1e0ca2fc535e35d80aa5a02a000062ed45d0499e5f0dfd17a2fc000098102f4002b7122c8d5635eb1e2ec0001865376b4102e, 0x300c81302c3ee0b82185016f0800a5dad04d9d948917eebca2e82417830d5bbd17d4a4121143d69c943320936cca37cb1e060fc35899216c0ab7f0a638d8383783ac199f01c67abe6ba9ad2abafa0a8000020ea0e8001bc, 0x254660f814216bb059d0ea0000c15612a3307c5dad04d9dfbb668ba0b194801dfc284e30570de0eef73645658e02d09b1bf40f3e0f1cf57f82b80074776b413670582504209e2be198002b7484f45f52900700001c9bc, 0x74e0e41ef347d57e8009f705c198200430a018fc68b7972a001c0000727dcde0240317699482cd04245b383204c0b8218500b6052058b78400ab4983807a559f501b12bb49d3ba31fa1982bbfcf221d45fb236bc41ed102a, 0xd48343868919d645c1c000013dac488008bb9e577dfde68fa87c2f2d05e3453d7bbdf931b03650eb8dafc91712368ad333a0ea0008aaf012200004c760ea0000c5dad04d9c1602a0685587c0cc12b1777f3b0cf2bbefe81b, 0x861405b9f89637f8b80b600176b41367c53725b509100006015034179a4de21567dfbe44aba3036e9c1c83de68fa8660f8bb5a09b3c5d058ca5fb8240027df7f6797617f45fb5e20e0e0bf4e22f66d45c8751287e327796, 0x3ee0e01a0182ac2579a03dda406dd382c19976b413671f02845b760bf410c280b70487e031f22ca416a58ee78162f349bf75e42645146da6ee1851000dec2885100074028851000746062ed6826ce0b01209413c57cfd091, 0xda406dd382c19976b413671f02845b0430a102c4d8b7ec0169f50bc7deca6fd0240027e03184d121c8b2976e146896868861442ef073b0bc6ab5af61e620300268000128e06000047efbdc3347bd0f6d178bb00000415039, 0xa02dc0c15612bcd01eed2036e9c160ccbb5a09b38f81422dbb005a1788fdd18fd7acfa9fbb668baca4125c1b617f832b10cf46d0510c02f6ab65a5e320eec21c0bb00057cb84b11440001c0393ee0a81a0182ac2579a03d, 0x19976b413671f02845b0bc47ee8c7ebd6d26f11f7ef97d4fdd79366652090bf0c0c538a2e55c9154245cd89b17c081cd132b55c94d91de7b738d16c3e0762d2bf8910000e00c5dad04d9c15034072136d78bb180000fb843, 0x62ed6826ce0b015034bf4090008393ee3e01e956e683300d895da4e9dd18381422d82d7601220b8218500b61345b80c0177041f5afbfcc4112a23145e628b0520700001c9f70540d00c15612bcd01eed2036e9c1c02c, 0x1c40b82185016e16c15034bf4090008910c603005dc107d7f9882254465c3cc5160a41480002a0697e81c9f70300e07102c05c10c280b784176b413670032e6a028014aff01f0d212200061981066210198002bdd804204d, 0x1009341b0003d5a9068080070000150393ee0d00c5fabb40b22e8381c40b82185016f08019efecf2ff2fe84d066000a1063dcf2e4268000727dc0c0381c40b861ddad04d9c1604d06614848b780c76bc198000727dc0c038, 0xdf7b9b22f1c701b59d074a4c068290000720cc9a9f71d411c71358841769fbaf26cc599898918db72010091001bcc570910003aaed6826ceca423f416f0726d56b1165b347605200010cf5038bcc21543d082cc0d9dd649, 0xd51c7636891973550af0740000093889100010c2d85012e81a777029b01d03a0000c616c280430720cc755dad04d9e2e9f708e38994bf726ad601542009b2e5fe74edcfa67abefe56e29729097385dba11052123cd0e33ea, 0x1225c0b360ce68675b50a113afaae22255e2dca3d8a22021d000151a7e28800508a09ca8508000720cc755da8ba7dc1574108e0d82900c01770709657c8597b30662cf39e8713326b04d411e7cee019436850ca5db99d074, 0xdf36d8381451442d39fd770e000004c9d1440000127213a0001c8331d576b413673ee0aba084706c14ad7c5d01802ee0e12caf90b2f660cc59e5bc67a0da10c2d85012ecc87132926ad6011f708719f1af5ee6c81d0b45fb, 0x6d0802900c016ccb095c10db95c32e42cbd983316790e81c25c9682bd9499d554101e611282a0003aaed6826cf6be2ee796f0fddb35b06eebc994847e837ec8cf252cc8243f73448450cceba67d5a4f9b0ec36c27724ef8, 0x1d5769fbb6605572b140475e58a741367b92080b3143e6c308d20766526779a3ea1d9be062f41c920d9216d6736e685f00e3ee3889ac7994a638fe0b4afe148000024ae0d8000390663aaed45d3ee11c71135e82d6015043, 0x286675f50ecd63924f26d6797915f81d20a4b41698e10540001c83308e0ab140eabb4fddb35ca04059979629d04d9ee4943e6c308d220974c90b49f416526779a3ea1d99276b3b50ec0d9cd00e0a43d0a457f0a40001c833, 0x65376b4104756fd5dfbaf2e83cd1211c67d41bc765e3bdd7cf24f3f6cad9178aea6b4aaf6b638b035f5640700000263405200030c599927d00e40069f4c20cc000390663aba0847bb4fdd94b665e40ab145ca04059b9a242, 0x1860aa219cd8401ff9f8080a4000618e20be0e800242104096cb01501d8a3520be06c0eb158c512e05db385211e1083c817001a9104ba61862081282a1d4d60775da1c510ce6d4885dd9e2eefeca41485374e0e0148000ea, 0xa902983ff9329c01c37dee6c8bc5bde38590ce829770edd5a26c1018f605c0063e595742f63900a4000b203a0a030c9988ac7b8f806063196bd43d838ca32b826cb90a5d3b7382d056f5c3d1c475e2ae6b43460a0ac00164, 0x1a9257770115dbbab055590ce9a58330000263382b00191430882e680941503363cfab9b3f0e765907906c4c7c9461eb1072691e5a09364e980b8430a016c1d02b1d4d60775da7eeca621c50b796ba2eb6707008f7f420, 0x2a18c65839140c1429afabce0ac0001565394c318cb5ebad80e865dcfa65ef4d607217e91d9b4c00e40063e4ce6acd64cac80d35c81c34695542f80002a16c28043c7d8f41c9213591ef2017507200291d9befc5663d839, 0xc501cc5f69ad32284198170004cf415dbca6f5c0a8100c60e065cae09a1683d0ab07200046900d26f104aba3036e9c410470c2330150f826039cb273404a4b994e53044263279330f82e415acfd35a675255b95c0cf1ee3e, 0x6cd6f2d75bad4808c1005f841bfa5c9683839483ec6d0d8000012750be00314e280a608317053000009500530005441582b001cbb6f02b0000972282a1041840b88d1f011c66130057a09ebddbca608b2793307222b1480e, 0x1ca3208292d79c14c2805b0d81bc06010d49944030791c5c5b7d08165621fac80600018f9682a26632e5ccae09a1aaa0859156ff02e05d00e019a30060000a41288a0f238b8b2a20de000148c304a0a875358bb4fdc7145d, 0x62ed45dd04d9ee863e054fddb35ae5956a9c0efe02a030098160da18c3283f00e0b0124d201411a960e233201c0000233401c0064504a05f96ef41d6570d20c3052554b33117d0f3c138ad057b835a6bba96a79e26ca, 0xd9550472840000545bc85200001c170500c633e5cee702e0000502602c00015018bb4fddb35bab5da09b382c6520931ee3e0180549a391ba0b28fc0430a0e3dad5aa703829af05272182dbddf4bdc01cfb89481629c47007, 0x48004cc87edfcd89c38bd6bc41e7117b36a2e43a85900001c0c3f7bb49087126d05c140318cf973b9c29000054062ed3f76cd6ead76826cfcb77a15c6b8690619552cc38988be879e09c5682bdc1aec2f8260801a2a5852, 0xd487dc0b832bb5a09b3daa0a406cb27340487e04a45d652fdc484b1d33c8aa0eeb57d8db1c6fe5dcd81b2794c73685ab85d00040349bc4c8a5939a0187eeca4dd8d70640d2ed6826cf6a84aba3036e9cfb82a6cd6ba2e82c, 0x44ad9032b10f313ba8963ccd0d48090006e8e0ed7052000007521f70a440349bc4036e9f9a1647d4060121f81280aaed3f76cd6ead76826ce0b1948170646ec1a0590ba18c2fe29b922ab92c2e7367781dce30760000c001, 0xd04d9ed78e21760ec001f700c05800ea400fdc015018bb4fddb35bab5da09b3b29049914fc0171280c871040068400b2734077a4d1fbeada4db1e217eb6d712e48d70a410c2d8636012c448699e4594bb76eb1478db1c012, 0xc00412018d49769fbe8200e0580909208c388ae10026d484520430a02a00300000c05800ea400fdc00c5da8ba7dc0900bb2d84ae0850caf90b2f660cc59e41d83e19e89417e732400480000205e0bc001f7b2c0500c5da, 0xd35a653b033e440cc000c401c056cb02511e12c0285d000094fc4ae0f212d5e0590000a80082403005b525da7ee24b4136608c38add012c5029010136a624037a040000062ed68202c2482300704810c280b115148409000, 0xe53980600bb83aa38eb4fee01b43288ca528fb770590001001282ab2c054070c40677e8055ed1040a402dda7efcb77a14b096d9936bfa8b67f1e273d9aa6c9f604200003b52015ee01006259604a164fe05d0f393c39842, 0xf40003d5896ce1d00064101818e5cee7c7a140156828ba2c34ae420f99772f96bc6d9873167913817236c3aeced6db0de5c62dc437800055769fb946edad9a10320b741701046d0d80002d843080096fd0030157b4410eb, 0x166414619b674e824cfa8a1520b449c200b80f39f8080100002c88a01818c65af5973b9c20025e9c13727e3ec7b2b8998500541b03787475e2ae1a05860b3583d3677ae0e4e20c3072002d889a0f56dae23810f4003798c6, 0xca20203cce604403005dc1ee01b5a7865e3a8fb816eea520200002508616c3cce6e9ccafac8220e421c408220000881d0880440002ce51d481001282a1152b806063973d381cf3434dbe79d6867d5ad349ec8defac0b2725, 0xf20ea7374e10aae41e000213bc6ed682074003ab82ac2ee1c0808a1d620cd37913b30801c8000b210012ea40103ac84883e681879d686bb4ca5f53d17dfb237beb0d045908506216bbc5dc4ae170020000590b610c20025, 0x16c280438f64fc9046dce61b00005b0a010c0081616e05c0383eee033d12c7bce6480310003ee1080c0147eeca4712b81f00f4ab0cc09afa826800764498268003ee3a8238e20840000304004a1082185b0b202199039, 0x28690b5a7250dfac7249e4e74f2f229b23a5b117231b0e41bc00242d69c94a199d187cd399b77d63924f273a797915f81b23a4b176257c0fc1c800242d69c9749943186ddc181cc116d599a9b63001be8c06f001a491d86f, 0x3c002ed45d054fddb35bc047bfb52420b756bb4136765216c2804301802f095c1b5e227b8097caf909bc5b6b8997aff0526e59833d767cc79f21c6656bd99ef73656c98d71a06c2e90885606f1820780f000e69ccc6199d, 0x3ee0aaed3f7652d9add0200d80b87103207a0d3b6ab8640fab9a06f001d0423966e69ceb433eac923b0360000787dc0302a09a18875358e826f023935bb4fdd94b66b79a900f063973d3bb6e491d84bf669bddb7cb77a045, 0x6609c198002a240c1980000dccdf71040556580a80ec51dc3520be03c100198251897eaf682900afdd9484b25e7f11286e9ec0d80f000e66fb8821f70de13cae01805c3880f00000c0f00f06f00c000378ea0301bc00628, 0x7881140f0007dc41027818bb4fdd7900800001b99bee208078198083ee13c2686200c0001e006e661007582503c164040390f3c595c8080001000f006e66fb88202abb4fdd94b6625f6f01380809c5701e0007ddcccae068, 0xe5afa1e7ee053c7235a3c4c8a018150ea6b06f09a842bb4fddb35bcb5d6e81c05f0410825c86aa819483eca4050000046f4e5a7dc3781e08e598aaeb47d009de21c808a078006f4e5a0600a3f7653db55c3202adac35a265, 0x4e0037aebe03c000fb82ae5bbd00401e2b830cb3155348fa0138ad39152f6505320a10c283ce0500040c01616f769fb8e202e01db303e23233ed75ba6fa70404000de80200f15c3485986195515b52c2985b0a00a01382b, 0x652fdc160240027df7f3b017e41daf4e22f66d45c8750560000c5da8ba0ef3cdfd05000004095747cd00c03dda43f40dba73ee0505e00107001c160430a102c2d81604801a1001719e19ae083ed510d42b8651feff377565, 0x362540f0d7da409c190283f02501585aec026c4854006794bb72259483711508694d5ff0701f634da15f512b895042901e000ec80f81f001a2f4781f03e00004e9b0660000409574606dd38cc0302f01e8f8bb5a09b3c5d, 0x3828943218603c000041f709a38b228bc03625749ba7d9407cca01f001bd82601f0001402d8430020e0038970300b0fbc0b0280aaed3f76cd6ead76826ce05812008e69ccc036b4d6a17c103c47be699213a663c3e01e8bc, 0xd77502173fc0ae01c000433ee1400083800e8a42d8970317680b01719e02ee099cdde1b432c3597007ed92ee1f4baa2a0070012d25b30103e0000083800e7dc0a0500860a80c5da7eed9add5ae02c0900f72503e05c6783e, 0x47ee9dd197e1faf10ef02b7ac6ca71f941364c9edbb045b0fabf9c600e0000c5da7eed999482c02c09000808e687dc150430a016c0a03881607b9d0071c40c81403d178254319f87d5b4b49a3f746250bf0fd7880adeb760, 0xd8fc1319a4413769fbb660844d5ac1f7054638288170000239a7333ee01815001048060165da7eeca7413666cf6badd007c5365b1406f05d7245f39a041914710326d8e6f928f807a2208001b12a332d509e7d5b4855693, 0xc500d8153f76cdd9c0be45e4bccfa0bf0324f2cd96b1b784d4de35800c06c2f3fc94b5206801e001d0423f332863a994a42d681b1f8192d261a358ddad04d9e2e8426b1bf8380a603600003847011ccca1f361d4ca5216b4, 0xd681b322f25e6650fa0bf0324f2cd97364c6690cee930d1ac0155da7eed9add5bc26a6f0fb806c502f9cd0360ec07a799ea3f9522bf87f03c0000400708e3a994a42d681b349868df050f9b5dad04d9ee48c5c52e6cceeb0, 0x485ad036143e6cfc1319a403c16c0be45379c97a09927966c89adbc0715203fe521007f00fb58d04d9c216930d1ac62ebfcdfc298280433ef39b5446dcf99eaff063e9d2e40f8007341dabf81f00005c038ea65202023a42, 0x1815008e6601c7574137811c9adda7eeca52114333ad9b5a693e6d6f2d77250d81a322bf0d6098cc91a4796748d901703c0e2a46527f81fc401fc03e06dbb87e5855dc0380000c0239982a00e3aaed3f76cd6e994847, 0x3f808a90d6d017707816ee0dace832f1da5205c000080b610c038061620e8129339e60480000700d7e8040b10743ac998611019141c8381e92b804000bf401c040380021ec3c8080017e8038060241e6571330f63d040008, 0xde8015b345b097cf4fe56f00a0000380605410c2d8080259280180a04d7b6799fc05220aed3f7297bd1b345badfcf40400001016c218070240d012ce602ecc842f4e572048000070860200305b0240d012cf32667aa73651, 0xbb42bf410460240000462801c01c150050240900c092149769fb80426cd9b8d8e2b74400106f4a62014000050100380ad9600e018128c40bace4f51fcf120480000801c056cb00700c0ab2500a04d7b462029105769fb94b, 0x6035a1a8bd76cfc93529cb0381631609683f3582e02d34f6f47c4c82386fa0972d2962b2cd0070011773167900c000030070116580a80e00b7e8090c40f394499873c9e05f4d0050000263a817000016fd00800e060490a4, 0xa089155ebd766032f7481aef0a0e0bd21c831b003007b521721f41005a4707c007000014128c4c5203b51e59c502facb5fa0f393c50815d5b9440babd48b411986e919606bbc417c831b00305555fd249647c3df42141d21, 0x400482347ea104700c0080000083b81800001403dfa01dab72cd96d47a9727e3b02ed01fa812000014075faca201f56e59b2da8f52bbf0338ec0400000b7eb140be01da8f56e5902b65b148251881e728d08c9e05f920a1, 0x300487a0d003404720c6c0371c048d2c00e00004efd0360000280e0ab774680f4d5b966cb6a3d4a72ed4044034068000098d20680001915f7682368203000002807bf58a05f00ed4796714e51011769fbe826ccd9ee55c9, 0xb2c0480d0160231b3208120000140380ed5b966cb6a3d4a3d06855e1880580df898e005800005d5b96751ea5024061a03f502400004c8b03000004f110240000280e04a3138a808000014076adcb365b51ea5c517e803808, 0x60000282500801c2d843bcccc80187b0c63ac8486101e035f786d0ca4001f8c3ee75b6799fd006000028070b610c050040280eb8ace666404042f4e5440100000501d967568070100480c8040231c80d00700001c0400e, 0x65793e960ba5ebc770f34a646e7454db79addf8e782f79850402000006010be046bb5a080200000a01c2d843cb33387a0380077e828037680032960630080000380300800c000141bc0100000500e16c2182500796756cf3, 0xd902cde5bdfd69c96ed3f76cc3d01c645e75a1b5801074c826989d5107bef51ead0f218f52b2bc9f07e7451406a048001513d0040000050077e80385b0a010c00838cb3ab75186799dbec7a6510082bfb1e3dc7c03031ea5, 0x800efd0070b610c1c659d4733b7de511d642799861bb4fddf7e45d91bddefb66179ceb430b3215ad358010398e9904812b836c08cdaf0cbc759bd50024000028040077e80385b087966676511d7ccc848617de2f0a1ef7, 0xe826f02388501e037b2f73a101b43286007f594008000067dc0200000a01c01dfa0081e4097570f63ac84f330c3769fb8857df917646f77bed985e73ad0c2cf5a5bc187dcf58010e4bd95d30142d200c0000244c05000005, 0x7014031ea5657502921bc15f933b18ba9d18f71f71dc3c07409b2369ad3d76aaf7aee74085680b0b004213e02000004f2102000000805d4603c0000100b964068000020175680700000c02005eaecc8070010c610c2d8ea, 0x1a01f5281200002f1401000002ecb00c0000140080701a03c018430a016c1c0800283d00800cca602ee081c12f768e586dbba1978eda808949d6f2ea9711517700b0000100280101a01c0780308616e79dfa1003d00a067, 0x2c04007e1ec42d280155003a000010210040000c00100a72c0e0000161540c00002a0140081c02e0000581502a00005e2902c000080be0280000601000e0340180b0249172689102e06808e411d40663601b0260000600f, 0xdfda1411da821c94556705be4ba80e8000020480e00c03003c068070160100181d1d46f008d40e4406ad427fc99316c6e2d4a3c340d00000a03c058030835000ee58c820781901d00001c0780d016070020050a81c40f000, 0x120000b01400800c0900f01a0700380b02006b957241d4d6023842011769fb81183f0f9b301db940241000e010000a893a01c00004da80aa03ac690e4a3ab2594691f402400009d071774105501d65bcb64cc9b6360ff60, 0x2c00c0581002e0480e0150020600200f00e0379201ae54f5c04049816471e60f801390576819cb11b20fe1ec4206c0334a0d2cb02b4b327e966392ac9d6536bc80ec92a3418008000e801880e00002c018050081040f0e2]
private def sub_c_0_9 : List Nat := [0xdf60db20aed032c9b2c46cc3d8840d802e9e1a5b3d1f3d32ce0fd504b3d804c87866001a05c3e0ac3809f9018451c82409fba6025560f820e1ae9385cb7a2b39a164198fd8aa04ab4e0040000f00e03675d6629a02400014, 0x2008018260020000080a0060000080326a00800013002004000030160140680f028010045083781040081e06400400005016070090100180500081502e0100380d03000c07816011420de041]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9
private def subTree_s : CTree := (.leaf 11 11 2047 63 4009 83 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
