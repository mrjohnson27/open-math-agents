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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, false), (86, true), (72, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x5e14b0006e04b0005e04b0003e04b, 0x70630003e24b0007a14b0006e14b, 0x4306300023063000130630000b063, 0x4506300025063000150630000d063, 0x31063000490630002906300019063, 0x2c0630001c0630006106300051063, 0x5806300038063000640630004c063, 0x1c06918b1c05918b1806918b00068063, 0x4d4710004947101c06928b0c05528b, 0x496710003967100055471000514710, 0x4987100055671000516710004d6710, 0x39a7100055871000518710004d8710, 0x49c7100055a710004da7100049a710, 0x49e7100055c7100051c710004dc710, 0x5a471000560710004a07100055e710, 0x3548100056871000526710005e4710, 0x5948100051481000494810003d4810, 0x4d68100049681000396810005d4810, 0x5d6810005968100055681000516810, 0x5988100051881000498810003d8810, 0x5da8100051a8100049a810005d8810, 0x49e8100059c8100051c8100049c810, 0x520810004a08100055e8100051e810, 0x5e681000526810005e4810005a4810, 0x3d491000354910005aa81000568810, 0x55491000514910004d491000494910, 0x49691000396910005d491000594910, 0x5969100055691000516910004d6910, 0x49891000418910003d8910005d6910, 0x5989100055891000518910004d8910, 0x59c910004dc9100051a910005d8910, 0x4a0910005de9100051e9100049e910, 0x5e4910005a4910005a091000520910, 0x5aa91000568910005e691000526910, 0x49ea100051aa10004daa100049aa10, 0x5a4a10005dea100055ea100051ea10, 0x49cb10005aaa1000568a10005e6a10, 0x59cb100055cb100051cb10004dcb10, 0x5e0b1000520b10004a0b10005dcb10, 0x5e6b1000526b10005e4b10005a4b10, 0x4dec100049ec10005aab1000568b10, 0x520c10004a0c100055ec100051ec10, 0x5e4c10005a4c10005e0c10005a0c10, 0x5aac1000568c10005e6c1000526c10, 0x5a4d1000520d10004a0d100049cd10, 0x568d10005e6d1000526d10005e4d10, 0x5e6e1000526e10005a4e100049ee10, 0x5e501000526f10005a4f1000568e10, 0x569310005ed210005ab010005e7010, 0x4d461800454618003d461800354618, 0x458618003d86180045661800554618, 0x45c6180045a61800558618004d8618, 0x56661800526618004606180045e618, 0x454818005aa61800568618005e6618, 0x516818004568180055481800514818, 0x39a81800518818004d881800458818, 0x45c8180051a818004da8180045a818, 0x4608180051e8180045e8180051c818, 0x5e6818005668180052681800520818, 0x3d4918005ec818005aa81800568818, 0x594918005549180051491800454918, 0x458918003d89180051691800456918, 0x39a918005d891800518918004d8918, 0x51a918004da9180045a9180041a918, 0x51c918004dc9180045c9180059a918, 0x520918004609180051e9180045e918, 0x568918005e69180056691800526918, 0x51aa180045aa18005ec918005aa918, 0x59ea180051ea180045ea180055aa18, 0x4dcb180045cb18005aaa1800568a18, 0x520b1800460b18005dcb180051cb18, 0x5aab1800568b18005e6b1800526b18, 0x460c180051ec180045ec18005ecb18, 0x526c18005e0c18005a0c1800520c18, 0x5ecc18005aac1800568c18005e6c18, 0x460d18005dcd180051cd180045cd18, 0x5ecd1800568d1800526d1800520d18, 0x526e180051ee18004dee180045ee18, 0x568f1800526f1800568e18005e6e18, 0x45452000569318005ab01800527018, 0x456520005945200055452000514520, 0x3d8520005d652000556520004d6520, 0x55852000518520004d852000458520, 0x41a5200039a520005d852000598520, 0x55a5200051a520004da5200045a520, 0x55c520004dc5200045c520005da520, 0x4e0520004605200051e5200045e520, 0x5e0520005a05200056052000520520, 0x568520005e65200056652000526520, 0x45472000354720005ec520005aa520, 0x5d4720005947200055472000514720, 0x4d6720004567200041672000396720, 0x518720004d872000458720003d8720, 0x4da7200045a7200039a72000558720, 0x45e720005dc720004dc7200045c720, 0x56672000526720004607200051e720, 0x454920005aa72000568720005e6720, 0x456920005949200055492000514920, 0x458920003d8920005d6920004d6920, 0x5989200055892000518920004d8920, 0x45a9200041a9200039a920005d8920, 0x5da9200055a9200051a920004da920, 0x45e9200055c9200051c9200045c920, 0x5de9200055e9200051e920004de920, 0x5e0920005a09200052092000460920, 0x568920005e69200056692000526920, 0x51aa200045aa20005ec920005aa920, 0x45ea20005daa200059aa200055aa20, 0x568a2000566a200055ea200051ea20, 0x51cb20004dcb200045cb20005aaa20, 0x520b20004e0b2000460b20005dcb20, 0x5aab20005e6b2000566b2000526b20, 0x460c200051ec200045ec20005ecb20, 0x5e0c2000560c2000520c20004e0c20, 0x568c20005e6c2000566c2000526c20, 0x51cd20004dcd200045cd20005aac20, 0x566d2000526d20005e0d2000460d20, 0x4dee200045ee20005aad20005e6d20, 0x526e20005dee200059ee200055ee20, 0x5e6f20005aae20005e6e2000566e20, 0x569320005ed020005ab020005aaf20, 0x416628005546280045462800354628, 0x558628004d86280045862800456628, 0x45e6280045c6280045a62800598628, 0x5e6628005666280052662800460628, 0x4d482800454828005aa62800568628, 0x456828005d48280059482800514828, 0x4d882800458828005d682800516828, 0x39a828005d88280059882800518828, 0x5da8280051a8280045a8280041a828, 0x51e8280045e8280051c8280045c828, 0x566828005268280052082800460828, 0x5ec828005aa82800568828005e6828, 0x45ea280051aa28004daa280045aa28, 0x568a2800566a280055ea280051ea28, 0x59cb28004dcb280045cb28005aaa28, 0x526b28004e0b2800460b28005dcb28, 0x51ec280045ec28005ecb28005e6b28, 0x566c2800526c2800520c2800460c28, 0x45cd28005aac2800568c28005e6c28, 0x526d2800520d2800460d280051cd28, 0x45ee28005aad2800568d28005e6d28, 0x5aae28005e6e2800526e280051ee28, 0x5e70280056702800527028005e6f28, 0x4947300045473000569328005ab028, 0x458730004d67300049673000456730, 0x45c7300049a7300045a73000498730, 0x55e7300049e7300045e7300049c730, 0x5e4730005a4730004a073000460730, 0x45aa30005687300056673000526730, 0x49ea300045ea300055aa300049aa30, 0x49cb300045cb30005a4a300055ea30, 0x45ec30005e4b30004a0b3000460b30, 0x5a4c30004a0c3000460c300049ec30, 0x460d300049cd300045cd30005e4c30, 0x49ee300045ee30005e4d30004a0d30, 0x5e4f30005a4f30005e4e30005a4e30, 0x569330005ed23000567030005e5030, 0x51aa38004daa380049aa380045aa38, 0x49ea380045ea38005daa380055aa38, 0x5e4a38005a4a380055ea38004dea38, 0x4dcb380049cb380045cb3800568a38, 0x520b38004e0b38004a0b3800460b38, 0x45ec3800568b3800526b38005e4b38, 0x4a0c3800460c380055ec380049ec38, 0x526c38005e4c38005a4c38004e0c38, 0x4dcd380049cd380045cd3800566c38, 0x4e0d38004a0d3800460d380051cd38, 0x526d38005e4d38005a4d3800520d38, 0x51ee380049ee380045ee3800568d38, 0x568e3800526e38005e4e38005a4e38, 0x45aa4000569338005ed238005a4f38, 0x5daa400059aa400051aa400049aa40, 0x59ea400051ea400049ea400045ea40, 0x5eca40005aaa4000568a40005a4a40, 0x5dcb400051cb400049cb400045cb40, 0x5a0b4000520b40004a0b4000460b40, 0x568b4000526b40005e4b40005e0b40, 0x49ec400045ec40005ecb40005aab40, 0x4e0c40004a0c4000460c400051ec40, 0x526c40005e4c40005a4c4000520c40, 0x45cd40005ecc4000568c40005e6c40, 0x4a0d4000460d400051cd400049cd40, 0x568d4000526d40005e4d4000520d40, 0x526e40005e4e400051ee400045ee40, 0x568f4000526f40005ece4000568e40, 0x45aa4800569340005ed240005a5040, 0x55aa480051aa48004daa480049aa48, 0x51ea480049ea480045ea480059aa48, 0x5a4a48005dea480059ea480055ea48, 0x45cb48005aaa4800568a48005e4a48, 0x460b48005dcb480051cb480049cb48, 0x5e4b48005e0b4800520b48004a0b48, 0x49ec480045ec48005aab48005e6b48, 0x4a0c4800460c480051ec48004dec48, 0x5e4c48005e0c4800520c48004e0c48, 0x45cd4800568c48005e6c4800526c48, 0x4a0d4800460d480051cd480049cd48, 0x526d48005e4d48005a4d4800520d48, 0x49ee480045ee48005ecd4800568d48, 0x526e48005e4e480059ee480051ee48, 0x5e5048005e4f48005aae48005e6e48, 0x5a4d5000569348005ed24800527048, 0x568d50005e6d5000566d50005e4d50, 0x566f50005e4f50005a4f50005aad50, 0x5ed250005aaf5000568f50005e6f50, 0x526e58005e4e58005a4e5800569350, 0x5aae5800568e58005e6e5800566e58, 0x527058005e5058005a5058005ece58, 0x5ab05800569058005e705800567058, 0x5e4f60005a4f6000569358005ed258, 0x568f60005e6f6000566f6000526f60, 0x5e5060005a5060005ecf60005aaf60, 0x5ab06000569060005e706000527060, 0x5e4e68005a4e6800569360005ed260, 0x5aae6800568e68005e6e6800526e68, 0x5e706800527068005e5068005a5068, 0x5ed268005ed068005ab06800569068, 0x526f70005e4f70005a4f7000569368, 0x5ecf70005aaf7000568f70005e6f70, 0x569378005ed27800569370005ed270, 0x99062010910620100569380005ed280, 0xb1462010b9062010b1062010a906201, 0xb1882010a988201099882010b946201, 0xbd222010b5222010b4e22010b988201, 0xac883010a48830109c883010bd62201, 0x9c8a3010b9ca3010b1ca301091ca301, 0xb50e3010b4ce3010ac8a3010a48a301, 0xa20c40109a0c4010bd4e3010bd0e301, 0xb4cc4010ba0c4010b20c4010aa0c401, 0xa49040109c904010bd0c4010b50c401, 0xbd504010bd104010b4d04010ac90401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbd0e5010b50e5010b4ce5010ba4e501, 0xac925010a49250109c925010bd4e501, 0xbd525010bd125010b5125010b4d2501, 0xb2506010aa506010a25060109a50601, 0xbd106010b5106010b4d06010ba50601, 0xbd126010b5126010b4d26010bd50601, 0xaa507010a25070109a507010bd52601, 0xb5107010b4d07010ba507010b250701, 0xb5127010b4d27010bd507010bd10701, 0xac9280109c928010bd527010bd12701, 0x628831105a883110bd528010b4d2801, 0x62c83110ba883110828831107288311, 0x730831106b0831107ac831106ac8311, 0x628a31105a8a311083c831107b48311, 0x6aca311062ca3110828a3110728a311, 0x7b4a3110730a31106b0a31107aca311, 0x9ad4311062d4311083ca3110838a311, 0x839431109b14311073143110bad4311, 0xab1631109b1631106b163110ab94311, 0xabd631109bd63110ab5631107b56311, 0xab9831109b983110ab5831109b58311, 0x828c4110728c4110628c41105a8c411, 0x6b0c41107acc41106acc411062cc411, 0x62d4411083cc41107b4c4110730c411, 0x62d451109b9441109b1441107314411, 0x9b14511073145110bad451109ad4511, 0xbc145110bb94511083945110bb14511, 0xb3165110ab1651109b1651106b16511, 0xb3565110ab5651109b5651107b56511, 0xac1c5110ab985110bb5851109b58511, 0xbad46110b2d461109ad4611062d4611, 0xb3946110bb146110b31461107314611, 0xbb1661106b1661109c146110bb94611, 0xbbd66110b3566110ab5661107b56611, 0x92d4419062d44190b41c6110b398611, 0x9314419073144190bad44190b2d4419, 0x9394419083944190bb144190b314419, 0x6b164190bc14419094144190bb94419, 0x935641907b564190b31641909316419, 0x93584190b3d6419093d64190b356419, 0x941c419093da4190b39841909398419, 0x728e5190628e51905a8e5190941e419, 0x7ace51906ace519062ce5190828e519, 0x838e51907b4e5190730e51906b0e519, 0x7314519092d4519062d4519083ce519, 0x9414519093945190839451909314519, 0x935651907b565190931651906b16519, 0x93da5190939851909358519093d6519, 0x9ad4719062d47190941e5190941c519, 0x83947190bb1471909b1471907314719, 0xbc1471909c147190bb9471909b94719, 0xb3167190ab1671909b1671906b16719, 0xb3567190ab567190a35671907b56719, 0x9b987190b3587190ab587190abd6719, 0xb3da7190a3da7190b3987190ab98719, 0x5a906210bc1c7190a41c71909c1c719, 0x62d0621082906210729062106290621, 0x731062106b1062107ad062106ad0621, 0x62d4621083d06210839062107b50621, 0xa394621083946210a31462107314621, 0x7b566210a31662106b166210a414621, 0xa3986210a3586210a3d66210a356621, 0x92d4821062d48210a41e6210a3da621, 0x9314821073148210bad482109ad4821, 0x9394821083948210bb1482109b14821, 0x6b1682109c148210bb9482109b94821, 0x93d682107b568210b3168210ab16821, 0xab5882109b588210935882109bd6821, 0xac988210ab98821093988210b358821, 0xac1c8210ac9a8210abda821093da821, 0x629272905a927290ac1e8210941e821, 0x6ad2729062d27290829272907292729, 0x7b527290731272906b1272907ad2729, 0x62d4729083d27290ab9272908392729, 0xa41472908394729073147290bad4729, 0x7b567290bb167290a31672906b16729, 0x62d49290a41c7290ab587290a358729, 0x73149290bad492909ad4929092d4929, 0x93949290839492909b1492909314929, 0xbc149290ac14929094149290ab94929, 0x9b169290931692906b169290a494929, 0x7b569290b3169290ab169290a316929, 0x93d69290ab5692909b5692909356929, 0xa4969290b3d69290abd692909bd6929, 0x9b9892909398929093589290ac96929, 0xa41c9290941c929093da9290ab98929, 0x629283105a928310941e9290ac1c929, 0x62d283109a928310829283107292831, 0x731283106b1283107ad283106ad2831, 0x62d4831083d28310839283107b52831, 0x9c14831083948310731483109ad4831, 0xa3588310a35683107b5683106b16831, 0xbc1c8310a3da83109bda8310bb98831, 0xb2d493109ad4931062d49310bc1e831, 0x83949310bb14931073149310bad4931, 0x6b169310bc149310a4149310a394931, 0x7b569310bb169310b3169310a316931, 0xabd69310a3d69310b3569310a356931, 0xa3989310b3589310a3589310b3d6931, 0xa41c9310b51a9310a3da9310b398931, 0x629283905a928390a41e9310b41c931, 0x6ad2839062d28390829283907292839, 0x731283906b128390bad283907ad2839, 0x62d4839083d28390839283907b52839, 0xbb14839073148390bad483909ad4839, 0xbc148390bb9483909b9483908394839, 0xbb168390b3168390ab1683906b16839, 0xabd683909bd68390b35683907b56839, 0x9b988390b3588390ab588390b3d6839, 0xb3da8390abda8390a3da8390b398839, 0xbc1c8390b41c8390ac1c83909c1c839, 0x73149390bad4939062d49390b41e839, 0xbc1493909b94939083949390bb14939, 0x7b569390bb169390b31693906b16939, 0xbc1c9390bb989390b3989390b356939, 0x9b149410731494109ad4941062d4941, 0x9c1494109b94941083949410ab14941, 0x7b569410ab1694109b1694106b16941, 0xab989410ab589410abd694109b56941, 0x61082000590820004908200041082, 0x4c0820006b8820004b88200069082, 0x42102000648820005c08200054082, 0x621020005a102000521020004a102, 0x6b9020005b9020004b9020006a102, 0x649020005c102000541020004c102, 0x5b202000532020004b20200043202, 0x5ba020004ba020006b20200063202, 0x5c202000542020004c2020006ba02, 0x4bb020006da020006d20200065202, 0x64b02000543020004c3020006bb02, 0x543820004c3820006d30200065302, 0x6db820006d3820006538200064b82, 0x5990a0005190a0004990a0004190a, 0x5410a0004c10a0006990a0006190a, 0x5298a0004a98a0004298a0005c10a, 0x4c18a0006a98a0006298a0005a98a, 0x6518a0006498a0005c18a0005418a, 0x5c28a0005428a0004c28a0006d18a, 0x6da8a0006d28a0006528a00064a8a, 0x6d38a0006538a0005c38a0005438a, 0x6b992000639920005b9920004b992, 0x651920005c192000541920004c192, 0x652120005c212000542120006d192, 0x5c392000543920004c3920006d212, 0x6db920006d3920006539200064b92, 0x6ba9a00063a9a0005ba9a0004ba9a, 0x64a9a0005c29a0005429a0004c29a, 0x4c39a0006da9a0006d29a0006529a, 0x6539a00064b9a0005c39a0005439a, 0x543220004c3220006db9a0006d39a, 0x6d3220006532200064b220005c322, 0x5c3a2000543a20004c3a20006db22, 0x6dba20006d3a2000653a200064ba2, 0x5432a0006bb2a00063b2a0004bb2a, 0x4c3aa0006db2a0006d32a0006532a, 0x653aa00064baa0005c3aa000543aa, 0x543b20004c3b20006dbaa0006d3aa, 0x6d3b2000653b200064bb20005c3b2, 0x240000000c000000040006dbb2, 0x64000000540000003c00000034, 0xff400000094000000840000006c, 0x101c000010140000100400000ffc, 0x1044000010340000102c00001024, 0x10640000105c000010540000104c, 0x108c000010840000107c00001074, 0x10c4000010bc000010b4000010a4, 0x1104000010e4000010dc000010d4, 0x11240000111c000011140000110c, 0x121c00001214000011340000112c, 0x123c000012340000122c00001224, 0x125c000012540000124c00001244, 0x1284000012740000126c00001264, 0x132c00001324000012a400001294, 0x134c000013440000133c00001334, 0x138c000013740000136c0000135c, 0x13b4000013ac0000139c00001394, 0x23d0000031d000000ee0000015d, 0x246000002b5000001d6000003fd]
private def sub_c_0_0 : List Nat := [0xccf8930f800cd18780d6230340033461e0358880d000cd006b10e1e0019940c81ac400680066503387c0d000ccb8780c800c5002004000cda0400c81acdd8cb380100018b737e700018bb1866f0018a715e6e0018a00666d, 0x34e3313000cd4069c362500188b11e20c4259312000cd4069c46230019b00d38ec440033601a71b8840066a034e1f100000359ab1381a00187f3381ac4c0680061fcce06b1281a0019a30f1e93d20033461f3f87f00001a, 0x7123102f93f70ade5c7060420f09e33c510c95dd9bb94eeee9cc1a96f200333377708df9c98c40bee141e86078af081f086742e240001acd8e25c2000cccdddc1b84186e0c0001acd4dddbb800c4388312e262c389c0066c, 0x6f2e389f8d6730f0843084ce2ec5d603e0be431dfb980019980d377cd8e1335b8e186e08430847599c529bc771e43738800774e00d4e71001999bbe6a186e08f20600bcec5ce1a61daecdcc000cd59980d66ccd6df9c9b86, 0x34c427391a7216def39800794f241fe72000ddf33379186e09cc162ce2e6000666708ddf358c470a0f461bbf784181d888534cf25e503e4aeecddea7776ce010998374d9c400377cd8210433aa77e0033301a6ef9b061b82, 0x70a311c103c6f2791c6671ce6f09d8baa1d4ca9ce3c10bb9d00066c035999bbb84cd6e309fb8ece2e086183cce8951c0981742e98d310934e595de9f53ecebdcb214ce20033601a7184ff39bb17423b0c0392ce800333385, 0x730e14623820799d0b138e27e35b3a9a6766e8c3086207ef11cc000ccce11bb962188e081e1e4762e7d08b8b752601c7bc721ce973a80073e18507bb378c21c1fba273e001e2b9f07e58dd4b9f001999c201acd99a9bbb98, 0xccd9a80d66c70ae209f8d6718e3dca9631dcdf5e0bc321c221083b073000335e6c6eee133301acd4de5cc38827e359c637f72a31030b8207830c313c178820c4403f758f29083b176c69d3bb816f20033337770806b36379, 0x188e081e0611d6189e23c32fee6000666cd6e11bbb7907aab92a385702311c137e302e633a0d62c59c73b379000e1335a5472eed4c09a77439d80001acd8e3b3a8d61ac00336377766eb0310837839d40008834cf1f3a000, 0x6eee21c3b8d2c2695c610acec7d5bf8c4ce4e08d390b186decfa8003ea95dd19f5000e45e490bcec003333840359a9bbe6c6f2e35c38c4704df81e1e42c2e31cc39573a7d42ebc1106221d6671001999c2377cd4068f2388, 0x7047d4f2164726e19c70600be3ade2bc63047d4003846ef9980d66ace2e1461b8207ae21bf9f5726e183005f1d6f15e32573ea0033566c034e11bbe66ce2e1461b8207ade5c6b872c27d5dfbb1784180fa800cd406b36666, 0x3c8e1c69b8c2c4e38f91a6218ef9d1255738001c201acd99a9bbb8e70e0f5d9bac1da211ce3c20bcde400384ccc06b36377cd430dc103d70c34dc69f277ef083005e73695c0066c0359ab33377708de5c3b8dce2e141e8c3, 0x6f2e5431210782358440d6001999c2377cd8068fa8d37187c92bb85188e081e1621ac21f3a3a24aade400384ccd9a80d66c6ee7d53c03d186e086237f4ae791c38d37187c8b138e6f2431ce3ab0c0211e12570019ab3601a, 0x70a311c103c3ea9e06b1f26f2e5430862786f112a8d600199b3501acd895dc29f54f0e1dc69e43e4e55c63983e40033501acd87d53c0d670ee34f21f2710e55c60eb1ac003333846ee06b3625770a311c103c3ea9e069b8c, 0x1ac001c18d31a60033601acd4e11bbe663ea9e12bb85188e081e0d670c34dc3b8d3e4591c767510e220853c779095469800ccce11bb81acd4359c325770a311c103c3ea9e1c43950c23ac313c3788954f9000ccce11bba57, 0x724e246a9f500034dc266b770f152a2550019a9c1e66708ddc0d66c350791cdb861ac3b1c2b7d188845c103c3e4f0441bac75459084b8d3ea001c1e66708ddc62382078850313a479820cf9000cccddf350c37041802f39b, 0x704df8b20c371ce146a2573ea001c26660359b069b83cd6ddf350c470430c1e38771a790b267510e221d93bb748f0430a770baee5cd8ec428df52b8000359a869b84cd6e0cf239b70cec8d41f57709552a18278ce8c75a10, 0xcf8001bb85ecf600069bb8cf400069b94cf200335a77cf000335b844a79dc000d376f9d4000d37659c8006667059c4003830c2e7000383188e30001f54f0de40066a73a9e00066a706ddc0d66cccc791c339b3ea3a82fb8d, 0x754003363aa106001c2666034e0c69b77cd79b33481927ee38623821860f030bb272821c84bb30c4f05db8834eeea9c0bbd420089cf061001999c2383cd4ddc62382078184753b37362202ebc10c2001bb883cfa00333385, 0x19f33fe71ce59e52ae801ac181d89e4c46dfc6a681000e0c42e80000ddc61e7f000e31ce67176e189e267e000e11bb83c76e0033c677c4988b11e72cf39e8f21f5cf6bab12e7c782e3338b7ecfaea9d90000c2424f9883, 0x354ea80066c759a18003770bba140066a737a100038310e21c00255d02bab42681000f133ae77d080012ae79ce47d5bce23cfd9f1bfe81d059fc6b627ce269486060796ec5df6834acf2b408006ee21341800708ddc1ee82, 0x19e5e21e4d0a9e1e2000d049533e3817199f8439816fcf01d9a56d1000335b844a89500038307fa1c0039c7319e5cc000706e61cc000cf8e3338bb710edfb42685782e7b3ee8675588310e242c8351cab9cceb9e1c0bbd, 0xd18f100013fc40e4744e76d143b345e717849e1dbe85720f048768c0019a9c1b770359b3331e470c3a82fb8d704df8b20c371ce146a257d16001c185fd14003103b17279d8d2e760004ff100d41aae55dca573eb9ef3e689, 0x5d5897473c2212ca9dd68fd20000b29f375ba3c006250c39f3418d6785a3800675cf19eb3be81cf3a35e1e7c2fe35b46800718e733f671ce59e5dbe7f0c4f0de217fc4ba340067c71821f38bb7754e61e0687301a21e2623, 0x1a433eb2ace2f09c667c1ac58b4a626d20000b2962d25a4cd4bca30060dd3694001a45d6909d260019568375b9cf490007079cf39800d2059748ba476f9c745680762eb747962d1da40000d3777a4400672cf39d4f21f5, 0x2139c9d5a12766f012b696000e0dc4b89000597416944a99f1c0ba47186a4d53bd779a5712b7e2127cc41e9500095341381d28588c0ba6d2a00069bbc778003363ab756000b2e90d05a533e3a47199f738e90000e1157694, 0xcf389841ba6212601d5bc0425a58001657486a5c5695c4ba59213ab213a5f4c1f31ac1873e696000f08871aa716e5cfa698000df9d8b8c78b9f34b8006ef999c18d32c435861b820be841ca3c578c609e2800c4a20dc4ba6, 0xc4c3af11e2476442410699107a434d000701a5f429f5d3200069b99d2e00311623ceae59da39c425a40d4e7c757a5b4ae7f306e49c43ca04008000665cd208010000cd59b00d38e710de9be165710000b2ba4353a58f2162, 0x1dba7800622c4789713162d3a0034de7ccff9c741672d03a034e3bed34183113c21d7a0f13e86219a680038307da700038c7399c746862d3600339675cef9e1d93c1cf5a374d0ebc4d89d0890c761a199568d000bad08672, 0x6b3666accce50f21a870cecc9f8eb1dce352bb9b70aba95716471a003363846eee8dd6182720ab8423c255c0006981acd4e51c38ed218ecdca000ccce11bb81acd4e141ebc64acdfddc9803e8e19c58d5d3e00313e9d, 0x108efddf3ac07da7dc88d572e17de6b9e3520f4003846ef99b35b831a630dc103e1880f47737a6f884cb33a974a218d5253774ec53b8600beee02f8000359a92b2536fee18c0253000e13358d31a84fdbfb9071a94ddda53, 0xedf38b8ccf860f3be942ca790b1620c4ceff49bca35218000690d2c17c0068d5d6ed81f0ed0401780039c5d788310e24424351bf9e43ea0f41f000cd4069c26666ef9b1c1b9370ce386a13f4aee141e8c30bcf09c1086, 0x10cefddf3c54a60033fe713eb9e74568477da00d3086798ef33c380d2059800672d039d73c67acf79f043e877803b80069a5d63100069ad3da6f3e67fce3a084368074af09de0d6cf0e002f2146f83bb11e22c4817c30084, 0x78c3bd29800cf86012b0d6d1da7c41bb8000e893be72424909c367c7199c5dbb9bcfaf01d9bcc4ada15c9bb63007db11b8a1aeeb00067fcf821c443c87360034167f7939c5dfb86000f2348e774ee0033fe71d04599753c2, 0x78aec5e40000440f9e2800ce59e740e9a6f23bb42aeace39e9c6680d389533c67c4a6e85e33c270060b41b95740089dd0d43e789f4310c0440000ce6904408800624c4588f3e682cff9c5c4253d39a07453acd00ec5dc392, 0xd4a003401a5ce2eab3fea4001897131a52c2e8b51800cfe21b38ea2001a0b4a67c786e3342e71d420033daeacf8f0dc63b7ce3a8000672cf3a074d3791dda1738e9cd00efb47000c4e210623c5763a3400620c4ede4420c4, 0xd4fa93518007449ddd662227f88352e717199f341386cec587536846fe0f7538003e6353116a6000211bce8ed41a85e33c2d459f343ea3d49a9b50000108f19e16a2cf8e3343e71d189ddd16a5c465935300076ee6f3ee86, 0xcec954760ec001a3b42e71719a7351a53d51a2354ea90004ff46621425aa40067ccff9c7403b1c44351ca37f3ea7901eea8001a7353ea3000211bcea0d47a7338bb7cffa173e3c1d49a800038cd0f9c5e0088d48003506a3, 0x45a2f55000045a2b46000c41a34bfe89001a81df3b1d1389713627d3a5fcf216172ae892b10c7805fc003be6f3aa5e6b91d39a9338e7ccffa24003be763a3b53e887883b34667fcf788f38bc6718ee1c880072389344e8c, 0xd49ab800628b0dab4005afb62ce2d8000b5f6c19cdaf0019019cb390018a0048090000673498831000310621c4989de468dd13a33556abce2e55dbe7fd0a3533e3c1713a933e8ec106950d2bbc70269f5600004483f55800, 0xc464ff133957419ef3e3817189533c671d4a908f9ba876c84759800d5988f58eb0cf89e1c6685ce3ac8006acc464ff12eb04f0e574167fcf79c5d03c6785a30d3bb177c95b588000443b75800071822338eaf0019ff52e7c, 0xd36edcc4628b5f91f2400bcda0271562cce18cf1ae37c94ce6d8587d5a624df9bd7039e34beb4d6ba45e3eb2d6c601e06b7001ab0860874a7ad8003b47839df5a800d599ff3e69b76f9f7576a4d5fa59e66b2d67ad0006ac, 0x6736c2c38d6d77ae9da98a31400356188c516bf23b39b6161f3feb7c4a4ff5c623755aef5d18a779adc006ba702e5c6b6bb001ab312eb8727a109fe224a99e06aeb972417cc1eba000e59c0685d72000110ead700033fe7c, 0xd5862314009cda02f1562cb5f9c323e48c66ce71adb0d5b8dec3e4ad6f9c5c668ccf9a0b5898a3126fcdebbe762e68c069ccf1a5f5e62670c20f54690314000fa162753af0000d3734e68006b7ce2e333e6b13118a2d7e47, 0x3094df5f800cd19a733819292630b94c3d7c0000ce6828851000019cce5bcb7800c5036c7a8cad6e3c46c4ffd7a00332e1f1b036000665cd23c478800ccb87863eb70019970f0ca19400332e691ea3d400665c3e36c6d800, 0xcd2c2c8d800cca46c0e000015b0b190150399bb380150000500de6ec5bb08006280140280011736d0cf608000326d8db000cca45c8b800d80912d7a440019adc22444880030f667487b0000665cd23e07c000ccf9a40c968, 0xc505bf5f944d7c32b5ed04a183e122537a89b040aec203846d49b07521b0f6220dd8a0033461f41a8340054398a82f62000cd187d05a0b00091078b0b89bb0c00668c3c79985800ccea4148000cd2c1d83800ccea4d49800, 0x4440030fab556a0033461f3ee7dc00665c3e3746e800c505bf5f944d7c32b5eec5491b18664c3a89b076127f60fb1e62a0bd8a00333e1ea7b419276c700199d3fa7f0019970f0cc1980033461e3d5b180061ecce92124000, 0x49130f648002887a64551a4c9b280061e4c899000019cd2670ce000c518a715e2d02e06c6d8f51954dcfbab5d91b1d49b07ac5b2400628039af47ac4d4448a506cd81f046d83c4ba74a415ad43d900033422945200334222, 0x597b2c00628c538af1681b02fb24b7a89d96c2f606c8d80003140db1ea32a7fab5d949924851a319b2c00019cd2630c6000915418ce6ca00199d44a890018a314e2bc5a05c0d8db1ea32b64ec09fead763b0733946b656c6, 0x3fe52763485d9c0000ce6829252400668c3e7fcff8002805a25fecd000067339682d00000ce6828050000628194057616c956abcb63ecc0018a0b7944d7c32b5eebfd8a37760815d85b0365af2d8fb14006695e4bc80061f, 0xa09b1400019cd2610c2000c505bf62ecc3ee5135f0cad7b2ff66ed1d833607c6d2001b18ffd04c505bca4a442d1b3f686c256ac1f63ed1000620db4911a097e19d041f1b400061e4be97c00665c3c34068000d7fb3b67800, 0xda800356396cefb4de01f671435f4eeb8786e78c06d4000ecdca986da600042698107b480069bcf9a6b4f2eb7620f876e23cff9c5df6a3d505886b388d04f35cf698d30003146bd2de510656bed8bb3369184d823306e8f8, 0x759b6c006acd059ff38b8cd38e9f6cbb8781b6800022425b64006acd6084f116d80019df436d37987db42b8ace235dc6253dae000da1b5d2fb58006acc47ac75867c798e3342e71daa00343396cefb4b69ed43ed88dc50d7, 0xb616d2d8ed6da79df6c3a4da6003565afc8ece6d85b4da76c76b186ceef01d21f6c444fc6be2571e60369800d596bf23b39b616d2d8af85f661f436d4dabb5b3bed7108313586d8db7b50003be76388f4eedacf8f134dea4, 0xba3b5c006accefac89fe25c4c58f6a67fcf9b55c7e741aeecf6a000c4b898b1163300605d4ed50019e338b7a71835f3e3b9d043bdc5ed40019ad2f25e001ab36a6b5da788f58eb0cf89e1c6685ce3b4c006d4d6b6bf23b39, 0xdbcc42deedf15f6347c11836e2608c0007b8f611789888c2600038315e2bc0013f250a61ad5bdc9447547473dbe0026c6dd3ffb780053ba089236e800c95932de6dc0016f326dbc0000886cedb000e0c49092001ab48ee5a, 0xd59b1769dafc8ece6d85b4b63963246b5d65b58da9b4cef9e12f39a749b636a622d3a94ca11f6d71b5dc6061124ecddc96f28832b3896210e69b3a39b428bab5f4da9ff9fdde3cb300474df1bfdb6df7256dc00d082c28ef, 0x195b8e7fe22dc24ff6ab8f21a35dd9ee30005099c96f28832a5fcff2d5b85e06afcf9a0b3fbc6ce2de86b10d2c469b4eb92dc53688f51ddc6001dfb8ccf9b8800022575b84006acb5f91d9cdb0cb1b5f56d87c4a6ff70000, 0x27c0012093e7bc4f8001aa21cdef0a000b5f91d99339b6384800384500a0000610c2b851b9e11001843096116e984000025087a077200070610c2180070609412800d59b4ed7e476736c2da5b1dac6d4da677cf0979cd6e0, 0x4a278c00019cce5f8bf000d5985b1193fc4b84cf067c7199c5dba78d0af05ca9f6d73853132422c75849f0c21052faa195f3c69067213e001847086475e6bd1d5a41001ab13c3953edae71193fc4b898b193e97c57cf1c10, 0xc2184b099e002402c0b00fcf9a1dc667176e9e342bc1d4b6c71324274f6c2da21db5e58dd467d757a21c7b953e64f8bf1e351294549cbe0770991fbde2480709847127c003329302600033292424800333a9e4a20030f667, 0x24a03092b666d84f0b1e027c8fd4f2c19757056dd51ab85bc159ae8204f8003cf7f232a0800003399cbbadb00184ad7a80c8ece6d85b4b62a0d98a7dab8b0400384506a0c0061f5b6a780061f5828fc006acc2d88c9fe25, 0x48936e7f9bf27d60a8db07623b1f6e20b56c47e62c2650592ee0cbe6604600064dbb593f284be0019b278426001ab19cdb0b696c6d7a78cf9a1dc667176fa15e0ea572b88c9fe26484e9cfb6b9db7b9312a44c218440b00b, 0x6e381000602c0980db96030003e2724f00003306ed049c8003566c5b5f91d9cdb0b696c7246d3231b8f11eb1d65ac09fe7c72a9e312e26719a9357e71d66f01dbea5cfbb80b1a423e65bca20ca756e9cfb21dd732ff6f1aa, 0xb616d324623d63acb5813f22b9f13c625c4ce30496a4ce3acf52e7ddc0908b7944194eaf5f4f0d82f4301815c0967ed081c37477a1b919db81db036ddc280001104fc0c001c184f09e001c18760ec0000c9ba37400303e06, 0xc8ece6d85b4dce08c4946ccf85ec6b5462f6001bbb8404608c006ac867b988cca7db9b9f033d0dd000011043dce000110e5dcc0030facedca000ac97c3393176f00003399cbe17c000067341592b200356118d8b6bf23b39, 0x67349a13420034d69e5d6211d883e1db88f4de7ccff9c5df6a3d51a08b118077ef2b75000d596bf23b39b61920ef1b9c4b6149feb827188b4217b7a181b6e11db05ba738bb7d0b9f74b39e2f60005738ccf9ba4005af, 0xddc3fa926ef001997348fe1fc00332e1e19fbb80061ecce915228003f836d2256297ea4375eec41689cacce691e79530d24dda0030f2614c20033422744e0033461e3e1bb0004c58a041775800ccb9a4829050019a58bb17, 0x7a43061d97b0009129d11b342c5f76d37ae25bd22ecbd95bbe9224ede1bb3796ed001bc4f7453de40030f667495bc400665c3c34778000c3d99d2724e00036cfe6ed48bbbe921ee9cc89e7645f20bbb400668c3c7b8f7000, 0x2de5135f118d82054dd01cd8a046d7e476736c2d0d9fd8580f02614b639236e9ffdcb30d24293dd05ef5d9e47349533c697353ba9e018030617f1168627ebe19567dc4ce3e8d3b07859c5226ed3e8845c646fdceedb3e0ef, 0xdec00379e25b5f91d9cdb0b68e334667cd04efb7ae8034da89e03c950bbd80068c8d4ef83aef5001894f26f3301b55e039a3539e34bef400008b4f6f300006b3544989200323ee704751374000ccb87c730e6001ab0654f0, 0xd2fbdc00377134268006acb5f91d9cdb1506912d85b4d19bd89fe22dee21370ed977dbe34e2f874fb4b6c6d20012127f988df00035668c2fee333e682d3a94c9c3c3867a8f4e109722ec7423b83bce49cd0d5dee0037a6f6, 0x84da5d9d89acf097a106f9000e11552aa000e1153aa7001897136f4dea58b38eaedea003563d27a16bf23b39b616c52228350112769671cff9f73e426d37abd9d89ad5dbde10696d739e3690003eaedde63b3cfae90b29f6, 0xdd0f41e96d2a885eb7083adeb1249c2a78d25e8003777080e81d000d59ba1e93d098b91d9cd44dc3bd49feb8271888bfc338d2a9d55449df39c5c438ccf83023810e78435b3d97a2cc5e800377180300006ac76f9ff3ee96, 0xdb27d9d9ee800191c79115d2388f112f85f6eacbd964d2da5f69000c47a51dbb8870060de539221c5ec006ac1953c0b7944d7d8508c6c5b5f91d9cdb0b696c760e0302b8136159fb42070dd6de2f6c1f63ecb1cc82e62a90, 0x1a1ba0000d39392700038305c0b80038313e27c0066b4c698c006ac231b16d7e476736c2da5b12de328bd6db22b88b745375f0bec796d21e8eaf3bb8adb27d9d997a001ab323915c45b6d22283df0be17d8f2da43d1d5b8a, 0x13f9e34be262c4514df6f58d51af74a2d7a1052099cddea000b924886cf437482eb1acf0dbc9c8663437a80003399cb9172000e692a68c77da01c667cd44f2712e2628ace75f53786db9de86e9b1b1a99e1b74900ba4e433, 0x18de2bdf900006b364578ae00130a453d2c00c40f5a048ff72c9f2e4524c644ea00332fc000beb7e2fcb68bea00334b006000000b80ec5b8a715efa0003306e8f8a01be4006253c8e692a671d18efb4038ccf9a89e4ba5, 0x41a56e47e5a0000673415b2b60033292224400323d89b12002c4e59cb562400603c09bf3043726becff02dc1674d6db7dc2df800301e04c04cedae35d67970edfb6ddf8003016056e3808005f5bed7d1b4efb0019ad30260, 0x79ef782489ac9538b246ff0019b2714e2000e0c248490019cb3c99a3340000c9c4dfc00180261a40914c449391e8ff7ed22ce59e4cd522000ac96ed89a44bfa910001a748a91000aa32bd25992a0fbf40066b70892d25800, 0x911309e96006207ae03c098a715e2dbea06f17e3102e9ff19df8c6a360fbab5bf2982902fddf7bf2c4d2285f158a4d22000c0130d20bf0914f49881ea490660dd2443e2286ec2b396a916fe922669596ffdfb48800043, 0x4f40038070240d13f80000cd187d032060019970f8e1e040007c0dd199c0380c4f3dc54645f00000067341512a2003770fea0fc04000f8244374b9149dff4fcbb8fe87fc0000667cd39a00c97732854663177000064e16ff, 0x1fdc1b780e620b427830003103d78297c50110b830000359aa21442000985229e98a1bb10595991b544e8a3f91fc14000193a27440044f8e2544b943ce08000660dd1f1c013d2db881c0b80f0300006b35440880001c227a, 0xe14000b914989dc24000cc1ba4887c70187e564be450e1000381701e0200323e4848a7a4c40f5c95c0f8370785e5c8a4c4ee0600323e48c94a0d3d2dbb8b1013e110c48e408b7070003d4c41e948bc0f82702e0dc18006ee, 0x5fceaf392ba1b389313916720a15e010ae1a20f38a0fd38ef885000cff9f1d588341e909e5e86d0a221e6f0d0010bcb914989dc30002515b7bc784709879c0b8544e490a4245ee5d9750c8299c8a12377670b001b18ffc8b, 0xc8ece6d8a83b616d0b4915c4788b4b1b4485a5c41e7864aef2910002d16bf23b39b62a0ed85b4c41890b49167205a4002444c2914f4b003103d701e04a456bc0a00e02391efc339b616c6da283e07c2f80706e18982902fd, 0x283159ed9ff44fc2824951a9b3514810a0019c9d5f0327e3b712e2648483f4370ee1aec5df3cbce2e333e69fcf7c0c0032534cef13c254cf0f09d2aea3e8edb8700075788f1169636890b4b883cf0c95de703000eacb45af, 0x895c0c0026148ac02815f847fb9506940a8930949f03000360fbc4aa4400130a453d2c00c40f5c078112210a2d16bc0a00e02391f24023e16ce780704e0d6c2cfdb1e13bbb81260c956d2d0a83a40bf57f3abce548b81e20, 0xe220033915135935127509a64adf888001a74ca990001ea620f4a45601c2f80704e05bb949a90985c15068e620b50f88000e0b5047370f000914f4b0720bc154844ea7e7ff87000214914f48f5c538af16817a45c0f5bb0b, 0xe2113b631ff45289f85701a9b308a89d160e1266a3fc2f89381d5091ccf5a33038bf0001bbb840700e00001acd919a330001ea620f4a45601c2f807041fdc0b77709c4388130941e2113b631ff44fc06a6b0747f40b88f0a, 0x4c09361e82c89d59113f0a60e5466417c49d424733d68c20e2fc0000359b230c61000dddc202c0580000d66a87b0f40066b708935268007061b8370001ea620f4a45601c2f807042603fb816eee1388530e72e237e0fc843, 0xc07813631ff44fc06640762f8939485098cf534730c92228fdeb038884982852be57e7d68a2786ffbf02d5ef0b400069d14a28000088f53107a52280e028c0385f00e083fb816eee136bf2390a4c380f025f85fc1ba903d4, 0x3d29140a00e023c2f80704e05bb87f70f52093a84ecba9a8ff84c4ee14545058e62f898701e040b59c95f849a14f59300388c2168000f53107a52280e0280458070be01c24373d4b5f91d9cdb0b69c107f702ddd89310261, 0x48bc2f80704dddc087f70e2157e02d05a0000447a9883d291407014601c2f807041fdc0b77709c4180f0270f2f89394850989db2c736c6e155342d2fece4afc24bd6070166215324c07424605a000e0c2c8590003d4c4300, 0xa9a8fc2d64a8c20f464d021b4ad8faa780b400310e202239c92bb7f3c87d4b268b07a0f4006274aee71caa5700189f1211171821f38bb3cfee6075baa22200310e20cf8dfcd41e42c8ab86b1110003d40a00e022621801e9, 0x6e59e74be90d2da55db860ce3895c60bbd144e33e4a51acf0aa43bf0f28b1fc111000e0c5d8bb0018931010a4c2914f4b003103d6d781401c04723e48e16ce780704b616c7777021fd6d38770f49ca4284c67d9639905916, 0x673b58570d9cf39d4faab915c00311623222790fa96415c2b8000ae700e5b428ae0018949c622c46dcb48696d2aeaddbaae2139c441b8c1768433e4a51ac8b2a43f815c2b8003b7cef9c5c038c3079f1e367b55c00311623, 0x4c2914f4b003103d701e04215c0ed781401c0442d647e16ce780704b6167ed8f09dddc087f5b4e1dc3d27290a1313a33ecbd8c4548854da7f88d1f8ae4bd4086ce72cf3450da1f50ec109fd042000ddc2104200191c8ae23, 0xc5f8c40befb4febc95ae33e198d492122bf31437e6ec2b36272550bcb59211f90a22354657a4ba12e6021bcf7bc2682d000ce59e4cb398000ac96e6793ea4440001acd91708500002803808db3e17c03860f21b39c82d000, 0x1ca8fe43c6c2fd17000384536a6c002453d2c00c40f5df56bc0a011b6203b8025ee13c13777021fdc3b87a4e521426276cbd8d215fc00002803808f0b01c00312623084985229e96006207a85ac53488789f7c578b6fa81b, 0xc578b717df503605f7de31e1892d4de331983749145cc6b1700026148a7a701e048b91410c5f8bf29822e0005e5bb10595943196a252444f943872ada8b5425052ef7457e0006684308600026148a7a53fa9089551ea230b, 0x36bc8917034fea42255446168fe43c85dfd1700026148a7a5800f58a11d77620b1c742ea8a3fe06001229e93103d77d62de0005314e2bbf0001229e96006207a80ec5317315e2d02fc309245c000109229e93103d701e29, 0x3c87d742aea79f89738a550d8424c169c106f01df210350001bb86c0d8001c18670ce003120423103d5d93f8c523c715c5cc5b91ec4df5df70c37e3f800006b354308600002126148a7a4c40f5df5173860cc1bb7e2fa811, 0x7f06a078dafb676c4796911e8be1c43ab76e5934b6970b4001229e96006207aefae186a316df801d8a7159a80006207a8110378a715e2fc638cf1a9a8c6f0c0d4000df77d712622c46108c40f5df96262e672cf39d4d4067, 0xc9444400430214446a8caf497425cc04379ef784d1110011719c9a87f06a0001881eb91ec4daf8618a715e2dbebbef7e45c001c3092164000108c40f50b4ce723d89b678a478e2b8618b6faefbdf81680005ac4988b11842, 0x922cf0e81dcb04e25c9a2b41f45088800084168888f1b5f6c323b390b40002d623084985229e96006207aefae185922e339b618a715e2dc5f7d40defbc62bc891633c6a6a2911f756a9fe286ec2b342f2d23f2237e7246fc, 0x28044077002220002d04248a7a5801881ebbe878daf02804407647c917e19cf09e096c2cfdb1dddc087f5b422dc388a83de1f88310e271a832527290a1313b658e6417b1b854851b444630ab63ea9e02d000c078113064a, 0xc578b40ddf5c078128748747f536a22da4089ff3919a8a11d433cc74303801a3dd1c0001bbb840680d00001acd50e9fc00061691225389000985229e9416ad62827f52112aa230b47f21643efe3b800324637c95bf0d4000, 0x7bc26870000df43d42d1883d2917860cc1bac0088e29c578b40d9223b980e2e5f5df78bf18e33c6a6a218260084bc87c1644c3bff7f3f81c1488fba7f8a1bb285e5a47f535596720cef3def09a1c00037d6fe92652668e29, 0x2e4a42a1c8547e834fbd51214acb3906779ef784d0e0001be87a85a3107a522f0c19837580111c538af1681b2447722e5f5df78bf18e33c6a6a2180425e4591308e090b488fba7f8a1bb0acd0bcb48fc8554d5659c833bcf, 0x6011293fa7c8a1bb113959a179691f90a33419f393a208721687172dfcb6905493dfb31d0200079ef784d19a001be87a85a3107a522f0c19837580111c538af1681b2447722e5f5df78bf18e33c6a6a2180425e459070293, 0xc8f9cb3c9851c00002126148a7a5801881ebbeb01e040b5c322e0cc1ba44714e2bc5b8befa81bdf78c491633c6a6a2182603b8e247029b4087dd0c4858a05cb7f27f90f5111f85a0003d5c4988861c30912f21f037466164, 0x87593a8a000ca17161d0002206b3102040001082d0e01ea621801e948a610076fa02804488f04e05bb87f70ee1ea4127509d975351fdafc8f92130e03c0919d22023e0c983252bf09343e852fe5faeaded9f93b8000c25af, 0x1f0444788d8d6f4002d0006006207aefac07810f4a454c21082d184b5e0500880e22391f24709e09bbb810fee1dc3cbe24e521426276cb1cdc2aa6a3f1c07710251457e125eb0380b310a992605fd42821000b6f92b2643d, 0x7a5a464f06e167fe2729349159a8f24de1c0007f702e034fd2470b000c1c3b70397c5f12764b7ff4241c0e6885c18004d4a8282f81800bf1446a6a48dfa000ffecb89d545485f80019948790f001b192444e3b8000660dd, 0x7a9c3e5f64b87a0b2276c63fe89f80cd460e5f1273ffa120e073442e1e002fa8fee05bb827f0b60e1db8197c49cffe84d320b3c3c005f521ece6d85b4b620380a0fee05bbb84d14c07813396791c0bf8371b47a988c8b115, 0xe048138549689c92387000e130f3822dbe220000881bdf78a4d462bc6b8bf19e31e2000384df5e1dc121e2dbe1c002faf09dddc0b87151e1525a27248e1c002faeeee0443c0a00edfbc3b87f0e0017d47f702dddc268a049, 0x9219219cb00c07813777021fc43c0a00eb616c77edb447f2592f1511924408ad14e1f88f39679cea7d57f06e1e4ae6bb3d457dc1a1ef0b09dbf40037709c1380062422c3241e8c90003d77d709c9010980188e1dc4388eee, 0xd96377729e3527c3a38a4ee055478780091542cce70e000109801881ebbe82d7093b9bf6d78f11b1ade48168e0c8ff72d0cdfa0028153a3c7c18000423103d77d709e1c772486b7023c477eefd0006202170e1ebbeb849dc]
private def sub_c_0_1 : List Nat := [0xde1c500061fccb0fe578e11c200378eee8791c4b9713001b2c6eee53feb6f87f13ddc9b238f0e521bc3766f2e1e0030f26c4d80016df13521546a1f0220b1d789800e24b6cbbc7160fc0aa1d0949dc4c00019cd265389000, 0xe2f22066248a9b1c78170f0005c8a498c2efc5c0070fe2bbbb898cc2452221feffe2c00244f02e2839a1feff9110f0667150012254f7144cc99387714001b946eecbe1fc4f8a2664c9c3b87800c3c9993300092dbfc70c8a, 0xe2b0f0b91498a3c64000cc1ba48a4443fdffc5400715e29b2f8a0001e23635bc842d0503834c241bc60000426006207aefadfa7f11170fd6fc5b7e8001e236242168281c1a616e55275138b00002804787f0f001c3f8b2db, 0xe1db2c7320b8bfc2d02307a65c78000cc1bb4338e8001e4617101850019a1192320019a30f1f13e20038bf1a2a2b6f8da4852122372ecba86414ce453915bb38e0002a2b6cbbc511f1c6c006c63ff2238d000e29bc7771ee, 0xa189912470ee3cb8b8f800a8f43d26f1e001c5f892db909408c28e0c91c793224ede1bb2864c88be3758399c4094ba8a04f7fa0a0154614eecc87a187886de8380f4000e0c1502a000dddc202805000069d2ea5c003892db, 0x780ef10939c7579f3418f4001bbb8ec84a046147064867380f02712e2e8107a5146d8cf2dfd82e3fb2f8726449dbc37654360e6729704f5a8ff65882812c73e30c014e03d00066b4e09c00038312c25800484a0438301e04, 0xdd9222485431ba6b183d142ef2c5fe82812d18610a7030c0028a04f0592fa1ee4b96200301e04d9639905ab69111846664a6760a19e5857a960a0f6e930c002425021c06178ec5ddddc0a448f42d245711e2230db58b5678, 0xc959321ee4de3e0033ce72e2f9215d0cc4c9175ea70ee040a0370e641718689ab62207d53c6241b544c000d3a2744c00488920ff46e9ac0dd4515d000e2f9219ce03c0836421abac418931391607a351bc986e1c991276f0, 0x6736c2d0db4b6367c08814b5e3d38a0f40003d324603c09c5cc3672cf344f90488920374da1ac1c188e8a1155fc5a6b352049a3d000717e24b6c66264491c38bb8e6416c1c3b4c8e3e1b9f0838083185fce4b3592fb90000, 0x192c144be7a8ffc3b0a5a6544c0038314a294006e5d9750e8924e5fc00124290911b9765d43a244177645530c000c4300085bf544f180220507aefa4527c506a224643d37745d198374914888bfbff8ba0b1c23d000718, 0x56c368faa78e2800301e04a648129b49f0dcffdfc841a6c0033933c6ba812dfc9f6d810e9b3f97f826e9b00070626c4d8001a74da9b000c9144e21038e28ffc37672a64ade99000c078101c2a7500ffea386ece54c971714, 0x1cc82e4470b19892183d149914c8be53200062180042dfaa278c011df40507af19e384c3816eee2fc68e8f126736c2da5afc9167c7a1862ee3e183afe910999325121cc82e2a97ca6d92a8a442e283d00020422127f10624, 0xa6c0037ea89672109801881ebbeb8c5af028046d85b1c916d38cadbe245478bf1ae39c087a0c92214c93224ede1bb12e48899037765b07339450bbc42c960a25f3d47ac13c170a5ab43d00066b4b897000702ddd922896cb, 0x147c840037714628c0001acd917a2f0006eee101883100043d9cdb0b696bf245b11fdc096df17990c1cce7012ee37765d36a2956b8a43d7a80b3900000921bb3971400192c144be7a8f582782e14b56aad000408442480c9, 0x6d773f3133ecc17132ff2300036a43d021c0bcc79a12d0c3cc00603c08cf38a5827beff9eb031e42ceec2ee9ce2edf914b9d0a139e0cf6cfb3d80066a9732e4000a30fb3db91000cd93da7b0006ee1f43e8007acf7e2f442, 0xb3e050980fee05bbb01e044c893b786ec8aa8a4f895b465c824b172319bff80cc61bbb2ea1cf6c959332e45e885c8726a5cc9d9761d35d66044310621c4989c8b03d1a83cf91b6c66d6fe5d1e4726df8240f300180f0235d, 0x9edb2d05f0b1f0c1e640387ffc528a2042214db1062419299a43ab61b4de67b000ddd2638b9d121ece6d85b4b5f922d88fee0542647b074cdc069b1ff1bb45390f149ec00073105a132e80010f6736c2d0db4b5f963245b1, 0x339156a19f12b68ca642db92c3321e9b1e28f51f08a33620021eb32cb192301e04cb94538fb5d6604432ee20c4832791b6c3637c243b2c56c36a5d9f5362003354bb97600087b39b616d2d7e48b623fb774985b6544e8f17, 0x5170dae4bba13b2d05be107016265a294653216dc98dff25a590cc146f7cd8800cd52ca590006ee1602c0001fdbb98399c930ffd6d951e167fc6ef227bf2ec0010f6736c2d0db4b6367c0a5af2603fb816ee9edbfcac97c, 0xdd232738bf91208100037712024000603c09bfcbe4cb4528ca642db7fd258188cc976f7d7eee9a859c55fabe76f9ff3ee79cf8f05bc8629ec003364fa976001c228750e003777021fc43c0a0f3974ce6d85a1c06dacd8b3b, 0x3392616d9d1e2fc2e479ff1ba998bbd36521569020001e643c0a6eed968118399ce172616da0400043c0a20bd96ce6cfe03c096bf2464a67960ad85a1677614142873623ceda5b11fdbba7b4985b7c5f858f8a26f5102110, 0x70614c29800be22943f52e8c0001c187e0fc001bb8520a40000d66c8c0810001592f8672a1ccb1cc8ca2f9b100043f777021fc05079cba362812214612b23cc006eee043f8878141e72e99cdb0b696bf245b1c9481284b07, 0xc483250c916921200b4bb7cef309bd18530f4b8c28001a74ce9700022a4a311e253a875000603c08d76dfb6c9346b0e8490192457119f5562b6651cfa00034e4d49a000f81ffbfd0a518029e793587d6486231924567b000, 0x3a80021f9518bf175139870006c4660dd1f048a1fc425b7c48a89d1e2e8122feec41689e47f1b3e2a42a198530a00283c5f87ece701e04b5f6c2cfdb1b696859932c6d6d72e1b3eb053db8a4fab816ddb6336b7f7ccea621, 0xe245478ba669748122eb5c3fe7527b514679729b636dbe4614002046736c2da48022a44f11dcbe28f80290533eb9e67b0006736c2da5b1c40324d64909000019cdb0b4380dae5b4b5f922d8d9f6d60e2e1bff67dc528a4fa, 0xe36a40165438fed75986fcb7fc8aeddef69d1fc004be14a0ba3f91525188f11625c4c58a3f800362614f726c3a90fe2f9d1dd882e47985001bc073105a16750001b16736c2d0dafc9167f01e0430a61f780e620b26285d43, 0x930b6f8bbd4dd39c5dbe7fcf80e65f0a5bdccb1ae5f1b86451a947b0720001c339b3f80f025afc919299e582b616d1aeb30df9202dfdef22ad381cc7a0720019ce03c08cf2c143f30ef596df122a3c5c660f88beff505a27, 0xdef00250000da12014bbe09000332e1e1a4348006652243cc000f447e7f37ea89672109801881ebbeb01e04c5a3cf375afb6167ed8e48b696840a1b130b9299de4b050cf2c2d828ffbc073105244751ffd434cc9b148038, 0x6f388f3f11527e3b48667c6ff89713255d04695d4211a075e13b1f39c66140038311a234006fbbeace701e04b11c878a048ce39ff3e04ab14cc0495fab82d71b4336c117de4d37217a74ce8407224001c18bd17a0001584a, 0xcd69acc2800cd69b4890000225a00d8f3d6e36078efbbeb80f02112051bf0c2bd67f31741288d22126b126273a129d5f1f56f39f875e7c6ffa086a6761d600281339c07810146fc7acfe41288d934740a9ca7c42e895f1f5, 0x1ebbeb3762d037bfc75c2f1e80000c9b01d6000213003103d77d603dfaa247a1fc47e0e6faefb02206f880f11b1adc79d02e0c998691f14fe5a22ac90dd882d139594306337f543a0037475c9822461671449a3cc801c800, 0x616500fbe2d85f0c2faefb0365cb7f287051bf10c48779ef58f888d3609393fc9ae0d1a6a486757d9c8fab795d639572e2373988713e086fe82b010d4992ec48190300078c694553600013fa44416ad62ac873e269400188, 0xc518a715e2dcde9b53b26d0018cb1a6364ec00323b396656c714629c578bb183734dacdb0ae35c669b4003326e76c70b628c6b8a719e2bc618b936800df992935800bebc412a8005128fc1c8426006207aefac07812d7e6e, 0x6606a136a870519299dbdf679616c15bfdd2db738dc3cfe241f4be825f1b12242083c35497800e43712e30480959c73e67f4da00301e046bb963241a86589ae217218bc9b78a5f0c99971b6723c9b974d4000c8ece5995b1, 0x80e001449fc072ce4211881ebbea2b103c9095716e6e0296c2cfdb130f6d2d093025e9b790c5ee29932dbc3ac9c4bc00603c08a1c1464a676f7d9e585b05ba738e7f120fa5f41398d89121041e1aa9b40064867380f0235d, 0x2930bd14a896016bc81968309308818003f80e4c40f58851fc81c57900000c40391ebbe89794985e8a7632893f810b01e04c9095716e6e02861d13eee2611564b24e52101c1c2807ff1a78a5143584bb1047f000a1d53c42, 0x7facf2c2d82dd39c73f8907d2fa09492f000a251f9fc072109801881ebbeb01e0425e527631ff4530be402872079212ac7fc95840c3a27ddc3f8987018ab25983a4e2a344cd626bcf32ed5fafda8440c001880723d77d12f, 0x3a3c5ed0c5fdd882d13c8fe369b148507a864be21204664dad9635cb8570e3fbd68c0231e792f000ddc4608c0010fdeb3fd7c1180d6053cf31800047fce2e333e6820e2131e147f000edc3804b7831fc00603c080a32533b, 0x50e91185a5b8d9135149f1cb4ad69d5490ceafb3947f1ca0b310cce4152000066a9491fc0061e4b696c005af86115ca0460001be8818f81ba33144a3f3f80e59c8426006207ae03c9095716f01cdd0fc0a5b0b3f6c789151, 0x41517e648fc206002364ce98019f39043a9282872e219c60012227f04a696a1af2a0010f40cdd000500b4184981290005afc06ff6401402d06122bc4d50e8a6b34c05fa0b2524800019b26eca4000ff6d7e03c090c1e7c90, 0x8c0fe2286ec416862479e33e3374cd12f0008fcfe039084c00c40f5df580f02289206490660dd1f04bed7e6ec5b7d77d81b8c0a1c144802e45277f4a479efe26ec6c9c6c2cfba18a01526438673e244b392da1cb41f10a17, 0x5011437620b44f23e277213c60b38a514359880973ea06811835d4208c00301e04c94cef8a33cb0af52c16e9ce2fa20f67f7d30806ac8000091081a3f3f80e4213003103d77d1241983747c111cdc5a316c900369577f27f, 0xdf893a4c0fc49aa6e874d142f885d10e55510de4d1d01f8002365495b439683e2142e82a2fcc91f83f00010347e7f01cb39084c00c40f5df580f0224425fc27861dc2d16bc0a011b6167f2402330f687774963a32022143d, 0x1fca4d48496a75140a88670cbbb381bab0c8864a0bff935c507e0006ee194328000860e4fe1031eb1291f8426006237d603c09c30b20cc1ba3e088b89cdd2428062d2e45277f067bebbec0da557f121d0c4603c67c489450, 0xc09c519e3d67bf60a5882c350d7598722bb76fef7b4e35000233c4a280ce6d85b44325050e62093588b8a33c27ef7ec13e88d00b4978000727f0818f58948fc21300311be8218fc2816bc0a01101c444c3f093b919f77702, 0x79e33088b89cdd24316efe4aafe1e94601343f00044a67380f02140b5e05008db0b3f6c407111c9061eda5a1e1277233eeee043f89829352125a28151dd889f81b07e024bf109a8a29c7c9704f8d8fa81a12f0019219ce03, 0x222e27375222818b6804904aa19f7f46079efe1e909a08c0033ce72895c27861dc8ce502d7814023920c3a90dddc087f45092dbb1059aca1345097f140fcf58978001a745c978002067f01c8426006207aefa1f84bf86164, 0x1eb80f0266ec5a06d2aeff2b25f0ce0eb8c1156a1c9050e0a114ab5617525febcf57d38e3f82c2060037d0cc084c00c40f5894445c4e6e2818b64801bdfe3f0001fc072109801881ebbe8818468943f33912f2483306e8f8, 0xcfe40c003d47c228c81800df5b08be19c60056665a0da87b2cadeff0726207a0eb56a490d2c9f1f83f00004647e7f01cb001ebbe8660dd1f03f144903028044d8f011f80001c9fc08c3f144efa1f03746612447e10980188, 0x92c40c660fc0001191f9fc072109801881ebbe87a0142b25f22828920640c00339c07812d78140236c2cfdb1c919637f9592f8670d8db4b4332c982294db0f630903e294538fe5c6bacc32ef236d8cdadfdc109012b38e7c, 0x84208c35843e0cbcc33d0f756395053e304e003396795741ac000270d750a900561c009c003830ac15800620c425048880019837688903000109801881ebb0b7d6ff2b25f0ce45051332d068fc0226c5196ee1fd3216df19, 0xd843d78ca89e384c38bf1a2a3c496d839c0781013a664c8923875322ee82c9730799101d4046c04e000c40391ebbe980042d85c678ba89e39bbb8110385e4c38d648c0781288ecb5fd44983a4edd8971381778aa0b0f8827, 0x8ac500358001f81181cb39084c00c40f5d85beb01e04b5e046d859fb63c3f24719b42a256df122a3c5f8e71adddc089810385f15936c4287bc8488827dcb22385a6460f44a9920b25d32203a808d809c006fa310c0021046, 0x908911c4a8950e0a226bcf41b38c97800df41087e04604e4bc6e8cc2483d4c40391c0524b918c949bfb3762d4ab181806c2c07811276ec8a0a25438288aaf3d06cdd9c65040030b3efc7497800e341ac660dd9103800042f, 0x9fc3f00030b2807de420460000e4211881ebbe87e04604e380b914931929097c5618e7de4202700199734667c3c31cf344b48631c00027df43d4c40420723f0230e02925c8c64a4cdd8b52ac60d8580f0212425e506452b5, 0x2d06126129351319ca0800310108139fc08d9bb16a55df60e47a2226003d7616fac0781217c302e45277f0c78972113fab5915bb0d86e479eff03609a9c4bc87e12fc10dcb02b3a6b6daae1141000d719db6bb864bc0066c, 0xe1f9238cdb4512b6f89151e2fc738d42fdddc08981862eec1d7f4884c94ca84b5d6606b105e209964b8be4078d8a022126bc940a25ddefbdacf1ea5820e8d3aed941000ddc3a07400009d111fc072109801881ebbe823141, 0xe4213003103d7616fa04e7f1111412483306e8f89105c8a4964022954234a42150c0cd18689b30144867a899c8218270009137271d30c0038cf172c800013a223f80e59c8426006207aec2df580f02141b5e046d859f, 0x6ee2b056000c90224483e0ce3c5024514358d764d5bf6d86a00037711222400603c0992943828676cf2363d4b0b6089c6e9ce2fa048141001b0b7d027244414736f0072109801881eb228ac97c1e80478cadbe24546640f4, 0x2225061ea04350799ffbd47c00e0290b142e2c9f613727172d9e582b94fa052141000ddc590b20019aa5ea17000ddc588b10010bf01e04e29450d635d6619e64d2b25b4db19b137a936fee083467c129f5585cf82b0f3000, 0x4d96d2d0c98e24544e8f17975c0b8894148808d404800a5c528a5cb6bacc1b6336b7f7042404ace39f33f8480016fa17b39c07811ffbd47b6f808885216285c593ec26e4e2e5b3cb05729f40a40a400217e4867380f0244d, 0x7fef3dfc2be11a12833912934ffb391f56f2b6872e23738bad72e276ffa13040d43a780a8b13604e001c188b094003610f447e09c73105601bc2859e3a865f0f88d23f9be891039672108c40f5c07812d7811b6167ed8e48, 0xdf517230168280610fe222984a4d44c671983747c4889485241c800084c00c40f5d85beb01e0407209f780e620a4887a1fc47f42cf18d23e350cbe2900919b93fe2d89b19efaefb4aa500fbc6085f4e943828df9bfa36549, 0x8409f23d89b5f9bb16df5df7bf01c8f11b1adc798484cd4091fa0de31c5944827001be5801881ea120ffee5e0c5a248484dfe7f38a7210900028050c3188fe487062d012000027b1391ed7e6ec5b7d77defc084c00c40f5, 0xa6fafd3fc858a07ff72a1809136021000085be4fe23f09146a802453ff13a6c29043114029000318c1c8dd02e0c78cb427f90b50f65848001be5336c64900e67fa3fa0446cd0ca490e108001e948a7701c800d85be8c4300, 0x11600024620c4989c6d1166f20f55c8d41dc149db3b4d159c5dbe7f7219f352048001881bce77cf0e41e0ea4cf99ff3db7a72eed4d505200191c8a8d9c479e5d96753eaae424000d7a3c46c6b71e7be4210529fe7a522f09, 0x1b400122a61a0422cd0cbf90e4448ae23c4450845800df210ad7e476736c2da4ff1947a522a61e134dc45ee553c836b8b072362922754d5b7bc7850a4000a4d484cba7a82c52000a0446cd0d0090e7fcb4cd822b88f11142, 0xa346318391ba05c18f1a6c2825be4b7122a34a2766ec11600323e481b5214b4915c466d33cec42f893948280a511387f7128e3c293d2061ca81089e4a1e812429be028200069c9d1e80000d66a88e394001ffd9713aa1a90, 0x76ced34567176f9fdc867cd48148000cc1940e4570000856bf23b39b616d2d888b488978648a4dda8ff72d37ae25bd2298c91022c002935134deb10db3f83e0c644e3fe2b8520000856bf23b39b616d37c8a41b67f11f88b, 0x9b121ca116900188b11a537199c5dbe85dee21c446917489790ecff3f88fe6c5022365040033922a45b10621c4e3241eb791a814b42aeace2de9c667cd043b1e33c2304219dfba0a066a907bbacf59e01e800c40de477052, 0x1895246c6199a4740693484843423bed38ea11dc527c65069bd7251050400248d8c3306d9fc47e7729d28723717a9c04e2820002464707b88f116242825a52f396769a40d4e9678060c1e800c4588e7f9fc47f4088d9a1, 0xd8c2b8104ff2d27f11f915a0446cd0cd890e44410000df409f61042b5f91d9cdb1b616d301e0402367c2408b4cdb185703db429112f0c914845711e2204084f4ce900bfa55db8603079c5c46257242ec9c0ef282439e1020, 0x4c246e90169000067339792ac0000ce682ac50400019cd2664888002de916420a4001be40501504009e7f8ca3d20e53083d48a22c00709e19214dd6e590e0f4006fad8409c215afc8ece6d8db0b68122cf811c0781045a66, 0xb3890c006476737d6fb5fa6d0cb6fba106c4d930ba43001872cf3636bd6690800039c75e579e600187d6c1d7000064e71ce001b2d83a90a7a6a0000193ae6640001d02dc448798200185f0ce186ec5e400665c3e39072000, 0x5740037c08b4be32b7c8391487a784c91223478b49b6a03c30c119990bb2cf324360e5e6902524c436a1ea6d59eaa00066a9409b40066b4c49880066b708949290002f37d723b39486da5985f4beecb1b0dacb3b86dbb360, 0x7c721ca84549ae4217f00040e8156ecd77c6001cbbb2128ed000377128250003e37b0505d90007a8f7ca2397000e114fa9f0019e7100e36fe00172ad94dac05bc884188f2d7f000574b61862e50019b2702d800006b36463, 0x90483846800c40f8d3e08d7d8c6474ba28a8838468001a7279f60001a7249f18001c90f53682c0aaec9368006ee1542a800df097e808e45cb304f48ca148bf96ce79c40dfd36ada8791763aa6260281d4fbab76813ec727c, 0x3d20e52ff09923214db111282558ffd1ea025a78644e1c85e4c1199d96c1d481a83cd7d77d8134863ce286ec431305542e55fd7e257a9f497424c9b984da989da48709e1cc164037f8236cb0253a0659d11538ba3f488454, 0xc1c8dd43730000ab24c922bf80061ecce931260002d275d048e44909922926da24a6954246aa2b840066b70891923000ccea9954000ccea694d000de3bb8f74514da0033461f4128240061f5c25a40008bdf22937c0ca, 0x1c96bc0662ac599c319e35c6fb3b7cc855fdb9629293520e6203c914d49be23d12574918165517f4b6c11c8de0c6718bd0980e000b49d74c09a937d1288e000b49d7222738ccd1e4d49be46c0700187937a6f0018793526a, 0x38400046e28b5e02c06009c558b338633c6b8dc45ecedf2b860398c1a340068800dca75d048e4d9dbf8b971790f149369e31a47c4688d100006733e1fccb87b341c254cb2e468d13e1154688001162371400b2d2024eba09, 0x20e6862a4873e2c7c00665cd241c83800222b2e53d43342b380066963eb2c0045298e40953000ccb9a4811020007bca0c913e00033461e3de7bc000d111b8a00608bd9c5c8c6500384444a095698e71000019c3e711674a7, 0x1b3b7c88b1a2235241c490c930681ef8a42340011128255a80c521a0710000d111b8a00608b3892157f6e53e0c7c8dd02aec78c691f12051504680011b8a0059c490bb2c066e5116bf868ecedf2a9949a9059d406bb0d0, 0x14064311163e000f7a09283218e2000d9dbe52400c3de824e200c00092046ecedf2344e22bd1c98a00480b019149369d74c85a5331569266869031459742406000cd2c518a000c3eaf55e800389218e2000498342290d1, 0x4d49bf65ede8ff2007f45d904000f72062a323640000a494a183c7f0005e70e61b6eb18c006e552729cad9a18a94086945c0000337cece388c7c6897290a3412611180f9b52f9b692111c006e55275d8839a18a921cf8c07, 0x6ed35c00243df77d6319796ead8b0d49d6c6ce650589b6cb0d6868e97a0019cd8993cd2b21ca000190320c9e001276dd3466876224e8006a8d5acac9d00199d3ca790008540ea90431bae49000cd08550a800cda97c09816, 0x91b150a9e201d329c6d1932a60001166d3f80776f6fb4965e54fdf58c6c67624bd5bb8766bc8d6cb86acd196bf4d87102a3bee3a58e35e8a920d073a846a5571339a9ba355d8c830019e7100ea9ba001c22a35460030ee1c, 0xc85825bb59c6dcdbeceb3293ad89b2444b7ed2f21de067ad56c6c8300006b3544488800242d8958612653bdf37813df19bc00008b36a5f3f836e3197967234126279bebbec0ea7c53e92d37ecb521b7983c7f906e8903a33, 0x500a46c0c44684d86e14dd000e1148a910018440ee6d1b67f22e951c205e59c91390782b09b759af82ecd36d6d967999c7605813ecade169f1d8000db72efea0004904a12a3b476000ce708e108c65e5b9e16c16cd9ba375, 0x3f897e4816f31120a8d4478bb24a5f9539ba3ce3b01d3dc54c00022df2237368dbd9c7f22e80c63e7106897290a97e4816f31120a23c75520075352159bb2fe6e80003b9b46d9fc8ba547084632de5e6429bc9071db05475, 0x8c79b4fe0db2f34e58cd769bf2f70ecd76cb86afd361beec70772c341d62710b392216690845d8ead793f29f4f95c1d431b46a20c77000cf3a69bcae91dc3b800528ad892e3b000045be76700c63e7106897290a237368db, 0x4969f972b185d2eadda4bd58529cc9c8d40f175bf8fd2bb1507e80097b9e74d37997a0001604fb2cce53e5959259c5dbe7f7379f1e667e97a00016e8a0eaefa49000cd936574800ce55da6fac341d625d127c4fc0037ddf5, 0xa345e623c33c649bf65a90dbcc1c79e6fdd77d77da434311d8776721fb1d4aed769beb0d07589c4244077000ce490f7ddf5cda5e572b185d2ed01604fb2cce488595c4f24b38f0d61a3ff0d5f76c2574006723f836e9ca9f, 0x41fa1441bc10a43fc80df70a4000fe0db2e43f6c602c2ba9f9cb8da08ec61748da000ddc23847001b95679794fc001c22942ba003354a81fa000e231f4983437cece1a2030b948580f18f3688d1b67f12fc902de6224166e, 0x1b67f12f9bc920148000226720337cece388c7c6897290a3422388d2f39b46d9fc4bf240b7988a35208a990fbebbed2181d2209bd483071dd88310e24c4fbae3b2181b4c5574bb40596564967176f9ff3e69b4ae5fdbc8d4, 0x2dfc09034968a6b6c7e8001b67f2284ec2de5464b101001bbb786ecde43fc0047fa0dbb8f70db3f91747e800cd2bf0770009465c8c65381b400088956a7235000022df3b384680c388c7e23a4c1a0344b94858b99b631852, 0x221c0a8a4b1bf0125cba57001b7b75eec901312278fe37800333a862a6001481722223b98a2cb947b2c7e8ca3d29169bededd75b3762dbde320246901e043f4000db3f9176730f8202001482482e43f7786ec1fe4069bd7c, 0x2a6a6a51ecb18d4dc6d9fc3783f4006b7b5f91f24339b636c2da0c9cda04c0b257d96a40b90f5310a1b8243c8ea7f38915118c4166448a2b2318000223103d488702a292c6a884972ea1800022d96a40b90ca3d26f0c4711, 0x54d4d2a850c3d46dd3750c002274713f9c0aa8a8600095ca9a9a5515887ac4e8e27f3815514ae0015353943c8c11c0ee628b2e762570019a11c2380019a1182300019a10f21e00014b5b8165205c809e6d4883f69c956, 0x25a4b4000d41b5b965397e3434e94a0000a5b38e231f88e3f77ca5700034068c332e43f4000524883506d0dd1fbb965397e3434e8290000a5adc0b2441a836b65813cda7fc7ea5760ea1a9c9021dcc522921e4608e2760fd, 0x2fc6862a5021a4a18005e6bc779dac8da0001492ba441a8a506d66d1ba7fd7e0c702605b65a86a7240a3485200095d220d41b43754a66d0a45ca1990222f4e617953288e240981625aa689aa908eabf00066526a4d400665, 0x550a694f437aa25f87320b8aae5c000082a603c06aa826aa6896c7588e00185b899be87a038000a4020085392043b986a3f1d14de3628972e00332e1f1d03a0004a7a925f9868000a4020081c463e9306825fdf08fe5395b, 0x2043b965b148a8879182389d920800153550a6aa88e64171563b00094e5f8d0d3a8b8000110ea80e0007568bc403a8000520100412239747f29cbf1a1a74e5c00052010911cb9530214dc7a8ee6015d87420d80e03c06c47, 0x2fc78d44a51a6e3d4c40eea72aa2a88e64171d6280c51fc7a6449519906725454497a7d7426970c017c6280059eb3224cbd000924aed11892b3568a5c598fb0faca800008968ad100008966acd0019adc22494920023b539, 0x8d3ba516a87828ae9ac8c90001480800818a444a09561a89118f8d04bfbe11fd7620e686439e33e3150290000a4020080da50c911cbeb7b5e03c06e4767364ad8db06b497ada5e419245711e22d3b01e2e23f1d08354f482, 0x22b749cd6aec94d252a6784c79c74bcf0719a304f9a9cf8ef9d1e86d01a88c1af8784e95e4b8f786a1477a14dd1bd7738521c882464972866558dbc6d1a8003566717199f3463bed44e96d7e476736c2da69d22b89a3546b, 0xcd8e65c3bba777a3dc710c74660d4331f000f1ddd25650c003565afc8ece6d8658195b5f56d87dc1894f21be7357493197a001ab08c6c5b5f91d9cdb0b696c72c648c285e8056d7d5b61f70625c4da7779ef437c514f2162, 0xad5b19320284da5de14cb20a6eec000220a614c0038e97c1db0357b774000b93d005ee3a5f076c0d5edcb800b076e19838e0019ff38b873eb9e7453bed0021b48bbccf0e1c0067fce3a09752ae784f1c433870019a86981a, 0xd0af41dd0af1612fb26db9660cb2e0b3714ceecffecb4da94296d1260fc08bbc4414c00128264dd897614afe3e11122912d4a00016df122a25de64307852001ddb07a5a9407fa644bb446862b2776000112b256400278504, 0x1202b3680bdafab6c3ee0c4b89b4eef337c514f2162ba4e6b2564b6939e348e9771bad98fba3d0060cc067170e2433e39714c630a4efe9d4734e5526b1b1a9331b748924cf78d14a000323cf0c9192b25e91d6bad848397, 0xc8ece6cfe03c096c2da648db92f99e3306bacd2dfc5c001706dc33469d6099a000c80cd19a0000ed81b6ebbb001ad759647dce08c48092a6f9c73e06770e9df4e25d001ab2780d4d6bac88c6c5b5f91d9cdb0b696c72c648, 0x9e1ad7595b0b699235b3c0777b722e11967992ec12998d6c1f63a0b98b209c6671d0bbdde64f20e8a0adec6969ca9ee5299001ab35aeb2cf894dc393f30189641000dbb30cffc6b001ad75902cb7a0bd4ce7c70ea64005af, 0x70ef0338e9c2189ddc3800d6bacad7e476736c2da5b1533a453ba5e8b92a25ee7ccfee1f38e9c532001e03070efb1f65a0ba9d315484bd000f036ec6bd96921486c7a355517aca800120b43c5c001ab2d7e4767367f01e04, 0x145928029bec4ba135c299000e0c508a1001b82d7e476736c00ada10386e88d1b986f374006accf0ee5e31f6c444fc6be2571e6066c800d59ad5c3b8cce3a15dbeb24eee6dddef7db98888fc82001ab35aeb2cf894e4167f, 0x109bcf586e1db19f09c622748eb74143350658b5d8d637351928000d58942781182885bf5f6c1d843535aeb2d8b6bf23b39b616d2d8e484baf414cb877199c5dbe7fd0ae924145c78021f48e784bce066ca146fb376100a1, 0x22e6da22cdd00006b3544588a00326a988d61d18840d8d60024102c0e91ae41000d7cfea06a486211ae41000d59ad759693d325954c800d583535aeb2231b16d7e476736c2da5b19e0940b7944d7db0701e04b3f6854ce9b, 0xd6bac8bd25022b888b15b1d3aa673bba443b9636b96fdb0974f26787346fca2387719026c1671cfe7d9d99a6107ae1df3b9429b6c8c25e11a3c9de277d9dafa78648c9592e35cdd67703ed09c481e0019d89481f03c00603, 0xd70ef93b9e47346fe04c0fb6b1ad962ed14228ae45c7adaa9207800c8ece6c10837199c75f5bdb6ad69962ed69d706e63305e7770583fa4913313d280ad91ac003375ead3b09ec79e282da7000d59b16d7e476736c2da0d4, 0x9ba2890346b024476544bddb90336fc6b000510b7cc49ba003566c5b5f91d9cdb02303535aeb22f5962da25022ba776b96f2896c71116253297b6dececeee910eed84bb9e0468f27787d9dca1476669841b877199c73fc82, 0x1ab362dafc8ece6d85b41a9ad75917a4a0457115b1d3a5894ce777488772c6d72de510f2678735ae36c1f6766699df18177285207ccd4bae1dc6671cff0288c25edb7b38468f277820e412778b9922dab2c5da9eab6d3c]
private def sub_c_0_2 : List Nat := [0xd645e928115d3bb5ca216fc45b6c8c5b1c905894ce77cf0979d208ddb07d90eb874baecddcb8c34c85338e7f81f02a35e4a13a2848ed826a4cc6e0db869c460005afc8ece6d8585b696c6dcdc266ed4ae8352000ddc4e89d, 0x1a80001170d2f4001c668ccf8efb58ef4230003566c5b5f91f2c339b636c2da0d4d6bac8bd250db64571169dd71b5cb7918d75a1342aeace2ed5c66e24a690b6c3ae7483c941d371a8003566c5b5f91d9ce58b616d06a6b5, 0x1c882464972866558dbc6d1920035667fce3a31c61e4cf1a5d2a3be7626034e6bcc4ce1841ea8d20624006ac1a83d714009cda02f1562cdc16bf38647c9196319b39daf8d756e25c6e627250f637ae6b3c6912319c73e97a, 0x94180f0259f678940006ac9406fb21e423c8e6b3c697312210d33c03066012a6a274af0b3fe71d18f0d0a3a628a281be0ef71894c9fe7b799a01e4b873158a00566dba56bed8db069298f23af836a45a78285dd1bd773a94, 0x70c0000d66a868d480044e9863e1a7000d6ee252e800d585be50643c84e334639acf1a5de018378694c9fb873156bed8db0c8ebe0da91650b4df73a5036dba0660dd1f13c2bda5f255272460561c8f448b0000441582b000, 0xc8f03f6688da44360fbc574c73c368c56192003238d431461078c0fa447de2ba639e1b462b40f0009775f6cf69c92242be31ba0b9efc0f001ab12eebecf0a148ad22d7e23767b4e4912146ebdf059179a93494c6be032c1f, 0xa6fb9dc30dd1f04aabd8c900119de802e70c0006a18ac50e18b7916001280df643c84791cd678d2e624421a678060cc0254d44e95e167fce3a31e1a1474c5145037c1dee3129e7b799a01e4b871a86286496fd7c4592eb86, 0x8d15176dc0f001ab19c93f50a45634116001ab0f239acf1a5cc488434cf00c19804a9a89d2bc2cff9c7463c3428e99c6253cf6f33403c970e350c54a037c280a2e43c84326c4a8522a45ad7db1c906d57c64adb9744b7ebe, 0x3519cead2de5124118ad7cf6c4f5888ac37768015c5a956668006ee2784f0001a85bca2482315af8ffca8da1b0a5e8003fe89e9deeb5212a0000cc3b9208003d07f433235800d59b6c7888d868002d85b483e00356339, 0xc5a9af7dce30016bf14144cff9c46a18ab0562056a6313cf7f68ce0000e0c568ad001ab09fa54cff9c7406a2793a306a18a673ab6c116f289af88b40f83e91012e6e2d10d2358759052f5a702c99a7de86c854c63762f4cd, 0xc8f6bcb40d4c50510b7a5d315af92a67fce3a03513c99c138da745605c7dde808d0cd380000d4c8f6bf1416f2892092e98ad7d9b8ffce3da17d716ce300191ed7e28288620b7e6ec93b18ff9494bbb3e910d83ee5a22bed0, 0x2de5135f25d904e186ecf04c7623201b390a360fbc571920006a647b5f8a0b7944904974c56be4a99ff38e80d44f27464e0a455169bebf1e2199f1b8670c0006a647b5f8a0b7944904974c56be2d0f8e700f11b023670000, 0x5a2d56884e00009841e83d000353141442de974c56be1ba3e242ed0a447df614d85e49fdc34cd001bae9ea0b70c000f239a4a8627513a5cf1a5c421a678060cc03c2cff9c7463c3428e98fa38c4a6350c50c999b91ed7e28, 0xb5f8a0b79440cd38033000d9a612700001a991ed7e282885bd2e98ad7cf8c330f11b0234330001a991ed7e282885bd2e98ad7d627464e369c0b9fd4cd8acf7cfb88d90a19a7009f0cc002d7a5dc5160ac450d07a5e631a62, 0x4bb0d0c56becdc60142916a446fb6788d69d335495f5c5a6d8e24911faa480033071d7059b292c22e1979292000ce4c55afb636c20faf8b0ea14b7d639f400278db183e6d67b0003158a0b41842de512915379e2000c5647, 0xd18699e0183300f0d2993fd00f25c39e41a8628333399ed3eb1416f289af92ec3452590a7f58281e09681bfa3ee1d65eccd8ac198000d4c50510b7a5d315afb67ccda1a0f40a9b64bf2468180037d90e7f0001a98a0a216f, 0x7800fc2eb9d078f390a37d7603bcb2b90732424f237807e000f239acf1a5d2a0d4cff9c5c668c312213401a6d44e1de03c274af24c0183cf6f0de621474c7d0648660eb8a2d7cfacae198000cc2de510ee075001ab1c6084, 0xc8f8d59ce379edab6d8db083e6f8a2d8722ad25318a69e0630a4c569d47e8e69caa4d63570b3e36f2a82e8007099ab3337770417461b850c4e741e2146fa3bc85b7871e6001e0007099a9c1b77ccc34c42b82186e1595862, 0xda1b71280c3001a6de03970580bedee4ac96298006be7a1a6de044e72e0b22f64ac96214006ac3c8e6b3c6970cd9f1c6671d69ad748bb70bf889c6b1fd36431e03a407e0f09fe261a862b140090159b405e2ac596bf38633, 0x1ab2d7e4767307c8ab8cce36c449e48314510b7ebe1a81d74d90c780790df0c31ba3e27853baf64a817edc4a06d92fc059392302b0c3000e3338dafc8ece60fdb1127920c51442dfaf86a0757a0214ff8a68cf4ed22076, 0x22a30df4468488fe8648a669c7fe5eed00edb0b6e22760e28775cf2504324000d40ea628a216fd7cfe85302c143b73250768bd2f4530004896bcc51442dfaf86a0751ba3e2786d0a7698f61011058a4091701b6b1d53d0c9, 0xeae31fd3e8058d4b23e4814cde0000d42885bd2ecf1cdc62b5f0753ffb4671ed04c605716d884aacac000f11b023549000d58628a216fd7c3503ae9b3c99e34bb8cce2edc2fe22218f00c013fb5f91f243399ed6c60f893, 0x42d3bd0b000c8cd69bc000d58352789442de97549075c444fe3437865733595800d596086a1442de9767898ad7c1d71113f2191a195c4e8ac7dc46b7804619da95897c60b188b5a7bf3a850b78000350a216f4bb3c4c56be, 0x1a0e08000d3928cac000d49e2510b7a5d52462b5f0753ffb3e5eed0a45b095aa7f60f4f577000d58352789442de9754918ad7c1d71113fc4c43195e4067327b23d897c738e66c4e8acd48fb82c11af7c50e456f16d9972ee, 0x3c99e34bb8cce2edc2fe22218f00c00c99e29754921637cbba6688510a003560d49e29754918ad7d8888644e8ac7dc46b820ce215fd648058d4842800d592831110c314f8dc158d622d6a753820016259e33e36f81d95c33, 0x3503a9442de6292eaee99b158649f702bb084583d42cbc81e8001a81d4a216f3152827b0c34babb9494cd8ac7dc468c902bb081ea165e430c0050cd8fb2d0b000314510b7ebe36c7c2488fd192003560d40ea510b7e9b, 0x1173d8d985d0006cf201b3001ab0a216f27e4306a08b42c9754908b001ab2d7e476724560fa16000628a216fd7c3503ae9b780e301edafc8f9219cd828d16c20fa4404d615fd3e86252f5a70a605e376bd9c01420172508b, 0xd61ac73e6b2d6babde00f8df33609f4a810a003145afc8ece6d86adb0e6fc33000d5817711eb1d65ac33e6b54f1a935985d001ab06a1e47359e34b866cf8e334de7176fad02feb5d22e931110c71af018f98007e174428c3, 0x10b159162ee143b732535269ae0ae588500162ee7332704002e55cd664d48006acb5f91d9cc1fb63ac73e38cce2edf11eb0d65ad757bc071d6e2fab314fa22e27d52e04bb8001ee40c5478508b001ab311a16894912d7e47, 0x3bcdca5baee0001746a4f1b5f91d9cdb010bab6c39bf10a00356623d609e358e7c7199c7596b5d49a95cabb727f899213a73edae46a4f1b5f91d9cdb128707c49db0c9085b6985d35458cc516f289afa254db7b66fce0d82, 0x3ff2f6a7878704003566b1cf8e3338dafc8ece60fdb11262146a05d0cc1d4c51442dfafb11a16d65ad7586a4d4aedc9fe26484e9d0ec4a488fead81637509513c3953edae4d53b5d5ef006e8f8da14ef01e04b3f68417ae3, 0xd4a909d3e7d757abde02780ba198a216f1a862ad7a16c8f9219cdb183e24d0ec4a7b6911770a68ace08ffcbdd9c2749f38560ee18530005016f93d2b1a9ae14000d40ea628a216fd7d129223fa7b6e3338bb7d6babc53456, 0x8824b82000f6e138635dc00335a674ce0009a99922e6d8e712d87e4f8000dabc5791ad0a6000510b78d49e29741ea9207a0002e8662885bc6a08514c9741ea9210a00356085c47ac358e7cd65ad75238cce2edc9fe26, 0xa1cc63032ee7056259caef756e1500c56720e5f106277327246f17f726f146f000bd1792f2b597320037ddf514c369ad5e5baad65b4dd86c5636c135d6bcd43005c16aecf700b970000886fb9000008900a0100034e95b85, 0x1e3beefa8a64892106d0de7f191c11a7a672fe6a0b825dee15ceb5abcb756c6b596d3761f1b5eb22378005fabeccb5f18006737d46d399bace39bc34d6d2cc2dfe42c88e740000d1e3beefa8a6011210fe0da22499e84c90, 0xbb10d19cb2fc8f646c2c607f0d79a1b70b5d0d0005e86e0d69b8000df77d6f2de2bab762f43636b8da1abdfb6a77f9a0dc26a2dc307b700017d5b4efbb1ad75af5917c6fe089362931800e7b639570d0000225beb7c0000d, 0x2827c62a117600368680523324d49f5f5df603478a7f5e4694d86ec43037829c346b57a2eb359baf2519858f6c1641964607f0668890250cf4a13baf11bc00323d897f0e088926784f43b034940017d4530dabcb755acadf, 0x2c200335a694d200335a654ca003088da92149287390c4189ce1c3f26cb507c97f762f147c800044b516a000c2029af2d8d6964db09936000fe5ff04a09400334aec34a0005300894e55aa4a4436d21d30c843f8446a1107, 0x12b84e031d82c2000110ea1d4000660da6b5792f42691d4c4988bbc1d4000660da2c23eb10e2719aec575e8a1d483f38a78106edf42e7d7823a8000cc1b4d6af25e84d2ef1880fb75620d07bb177c33712961734604b1b8b, 0x41e000078f1010986421fc8c0e099c8184d869708e1014cc00f896142b39a2e8f94cb4a179af41ee83cd82192c2003364f441e000530089087f22b0f949331c39c0b2c25840061014c92532cc7a512607518bbcb636c134b, 0xca77f1871360e61cc002738424d89b000b1b6089b0957d64d800611c202986d35a69ad56f46136b2cc9145ac845a44412730019ad39a2800062ca45419d88190c8008c07c524a65a5126179af441e8051454036062c7bc2f, 0x20f10230648046a03263d2c9d944b0a0f0e72429250e100b3500a19c42eae1fb0e26f95b29e55ca81cc003771002000000f1e202130c843f9181c13390309b0d2e11c20299800da41f2429250e1f2b3500e214332621f937, 0x1e694788a601091130c843f8c006d107094e0839e4ac90fe133d24a1cc306204a0009e47882808e26a27bd242a09433ba2403159c86206f2210623cb188001220084c32100c26c094e0807a7934a3c708e1014c7f1800da, 0x2c20000c26c01e9e4d28f1c2384053008488986421fc6003688384ac8f626303f87041cd33bf99214928730cc0cb349b30a0c862dd5bd64023ddef84a0014a2a08c426c00335b8449e310002060a7311f00280e60000c26c, 0x5d94a09b0c440d5b22e828402fe411bf8618ead7886726c00310bab26ec3acdaf10018198430a75683d00b827bebb000382b1283d278677a49cc0009ac94fe32424f00034e94a0f00091220460cbd91f2c023cbafe72e382, 0x7be8647c8001b5818078184f269478e11c20298042449087f09b3901ef88310d2840231065d6c9203e41418e93d281fcbfe41ebc5ccdb66c0228bfc12d5632c000225acd80003785a9914bfac85e2000112c859000166a44, 0x6009848bc843f82986f00f0303c4d29ce4d84b4251614e6fe411bf84ce32e9204a0009105300f1e32100c1a51b4020fe1614e6fe411bf84cf4393ce11c2032c7cc3f19600166e06488fe411bf84cf240e198bc414a1c80c4, 0xc96d2adcdc297c4d99804a001706dc35126c00122261c5002405e2ac596bce712d3324d738023c66feb1a82cc6e32e22262c758ee24e3fc7a3e400637c738e06580094e55888d4220e506a4a4490e7c62a0d00a4368041b6, 0x3e012a438e41a43e40a0003c67c62a0f900129cab141223526a124420f21cf8c541a01288dece4cd422638dd2e43e6481b6c5002405e2ac596bce712dce191f24023c66ce5fd635b636c35682cc0d8deda587889929a4b2c, 0x1a81d76748511ad386e8f2da59e1de6e234f9c5df17a120604c03ac655a49fd02ed6bb60166dc78117b25cbe6604422e814dbdb2d48386dd63c17aaf3dd91d6f7c80548cb2fb814000628a216fd7d2140b014375b9549afe, 0x70e30c61800d5988b4310c26c002d7e476736c2da5b1d22be17dbabd0c87078000d581743303db5f91d9cc1fb625bcc56db0289112f537da4050006ac0ba1981ea16d3bae042e222c56bf23edb67307ed8e48314510b7ebe, 0x2c279de01a9d6ba475b0c3001ab0f269730060c2fe2227f898b198e760ebc861e700069cd53c731c000111f92c2003560853c81743303db5f91d9cdb14bda5ca20d42de9122541f1e0beb753c0766600f3e2226c4fd7c468, 0x4e78889f8d771e9cc006ea780601d9e772c47d9d3273001ab0f26973f3ba9e018030617cc76227604fcb1e26432000d4eb5d23ad97d6e111a7e40005d0cc0f6d7e4767307ed88853c8510b78d43149112f44ad2e30e9bee1, 0xb424e0ef43378a00041ba107b6bf23b3983f6c57db2acfa235de671d38bd4b0a1d74ebd4000d40ea628a216fd7c0f6d7e4711bb9dfd339c91369ed89fdb81da5ecd85ea0035613fdaae3de390d5e200356677dd4ecde0180, 0xd7c3503a8141868673be784e669978e22d3a5897aba443af162b0ddda180c0ae04b3f684dd12427077a1b814001ab02e8850cc0f6d7e4767307c0a0c34339dd399a65e3a76d818a2885bf5f0d40ea7fe5eed01f180f0259f, 0x45e3be3a09d1311849a898001ab34edafc8ece60fe12500bd708e1366c4ee3cbc500089f75af50016bf23b3983f9236125044f92b75a80b9972d9b2190013622b0f81860035605d0cc0f6d7e4767307ed85b110a628a216f, 0xb5f91d9cc1fb620536b27334d9dd78e222c4e84c0181725b4cc5144285368df16f97e08c41e9dd703527b648d7cf6c61a1936cf1708227950bd47c2908e626338ea313ec4f6e098001841ede77cff9f73e6b5749a6c3bcd9, 0xb0ae84c01817246f8b7cbf04620f4ee483c9af86a0755018414847369c7fd0cca836c97d5448c1c8faf38e7fcfb9f35aba4d361de6ca2f8423be3f0570ee003566b8d46c4f6e49c67815ac6c01dd2fac006ac10a1743303d, 0xdad9dd399a65e3888b11427432fe6d18037c2603ba199b0f1708b8660e050006ac226cda3cbc5000f157ae104320035618a0ba1981edafc8ece6d8c1f10a0536b25eda62636dcffdf36c33ba7334cbc71116228850a6d1bf, 0xc4bae3422fa5f7a8f5ae71d0a260006acc4a4ff11eb8d6ae78d4885001ab02ee2527f88f5deb8d6ae78d5077001ab31293fc47aeb5c3bc76aea86b05d0018a01e83d000350c505d0cc5bca208507b6bf23b39b6307c0a6d3, 0x69d510ffbc5001889c36eb20a86a3cbc5001ab02ee25d70e4f4213fc4588f42e717199f129886db0efb6d219001ab323e2527f88f5d6b8727a1311085d0abab38bb5dc5a99213b9109b615cbbed38261d3d37506214006ac, 0x380d2b4864a7d6a417ab8660f3ae0329628c001c229652c003364e780c001a75443fefac006ac94190f21647c4588f42aea5739c5dab8cdc59f129a42d05a0c436d8756efb6d69cceea0dd46b9a8d4dcc1a251e5129e2a90, 0xd580502e83db5f8975c393d084ff11623315282d8c1f10a51b5cb9ecefa1738b8ccf894c436d877db68a3000d586280a03db5f282d8c1f10b6c02ee47c918949fe23d75aef5c393d098886a165355ad5d22b978b9dd41946, 0x10a1dd0ce94c4a4ff11eb8d099df5c9837258882ee85ce3b89212aedb05edd72b95074dc79067d76baad8546383a436b0d428d60b56944d7cfaea2a9005abd5c33d060e374941299d76454b1b980d28e02b3b0ad778a3000, 0xd580531293fc441775c6840efa1738ee24840f6d7e476736c55caea83f6c311ebb3142150ce94ceea0d576b92f751a9b884db0704a324177d8430880bd398499b14475184f0b4f347a518006ac0286281edafc8ece6d8c1f, 0x4a694c004db4a694c0038c9b60024a08699a0024a68397a0024a68293c0033e38c9280021168586800338c220018a005c120018a31540600195f24405000ebb113eb000ebb11bc5000eb9d7000d584fdd7000d59ae11e800, 0x12503f87f000eb9fa3f400136dfa3f400195e78b3266f70598cf2a594197d1690a53c80024ede1bb07fd2a62e3fa2fa329963f1454f2000e114528a0014b679eec9e200271b809ce0033fe7c71938c00494140280003ae, 0x85414c3d505854001c187a0f40026dc2a854003771ee8bf17513c18000faf7124247b335df69c74f9de5ebabcaf705fa3316601fc3f5c2be4ccaf70b5857060f707f00138e0c41800138e15c2b0012505a8b5000ddc5a8b5, 0xc58e4f426bb6739be1a5b0b6307ec363393db8a5eccd4a761d5c8a0c6a90b533ab77c84f1be9c48ed272564b74eea27834acee51f6b4e73553c9839053381fd9b337b84cc6dc4188552f9ad360a09295327173983d00a000, 0x1414d2a5d48f3fd24a91a454453cacdaa291c0025d34a3fa7fd2207a9e4a32470011c6a68d428c003563901a80001e9d753d29c3f800c3eac01e8003140501e9461a98942e877b5e5bd1ebc57d795e02809cda02a03412, 0x78a8f5df0842cd0a9e1c34d090acd316600108b7bc2b001089dbc2a0008f5df0847d6f164f2532ccab9e1966001ab24a1662cc003136252c6e4c00008df4298080dac21844078189c01fd23917038ac123800d7b3821bab0, 0xa208b5efd1300125056510001ab09450d000bc92ecffa44ad53fa7937940c004f38548f5f5bc4758abe7d6b5d22e910a4d99fc002796a49f40027a3c47880033fe719e8002794f39e60001139c9e60033e67fce33c8003eb, 0x1ab34852b001ab084d2a00125358d29000050041442de368c54a037f8942e87747af15f5e84869aa77169c141b6509ba7cef39e7b5136b545ac952256a9fd3c9bca2e00312bc547a369ad360bcb294e6d1600029af4399, 0x28020a216f31494f6ca1374f9de73860a56177420839d6ce7206575776bd7925d9ff3ac001aa3834a746014010510530da31560a7b0ad6b57a289b5945a27a75d8832395d5cd720cf4b1e84eb001ab07952c0012504f09e, 0xdaba9df5d2a9d7ad43b821300627713b57946a673e773f6ce7206575f76bd2ecffa44ad53fa79378084000dab04d6a7b4daae47dcfdd93b668750e3a73f60017daf283f3d80049431262400019cd008410800a54fae94e8c, 0xb6259b4e3eb78a94d5ded9426e9f3ba83dad4de1b9fb9d6003566d23f6001c9966028020a216f1b462a81dafcaece6c950d0420840018a028020b7944a076bf2bb39b62e4e7f0210420028b814010510b798a93da3294e9c, 0x3c0027a37da2e0000a008df46d8a216f0206e8c53932cd3f8109170393af5ece086e0840016647ba8e950140100400e6fa22ef14db16f37462ad7e576733af5a877dc66fe1bd13a595ca75800d59b6e89800b5f95d9cc1f, 0x14c368c5117038ac2d7cebcaf0aa79d17788ce48f3acb6364ad841f55ea627d50db28f035ae91748d6442c34cf05966ca1d2c472cd33cb77807a6d31088cbceb5341893679aa341001ab00f01e0000880f01e0019970f81e, 0x2836a86b5acaece4b33eb78a8f4041442de62a154f3a2ef10483ac55ea627d3c08e7ad748ba410a6fa6ca1d2c407a04c741454b4004229e42885100075d1ce39800844240480002ccfade2a3d0280237d1b62885bc081ba, 0xcf8f0343bb376e20f433cc485a15d3bc13ec6a9cb5540013ca11088a6600297532a64003566b0a640034ed2e00008482814010510c516fdbc299f596668340ed7e576736c6c95b083f651acd2d93da71d2ba8dc490a96800, 0x78635d6ab96a9e7056a800708a5d4b800a5c35c6b8009e5a1ee5000a5d71ee3800d58432e380034e439e3dc600127b463a577c69ec5800a2ee2e4f517001896996d53034a7593a5d6a69d95533ae15c000422aa95c00067f, 0xd6b7286ba4272ce9d6ad82bcae659ce4043776d17e57b5ebca705039b045f5e9908660840052ebb776c006ac25576c00625ae162e15517028369ad2d5bd0b540057071e05053359c4a020b7dc674a9514bbbc76b71c0f3bd, 0xd6bace7d58b0013d1c0d2d0014b90b216000f15f5ebb3c8e6b3c6970c0ef695d03001ab34b3bd00140c8b81c56086c00014011be8db1442de368c5021a5b4cb1362537f5c28bd8b854e3ee33a54a8ef1dadc703cf01debb0, 0x14b80f81f001ab00f81f0019973481f03e002f14fa484ea2f1800845abaf1000a65279c3ba5231336f080042d4cad7e5767307ed8814011be8db0103746288b81c86f62e94b87dc7770004db70ee1c0052dcf1b5b59278, 0x422b52f139fa09a458fb1173e0027939f73e001c1b9f73e00281e263e99e2996b2740ed908ba000145c533591b4d68041443154cb13625bc34b73c2544d2e96f1eb5d23aca1a69903e589e63c0621172933a83808ae7501f, 0x2940c0fe2645b896990a66b2369ad0082885bcc56784a87d134ba03c858b4bb9f762699e068630179af132a15ba01e491637c28209de600136e09c130014b88b116000369ad00828862b48b11a4d3a8e05e6000588f268c, 0x9dc003560e3bcc000110e31c6001c9ad55aa0037d8a61b560adb5e567390197359caf7e997d916bcd72ccb62b5cdc1b80000280237d1b62885bc081ba3140850ddafcaece6c95b083f65281e25bb979a96b9aa5279010800, 0x145059a0800d59a4af80009e8df6f3800cf8df5c6087ce2ef0bd1a6217895be8009e42e05c0007062e05c000d19278dfdf5028020a20da314d6856de8bac72db4ad57d659a86962301a8f7152a794c7682ceebcc14caa3d7, 0xbec0034ee7ccff9c5b48b6264fdafa0007062d85b00075ce4af9800bea050041442de2986d18a3c8e68dfb706b4b56775e8bac8f5f5966a1b0aa79bc46b2da45c1629fc604c03c0758ef2ebb41a6779d4c5f06211ceb5237, 0xbf02808f25d9ff4715d9f71b17edede43dced2ac49c1001903215fb001beefa8a61b4dc1ad0adbf17a2eb5f76b28b6c2414662cb04f640b117e0004e3829050003aebf17e0004dbbed7e00067ccff9c456b5ac49a76fa128, 0xd6b78dd00000286fdb82d578afacf24eed2f0a9ded2b9dc00312eba78ad0400014382f1694e25a5a6fd6ab703820000a00d010510b798a6838942e877d768f5f5966d090d354c9edc5a736ca13750e9f3bce73826a8c1df3, 0xbd0d6534d2603e0037d8da9df7deeab686b4c46ec4ea45b3bc005f56d2c72fd4ef46b3bc00503b8f898b15f5010510c53a803f755b83696388d0df4ef03e002818da6b407ef401f0014b9ca39400140f135324a94a7593a0, 0xbf505d1a81f00136e0bc17000369ad0adbd104d16b1a001beefa8a61b4dc1ad5e8bacd6534b69baf6fd8d309a48c2400678682e80f2697a07898b15324a8020a20a61b462af1691b8ee51e031fb9407e779be380dc1ad311, 0x2ac504681bed6ec2e261c1000020db00f01a665379ce4d5260df0003c6a4ea38dd3fea986891ba1408400014010510c516fdbc41410df501abc8e0e786833ba81d32c4ce80b101f313785c39a6d0cc24df0a0635755b48b6, 0x616a24a095689845e251fc36c6952c1ce25a4f928e10c223dd84d2882f5a6922491ee0018430a316eae4fc964029266741700031132d6ca49258c5b090009124c43f18897132d6c7f14907b95d8ce3dc0061e4b096000244, 0x6f27d7586230b0000110590b2002fa8a61b438dbfe272e9a34bf8ec1c4a5eeade86b43880002240e81c002cd598805c2bc8720f704488c84ef984dbec6f27d75862382e00335a594b2002a3cce8ce805c8621612001226b7, 0x11838c000e63a923cd088c000021449b614c369221e32ac504296b76171308bc4a3f88887bdf5df6060cc9354b6bca4520b612924ae82c7f112723a59a50bb577bab82f22288a070a709c713e40b22302c3857a4f204dbec, 0x7ae52a0b8006b588f1169d80e4a0bfbf6d2ee302fe7176efd8005afc8ece6d85941b5649ad0a6d37bcf5867c2502b1fb0ac0000b3035476fe0000d66c8c85d00024edd914c7b800dddc0a4c50549dbb06d9fc8a03b0006f0, 0xa636e9e1e50016bf23b39b616d2d8a5eb2403407a441b4299bf808158fd88ac4c82e79503498a0a93b786ec1b67f2281e5000dfe624173f905c003f627f8971341772151e4fa492e7410c68fa77da4755af875705c003e2, 0x91526105a59de45d01c2917cd51d661e5790160000a601e020068ec87e36e9e2061ef22905daf930964ba244de4a46a3acc1b4b341c3ffc8ece6d85b43cae42e0469136455f66233ea794005afc8ece6d85b4660020f2c3f, 0xdddc092f70538351d6a6897211a6270f2403a45d5af8042000aea91892704001991c70fc7600009529c889412ac78e43a44042021449b614c148e0d0a20ec002c5af01e034cc9ce62e4f9288e31d90fc6dd3c40d311110f7, 0x3425f92fa453d343e852442223b965b0dd88aa0f2800042684bf15b498aa2852ce59682e6585800014a53911282558251e390e910108da010298db2890b0328f4a5fa1441d2edaf01e0372399939c4f928b391c63b2c95b1, 0x7fe001c843359a3101c29150142e4c4718a51816632005052100bab7c2419e40000359aa1c2cc000084d097e0b1508f29113ca000109a12fc162a12cb010794dd15b61a9124326fa1682e65a7f2f8035351d193079400021, 0x3a2148079a51e2b37080a66b57a1ac808374e40d097e2b7526a12444f2444810ee38921a19c544be9a80e1309087f1e45437ff0fe4c106451a457b322b20c88002cd6b57a05334c5a870cc5d244ca9a5cd1cb391a128cad3, 0x596c514d56c82e0008111138921a2a24c7fe00053008720084d097e2b6148f2e10c2203c0c2cd1e26959124c2a743e85244616960810ee89a0712ec673d27f10f2495234f62c524402c29843ab644000f2e1169b84c10818, 0x470e0000213425f8ad8520106e9910d24c2c36a115649921b6180f01aaa1361d182e414ce1b0931bb191000a8732d05c17000084bf15b0a4445ffa44d8705d8680f550c34000081dc4441097e2b61492230d2a7b0c0780d, 0xbee36e1791022b1d6fb030d36fd818000b5f91d9cdb0b696c72426c3a323781464c558b356d87ce18cf1ae37197929a4e3a694396dc33266370a320003a29b0dd26192d19000052a935092211120471219c521e2922d7bfa, 0xa4559264860618a078ec33750bc0e0300016bf23b39b620c308611664d37098300016bf23b39b616d0ab24c90d6c52f021645bf9ad390c0c684bf15bd961620ba6620a672009b0069bb2325f5013bed981ba2a69859648a, 0xac4ad583ec702e001914bf2a6a2636464001162199417ec0010f2228b4c88006281947a435858000e43030213425f8ad852645bf8ffc382ac9301848655184308b4dc2784b140f1d866ea1781c06000010b22dfce40bf15b, 0x18a0dd17e2b63286d81c909b0e32000042684bf15b0a4c3761d422ac932430e00018a0dd6fe3ff0bc6d81c22e06c2c000c50160233227ec3800b81b0018a00e6bd1b63d465629c565a0a01848c98b40d817d90a2549ebf, 0x7131c4810ee3d287924a918b1492a1a01614c21d5a4100184566e1072014878c2fc5071287a4c1a097d35549a852113c9113f8f22a1cee402906302cc4e0c824c3ab29041832475050904003f90c8f84320008b11750acee, 0x4992192225eda50cde41021a542818000c8ef42268670cba45d5afb439a19e4000720084290f10b0380692413ca90400021720148788581c034a320a6c506e8d097ec218456681834a74498241488c2d2c54949854d4d50a, 0x592fa2233071ccb2e0dc2b72d45a880037445e17cef000ffd7f5427fe0021c549a84910889c4a1e3f61c0002ac93219d0a2050e0001112ad50920800042684bf15b0a5819c80304836bf23b39b256c6d86fe3ff6d21c156, 0x499508ff8dd38834765a9059cb38005afc8f9236e339b616d2d88da3fe37410efe3425f8ad852870349333ff48897aa4bc82ad0ce778090178ab165873a39c14d12dd96aa20b935c66670d8635dd920356e378a2d2b25b49, 0x191d9ce11c202986d33866584dba34dc2d635a636db220c0000210a40c06d0dd0163c42c00b0000c06d1ff1ba0877f17e342904295afc8ece6d8db0b68d476925e38921868a4859c02cdd25f92002c000213425f920c86, 0xd2db5228b210b748869666000110e71ce00144a87a92b38001021a14282c000c23840530dac8e0c02c6136e6d2f0b5906a0cd9b7d8f06000323b39c23841ba058c2cccc2c000c23840530da6e8d370b58d698db6c8858, 0xd580840597e34290651efe1c0348f28300a43c42c2cc0106ea324300304c0d2e11c2029a4350a4883baa4ace068a6953b898e31d6b63d13d27f12482c1ce41a8218b914ccf09b74c2cd31b5a74b22ef17bace0019ad3a274, 0xa4852124c71a7e0a0398646a2419d594dc26dcda5b6ac2d641a813c66ebdb11e22b069dccfed951ef0032000d58419d58da386299a693b73379712e9d45c9a0cee86d23a5cbd10d29adf0a6800cd69a1340001a7265a8800, 0xc8190ac1d8f38b911b75aab356fdaa6006bcceee1873001ab01080b2fc68520ca3dfc380691e506014878858598020dd464860060981d134b847080a61b4b39261ef4be9a938549a85261222791dc70e425283f8c80c5cee, 0xb0b30321252470fce1873c26dd1a6e16733795a636b25564711e9d66b01ce6d8dd2edb33c2687347834239ed0aba9bd51524c536ff8640019ad3894d001ab018611c202986d373696dab0b5e5b20dd1a8378250cdef4625]
private def sub_c_0_3 : List Nat := [0x22a454006ac22a45400314e243f98bc5f464819184c94a2518aea911f8395769260005a6702b50c8148740f186e45c6825d90c380006ac04202cbf1a148328f7f0083742986d0521e3190700d23cb843088183a24c018430, 0x13d35667359c0000a5afcaece6c95dc5aaa3c00251acc9e9400e54e2001ad5afcaece60fdb16283f98bed324c45c0e437a26456961fb94e8f5e2beb2cd435d62734bc834c02985e07126492a4a267c003ae8f44a80052e, 0x6b364ad8808df40358a7121fc0418b96f314512629b6374368cfa7137f17d0314652239630b2c6936e4cf800b5f95d9cc1fb6205004144314a3d1ebc57d659a81ceb2c46067f1bf788b3a6d3a52f4876f81bf001088bd17a, 0x1bc082d0633e0007021bd8e49800014011be8db1442de040dd0a61b462b6f01fd8e5a47320b98a939545281c16bc06e576736c60f99f10b8943ba1947af1681e77855a136b4eb5724982901f000050535afcaece6d8594, 0x5e2bc4003c572ae4eb80d771eb5400503bb8b380024edd89be4727151e000d81f14e200363acb33e49a82d1262e93b7626faa3bad4d25122e0722a9f137fb4eb352048886c005afcaece60fdb19270dd2225ea267ee9b9bf, 0x50b88d3b90c1de002d7e476736c2da5b1748f057b6d636a6d33c39a9b2851bee82cfee2dbd0ef1de003566234f04fc866855d58993bbabce2f1b55e9cd42bd8005afcaece6d8a8383eb54b5142780fac42af134cbc40052e, 0x506b380a0080200737d1173e36c2ca1ba2de510db24703fb78536785e2b568ec5adc68e077a71620a028d4494ce430005afc8ece6d85b4748f0477e86798f01d9e8550a7db38a7750da0077800d596bf23b39b616d07796a, 0x16bf2bb3983f6c76b529d65ad5cb4fa286e9ca180059db4ed7e5767307ed85b1314050040103745bca26fa36c91c0fa449ffb84866d678b4a759626727ad5cb5e33549528e90c0016bf2bb3983e62b69a449ffb86d8848, 0xa52b56969430019e33bdafcaece60f9b4284e69f5e257275c139de150c508004f28459d143000da76bf2bb3983f6c40a0082885bcc52ce2194de5fee12c250f3bad5dc7ad5d21fa218002d7e5767307ed8ed62874a615143, 0x69b741a50a1b7fa3294b8716f54e016f4d461f9a88009282dc5b8009e428450800b5f91d9cdb0b2829b0934cc1b7c7075f26cebd8005afcaece60fee12c250d78800da76bf2bb3983f4de5fee12c250d670002879df3c142, 0x13625afe36f00005008008374510c516fdf46d923ede436a78cf9d751f23c691f140dc0b63926b5f95d9cdb0b2907ec95b180a07c530dada643227adb59c91011a7a9fe81072848dc2acb2534c50170d78bde7b626d7b336, 0xb28299a65c380b92a0fd921b4bd99b34dba0d2adfb7c7c02ddc5be883ceb06a8b70013d1f4bac0013d21038b0002504d096bf8df0006575640c558c026f23d03f3ab0fa2022487e00113e02c4a7b69113d3fb4082532509a, 0xcf788876e9f250001de3b7cff9f1c0b9ce1aca9e3a77783a1f42a783eb88094625c4c588c09637524a0001a7cfe21b388860003306d35abc97a134e7c702e30d3e256fc334d3800706204408007062a054000b5f95d9cdb0, 0x16eca9ecc9e0a94f83e8009281502a0008459f45b8007f62a054000b5f95d9cd9280a369020e5c942dc4d8a8102f9e0e9a71500001112834e000660da6b5792f426977821894671719a2b3e3b177da0ddf8cd756f2d21627, 0x2886d923926b5f95d9cdb0b2907ed881fdbc2986d6c733eb2d0df023ae8194f28f91e78c693511bc12373ee15650dde91171a111e27d425b6c5db79610fc395a65c31509112f07d102bd9852f4ac54912487d000eaf4887d, 0x13ae38e052913a0021109d13a0035617f393ae3129c9001ab005b51001b7a2feeb464819182f6550a468294662ec5128cc95ec000a8a063dc396828fe5ec0008b81c86e86c00657a267ec29081000050c5010011be8dd16f, 0x2de510db2470fa82c9324459d6bf2bb39b6307cb4a5e10286f75aa81cc29ad85946b236ac935a80bb7a2faf64648191832ca0b6e58bb14992944f19464920b1489c1a23184740d46a392b25858867b9f70e4e392f9f28697, 0x62ec5264a513c65192482c522704aed118c23a06a2cd6a392b066e77f8f9c4daf60004b4984373800000a008df4628081ba2de510db2470fa5a4935afcaece60fdb14889796708113a4b49843713a0000a008df4628081ba, 0x6f2ac55b0e55ec000112b756e000b4b5a24d6bf2bb3983ebda8991594f3fce248647a59a86a0d53c3a2960d0499a8e82ea78a93cee50fe530945e012a5e0bc00020b1cc5a4935af80b95f6f21bdd6aa0e045f46481918505, 0x78a4a8b53a90014b89012000094544a32445351d48000280237d314020c5cc51ba2de510db24724c368535afcaece6c907d13abc369a0b1cc8c0f7c5fa40430860001cc5a76f20653ca3d7b2dbe25311b7800caeac95b8f4, 0xb5f95d9cd920fa275786d39febc60fee156f6c4242ce416398b4db0b28d676f50562fc498a10c9be7c506d2049950928ba975200141b5acae78e9026f1a07be2d23275317d401c12e9535960d45a96e63d97f1e8cc1c7120, 0x4b69c64989d0006283ef021fd4143e80031405008008df46e8b794436c91c930da14d6bf2bb39b241f44eaf0da73fd78c1fdc282c7336fa0aea58bb142180726fc5f4641f40018a028040046fa3745bca21b648e4986d0a6, 0x4fad95afd5e80e0014daa36b8d8ab059e568ffc000225bab74000225b4b680066c9cafa40030e615993316637900032be5975800323e53b46ea400657c92bc0004e03ee3625fa1b4ffbac930009ff4dd2210c00093b7626f, 0xdb2fac47800beab69596fb6ca23db43ffbeeb71b4a78799758c788f001beefa8a61b56eae1dfa6b2d51afde5baf6b9ad36111f63ed689311e0027942212624c0049411e23c006fb5377d56d2dd7ff7e9b2b5f80f671b2800, 0x1b049a5fa1b4709fe3a88f1a10dc690e891e07c005f5565bec6d0a6b12bc0069f70200237d0d843795e2be4bc9d945d4baccb79772fa440a779a499f13c634a6fbf84cf47a48b0c5b1981e43e940ef804b09a7f6f6847d32, 0x89f3108b81c62ec51581bfda6b3a9024403e000046fa0217d77d81801a92e700e0d8e67d7910c3ee3625fa1b4ff5463ade60fa0000a008df46d8a216f0206e8c5247dbc07c3edf501b380706c733eb2d7909da25798861f7, 0x89e818a36fa4600411931462e9852fa444bab3807ede11e3a0ea0938ea5a52748011e00130a5f91c24c0000f011be8531bf26b11e3acc938223c004c4a788183e8000280237d1b62885bc081ba31407c3eeeede27b93626a, 0x927b4c651055963978113091b124b4893a0283578d137b6f784d3ac001b79192064606ff75a4e5012e87292d26115123800dd882e401bf00004004261df497c3e88f92649a706d311e0018bb14a40498000da0103283e8fe, 0x3aea7849bc8001bb105c8d91ea79d600011fbc56d8104a20237d29a4c23292fc939c1b4d675af01e4993d6de48eeb375eec41723647a9e48e002d78234be98649ed324c939403ac9d882e46c8f53ceb0005beb5f95d2fa61, 0x126204741c0894fa472c618920c72564b8059382ce506602b02dbd2dce148338f011e0002e05b7d8de42d8006ee16c2d800d582b056000caea441c4677b43528685ca894c95bab67d8de5f48000441702e0007061702e000, 0x58e2b0000223fa23c005d1ba7751a481f0006280a010011be8dd16f2886d80fa5f1949844780d9c09764981400004004261195be8530da11eb6f78a47488975675af01f95e02ede6736c6c941f4bceb375a4e791234b48e6, 0x24a003560e71ce0036f0e04df23ca38001b836c0f8dc001ab06e0dc0000886e0dc000050fe08fc50514005afcaece6d80143f807ec358711e2b0a2e250efa10b350386851e4f69c75023c000143f851433626a0651400022, 0x34e4abe9000020b78141b651227efa57a040dd23f36d2393510749824c530da31520073ab70b2b363ad89806a45c14717c2494fea0c0755098a53fa5091d843ab58e003560fa48e002d5e574180001120c3fa00356125, 0x1ab091923000f6de889480e000046fa028af40823f2de510c54e00c86d8dd0d891c3421b947c218440c07f38036e91279060b31382c7498974530da1ceadc2cacd8eb62548b828e2f84929fd7d25f5d1247a815a58a3ff, 0x47e62a70064a44360fba5d3746d8498a61b52386843720e51f086110300c13507f3809e62bacc4e0b1dffd0b80fb9ec4b822b51d491c338e262d2482ca354917707f000a441c471246495f495a7c25680017d2b4679d115a, 0xc223123ad6c20c48c9bb088accadd594b0820035613726e0035610620c001276f0dd86c0be800a449e46c4e038113cfbbdba5062e400e008384308b0861439dd5be13fa1040031734b37cad0000280206d9442dfbe95e810, 0x32fa18cb800d59ac73e38cce2edf11eb04f1a15e0ea427f89b52a4274f7d5b4a37bee678006ac29652c00606720fb8a5800d584b8970009c0360694371a09772bbf84cf244811f1a447dd361c04f313d1815aa48104bee10, 0x2047c46dd223ee24c530dacaf625784577f0e0b25a67c9c106faefb031944896de1c09fcbe9357524ba3a8317c0fc4a5c27a101d83a0727574a103c8d32f7eaeb36815f7df46234c4c59b518410013c8578af0017d4cf236, 0xcc28d963b9d72e10400662b96b1c003391b5126fe66273ad691b3506af756c6dfd6d2cf6e0a36000ce6c11976b48d800339b116f32464c32e0032be581c0000046fa36c040dd01457a8fcb7944315380320d80fe34a1b8d0, 0x46c0037887f0fe003771ee89e1fc00008029be95e9b61b6510b78103748fc530da315383370643ee3629107f1a50dc20b39dcef49edb8249f15f1bc051c00c31ae4ccb9b793f935c6793b2ee6f875bef28e5f4f51d497653, 0xcaf29e89c371a12393600f26aa3f73bd23802999cdb0b28d50a218a2dfb7a028db1b4e084d64cc9d0e95924f56e82ee5eeb8bed301c151c1d00859b90000e0c598b300120246c4f5b693c0037714e29c002cb6295b29424e, 0x916dbc0026f4d4b2d8a5287e200020dafcae0200a6fa57a6d80823f37529f73d1301a24c6d94414c368c54377a44086844707429e475424d899d8b880a48e41edbe72c291dd5b900000402080d0100537d2bd3748fcdb5af, 0x220440005afcaebc689ee77b6e4000041b5f95d9cc1fb24020a218a2de03f6f00ddf40500823f3746d95e8931b62986d4a7a27b84e039020e34a471d44989a937c8f6deadd05c5f2a2fc6a12512bb1c46a125a80fb0751c9, 0x314020a216f08203c0a0db0206e91fededf4af4db48e4df23d05eeb126035f8a4c1c6dbf69dafcaece6c940514c3692895d07500c2c8388c3929c164bc9ce429cd7648808d8bd28ad21ca0e8ea8e2f9c885eeca0ffc006ac, 0x3746d95e8931b7238718d04987bd37bf191e82f75bffa84c5c83c548408c811a835013122fc614f5929c13e10b37b99838e2209f2f7ac87b6a09e039ba53b58a1282001089cdb9b0016bf23b39b616d2d8d498d812210000, 0x12112a94ed6284508000a70e4f6839000b5f95d9cc1f84ef1694eb2a65ad4a1de243850c005afcaece60fdb1dac50a138001a0930f7c547fe001b78da0836bf2bb39b24d6a0fdb1010510c516f01fb7a0280ddf40500823f, 0x6dfb4ca1cbfb5f95d9cc1fb256c6028db1b450a13b82c94f7a1c27a165310a89bf805bae308380e40036f42db7c6fd406eb870003364ed85a0032bbdb83af9d2f50d48fb5a993abd234a50e5e284e002d7e5767307ed8823, 0xe4000046fa020a08f89e31a4ffc20b6fda65bca218a2872fd225afcae03c0a2bd1b68fe80d130e550a6faa8471bac3900014c020081ba288628b784101fb79410d2df40511f9b657a24cf897d01ac5e94267a484143930c, 0xecf9e388945231861c000cd93ee1380001e0237d0103cb5db69b6f0015a6922495040032b9e31a43e62492d500a46a4ccfad31c4b0b0848eeac5900008203c06808df40500823f3746d95e893314a08f897d0e4b2d8a528, 0x8c87969ced31640032bee156ead9f63798c8002d7c05cae034046fa57a36c0823f14c368839306deadf73d13870586253db500e0a30e4a870002d7c05870f75e8af18700021c3080e91870664a24ae09f3c3800109dd5a47, 0x7ce0b14100086f168a18b3000628046fa2de0500823f3746d95e893082034079441b61fd1b072b5f95d9cc1fdbd014530da9885450323037fbad272a8a512025d0b291c34141438892a001c4037c3009c164ac9993a1d0b3, 0x89e3f8590003140237d16f0280411f9ba36caf44984101a03ca20db0fe8d8395afcaece60fede80a2986d0b262e3fa27a3037fbad272a8901508731e30b0dbe89ee756e2cd412805231923392516400230e0cc94495c1471, 0x500a46a4ccfa26586338d4a80c2123bab7c2000f897d1a41ff6f5af25bc087f0f98412e91c449dd6a01b78000ffb7ad7c8e1c6eb0686eb8be4c224c20500a08003176295091b0000820340a0081b6510b78103142c9194c4, 0x2de5106d80d0fe1c85929a4a2b6d411f12fa349b7c5f4703e48154262f4a36f20b91b126d7e5767307e028a61b552667d13dcfb85789617a41f90264a70500d2482ca48f9d842477561f8004671a95018424775700c00657, 0x15037a80ed30fc00007c5f417235f0053b5f0150264a14d95d9cdb0b28d646d5926b507ed8d13dc2e41e90a86936e598ab3b71ad6b0b4a1057374634d2fe3d054000844208410003140237d0140208fcdd1b657a24c2080f, 0xfc41d1923037f125f0eeb0e4000c5010011be80a23f3745bca20db57a1040680f0fe1c85929a4a26d96da826de7c4693ff2fb6bf2bb39b63b7a0289314c36a24c5fc248e07c902a84c5e943e10fc91011a834f481325382, 0x510b78141b8629276ecdd61c800014314040046fa47e6e8b79441b66d95e8930820340787f164a6928a360e54a37828f0820000804101a2c928808df4a68b794402836c3f87231403f6f5af57a6e91f8a61b4b2c82d42, 0x7fe8c2461ff59a40461915220f15411b45e200069c9b5040003f0141b8104c50092de510db0750e5af80901d9c097459064922360684378664906f0003742a2090b2000684bf15b49c9bcbec17a14b2c54000015b083907e, 0x1ce1d6a1d24236bc400236082050c52f13f90493228fa489048daf10008d82098ad7d20a9211b482a3f08611824312b65435b6bc6702790c948978800a8440920a36082050c55afcae9719cab783e12b69943a047c4690f9, 0x36c1d75f072c20058624e04bb2446836f0a5b3a518f11923757880031538020ebe0283706c52207a9e619d6c1bbc4a45b6f0000506e0413148d8592f12df049326f051f4912091b5e20005923608262978ef0c21846090c4, 0xcdb048591e34c89be47111a1446d8bd241920003f0141b8104c516f2886d83a872d7d840623e102d3812ec911a0dbd2bca3d9c3c46e8c9192000c5041d7c0506e2515275b1a70fe11713df08000283702098a5e39b4b7944, 0x1f80a0dc08262864af12de510db0750e48ff5f61003a058624e04ba7c2488d06de95e51ece1e23747e8c90001f82098a0139b60929edca99137af191863292508628bc4001ce22322e8418c5e20003f041314379788c9, 0x20a670d8498dd802c0018a083af80a0dc9c097648b6f1a10cc7c524a34696018000e5840c50412de5135f0141b81d43f1b647f18c0e8165873833725dcdf2453b0d04e0dbd66405c6f929f08001b03c52bb6f00008961ac3, 0xb5f95d9cdb00fc2c92e4050283702098a1a07bd38021da74688d8f888ad32c8b6db1ad376e382721408690f936000005d138670dc92021001ab01080b2b65f8d0a41947bf8041ba0c803c069e53a29b06926161b50954417, 0xea1cb5f610c22311f08de8076bc0b612cae97059613672dd20fe1636123248c8e3ffb4ca19e31a430e8d4bf46d44d0b113a02f14811b42d43e586a309884056d910504d358558241ed28d800075d1e586800d5844c89800, 0x4894e507800dca8347450e8aa91149d4741e0000f814c516bf2bb39b0c2b20fdb1dc25fdcd0660efa115c9b00001f82098a1926c004e6d824bc53226f49dbc3763075969c69250a62e324000c90fc0506e0413145bca21b6, 0x4be83c000141b8104c507e19283f3696f2886d83a8724bfaf80b4e04bb244648000fc83e091b67c26e849a0f0001f820a644de93b786ec0e49c71400980d8b2d7e6fcaf8cd9ce35b618dec3a6336083c5948e01743c88ed3, 0x83cc5041cda5bca26be0283703a9b64bec36462903fe37765b6d0273812ec9161a000c56de028372401bc8bab6f8148d6da000572451947a75f34e9187fd868003141073696f289af80a0dc0ea6d80e8169c097601c91, 0x8c65e67025d806dbe48df5df690c68433598374910f8947468fbd2256abca2ba7f80ebd77386369d6257838258792d773e105c4961bc3891a64f6250b4a4bb8000141b862af34757c0a7d03ec4744c661c000c8f936cb3e1, 0x1f1232018d094744f73ab28711936e64a24b7163629f8700006e382688f82c10316ac812c2b438c80032bb3980a9113d3fa4080b3255da688d56c1438001b4ca1cdc806000208141b99b43aa0f314c363f9442dfb7b5f1b6, 0x80a3f98a339b616a2d4c38520d38ff88b919502278d01f1193252044f551e34d1361a00064aeeb5f95d9cdb0b536a0208141b99b43aa0f314c363f8136283fa029442dfb7b5f1b68c65e775af54168e0dfb4e6da6f1278dd, 0x37edb4de0dd1f0b6e7348b46ca78de0003141075f0141b8d38ffa271170e2763075975021c00008262b5f08b61a0506e0fee2513f8525153c8da1c0001920506e0413145e736c632de510db075d7c83d86c7f5dd6bc09e57, 0xc4790c0679780e703100027f88f11165ce39ff3e37e0c27d92b3c072c18831000756e8b48b1b16ea902ee8c77c654ca80025c4021c46400034e98438001ab08010000062b6f041028372416be61a3261c290527bad7aa0b, 0x6597de0fdf56617eb6f6be520a4f75af54168e247b983e23487cbff2044d6464031ba02e48d13dceac92225e894f4246961c0d1923a99532cbbd8e49c6bb59ec682d2f0a9215062c4b1e400671cff9f310ba274e4ff11887, 0x905b78de5f5df6024db23f37424e3cb4e3fe8a513af5918340f7821da650e5fa440469ea8d0f88e244059c951a4230de00080b129eda80705187254950001040a0dc90462864b0d378024db23f37424e3fdafcaece6d8efb, 0x10d1634bd784b180016f03ed2ae928d0282b32bb39c4a1dda0e847d659a81aea3610d354a8edb284dd3e7750739ea59b967d1e4dc80075d1e63c800c47888da8609531e40038451aa34005afcaec34648141b8104c56be, 0xb6107ec39b92e05983301f37ae69d0678d2f4c80a0ac77c699e018371ef0f13162d0db590b34aba4a35a4a46012c3464841314e1e5ee80bc2be1e4bc24281494281edcf1e46e8cc1f11fd8bb14acd50149c7900138f7ac79, 0x53d26d226ce38929ecd58d3772a59de3a9ca73888ceb96521653269378000b918c98f3ac001c490c2cc684e500167ac8b56952000dbb3e95529c0054ba94cfa4d800845ad24c8009e8dedbd80011e6f2d7e576725bec35b1, 0x28e001868141b8106d7e576736c6d841f11e6f0b780980d8b00fd86b0f9bdc10ac6958cee963551a32cdc9700cc6f4b33be7354cb13216cf0e80b16d6d2e699e0686306f0dc7ac68f2241bdc997b6079d21fa017b95068e8, 0x28ec360916f2886d8208141b81d4dd1bc0248fc4998a204342471e346d50a9211b37a000c5041d7c0506e25d9c1245b78d08670dc921bc000c340a0dc082628de6280845bca21b60ea8fcdd389d7d382489f028e340690f9, 0x8245bca21b60283703a9ba37862b5f23fb5f95cde821da624ca1cbf4894687c611c2184b09b74c2cce60fdb10243264648e3fe7c4f18d21868da2a216a508c1e2d038bb310da6d6e044416de78504b358548d778680d0000, 0x4ffc78d00000283702098a61a51e0916f2886d83aa3f375af8499bcb5e04b2bc0537a0876994397e9128d11b3407bdc4d02a26e4061b8245222f25479166c50984c44089e8a3800da650e6fc790003487cb8900010586947, 0xcdd3823662dc5e9fefaefbc63bad7ae334318d461df95e49af7e41780abc1fc2ef630e15d5a3937a000056c2314510b7ede083af80a9ba0288fc6e075c0638e47ecb4171414834e34004445c5f1fdc06763073400012eab5, 0x2885bf6f6be47f80ed781184195e028fee2491011b39b616851ca7290113d3d204c94ced28382b0ae2ec141ddd2c34000141b8107658e641722e2fa064e400335a724720000a80a3740511f9442dfb0b01e041b8104c5042, 0x2dfb7b5f23fc06e24dedaf02308186e5780a08c7f712488ce53948db6167e405a189e9e90264a676941c164bb0b60a0ebe0dd214dc5cbe68381a461573bd89a819bd0001040a0dc28e0283aec23143240a9a04c31fc691e3, 0x895524b0bab62ac8d023bc6779e12a0f0ac66f400216b5f95d9cdb0b43017018dc48808d3d204c94ced28382b0b60a0ebe8dd2c34006ac2704e0006ac20841000041028370a380a0ebb08c50c902a68130c7f1a478cf8944, 0xc6ae153feeb5ea8622b5f91ba9ae42c055e1b9dfc3d27b626864800a45525c280037a1040a0dc28e0283aec23143240a9a04c31fcf19442dfb7b5f23fc07812d7811caec5c7f712673509395b0b3e412405a127113d0b30d, 0x2881ff7d98a9c01051f9ba1bc51f611a01a4448de0427f06f4006574aa6f0006283741040a0dc0ea510b79bc36c51c000141b8104c50c928e054056c22de5103aa3f375af8d01e31a46f42166e4bb38316e2fbebbef18e33, 0x23bed2c9b67d050f69812dbc378a10c33fe89d7ac8c92a340f788c71237800491042341f400002837336a432de1fcde8000283702098ac505bca2075d7c9743fce0df66f40aa4336cdbe488d030ab30a2000c505bc0a0dc, 0x1b8104ff8dd8ba508000c92896bc479bdcae0506e0413145bc3aa3f375af83fdf5df60440924b4b26d849be8da74688db071f037a89910a051c4f89e352105c6f00019251020dafcae23cde8141b81d51f9ba3145bf5f07f, 0x1202864ef13dc51047eee2852640fdafcaece6c334aba56c6d841f0283703fd873726f53626a8252308894136f422cd58d2363e254d0a830ced068e826b32632a8a3720000d66c8cb194001722926326354062926400014, 0xb2340dd03be67d898d358d2c4d6a7506600181918232b5f95c47a4c0826288db070e81da943ab6291e613d0a94629c74513dce585ef0de0018eb1e63e1920000a0dc082324a208f1bc027771ee3723336345d11e000208de, 0x5158fc330000820506e075012028666c68ba8c103248e378a2d7c12cdb01b1666fc678d46588f9058dd43e3a03f01725a46caece6c334a1596c2c3b827be9913326d5345b4c5444c9b8186f53f62900e519b06829a433170, 0xb5f9bd4d26d4c98cf1ae3748c19b810fea5067183977e17237658660001040a0dc0eb8a2d7c12cda02a0362c0139bf19e3519623e4163750e3271d2645509313316d491b186645de368c8336fedff23a401bf1d039a2a8e5, 0x3695b1412ecc0d17a22bb41bc000208141b8629a7290dd7bb105b6d1920007f6ee11e104c516f2db8a0054068258b2d7e6fc678d71ba468ffbc178a8f1642c80008f0283702098a199b19244820eb8a004e6d01501a0962c, 0xe14b6e624dd1659b459000ddc3780ae6d41e5bc648de0003fb7706611e0506e0413144c0596be69ca4c64e10c2304b6123f3746d8a3a4c5344b647093b5f232621f1ddf95ca8a3016646d9c821a268588841fda74e9e2a80, 0xd0af07526b327f89709e163c06d8006ac2764ec006576730146e29154f17a2264a658e0ae13df69381ac2dde69edb2c69b00002c8478141b8104c5015cdaa68b7ebe0ff13d0788b1923780006608262b777021fc378a488b, 0x1bc0506e07f19304b61147b5f95d9cdb1c23843096136e823d4d1ba47e104c534e5262ca2ea06d7c19ab647520c39c8993b8ad894a1afe0949792e161d2293dd5b2a16e6d8cebbc3126e4006acc47ac13c6b1cf8e3338bb7, 0x1b81fcc5041d7c3785906611f175a70c946454503293c21846096c29168fcdd1475348c2d7e12caf84d9cb74b636c30b1b08ea6e473913276c518bd438ad8963c9065fc1292f25c2c3a4527bab6542dcdb19d778624ce800, 0x372000a49ff9186c0000de164198478141b8104c56be0fe674ff88b89ea696de030158136107e3418b645a9b49bb7913af54c39b90248c8bea4153dafcaf0159ce4ab3ee08dc3e00a63d089b6c8cf7b586a9c2cc67400014, 0x1bc0003308f0283702098a164378ce96f2db8a00540682407f165af498e0b37c05c678d71b8cb48ca1f25e3a361175ef9513725c8c66fedfebb136d246282c80050841fb96406f051ebb0006cb2d3421078009191130364d, 0x6736c2d0d9f80a62b616de0fd80f020150283703fa718ea82cdf97653693d020e5c94941c11b87c0cedb5853b863d1af36cb7e5d800156499230ce8000822c87c0dd0cc23cc516f2da0292629a3612328417262939a9fa06, 0x8fe108f1a3f379beefac853ef4895ac574fee637e508b126495948b1bc0003308f0283702098a1643747c7011bdaf83f99dc06054056c20fc68126ede24498646508a485d8c92a74e43964029b89e2c80000ac5b9bad7e57, 0x7a00b3034648ea5094d9952ecc718d85d2f0549d084a0019b27b9760002c80496f0283702098a02bb08088421bc7fc6eb4e8aca410c6eb1bc00047e0349a2c80496f31404670066083af80a0dc4bb247611440fc054d0261, 0xa2602f699439b0128000b21bc51ed7e57beace60fb30bf5beed8b2cbee23d261560126e80a23f91c348f8866314104b7ebe33bb2d540dc360d3949b98127bad1c072dbc3762b0b32864089aafe0949652f161565b9e3fc8d, 0xe4003141450940515eec21b85bd2e98a9c01054827f69d48b670660002c86f04a03a048a384a000378590090e4128099445dc1280008f0cc628208b20125bf5f0de33bb2d540141b8930ab1b069c51d1fa93b5ee632b84a, 0x224fe03300028a1280a62857b80f02072b139bb16efbbea5bcc56c2dbc23c208150846e91f9bc0fd3806e075dd6bd505a1869d23c61a933e2984692f28b51fdfc6c4164bbd8c3ab1640001120a164003566e611e000112bf, 0xddc7b8a1041315174660f89cd4e29331452c5d8a200075c3786f0009c6e206f0009e8ea8590000cc514250140120455e87e000514250141b8104c5628cdc5bd5ece002bb083f62d3788fcdd042dbdbec336eb16482e478d2, 0x165aa46f6d9426e9f3be9935451113ef220a452789140005140a0dc0fc1fc335afcaece4b7d8642c598b805da06f143bbeb03e2b3426a9db2a3909ba7cefa64d55b1506129a55d257d6c2c3a8d58da9e9651369291805209, 0x28e5b8b70009931508394700019ad7e576736c0a284a0282271d0b157ccede8e84b3c6dda359a112000335afcaece6d81450283703f07f2df61c0fd86695749a4a46159bbad8841314859e2beb2cd40d47170d4e1743be84, 0x94028b4a091c86f5366ee83f6c420e5a91e230e8c18de4394926122ed16ae1287663196e0b43435679f5b3ec4b668dd9760003e647e5a2fd150bb00028a1280a0dc0fc1fcb780a2d282472066b5e6f53616d3324472d48f, 0x2445d800066b5f95d9c9450283703f07f2df61ad85870940287201f159bb8f73827c0d2ae91bd80d8b337e33c6a32c448ff0825b8bb6ff2b30cf791222dc0003f0ff0cd6bf2bb39b605140a0dc0fe5bec381fb0cd2ae9349, 0x80b95d9cd8669574b25eee3dce09f004a0e4029351d72d2824721bd4d9bc420ef220a48aa0c5d628c5f8914932532e2207a51593727465ca594cca8001a74d0c900028a1280a0dc0fc1fcb780a1c9bb820eff33256619ef2, 0x6736c2c381fb0cd2ae934980b92f771ee704f805604a0e49a9048e44d907ed8841314224b720d1d0b0e2d17632a89e2e8f82453998a317e246487287ac252fae1331b836e10d5db7d65b8001450283703f07f2de07c335af, 0x4bc414934ec2dc000335af28a0506e3db89808cb700028a1280a0dc0fc1fcb780a412390335af37a9b377041314450b76d328630d14a278b5bc8838e83a845000066b5e514de8141b81f83f96f01501b1666fc678d465e57, 0x94a358911fbdc48b2a45382ec1e43c8009281e43c80075c5d8bb0009b6fc0bb0009283586b00028a0506e07e0fe5bc0511455007dc126a09482472066b5e6f5361eeddd95d9cc1fb62104c56d32865b90b14478a89f6b45f, 0x52075d0498a8be4149108c9d91a4747125011525ca8a57d1943c8002dc1048a2900cd6bf2bb39b605140a0dc0fc1fcb7d8703f619a55d251a2b1c16ee3dc50a0fdb1a26858a23eb2cc52513ece51c5c22fa444bda9c2e8b2, 0x283702098a0ffbb8f716f0148248a2905501e513c5d1f139a63b140f2000335afcaece4a28141b81f83f96fb0d6c2c384a0143900f8acddc7b9c13e0695748dec06c599bf19e351965b83c889228939361692f996954041, 0x293c28ebe03015810b78725b5bae27dc0c94a4089a048ce9e8528000f21f8335af80a514250141b8104c56ec2b282d139bf8ba3307c4e6e25234ebe03015810b78725b5afa27db7b8192902031801008528890001f8a284a, 0xcd5120a200028a0506e0411baf7f034bec9b93e222baca394ca100049c5f2469140001f852a062a22243c9450283702098ad7d20b6f6eb4e5235270b20002243c87e0cd6be02e5728a1280a0dc08262a2f9052453b22ef12]
private def sub_c_0_4 : List Nat := [0x8f331cb6a879278e92e0e51120003c87e14a545031450942c8b780a2d24500f866b5f0172bb39b0cd2ae964b028e08392091c99b519089083c28a148b198921322668a5234b6a873394258bccba165f9450e82882240001a, 0x94104c518cdffaf8b780a03f618b4b4a91b74932246a48294000790fc19ad7e5767251425041314294a8a061645bf3680a80c07f16586464824b4e6f6958cee963548c32c449722926337f6ff91a9bf782642fb4918bb14, 0xfc2247f7020f2514250141b8104528754c8028b4c8da126703a8000fc22781079082297850fe0cd6bf2bb3928a62a458ddd963248a16fcda07ec36e5695749236ef60ee62a0a5114a0003f0891fdc083c866b5f95d9c945, 0x2f92282080002851425041825b095e8140001f8335afcaece4a28413141e4448fe0eab6ca8cdd98807ec334aba491852eef8fec1f764ec082000a284a3141f83aadb1123f8a8cdd0145a781079083b19324e6a12c1c52800, 0xdd8990be81cdbb1577297e0f3b4e438660016bf2bb39b63beefaa5e4b21d69245a5de3c03c800b5f95e89b3983f6c52225ea6e7ec3a8000287f0f48414443d580475de048a45471094a4c330002b25f0ce4cb0940000a24e, 0x56595ec4af0b37639d4c3024b94725c58867938a48a60f200144a2299e1e4001d7beb7987221e3d27f2d781202795cb4a225641043315351251e2a2cb20e3a2a1866000050fe1e902410409a2201a1988619fd8fb2a3ab07, 0xfd13044c581ba3307c4e414a3b859079000630a49729d7501048b2000910b449014a0000a71a292224000143f87a42321ed6e36078a929fe5a0774c10fc0000a1533f87a42321e444a243c9478a8910b411103841c52718, 0x3f87a44486608c75c7218c2e52906481d285add490c90007f0f488943cc8a2c1242840000a1fc3d222433172319290721d7bebbed6d07908d7990f169dfe106456f04b71d5490f58b13c0648000287f0f484643c54c3c810, 0xdf6b68330793f87a4235e643c2246497003a5a4209888b0374664881920035e8f38ea620000143f87a423142d6e3607896e2185c0003001dc5b4b470641b37e611ef3c7480b7000311210a2a612da0007725fa4051400014, 0x5c46800001acd916cca8000290be560d4324000530da1938430881826051948d518ea39cc50002d2106a88c9000050721e93f875efaefbbccb68330460f2324080182d2104c432203841c690e88ea75033000028390ebdf5, 0x4feb2ea198a000444690e4260c5282a6a926744db9695975f0db800028368c9610c220c0cac30050fe7739b7af92bd901b8642eacc5d791a88062c1b7000052cdb2b24a70e179b800005073acd3410fe5632b3866dc00022, 0x1121183321ed7badc6c0f10fca4b7ccff2a63b864cdc03a630879ab8786ec000193566ac000143f87a42318ad6e3607896e9fe628000144447f0f48460cc3910f322284070838e831454d44c4c28e910b40ee1486dc0c169, 0x286828000142d2664f31bf000050fe1e91128786e8cc1f1392440ee9d66f400014026058eb96908354778adb9126ec000140cc3910f1e93f8118c50101126ee2c0dd1983e2724881dc5ca75d4d2a6628000143f87a4c5010, 0x1ea936a099c20b22a57eec4b893e21536c95568dd8005b654629a4f0000507f71287893400014083b287fc89a0bc49160000287f0f48411136bf2bb3983f6c50f6d3287b592f4ff1ea3ba6e307a823fb8943c4340022c433, 0x3ae5a660aa85355453900002bbf528000376888c50661c8878f49fc28ea246480f1126f549c524340000a18ab5f95d9cc1fb63014330e443c7a4fe010026058dd8892d254c209bd8a45c92448837e82a89a1678a86a4822c, 0x18d3055f81302c75d4d1695515446300060088a6fabf00005139709b5f95d9cdb14bd07cfdd134883b840abd41327e609ff89cae8098c653431800300dcaa4e9d2ba0016bf2bb39b6297a0f9fb489be80680f1dc2055ea09, 0x287a4fe71718c3746648818c0000a7172a27f0f48891eb6bf2bb3983f6c617d1342d27e423eb2cc9112f0c64b87ed0ea1c5749b638d12220b366ae9c8553cdd24fa18c002d7e574a0ce6d8a5e83e20504abd1dc7ed220f5, 0xb629112f53a3f6b880001418c6ed1118a0cc3910f1e93f8558a98c9a7803f89317628226784898f29b4b92488672403aac6000050dda223141990f1e93f83d4773008f2868a98c9c21844078c6913c4c6ecaca9a5c863000, 0x2d23242095351286a2a2cb20e3a20b8660006ed1118a0cc3910f1e93f83196321a222c529e2898a841c742ec5dc03c44af137a318004524145c9788002d28b177000b5f95cf49fca26b88524ffda6bb0005afcaf44d9cc1f, 0x1121993d17e526868a1143538558dec5243400059a1b24919d4e000b5f95d9cd1342d510b30dd54114acd29c434000a9a8928f151659071d105cdd8003ae318c5000029bc56dc8918c0007221e3d27f03318a37688863012, 0x828694e30020e67f65455dd88680001443c888fe1e90826ec44dafcae12a456f0dd91566581c1d049183acb80651cab29ca26b8a4229c00082a339725380010f0e4b5e90c092223f87a4b484137795d9cdb1df6cb2fb80d, 0x61a003780f13091304e9565d80000a2223f87a43318a4341187221e9beafc8390c644360860003d27f0772cbd8eb18000143f87a43318a4341187201803a5c0a11530fca7000014b5e198721e93f9bed2180d0249e911169, 0x32b0c186c58129b9ec4a0c5424c5a0bd67dc28d0b8fc7103f0003888682df5ab88001279b6cbd784e2000494cf6db40006e0d8e887e2014cb445a0800d584c498800028f75e7894128002890d424b44506265dce85dee855, 0xfca4a7f9565365a07758c5b14798618c0e94ea00ad10ad63a4e1ac1f80000a1fc3d2198c521adf692cb4d124b7bb37804108c0c6fa8e443c888dd9701b42996310c5e43c4c26c76452107ab001d132cbf29f5d82753d199, 0x3d2198c56fbbea3f10d2da0f2b182321ed6e36078c842185a0bcc6302090e60a9f5ba2254dd3a9b96316c30c2620000a1e93f8198c56fb4972250d046bea3910f169a249bd2d8fc2f318c0824353e22481a648b14446c0f1, 0x4341194e1691f81056d07958c4c4d6170218c886d0a65e46100e1071a43a285d434b65fa422ec5649eac4af07530c325e51c9c198000142627f0f4866314868236fb1c8878082431126562c29b37a6b0000145385a4721fc, 0x2183a08529f993b0c252a890932d5aeec914430000140b002cf197d56a12a4510c000b2d794df1f80000a2220cc878f49fc644654838d21d0a6e262442d09fe421bb56ab1b8750a4de1e40001443c7a4fe0e40cc62afaefb, 0xbea36afd5d66d0d6afbd8d6ba4c4006fbbea298865f7baeda5acdfa7c7645ae10c001bec5332c6d0d6eec5906b2430000144441990f1e93f81e49a90c20e4294fc4d4885a13fc848aaad7761599141e4000142043f26f984, 0x1d0aa07e41742e000866572e0ce77ddf514c36afe1acbef755963686b4d56d65fabb0e39b3359bfb612c83403580032bb39df77d4533696c77e9f1d9a6d0d7aebd916b26b000339bea36898b306d2d7ec7dd56b45c0006fb, 0x4992394e0000288883321e3d27f07e32289a45c9aa442d09fd0d0a48aaad7761599143f0000144885a13fc848eaad6f3551434000838fc1f80007e0d21d01620baa84ff1307e0000300377da2243c1e53d1ac53f13667907, 0x8883321e3f97d40681842e3f150a1a2146b07e00042e06006df514c3683321e3d27f14495d542c888b93543519c6a54da897995ac75082868002893c65f80e1071d0160ea29c898910b427f90f1d55ade6aa2a8400156, 0x3841c741300b0a722616843451948c75aa239d508003ae0f405a1a0003f128a893c65f83321e42e070838e8260160ea29c8eb1313fa170003f128a892fc2986d06643c7a4fe32222e4d496c752f8aa13f841382c255aa17, 0x1a4070980ec5d80010b80f1f8945449e32fc2986d0663f8c888b8d026a4b49f47591c5f14f1c128ca84000fc4a2a24530da4441990f1fc42f84308830542c888511725a576389461a80f54f21aa885a10b8004a2a24f197e, 0xd954a10599c4e29fed7823500f7a3344214e26933c1d5420000a0fc4441990f1e92fc78d44a5142f6bc07c05542070838e8260bb02c1d453923a3ac4c2f891011a807bb10b253098f2f3dfe09b6f885c000ee7e2c24001ce, 0xcc878f4aa15d8684541d1094160ea498645bb80e43f5420014e2ec91c4449f1475d80006830928ebb0000fc1a4c888b93525aa84a9a9a5511d5508000288890b8d289a9119113520445cbe8fc4d8298331e93f88daa1300, 0x600b3568cc9a2566ca98c426f1d55080042e3f11121e3d27f1508e853cffd9144d18d1d88113525a4f9224c9600c5cd0a2ca0a82cf726cde43de4997c4ffb4ed7cffcae08d402b7672f7a3305b83fb842d80002885c7e222, 0x343324a99465231d6a88e728c0000a12d20445c743ff53d24cab1ce992649802ec1ce4debe4afb3662d68d795d80000a43f386fa42e2d1af262d8730caf8eac2c9fd7ccbb00012d20445cfe1e953c3191121e4d899e82d11, 0x4445190b8fc14c3683321e3d27f06926c645134851024f25a13395a43544682acd60144aa10c42a75455080002816c1800fc238410b8fc14c3691121e3d27f07429e645134850c622e40896a442d056a18484335b9d50aec, 0x8a65222c1250e784dba34d6d985ac6b35698daec887300184566e10522a0709b4b6d4ab6c8559570a040038455aab4002cd69adb173d8dab0a0540800044b9d73800640c84c5babaf235100c585d80000805b06003f08e10, 0x881100005b0618407e21e6446540e1300e654d4d2a78ea1cc0001442e5183332220e9047e1300388782d83032a03f08e1014c369111e93f88da679474889e4b40ee8612110d094a0bb9cf726a91c7461f992370bb2be281, 0x1b42ff09b4b6d4dcef2d90c2cd69bc337bf763ec1e443b2f16948be7e62fc0042217c2f80037717c2f8006e7b13847080a61b4dd1a6e16bcad31b5b53b22cd6c6d823b0d11a56250ef6b0220bf7e82fc0038317e2fc00422, 0x39d0fcc93d5386fa45fda317d84dba34d6d9858db5e5733689a61cd66ba5ec8e783b6e685f000061847080a61b4d2db9de5c2cd35aab6eb48cdec2590692d08ed5acd2f2833c228b7e2285f28117c0027a42c502003080a6, 0x2016c1800f4445190b8fc0cc7f03985822e4b58031720e68626a9c4f25a05f4304340a29e073000050f49fc43c0411121799e9102d80f2d1211fcee728c868184300cc8db08e1014c369ffb2221440aa13003434153648e, 0x4445190b8fc1b41990f1e93f841c692410b0654830be91d33d352702d14490d0be000050d08583a239c91c588782f91b4cf28e5a07721aaf92bd90106316eaebca0120c00126153534a9e855511dc0f50d6bf17c0000a2a1, 0x91c31136551a0a54d804c90b60000a6111cf840530da39d2bc83613696da9b9de5b21859ad33727963de29d920c0029713c2780035613c27800308e106e84eda6e16c4ad31b59d8b236359a9060000402de111ce0c007e10, 0x402d85b0003f0398be6440709805b0b6000398101f845c9685b17c0000a0100b60c007e11c20888a32171f83683321e3d27f07392317cffd9144d2144089ba444f25a0ad43090886a1799adcf68ecd90665670ce348a, 0x1a04088b9fc3d22243321e0b0c00d0cf091ca70e74eb8784f000014dcaa787e4ac20c6306650820c0000a089879224b926d20c0000a089e2fc6e442481f8000c24031ce0000a18c2370be6fc793082f8000dd1983e284073, 0xcc878f49fc25a4189e2664d840d031461ba3e284103000224a31729d71454d14600005044c2f28d00e3c91b28c0000a1e93f922481f12e2f4161794657fb4c8180002925a441ab1ba518a300002924217eb728c0000a12d, 0x26c424ad373c2d7b1ba2a3bd2ea11a9920018477de13bd6dd0ad5ea74e8dcad000708a88ad000d59898419092120000a5af2786132680b860acac4af0c965180001acd91649e00020e3487450a20c0002d9421a04088ba22, 0x3f87a4448661a01cc8bcdc1cf0be759532e54237280b207beefade60a6acb2bd89b5e51a38e06296a6c3cbe2b4681d4eba20dd490c91d9bf4d7ced31db48f013e946000089701da000a8d8dba8784820ec800745847086fb, 0xb452803c8006ba8d2d16264f6598c9000029842890c4913beefaba20dd4169e9962b4a8db43a8bee8d4aae26a0656800192745842fadecbf4dcd3a32763a569cd05d3b2568006acc44ec09f963c4c764000140b6878a1102, 0xf2003086112b4add66d8e2b400289551188568000140b6878a11023f87a4448661a01cc8bc2f9d654f7280b207beefa9064440c53d29bb5e42a1807933584773d895e168f2592e53af870314b59af88ad192bd2d35b65b6, 0x8e242af312ecaf0141194679f81a32438db94f037079001ab0a3146000088a314600036421bdc28c0000a05b43c508811fc3d2224330d00e645e6e0e785f3aca9956dfc5ca846e501640efa9460f31c49715a26aa3f65d12, 0x85f12d536fe48855a498790000503305b2844086807322e7f0f488943d372846e51cf0bf7f4eb2ac1e6470790000502da1e284408fe1e91121986807322f37073c2f9d654cb9508dca02c81efbbea419111e389a1e525912, 0x499420c90000281e4fe1e90b62243321e1989222c0d1896a988b902488558a9cdc1cf0be43103026074a115a000051326ff56b228a100025aa6a38903000050fe1e90b62243321e4445088b9021a01cc5f4dc0f239d24266, 0x2a640c7380002890f7dc632f31609e1029b839e181966d0d84ed5fac34ce7204a065c822db3e16aa85c005895e192d04000487becbcb686c386a6bc9d3b4002fac632f37ddb1e1a684d4edc996000198f49fc1bb390de8ee, 0x2690c0e9842d04f075c4b9820b12415633af51ee401d960d24525ba03b9ec4da312c16c000141124b61e2db2a3c6c7e1ab02c4d765a901ef14e451592060000a0793f87a42d88943c568c945822e4090bcdc1cf0bcb94eb, 0x1a29214848892db2f892db2a322a641591a20032b852a03b592f0e7000052d7e5767307ed8d133f7b4d2f4840fc000331e93f9adc6c0f10fd3fd260eea021e4000140cc878f49fc0b62243c8e73183e22c11720434217903, 0x1b03c67f96e0b60003c85b0cc878f49fcb5e8583f65778ace689db183e14b6b25e9fe3b95f8d100016c3321e3d27f008079b5e04c0b216caef159cd13b6307c3f052dac97a7f8d11dc1e4000141133707398c1f0c1d3526f, 0xbc4f0f462170019de1569770e6a4c1ba33240011ebeb2cc5fd0e903cef0ab4bc9ed47a0295aae796568003a7749a727d1030014a75942ad6b3e868ba743a34400422d4a344005afcae1fa898520f2000f49fc0b61e468eb7, 0xda60d2a3a77507e8fa2350da0035abb6bc5a311a800c4d894b122874645ae545c0da46036800c4b95d9cc6822ca0de038f50c435c39160014b88690d000c00771535133251a00034cefb4642a50c8a000626c4a58b5aef4, 0x138270006572c3b846895ac4d894b12173f440dd23a74517888b3a3d0d278504bd50b58c8b000cae587708d11ea8d036a3500195f709612b41b77a6b570e7ea151030da0032b961dc256b129e4c4c589143a34e679f4bb9a, 0x22e54d44c6c4fa0000a235cafb84b08d12b589b129623c86490b9fa714e92f149e2068a34332a784079d3ba350a9ccf3ee767245a191535129d2649022231b6373d14f69d0004941789ec0049e20e685e94701389d000494, 0x8676507c4e446a0032bee12c2344ad626c4a588f219242e7e9c53a4bc527881a28d0cca9e101e74ee8d42a733cfb9d9ca354e845c0e27dac6270ab3d18722644e0009282644c80093d1b63746c4f65f9f2c3b1382700001c, 0x451a19953c203ce9dd1a85bc3b9c3cdb043c8884e3cf1ea45c0e27dac6896c12352ad1b63746c4f67753a0dab28d6856a2d5028d4004db836a040021e3d27f0449bd5271493a000c4b6bf2bb39b610dcd097ead11bce2b56, 0x22f3c1409562a70ccc6172ac43000049ec4d894b15afcaece6d846d8dcbc53d9dd502a04004db838a0400494180300000143f87a42d846b5f95d9cc1f0cc50c296e1b625846895ac4d894b11e432485cfd38a74978a4f103, 0xb50301e7c3214160a34355055b706000002816cfe1e908d6bf2bb39b6307c331430a4587708d12b589b129623c86490b9fa74978af0a35b516c2d4a4002022631b762f2301c549e2068a34332a784079d3ba350a1e50f0f5, 0x50200294d32c4d895c39625f0bef43235000f15f595a43879c000143f87a43305b08c50c3cdafcaece60fdb0b6301429161dcfb846895ac4d894b11e432485cfd103714e91d3a28bc4e8f4327393c79d42b2a7840791ac63, 0x3b2588b2ba631c0000a65767327b4652946afacb36a343a8734e0675f4ea0ad3a779fb87756772f72846b299052896a315a000eb8bd97b000050235afcaece60fdb128691141c842c3b84689e742f89b12a353f4589d25e2, 0xb6118a187943c224deceb85ea88004f20560ac00014c4daaed7e576736c2516250f301607a2460b26f6e156954cfac6d9a622d5511c630163a14c9c516711f6eee55420000a49f85e3514c800a5ce3543000dd4f00c018e, 0x4a8a198f83f120f3d0f6ab54254c1402b93752aa5d8264aa886d0104b402d448e88de96800014b5f95d9cdb19089783cc1fb60a6515b116aad6a75cc78c76f6dc00db2892405a5a662a79acd2f913c492d0000287f0f4866, 0x301729cd37b71e9500f4a24b4ea1132258d00a015b52668cc6e133266f731130000287f02d9e908c50ed7e576736c6d841f0cc1e46015a9e679e15217c4d894b15e27487ea4225ed323c17d18e746601c7b7b03d288f239a, 0x2f65ec000141807f0f48660b6118a1879b5f95d9cc1fb616c4ad4f344dac868eb5439788ad00002816cfe1e908d6bf2bb39b6307ca1db00cc1e46015a9e679f12e26120f3e152172c4792f13a43f52112f6991e0be9d198e, 0x216a2d4b256ecca4449bd4813f5789dd4b40000a117b5f95d9cc1fb616c4a1a1d7499de154e793da311ab870c060cb36e11ad7ce5091ea8c54d3ec63b504f545c6c44c0035613d27a0017c2fb757a1884962c4a1dd0ce77, 0xb5f95d9cdb01b429aca39f4d2a2c000143f87a42d846b5f95d9cdb183e300331430f2a04ad17b44cfad1aeb5854e90fd4844bc3c17d3a3b95894f269931ce692a3a8300e3dbd81e50cc7c1fe2622f6c10f1534fb52e36c63, 0x3f87a42d846b5f95d9cdb128707c6017bd6a1983ca812b4899f5a35854e90fd4844bd894f20f050cc7d7d3a3300e3f4c98e6f6079cd254b6152c1f9178dac96e53a8c4c87a31810b52dd99488937a9027eaf13ba6f400254, 0xb6250e0f8c02f7ad433079502569133eb46b0a9d21fa90897b129e41e0a198fafa746601c7e9931cdec0f39a4a96c2a583f22f1b592e26b94ea2512254b5516c15321ea878dea2201651d68274a883685324973e6f400014, 0xcaece6d8c1f2f6899f5d32c4d8975aa35854e90fd4844bc7934c8f05f4639cd3a3b94951d45b0300e3dbd81e944896c125aa8aa2e7808950cc7c1f91743d52e369bd8a4c96d429344451cde8000287f0f485b08d6bf2bb39, 0xa6589b12a353c90a8483a43f52112f6991e0be9d198e301729cd37b71e9500f3a8944896c125aa8aa2c44cf037a559e8c3306e630e56dd9f27080b6cb58c6f4004f206e0dc000143d27f02d8c05025687a8460cc50c3cdaf, 0x31c7090bba3300e3dbd81e94589b55a812b445c3307980a558a9caaa8acf91258db35b71a35a94367164fc331a889800532db2face10000287f0f485b180a04ad1171ea198231430f36bf2bb3983f6c2d8a1e2f7ad5133eb, 0x8557897d394d2ee910bba331cc7cc039a6f60fdc7a5403d2891349ba971b6a2b254fb18c085a86ecca51f0899e13f5789dd0cc0000a1fc3d216c235afcae6f4b0b39b6050ed8c1f180871f5a358552112f6253c9a5c782fa, 0x60046d8bd790f2000112e40cc0000a1e93f816c235afcaece6d8c1f0ccf1694eb2a65ad468de243816c000143f87a42d8c05025688b8f50cc118a1879b5f95d9cc1fb616c50f1bd2c2870e14847d697b1362546a3c3559e4, 0x1040002de03b5f95d9cdb0b42dc5e2e26a534cb596b5bc490a7d278d66e4dd42aac0967db96253bce54f9c2a74e7d9db06683f6c50e89042c04699bc002a88b7d1fc20e6843cbde9782081dd5f0f20027903b0760014f6e5, 0x2a09cfe6fa9e02260fa428553e9d3a1d8b087d116254f1accef082489079ee6046e47d9db06680a045c9d7071f45dd15337805f944a51777c3f6e01c242285ef352076cd25e33153d5481d8008965c949c3389bb4c83cc2, 0xd840eea115adca630b95400760000a542dcaa7a5615a37bbb8ad000e25c7282f0237a0000a0899e03012471b4db224ad000911410c60c00000502de03b5f95d9cdb0b42cee94bc5a65acb5ade2c4ce54f99e9b62242cfa16, 0xda70cf7f16486e0701d80078b89a94d32d65ad6f12429f4e882de03c096bf2bb39b3e858f481504e7f37d4f011307e153a7b628762c21f72a7cd115b0b438953c6b33bc2092251b648e4dd42543ece58d551d554ed833011, 0x7b8aa83c83b2086f76e119e1e5914495a07600356119232001e2e26a534cb596b5bc490a7d3a2a678183b0afb006f4000140f216ed7e576736c2d0bc5c4bacb5ad324f14a67d6b3b3e7790b0113d2054139fcdf53c36103b, 0x10883c879000ddc558790014b833066001ab09d066000051e2e26a534cb596b5bc490a7d278d66e4dd43953e70a9d39f676ce88f485b02a09cfe6fa9e022761603c096bc08a16caf0159cdb1b6107ecf89043b68433372, 0xc09809553716b8d76fd5f71704cd1bbe209c0b03cd59170002971332660035613326600301e046e48f302904001beefae26a65ad6f12428553e9d3e03c0823c3312ec11809553716b8d76fd5f71708ddf104e0581e6ac8ab, 0x7670acfb6b91560000a1e90b6054139fcdf53c044ec2c06f1694eb2a6589a156b54f0e5699de29f4909d3eb33ece4dcb3a8354f381de6e08c10b169bc2782ae2c104c10b8c5c03b001beefae26a65ad6f12428553e9d3e03, 0x581e6b72260010885a0b4000ddc5a0b4000052780b00a07cc6024843c001d747d3e6002110500a0002114f21602c00047e88c5c8de8009e5ab0308610014bb6a15a001a157567178ce334167c27400279087170000b2cf3, 0xc060ec558b8a67a473c3bc647ad6799f67728528b81e854e6ee513a3eae6b011652b4184ef162c08599559386e27a40a8273f9bea78089bebbecde35d6b84f2fbdfa1688dd1323c832d64e5c461680027a41a47800215074, 0x7494cc5bc2b77b0d35c8774e62080005bc07821b8e029e70a81d9e902a09cfe6fa9e0225116042ca2adcd8b8a6772b48eb52759e0fb1f5734ee4ad2142cc4e030d175567780f1bd43d79dee0b4c5b9bad78820462080005b, 0x1122c0280a99f23008da66a6a2a4004221522a40001474780f02026b41384b406785f6248ca1e0013c81302600133a67a9337a0011da3a750568006253c99e139b9a451b545a000c4a7934ce782b4e68558009e70a81d882, 0xbc42d348eb631ce691c815c098094331f6487a4139fcdf53c044e267477292a15a8b023c831366e2888deceb488879ee3de44c4f32bc051528dec81b585f2408ca48db931c3b226000956d062dcdc8dc000149e778b48eb6, 0x63ec90f48273f9bea78089c4ce8ee52542b51604790626cdc5116c24909993244bd95b2c7320b18446c406dd21519944a808aa308004f3bc53f69a8c2184002114f2184308000140b78230183b104faf129e48553cd0b8ab, 0xc4d3cc1dc2a42f7885a691d6ce8ee56253c82acc739a4a856a2c23950cc7d923714442a4610c0a63818c60be474464548001a725d1d00002816f04603076209f5e253c90aa79a171577885a691d6c639cd23902b81301286, 0x42f7885a691d6ce8ee56253c82acc739a4a856a2c08f472a198fb246e288b610a981c3092444b4880990f5a02d050a420a9000050606e5d96143655312fa46e850c2000050f485b02a09cfe6fa9e022701e04c11808413eb, 0xa14a254991ba7a87a6e2f20222080011b62fbbe926f13dd318a4a27e3436cfe45f9d84150f0000282262c3a349112d2202643d680b4142908308000140b780d13034c087a40a8273f9bea78089c11808413ebc4d3cc1dc2a, 0xb0619d9fd8917a002790bd1520000a4f38540ecf485b02a09cfe6fa9e0225116c2c0781304602104faef1626c4a85cf20ab169a475b2867466398fdca734c912a2392b516047906152f70610c0dcbb2c2099fd95bb0bec55, 0x17a000b41b3b3e308000149e60ee153eb42f78b48eb674616f01e04104dcb02ba43d2054139fcdf53c0448668b0880559dfd8430372ecb0822f42852660ee6363a8917a00033625152dc9fbbdc7b0630e51728969101351a, 0x8808ec49198610c59d2200010a81d8bd0be2f40005f3be17c0069972c77c006ac0be17c000140b780f020826e581454cf38540ecf481504e7f37d4f0113b09f5e2542e198559df17a9213244bd94910613d190808d5adaf, 0x2ccf1353cfad6b9e296cfea2f0aae53a49b2078f485b02a09cfe6fa9e0225f5882209161de10b2f4e2342165c07811b960529a2a5112208965c924293911006268500580721ec3e67414000014c0b80f02244185211fdee7, 0x8969106148444c993652b5b5f67f2bb390a00000a05b02a41911027d85be8f49fc18088372ecb08267f656ec2fb1568528943d4f408af244c0024851a3188800001402a5c92429389a910614901520000a4f30762f45a23d, 0x3d27f2422b533fb2b76264440bcb63a898ab32c838820000501d9e90b6054139fcdf53c044a22d8580f0242a9e6209b960517b9e0a68b4a5a8f5f59669fcf128bea777842ee54fa2f4f01d2388209a122c08f0a066c830a9, 0x2b42ec0068c2ff9e05a39a4a67783b8c20016bf2bb39b616c52249e2d5b4cdaed69fe2f73c0b4dc24e2f9b878b0439d2d1d4422f4004e36f42f4005afb3f95d9c8a90009102dec24fe208b40820000502d81544409f616fa, 0x281401d9e90b6054139fcdf53c044e03c08910415af15395c11b726728df045b15062f6426e170e2ec9c626c4bbd08c162451a03433a3184a141d8004eeca85bbc993c308000bb48927a2c3d118539c2f9f97d6e8f13285, 0x17a002780894dbc4b8dd05e042ec000143f87a41d84628616c0a827df53c1116c22e492149a909110bf6581c33fb2a2aeec1040000a1e90b6054139fcdf53c044a2207712cb929389a07083c2f9841401d800309b4c28000, 0x89616c001fc3d216c0aefad8409c1d8200841f81d8000287a42d81504e7f37d4f011288b6103b08c50c088824da2ee44a06e05145288bd20807083c2f2c80ec001041cc82e2a904000050cfeca8abbb082000028938be498, 0x7616c411400a0591149845132fe250f533600226cc220e61000014076590359640000506e117d7a0700d964000052178dc22e3280e01b1122080003b292630b905b54c54f5f7091ea16c001493185ca520c7412711b79f7, 0x164559264370e63911d000248330ef0f8076500284a49b0a4c7a827601128775662a689800229292778fca216167dd111de00005217c851ba8880003b89b12944a21000370650893f20001d9400a113544cbf8943d4ef000, 0x50c000cda5a4e80011323e4aa968000141983751e2551b832a442550008f06612407712922953512956362bd20434039a550000524442f1ba954000cc1bac2cfb94090a8f11f000249bf91d23c0008e88111186e8e8000dd, 0x3e2834adc8737a0004685257aab40021678b6bf2bd136736c60f83b2861436b25e542a88774c1a728255500097f3fd22aa2000af51ff066012fd44953a92a84000144e9af75b8d81e243f7cc3c50c6ad45800d6ea49b7abd, 0x1b08139e948bb7b7d6be4c23282101101c9394834e3fe89c4588c8be3fb80cec60e038006c204e7a522ede4c232b7d042023baf7620b91e684dd1d13a80382d475e27c0b8280e0005991ed13389b3956d2cd473ccf39bd, 0x28a2ed7e576736c60f83b42d44d551bd4bc204fdabd1c8824ebc9f3fe37772c52490a4d5d2e201c46d8b85a9cc7b84600002922682f120b40000a26148a32ad7e5785f44c0700b4beaf4722090eabfa48c8722256ca380e, 0x8d85f949c37223502b22bd2f727d630001c84086807357e0000a42f22e072199568d31b149aae000524c61724786e8a9c691c840859564dcad44bd9bd00195cb0ee13ce3451a97b855ad5d21fa2f60001dcc389c3d4dd000, 0x28aba442bd33ab1a261021a1421680003de506462c60000ec65245894ab8002ae4aa6f400014b5f95d9cdb0b6307ca19bd55c4906e8cc57eb18ab19d86eaf50495b91127c6517bdce271e789c000050deaae57e3e06e924, 0x8963707a8ff5c60000a172490a40606cb33fb29166ec1ffc0a4b24f1fe0001da8b118270deae05c4b8cffc561b83d53eace1180000a2e055c0ee440dc57b15a252c6452a2667ae3001b192444b5c40006e8cc1f0b4170000, 0xb77725a330d00052513f1a1b67f22faf10000ec652455c8bb000014e01c216dae4000050460165c650e178dc1ea45c650ff8d2b8c00014076ab9712e33fe22cfc88944eb4217a4d57ac1c282c69d9304772e3000ab81dc56, 0x2b2c34000141180581dae31ba3307c2e0245c04a1aec9103717230d92d0fcf71598beb8c00014910af46e701b5f95d9cdb0b536a2028168c65e41df1239c54651c8c5e3b9d3510179f41f8a0285656de1d64c408d5727362]
private def sub_c_0_5 : List Nat := [0x8a58b210000518ddafcaeb8e8988c02d51d2431d39d25a1e6ee63a001634a391850c28309982c7400014b5f95d71d131180586e8cc1f0489767019103715eac6a8ea41869ce2a328e462f161300d8d80002925a1fef2, 0x6369357188cb5f95d9cdb0b536a00b4632f20ed8e9ffd9674a1e322dddc093248da12670e900002925a1e6ee6440000a21627b40ed7e57673014e71518ba4b488514704b0da23df84160b033214a4d5a295dd3de74a471d2, 0xb510141d93d3a44421e7112a29162e88927a0000a4632f3451a25826aad5a5f5ddc96d89b25c43a40000a31b11918ed7e576736a171a1627a59a89c05076af4e9245e224b488514586d121058252b13aa39ff27a0000a2bd, 0x2bb6058d8002f320ca360a0584f00d6376c2d0ae12e300006b36462034000465af02d95d9cc1fb62b8d0b51378ac6c9e8dc1ea45c651f91fea562925e413b584093d0000527fc840a0a5400014636b8c465afcaece6d85a9, 0x1180000a05b0770bc359400a07ff6344a48a54c44abd58d132609024ec0000a08c27b9bb37e324ed18cbc83b1b83d48b8cad7a7e634846491131fb2300a06ae70496ddc961512e3caf6258d91c8d8230006ac2384700028a, 0x3040000a08c2a65581de6e516c7737e3227baf4c113d000c741da761ea45e7043327a0009e88c63a2300031d617add7031d0003306eae3280141706f91b0c7400014077242428ca48b489718000284f44627621ea1a1e1ab, 0xe045a583a90a13bc376450646000a1ed33d291465456894910e9010516c8c000143fe2b8f4a45194054098164be3bb8887f1174787f70260fc296d9cee0723127169a12a2c0030004e514e9000b5f95d9cdb080b6a2d49d2, 0xe12c8d3097902a04ed4a8b4c5c453ac4e8bc4b4163547a8ecac8d85132241922750013d211b240019ad3aa75000053699e948a32ad7e5767307ed8b23a26859e2ed64bc7480a8100260592f8ee15ca2f8887fa0347a270fe, 0x4ea0010b3c5b5f95e89b39b6307c1d9430a1b5a5fa5e6007a7832754ea0011fee553d4453a8003d2914655afcaece60fdb12869d52225e895b590b3c53d200369a75020984e9275000053699e948a32ad7e576736c2d88ae, 0x1185593aa8b2870be1991727a0015703b2ac54e250dc1ea45d674f0866a2c0013db5f95c46153a269d46e0f51941d54aa750000509edafcaf44d9cdb183e230a983b0ff20b889103049d57f25e1027ed5ed3793e7fd5d44e, 0xdc2ac81404e5e7715e602a9ecbe93b84e000050285afcaece6d8a812f72112f25c1e039577af4537702361191e0003616fa02a0802107e27a0000a03b11854d4d13d1ba3307c19de02af4ebc88958328a8c4f1180000a13d, 0x46d8b9779cc7ba944983383c00001402bb081d811df53c044a6d177227812068ba0705ec514a2410f8a9e0a16bf2bb39b6380f020a96e48dc9e98cd7dbfe734981c6c5d320c0d9750c7844b48808d3d484820f700d0e5, 0xd840ed368bb9122f54f206e051762881c4a2410f895b09d259320f0d95260ea6cb4166724fa75dceac8bddc07a512d2227a8205d04db326d6aeb075f1be4d9c27000c1b675992ba000052d7e57a16ade4fed3a049129d275, 0x2c279c68e26c4a588f219242eae159df10a800228e57897361220234f53fdee01a2e9b8559074664ad9b58a37997c6f93e4567ad699b1e93c151e105400005028603c082a5b96086e36bf2bb39b620551b81127bbea78089, 0x38944821f12b6150c66bedff3624c0e375850d320c0441b2f76a5c2e8ac418a757fc0a027000cd52c13a8000283fe780894da2ee44a06e0514528a9eb5f95d9cdb192c990786ca93075365a0b3389d69405428727f70ab2, 0xc4ba20b315700051b738a77a4970003dc7a429d1b8000285c9240c0921b2d2deca152003616fa02bb0364968513b202a0000284f77d4f0113b0b01e0402a0eed781115395db9237c103fd368bb09d2245ea9e40dc0a2ec51, 0x2ae0037de0330b7d7022dac10d7efd3622b167a8c2b42b400335a6e2b00000a456c078108cc58df814ef313ca48ff98c02a84c28dee3e240eeac9b1092af821afb3f2b17069488eb1455c004f211c23800603c09808ab95a, 0xd484ff136a548589759963751beefd3685475715a000a5c47c8f800d5847c8f80047a59b53a6e00029c51bda2b40000a3f8df77d62b603c092bd595e60a7625ec919df90dcab95ac04dc5ae35d6797eafbd886c3902ceb31, 0x509e0507f08de2b603c092112e5892330de2c5f5df7bf0ab9d029efa676319631099d5a700c6569f1411bcc0a84b2776669bb1362523e4cd212b4571bd1140960019b27aab8001ab311eb0d639f1c667176e9e342bc1, 0xe021384b0a918e0000a30d87e5f054800029c48a89015e2258000dc1941382a0000280ec0aefad842267813d09d9b82362d8ac6f00e0540a0bc8548c78972113fab533fb2b762641802977fecc4e3b94c66fe51225aa184e, 0x2a225b776ef8fec1f764ec202000a883b12d17482a279d8258000ae491b193226619836cfe23f3b85bd448f03a8404c3919ddc3f8bbd2860e3c00049830fbb88c8003386c7770fea504040001504e153610dd1983e0912ec, 0x49c313080c4001bb105c8d2b40000a10f9c10bcab8000280ec46015d8409c2a0c749a405228ae4c3b783ff11e0446645ee5d9638c8a48d29fbb04600048a32a2814f000b6ca8cc42320000a8270a831d26ec207613878322, 0x48a1fe1e702917819ea010261be896a4d14db78ad6eb188aa08a4ba2d2b34b7c6c3b843d1fa0d5541d62a1f03b8001c2c203b80000a1302fc944e087d8d25bdc1110b805bc000222de5bc00647b5f8a2c48db092f50b7800, 0x283295742f2ae5bc0014328055c000141180406543c261be896f0249a0ed2287f14c368abdaf01f95f6f1dc67256924c1fb63bae33848188aa08a4ba5545a405881a8edfd06a5e59af50e216f8a8120000141942306d03b, 0x20c006543ce040ed2287f4c243d0b5af3d395e899101e8450ee00b3a8af4a7caf2b23d00001447e83657d51094944ee00002944cb323d0209877d25f1b40ecb48e641614a8514fa588fc6217cd472b279acd2fe3d07a000, 0x958924752bdac402cbda37000051228cadf40401dd223b93824fabd47e02d1b8001940ed22a5d0209877d25f1b4c00771d21e21414cabd47f428ee0000288fd4f4ac2de0000a0ca1190f02416f21e3d0078480000537d0ee, 0x3a85a7828c42f923d2700048a3281dd223b88dc0001411804130efa4be368240d42de8dd800eea14af4ebcac0900000a245118368240d446e03c1dedeb5f95d9cd92a1a85957157b6307c6507f0209877d0a61c70ff8148b, 0x6736c60f80fdf43b81dc4f4388251c4d45514e4284379262052f081000052d7e576736c60fc05df43b8083001b51e459c9393e858882724bc353033c57d7450efbd44394ac373ab438001e409349c9700003b1949143fa61, 0x46e002d7e576736c60fadb1922050b07ea26f169c8e7498870001515b713ce89ce894700ab8810002337d01007632922a5f4c2123892db39c544e891989ec009693046f6bc07e574b88fd06881a26ab8e0157090002d7e57, 0xcae8dd2e44f103c0a89a1c57b5d805850438002d7e576736c60f88cdf43b8083001ea1206d15351350ab32bd1c88242807e898a64bda5c000744a89ce1dcc007a83b47e8347429e43854d44a34acc8e02807e3810de2f935, 0x4b950938237000050466fa1dc041800f50903681d9ce4386ad1b95351359878c2f1a89c2a14a34e47dd0e00041a3a226a720000515e8e441211a262700005456dc4f10243d1b8002a2b6c466fa1dc041800f50900eed780f, 0x1e243d2ed22879c186a16f4b80000a6fa02036ad7a16caece689d92a1b0f38148957a8febb00b0a09700008cdf43b80830009054d44d6646e3c43f25c47e8dc00014118041806fa2a63b944d660a08707a8481b50bc6a16f, 0x14c0406d03b1ea8711b87f92c9252e44a8ce55c6a16f0c96bf2bb3983f6c6c950da64ad37396179e34436864001be8080da53202d5eab4000050ab83ba44118322bd0c80000a03b1ea8dc3fa1c119be8770106001206d25c, 0xb24f3f70d94a1a34713625168790b11df32485cfd3a7714e9086cfad0c63a4f4bd734f093481e9110c82610d0012502604c001be80803b2ae14225153512610f895b4387bca0c8e4128dc004c18984090e000028120466fa, 0x1b56bf2bc05673b9e0fdb0b24f6f70d946b54341425c1d469d34dc7780ae29482b71d5edc164c8759392e000c4b8985a1e42c477cc939a31cae0000149212592ceee8809700001485e2986d1f7b5f95d9cee72c307ed8db0, 0x282986d2490668f5e2beb2cd436f2a683be17e15060d472cd23d3fde20c9ff032000050532491b54caedb99bd03a8d3a69a7f71f78bc05715fdff5290660cc004f20660cc000140210c31b830c6b8cd5d000028436178a6, 0xa7795d9cd921d50ce3495637c0000a0102ac444a0c6c713131288460fa03cdf31737f428198000282306d23785e3515a0320640000a0640902337d0100770bc86c4a2a6a252e66e4349c337a365740a01949092c96019000, 0x203681d832e24738e89192a69f51bc2f56835086a5c1c84086848e20c7c5108320010de260d24127be4725c0001902408cdf40401d8321b845d3e81c0666f80bace0640006d1be866350df00002829a5649f9100f524daf, 0xa09ca5fa89064000460100648fc2406453c16b770c61d1be8530da0764348ba7d0fbc48b79be1a9819689568d2f41ebc6c2ba18d06537dce43400014118040190e841a8fc240da4430bd4c8d421a434000140c8120466fa, 0x901901910d37cbcd4aeb70ea1f97703200004144efa2a61495e9d75dcbd007aee000a55222580b475d4f5495e80015ea3f016bcc000d8a276bf2b9be0000ecab85097e54d556b71b0a555090d000190460100760c886957, 0x75395ec4af0b479463064bc9c4bc4a5a60d165686b4d6ab896f4d9a39e2440064011b3cc130687801a0004f20d01a0004941222340001492097e48d1e22223000168488360788480c8002096c24ae2355e848000230086fa, 0xc21bec979248b456dfc2611f023308df5a1ad3712de939e74db4be9bf4d55b159ab3c1a17d000598654a0a5700005004ec2488048b44904bf244889f00318470803bdf77d46e8f80e72168f2bd1c8680fb8d856f2b2c759b, 0xc200ef7ddf58c0fe12b92f129b9ec4a087c2be986d8db056559e64e7539457d000df77d650068b6d679b4b62bf4c34000140303306e8122d091004ec203a1911e48592097e489110e6390fba573e03281dc60129b9d043e1, 0x3c21a00066a970c3400014013b080c0122d03312201d0c88f24825f92244439abd48a3286ee10df6246562fa4f4a02a88910000500e81824804832168013b09220cc4787c06ec853ef2412fc912221cc7245a2b63287c08c, 0x28060090642d09100e809d858470803bdf77d46e8cc1f08f0f849090a2306525f3ef244888731c8245592dabcd95ec4af0b47639d4c605f592d6c923ca24bc4a43fc9d69834595a1ad69a6d3261b7a709b79168da74bdea, 0x1dcc02250910240000a412d84914a9a89910af51fd421220036103b1e3adc6c048280a84b72a21040000e812013b080c03b4885a032068104524c6172dfc246274562a67dd531c40d00000a0dc22e3290d84628316048800, 0xdca03b6994397e30d22513a042080001406404979c9fd97b977daada6e9652f24551277c2feca082181323980bb25a9201d0d0000cc712bf4074000090760636101203a1a04119b248374660f83bc8f92a850949360b90f5, 0x226f81daf393e7fc6e8681eb0f22e9d52aa1df42434d5327b4e6d97501a00001406404c069be022bce4fee5beb6bf2bb3983ecc2d8a16a06fade283b0d01f8fda6110497a439a10d0000ff8dd194916272934c22bad7e57, 0xd6e3c4df03b040a855116e1220000a1be0640eed781101a04d0b65778ace60fdb10d055c282aadac54d2f4bfdf2a847ab003d320b83488dca1a0000140656bf7de576736c5965f7beb07d985fa22085a819667d68f40980d, 0x93855400198df77d51ee8ca65899bca782c42d0d9de23b5a46fbdc7728b7db4ab863f7e8ac31ca1256000625d088f4cc00041204b7db885b0b654d9552dc00154169aa2554000140761064526fdd9406282092a7304a1800, 0xd584c89900002004b65b072ae05521a099825b8ac1982ac390ffc632f3beefad322fe9e05a15536677ced5f76d2d8efd61ab34d89aee1d93878b0348f7649481a53a5ca554001561c87fd6ead12aaa6ec602c4fcec8fa856, 0x3666bc002452a650e9c969286000341571220540831d06490c090eb1e7af75b8f137c0ecffecb2869145725f99947a80a9041253e60eec2dc660aabc535e6ccaa80002940cbcefbbea76afbb692657ea1f9af420d88d7800, 0xd1af4090f31d655c489afa64555218108c6054bceb71e26fb7ddf507720aa2488a00a412fb0729f4077620b471304ab16e2b05fd3c1b33b57ddb4b63bf586acd3626bb8764e357b70d1da4589b72455a9d972b0001e29af, 0xb73625a9b5822b65cac00097ee2174a8a585524aa8000d055c48815d6e3c4df14357b4e680a4c2860000a0320d055c48a43020054090eb1e7af75b8f137c0ecaa943905510ac4885206612f94fa028e0b74c12860000a032, 0xd03cf5eeb71e26fb7ddf507655c758912f20563181048650c7711197ea88a9abd2aa660d7d32c4cde53c1621686ccc91df3b485efbb696c77eb0d362c3a788ac5492dc94937c8e1d6002a4a5263723ea3ecb2dc001622c3, 0x286c2cfbae32e5af944a878d951c47943000050049bcc078101defbbea8862546041aa277e287051626363db11fb9ea4943000370655041d60000a1be0d03c75b8eb040ab4292bd1492129b9dc0d00000a82004000019012, 0x500483b28666cde02711e1522b44a4525254498485e1404780002823c6e0ca08c23c00014280c2cfbece33780f0203b0d7c323017251229143a3f8d35244788f0000500483b248374660f844c96b01e0437809c75c60, 0x4ae3aea3c6051501e366e724a821f095500005047a438c6054bc8120120ec2da761b83d48b8ca3f21189e44b7ec920aea90058142700c07fb360a9ecb286c1e3630c1d350ca1800d583a4748000443a47480097eba414143, 0xdf4044479400000500900907623cbc8158c690ca18dd198488aab0b4307dca04852b054d5416e11e002280ca1eb2435f16e0005c81d8b2a8e3b95eebe148560000141f03306e83b5a0524b94a499854c594ce2043b888a09, 0x3366bcfb80d026270cd80028082472068077130a9c4a97e3d4d78000281a0192bd1c927ccd88f3fe3740989c7ec66c000681b40414c8f54fb4dccd8000287dd85af3908a64651550005003403201a04c4e1bd28600034032, 0x3e2884ef0000d0500a183211e3680815555c66c092f207654d5444a1b83d763cc54166f4000320d050c478102800eccd8523ee6f65f953512870c21ef2b69c8a09f191c66c0003b1eac00775222a6a26b31bd00050034032, 0x3422a226d0b1a42a000014064048a19400d023c08272016ad5570a61b477888941332906264cf20e45c9a9f185f23c6a25b92092532d4099d125238ea618eadccddb45cfacef0000641a0a188f0205012e21b20434247106, 0x46f1293928937a0008b8173360000801311e50c001400d00c8a188f1b4040aaaae37a9c0540a80001a0a014306423c6d0102aa0ec5417e5131287a917038ac226141150000cd83202450d7906811e040a0272016ad4ef15b, 0xd530d34e1dfdb1b673bba70d0000c6191bd0d68e6de50d0000190682802a0ab94337a6bc06a8b064000a006815055c2821c2827bcd78320766f406ae05c46c16344b8adb9549917039080d780015055ca00680640ec4799b, 0xd0630f20a83be500c698fa06e6a9962635e624b16867662dd8f86800077ee39a9d226bc00068318369ad1cbbd063c005e5732734a00000d0790c66784e6e68c7b99bd072c5400031836b1285d0ee6611ebc57d659a81868, 0x640eca498c2e4273611bc04fbff8b854d7c914270f0ddf0ff781229309b44e0000645c8c614913912e6023c0a02700018c0d0f1694eb2a650ab5aa781513eaf2eb331e1a0003c5a53aca996b54f06427d396d66b5454000, 0x22e3282d46940dc094d4512940000a26d07719d229535131a4721021a04b49a9068ba545190bd87f154ac94a0002a11ebc57d659a8194a3961dccc434d5327b4e6d97502a00014929c532f414a00189b1294a1500000a5af, 0x3a27022e9bd001bb8f745d320001037028ba63c0001413803c06efa14c0ec6e0f522e3293e81cdbcb38a746c2fc9450d87d39c0cd4f489458399059c1de43f8198000383287a8dc2acaa10d95b2fc410a70004da5286e0f5, 0xda344f10000662700780ddf40c81d9de3c4a24ef0002ae29924dafcaece6c900ddf436ad8c1f0b4af51faf346db84b0d2439279c68e26c4a588c6973324f1ef11183c40000a07f103b785ec98dd7bb0ef0008ac55ce7151, 0x2d23994880b87e8347412d8cd1b0ae9160016bf2bb39b616c60f97bdc2584e49e71a389b1286d2c4458c906d0000501989cdf477a44b001dc7895ea3f513508ef00002855c4e00ddf56bf2bb39b6307c1d881912bcf70961, 0x362834744c98d88c096c5d3820000a00b1c85a6364af2606c4d88004be914bf2513803a08324e3800012897e076704cc9593385f0e04373c44d4e00008a71d519289996788000142b52bc7345038270400014dbc56a57eeb, 0x52d7e57672272c900f01bbe8530da0640eca502c067159ef95731e640de9c12a6a695406d5e7226a8f051cc5280003b139be80680f2940ccde99031f158ab8a6058f7ed7e576736486d0323bc91436af322cc00771c0, 0x3c40000a157b5f95f7386d79e1b400014df4914e0aeea09b9c263cf3bc001449536003bab31c10016bf2bb391396486d032b616505414aa1b894e5d32392e69d018931b07ed8a35df40ee604d8066c007744a2a6a26b3033, 0x1bbe81dc323bc1b579d443c44581980055c55c8b1d753c02c8b00055c55c1da451021fd131166003b8e01b141a3a0254c98d85691812d26b17c8b0000769143fa9a551c16a88e644c0000a07f10312a449570da75d4f00b, 0x14c0cac90da15052a86d32393894e5b9a4d2e806a18931a0cc7a8eb0660000a033b5f95d9cdb0139652c90321b42a0a550dc4a72e991c9734e831316232485dc3ef471e950c4ccd784078c6c1fb628d73c6d614c9a46a00f, 0x1a943699626c4a724e5b9acf0e8134ed62c40cef1092d2291c5c136e02f0075bcf31ae3a7506e0d99321d64e0660000a5afcaece6d8c0514228815e4ab722062032c31a0007a8eb1d600279092124002d7e576736c04e594, 0x8553cde205f4dc97957d007801404c2f314872ea25e52e4630000271dc0c8b90b2a7054c285445e6528005afcaece6d818cb25650e59910ba27000014b5f95d9cdb0b6307e028320762706d0a6df4036c95946b4d645414a, 0x4e3b819a162cc8f4df5afcaece41903b6b263351d10a594a8e0d00a715ceba3b12e45cd5e8a81b435a868c87be32000494190320006827849135b8c8a6f6c038d4619000019a16a06599f5bc547a6fad7e576736c60f832, 0x2e5bfb5f53848a140fdd044bc8fd79c87d846f0f897d1b65280021e1b71ff8949892dbfc6d800ddc7b9360db292bc78d1d447e36c001eeddc9b78d922e3a36cfe43f8be5646d8000666fad7e576736c0a50a6b2832064000, 0x2e6000a9aa6a92824a5000b5f95d9cdb019052aca1731900006403342c5991e9beb5f95d9c832076368536fa01b64a86b59e022a0c79908ba63283a32461a8d8a3178f34b179d712e60000a03337d6bf2bb39b6307c1903b, 0x6736c0b9d943185cc0001406685a8196647a6fad7e576720c81d8dadf564a86e0615072def8773310d351d2c9b055d79ca1a6e0a4c6000028320199beb5e0c81d9492e5afb728dd48aa24a56c2379bff8ba6ddde61e4c6f0, 0x4e1c4a4972dca3762714a5123200002706685a819667d6f151e9beb5f95d9cdb0b6307c1903b1b564aca50dc0c2a0e5bdf0ba1dccc4345d5aa64f6a3d381c76c6d9a58e9ce0e77a8db597987100125038871000322d7e57, 0x6736c03893db28630388001901c4199beb5e0c81d9492e5afb728dd072a24a56c23784f47813d0000c81d8276003b838efedca5cd33264dffb2e47871000526096c21bbb97849535133aea12092e6000199be0640ec64173, 0xd59a54388000280cd0b1beb5f95d9cdb00640ec64071072368536fa01b64aca50d4922a29c44e31e640bb85048b225798390001c46403337d6bf2bb39b6307c19172dfc33133039a70140fd87e4bc8fe43839000322d7e57, 0x3360e50d9562831303a8002b65fa268390000cad7e576736c6d803337c8591ebc57d659a8189c0723707a8ca0381394a90d0fc45c3aa5e0a4a24a99df0be8262a52b0e30a83020d2b7a8f4e0d6956426a6242480ea019800, 0xb236145433994195db85b68608c98b83d19073896828676f82bce1179f68c456066a0b349bbefc2c386819db1140017a03d56a8b064000b1b6099f0a8000e66f40a81380001384e0fc0000a0331b83d4656bd03813823117, 0xb1a386faefbbab761aeb2d8600a1e7ee7410ea7276511140000a35a1ad6358b83d19073abce10c22d2da82cdc2785a57d7c3b0bdc2e8e1000d6b204a0b6ccb997dfa19184308b4b6a184f0b3351ac0000a0a61b4d6af2b59, 0x50198461220ec3ac4a2a69c144a7211441c69058482970450000280cc230910761d6252894e454d3800b4e82986d0324431b0f89021a016247300282870450d4a095012488a000050530da08d1584e35abcad64450d6, 0x6d4cdec814a0000537f15b3de9102310d0940601ea7946074644a6c4da5c49b98ba826949313d001362731a526e0000a15b9143108201807a7465790d0000515a84133fb2937eec4b69c46b54399683470800596bca900d6, 0xd0940cf017300005144dafe301182703b2791588b81c4fb1600ba443de505fb1c45990df7f0da27aad708ab7294caecd9c62e200308e101b452b0b373698daf09d916d8d359ad8d29400308e101b4d41ba36eb1f7a309b59, 0x65766ce318d000052780181b4a278c04609c0ecb40503569f66c4c291291d196ee2e6630000141b584491c3f8be7f5d5b882e7858c63506e89e1cce133c3434ef8b42e6000112e831800308e1014c369b9b4cc277a173ddb, 0x6e6d31b5e13bd1699a6ddb66a476c1191001ab08e91d001847080a61b4d41ba399bd184e86b596d447ec858366e64400014c22aded7cf00300f4530da08c1381d95b3a3227771ee26e91cb9917039168a098d598528b9800, 0x56f6bcb8cf00300f42c8da24635053289e30118271530765ccc8c30050f6deb1c332b666d1a5734040aa120d99250649a6c4cf4442c8001b5844918a6294caecd92517efe0ca800b13847080a61b445d0d94132a528c8e16, 0x3185a12c1912b724c889e6a4062cd2d7c3220000a04e412390a9a895e80f42d258e3011a2d4c90386dcc88004e45cc72209898630000144828da4757c3a262e579730005c678018b5e1381e98c0b49a92c0590b20000a611, 0x8c5c67801809c54d44af407a168f71374d49b38c0593185a0c897341a3a0ca902222c521bd7c21a62c2c80002811b8c2f407a1693626a3185a12c520992694a0d7c92662c869950000502715351211b8c2f407a1693626a, 0xa923910481b02e00185eb789806c00014012a278c046076387088181133c02cc56cae45c0e27d56f1600b81b2824f50d817000050b8cf01b4352d7a8909c54c0c2f407a1693626a4b0166561ce3a26ae498590000501ddaf, 0xfc9d00da370360000a03308c2441d875894a253966e4e854c6d0a64e002c4515b3420e4c24cfa84904f79021dc05c7083dcde694e8e110614155d57959a95d2c4af29501cdc6e70360000a04601254d44f1802ea5522272, 0x53c02cb98005e4aa20b9710001d5228330774882c8f14e8368868a611455d2ea612fd21c7415d7f00c0d611627a00233d441a84340003355c244450000661d41da45a4497530d373a4164000140ea0cc1d84612312944a72, 0x90c39130c931d08347730014c368e20f12e68554d226c21844182cc2940d15398d7f6f96a8cd40ce170fecfc316000530da4ba71078d0f90e390adcc92ac5c7086110300c0b987f34aa69662a7aa2b36a6d074925c4001d7, 0xb23c53a13d2e22986d10d49255c409730fe6950a916a0f39b0861159a27148caf6b4d40a45e58a0d2f099b62762d0e69df102000773000769152e95738897d3097141b324c58125e4861544cb2e2000ab83b48a9752f956, 0x4ba9841925f3889d06d0a621a9249e97110204b6f2f2430e18622a8522459068e88d839081135a11326332cf5a26849dbec7d2ce5ceb97102000fab79a533cc9d800a1f21cb49a1a16458000140640cc3a81b0769169108a, 0x6b4d809b5e52988bd69529d6b0aa7d3a71140009d8da1a91584e35a6c17953c14c39afacc90ab42e228000751a47c5108810019bb7d62d11e16400033cdc06c2c8f1103beb1688f0360001981b0b23c4451570ea0ed22d22, 0xcf0e80ef96226da1b489a921a001c40da6b5794479cd3bf9dc5a23d7d659855877869aa74e6d8db2e9c86800168facb12731066985580078b4a759532bb70ab5ac56bc53e91722f74e23c000a61b43504545671027100bab, 0x316001df1cb6552f5d237b07862c1e00027a40888c6c91c49ce2d60abac94c5800a07898cc13b734e80b16783bf4c9e6136353a44a4000a814212493d000340f7c4c22c0006d38821ae66f409c8ad43699626c4a724e5b9a, 0xa06e6a99626cf0e80b11af7813a89283cd19aaee502b9a0f3f7383c0006609e91191c714e5d03a644edcd3a0c4c588c967835ef00c038f29085d2a10277d5741e3b07848ecc581e0f71b9e88450780024a04508a002791f2, 0x22c4f47711191c56c1e35abcad64479cd3bf9df3c0b44d02ad39beb2cc698a61629d12803dcbd052ed693bcf150116c883c001281ad0af737031476e7b121ec0001414c2288b13d2051b22610d2766606d399bd0270e5c56, 0x25a8c22e8330000cc0d83c0b26f8488205e655c0d80007806d1f8750660ec2cabd4e88dc291f7a44205449533088708b15b2832382c80002806d1f8750660c81d8501e216579abd4e87de910da14cab94495310222886998, 0x3ef510198000641a00d8102e45240a83b9866e8770731649303a8000641a00d9430205c8a4815076914a98b22043b98a4699cc330f75240b2000df2161e34e01e0000641a00d8102e45240a83b0b66e809a162a71a553117, 0x2920541d83c37d4e0280f1b5f95d9cd2c83f6c7519fb4bd3ccac1e72a7330198000641a00d8102e45240a83b286166618751dcaf4eb8b2a9aa681e0000641a00d8102e45240a83b0663746603c1d650c2cae49981d40b2bd, 0xb62ce419800020a780401bdf45a10d0320000ec19068036054081492e40cc6e85b3756bc09953caea999ca3083f6c42cc6922e4b62e81b000824df03c0a5300ab8590006f8281fb3889781e0000665991e8320d006c08172, 0xb5e08f2ba44de09903a8dc1eb2254aeefa34ac83d8505029ea081460340a1aa5c568971075e066c97743a8004608e22987b0008c0f7dafcaece6d8c1f0369101dc568ba55f779c41dc5ee8f0750016bc19d9467016c005b2, 0x1020000a010026058bb8751ba330912ec1d7c0454c3fdfe1d4000140265ded7e576736c2d4da802c042319790766e95326d48a82518075931bfc40c5685e55c3a8000280ec6e0f59cdb298a6cba802040001448a2f51801b, 0x92caf53626a1d92308b00057a824eb96998e244488001dcc5165d7c1220000a01b4880ec6e8cc1d620448c88920af4ab850a8030c770810003306e81b4882c91e0ee0a1468488000369101da454c330c771d216531c281f0, 0x2ee352d859401e2988b1a74d371d5c07c57a75e5607c0016bf2bb39b6307c3a881b2436a86d32c4d4a7596b5bc4908688a6b61651ac8d4036a0c1183ba81564810ee2221f26c3d10a01f0004220f81f0000142dfc0475c88, 0x1dd30c3e2450f80000a03b0ea2046d0d401a03c48d401dd30ed7e5767364a86e25a64d6ad859414c06ed8a8383e08d2207c396725cd6787409a4d785fdacf020851a9d48d41587c000052d7e576721d440d921b54369900d, 0xea06ed78234880ec4881201a8e08b4102900a08b93585f1877f2809269c44880086650f7f1480010de498d2286000ab8509b0458002a64126e944a450768c2730fe46d1451fa9e18c244000750762046d00d01e35048d40, 0x9cc06d224107f60a058a75172f90803a29d20a8588006ee2e45c8001ea37122a8903886c8215b122001181370f80000a03b0ea1f0dd2a648aa25048911eac0077540a848ff7280d2ee9b4c7c890ea0000a07c54c504f79ba, 0xee2b0f59cc9146e19f9b03a42e27e5a2660519c21629e0823de53fb9c7bd89200a313ba6e185bd1e62280b80001120e1620000a64d07739858ee70c762504275172401d102a823054518a3000f89f20a31720000a03b, 0x3844721b99395f799590538a2f894fb65c0d638c58000280495aefbbea370fbca4172c618cbab3846108e4373272bef30538a2f894fb65c0d0e05c800b12560a360630800069d252b000051d0a4a42e4002b55e49fea18a3, 0x8ac3d6730123749146e2b533f361795060369ff7ddf594845e199798c604121eff28495c9e0eb0b82e58a98b1469494fc8e1ee401d5984384a3137277c4c4cc8fa42bf56e2f1362a53874e385c0000537ddf51b8c65d5984]
private def sub_c_0_6 : List Nat := [0x18985a15c3bfa470d1a3266003566fbc47ac75813fcf8e553c625c4ce3338bb7d0af07526a5111acd2116374eea0fb6b9354f38cf5fa546b7aa0888000c618cbab2100006e1049964705c984172003561081720001d9f7, 0x5009010dff18cbcefbbea370a823395e81559543b124204413c27f89b1291fb8e570b14eac3471dbae1d2780011ebeb2cd40caf3c4c3b278b01a474a4fc00179756e20cc13347afacb3503d46578c0cfec3ae959413c, 0x75058089000a6589b128b42b8790b11dfc34648afba722400231df5466e88bcefb2106884413fa6589b128b42b8588efe1a32457dd38e90000ee2b0eb8c65e4096fbbeb0cc7a81b4882e51993c86f24c74912a87490840b9, 0x5188c5ef3e674444a9962523f71ec557e11d4a7401895702380023d2cc475e2588048448000142f294a49812021bfe31df546654257a05565625463a21d34288908862c4f07480031b6389e000744449f5966a0657b4461d, 0x444a0cc711c0003aca40369101d9ba54c915049ef282710fbc561b83d48bcd88661f2fa8125e49fd1c2b533e244bcc6302090c2e1421d62e52928a07524c7488edce519593dec0d5f08e1585de170000dc4896249e11c, 0xc34d89a161d4216e5ac59730db9c4902557a3164f0670d4f24350009281a83500007730e280ee47131c9e0000283ac0d83b4f3c0474c4f98c9158a0a51643a4002303dc81a63d076283a4000e42055005c8001ba3506d091, 0x500901b14bbfd3fefbbea9101da579b04715a8a321149125d412100000a012df67124311c4de614a84982380000a45a898470929688b10bca491c0011522aa3818a001218108c65e77ddf5036ce4ed5f732cda5b1dfa, 0x86e56cd097e8a83151c105996470000140ea06c0927fdf77d42e4a44885e631810486374662bf2443ae1813c48a0a1450a57f3bfc590ee222b2c354f0b128215eac37c24951d0c54665421fde6210b30fbc864de6164c108, 0xd0c18c0023d7d65989926ed4690947416210000e13c5a53acb136b54857886a00011c1703aca40369100927f2102046d0d41724700e1071a43a0ea13c27e56e4389d56b42e4799c13a0014481b4fe910ddc173de3589f800, 0x1dc06c0927f596470838e802f50d79ab5102002a04c74121a8000140b82445c88e0eb2900da44076330408eb1d37d77d81213a90d3f9225990c09e245050295fc8b20d43bac4d1a9ccc5431be0200eac6a108c4c2d1211af, 0x94850cad97e82f32c742384311684e8005353469fa06102000488e457f4206d0a634f795cca68bb7a451e9664dda8c318750013ea7986300006c1d8759481704709117218c0806a1dd30c40a7962939a9fa060b800144a45, 0x334b714e998110f80371a74dce66ed88100036afa88840ee88749622a842313131cee59831024110000ef85f0c0420003eb0cd76ee3cf91d20029fc75bcc2e40005c024aa0a99ba07730d261560369108292226a04006b00, 0xa3cc1028430046be5920880000502e1533742441dcc31dc3d52615603691040df5df60495409d8a1bb0aca0b4702e525a7a5360c6d7c60b1966652218599370722bf5e5422430da02142533ab260041af365aa15626d1c3f, 0xb944e8cc678a5a60455bc034cfacb14fe2762041d85c2a730c770f5374930ab01b48822066073a3c824284f85fcaad1e32b04b04036430486bb4bb8fe88022000014cf00ec2e1539863b87aa4c036910535e56b29a03ccd3, 0xa0159e882304b181043e10ac0000a05c49854cdd03b9863b83a8911ea5580da449e772831eb5d23ac89d678168661de52d2cd3f855981a2e222869a72530e28451e9a6158283047a30c01188800005031eb5d642d0b34f3, 0x9863b83a8811223d4ab088d194a74e3be2cc213506251686bc843c00ad76c5c8cc34ee642b000029a18770f54985580da44a11479048509f2ab195b3904aa160841f0d8696186fb5da2e4000140369101d8da1981ce8f438, 0x2a6930ab03b02029ac900d88ec032750d53450e1d532169344adaef1a8345184df1720001d9539863b8dd24c03691028403a3c33006a9a461344440000ac1d42b000184e89370d4c4c2d0d7a42d0c1d40005c49854cdd03b, 0xdf60484e900536aa23a89d0001584083b0b854e618ee1ea6e92601b4896bf2b8881723328f2fe5de8f2fa8162ee3f861088000050661225d82a61feff1840000a5af80a06d220238201bb2564cdb80cd9c5b4caece4770f5, 0xd00460440000b854cdd677cf0220408cc1b4299345e5a1b4c85a5295ab4b4408000ac2041d85c2a730c7724c0369128f09d34b95efaaef102002d7ca40ac2042e1533742441dcc31dc3d5261560369128451e1c8695665f5, 0x1b54c68451e57e15c283d104619e302087c215c004220ae15c0052e19c3380052e2563a400532b8ef0048a4c2ac91043508a3c391048509f20dde88260cf60ec4b2b67e2e4000cc10ce64430003306a7753c07986005b966, 0xc80004348000281581d85c2a730c771ba49806d220da9a43303751e0a1040118260ce1a720001172002110690d20000a532b8ef01d9e25122930ab01b4880ecef9e4210600c193642ee3dc408870ec7dd203f17376c748ce, 0x53596b5a530a8a9a4c2ac06d220500d3041fd87006f53e5babd1d20000a254d6b0a8771534985580da44a114795e8e40a01a6083fb0e00d01bd4f59977dac87919cc9067000708a10670008441c03800004609833869, 0xa53ac93c0d4d6ae2359b937502e6ed8ce19804053399bd0c01ac9cb1d3480f8a672560dc11daf9c45541b800029acb5ad2985454d26156036912083fb0e00dea7cb757a0dc001530360ecb447901a03d18238534aa26a12b, 0x9a4ce686d8d06a0002b23d2ccf103ba53a54ec5e285c2a66e84881b046092d7ca413a33066940b0563652ee7b12d299e643b477ec5cabbb4a274003845522e4000560b854cdd09107730c770f549806d22532c4b71de0057, 0xb854e619ba1ea3b82b08106a0dc1a80006e8f4b33c4d380dc00532b8e15de0529b940dc000560b854cdd03b986930ab01b06ef15f59df0be422959094842741a9682d60cc1a8000288f4b33c40369101dc107f61b81ad89, 0x4dbbbcc3c98de00940001402a09c2a01b4880eefaefb3791837e028b13040128670ea094000140760d40a8279869148b054d85be80da441988801bdf5df66f2306fc0516260806704a1d42b000198244bbf011840dc0003b, 0xac0000a6fa3f3b18a481504fb080d83b4fe2957aa4506a0000a01b4880ec1a815df5b08138549864592287e47e15a2b42fdfc095330f090e044fb8250000501aefad840ec0a82722c1502b42fdff30d2281b48888012977, 0xa9a15c001ff0adc042e05c000050a488b3fe06c1d87f89fc453cadb534afd7248b02c75d14a51248b1a2a05c000050ff9490ac06d222452a6226482bd0a15028d0ee0ae0000a03bdf4524ffec63f20d40890118fc0522f11, 0xfc000a61cd7d677c5a07e0000942b1493fe15d5e99d0fc15c000143fe5242b01b4895007711136097e4851a0a01f80001404a15c2e01244fbeefa9ff2921580da440774ee440ee4bf478286ce85e48a2827fb5f95d3d2b2, 0x7f025092ee74182e40054dbccb6959475b367516e8c2000444a0d20992bc906d431720000680f37e27400014036910ced401dc4464625f921468280810003684e35abca1f83f0000fcf1694eb21a94ca156b50c7789d3a2f, 0x786e3ddf5c6d64078d33ce1020000a0570200942b01b4880ec40abd9109152fa61a767498005085f2157f49113a2e40c07f3ae696838180000515e89d3ee824720101b406d2203b2d26fd3fdf5df62e4bf0c24f4a7e30257, 0x6b4205e2966dac6d4b50c293da71d420345af0b71018000052819667d6f1679cfe78818881d1775f3645c81e87c28a39b8e055450610002cae5b3be783ecf059510e6f59ff3e37dd36ecc5c800a6589b12a2da2f786c5d70, 0xfc2986d20112381a17bd42d16bc19e5780aa0d9c339b69652c93595a8d6840bc52cdb58da96a18527b4e3a84068b5e16e20ae0000a02503615c6d0a60fc06100891c0d0bdea168b5e0cf2bc05506ce19cdb4b29649acad4, 0x2d40ccda80d49b6bd418a6bd0d640803b8e63a4988ee601500959564987c50695b91c3a40001449a466b4c3c5344b4f9d59a80c98988000280ed5e8e995cc187480002875c3ecac5b63a4003c7782e934421474a33800014, 0x87c28a39b8e055450610000365a2d7e57672f17630da6b564cb550d0fc03526833506140ab96647a29af42690ac0ee4f69cd47a006f5f37627af713b57943380f0e948a54c14cda1dd5015e9d73154fc74800036f14b4593, 0xb73928d732c6631025a702262001e2a78a644ac0001404a063630a61b4d6af42696b206c2b87e0768f5e2966a07436179572d16bc19d93caf01411a83dac6d4b53db1d33ce7f3c4184f028b8757788ae9990bd6aeb66c81e, 0x5e70c15d32cdf76fae2e6f56cacb372c19695ff8913a00005095cad08ee0a1858980ae3b2643ac9c4e80001425629af43591b406c1d9572d05b2d783301b64ed9c05046f6c98cad71c11dc143ac9993898800029014510a1, 0xca41e800014ca3bed3c83da7e3fb8907a7aa1e80001404a0636307e03615c6d35a1854caf462645b78453269a5b0aab838fc4b45ee33a5456ebee3ab876a079d98d772c4c495bc06b20402b13a1440ac50d4fb73612c4847, 0x7521e83d00002806c12818d8c15c3f0a61b49101db5abd09a461532c4d89516a2ba2f7861552dae0e3ee33af76ae96e381e766f015c6b51aee589893a82008c13069b5f182bad83b1fb9ec4a0867f939d487a1840003d650, 0xb1ace15cda7ae82f09c8f20cefb430000b59661ac13a0000500c025d8c298615e54d0e640d8570fc0406d0564880ecb415585f04047ddb04677d1ebeb2cd18295a2e21017dd58773310ab54824a2d60ac6ee7b128219e64e, 0x74e84cb2bcdd30e7841980724be0301391b210df683e0003e86fd740c00019cd82b1acf6ce345b1fa6b4f6770bcb2430584b58d602f000d379f34169ad3cbac423b107c3b711e7fceee00c1b92ce2efb51ea80c1a102f339, 0xa564202f8710ee6621536dd520fa3002808e27aa8018000661b6e5767360a52829141b86a85fb07d90c1f0006736374de7ccff9c6c133db1f671a293a67169c5e69a5acbaf4f08477da8f542127620f876e23d39a087d05e, 0x866e3e3e3c222207ab7d4086c8e57327b5781142f05e00138e1205e0014ca7988447a59abd0290860000a51a9201401f0000280942b01b076063630da0202983f057184e66f2b594d016cb41550f50bc47ddb3be8f5f5966, 0xbd0d680d8ca0fc295340562d0040aa9174ae371220f552b4eca98430bd0a83c8717a176de2beb0be10c0042a051b9ec482a142e6ec53c004c1c40035a93d4a673b87352ecde01ec306faf43626c4b76ef0a17571bd25e963, 0x283b9dc4c5ab1256dfc3530bfa3294ce770e27cbf9a9b04fa41208d13659ac2d915702651cb710e210c004e385c1c40005fd64e575a9ecbc417c0042a0bc17d0bde2404e902f80078afac2f85e000050128183f236853359, 0x50ed5d2d3b40621000529d1939c38d32108facb36a37634ac849eb0f400273d2970e6a5e02b8306178388000280942b0183f23680d9680fc040aa9174ae3285281c14c371220f552ad65345e86b410c48e066c10cde8156, 0x780f0d0053baf60ac218009e70a96a8b447afacb350d9fcf1219d170ea55888941b9418f5aba4adc5966c88d03cf761a84411e0021108d11a001bb8ba11a0006e49ed194a45687a16859a86ea37a14ab73bb1b127ac896e2, 0xc47888b109b0013ce1a6b5a67789d9bc03d80adc7099000ad53fd511080000a0250307e46d0560365a03f0102aa328528a61b89107aa9522e95c21de56b57a1348848553ce9688f0bd89b12b93a2f5c1c7dc6778ed6e381e, 0xb7cf42faa7a5622104cc9ed18db5e14cd77c21c14d820740001108710e000940cc1b4d6af25e84d226f38bb7cff9f1c0887738ecde0554654f1de0a56d0adf93c18010e001c668acf8ec5df68377e335e5e25c4f9ef4f8ed, 0x168facb350dd4694e951e77a01dc2816a15658af9cbd9b54748f0430000500c0253f20400e07e14c368650dc0369107aa950ac45cb40a52aa10f2b823060ce53fab529c4736519f28266532c5a2b6f4a2483a13429c64275, 0x76205e2d0d9fcf10b551777842dd89eb9b44772564cc9d0e9593300b421c4c80075c21c43800ccf87b32a4a19f1e8438003f23685305b6b379456d29d19278650dc0369107aa95b5f95c19b38b69b859c8230fc0ed3487a, 0x14c16d34d2d1b4d66f2b5a1b8a56d7e57066ce2da6e1507014068992cce3f1362572620500517a77719de5c77815ec1589a0007e453269a5a2651eb93ae0264000502ae7e453269a5a369acde56b4ce4650dc0369107aa95, 0x756bc1980f0b795c11a83670d66da5e5dc29a421d2d1345384d89ea1af4219e06222276a003a000e4eb809e0014b5ad16671f895c9d17b8cef1dadc703cf01e1ad4a775ec1589b0000940c03a0369107a8ca3f21f81f043, 0x1ea328129f90fc0f8530101b43714a85622f40c2f268bcad684d657b5e5a0aa88f4ae23c000143f37a2150ca1b806d220f552bb9e08168b5e0cc06d9380a2644d0000369100c0f5194094fc87e07c298080da1b8a542b117, 0x24047edcd84b13b9e081680a05b0d75afa3b2b19628d5657140080002989679c2a14c36a96e787409a48421735f7a02dba315e5a202023dce110136400020040008fc4a27a96e78740420d798074623c0042a07406d22018, 0xbc22d0d791fd41334b13930e2f398d1924d2115ccb8f78776c0f43604c0000a03a0369100c0f5194094fc87e07c2986e2958553cc4796671f89400b93a2f719d2a54778ed6e381e7667655c1ec1ae4aef43965a6d669dcad, 0x1947e54a8da0202983f03e0740064f68ca5210cb415582008f73d8904da7012075d00ec43891db04d68f5de8dc53693485d7841e822e774e600c010ce5f600400529a65bd1c3871001b9ec4d29d182986d16677d4cb13625, 0x7a80e80001437c06d2203b52a0eb631167f208ed7a860c81080a8640000501281b076368080a6df4bccb41160b61f9acd10bcaf528683a0003c6965afcae0980001b4883707a8ca52a094000140369101d8250ac0606e0f5, 0x2a731d049efa020e8000140403b8df01b488c003d1e31a47c5ffd0157a824b6f188f223c003001dc06d22520a047bd1fa0d2db37cab87a00006d220ae020984e9064000050009be04a0ec3224515d30c6d03a0fd4ec48e06, 0x9227eb904900005000e9c0ea098df0250369101d83aa002444d51a48b30cff8da0fd819ea03a000004df01b489400100eea3c97d261ef11f31c081ff13400000e9c0ea0981007137c0940da440760e87706411e04363482, 0x766e1cbfa68353a5c5d00093cd65018ba785b885d000c3d9a1169eabca2e8000140740074e07504c0834068c37c0940da440774028d2454bf30e8f1ff2221fa48968b5e0cc06e57670c519cdb4ad212783849000efb4e681, 0xea0981007137c0940da4407612457295704af6c48526725a08b6c61756487484900012400e9c0ea098101be0369101da4515c97e618104c22ea9dabd47f43c5700014c36838bebd394a74649e402ea05d5e86b47b1b05e5, 0xa4368082bd908291309d2ae330c48e064060e83f56b6b4f5050472018000ffde8bc88b5acde5074000009be04a06d2203bd381d4130200741243709ab121919c88f8c60424100c0500a4b4197b056a1aa80c0000e800e9c, 0x20368064f3854004df0250369101d96642c3c4b42f31495c661891c0c1f8463d4092d684dde84d217c000a69e6e66f2a680be124000140026f81281b4880ee4f68ca52030b33bea6589af08b435e85a66bce1e25a010286, 0x330078b143e9b426d22a95096b29c585f0010882584b000052b4c73e0ed284d80002829af43590bfbe8080da0190a8009be04a06d2203b5e6292b8cc31238190087e118f5134d2d13c18ae50638e75a8510710000537d0a6, 0xb9418e61c73ad58183f0a27a817c0001414c369ad5e86b217c064f3854004df0250369101d8712ae5a08b5af42c0cc06d930fd95c11a3d78afae81cfe78817a86b3849a6d4b5339a2e1d73c3c00c6ef2f3eb574842dc44d9, 0xd4000df01b4880ec102ad22db18ffd000e20000600137c06d2203b02029b7d05fbcad642d8f12d0bcc525719861f82488c0be0000a6fa14c0406d00c854004df0250369101db5abd0d642f8501e209979a160ea2929dd0d, 0x8182bc35603c09b0808b722700dcf98370000500085f0e23c6d7c0503608c282440766fb674c348afe452382db995d0b00c9e60cd9c5b43cece5e2beb2cc0983adca780260b140cc0d60ac6a8857abcc3508e02605984c86, 0x671729228a4b68fe5c1028c99b701bd0d6b517b2743a2209f19812a06e0000a0010be1c478a1678afac19dafcae5999c5b40193cc13075b94f004c16280a06c118504880ecdf6ce986915fc8a4705b70f3b3904b60ac6a88, 0x4880ec523f97040a037e4c8bce3b2743a1360027906f0de0001528e8121a8000370026f80da441e25a01009a0a41915eef80c80000a8270be0000a00c0026f81281b4880ec2f8710a03c4136ceb5e8581987598795e02823, 0x47a599e20750c7ad61a1982c56bf2bcf3066ce2da1e767206c11c050761ab6e35a13626c0000c9e60050b23d2ccf103adca7816bc19b38b68f140d82380b95c1b9bea1a26c280202a6a98772093de39c4d8000289141281b, 0xdecf4575df151646cf35439049ca20340013d2050ae0000dc06001b5e85819e5747a599e2338b6826cdd250a1a0d8d389b0000dc7707503608c00a441340f0284c72ac931fdc3806c0d80038306c0d80000142cf15f580c, 0x21910b166a073fa8ba3d7890a82f67877842ed7e579e60cd9c5b43cece44dbc57d61d431eb5868660b14de0a006c11c0cb1b60ac95ca7800dcdf0254880ec1e0ee98e559261537f7218dd482068af47209106d21457d4e, 0x18140f488f018000325afcaece41b5920028586d50d6b40dc2f8340fc03279a3d2ccf103adca7806f81281b488bcc5203c8e78183789a0180000a3d41340000a49f0780001b85f068004df01b489b1b6709a0a00d80000c, 0x269372b9823d21400a8ee4880ecdf216220f141a1b45b65478d83611289f7811357b3228097c4d41925d3820a6f801b00002926832000028bc41b0000290f01a00006c0300800c000192d7e576720dac900142c36a86837, 0xd9d95c8871b0680d80001485e2b8000f50180407c4632f21a00d83b2ae5a0f4daf06795e02823670ce6d4da806d159ed889e2992b6e09b6aad52c158568c0d80001487a26c0001b2d16bc19b38b680400601660e3e0340f5, 0x203e00a868036910098161782b86e0ca22e7e45d8c28669b53219919a2f00001493033400014920308005afcae04c060101f01a00da4437c097671822200d38d8bc000030080f802a1a00da441ea0d85728637d6bc09982, 0xd03706502522e7e45d9468b09b4678d9461c09592648a237d3d2b70357b83a2b63304ac55ed61ce0000a6ca1be0000a4961b20000a48919e000060101f0054340bc50c2b86e0ca22e7e4233f61780000a04608c0001b00c, 0x760407c0361785a2d781302d95c739be04a609269101d20d1228bb12c0d800014e223a40001001806c5e16802cc1c0995706c3e03403b1ce9362b08b44f3b0738000362f0b45af066ce2da65702c04cab8360180407c015, 0x233408b78db0000d80611b0369114aa3f1e14086d9f12fa36c000141b636c0002506c0303401b4880ef6734e48a29080af31ce000df0250183e01b01b4880ec2f896d9cbce270a41780000d8502d07a4478960000303401b, 0xa04444f18d23e299938bff6446c2872db2a3c6cd698f221704782c870556e0404d59a7f4794d52067834e1f60c2134000147ac3c800014a283c000502aec7c504cdf1da000060f80d00952683623606d2203b1b691530882, 0xd06f812a4d06c46c0da4407639c2816809a91530882233408b784d0006f8738500365a06ddafcae0cd9c5b4c22cdb0b61066584c89a8042cf14b52830bd40cb33eb0470141015704a0d80611b1f01a12203b52aaf51f8ed, 0x840307c0360d006c1d8f50be3b8571572d07a62b089d8c7fd14abd58c2f8268000183e01b0680366f8128bc09b7d77d8120856bc19a16caecb141a3d2cd40c885f7068da6fd1d50ee66354c34385b634e3a7084000060f8, 0x58c38c9ab891b6000096fbbea1081b00c2363e03401b4880ec128ae2ae140b4456b5e047631ff44e08d3d0615eb1c5545e6a9aaf51fc9558d4089ab891780001b00c0d006d2224551254d4aabd47f50963502204e2430800, 0x1f01a00d83b15c55cb4456b5e045c86c63fe89d14e574f4ac86da4551254c1408909532d5ea3f500b1aa10e7204751c48db000052210e700006c060681f010857168b5e08c1d9578ac89cffec606cbd76f54d550af51fc95, 0x3de5051c1482aef70859121809906f8e6226834adc8e18000011812df6411ef2808ccd8853d9e88ad7089800d97b9420b98224000f8a662fa128600fad9642c000149143e800014180300000bc01804983efbbea1081b11b, 0xab6c29428750c20000601260fbeefa8421f00d83401b17836c6e0ca3f2150b25afcae9e9590c0a9bb1f658540017d77d80c0d01081b0f81b67e42a1640676bd965f76d37e99c01b04645c0e0ca1b80488da4451254e29209, 0x15c934abc560c29143f8e9233c0b8506100006c060681f01086e0ae2d16bf2b8336716d20283b2ae08dedb821e0cc36e0368ac8a4ffec60a01342a24d236405912bd58cb6ce711917c6c030b09565b8708611500cd95bd41, 0x31f95e02823506ce228917b68a693d2518a5b851b01a4827bca41577b81d077c2dc9592f268760eaeac318d4d19bd929e9c7861080004d0a80307c06807632922a4d69c1fc74919e05c285e00009a1502100c1f01a01d8dc, 0x4a22f6291043de504f895b91c1840004206006c11c05df40d92266e2d09e73784dc678d71be4a050e0aa6a9507a150000147f2134000360181a00da440763e08d84209a150308bc1124054aa6d2c816ad78333aea7903702, 0x85be8060680769b430a4d89c63ca9d051784b6290bd15d158ab86100010b7d2303deaf41b01b4880ecdf10f5e603c28238a033b1658bd0000d22e95117800136842df40d86e02503845c2d1d753c0f50370201f1456da9a, 0x1b5795ad01bcaea1411c0514c0ededb82c959332743a6609f1c755640c8126b32c2c56e6948a21b60000a488180003816ee916b6eab1ad663acaab8be000050528a5000369238a61d4e66f2ddb4d08f4b305ed470a85e800, 0x76e0b2564cc9d0e99827c71d559032b2408ad1965b9145a334e0812cc2f80004214c368060680369103089148e1d45e8c214a55ed78330b795d41b386b36d2f2a856b543699626c4a8585f0c01b6184000db1b836c00042, 0x37c0d126bdb5b6464150f0660acaab02a00006f2ba8508436af2b5adf40d8060681b8134df1155e6f16868345b66b49504d0003700d8234880ec5f04d7b655c2680006c8fc6e01b50795d42c0508436af2b5abd029806068, 0x780134b50b80000525684d00006c118421b5795ad5e80c2298060684881354a8c037c3a93482a7a01d03b5102f4ef18902a0006f80da83caea15e002380a10af400c0d00ecab96805410c318b8133ad748966d642d015000, 0x2d4e4f5904da2ee588f8b8c946b9960beb8aac8158000292b05f000b731ec908b80001086d00c0eac459cb5a14c1a00d8b8c959332743a660e3959556a9a5a815d29056000281570360ec5c68c13eec66d1eb170001cd8a1, 0x4a2628630342de8d903043736265e016678e5a85b84d85a47f2502b000030210dabcad682a5930660a83a87603608c34247488a54df3d02ae29af40c04d2a0f2bb39b610143083b056f6c21d8b736265c5bb3780599c78d7, 0x689344d2db2a3311c10281e08119838e6596e45149ed194a5c3bbe7624602692a0540026deac77013400042bca3680635a0a964c1982a0eac443b247036a0c11c05caf7a030efa06c1a12203b52a300df3d0056b6d4d27a, 0xa84150000a60b6d66d78081ea328152491d63003402b0001086d5e56b5be81b00c0d006d226570a964c15532dc2f168682552abcc1a16a5b66b49502a0001086d5e56b4152c983380b95c060680760a83aa470ecc44158dc, 0x750e954c3100180ac0000803691053068138005ee24950346800800e048180403b89f1756d87e0681500070240c0414f008df475c1d80f0561fe27adb5349442a6de145bc0718cd4c20ac0001487e28800008df404077300, 0x52578b80000ac0401b4880ef7d01018c1683ea6c4d44984e00001006c530da0656bc1985b05795c11a83670d6448e06b697942a35a5a83d46502537db8400bd02ae5190088178a59a8185e2d440de04d910a80cc08ab, 0x66ce2da2830470172b80f0a055f030910569101defa021b784e0ca4c297c3f9262321f4ad0b84f5bac732cd50035ef75be4f8441c764a0eaf9dee34a143a0040d7d1b635c003ae1b636c004dbd597d06d8005009e8728d7, 0x4c27712f80f1e8738e8c931ae0000a4840c40006d6061220200d8a602055cb45af06616f2b823506ce1acdb4bcad696a0d71ea259ee0574022054b966530ea03103a407b89e103a000368530080365a02db59bcab51ad5af, 0x42a5c62e97e2ba700983f80603a80001001033d3081b489be8535af06603d9c2263816d0bd9c4992834adc871d40000800860006d226fa14c368df16d1e20982da160ead64b35e5530394000081ea06d226fa0202b8df062, 0x171bacb48e65007964320d1d04fa334542ba0040002b01006d2203bdf40413c87d1e8c5cd289c4c297e9009c0003b98a53c1e80001d0910560200da44077be8530101ea3b98007f1ae1a03f00c1ca228de8cf4c2748751f7, 0x2cd40c1286d3966012689a7f41f52488589d1cc5d0a10020000a70710a0003b8854321b4000da14c3a84e05b6b3795ad00807603f6f01bb5e08c1d6061220ad226fa020f403407e06ef70008ca4c297d1307f0da6f4ad1c4, 0xa10140d2a0913a39407c9344c700adcc91380000082b0100ec5309c01fb781d0be1701a073037af29247f0eb1441b4007122320e8000080369101d8a61b42470303a1d4272d78330b608d41b386b36d2f2b5a002858df3c5, 0x1b88fd5eaf34346f8570bd1849152f87f91922ce702b0000200da44df42980802b0021b44e06817cb6ce71d1a9a924602614be74a498500020000403b0da3d43f810601be87700105606d220a601892683d11e249852f9d2, 0x4125a5c489da409bc50800029c384e800011be8a98105123b9805421380002d02addc1b40003c15c6f81b000085be81b00c0d006cb42790560f0df03d17d534e71d148a86c528ae17a0ac0001b2d010b7d0360181a12203b, 0x174000530080365a02db5901b6bf7d0100502e8eba9ee042701509c0000200828914c06cb405b6b203c06daf489be82806d1dcc0050a0d1d0ffe3c84aa408e13617d9749c473a8017400008008601be8771530369104e0e4, 0x3de9a8a3d1141a75ea10ea000298040680189243f01b489be828168807478f78c60000207a80148a06c1d8a60203012480c0562f6d78d713808cab8967b62700003601006cb400d49a2705d2db18c0d38109c0011c6a6f02, 0x5129140da440762986d09c0d01f806249e03430df0c61d54228f0e4412a04a3b898ac56e499bf39d844181231e895c5102812852b73d9b24a2fdfc09c000052300f40002980409c0d003124810601be8770012a6a25228d0, 0x11e3684e606122c037d0ee1eaa240da4407629a8f5200d07c5360d749a2686c8a58f20a0de80f47015c5097d094a7a5d0e74e2a4463000138244040f50029140da44076141408d7148228df0bf0000237d0ee1ea004a9810, 0x78cea1018bf0000200d8610ae284000080029140d83bdf4298080f51382445f88f1429242ba6d31e6f46789c00002000a450202fc4789cdf43b87a95351206c1d8c61a07bca3a0d14203c5284611428400008002914080bf, 0xb795d41b386b251ada5e5403b856a08178a59a8185e2d440e6cad340666055981620e94630001226f80401b4880ef7d0a602036850a49a341a06132214a6f6d78330b68072ba83670d654bdb4bcbb856a08178a598b5298, 0x190f421985ac21844186e72229a932acd4af418a530a0920c0000d3a421240000814c924060681b58184881bb5e0cc2d843caf01411a83670125e85b45a82044c9660860006d6061220200da4414d468340c214a55ed7833, 0xcaf162d787c0600000400148a06d2209c52a6fb7d153020a24530da492030308a140210c64610c2299566d06610c29d583d00036b030910100052281b4882714a9bedf454c0828914c2fc8b8c6492030308680865a01e955, 0x17d798203d7086000e10d4454fa75517f060001e83d214e0a8000a60100052289c0600f52482bb5e16dac82a0dbc08008001814103403d00002000a450369104e29537c0ef7d0da123818180505020f4610680fc228a3117, 0x8c1881e9be56a9246f99f0189bf762654e21a05e83603845ca711c7ec504ccc5a2b7124156e706010c0b8d6d8e0a8000a601006c0080d2d06f83401006c070156e70249ff7d14e22e472faa441b4c31d587661cfa6cd9d0, 0xea0c15927caa20c0000da48e1d4081a120e0200d80d2d00493fdf548829b2b8497f04b9864757563501835aa1b75b130b40cca95211af9940c0005f51b5755ccaa4bb65981800001006c0080d2d00493fa44df4298080da]
private def sub_c_0_7 : List Nat := [0x47086165af29b80c000008036004069680249fd2203bdf4040150ca48a9852fb86dbdbad659055e435b7620b470860d0e5a926558180680fd3601500002041c0401b002034b40124ff7d77d0a61b40f01b1be8b43909ea47, 0xbcc101eb8370000a848808036004069680249ff7d0100fc0c06501c22faf4a7046239160a08300002980406806e9243f02a1220040683b060914230438ac0c0006b71e3468218000fc1a00080d01006c0927f077beb75b86, 0xc9c820203885b2eae8530e080000e82da7d34298730c756124000080369101800101a5a0650c214c04812ab51be997760da05581848ebd7a008f7d27f0205380e1172386642303b080e2174c265e410c000144ea100000b8, 0x21af4a701c22e4706d02a060244650467ec807033d0dce299220c24920306fa6f4ca5047c8234af1690695b7f17d4cc8370804477dd0a1c205c64a9f02e000046fa002048cc911036034b46fbbea910530da09366dd4e51, 0x1b40ab0309101006c0080d2d00493fefbbea9137d0a60203281281c22faf4a7046184ad48e3f67a0924a099940208f7380c1f3168adbf806e10d0464eca2ea4e83e902ec31873ab02e0000081201a02012ab50369ff7d168, 0x4886f94a94fdd804130efa1e2148b48a4dbc97dc30d634323d68907cb4860721c4c0dbeefa8a6276e21679ac893665062e95b21559c9702204bc5c5517cb6ab0003106f3ce1a17f0ee8f56a1d37ea0dc004941820dc00030, 0x1b40a84883002e2b8df0f11e6a54520524c297ca7ede70c390b4eec1ad968839a192723cab2d118a0ddf4bec672441ce834310d69cba7abab636d52a039e59b128170000a86d0010240200681b4fe0ec488302d005c570f3, 0x604281b9be3880c00010a9be3c41b8000026b00800802ec000d80d2d00493fa44df41190c25f3a435878ccb7f05f8180000200200bb0003600406968489be8df0f12da0a800008036004069680249ff7ddf54880ef7d010, 0x4880ef7d0400c45b5a894f5e45a77650b0800000401b2d00ecdf1f715c228200000020340401b0249fc1d84643053c1b8000026b00401b01a5a122010060834adc877f06f8180000026b00800802ec037d0ee036034b4244, 0x600000a410086000008120200200bb003a806c069684fe9101defa0c45b40594f5e45a77650b016000008120200200bb003a80dc7a81b01a5a01d84006c1a03f00c8ac394200000020480800802ec00ea0f5036034b427f, 0x205f944a9f108b756e2b2276fa4200005e4ad40da7f07675051d0b513bb2280370000a80800802ec037d0ee1ea06c0080d2d00493fa44076368d60301d07501b84024a8307a00b56bb9c218288a1bb0aca38a1796a6faf2, 0x17a100000f5b1366c9747553a0c43a86e2961243424715c1540000ca1092424800002034fb81256a0a8040171ea06cb427fdf77d773ab20875442327a08c0000a43008c0000a19a0860001800803600406968025beefaa44, 0x200200bb00df43b80080d02406d222b53ee100a2d203de9be6f89d41a1000000101a7dc1802a0200200bb00df43b87a81b2d00493fefbbea910530da5e40dd068e8080ffe65a3846916a648e426a1182aad10921a0572fe, 0x8ac02c001f05fd324058000200200da440020480696802ec0005a613c67c43104a2faad47d0010000a80800802ec037d0ee1ea06c0080d2d09101d8a6060100311c42da77005a5f0d08347400c2ba5c44545a09239005800, 0x84920b901b0765a2d781302d95c0b8891800a8489821784400b800002109241720369101d889184300ab8918ac0a80001b2d07a57601700017c770f5084920b901b4880ed49b0001655c281688f2824f7941a021ccd81be, 0x4442b8488f857e1cc200463ef1689284a48695c7a094dcef850400b0006943f9d7a0e1280001302c6fc230000762335f0eea3c2c92604000006d220010845c9240c248a0ecdf2920796bc09891cae3a4c11100600007a801, 0x2e42441e1be036911240c248a3281d9f70abb081aa7f70c30d790350000047c09103691021172490309228ca07697c204912221cc250124febc9c3055000004212482e406d2203b1ea17c7700b8c605c611f048a97e48830, 0x520e198384000002c008424905c80da44184328200ae06ca48186e552603807000036910008422e4920612450162447c03c37c0d6d78336716d0089f04beafc204912f64462d073248118200000845c8088c702200000842, 0xfa4983100004a038281570160042103b194914619ff0b4049484a870cc1c30800002108b903b0741542d000036038b4050016004211724880ecdf07104aa55228400240581d11b0aa208128000682fb810550000042103b, 0x52646f7281cc2750f0b5427bcdad90591b3c3bda78660db4cc03bc005e01c004f205e0bc004220f01b4004941541980000b0c2138071570022241282a22f160f781b48814021248a340f4b41720766a00901607436778a6c, 0x48b2a02e01200e0000d80e2d16bf2b8502ae02c008424905c9220250c21394a83da342241514622e0b22c2092831143115300e3fd21a9322401c006060840b00d968b5e0cd9c5b4cafb85418232af843088165018495bb36, 0xd7adc6c0f121e1221e1ab0380001da450743283f842520bb36f6eb2b43a78100e00091465007002108b903b024a436f6eb080bd77620b22c02c1801315c0d4058004c3968058000021092403b016038038911f13c075916, 0x3de5040701302c3fc05800dca7c4adc8e01c000008424905c80da440763292280b0fe0e8076c24be070488f89161708b1d79234208880b0000040580e48a328038422e40ec2d24d3fe0700b08246446e7301c000050ff8dd, 0x845c84881c02e0c05701c0002442f8f50845c80da446009877295b28a1405748737c0700000b1ea004212482e406d220c21800a80b89112c05800007002109241720369100584e52a0f678089184294df15705445e2c209, 0x3bf7dc0cb68032003348193ac652fd0190000d43abab05c1b2088350001b8803e006a00231979a1723d813010eaeace10d4054facb35032bc90957e1d106f00d21a60ba0a8006252660a8000142dc094000160163d403801, 0x244bc92b8f404a9884a6ec44fb9ec4a087c20a858addaa22e125831a120d41eb887564249b01da65896e38197814a759069d6a05c003c5a06588aa05d03a074006fb3304ac0cbeb2cc550bc5fabeeda01e800df78985a152, 0x60098506945a14142488361f00640929033248812eec41f968038000fe738ebc8b0320000e00b0be0592fa451dc3d403801084920b901b4880ecbcc6302e0c0f84910780d87c2bf0e7478231f70957d77d812486a40cca0f, 0x3205c926c12d96a42a8adb170564ce450a13bc00b00000201e092904905cb145afcda02804c06c599bf19e35c6e301232e40aa3a526adb2a3c0b80f0360e02c0000107606c212442e49200380b1ea17c7701648a97c0e017, 0xcaece6c371b2ee3e1ef9bd42c440b34be51c1d83a81600001f145afcdb0480500980d8b337e33c6b8de02e570025c92400b1227fc5e01648c0a19101737a0648800b00005190819000051fe81700001c0480b122004ff98f, 0xc6e0052301603846c0e8911980ab808160000538a82a00005800807c516bf36c120140260362ccdf8cf1ae3748c224c818f19e07400014e320700000100f8a2d7e6d82402804c06c599bf19e35c6e9184482801607e02e4b, 0x5b7c4a09001e05bb80b1ffd9754462290a133198381600001c04f022a2b6f894120022eb85a9060f5066420b02c00003c12012004058165c81fc74f0989dc08fff0a174b6c0580000f8a2d7e6d82402804c06c599bf19e35, 0xe2f9b4e89510147396df120178a2d7c1280d8b337e33c6b8dc19b38b0f6d32b8168e2a4d48475de041473135991544aca2747075d4f0fa91e82810d43730348f426242d00e32bc55facef6b59e156c0c2e81600001c04951, 0x919156102602b68a522144042d0c28403b3cbfd9f5237796698090944602c00007c516bf2bc120159b4048015b6738e8f1702c2447c0cc57e490917018eaa438dd4d45275d4f2c60422cc281bea015112201600001c04801, 0x3567b26e4e68d6699e653ca4ac829d0e7c58180e800029c4c0e00002c02c03e28b5f9b60900a01301b1666fc678d71be5767361819b38b0e004488f8198afc92122e020a851263dfe664ac97c17c9c63a9d753ca6928ac6, 0xb0e07c3706c140ef0bd305042000038090020700fe28b5f01736c1201501b1666fc678d71be4bcaece6c303367161c1a068293bfb7f9721451c7780e626aa69288cd9012362908e3aea78f78e31a4989334202889113d33b, 0x602c129183100001c0480a25bc087f01fc516be02e6d82501b1666fc678d71be4bcae0042af0a135b9765e061704525f19933950c8850934282b7828f4120c000628b5f9b60900a01301b1666fc678d71be5767361819b38, 0xc6b8dc19b38b0fc0867a632604b47f5b4003bfb7f97217056a2908e2d239b659ef4602cb80acb4cd239068c5062912348590620000500953423b145afcdb04a0362ccdf8cf1ae37066ce2c3c932ae1426027a50119a5db43, 0xaa24500580000e027814120021a37ff0b171b2c1800000f8a2d7e6d82402804c06c599bf19e35c6e0cd9c58702c0040581c03bc0867a6304294418149062084000310d00c400007cda0252880a5358a2d7c1280d8b337e33, 0x1c0480a25bbbb8166d02c744e72db49a00444e28b5f0172bc1208344aa0eecde099183c29a0e0677291051e8290481c00001e09009002c882a8344c9b2f816eea2405800007824024008160160700ef020420c02aecb, 0x383f38d819058cc00d5c1658cdee101600001c04e6d02c744a880a39cb6c4d24d002227145af82501b1666fc678d465e37066ce2c3f02ddc4b49801c1cc82f65d11e1692183c292f83c81c4496876799dc45c741d25d81c, 0x169181408902c1a38beff2e4071368cf19bc0b780a201600003c12012004488cc055c040e000002058488cc1800580000111201f145af066ce2c3e6d82402804c06c599bf19e35c6ed240fe57673619a55b480a2680b151, 0xdfc1a0050cf19a81b811d753dbc228a8f53423814000a658a2d7e6d82402804c06c599bf19e35c6f95d9cd86066ce2c3b0460a5e88c387042003560f6038003566d702c00003e28b5f9b60900a01301b1666fc678d71b801, 0x160707065767205810bbc4c6004488cc1800c000007c516bf2b83303e02c0e0e067205810bbccf0ce2da075d2218e94ed6cdb0480500980d8b337e33c6b8dec3a6342c0041423c054000038090025c8a4a6d825bff8be6d, 0x784844fa3b6a645ff12962324851c501e0610db4e228780a16c309fcdb0480500980d8b337e33c6b8dec3a630023001e248dcf1a818ee906a0000a40406200015007c516bf36c120140260362ccdf8cf1ae37066ce2c381f, 0x42ef33c2544c7a45e13a50c6845c9a253e94a44f97f76db5844962428649c501e0540c21b0355ae0da0a00b0012502883600001f145af1c195d9c80b02c07c0e021778951d2b9342c0a819b38cf16d03ae910c74a76b626, 0xe24b6e9e02100002c03c120159b4048011123fc5da6d19e365037023aea793245119aa692899c46d4a00e00000f8a2d783367161f36c120140260362ccdf8cf1ae3769395d9cd86b683800f8010160580e532c4d8950b075, 0xd960d40000782402804e28b5f9b60362ccdf8cf1ae37002b8524266016664ce17ca7bb2e9d91b82e160adc5291c7bc1800001601e0900117db2e469143394f41500001601e090010422fb658b83385f29e82100002c03809, 0xc516bf36c06c599bf19e35c6eb85322660389190329e8a2a692883006b5081c2cb0600033680953d04871e28b5e3832bb390680590b53201542c2c2415ed0ce348504894081c00000292003c124c99b53300b34246e47d3b, 0x565231e84bec0c0c000007c516bf36c120140260362ccdf8cf1ae37038918058014900ab892dbe374f38102a00001c048014909b609264c516bf3680a80d8b337e33c6b8dc0e246055c081802a00001c048014909b60900a, 0xad8895839055977843d892806f40b982c5651125f63ac0c9828403500001c050093afc0815628b5f9b609406c599bf19e35c6e0712300b03f01725e5767238000f125b673b8da90ad8c1c82acb8ea1ec0b40342c5cc7eee7, 0x1607e02e4b06ac518ba36482930ce80e35105c8287b8065cf73ab27a12fb0300e00000403c125218a2d78e0caece404f020600d00b216c4c028eb82acdb01b1666fc678d71b81c48c02c0fc05c9632ec303367161eda07d, 0x80d8b337e33c6b8df25e57673619a503367161eda22544945ef0c2a1254b44f38fb8cef2e3bc0570345ee3ba05e0bc0000100f0494866d5278a2d78e0caece404f020600d00b21653c028eb82a80d8b337e33c6b8dc0e246, 0x469e8f7bdc3720bc00007c516bc706576720278103006805b36a9e01475d0341280d8b337e33c6b8dc19b38b0e07131a4601600549a9001ca691b02f9cc46d83ec401c00003e2842d8971353201607ed7c05cdb04805009, 0x1c0005037023aea781803402d898074515340bc839a123730c472a644a87cf7d17b1b66a474a94c4cec8d14401c003368094a20294d628b5e3832bb390680590b01f80b04a0362ccdf8cf1ae37c96906a11028671a629157, 0xc51510b9a440a11e6811021a43e41800001601e0966d0134f4734534a332e2a90705e0000580782402b3680160eb2e9dd08526340a382a0000a803e28b5f9b60900a01301b1666fc678d71b81c48c02f2bb39b0c0cd9c587, 0x4527fc04a9e01475f812060160bc6217c5214ec8d83006a0e01e1e31a43e66490206a0006217ca1723cd083c00002781628b5f048732f607000000ec600e02b368094d89a8d850a2220d40000100f9b405d3b2360254f00a, 0x4179680e00001601f145afcdb0480500980d8b337e33c6a32f1b8336716d32b80103891810a06e0475d4f00ed8c7fd14a2758c6741502f5214ec1811b37db841a9ce360341304697138e9401d42e80380000100f04913e6d, 0xcb40bc00007c516bc19b38b0f9b60900a01301b1666fc678d71bb49002038660f8123c049100b9e091810a063ae674922bf58d4ed49c547120714f42052114d3d174c2570914a83a7b55565ab38065cc150008259b776159, 0x692004070cc1f0247809220173c12302140c75cce92457eb1a9da938a8e240e29e840a4229a7a2e984ae1331b836e01795b489017258e0564ada5f12bbb6058180a27d06c80e0000283b0180008259b404adb49e3dcaca0b, 0x140260362ccdf8cf1ae371233c29da4603800005807c516bf36c120140260362ccdf8cf1ae37002038488f89e09181081cae25cc2800e0000a80381fc516bf2bb39b0cd2819b38b6961f36c120140260362ccdf8cf1ae37, 0x48d81a9d81a00001c04f0240c00407172e2e5243400b03f8a2d7c05cdb04805406c599bf19e35c6f92f2bb391c05ccab8509815c522023122a5628a464f40740d016c9a85b033dc02c0000080e2e41a005807c516bf36c12, 0xf8a2d7e6d82402804c06c599bf19e35c6e0cd9c58701c07014263b6995c0b6e1034584f38d103a058002b81686bc0e80000e07f145af80b9b60900a01301b1666fc678d71be4bcae059594be002038b91490d002c14146, 0x79e038001b301602c0000bc505a00d80b0016bc19c1fcafb58058000023700380000201f14009cda02a03412c596bf37e33c6b8dc070682925c80e0284da9180b00b0020000580782402400d3b2efb2c8a0b8a7a67005800, 0xb5f6c0a4972704d2ac380e046194485388d57865e9ca44af0ab2c1306c084000070021a00c172021be97981c0000050b6281e20815e852034000038012ae6f8fbdaf06795d9c1fadce586da3a701ca15c101b03e05800014, 0x3c9898b119242e2d0d7bc02ae0580d0ae0420719ce28caf6bc1080000f4cb129e4c4c588c90b435ef010b8162ae2b80e6280420cc1080000201cab8ae0d14cb129e4c4c588c90b435ef010b816301a180ea54c500200fd86, 0xe0044881b038912428cc020ad11f82f0018945a00b0420a01080000e004141be15c0ab1401fb5ee0b2b80edce0a0000070d00ec0c4562e41f81500000201c0d0ae0398a00401fb5e524b93828960381182800001e99625, 0xe00410891c4a2d005d323c9898b119235ef00c038f42e77cc768603a9500d02fc500273680a01101a0901fc596bc19e6f57e8f07c0cc244e099c633445c0407587c6a91032890c6ea525ea637842a40f2c039d0e418000, 0x14c0342de4ee024b21d5b9660cb2bf83de240e0000148800f4005af80bb71e001bcae0cd9c5b450a1d523e4a04691048bfa05829ada811658232e42ed6615fc1e0009e8f4c1c00000201cdf62803f6bdc165701db9c1a800, 0xc9d97737c3adf6430b839dcbeb1f3083c00000403e2516802c1a81b37c08448d323c9898b119235ef00c038fd0ce210b9df31d6bc19e5780ace011db401ca15c1075c959336e24711176c0c387748f1c1c04b07e2181e172, 0x35fa1a0282301ce0b256dcbb60f0210f81985c852bfa48a0b2da83dc5a1fc465075da0f000001036108b90cc14a910092433789fc922bd57ebf92f91c0e64441e80000201e0281b046039c16dcc943832e64ccae29b7d2ba, 0x1982952283d0249fd5a92204bbb0aca2707e05413a3f5269866c0a391e6841280000233048abd4be1ce4611107e0000381b14a917372440778b43f88ca0e6941e80000201f128b40160d41c66e0369101d9be04224713162, 0x92408771114af36049c07343b9c1bb2b2940f4000010780e3128b40160d40da4437c08448e262c46bf4353203a0946d01014dbeaeda3f57b7a1348a54c297e48911093428831a1618fe0138000020d40da44076244210f8, 0x57a2442029c37c0601d8f40369102c0374ae126a11ef2ba251fc6e724afa41b800002af51f9a12fc0dc24d424981000000100e8fc1d8ee9b00dc091376287ba9203700000403835df4af40823f14c6f81d8f403691130a5f, 0x4feb2e0b82700001c00e2516802c1aabd47e6f80c01b48808448e262c46bf431e4080a701b9077f0574403d2dcefa5aa8412044461b8370000055e8211238945a00ba646bde0180093600684379027742080000201c1aa3f, 0x444039220655280e504c374385581380000201c10891c4a2d005d3235ef000e9e437c0d41d81b4880e01e0f404e1a00c1752e4e66f40da02029b7d07e4d28fd5e83d06e78c691f17fe42821849dce40888b2b4ae50ca51a1, 0x47eaf6f426918497d30c91222126851060e8685863fa7f008c0e80000e0d40da440766f8660c207e05463df5df66f1590f45e09ac0a80000201c10e2516802f1316235fa181381a05f8a33680a01007ed792457e8f066382, 0xb5e0cafadd61c575d590533ad6241bb820160000a3d506e0000380106a06cdf65780a08d5900e70592b2643ac9c08400001c4a2d00583006a06d225323c9898b119235ef010b81604e6f810891d0c0740a8da02029b7d5db, 0xd66e4ef18d4710ead23ddb0317a14b81d00002e94c2ad644ae996b50c7acc4f3c31a8e9ef16263ee7e019c1f43a05800007003897135323c82d0b11df35e649e02170160c0df01606a09c0e8680305d4b95e81b4299ac821, 0x71401fb5e2b32bd866720680000ba520580d021038058000070380bc5701c00000403e2803f6bc19b821200381080037c0d40da4402c0a00e8421985c86101507e0940881600001c530da017acb5ad32a5389895863, 0x66241edb82db84ac23eb2d6b4cb13063d66e4ef196cb66ce52a09ea2f0ab12b8fb8ced56ab9605426c1085bb24b4dad13104e00005d2902c06cb4033b5e243596b5a6589895863d66e4ef196c4889502124852e0b192021, 0x855ad431eb313ce4dc7bc3a2f78ee325402c1400d03b036910b416c42d6bc1982804ee400e8f819811c2101104347cb903fb6a4b01f32c0e16e40580002c1400da4404e0777c828000004038160365a2d7c052ae0ec05d29, 0xb96cd81400004e0580080b00eaf46f6a3076f6c48a47a1a4b00c5e5b1a5c9242bf12ab19ee8050013680280460c0100000b47a09c0000b78a0840000ba060740000b7d60680000b2cc058000070034cb136250174a75912b, 0x7b6e0a02e4ad6a1dcb12830bc9cc55af834c604c03c616e130025851bd7cf6e05f00a0a8140f0136c19593306b36e5966fbb7d8494034cb9d70d5bb3626956c1a2db05000003e4a0500a87809b660d32e0dcf66c0a0005cc, 0x302601e304c0080a6c2b2a74a378d4df3055158570f013680d5935905f2d4b383aaae04806a90dd689c1800000e26d9c585659beedf03a6980d2e193405e0000b01d0340840080b00e0eed7e576720cd9c5b4dc279c0d823, 0x7b6e0b6e64a5061799ceb50ee588c01811569cef9bc616ebe0d36a30996140202806091c02cd80ac0140001d0340041080b02c01c1401bb5e08c1de57066ce2da6e13cef6f5aa830bc1dc558b7672e0a02e4a2c49cd7c1a6, 0xa66e90b2cfea2f0141183b7b6e0b6e64a6716140306f0500a81809b6b20180001487c0c00000b00f6bf2bb39036912868fbb24060088cc2e40f81f82800001c0d01d0420581380b0036be0281b0460ef2b8336716d3709e7, 0x2c4600c0d3373745dd2bc674807803028123436c958215164421011198afecf17205caf56312768d0322d5a84520140001a04201cb2e780369101d82a8ac0c04d8793dad65920280000040e816016068108070376bc19a83, 0x3300b12496281825605c213de094001f70365a0210112e40540002502a0440000700a7dc0d9680542b80300000e0681081d02c02c0081b0776bc19e5780a08d9c2836736d02f6e13cef6dc164adb80155ca533310ae7f04b, 0x92238ccc82800029af2b5904a0000381604e02c0d8052d1b9c073393ee9100a8da14d436f2825022031238bdd46fe83c8110007dc1402c14c044088007f51ad248a605000003821035636c16fa14c06d2203b0d04343f018, 0x208ff2b8a612206cb42440500b124a9602e1792fa61cf124488849a14419239a10eba8dfc5ca9e73f9863c0bce05c0000102c02c0381047e36a86efa12206cb42440180ad238bdbea04aea87514a9fd5213248a97d30c75, 0xdc4091dacde19c114018025f60080002702c0740582103401cc0df33be2acb167801da8dde4f39fc0a2f80b978cd242201e0560a0000148620ac004f48500a00000104e02c0b01d042014030151b5436f2811b12e0b7d2bd, 0x75080d16bc2dc40140000bb5f95d9cef9a1b6480180000201c0d02104e02c0b01b076014b41f700c2440a8111b429b2bd89a1a3d1c1025bcae64070170d05008687e398060ef99807a0b124a962eb9e0b127334c0a1e269c, 0x208fc0d8020385a2d7e576736482d80f01b014ab83b046f6dc164a4881436e00305426e2b033670a601624952e1d6953c400b4016319da1c3412fb097d4e2476d774f61e84ad9e9b4c3cb105d00c0000582702c1d5e2201, 0x6716d0b54052ae0ec11bdb705b732bb39b24d6806a440a000c150f066001843c560ae031c724ddf4af407810368b18ced0e1a097d37bdd7127cc3d011a51a8cce30a0c803c004f212e044000070020580582704206b7d2bd, 0x6200180000b04e0040b00780ae0b2505ecf195d9cc9ed47a706f5f3a54ec4f5ee276af280f0ce098010148540740be5a8150000040823fdf40080e0502ae06d220ee6003b40880000e0041081604e02c0101c0365a2d7833, 0x160580e8219e73f9923c062179c0780000201c0e81604e02c1081b004070b45af80a55c1d8237b6e0b252440a1b700182a13715819b38b686d4b52830bd9e32bb3901a16ec935900c0302b80f02205679cfe788f01de5e7, 0x4000281570be3b87a84249006d2203b4127bca0d010e66c0df45602a0000080b02c01c6f40570592b2bb399b40a417df71d21fc1d702e1404400016042068058270bd9e007e9cdc52f666962484f2c3bba7723b6007800, 0x160041381b4880ec0101c2ae140b45af06795e02823506ce19cbdb0bd6d1c16782d592b6e0030551587809b00c108ffec60594000785d778ed4b11814e6699e204cbe6c4f4e0db19c0440205f1dc0555ed01aee3404abdd, 0x420680081600e008101be57a1092401b4894392fd00d474ab4e49e5f85a2d78336716d0b52830bd9e32bb39047014abef92e40ec4d82c13403dc105d76af287816209833888004a3a0a4478e90260100000703407410816, 0x2c0040380bd4606c011be040af4212fc2d16bc19b38b6995d9c82380a92122500a1c97c0264a70592e0e82c0ec01a5f64fb0563488330694cf008dde16d94eece51008001d70110220026dbf20220001149200c0001380b, 0x489be4b903b0087fc030f02202f009013521b2d1f8965261c5cc0040000040b007016010ff81b0046f8102bd084bf0b45af066ce2da65767208e02957489be4b903b7050200c82d220cc2c10bc695beefd01116a01800027, 0x9e6f02f3b88330589e2075cae6d19c82380a55d226f92e49201d806bea6087818f320259c106a07502245a82c0c0440000703b95c0103b220cc05e034df77e8eab2cbee0180000700206c011be040af4212fc2d16be02e57, 0x5f85a2d783350617b3c338b685aa79bc0bcee20cc1627881d72bb39047014abef92e40eefa9821e093445b2212c1aa621670240001381d01606810807002058024fe036008df02057a1097e168b5e0cd4185ecf0ce2da16a, 0xbd6d33c16a0093ce7f3c47801d5de5e7710660b10113ff400091106609f009b820d50240ab4a008001d747702a00003e4adb826c1700f0260001381d0160681080100e0580102037caf421248036910089ffa1c97c024fe, 0x2c01c011be036910212482e4010280261e321767075d476bc19891b953cc4865780ace1e03fab682600c8060080000e8270420680081600e02c21172490008df01b4880ec106f957abf0ab968b5e0cf2bc05046a0d9c339, 0x57a8fc1d89a7043c0429106602f01a12a00a738e8a49a0024c07d1d76a130028000020741380b042058020100046fb7d2f30365a2d78336716d0b52830bd9e02d82514c36a79cfe788f003abbcbcea618800c00c0001380b, 0xb140030000041d81b488008df0041b40437d2f30a05a00189600a1a03f1160040001081600e02c00804036040011bedf4bccb405b14c01a8869c93d6bc19b38b685a94185ecf036812b5a488140018960470172b80d, 0xb014078000100171b8080000200680cc6a020000080180371980800000a0900d00000b3680c0000200480acde0200000201402800002012024000020060231600800000a030080000080400600000ed780500000c19804, 0x76d00e00001609c0b021d474a9d8e9c93c60026877385b61d3e7730677c0d80002e041a501900004801802b0e0600001500400ec301700004d9c8150000172b81300001002b380240000400f02192c0880000407c08000, 0x57c080118ad0460000581504e0440752a0460932682300002c0b8100180180501504e02000d8d6794a94a02357d7781200004408c1180009e1daba02300004726dde0400000980703e0983380e01c0000800170407c00012, 0x4a670b6c3a75079df6b6e1d460394a072a552780ddf31bc079e14bd796af81050d6b45d81200001009c050130420700581600a0100300c0200074e253385b61d3a83cefb5b70ea301ca503952a93c06ef98de03cf0a5ebcb, 0x352780ddf3d474a86f69c4a7b600f1c2dc2e9de13a8ceea0f714bd44bb59e580e5281c95f02004609011176134f7ca600e001ab011022000088300220000201380a0260840e01600a0100300c0200040580703207c11e9c, 0xa0100300b03207c038210340383b9084bdad455af8d474a9d8c9e0377cc6a8de21ced5d29fe005be4bb09a7be5300180000400c0f80706ae400100002c0140b8180380100980c00c0280800800209c0a80b03207c03821, 0xdd39365f591676cf96057720444622b8e3940080001a042014020160160480b8180020541380601800f51d2a7632780ddf31aa378076b521ced5d29fe0041dc840ab5f02a2c8d9e06cd1962d74af046c060000020600b027, 0x2005d4701b0000303a80e0000080582702cf1006000004010028900060000b00b03401002806022048040170300041381501404c0c82193da8c6f52a76206ef98d501dad43b90e2102addaba54bcbe0ff002df200c060ad, 0x4dad41580004e0880e8240460aa6c82700000a7982a0000200c3490520001381a0425941400004c08dd20270000380106304c0001267804a000120050089780280004602c2f02400000a15023000038015ca04400007016, 0xcd52d81800000c058070280520780381100404c0c82f2e4a60184be160e3817800046078148190360880380b0051d2398b005e0001599805a000158028680ac000270560b00f01e0000768b82c0000080e8160173f80e800, 0x9e90941380002a05c080020036359e0b015f7801008d014000140070520780680a0080701581905a084138010300200981202202c1600605e2449150d2539365f591660e399dac0395704183373320c80080002910c19000, 0x1c0640d82200e02c04806002e3adc4be663818170058e63fb816ee1f0332838010000240381e0500a40d8238f00156d805000052208050000600a8170200140900304a00812001b1acf0540b015e02af002004e53400800, 0x9e90340400003608c04026052024030051fd5b56deeee045278500500005006018010c100400004a031de00c0000501282103a00af3814000088153c00280001500403802c099e70200001681a042588050000260440e004]
private def sub_c_0_8 : List Nat := [0x38cdc0200000a066e080500004c0e0040220200180200202808015660cc65f0056b5030028000260440e0040520280a8120060400e8020020581101901c03c0b80b71d6e25f331b7201606008012d6404000d59b7c04800, 0x50080540800a00200801c0c00200002006292010000040100b4109ca00a0000180103e034030050420700f00405201c1409a062488d903200800002804]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8
private def subTree_s : CTree := (.leaf 11 11 2047 63 3644 82 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
