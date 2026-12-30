import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private def cube_s : List (Nat × Bool) := [(57, true), (135, true), (29, false), (30, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 183072) = true := by decide
private def sub_pt_0 : List Nat := [0x3306300047063000270630000f063, 0x71063000650630006306300053063, 0x5c1630003c163000721630004e163, 0x1805a08b0007c663000741630006c163, 0x1401728b0c01b28b0c00f28b1c01718b, 0x1c02d28b1c01b28b1403328b1401b28b, 0x496710005d4710004947101804e38b, 0x51871000498710005d671000596710, 0x51a710004da7100049a710005d8710, 0x4dc7100049c710005da7100059a710, 0x51e7100049e710005dc7100051c710, 0x5a4710005a071000520710004a0710, 0x568710005e67100056671000526710, 0x416810005d481000494810005aa710, 0x498810005d68100051681000496810, 0x49a810005d881000518810004d8810, 0x4dc8100049c810005da8100051a810, 0x49e810005dc8100059c8100051c810, 0x526810005a4810004a08100051e810, 0x5aa81000568810005e681000566810, 0x496910005d49100051491000494910, 0x49a910004989100059691000516910, 0x55c9100049c910005da9100059a910, 0x5de9100049e910005dc9100059c910, 0x5a4910005e091000520910004a0910, 0x568910005e69100056691000526910, 0x5dea10005d6a1000496a10005aa910, 0x5aaa10005e6a1000526a10005a4a10, 0x526b10005a4b10005a0b1000520b10, 0x49ac10005aab1000568b10005e6b10, 0x5a4c10005dac100059ac100051ac10, 0x5aac1000568c10005e6c1000526c10, 0x5ded100059ed100051ed100049ed10, 0x568d10005e6d1000526d10005a4d10, 0x4a0e10005dee100051ee10005aad10, 0x526e10005a4e10005a0e1000520e10, 0x5a4f10005aae1000568e10005e6e10, 0x5aaf1000568f10005e6f1000526f10, 0x569010005e701000527010005a5010, 0x5146180049461800569310005ab010, 0x516618004966180059461800554618, 0x45a618004986180045861800596618, 0x55c6180051c6180045c6180049a618, 0x4606180051e6180045e6180059c618, 0x5a4618005e261800520618004a0618, 0x568618005e66180056661800526618, 0x4968180045681800494818005aa618, 0x498818004588180059681800516818, 0x51a8180049a8180045a81800518818, 0x45e8180051c8180049c8180045c818, 0x5e281800520818004a081800460818, 0x5e68180056681800526818005a4818, 0x4d491800494918005aa81800568818, 0x496918004569180059491800514918, 0x59a9180045a9180049891800458918, 0x45e9180059c9180049c9180045c918, 0x5a4918005e2918004e091800460918, 0x568918005e69180056691800526918, 0x596a1800516a1800496a18005aa918, 0x526a18005a4a180059ea180049ea18, 0x4a0b18005aaa1800568a18005e6a18, 0x568b18005a4b18005a0b1800520b18, 0x55ac180051ac180049ac18005aab18, 0x526c18005a4c18005a0c1800460c18, 0x5a4d18005aac1800568c1800566c18, 0x460e180059ee18005aad1800568d18, 0x5e6e1800566e18005a4e1800520e18, 0x568f18005a4f18005aae1800568e18, 0x56901800527018005a5018005aaf18, 0x5145200049452000569318005ab018, 0x4d65200049652000456520005d4520, 0x518520004985200045852000516520, 0x51a5200049a5200045a52000598520, 0x59c5200055c5200049c5200045c520, 0x4a0520004605200045e520005dc520, 0x56652000526520005a4520005e2520, 0x494720005aa52000568520005e6520, 0x5967200049672000456720005d4720, 0x5987200049872000458720005d6720, 0x51a7200049a7200045a720005d8720, 0x51c7200049c7200045c7200059a720, 0x4607200049e720005dc7200059c720, 0x5a4720005e2720005a0720004a0720, 0x568720005e67200056672000526720, 0x514920004d492000494920005aa720, 0x556920004969200045692000594920, 0x558920004989200045892000596920, 0x55a9200051a9200049a9200045a920, 0x55c9200049c9200045c9200059a920, 0x4609200049e9200045e9200059c920, 0x526920005a4920005e2920004a0920, 0x5aa92000568920005e692000566920, 0x49ea20005d6a2000556a2000496a20, 0x5e6a2000526a20005a4a20005e2a20, 0x520b20004a0b20005aaa2000568a20, 0x5a4b20005e2b20005a0b2000560b20, 0x5aab2000568b20005e6b2000526b20, 0x55ac200051ac200049ac200045ac20, 0x5e2c2000520c20004a0c2000460c20, 0x568c20005e6c2000526c20005a4c20, 0x51ed200049ed200045ed20005aac20, 0x566d2000526d20005a4d20005e2d20, 0x49ee200045ee20005aad2000568d20, 0x5a0e20004a0e2000460e200055ee20, 0x5e6e2000526e20005a4e20005e2e20, 0x5a4f20005e2f20005aae2000568e20, 0x5aaf2000568f20005e6f2000526f20, 0x56902000527020005a5020005e3020, 0x5146280049462800569320005ab020, 0x5166280049662800456628005d4628, 0x5d86280049862800458628005d6628, 0x55a6280051a6280049a6280045a628, 0x51c6280049c6280045c628005da628, 0x4606280045e628005dc6280059c628, 0x526628005a4628005e2628004a0628, 0x5aa62800568628005e662800566628, 0x516828004968280045682800494828, 0x45a828005188280049882800458828, 0x45c8280055a8280051a8280049a828, 0x45e8280055c8280051c8280049c828, 0x560828004608280051e8280049e828, 0x56682800526828005a4828005e2828, 0x496a28005aa82800568828005e6828, 0x49ea28005d6a2800516a28004d6a28, 0x5e6a2800526a28005a4a28005e2a28, 0x5e2b28005a0b2800460b28005aaa28, 0x5aab2800568b2800526b28005a4b28, 0x520c2800460c280049ac280045ac28, 0x5e6c2800526c28005a4c28005e2c28, 0x49ed280045ed28005aac2800568c28, 0x568d2800526d28005a4d28005e2d28, 0x4a0e2800460e280045ee28005aad28, 0x568e2800526e28005a4e28005e2e28, 0x526f28005a4f28005e2f28005aae28, 0x5a5028005e3028005aaf2800568f28, 0x569328005ab0280056902800527028, 0x5547300051473000494730002d4730, 0x5167300049673000456730005d4730, 0x49873000458730005d673000596730, 0x51a7300045a7300059873000518730, 0x49c7300045c730005da7300059a730, 0x51e730005dc7300059c7300051c730, 0x5a4730005e2730005a073000520730, 0x568730005e67300056673000526730, 0x5d6a3000516a3000496a30005aa730, 0x5e2a30005dea300051ea300049ea30, 0x460b30005e6a3000526a30005a4a30, 0x568b30005e6b30005a4b30005e2b30, 0x59ac300049ac300045ac30005aab30, 0x5a4c30005e2c3000520c30005dac30, 0x49ed30005e6c3000566c3000526c30, 0x5a4d30005e2d30005ded300051ed30, 0x49ee300045ee3000568d30005e6d30, 0x5e2e3000460e30005dee300051ee30, 0x5e6e3000566e3000526e30005a4e30, 0x5a4f30005e2f30005aae3000568e30, 0x5aaf3000568f30005e6f3000526f30, 0x569030005e7030005a5030005e3030, 0x49ea3800516a3800496a3800569330, 0x5e6a38005a4a38005e2a380051ea38, 0x5a0b3800560b3800520b3800460b38, 0x568b3800566b38005a4b38005e2b38, 0x51ac380049ac380045ac38005aab38, 0x5e2c38005a0c3800460c380055ac38, 0x5aac3800568c38005e6c38005a4c38, 0x566d38005a4d38005e2d380059ed38, 0x59ee38005aad3800568d38005e6d38, 0x5a4e38005e2e38005a0e3800520e38, 0x5aae3800568e38005e6e3800566e38, 0x5aaf3800568f38005a4f38005e2f38, 0x5ab03800569038005a5038005e3038, 0x5dea400049ea4000496a4000569338, 0x5e6a4000526a40005a4a40005e2a40, 0x5a0b4000560b40004e0b4000460b40, 0x566b4000526b40005a4b40005e2b40, 0x49ac400045ac4000568b40005e6b40, 0x4a0c4000460c400055ac400051ac40, 0x5a4c40005e2c40005a0c4000520c40, 0x45ed4000568c40005e6c4000526c40, 0x5e2d400059ed400055ed40004ded40, 0x5e6d4000566d4000526d40005a4d40, 0x59ee400049ee400045ee4000568d40, 0x5e2e40005a0e4000520e4000460e40, 0x5e2f40005e6e4000526e40005a4e40, 0x5e304000568f40005e6f40005a4f40, 0x496a480056934000527040005a5040, 0x5e2a480049ea4800516a48004d6a48, 0x5e6a4800566a4800526a48005a4a48, 0x5a4b48005e2b4800460b48005aaa48, 0x49ac480045ac48005aab48005e6b48, 0x5e2c4800560c48004a0c4800460c48, 0x5aac48005e6c4800566c48005a4c48, 0x566d48005a4d48005e2d480045ed48, 0x460e48004dee48005aad48005e6d48, 0x566e48005a4e48005e2e48004a0e48, 0x5e2f48005aae4800568e48005e6e48, 0x5a5048005e3048005aaf48005a4f48, 0x5a4b50005e2b5000569348005e7048, 0x568b50005e6b5000566b5000526b50, 0x526f50005a4f50005e2f50005aab50, 0x5aaf5000568f50005e6f5000566f50, 0x527058005a5058005e305800569350, 0x5ab05800569058005e705800567058, 0x526d60005a4d60005e2d6000569358, 0x5aad6000568d60005e6d6000566d60, 0x56706000527060005a5060005e3060, 0x569360005ab06000569060005e7060, 0x566f6800526f68005a4f68005e2f68, 0x569368005aaf6800568f68005e6f68, 0x566f7000526f70005a4f70005e2f70, 0x5e3070005aaf7000568f70005e6f70, 0x5e70700056707000527070005a5070, 0x56937800569370005ab07000569070, 0xa9062010a1062010990620100569380, 0x9946201089462010b9062010b106201, 0x9c462010b9462010b1462010a946201, 0xbd062010b4462010ac462010a446201, 0xa188201099882010bd862010bd46201, 0xbd082010b9882010b1882010a988201, 0xa44a20109c4a2010bd882010bd48201, 0xbd4a2010bd0a2010b44a2010ac4a201, 0xac4c2010a44c20109c4c2010bd8a201, 0xbd8c2010bd4c2010bd0c2010b44c201, 0xbc8830109c883010b5222010b4e2201, 0x91ca3010bd883010bd483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd4a3010bd0a3010bc8a3010b9ca301, 0x9c8e3010b44e3010ac4e3010bd8a301, 0xbd0e3010b50e3010b4ce3010bc8e301, 0xa4a230109ca23010bd8e3010bd4e301, 0xbd243010b5223010b4e23010aca2301, 0x9a0c4010920c4010bda83010bd64301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbc8c4010ac8c4010a48c40109c8c401, 0xbd4c4010bd0c4010b50c4010b4cc401, 0xbc904010ac9040109c904010bd8c401, 0xbd504010bd104010b5104010b4d0401, 0xbda84010bd644010bd244010bd90401, 0xa24e50109a4e5010924e50108a4e501, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb4ce5010bc8e5010ac8e5010a48e501, 0xbd8e5010bd4e5010bd0e5010b50e501, 0xbc925010ac9250109c925010b452501, 0xbd525010bd125010b5125010b4d2501, 0xaca25010a4a250109ca25010bd92501, 0xbd645010bd245010b5225010b4e2501, 0xa25060109a50601092506010bda8501, 0xb4506010ba506010b2506010aa50601, 0xb5106010b4d06010ac9060109c90601, 0xb4526010ac526010bd906010bd50601, 0xb4d26010bc926010ac9260109c92601, 0xbd926010bd526010bd126010b512601, 0xb4e26010aca26010a4a260109ca2601, 0xbda86010bd646010bd246010b522601, 0xaa507010a25070109a5070109250701, 0xac907010b4507010ba507010b250701, 0xbd107010b5107010b4d07010bc90701, 0x9c9270109c527010bd907010bd50701, 0xb4d27010bc927010ac927010a492701, 0xbd927010bd527010bd127010b512701, 0xb4e27010aca27010a4a270109ca2701, 0xbda87010bd647010bd247010b522701, 0xb4d28010ac9280109c928010b452801, 0xbd928010bd528010bd128010b512801, 0xb4e28010aca28010a4a280109ca2801, 0xbda88010bd648010bd248010b522801, 0xb4e29010aca29010a4a290109ca2901, 0xbda89010bd649010bd249010b522901, 0x82883110728831106a8831106288311, 0x7ac8311072c831106ac8311062c8311, 0x83483110734831107b0831107308311, 0x728a31106a8a3110628a311083c8311, 0x7aca311072ca31106aca311062ca311, 0x834a3110734a31107b0a3110730a311, 0x9b1431108b1431107314311083ca311, 0x8b5431108354311073543110b314311, 0x731631108c143110b39431108b94311, 0x73563110b31631108b1631107b16311, 0xac1e3110bc1a31109bd63110bb56311, 0x828c4110728c41106a8c4110628c411, 0x7acc411072cc41106acc411062cc411, 0x834c4110734c41107b0c4110730c411, 0xb3144110ab1441109b1441107314411, 0xb35441109b544110835441107354411, 0x73164110ac144110b39441109b94411, 0x9b56411073564110b31641107b16411, 0x9bd64110b39641109b964110b356411, 0xab9841109b984110b3d64110abd6411, 0x9b9a4110b3d84110abd84110b398411, 0x73145110b41e4110b41a41109c1a411, 0x73545110b3145110ab1451109b14511, 0xb3545110ab5451109b5451108354511, 0xac145110b3945110ab9451108b94511, 0xab1651109b16511073165110b414511, 0xb3565110ab5651109b565110b316511, 0x8bd65110b3965110ab9651109b96511, 0x9b985110b3d65110abd651109bd6511, 0xb3d85110abd851109bd85110b398511, 0xac1a51109c1a5110b39a5110ab9a511, 0x73146110b41e5110ac1e5110b41a511, 0x73546110b3146110ab1461108b14611, 0xab9461108b946110ab5461108b54611, 0x73166110ac1461108c146110b394611, 0x9b56611073566110ab1661107b16611, 0x9bd66110b3966110ab966110ab56611, 0x731441909c1a6110abd86110abd6611, 0x9b54419083544190bb1441909b14419, 0x9c144190bb9441909b944190bb54419, 0x9b1641909316419073164190bc14419, 0xbb5641909b56419073564190bb16419, 0xbb9841909b9841909bd641909b96419, 0xbb9a41909b9a4190bbd841909bd8419, 0xbc1e41909c1e4190bc1a41909c1a419, 0x62ce5190728e51906a8e5190628e519, 0x730e51907ace519072ce51906ace519, 0x73145190834e5190734e51907b0e519, 0xb35451909b54519073545190bb14519, 0xbc145190ac1451909b945190bb54519, 0x73565190bb1651907b1651907316519, 0x9bd65190bb965190bb5651909b56519, 0xbbd851909bd85190bb9851909b98519, 0xbc1a51909c1a5190bb9a51909b9a519, 0xa31471909b14719073147190bc1e519, 0x9b9471909b547190835471907354719, 0x9b16719073167190ac1471909c14719, 0x9b56719073567190ab167190a316719, 0xa39671909b967190bb567190a356719, 0xbb987190a39871909b987190bb96719, 0x9c1a7190bb9a71909b9a71909bd8719, 0x6a906210629062109c1e7190bc1a719, 0x6ad0621062d06210829062107290621, 0x7b106210731062107ad0621072d0621, 0x7314621083d06210835062107350621, 0x73166210bb546210835462107354621, 0x9b56621073566210931662107b16621, 0xa39862109398621093966210bb56621, 0x941a6210bb9a62109b9a62109bd8621, 0xbc1e62109c1e6210bc1a62109c1a621, 0xb3148210ab1482109b1482107314821, 0xb3548210ab54821073548210bb14821, 0xbc148210ac148210b3948210ab94821, 0x73568210bb1682107b1682107316821, 0xbb568210ab568210a35682109b56821, 0xabd68210b3968210a39682109b96821, 0xbbd88210abd882109bd88210bb98821, 0xbc1a8210ac1a8210bb9a82109b9a821, 0x6a92729062927290bc1e8210ac1e821, 0x6ad2729062d27290829272907292729, 0x7b127290731272907ad2729072d2729, 0x83d272908352729073527290ab12729, 0x73547290b3147290ab1472907314729, 0xac147290b3947290ab9472908354729, 0x9b567290735672909b1672907316729, 0xb3d672909bd67290a39672909b96729, 0x9b9a7290abd87290ab9872909b98729, 0xbb149290731492909c1a7290ab9a729, 0xbb549290b3549290835492907354929, 0xbc149290b4149290b39492909b94929, 0xbb169290b31692907b1692907316929, 0xb3d69290ab969290bb5692907356929, 0xbbd89290b3d89290abd89290bbd6929, 0x729283106a928310629283109b9a929, 0x72d283106ad2831062d283108292831, 0x735283107b128310731283107ad2831, 0xb3148310ab14831083d283108352831, 0xb3948310ab948310b35483108354831, 0xb3d88310abd88310b3568310ab56831, 0xa314931073149310ac1e8310b39a831, 0xa3949310ab549310835493107354931, 0xb31693109b1693107b1693107316931, 0xa39693109b9693109b5693107356931, 0x9bd89310a39893109b9893109bd6931, 0x9c9a93109c1a93109b9a9310939a931, 0x6a928390629283909ca093109c1e931, 0x6ad2839062d28390829283907292839, 0x7b128390731283907ad2839072d2839, 0x7314839083d28390835283907352839, 0x8354839073548390b3148390ab14839, 0x9c148390b3948390ab948390ab54839, 0x7b16839073168390b4148390ac14839, 0xb3568390ab56839073568390ab16839, 0xabd88390abd68390b3968390ab96839, 0xac1a8390a41a8390ab9a8390b3d8839, 0x731693907354939073149390ac1e839, 0x9b96939073569390a31693907b16939, 0xbb9a9390a3d89390939893909bd6939, 0xab149410a3149410731494109c1a939, 0x8354941073549410bb149410b314941, 0xac149410b3949410a3949410bb54941, 0x9b989410a3969410a3169410b414941, 0xbc1e94109c1a9410bbd89410a398941, 0x5a102000521020004a1020003a102, 0x539020004b9020006a10200062102, 0x6d10200065102000639020005b902, 0x4a1820003a1820006e1020006d902, 0x6a182000621820005a18200052182, 0x5b182000531820004b1820003b182, 0x539820004b9820006b18200063182, 0x6d18200064982000639820005b982, 0x53a020004ba020006e1820006d982, 0x6da020006d20200063a020005ba02, 0x5bb0200053b020004bb020006e202, 0x6db020006d30200064b0200063b02, 0x6e5020006538200064b820006e302, 0x5a10a0005210a0004a10a0004210a, 0x4a90a0004290a0006a10a0006210a, 0x6a90a0006290a0005a90a0005290a, 0x6390a0005b90a0005390a0004b90a, 0x6c10a0005c10a0005410a0004c10a, 0x6d90a0006d10a0006510a0006490a, 0x5218a0004a18a0004218a0006e10a, 0x5b98a0006a18a0006218a0005a18a, 0x5c18a0005418a0004c18a0006398a, 0x6d18a0006518a0006498a0006c18a, 0x53a0a0004ba0a0006e18a0006d98a, 0x5420a0004c20a00063a0a0005ba0a, 0x6520a00064a0a0006c20a0005c20a, 0x4ba8a0006e20a0006da0a0006d20a, 0x4c28a00063a8a0005ba8a00053a8a, 0x6528a00064a8a0006c28a0005c28a, 0x4c38a0006e28a0006da8a0006d28a, 0x6538a00064b8a0005c38a0005438a, 0x4c2120006e50a0006dc0a0006d40a, 0x64a120006c2120005c21200054212, 0x6e2120006da120006d21200065212, 0x63a920005ba9200053a920004ba92, 0x6c2920005c292000542920004c292, 0x6da920006d2920006529200064a92, 0x5c392000543920004c3920006e292, 0x6dc120006d4120006539200064b92, 0x5c21a0005421a0004c21a0006e512, 0x6da1a0006d21a00064a1a0006c21a, 0x6c31a0005c31a0004c31a0006e21a, 0x6e31a0006db1a0006d31a00064b1a, 0x64b9a0005c39a0005439a0004c39a, 0x6e51a0006dc1a0006d41a0006539a, 0x64ba20005c3a2000543a20004c3a2, 0x6e5220006dc220006d422000653a2, 0x5c32a0004c32a00063b2a0005bb2a, 0x6d32a0006532a00064b2a0006c32a, 0x543aa0004c3aa0006e32a0006db2a, 0x6d42a000653aa00064baa0005c3aa, 0x543b20004c3b20006e52a0006dc2a, 0x6d432000653b200064bb20005c3b2, 0x240000000c0006e5320006dc32, 0x4c000000440000003c00000034, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0xf4000000e4000000cc000000c4, 0x14c000001440000013c00000124, 0x1940000017c0000017400000164, 0x1d4000001c4000001ac000001a4, 0x56400000204000001f4000001dc, 0x59400000584000005740000056c, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x62c0000061c00000604000005fc, 0x69c000006840000067c00000674, 0x79400000784000006c4000006bc, 0x7e4000007cc000007bc000007ac, 0x8340000082c0000080c000007f4, 0x9ac000009a40000089c00000894, 0x9dc000009cc000009c4000009b4, 0xa0c000009fc000009f4000009e4, 0xa5400000a4400000a2c00000a1c, 0xa8400000a7400000a6c00000a5c, 0xbcc00000bc400000abc00000ab4, 0xc1400000c0400000bec00000bd4, 0xcdc00000cd400000c2c00000c1c, 0xde400000d0c00000cfc00000ce4, 0xe0c00000e0400000df400000dec, 0xe5c00000e4c00000e3c00000e24, 0xef400000e7c00000e6c00000e64, 0xf1c00000f1400000f0400000efc, 0xf4c00000f3c00000f3400000f2c, 0xf8c00000f7c00000f6400000f54, 0xfbc00000fac00000fa400000f9c, 0xffc00000ff400000fd400000fcc, 0x10240000101c0000101400001004, 0x105c00001054000010440000102c, 0x10a40000108c0000108400001074, 0x10d4000010c4000010bc000010b4, 0x110c00001104000010e4000010dc, 0x113c000011240000111c00001114, 0x116c000011640000115400001144, 0x11ac0000119c0000119400001184, 0x11f4000011e4000011cc000011b4, 0x122c000012240000121c00001214, 0x12640000124c0000124400001234, 0x128c0000127c000012740000126c, 0x12b4000012ac0000129c00001294, 0x12ec000012dc000012d4000012c4, 0x1354000013440000133c0000132c, 0x138c00001384000013740000135c, 0xee0000043d000001cd0000139c, 0xf5]
private def sub_c_0_0 : List Nat := [0x7be00079d7a67b400078b7b17b76b37b56b47b67a60007bb7a66b40007b46b26b30006b26b36b433c6b200078b79e7a47b700077779e7a379e00077779d79e7a179e0007776d37b27b37b10007bb7b16d30007b76d16d20006d16d26d33536d1, 0x3983993971163970007c57c67c70007ba6f47c60007ba6f37c50006f57c07c17c27c31d07c40007bc3717c30007bc3727c20007bc3787c10007bc3797c00007bc37e7bf0007bc37d3f20003f13f23f32793f10004137be4130004114122ad, 0x693de0507c916f3bc7ca1504007cb40c0663607cc0e738b7cd0003f53f40b57cc0007bc3603600007bd0307cb0003f43f523d7ca0007bd04b7c90003f43f52797c80007bc7357350003f27bf09e3f17c07c47c73973980b43990007bc363398, 0x16f7cd7d17cd00043042e7d07d10007bd0647d00006f57c77c87c13f43f539906916f3de7c90504234271e57cd1321cc7cf40d7ca1503853bb0e63877cd0003997cb7ce4007cf0000357c12417c87ce0007bc03537d37e09e0350007c87c1399, 0x3617d44023600327d50007d30b53767d40007bc3763760000b53db0e57d17d20e706735a7d30007ba16a7d20007bc36136100039942942b7d042b00039742d42c42a39b39a0e542b0003f13e80b442a00042942b42900042942a316429000399, 0x72f77073077171b73177271c73271e73371f7343c90643723791cb3c90003e83c91cb3c90007ba7287280007bc7257250007bc7647640007bc35b7d80007ba7157d70007bc7147d600042b7c87c13f53993dd0503a31333bd1507ce40304f2e7, 0x71f0007ba14b71e0007bd72071c0007bd71f71b0007ba71c7180007bc7187160007ba7163e80007d87643b97653c90007647257d83b97277667283c97293e83b90007bc72a3e80007ba7bd7bc76771471671835b76872b76b76d72c76e72d76f, 0x15072a0003c93f17d67d73e871671a71871d71b71c72171f72040b7d27290003da39f7d07213fd7cb7280003c93f17d67d73e871671a71871d71b71c7cb72171f4177202417d23de40b7d07270007214174163b73b61507200003f171e23b3a8, 0x144021e91e73b301400003201423e3670140007ba0140140003f112f01541840373123b0193f63a01cc01500071e23b3a47310007d67d73d612e3b872f1b20153563b14033860ce7300007ba0150150003b83b51b204e3b172f00071f3b6418, 0x3bd39523b71f3f61cf3d612e1d03a30150003c97d27d80e338235a3f17d67d73e871671a71871d71b72a7300150193d572f12e0150007bc36f0190007d67d73c97d27d80e338272a3f13e871671a71871d71b2200147c301500022038c382015, 0x3fd7d03f17d83b342f3eb7c30b31d03963a30e91333587300007d006942f3b30007273fd7d03c93f17d67d73e871671a71871d71b71c7280150697c33581703a31d03d53d62200150007293c93f17d67d73e871671a71871d71b7d842f0e3015, 0x23e7330004033e42407330007273fd3c93f17d67d73e871671a71871d71b7d873212e3a31d07c33b37d20e33833b53b835a0b938c3821b272f3b10191e97320007273fd7d67d73c97d871f4187307d20e33b73b63961503fc3950e9732000727, 0x3bd72a0003b772a72a0003a33830b97290003fd3d53882200b90e93bd7337280007273fd7d07293c93f17d67d73e871671a71871d71b71c7287d87323d53d63882207c33b30697d20e33fc7330b938201471f3b64181500140007331e74023e3, 0x7d67d73e87163c93f171a71871d71b7273fd7d00150143d672a0697c31d03a312e17071f3b77307d20140000150147273fd7d072872a0697c31ea1cf1d03e40140003c93f17d67d73e871671a71871d71b7d842f7d20e372912e3b772a133, 0x7d03b342f42e40b3eb7c33167cb2203db3fa41873023d3f87320003d33d61cb7300000147d67d73c97cb0151d03a33de7277d07d271e40b72a0007d67d73e87163c91d01337c83b771a12e71871b71d7270007c33d40351cb3bd3de069015, 0x3a371a17071871d71b12e3b77d271e3bf3fe4183960b37323f80d01e91cf3920193700317650007bc3703700007d17323f04107cb4174162ad2413fa3ef3167320007d17d073242f40b3eb7343167cb3f83db3fa41823d7320003d23d51cb734, 0x2793e336704e72a00072a7653fd3c91d03a37271337d23583b376b0000147d67d73c97d83fd7d076542f7d20e335a7297273d43bd1cb12e7c83b73b61b215041873123b3f82793e336704e7650003fd7d67d73e87163c97d80690e97c31d07c8, 0xd004d0ce4274287c976b0007bc36236200072a3d53d62207c30143c97d87653873be3887333b30b40e339d73300035d3870357650000147d67d73c97d872a3fd76576b7c33d43873b31cb7d20e37c83a335a38212e3b61b215041873123b3f8, 0x3f139776b0b43f53f42790b77c136076d7d900076d04d3dd0690663de7c940003503240c76d00076d0690663de3fa7c905003240076d0003dd0503de7d040a03503240276d00039b39a1160b736237676b3db0660e70e542f4307d076b000, 0x3bd1cb7dc7dd0000690663d13cd3db1e904d4204277c97dc0007bc3773770003d43d01cb0693d17db0004137357360cc7c57c66f53b90e33fe71e6f76fa6fc6fd3f53f42790b723f7c13853901cc1ce6fe3703d33d63cf12e0683b53dd0507da, 0x7c57c67367da6f53b90e37347302207c37db7de1ce3767d90003f17d97da7c57c66f57347357363b90e309e3773702201cc3d47dd1cb0357de3887de0003f17357c57c67366f53b90e37da0b43841cb3be3d53d67d022042f7c30697de0003d4, 0x7da3f53f41cc7da0002203d47d93f11cb7da1ce38938c38d23f0b439039c1167da0002207c37357d87363b93f13767da7d27dc35a3db04e04d1e74274287c97da0007d20e306735a7dc0003d41cb7c37dd7dc03542f3be7d07da0003f17357d9, 0x3f53f42797c176d76d0003973f136039a0b43f53f42797c176d7de0007ba12d14b3897dd0007d94133f17357d87c57c67366f76fa6fc6fd7da3d33d67303f53f42791ce7c176d38938b71e23f0b53563906fe12e3b83a31b20503a27da000, 0x7d97dd3f13c13761ce38b3d73d90b51cb3f53c10007de3973f176d0b438339b11636238209e3770b57df1cb1337e03c13c22403c10001cb1333ba3c27657d00323fd40c0500663dd7e00001163d93880357651303a004d1e90ce4004287c97df, 0x147d17db3161e941c0140003c123b3c20007d94133f17da6f57dd7c73977de3c12203c23f43760b438339b11636238276538709e3880323771cb7e03ba2407d040d40c0e53c10002203f11ce1cc38c3f51160b439e3c20007da6f57c77de413, 0x7280007d67d73c97d872a3d53d62207c37337287cb0354173bd71e0693de0b93c23a436b0140e376d39e12f0b83ab0140003d53c97d80e338d39e1e911641c35606776d0007d67d772a3d67337287cb3d52207c303541771e3c23a43bd0693de, 0x3b83b51b21503563b14164120d011623b39e39c3f70b476d0007bc37172a72f36b3741ca7330007bc7ba37112d37472a16a4204303bf3d004e0333163fa72a00042c42d0673163d072a0000e841d0d13a21b216d1303b641c3d412e1e73d6, 0x4177287d90004063fe7d23b53b41517280003de7284122201303d33d67303a712e3a70003fd4113bd4120007bc7bd7ba0353de24136915137876537173337d03076d12d7d93bf14b4114122ad4110007ba16a42c42d16e3163563b13dd0cf7d9, 0x12f3b83a70003c97d27d80e335a3fd7cb7d67d71163567dc41c04e3a44283c20d14177287de0007d67d73e87163c93f13f771a23b71872071d71b71c7da0003c97d27d80e335a3fd7cb0147d67d738339e1163a73567dc41c04e3a44283c20d1, 0x42f7db3fe3691311e91703b17d90000147d67d73c97d83fd7cb3a74207d93f13f77da23b7db1311e91ce3a03a70003893bf0e37db0004207d13de7302207c34127db3161e941c7d90003fd7cb3de0143c97d87d20e37d97da7300b439c7de3a7, 0x7d00e942f3ea0e30b439c7e10007bd7237230000143dd3703d33d604f12e1333b60153bd1504030150007c33692201e81303d63b11337e00000690e93693831707df0007d07d13b342f36917016f3b87de0007d00147d67d73c97d87d271e3b3, 0x7de0e37df3dd7e07d03ea7247d67d73e87160152203d43bd7230357e24021e704d4031503b63a11cc37671a71871d71c7217227220000143a77d97d83c97de0e37df3dd7e02203bd0352ad0324184030d139e14e36723f7e11cc3f87e20000b9, 0x3a77d97223b73a13d33d612e3a10003a77d97223b70143ac7d83c97de0e37df3dd7e07d67d72203d43bd12e0353883a10d12e77e14023e32ad23f4183a10000354284032ad40204d0cf1e935638912f23b3a13761cc3a10000143a77d97d83c9, 0x4033dd04f7230003a10143c97d82207c33d47653fd7d03b30690e33ea39d38c7220b41cb3887220003a73e31cc1ce3f87220001e71e94283a70000143c97d83a77d07d97de0e37df3dd3ea7e03a13a33b83837307e112f1163b135604d3a1000, 0x1311e93b136f0000143dd7e03a139d7227d07d93ea3827e20150150003a33830b47e20007237223d63d30147d67d73c97d83de3fd7307247cb7da3c27d27db3fe1ce1311e93a07e10001cb1d03f77240007223703a10147c37653873fd034069, 0x3fd36f7247cb3953c20150007bc7bd4110353de24136915137837d0307be36f3b83b576d1b21321503673563b13864160d00b523b38339d3f60b436f0007ba7be14b4161503b236f16a42c42d16e3163b13dd2e736f0007ba7bc4203bf12d36f, 0x3a312e3b71337c33bd03213000006936917072f1300000143c97d87e17d97de0150e30150007e17d97237223d63d33a10147d67d70150693827c11701303a33b53b17241e923b3890150007237223d63d33703a10147d67d73dd7e009e0153de, 0x3f13f77da23b7d24174167d10352ad3693bb3851500650e53570150000150190147d67d73c97d01307d271e7d13b342f40b3163697cb3bb17016f4183a30317343683e923d1300007d00153d53d20190143c97d87de0e37dc35a3bb1303ea1cb, 0x3997c87c17cd3dd0503de7d03e06f57c77d53e73f47ca1503bd40a1327cb3d93c41ce3683680003bd3fc3f82793ef7d23a43ad3ac1e51333577c23680000151303570000507c31eb3d53d62201300007d67d73c90140150191303de3fd7347cb, 0x151307c97d67d73c97d271e7d14103167cb3bb4004162ad3c20003d23d33d42203a10007c87c13997cd3dd0503de7d03687cb7ce40a3680003687c87c13997cd3dd0506f57c77d53e73f54033c504f2e71323617d44023bd360032368000, 0x42704e7227d84230cc3c97d17dc3bb3db23e0332794173953ed7cb0b93961300003f03ad7d27230003d53d20190151307c94277d84230cc3c93dd3a23e21cb3c235a04e3e71b216f3a07d13ed7dc3bb03323d4184167cb7220003b63b812e3e7, 0x41b7c30696f70003687d66f77d73680001b27c87c13f43f53997357d83c93a13570157c77363dd7c96f706916f4276fa7227d10cc6fc1cc7d26fd3703d635a6fe09e12e35676d7cc38b6f70003c97231b216f3a91301ce76d0000190151307c9, 0x3de7c90504234277cf1e53be7d93e73b83d81337d90007d27d57cd3f041423f7d90007d271e7cd7d50003bf3fe1e57cd0007c87c13f43f53993c93a13570153dd7c90697cf7226f71cc3e73707d20687d16fa0000157c93573be3d53d67d0220, 0x7e23c43bd7ca03240336004f7cc3610320007c87c13990503f43f51cc1ea3c44037ca7e20003f43d93c51e57ca3a43c41ce3c50003b83e71333cb7e10000690e93627de0007d03b342f42e3620e90e839b7da0006fa6f57c742b7c87c13f4399, 0x506f53de7c77d07da7de42b7d23ac3683c540204d3600cf0b73820320003f47ca23f4183c50003997cb7ce40a3680003f10b43993686fa6f57c742b7d97d07da7de7d27e10327cb7ce40a0320007c87c13993dd0503e06f57c73f43f53c51cc, 0x7bc7607600007bc7717670007ba75e75e00075c76776876976c76a75c0007ba76e7680007ba7687670007ba76775c0007ba75c7580007bc7587520007bc7523e00003f17c81cb3c500039c39d1163680003993f10b47c83f47c10323a2357, 0x2417cb03536976376c3847dd7240b376e0007bd1513b872f15036e36b0307be41623b76c0004297c76f66f96fb75275a75875d75e7607627d042c7693887313fe7cb4167632ad3913900e776a0000cc1e538d7690007bd7627620007bd773768, 0x75c42c75d76f75e76776076876276a76e4127c97747757737cb7be0b30cc3df7310e74183922ad76a0007c76f66f96fb75939638338073112e1e53d87be0007767710cc7593807730007523c97597dd7590007314017710003571eb3de3fd36f, 0x6fe38076a0007c76f66f96fb75875a75276e0cc1e57697dd7db38323b1337733827730007db71e7310cc38339e38d1330d11eb3ac1d00b83e47730007317cd7db7d21ca3a476e0007bc75f75f0003577c76f66f96fb75276442975a7667d0758, 0x1ca7e300074b7e17be7d974d7c974e01574f7e20007ba74f74f0007ba74e74e0004297d07be4197d97c97e10004234222e77d90004244217c97be0007bc74b74b0007c73576f66f96fb6fc6fd76a75f76e75e1e57690cc75d7dd3837733d812e, 0x2417217c33af13338371e4161502403aa7e80003dd7e57d60143e87c971641b71a7d071871d71b7e67d271e4103917cb7e700038338012e7e60007dd1e538338038a12e7e50007693883d53d60352207c37e40007314273963897c92410153e6, 0x7bd06416b0e43590640007e476a3dd7c77e70146f67dd1e56f93837db6fc23b6fd6fe12e3d83d71d01cf3f80140007d60143e87c971671a71871d71b71c7e839671e23b38335a3e712e3af39f1b21cb3ae3f804e2793670140000147c97cb035, 0xb30cc7314277c93e64062410140003e07517e276a3dd7e30140140007c77e40147527644293c975a7666f67e575875c6f975d76f6fc75e7676fd7607686fe76204b0140007bc76377406442c42d03037d37e06504b0007bd03004b3fd030000, 0x7567573e075174f7c27c34213d23d32203d20007bf3f242204c4244211e64210004254221e64220007ba7bc7157577147570007ba7567560007bf3f239739876a04c7d94250cd76a0004244210cd76a0007bc7537530003e075176a3dd7e2014, 0x74f16b3800cc0b33a475300036a3590e90b93693dd74e0d274f0007bc37d72f36e74e0007bd76174d0007ba75b74c0007ba12d74b00042c42d4214240007bc37d37e0654210007533d276a7543d200075374b3f27bf09e76a74c74d75574e, 0x14e4010003bf09e16b6ff7007013e63f837c0677543693e53f70d235e1333d87021e67034017043e60002793db04c4040312403bb3c74051e87540007540b935e1d03d87011cb7010003693e53f77544063c81eb1cb3d875400023c151417754, 0x9e13316b3586fe4016ff00074c75875d75e75f76074d4017d042c42d06540100074c75875d75e75f3b97c57c66f56f66f96fc6fd76074d09e42475371e74b7dd3bf0cc0b33e636a3590e90b93dd36937b3f70d206742840604c23c3b13fa417, 0x3851e61cd3e37020003fa3db23e70100039e7313fe3963891513693582410b83f81ca3c97c37d27277000003f27bf09e3593d27c70b30cc3df3a47310e34293c94246f674b16b6f96fc6fd6ff6fe3e635d3e600075275a4293f27bf35935e424, 0x3b63b70e41323593d01707040007bc3bf35f37d03316b06435939c39d1160e93853d02207030003f236635935e7bf09e70004e39e3d23963891511e53693587d63c97c32411160b83e87277167d271a71871d71b12e7014213dc40e0d12ad3af, 0x7347301cb2203d47540003a13e73c97d87233f83f012e2793b73ec1b27dc3677000000143f27bf3d235935e09e3e636670004e70271e23b0337043fa1e50677c33ef7270140003f236b3a404e3890333fa42106742e4303cf703704704000380, 0x4187d22ad2403b840c3ed7dc16c0193a91ce3a90003a13c97540b975539f75612e7560004104187d23b83821507560007d67d73c97007d271e3f04107557000001d00b92413877550003a135a3e77007540b93f63822791b23e136704e700000, 0x7d03c501470023b7563a93af7574104187d21503e73a90007cb1514162401503aa7570000157c93574237d84270cc3dd3fc41b7d07d67d73a13c501470023b7563c93e871671a71871d71c12e7213a97cb3a90007d67d73c97d872323b7db410, 0x7c76f53570157c94277357363887e47cb4003c50003993f17350323977c77366f53c93a13570157c94277cf0cc6f736839d39c3a91cb3c50e90e86fa3a27d140d1b27ca35640c7dc0320003570157c94237d84270cc7d67d73a13c93dd3fc41b, 0xce3f40000323997c73c50686f53a93c50007c73f13996f53c935741b3c57547c83f53f43a27c10697221cc3703d309e0683567d11b27d23e70680007357363997c76f53570157c94270cc39e3f11167cc7347302203d43871cb7e441b000399, 0x71e41d7340e50d041c73500038339b38d11638238c1337340003993576f57c711636204f2e73770b57d33767220007ba73b70000039741323c0b438f38f00003239a39b7cc6fa0003987be7d93f43f542541b0007c93973980cd3f500039b39a, 0x7c739a39b11636205042b7224257357350003fc3993576f57c739a39b7cc1163620503f13bd4281e57357cb3fd3ca7d042973500039a3883fd1cb7d07da7d27343d70e72203ca3ca0003fc3993576f57c739a39b11636205042838e40a4177d0, 0x7be4252e773b00070e70d70e00070a75775700070b70c7570007ba7097560007ba7087060007bc7057067050003bd3fc73775d7733c93573f27bf35935e09e1333697277d271e40f73b0007d77367d67397370007bc7377360003fc3993576f5, 0x3de3fd7cb41776323b3847247740007bc7707700007c76f66f96fb75e76f75f75c76476676a0003c935775f3d275e7610007d870539839a39b70611675636275705070e7be4252e775b0003fc73b7d870539839a39b70611675636275705070e, 0x3ca3ca0003f17cc1d01cb3d83cb7d04127c90504234271e573b0007c77370143f13997ce6f53883573dd7c81d01cb3d43d40003fc3bd73573b75b7c77377616f676a6f97706fb6fc42975e6fd7607626ff7d07747693887317cb4176ff0001eb, 0x39a39b11636273c7003973997353ca7ce70f3886ff1cb73b7113dd7130507223b73b64031503ca0007bd7127110007bd7116ff0006ff3d47d870539839a39b70611675636203538841b70e7573f142b7cc73b1cb3dd0507223fd4287d01e53cb, 0x41b3f16fa38f7d573b3a476b3823831337653fd7c905042773b0003c56fa3f11cb7d842b03241b38f7d539b39a3991e57127353d876b0d01d03ac7d41323ab73b0003d93d71cb73500039a7d87347dd7120003c57d842b03241b3f16fa38f7d5, 0x2691a275b76100008526019646775b0007bd0850850007bd08f08f0003c503239a39b1163623993ca0697d842b41b3f16fa38f7d50507220e573c00041b39b39a7d842841d1e50e573441c0d00e50003c503239a39b1163623993ca0697d842b, 0x39a3993ca3167d10e773473b3887ce7cb41721b3132a96e46e50002963022095776e40006e36e46e53546e30006eb6ec6ed3556eb0007bb31f33e34662f7c800076b76a32e62a6b133d6e634132263b7c100078b62676b00079d63a76a00008f, 0x7ca3206e87d30000323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b3887ce7cb4172162a53105747ca00064e64f3256ed0006213c56fa3993f176163576a7c134d7c86eb6e36e533d6dd6ec0000323c57d842b41b3f16fa38f7d5, 0x990001b11ae6f11b100003273b3887ce3997cb4173c53f16fa38f2903ca39a39b1163620697d842b41b7d50e53f441c3167d12fc0e773420116d3b135209d1b16424682766eb3356f03516d830a29f2115737e400062e6203347e30006e36a9, 0x7d37e333533e4687e76e26e67ca4680007e46ea32033f6387e70003413226367e40006ed3c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b17e46483351b16f12760994684680007bd099, 0x7c18d32f25862f2691a208f4657d30007bd07c07c0003323c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b67d10e773416d3b17ce7cb41708519632f6b36b27b132e2012fc29064e64f6ed631, 0x3ca3167d17e80327d841b3f16fa38f7d539a0e773473b3887ce7cb4176d07eb3446ed7ec1f127e2012fc29056b7ed0006b278b6ed6267ea32f7ec0006d07ea3447eb00063562f7e97ea00062e6343527e90002ec64e2f07e80003c56fa3993f1, 0x2767e824b5c23085c15762365c200021129f30a5767ef0000323c539a39b1163623993ca0697d842b41b3f16fa38f7d50e53f441c16d3a07d473b3887653163ce1323ab2613b63b16ec4687d37ee6b27ee00076a32e63e7ed7ee0003c542b399, 0x21409276b1a620129075b5892364680006d76d63537f00006d27b464e6ed6d10323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b39b1163620693ce3887ce7cb41776563562f76a7eb3052962097ef6d66d72143526486e56f164c, 0x6b55890007bb2492490007bd7bb06d06d0007ee6d74684680003320323c539a39b1163623993ca0697d842b41b3f16fa38f7d50e53f441c16d3a07d473b3887653163ce1323ab2617ce7cb41723f3b67d10e77342203b13775c27f06d64686a0, 0x4b74b70006d46d53537f40002963022096956960001f82852f357069500069469569632d6940007bb3187f300017606d24908526019645e7f20003c56fa3993f132e5896b27ee7f100017606d24925818d07c45d7ee0007bb17617600032e332, 0x3993ca3167d10e773420973b3887ce7cb4172967f36947b26966d36567f67f60007f36943c56fa3f124939906d0327d842b41b38f7d539a3ca3167d10e773473b3887ce7cb4177ef6957f569a64131d7f60003f16d17f408f2694b77f50007bc, 0x30573b3887653ce1323b616d3b17f717606d0e77340667ce7cb4172962097ef6d77f00931a64717f17f965662269731b7fa0002097f87f90002963026957ef6567f800017606d24908f2691a245f7f70003c57d803242b41b3f16fa38f7d539a, 0x31d7fb0003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b13443046d06cd7f17f666e7f77fa6d13040003c503239a39b1163623993ca0697d842b41b3f16fa38f7d50e53f441c3167d1, 0x6c96ca6cb3446c90003c503239a39b1163623993ca0697d842b41b3f16fa38f7d50e53f441c3167d130516d3b173b3887653ce1323b63047fc7f17f666e7fa7fe0007ba35f35a12d7fd0003c56fa3993f16d17f766e7f47fb7fc00062e66d, 0x8010787a70007bd0780780000931a646980100015a11e13a56f8000007ba13a13a0007ba11e11e0007ba15a15a00021129f30a5717ff0003c56fa3993f16697ee7a86647a70006c979d79f6716ca7a17a57a36cb0007bb7a76ca0007bc4b54b5, 0x61e65231b8040002902fc20132e8026798030002f31f828556f8020003f13993c56fa7d842b03241b38f7d539a39b11673b3887653623ca0690e53f441c3163ce1323b616d3b17f717606d7d10e77347ce7cb4177a71f82f32857ff8006d769f, 0xc64454e00fb5610007ba14214200006605c30c4a480600006659905c30c4a47f80002051fd6b77ee6ed63433b7f86356cf32f5610001271dc5665612bf12700012280580500013e15d5708050007ba15d15d0007ba13e13e0007ba122122000, 0x8007ff8051276220691333ce1323b67fd5616b92056a40931a649606b4694881171270007bb11711700019171e3160691333ce1323b61e57d166d5617f96792f31f82857ff6228051277f82f780657159d1421d85668043537f06a26d86bf08f, 0x6e33464966e63201270006e76ea33d4960003167d180371e0691333ce1323b67f96cf12733c6b96b77ee32f6ed63562f7e91270003167d18037f96792f31f82857ff62266d8043531276a207f12700066d71e1e53167d18037f96792f32851f8, 0x2858007ff6227f88016a46d87ee3536b780433c69500008007f6b97f800069a7f37a86697ee69500079d79f6707a07a156100071e3160691333ce1323b67d166d8031276d17f408f7f72691a264e64f6ed7e963575b6cf29630220969565c33d, 0x62131808400071e3160691333ce1323b61e53a47fd0663767d13f166d65a1276c962b6395616ed17a0707a32497f27a56cc6ca6952902fc20180269a6796927a83322613417ee4b56ad07b0848034a66e32160700007bb31f8030006952f31f8, 0x68a67067969233d80600071e3160691333ce1323b67d13f166d07079d6d37b17b77b26b37b56b41277b66d27f77616353183526eb6f121b3132a932667929630220957707000032733634d6553180007bb08432f62f66e3181270007bb655, 0x49633b3206f26de65832a7a40001277e963532f33e79e79e00065b18024e07376b79e80764e6c932e62a6b133d3226e679e00077779d6d379e7b27a407324e1806b480779e0000852601964628070007bd0730730007bb7847840007bb783783, 0x736976983191b900023f80847546413a24f1b922a5821b900069411b1804976983198080007bd0940940007776ed7ea64f64e69479e63d31b69707318024e80779e00063429632e30220933d6e979e6b733c33a7a47c86d169f7ef79e0006b1, 0x47147100066d65a79e33d6e96e18036b16e233b79e0006cf6c77f26c866e35279e00032e3356cf6c77f26c866e35258200069477777977b77d77e77f78078178378464e64f6ed63479e6cf78532e33d6b76ac7f820533c33a7a42700941a81b9, 0x18d07c46158200061d78b1b900071e3160691333ce1323b61e53a416d0663767d13f166d65a07077769477967068a77b77d77e77f8061b906d2491767f37f569758279e21b3132a934c6e46cf7f266e4717f70700006d76306d60931a631b353, 0x1917ee2587ec6cf6742963022097f969661d7ef6870931a64652697f06ba47f3320700006b56b633c79e0006b278b69480661d6606976986707ee65064e3196700006b278b6606977ee31b64e6700006b278b7f307318024e62658261d000258, 0x3c503265b66532431a0703760003f139b39a7cc38f42b39811636206941b3977d866d65a3fd7cb03576541771e0e50ce72241c4003160667d13760e70b57343833823771e513316d3a43ce23f3c11323c03b60701b978b6b278d67078e79e080, 0x69969a1fb3c10003047fe79d63979f6c90323c539a39b1163623993ca0697d842b41b3f16fa38f7d50e53f441c16d3b173b3887653163ce1323b67fc06d7d10e77fd73422006666e6717f77a06cb7a707b3322014893767ee7a86513760003ca, 0x7fe6c979d79f6cd6394b53767f37fb31d6943c169a5610707a02f32857a33247a56ca07b6951bc6b87ee0700006b96b13303416ad1bc0003c57d842b3f16fa38f80003273b3887ce3997cb41707b2901bc45d07b0001bc2fc56f1bc0006941f8, 0x6cd30407b4b56390415a72ef61e7f07f76d866e3537fb0700007bb1d107b0000323c539a39b1163623993ca0697d842b41b3f16fa38f7d50e53f441c16d3b173b3887653163ce1323b63047fc17624906d7d43ab7d10e77fd7343777ce7cb417, 0x1763c56fa3f124939906d1ae2760994601d100039903273b3887cb3c539a39b1167653623ca0693f57d842b41b3f16fa38f7d50e53f441c3163ce22016d3a07ce4177d41323ab23f3c03b63b17d137726130533246806d2497f17f207079d, 0x7d842b41b38f7d539a3ca3167d10e773473b39b1163620693ce3887657f37fb6947b23c16d37f537666f69a34c32c6f13760006eb0323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b3887ce7cb4172f32853267ff6f16c1352376, 0x3239a39b11673b3887653623993ca0693163ce42b41b3f16fa38f7d57d10e77347f33c16947fc7ce7cb41746831d6eb69a1d12f32856c86ee7ff32a6c17f77f067f4680007f331d69469a3266c81d13764680006eb3c56fa3f124939906d032, 0x4177d47653163ce1323ab23f3b67d10e77342203b106606d2491767f23046c13766c00931a67f747145f7f06d66972362141f82855854680007fc7f369446863447f4896c81d137637600032634c66f4890006eb1d16ee6ef35547f0003c57d8, 0x7653ca0697d842b41b3f16fa38f7d50e53f441c3163ce22016d3a07ce4177d41323ab23f3c03b63b106647149d11b47f0000931a647747100066f0323c539a39b1163623993ca0697d842b41b3f16fa38f7d50e53f441c16d3a073b3887ce7cb, 0x3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b11960853a07ce7cb4177d43ab23f7d10e77fd7342201a647f75b07301e23649d5851f847f00069769831949d0003c503239a39b11636239909373b3887cb, 0x77779d6d37b17b77b26b36b41274b50003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b17d43776d27f06d67b421409264f64e31b67f47f68318007324e80747f0003c57d842b03241b, 0x6d77614b56216ed7e30700003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b67d10e773416d3b17ce7cb41747f7614b56216d864e7d335331b6b26832012fc29080269418007324e807585000, 0x6e56f23516d86d60931a62694656950003c56fa3993f16d77e362f1a208f2694656700006ce6cf3445850003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0693f50e53f441c3163ce1323b616d3b107066f6304687ed585, 0x7226e563562f5c26f134d07000032e5896253347220006ed3c503239a39b1163623993ca0697d842b41b3f16fa38f7d50e53f441c3167d13050e773420973b3887ce7cb4172967653ce1323b616d3b132e5891b96b26257ef07c18d25833b649, 0x3887ce7cb41730a29f2115737220007ae6376950003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0693f50e53f441c3163ce1323b67d43ab16d3b13a00706b46c95857b77f158932e2616ed6b207c18d258670695634648, 0x41b7d539a0e773420132e6c979d79f62b6cc69577c7227f275b7798027a17a37a56ca77b6827a06ec7d37a70007aa7ac7a00007a87ab7a977b00077977b7790007bb7ad75b0000323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b, 0x63066f3c56fa3993f16c10846d87f26ed64e7e331b35366b7ac0006947773c56fa3993f17f71a208f26964f64e49d0737aa7ab00024e1804637aa00066b62c31b7a900003273b3887ce3997cb4173c53f16fa38f2903ca3167d142b2fc7d8, 0x67e7f37ad0003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b67d10e773416d3b17d43777ce7cb41766f6308027776947a97f07ab6c10846d87ac3536cf6ce7e308819a6ed17a06d24945e7ac, 0x4677cc0003c56fa3993f10737aa8070004b56427ed0003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b17d437706d2491767f37f766e7f26cf6ce08819a45e7cc0006d17776947ab642, 0x7652203626fa3993f17f77616ed6d07ea20c08849a80900069969a32d8080006d13c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b17d43777cc7ed1a208f26980767a7616cf6ce08819a, 0x80b7ac0003c57d803239a39b11673b3887653623993ca06942b41b3f16fa38f7d50e53f441c3163ce7d10e77347f33c12200667d437780869a07780b80b00066b80a20c08849a80b00031d7fb63432c34f6c580a0000323c539a39b11673b388]
private def sub_c_0_1 : List Nat := [0x7bc4b14b10003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b67d10e773416d3b10667d43777ce7cb4172012fc2907a77ac7226d17ad8027cc7b23c180869a6996756d30768096427f26d066e, 0x11673b3887653623993ca0693f542b41b3f16fa38f7d50e53f441c3163ce7d10e77343c16b27fd7d43777ce7cb41706d2491767ee6556b679e6b562525b1002ff31d4b169a03c0212f32855db80551645e0bd0790786730bd0007bd03c03c000, 0x1163623993ca0693f57d842b41b3f16fa38f7d50e53f441c0bd6ed62662f6257d33341006cf5160006c90323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b3887ce7cb41769467269680810000078b78d69478e3c57d803239a39b, 0x2584655160006b278b1b90323c57d842b41b3f16fa38f7d539a39b1163623993ca0693f50e53f441c3167d10e773473b3887ce7cb41751661d12708466e6c97ee64f6ed64e49d6253346cf2962093026967ef6875160006b278b3c503239a39b, 0x3ce1323b67d43ab16d3b13a06ed62662507c18d25880c1a680d32f6ba7f009346526c80e0006ed63576a3523366486f16e534c63e66f7f07a980d0006d77e363533633b6eb6f134c80c0006b278b3c56fa3993f15167f71a208f26962607c18d, 0x6d18107ef8100006d76d60931a635321445f58c23681000078b3c56fa3993f16b27ee79e6251b96ba66a7f061d65b8033246e36e934580f0006b278b1b93c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c316, 0x3b63b180e06d2491767ee6b525b4b180f7f20786cc45e12313e15d8104b10003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b117624906d3a07ce7cb4177d43ab23f7d10e77342207f7, 0x6ed62662f62533432f6396cf6ba2962093027f07ef0bd0006b23c56fa3993f17ee0bd0840bd0007ac6b278b39903273b3887cb3c539a39b1167653623ca0697d842b41b3f16fa38f7d50e53f441c3163ce22016d3a07ce4177d41323ab23f3c0, 0x7a96875160003c503239a39b1163626fa3993f10931a62694654b10003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0693f50e53f441c3163ce1323b67d43ab7d10e773416d3b13a07ce7cb4177ac1b978b6b25164b10bd, 0x6552547ee6b232e6b87f819145d1c10003c56fa3f151680e7f062f6ba2605160000323c539a39b1163623993ca0697d842b41b3f16fa38f7d50e53f441c16d3b173b3887653163ce1323b678b6266ed6b207c18d6707d34b11006d864561d353, 0x7d10e773473b3887ce7cb4172962093028102320000323c539a39b1163623993ca0697d842b41b3f16fa38f7d50e53f441c16d3a07d473b3887653163ce1323ab2617d10e77341c17ce7cb4172323b63b117624906d3777f26c91003027f3810, 0x3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b67d43ab16d3b17a725578b6b25161c17ee6cc79e2326256d866e6be31d3536542320000323c57d842b41b3f16fa38f7d539a39b1163623993ca0690e53f441c316, 0x5856ce3c56fa3993f16eb6c26c46707a76bd6307ee7f780e08480f0006727ac80e00080831b7ac0006b23356b86b73337a70003c56fa3993f134c3506d16d47f76700001d812220c5286cf1be51600066f6307f07a92550003c57d842b03241b, 0x6ef3152773554ba64804a2ef5a91c90007bd04a04a0007bc4ba4ba0001763c56fa3f124939903273b3887cb3c07ce41738f2a967058e1c91c90000323c541b7d83f11e312b1c952a1c90007ba12b12b00066f6301ef31b58449a01e8100006cf, 0x3273b3887ce7cb4173f16fa38f2907d841b7d539a0e77342016e36ab3433426ea2162a53105743150001d13c56fa3f124939906d03273b3887ce7cb41723f39a39b1167653623ca0693f57d842b41b38f7d50e53f441c3163ce2207d11c96ee, 0x80f1d18101c963680e3157f365565b7f78033436d16e36e93451c10000323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b3887ce7cb4173347ee6b26b83152012902fc8036e27ca3226e63150006b23993ca3167d13c542b6b82fc, 0x5842851c900039903273b3887cb3c539a39b1167653623ca0693f57d842b41b3f16fa38f7d50e53f441c3163ce22016d3a07ce4177d41323ab23f3c007b3b63b117624906d7d10e77fd7340667f22311c16b46c96ce5856cf5167b708919a46f, 0x697d842b41b3f16fa38f7d50e53f441c16d3a073b3887ce7cb4177d47653163ce1323ab23f3b67d10e77342203b106606d7f76c17f22311c16cf6ce20c08948e31b80e7f36971c91f81c100003273b3887ce3997cb4173c53f16fa38f31b697, 0x41723f3c039711707b5a92762776c258e0a913e43227700056e5da07b48e0000323c539a39b11673b3887652206fa3f12602316cf6ce58420c46f0004b562162f6d86ed3537e33150003c53f50700bd23263066f25503239a39b1163623993ca, 0x24b0f07ea08820c34448e01b27759243f48d15d0a90c409908e6c248c4ba4843507f05661dd2770001251a26d14ba0007ba12512500039903273b3887cb3c539a39b1167653623ca0693f57d842b41b3f16fa38f7d50e53f441c3163ce2207ce, 0x21b3132a96e463e27727e1f12ec56e21b0003c57d842b3f16fa38f03273b3887ce3997cb4173ca39a39b1163620693f541b7d50e53f441c3167d10e773476a6e463e6d062f6357653ce2203a023f3c01e57fd3b10667d437739764e64f6ed2f0, 0xa94f458e0007bb0ba0ba0003c57d83f12091be2776c41ae5840000323c541b7d81e542b3f16fa38f7d52091d812256827700076a0323c57d842b41b3f16fa38f7d539a39b1163623993ca0693f50e53f441c3167d10e773473b3887ce7cb417, 0x7d10e773473b3ce38876539748e5da12b0ba58e6b47b76ed7ea67020920c6d080f00076a0323c541b7d842b3f16fa38f7d539a39b1163623993ca0690e53f441c3167d10e77341e573b4f459330215d6d05680c467000073b3c53970323f11be, 0x3c07d10e77341e539780f16827759367030215d09f0ba6d05680c44e20e25ec0f064f78b7b17b72f72bf6b36b45a62535ec0007bb09f09f0007ba16816800076a0323c57d842b41b3f16fa38f7d539a39b1163623993ca0693f50e53f441c316, 0x1e53b10667d437773b3883975ec02f14a23a27759367030215d09f0ba6d05685a90c40414e20e24853445857ec2f72bf28e5d702f00076a39903273b3887cb3c539a39b1167653623ca0693f57d842b41b3f16fa38f7d50e53f441c3163ce220, 0x3ca3c503239a39b1163620697d842b41b3f16fa38f7d50e53f441c3167d173b3887ce7cb41759330263e27e64e64f0f058e6706c41ae0e200076a6350323c541b7d842b3f16fa38f7d539a39b1163623993ca0693f50e53f441c3167d10e7734, 0x21b58462f02f7e863e29630226163b2ef0d464c58e3526b46447b77ef64102f0003c53f503239a39b1163623993ca0697d842b41b3f16fa38f7d50e53f43b141c3167d10e773473b3887cb7653ce2203c063576a58402f0e202f00076a635399, 0x2761f16f16f06ed35209d35521e7ea62033b33a76b6b932e6d00883444ab02f0007bb1b30e20003c53f503239a39b1163623993ca0697d842b41b3f16fa38f7d50e53f43b141c3167d10e773473b3887cb7653ce2203a07ce41723f3c063576a, 0x33376b6b92c32fc60d09d00076a62f63539903273b3887cb3c539a39b1167653623ca0693f57d842b41b3f16fa38f7d50e53f441c3163ce22016d3a07ce4177d41323ab23f3c07d10e77341e53b63b106637721b5841b102f1170e207b52a554, 0x3773887ce7cb4177653976d063e5167e81f164e64f6ed0f07ea08809d6f127634d0990ca4606d144801b2d90a95126bd29e30a5d909d0007ea62f6353993ca3c503239a39b1163620697d842b41b3f16fa38f7d50e53f441c3167d135262033b, 0x7d539a39b1163623993ca06973b3887cf3f50e53f441c3167d10e77347ce7cb4176412d97ef5b76d726914a00007b3f10e20323c541b7d81e376a62f63539a39b1163623993ca0693f542b6fa38f7d50e53f441c3167d10e77fd73473b3ce7d4, 0x64c1b314a0003c57d803239a39b1163623993ca0693f542b41b3f16fa38f7d50e53f441c3167d10e77fd73473b3887653ce2207ce7cb4173976f127634d0990ca4606d101b7ef5127f06d76d629e21458c1b30000323c57d842b41b3f16fa38f, 0x39b1167653623ca0697cf3f57d842b41b3f16fa38f7d50e53f441c3163ce2207ce41723f3c07d10e77341e51170e207b09d29620930226114a78b7b11f12c332e6b354d62a18d09d00063b62f63503273b3887cf3c539b39a64f6ed0f014a352, 0x7bb03603600076a62f63539903273b3887cb3c539a39b1167653623ca0693163ce2207ce41723f3c07d842b41b3f16fa38f7d57d10e773429620930226159363b7e82ef0d464c58e3526b46447b77ef6410d400076a39903273b3887cb3c539a, 0x3239a39b1163623993ca0693f57d841b3f16fa38f7d50e53f441c3167d10d463e7e86d01e362f63573b3887cb7653ce2207ce41723f3c07d437764e64f6ed24b0f07ea58e20c3440886c434d0996d16ba6bd48d2d926c30d0365a814a0007bd, 0x2f76a6353997cb3c539a39b1167653623ca0693f57d842b41b3f16fa38f7d50e53f441c3163ce22016d3a07ce4177d41323ab23f3c03b63b17d13971b109d0d463e7e814a78b7b17b72c36b36b42531be58e59309f0ba2f75a609d0003c542b, 0x3f16fa38f7d50e53f441c3167d173b3887ce7cb4170e773476a6e463e7e86d062f6351e57fd3b13ce0667d437776556e01b27e64e64f6ed0f07ea58e20c3440885934f448d15d0c409908e6c248c4ba4843506bd5661dd0c400003273b3887cf, 0x9308f08e6d76d134c6f06f132c35521e66d34420c0884ab21b0006eb1a61a26d76d134c6f06f109c32c35521e66d34420c0884ab1b300031b1ef67649a0d407314a0006726ce6cf3440d40003c542b03239a39b1163623993ca0693f57d841b, 0x16d3b16d11b91a22692c35345b35a615c1b30006d03c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b67d10e773422016d3b10667d437714a67566f67a34c0733271b321b6d17aa26914a0006eb, 0x37702f1e309d3132a96e46d063e7e80c41170e207b1f151664e6ed7ea3440887a714a2531b334c66f31b3261ef67649a69407309d0003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0697cf3f50e53f441c3163ce1323b6, 0x25566f6307a91c13157ab1f828531764e31b46f63509d34d6eb0c400076a62f63539903273b3887cb3c539a39b1167653623ca0697cf3f57d842b41b3f16fa38f7d50e53f441c3163ce22016d3a07ce4177d41323ab23f3c03b67d10e7734066, 0x77779d6d37b14b57a67b26b36d27d32697611a208f62a31767a7aa07314a0000323c539a39b1163623993ca0697d842b41b3f16fa38f7d573b3887cf3f50e53f441c16d3a07ce7cb4177d47653163ce1323ab23f3b67d10e77343b10700bd232, 0x41b3f16fa38f7d539a39b11673b3887653623993ca0697cf3f50e53f441c3163ce1323b67d10e773416d3b17d43777ce7cb4176d06c17f77ab1a208f2696351b31f82f328534d0888056eb46709d1e30007ea6cf6ed14a1b30003c56fa3993f1, 0x62231b1f10006c96b47b73c56fa3f124939906d03239a39b11673b3887652207ce7cb41736238f42b7d86d17f57f766d1ef67e7ee6966b76b869b7f833c20532d0761fb4971ef0003c56fa3993f16bc7fb7f76551ef0000c46563c57d842b032, 0x7cb4177ee6b76b833c7f819146a1f16cc66e7f36946646966d03763331f10003c56fa3993f17ee6b80327d842b41b38f7d539a3ca3167d10e773473b39b1163620693ce0663887ce7cb4177f23346c96cf2962091003027f31ef7f97ef697656, 0x7cf3f50e53f441c3163ce1323b67d10e773416d3b17ce7cb4176cc1e36966947ab08462f1f11e30003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b117606d7d10e77340667d43777ce, 0x6226567a97f03c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b16947ab0843151f11fb0000c46226567a97f03c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca069, 0x3623993ca0690e53f441c3167d10e773416d3b17d437773b3887ce7cb4177f819133a6a26b77ef2586420931a626946521e0003c57d86c920903273b3887ce3997cb4173f16fa38f29642b6d166a7ef7f969f49d07c18d25818007324e46121b, 0x7324e58223a0003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b67d10e773416d3b17ce7cb41735121e6b807c18d2584b16426d87ef21e0003510323c57d842b41b3f16fa38f7d539a39b116, 0x7cb4172967653ce1323b616d3b121b21e23a6b833b6496f26e521e00064f64e3c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b67d10e773416d3b17ce7cb41707c18d2584b16427f969449d180, 0x3993ca3c503239a39b1163620697d842b41b3f16fa38f7d50e53f441c3167d16b262532f3346c96346cf21e3022760006c96b47b764f64e3c57d803242b41b3f16fa38f7d539a39b1163623993ca0690e53f441c3167d10e773420973b3887ce, 0x24b28e30d48d16230c05c48448d0007ba16216200073b3c503239a39b1163623993ca0693f15bf5961c348d00011707b30d52830d0003c56fa03241b3f13346b862518d2582bf52730d0006ba6bd30c26c5bf28e00062a6293342770006ed7e3, 0x39b1163623ca06642b16230c05c48405c00062f62132f6c93f13c56fa2584b56ed7e364e7ed39903273b3887cb39a39b1167653623ca0693f57d842b41b38f7d50e53f441c3163ce2203a07ce41723f3c03b17d106630215d2f76cf2770897e8, 0x3623990693f57d842b41b3f16fa38f7d50e53f441c16d7d473b3887653163ce1323ab3b60bd4b562162f27648d32f6c96ed7e364e7ed7cb2203a07ce41723f3c07d10e77343b127708919a7e824b30d05c5965c11c62146d805c0003c503239a, 0x33a6496f234c05c0006d86566223538041c60003c53f50bd4b562162f2766ed7e37d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b67d43ab16d32f48d05c6346cf21e05c0003ca3c503239a39b116, 0x24939906d3ca03239a39b1163620697d842b41b38f7d50e53f441c3167d17d437773b3887ce7cb4176cc21e6d080b2f328580537608845e30d0003993ca3167d13c542b3027f621e0004b50bd7ed6ed62162f7e305c6b76b833c3341c663433b, 0x3b126076105c05c0000bd3c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0693f50e53f441c3163ce1323b67d10e773416d3b17d437705c06d2491761f16550846943c130d7f21006ce6cf08819a45e05c0001763c56fa3f1, 0x2f328531705c6c96968056cf6ce08926030d7f71a208f26964e46731b46f05c0003c56fa3993f16a43157ee30d0006b76b83332600003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0693f50e53f441c3163ce1323b616d, 0x3993ca3167d10e773473b3887ce7cb4176c95856961e30000c46226560323c539a39b1163623993ca0697d842b41b3f16fa38f7d573b3887cf3f50e53f441c16d3a07ce7cb4177d47653163ce1323ab23f3b67d10e77343b17a97f01e31fb1f8, 0x41c3163ce1323b616d3b16d04683441b31b300065648d48d0007f062280448d0000323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b3887ce7cb4177f77ab3176ed1e37617eb76a6963760000323c57d842b41b3f16fa38f7d539a, 0x7ee3306b91b30003990323c539a39b42b1163623ca0697d841b3f16fa38f7d50e53f47d473b38876541c3163ce1323ab16d3a02617fe5c24ab0005851b31b30003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f4, 0x6fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b17f247f26100069f48d3c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b67d43ab16d3b13a01b32614ab5c26cd, 0x3241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b10667d43773766d26d17f06d66d77b40921a61b32616c958566a1e347f21e7fa1e300064f64e49d31b18007347a47f0006d73c57d842b03241b3f1, 0x3163ce2200667d43777f833c2054a421e0001e36a44b56226563c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b67d10e773416d3b169f1b37ee26164f64e58521b3051b30006226563c57d842b, 0x6fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b17d437731562f6ed7e321409221e7d36c958523a1b30006b76b821e21e0000323c539a39b11673b3887653623993ca0697d842b41b3f16fa38f7d50e53f441c, 0x38f7d539a39b11673b3887653623993ca0697cf3f50e53f441c3163ce1323b616d3b10667d43770c465662205c1e36d86a41b306d1767ee6b76b807f19133c46a80431b6583223476ac6ea80305c0001b31e36a46d84b53c57d842b03241b3f1, 0x39b1163623993ca0697d842b41b3f16fa38f7d50e53f441c3167d15853056c916d3b173b3887653ce1323b67f17f60e77342097ce7cb4172960667d43771ef7ef7f97fa69769865532d7ee66d6b76b81c633c0c40003c57d842b03241b3f16fa, 0x3ce1323b67d10e773416d3b17ce7cb4171f10c466e3047f37fc6943c166429f2112f328557130a1ef0003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b17f23340c40c40003c503239a, 0x3993ca3167d10e773473b3887ce7cb4176d17ef6566227f07a92610006b76b833c31662e66d3252ef31a5c46581f123a0003473496ea6ac8031f10006b83c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c316, 0x16d3b117624906d3ab3a07d106619146a1ef7f78016d169c30a26c23a2603346d06cd30426107f0000323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b3887ce7cb4172962093022612610000323c57d842b41b3f16fa38f7d539a, 0x41c3163ce1323b616d3b16b76b833c07f1ef7f70846a06578036ad6b134907f0006d16517f365b8036e36ac3451ef0006b76b833c3990323c539a39b42b1163623ca0697d841b3f16fa38f7d50e53f47d437707f73b38876541c3163ce1323b6, 0x32468d2610006556b93c56fa3993f16b123a3496d46a034533c6e735465a31d62932262c3303416d05857f22490006554b56ad6e633c3457f464165431d23a0003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f4, 0x41c3163ce2200667d43778036e33456e96e834b3240982193546207f833c2054a609800003273b3887ce3997cb4173c539a39b1167653f16fa38f42b7d80846556943c12498036e32612ef34565c2f32857ff2490004b57f46412ef00080331d, 0x3887653623993ca0690e53f441c3163ce1323b67d10e773416d3b17ce7cb41707f7ee6b92497f76d109865b6b17f33456943c16e634967f8082f52857ff07f0000323c539a39b11673b3887653623993ca0697d842b41b3f16fa38f7d50e53f4, 0x79d63a6ed32f6396b83343760006e76e632030500003273b3887ce3997cb4173c53f16fa38f42b7d877779d0987f924900062a6b13456e634932264e62c79d34109814a0007b714a6b40980003c57d842b03241b3f16fa38f7d539a39b11673b, 0x6d13c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b67d10e773416d3b10667d43777ce7cb4172962097f97ef69449d65662269f6d67f06d718007331b1270921a647a47a0006c937646a000, 0x3206586de31b32967947a0003993ca3c503239a39b1163620697d842b41b3f16fa38f7d50e53f441c3167d116d3b10e773473b3887653ce1323b624964e64f7ce7cb4177f93027ab47a21b21b0006d27b464e64f6ed47a63a63932f3346b847a, 0x1f87ff14a0003c56fa3993f169449d18007324e61d58247a6b824e0006b37b16ed47a33463563e6d062f33b3443336486b73356f134d65132767a67631b47a0006b37b16ed64f63d63433b64947a6b73356e26f23223556de47a00033c33a6df, 0x1d0003c56fa3993f121b25807c46518d24e0006b847a21b00007f3c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b67d10e773416d3b17ce7cb41714a24964f64e30534565c46a21b24e2f3285, 0x26901d06c64f64e62b30569633d65c01d00079d7b17b76b36b46ec7d306c00001d79d09801d0001b903273b3887ce3997cb41723f3c539a39b1167652203f16fa38f7d864f64e30524e62a65b6b132224b8072162a54b73c17ac06c5874a101d, 0x39a3993ca3167d10e773473b3887ce7cb41706c62b69633d65c06c00007f3c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b67d43ab7d10e77fd73416d3b13a00667ce7cb41714a6d17ad1a208f, 0x3163ce1323b61a27d437714a6b86647f81918077cc4b167a25414a0003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b125807c18d4b114a0007ad6d10323c57d842b41b3f16fa38f7d5, 0x3993ca0697d842b41b3f16fa38f7d50e53f441c16d3b173b3887653163ce1323b66e306c6d126908f1a214a62a6693228077ac68c14a0003f13c56fa6d126939908f03239a39b1163623ca0697d842b41b38f7d50e53f441c16d3b173b388765, 0x14a79d09806c0006d13466e30323c539a39b1163623993ca0697d842b41b3f16fa38f7d50e53f441c16d3b173b3887653163ce1323b67ad7d10e77347ce7cb4176ed64e64134b6e92162a531014a2f32851f857214a0003c503239a39b116362, 0x7d539a3993ca3167d10e773421173b3887ce7cb41729f30a6e33456e96e834b62e34334276a6d03022962095760980003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0690e53f441c3163ce1323b616d3b16d13466e306c, 0x24e33e6cf3333346b947f00062e62026033380c6b931f0006d06ce33e24e0000323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b3887ce7cb4173022962095762090007bb31f6c979d63a33e14a0000323c57d842b41b3f16fa38f, 0x20c08864848409d09d00003273b3887ce3997cb41723f6d14a64844677f026c48400063b76a03273b3887ce3997cb4173c539a39b1163623ca0693f16fa38f42b7d813e15d7ef5938104a60006ed34624e31f47f7ea7eb26033380d6b94a4000, 0x1c91f809d0003c503239a39b1163623996686690771844714840003c503273b3887cf3f539a39b1163623993ca0697d842b41b3f16fa38f7d50e53f441c16d3b11a60936ed7d47653163ce1323ab7d10e77fd7342203a00663776357ea7eb352, 0xe53f441c16d3a07ce7cb4177d47653163ce1323ab23f3b67d10e77342203b137701d06c30a29f21124964f6ed64e09834614a20924e31f0931a64a46b86256297e824b09d33e58566a6cf6ba20c08819a26c46780723149d7ef2f728e258484, 0x21146a2762091c920c6e33456ac6e932f3436cf09d0003c56fa3993f10941a827047f6b825807c18d46620c00021b30532f3456ce6cf6ea3343426b01c90003c503273b3887cf3f505c07f39a39b1163623993ca0697d842b41b3f16fa38f7d5, 0x73b3887ce7cb4172012fc2907224840001b932e79d62b28e00005c3c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0697cf3f50e53f441c3163ce1323b67d10e773416d3b17ce7cb41707f09d4b562f7ed62164f64e30a29f, 0xe773473b3887ce7cb4173451b92012fc2907ca4ab0000323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b3887ce7cb41728e30a29f21148420978b78d00178e4a60000323c57d842b41b3f16fa38f7d539a3993ca3167d10e7734, 0x6e34ab6e934b48478b4b70986ed4b70006b23c56fa3993f13247ee62079e4b70003c56fa3993f14b54b13242ef4846b262579e7ee4b10004b562f7ed6216ed4846b262532f3346cf4b10000323c57d842b41b3f16fa38f7d539a3993ca3167d1, 0x78f7927911d10006b278b6e26dd1d13366261d100078b78d00178e0010006e34ab6e90323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b3887ce7cb4174b14b76d11b97ad1a208f2692012fc29080268e80767a3437616cf4b1000, 0x69a6d37610766ed7eb8094b10004a60323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b3887ce7cb4176e34ab4b11d16d11b97ad2012fc29080268e6937f37ed1a208f2698071d10004a64b16e34ab48478b78d0011d134c003793, 0x4a60006d18033467ed4ba0006d13c56fa3993f16d47f77616b46c95857b766b62c64f3194b70006d13c56fa3993f14b17f77f32ef69a31d4b10007ad6d10323c539a39b11673b3887653626fa7d83993f17ed1a208f2698077b23c1675808699, 0x32c4b70006b278b3c56fa3993f18030941a827062625807c18d4664b10001d14a60323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b39b1163620693ce0663887ce7cb4171b97ad2012fc2908024b167a69b4b74ba6934ab3496e6, 0x3993ca3167d10e773473b39b1163620693ce3887ce7cb4177656943c12f32857ff3c10006ea6e600178b78d0323c539a39b11673b3887652203626fa7d83993f169361d6943c180869969a78f07679179279334c4b70972194a12190006e26e1, 0x3053204ab6ea2f50004a64846b278b0323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b39b1163620693ce0663887ce7cb4176e64ab2193c161d65b68f7ee2f564f64e49d2851f87ff2190000323c57d842b41b3f16fa38f7d539a, 0x7ee65b79e61d6253c131d69a09d0003c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0697cf3f50e53f441c3163ce1323b616d3b17d437705c09d1d14a648478b6b24b12192f57ee65b79e61d6253c131d69a05c00064f64e, 0x66f6302557a93157ab1a208f2692f32851f831764f6ed64e0f031b46f63576a7ea6d067634d8051c00888076eb1d180e32602f06b0720a96f00cb44f02f00001947849a11a1d10007ba11a11a0003c56fa3993f11d14a648478b6b24b12192f5, 0x6fa3993f15856bd6ce6cf7a97f726030d07000005c0323c539a39b1163623993ca0697d842b41b3f16fa38f7d573b3887cf3f50e53f441c16d3a07ce7cb4177d47653163ce1323ab23f3b67d10e77fd7342203b106637739709d0701c10bd232, 0x3163ce1323b67d10e773416d3b17ce7cb4176961fb1e37fe6a40c47ee6b809d00002f3c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0697cf3f50e53f441c3163ce1323b616d3b10704687f22556c17f70700006226563c5, 0x3623993ca0697cf3f50e53f441c3163ce1323b616d3b17d437707009d6c97f26cc1e30bd6d86a40922143537ee21e07000066e3047fb0bd00002f6563c57d842b03241b3f16fa38f7d539a39b11673b3887653623993ca0697cf3f50e53f441c, 0x41c16d3b173b3887653163ce1323b61a27d10e77341f87ce7cb4172852f364e31b6ed0667d437780780e76163576a7ea34d6968056eb8096d03260720881b16f16f048535507200002f3c57d842b03241b3f16fa38f7d539a39b11673b388765, 0x7d842b41b3f16fa38f7d539a3993ca3167d10e773473b3887ce7cb4177617ab1a208f2696b46c91006967b780765665c64f64e69b33d3196e366b3463496e60920003f13c56fa26939908f03239a39b1163623ca0697d842b41b38f7d50e53f4, 0x3623993ca0697d842b41b3f16fa38f7d573b3887cf3f50e53f441c16d3a07ce7cb4177d47653163ce1323ab23f3b67d10e77343b13771b364e1fb7a931b2f32851f87f03151a208f26907267609276146f6c96ce6cf8050884670720000323c5, 0x73b3887cf3f502f07007f7d842b41b3f16fa38f7d539a39b1167653623993ca0690e53f441c3163ce1323b67d10e773416d3b14b524901d06c07200002f3c503273b3887cf3f56566220701b30721fb31707000002f6226560323c539a39b116, 0x6c30a29f21109814a0941a82702094a46206290931a634b26e65a09209d25118407746401d00067a66920c09d0000323c57d842b41b3f16fa38f7d539a3993ca3167d10e773473b3887ce7cb4173c131b8076972f32851f87ff0920003c5032, 0x21146a2762091c920c6e33456ac6e96e825807c18d2740971ac46601d0003c503273b3887cf3f502f07007f07264e6ed05c7d842b41b3f16fa38f7d539a39b1167653623993ca0690e53f441c3163ce1323b67d10e773416d3b17ce7cb41701d, 0x73c7cf01d3f53b43821e50d03d141c0e701d00003273b3887ce3997cb4173c539a39b1167653623ca0697d842b41b3f16fa38f7d57cf3f50e53f47d441c37731616d7d13ce3b10e71327343b605c02f07007f07264f64e01d64262f62130a29f, 0x3e007207200001d75107200003206c7d23d27e107000001d05c06c0007d870570675602f7577d270d05c00001d02f0320007bc7ba35b70512d7083bf70914b70a02f0003f13990323c57d839a39b41b42b6fa11638f3627d53ca06973b388, 0x152207c97c34000350c40000bd0c40bd0000c47160c40007bc7170c40000bd7d60bd0007d73e80bd0007d873809d0007ba7070980000cc0923df09700001d0b30920003d207207f00007207f07200001d7e207f00007207f07200001d75007f, 0x3590b91f80001c17c33a10cb3e713313236a74e7301d01d11e30001e61eb3e21d10003f27bf09e1c100071b71c1c000001d71d1b30000e51ac1ac00001d71a1ac0000970e310000001d7190e50007c20cb0cb0006f70c40cb0007cb3d53d6357, 0x21e1ca2322493f17c02513973980b41ca0007ba72c2510007bc72b2490007ba72d2320007bc72e21e0001cb3f77240b935d2190003b71f812e20c00074b1e51fb3a420900001d1ca1fb0000cb3a11e33b71f812e1e30003f27bf09e35836936a, 0x74b7fd25804e26900041f3d01e82580003853bb36842124925100042e4300e424900039739805c3f17c00b405c0001c135d35936a1cb2190b921e1e60d23e22320001c17c31ca35935d3f274e21e06c0e90923d07597d221e00001d73321e000, 0xcc74b03139c7c27c31163851311e922037f3a03d316b1ce36a7242760003d205c7597d23f27bf09e2702693dc7c30b81e83dd2740003f27bf04c27000039c39d3d205c7597d23f27bf09e4210e83fa2697d67c37d71e871e41f3891e926e000, 0x71e38b3fe1e92760003d205c7597d23f27bf09e2697d67c37d71e871e41f3891e92690003d205c7597d22517bf3f239d39c26e4300e92743fa2767d77d674b3d03cf22027400040175a7527c57c609e0657dc43042e7d07c475371e3fe3bf40e, 0x35b0007bc3bf09e37843035d3d03d83740e81cb0333f73fa0b304c04e39c39e4204260cd30d0007bc7ba37d37e09e4211d037135d12d0b93bf3d03743630e80336f36f439e3fa6f50b304e3df3040007bc7ba3723d112d2f50007d67c37d7220, 0x4213fa2692703f27bf09e0e90e827674b7fd12d04e14b42614b0003f22490cd4213de3fa0e904e25814b0007bc7ba37d37e09e4302f530437842112d3bf14b70a70970870530d35b7fd37b0b312d0003bf0333bb3fa22004c04e3d74204261e6]
private def sub_c_0_2 : List Nat := [0x7bc74927600001d23b2740001c17c31ca3741e623212e35d3f20d242704e3ae1b23e706c09214b38925826900071e0337d77fd7d62580003d205c7597d23f27bf09e2742494213fa27014b36504e4284260cd14b0003d205c7597d2251274249, 0x3c100038f3c138f0007bc7413c10007bc74038f00037838f3780007bd74538f0007bd74437800037737837700001d73f37800001d73e3770003717003720007ba73a37100042c42d3163630003fd3de7cb1d041327471e3ac1331323b830d000, 0x3f03ec23f3ca0003d73d83d14303bf30d1eb3ca1d03f02744137cb41441523f2ad3ec3fc31630d0003d83d13bf3d730d1eb7c94274233a13a23dd1331323633b871e0327370cc37238a73d74637737838f3c13c53ca00001d7423c50007ba743, 0x4137cb4144153ca2ad3163fc3d30003d14303bf3f27bf42135b35f3d31d03ec3ca1cd3bb35b0001c136937b13309236e0323d30003d14303bf3a13d83d730d2201c14213bb3ca1d012d3693ce13330d0003f27bf09e36a3b81d01323693ce000, 0x2744133d57cb0307563fd4144153e23d62ad7053870920e80d239e42b0000987063d600001d70a3d50003570153e27c93d30003f03ca27440c4137cb3ca00030d3d13bf35b3d31d07241cb2744137cb0303fd3e21eb35b0004303de3f01eb274, 0x3163fd40c7c914d7d93933820cc0d03603930000b90e83933930007ba0170170007364133d509d7cb0307564144157d93d62ad7053870cc0b90e839e46f0002747364133d509d7cb7564144153d62ad7053870920b90e839e4680003d33f7, 0x3bd17030d7d27dc3b035b26900003304e3fa35b0003bf4303d130d35b3d03163933f21c13740333fa27004e4204261e630d0003634303163ca1cb42b4683df3f63eb2793db46f71e71f36b3e712e04e0173673937557653830e839b0720cc393, 0x74b3ca06c0d24270cc38914b0332690003f23983ca3df7d23717597373ef3ca00001d3e63ef00004e0cc3ae38939e75935b0b87d216d3ef3ca0003e73a41b204e3ae3930001e623212e1c17c33f21ca37426939809238927403327641474a151, 0x3d93d44200003f27bf09e3ca1323693583b70b914c36a3d40003b83b614c3ca00013316b3d93b613237c0001c135d7c37bf3f206c72a74b1703d03bd7d23717524297373d475a0e440106c00023212e1c135d7c33f21e626939f1cb37c3f8393, 0x674853c703335b3fa4282704a100015115046f41848500023226906c3e712e1c17c33f236b3a83a41cb1e53de1704203d03bd46f15041848400046803341446f00027442b36b04e0670333fa46800001d73142b0001511703bd37c13340a35e, 0x7bd7724a400077076748400026948426900001d6f948400001d6f826900074c75823200001d6f620c0003d23e720c06c13313274e36a1eb1e67351d03e21ca0001c17c323226906c3e74841ca4a106c0004a130d3d01704a10001c13743f2, 0x920cc3b974b4297d042c42d16e06506737a37337b4b14175127cb3be16e0003c74054f451200001d7744f40000354184062400503e54b100037437b1cf37b00016e3560e716e0004296fe04b04b00074d7624ab00075f7604a60004a47684a4, 0x4ab04b3f27bf40135835d7593ef71e0920cc74b41740537a1331eb36a40623c37b37b0003f27bf09e3f73f60b975535d7c21cf74b3d937b0007bf3f23d93752201ea0674043bb03137a00007007f7d237173775275a23275d75e4a64ab71e759, 0x75d6fc48475e6fd4a44a64ab04b16e3f27bf1c13ef40135d35837b4043c837a1513e536a24116e0001c113336a2191d03d73e51ea1eb42840400016e1c17d207007f3717377c73b920c2696fc6fd76476675c76f4844a475275a23275d75e4a6, 0x7bf3f214b0313d205c7597d209e35d35839d3650333953fe7cd41641815114e04e7c236a3b123c3040cd1eb3e205c0003d20e80e939e3980920cc3df37a00007007f7c77d27643717523b975976673775a74b20c0cc09275c71e23226976f, 0x2201c13f23bf35f03338525139e35935e1161333582510003d23f230d3bf42137a42f3d037b35b35f0cc3973980e437a00042b41f3df7363d509d7563d67050927fd0333bb3fa1e837b0003d21c137a35836216f1703b835905c0920cc3df37a, 0x983d61fb7563893d52744b10007053973d671175640140470f70e41f00001d7574040004016ff4010007bd7104010007cb3b71f814c3ef0003c33c00333c00004244293f27bf09e3583b774f16b3e50003d207016e25109737b00037a3cf, 0x3c93e871671a71871d71b71c5840003a45825820004b17053fe27473673709d3721fb73d55437737838f3c13c558200030d51251638d38352a1707463b712e55400038a38d7e652a0000e938239d1702493b816f51600030d3d042f2517d0512, 0x12e4103961f80e93a958e0007cd3a13e758e59336a06c74e1d01cb1d158e0007d13a916f5930007cd3a13bf12e1337c306c3a958c3b358e0003570157c94273af16f1b21303ae1e958c0007c26f77cb58700001d5845840004137203891e57d6, 0x7181b31c05870cb3e759306c1337243ad5540003a13b73823ac72158712e3ad3830b958700070430d5127d151639e3830e817038251600009758258e27473673709d3721fb73d55437737838f3c13c555400035a7cd5843a158758e3b73ef382, 0x1e53d27be7d907f7da58236f36f0007c941003036f41736f0001fb3a436b1e504e7be5820003d21e32091ca3ce3e50003d22091c13f23d83d737b2203ce1333b736d3e57133c03ef41f5547db46f3ce0000975825545161e57253a10bd7261ac, 0x39e3583b70e81167d271e40e3850315b70000193e00687517e23570157c94270cc59638335a3e712e04e3af3ae1b25a90003c97d271e3c23967d07cb40b5960000cb14b7d13a93163fa3bb1e959300036f0980bd7050e507f55458e0003bf3fe, 0x70507f55471e0973a15c23f27bf1c17c372436a3f81333583690b839e39414b0315c200009d7360bd0e509870507f55471e3bf3fe0973a13a97321e90195a93c204e0e93b33655c20003c90195a97bf5b709e7c35a900009e0683593e612e133, 0x2f0b302f0004247d223c5ec12d60d0003f27bf09e7d87c27c31d03f33f70b35ec0003f27bf09e3ca16f3693583b714c36a3590b940b0003fe3bf5930cb5c27d13163c20e97d039540b2ad7cb4183c20003c23ec1ce3c200009d7360bd0e5098, 0x39d39517016f14e36a35923c0e43da0cd3b23b104c60d00002f43002f0003f27bf03141841640b31609e4247d202f3fe3bf2f539474b0e87c335839d36539513304e3f036a35941c23c0cd1eb3e202f0001d023e3ec3f00004247d260d7c03f0, 0x3b137d0000cb3c21c102f7c33790007bf3f23c97d87d214b03102f37940e02f0007bc37d37e03141641860d37917036a23c1d03f33f70b33790007bc37d37e09e3693581d00e83793860b31cf3f83790007bc37d37e03141641809e3940e8358, 0x1c10693570157c939f3da3e212e0b97553870177d271e4100170003b838201715040d0170003fe3bf5930cb3a137940f3a92ad1c140e3947c342105c37d37e2703790001c136a12e1333690b83e41e61eb3af37e0003db23e3693dd13314e0d2, 0x3963897cb1e91317213ae3c20003bf58e74b0cb03207f3fe0cc37901737e0007d67d73e03c97d87543f17510170b30e35ec7e23df0cc0170007543f17d67d73a10171d072423b3d31c136902f13374e1e61eb3e20170007547d67d73a13c97c3, 0x3703c90683bc3f23593e609e12e39e7c31333693583b71cd0e80b87d23dc3cf2701313a01310003703c90687d63e871671a71871d71c3e07517e23570157c94270cc39e3c23833e712e3b713316f1b27c33bc09e0343563871163bc00071e, 0x3982493bc0003bc36f0cb1e33a936f0003bf3fe03274b07f0cc0145933bc00001d0140140003bf58e74b72503272637e1cd1cd0000cb3a15a91312201cd0003c93e006875137013101909e7c35b77e23570157c94270cc5963837271333a2131, 0x7cb3e571e16e1c17c31cd09870540f0140ef07f0bd0e51003e405c3f16cf29b10620d4e63f300027f1f20ef10429720a4e63f10007bb0ef0ef0007bb1f21f20007bb27f27f0003bc1c17bf3f27251e37c372671e40e1cd03140f36f3e4000397, 0x1c17c31cd09870540f0140ef21210a2a04e759600027f0cb3a11f209d7367cb3e571e16e1c17c31cd09870540f0140ef07f0bd0e51007bf3f236f0313943e405c40d21210a2a04e740d0006d76d610d2152a44e740d00027f0cb3a11f209d736, 0x2dc65b66080360d6e363a3456700001166b16b98036e96e83241101ab35461d33c1901024dd63a0006206b034b61d0002c75ec18c52f60d0007ba18c18c00001d2575ec00001d2685b70007ba1a11a100027f0cb3a11f209d7367cb3e571e16e, 0x3a11f21c17c31cd40f0140ef0bd0e510037975436f3e442142f0e43f01d136915105c37d2703b214e7bf3f20313946947f369769832d6706bc69660d65f6e40001f20ef27f6966b80ff2022914e56bc0002941032064e56960005b71a107007f, 0x3f86f40003f30cb7cb3e516e09d73671e3fe5c209870507f66e67a40d5966e46f36d16e40001a12dc5b76f36f30002b96e56ec52d6f300001d24d6ec0007ba17f6e50000cb7cb3e540d5966d11a116e09d73671e3fe09870507f2dc5c25b727f, 0x14e3b10cd1eb3e20b30001f83f274b7dd3892766f503374a0e47d242f42e3da31616f0cd3fa3b22706f50007bc7ba71574971474a12d16a6f500016e24907007f09774b7dd7cd7fd51230d37a4130e40697cb3cc41441503314f36723f23d219, 0x3f203136539423e0e840f23e0002494217bf3f23fa0313940e842f3dd0e40d241c36500036a1d03597bf3f23b80b314b0313940e83dd1eb0d13b20b30001f83f27bf09e39936235d0b339d3656f57d63c97c27d77d271e3fe39504e2494213fa, 0x3996f36f869a69967a1996f731d63439900069411607007f6f380869a69967a6f50f86f731d6343441054d76f800032c32b6f26ef34c6f700069969a1836f50001166d77f06d66823656306c110d31b2154f63990007f067f3650004213db7bf, 0x3941c17c33793043693dd23e1e814e0b41330b30ef3a11f241841666a3f13996946d27b46d12dc1a16f35b769a6ff00170063960d31d6bc6697060006cc6cd3447000006fa2d01955316ff0007ba19519500001d25f6fa0006946d107007f6d0, 0x3997066827080016cc6cd71048d6bc6b933023e0002c770971000001d70970900025718c7097090007ba2b917f24d52b7090006fa2d01957077080002b96e56ec52c70700016e6f45c20707257262743fe07f09724937e3a905c3bf59340f2ad, 0x7f471031d66d7066bc6b93337140006203996ed70600062065431d3990006d37777b23040006f43a11f20ef16e0707257265c227437e3a92491c17c307f0973790b43043691330b340f3fe3bf59314e3dd05c23e1e82ad41641839469466a3f1, 0x5c37d2703b214e7bf3f20313943fe5c23f36d06e47f323e5966c171469a69931d2ef6f76f86341993f30003f309d7360cb7cb3e571e16e1c17c31cd09870540f0146e47f323e5966c13046946d007f0bd0e51003e405c3fe5c23a16f31b92ef, 0x9870507f0bd0e51000cb7cb3e516e3e409d73671e1c17c31cd40f01405c3fe5c23a178b77730432e7087f36bc6696e40007cb1c17c33a10cb3e509d73671e16e09870507f0bd0e51001cd40f01437975436f3e442142f0e43f01d1369151, 0x3e519516e09d73671e3fe5c209870507f6566f87157f37170006fa2d069470780871428e65c33d6e34ba6e634934166b7150002dc5b71a153171400009870507f0bd0e51000cb7cb3e516e3e409d73671e1c17c31cd40f01405c3a16bc6696f8, 0x6e40cb7cb3e516e5c26fa19509d73671e3fe09870507f2d027f3a11f21c17c31cd40f0140ef0bd0e51003e405c71728e32e71440d71962569679e6e40006fa1952d071971569a68731d7190000cb3a17f30846876bc71428e7190000cb7cb, 0x5c37d2703b214e7bf3f20313943fe5c26e47086947f371765566065b32e80363a6e333d6e40000cb7cb3e516e5c209870507f09d73671e3fe6e47086947f369869732d27f3a11f21c17c31cd40f0140ef0bd0e51003e405c6bc69632e65f717, 0x69a59671b7106bc6a423e0001a12dc5b76f36ff77971771b00071977777a71900077777871900000177c71700079d62b62b0007cb1c17c33a10cb3e509d73671e16e09870507f0bd0e51001cd40f01437975436f3e442142f0e43f01d1369151, 0x9870540f0143fe5c207f3a13f36e46c900162b7173f171923e66e40d5b72dc1a171b60d6f823e0003f36e471771909d7360cb7cb3e571e16e1c17c31cd09870540f0143a16c93f170063977962b00107f0bd0e51003e405c3fe5c27f331d23e, 0x6f800048c4b41c51c50002bf2c26252c200053c4d70a56e400001d22f22f0003f27bf06e6bc0007bd0220220006ed7ea59600040d3f16b475b40d0003f13f330477b40d0006b46ca3f300079d7b73f100009d7360cb7cb3e571e16e1c17c31cd, 0x7ba1ad1ad00001d27500600077971700300677d77f77e00300022f13e4621db43f0eb2c21c504409002865333365a70662534b3422ce28a3056ea5e46f872213452e39f2b97276940280007bd0397270007bb1341340007ba1a772200001d26f, 0x64134d3522ce0380000351d036914e2b47cb3f204e05c10511622f13e6bc3d27bf7ae40d7a931b1734d76e40f90a50f624b46202870752c6940030f73271c537f2ce6f045b1342ac0620385da0280006eb6f11c52ce0000062e41ad5321c5000, 0x11915402866f0381db2c20443276f57ac69a4d70f90220000cb6eb0446f16f021f1153555070440000cb3a134c7a76d164128b21210e0625050440a505b2f859104400002705b5df0a50007bd05b05b0007bd0270270007bc4910620007146d1, 0x222974134162ad36f02200042f0353bf3fe62f63e6d063576a63b7ae40d6ed64f59629a40e4167cb0223f23d26bc4217cd0983a109d0cb5c21e37c370573609201413e22f39459337905c1161051cb1d037d3691d13dd2701e913314e3b2470, 0x64e64f62f63e63580e1f92863276eb6c46c21ad0067a71c55441db02866f2557a931b2122a04fd0f603870628d58120276b0440220006eb6ce6c43333356b904400010e3535860eb4f24cb1170380000cb3a134c3506d164121210e505028000, 0x7bd7bb06a06a0007ba17504400001d2480380007773170280000353bf58e74b7c30cb03207f3fe0cc1cd7257260143791d03693a97bf3f236f03140e3a11cb5c21330b313239405c1161d13dd7e04160226c96b46cf6ce13e22f3f129b1056ed, 0x6cf3f129b64e67a63e67631b0230003fe3bf58e74b0cb0357c31cd3a93f27bf72503272636f03140e42101407f0cc05c37d04e3791d03691334165c202258502329829759663e76a3040280382b104413e22f6795284700f90c206a459022000, 0x51a6c70c20a80062e45b503800001d0a80a800078b6ed6256266b20237eb17500032f3346cf0230003bf58e74b0cb0357c31cd3a97bf3f272503272636f03141602202358529829759667a63e02802200002329767a63e67663b31b0230006b4, 0x77d32f77e24865b33e6e377f04466962a0280440002c718c3356362b104454c0440004b57b46d22a03a10cb2123041f928658324800078b78c22f00007f0cc63e6d07eb63576a3446ed7b17b43040280382b16b36d231867967a6eb2890f932c, 0x7106b828d2c245945b49100063e63d33445b00031b6582ce45900032264e7773172ce0003340236cf6b26ac21b33e2c20006b86b733c28d00062165b33e6e32486e934b34362e28b0002e06f872252e2480000cb3a120a7b177722f7196b378e, 0x6572830007bb27a27a00032b2832b75fb28300001d22622600069b66f67963d63432232b68f50733e7e96e37f434554400033467963433b32b5075320006ef6f233550700064f64e69b3196ed6696b828d45b6583224fd0006e56ec2b928b32f, 0x65b67a32f2b700064f64e1756ed49d49169b3194fd2c75ec18c28365b33e6e32e06f872253028300069b7e35325442d334410628365a34034368f2830002c769b3940d14161830f851a22652b2836483352812b56367e42b468f5e833e27a, 0x16305b0621171b54335c30d554c00010620d29b4ee54400064f64e6ed17539449d49169b31928369333e6e86e93436791830f82d32830001163541101ab4da2d30001756ed64e64f49d49128332f2b766933e2c75ec18c6e32e06f8722530283, 0x4330d50007bb1521520006343dd6155c31e41b55921b500021230b2a05765b50002c75ec18c5305860006e330533e58100064e0cb3a964f6bc6ed3a120a1167257260140357c307f3b96d162b7ed6412122a010e4ee5440db0a810463d57637f, 0x3a10cc0143791cb1d01d13691330221755c240e05c0380446ed62e63964e66f63031b42137d2b442f39414e54c3dd0b328364f6bc20a1163b910e2a42157e94ee6490db0a810460837f1623080d53651f92865831b50007e95b505b1b50d5152, 0x40e41639405c36914e0220383a11cb1d113317504454c64e64f5813dd42137d0b32832e06f872234566f63045958628d32f6216b91b533033c6bf70610d2a42155441e40003fe58e3bf74b03207f0cb0357c31cd3a97bf3f272572636f031416, 0x69a0f94b72d321f0006f06f111432c21f2ac6794ef10621f0006496e23354eb0000357c30cb3a133e6e86e968e11034321a2a81f92866794eb0f92a80003bf58e03274b0cb5c20357c31cd42f07f3fe0cc7257260143791d03a97bf3f236f031, 0x37d28321f4ef2c75ec18c5c36d86bf1b53441b50001a12dc5b752f5c30002a832f2c26b84ef0006216b16b962a33e61d31b6e833c3206582a800064e6ed0cb3a120a0357c365c2a84eb21f3356eb64832732c69a21f0006ea63621f3276f57ac, 0x357c30cb3a15fb2a42155836150006d762e2122a020d29b5835fb0003fe58e03207f3bf74b0cb5c20357c31cd42f0cc7257260143791d03a97bf3f236f03140e41639405c36914e0220383a11cb1d113317504454c6ed64e64f1e40b33dd421, 0x1cb5c21d03691330b342105c37d14e3dd1d139441642f17503820a0446ed64e64f28354c1e421f4ef2c75ec18c7096940031f92863355c31b561562112772c0380007077e334a6e972b33e47a72c0006ab65a33e4b772b0006ea6e833e707000, 0x6397e90db0a810464960837f1623080d50d500066f6303157a921f00064e64f5816ed1b53451a12dc5b721f4ef2c75ec18c52f1e40006b276b32f1b50000223bf58e74b0cb0357c31cd3a97bf3f272503272636f03140e3a107f3fe0cc014379, 0xd50000cb3a11f928661528300003821f3bf58e74b0cb0357c31cd3a97bf3f272503272636f0314162552a03a121240e42101407f3fe0cc05c37d3791cb1d01d13691330221b504464e6302b464f6bc5c242f39414e54c6ed20a1163b9544523, 0x2c75ec18c52f0440003fe58e3bf74b03207f0cb0357c31cd3a97bf3f272572636f0314163a10cc0143791cb1d01d13691330221b504464e64f5815c242f40e39405c14e54c6ed20a0380b31e466f21f0d510e7e32836946e56ec2b97102482a8, 0x2e47a75501fe15411906205b58f2f82f96100d50000220353bf58e74b7c31cd72503272636f0cb07f3fe0cc0143791d036914e1333a97bf3f203140e05c3a11cb1d139441642f5c21b50446ed64e64f54c5810d549d49166f3451a12dc5b765c, 0x63562f1167a931b4916d16412122a034d10e3526eb4ee6f11db1ad3505504e11730f64d74910006f369400332734c6f06f11142ac52549100067a67631b1e400059664f6ed63562f74b3b90cb3a16d11b96412122a034d10e3526eb4ee6f11db, 0x2552122a052310a0dd37f60805847015411913456d0380007bd05805800063e63b1e46d07ae40d59619910563511613349154c28632751a0f62ac6eb34c2ac0006f12ac5252ac0006f569a8084d70f954c00063e63b1e46d07ae40d5961056ed, 0x37f6415500c51345e70440000223bf58e74b0cb0357c31cd3a97bf3f272503272636f03140e3a107f3fe0cc0143791cb5c21d03691330b339405c11642137d14e3dd1d141642f3b903804462f63e6d063b2b47ae40d64f5966bc1051990d52ac, 0x6ed0357c30cb3a16d17ed6412122a010e5440d50006b43f164f64e6ce6cf19910558511613307f0cc63e6352b480e1e41f92863276eb6c46c20444912ac35051a1b966b0f933531966866733304400062f6ed07f2552122a052358310a10e1db, 0x7f2bf0bf5e74ed13410f37f4910006e33456ac6e932f3436cf2ac0001db2ac10e4ee1db0005b72dc1a12a42a07e331f76b2c75ec18c52f2ac0005b72dc1a12122157e331f76b2c75ec18c52f1db0006207e333376b6b92c75ec18c52f119000, 0xad0dd0c56e56ec2b94d75ac0d70220006cf20d6b43f164f64e6ed5856ce6c907f1a12dc5b71191db62133462560d6b82771c92ac2022912b480e2172a65521544910dd6132fd3115741190004df2a14915e413427a39f37f5175ef0bc491000, 0x58e74b0cb0357c31cd3a97bf3f272503272636f03140e3a107f3fe0cc0143791cb5c21d03691330b339405c11642137d14e3dd1d141642f3b90220386b46cf6ce5853f11051996ed64e64f04420d0d511966f63025521f31b80e2a028352349d, 0x440000cb3e516e09d73671e1c17c31cd40f0223fe5c209870507f5b72dc1a16ff6c976a0380380003e51a11b516e0703d21c17257c35c27265b771e3fe1cd2dc40f60d0226ff71771964e64f71b58165c34503800077764e64f49d0320003bf, 0x21254428300065266b3321db00077722f78e78b15432e65662202815400066f6300281540000cb3e516e09d73671e1c17c31cd40f02203862b28e65c33d0443493410ad62c0d531965011900034932262c0d500034134966b0ad0006e36e64ba, 0x1cd40f23e02209870507f0bd0e51003e401405c3a11546566ed64e64f3191db7f021210a2a028332e6b276b6251032062914ec2830006ed09870507f0bd0e51000cb7cb3e516e3e409d73671e1c17c31cd40f01405c3a176a6392832830002a0, 0x7c31cd40f23e0223fe5c209870507f0322837086e52b96ec6c900162b76a71040e46a6ed28b28300009d7362743fe1545b77776ec0bd0e50987055542b92dc6e51a152d40e00023e7cb69b1196872832830000cb7cb3e516e09d73671e1c17c3, 0x3e571e16e1c17c31cd09870540f0140f723e4916b276b2912020ff4e84ed00069403228649100016e09d73671e3fe0cb5c209870507f6c900162b71776a40e7796ed64e64f6e52b96ec71058146a2482a828b0000cb7cb3e516e09d73671e1c1, 0x3931cb0173a838312e3930001e30157c90bd0e509d7361ac7181b31c03a93a13e735a5873f83ad1b216f12e17013313039358c38c3673561cc11638b3930005236b82941032064e85230000ff2022914e85230002830cb3a16941f909d7367cb, 0x6cf6107f46426557fb61300055208f10a21259660861000058720a6080001040854475870000ef1f206d21210a08f4405520003433426d05500003a90173573a13c97d23e77d80e335a39d38039c0e912e0e876d3ed3a20b85250001e33a93a1, 0x4ba6e96e86134b502855262a61300062b6d10bd0e509870509d7367d20e33932747db1e31ac7181b31c07207cb3965253570157c94270723a161361569408455234b6ed64161300001d2d030261525f61500001d2f324d2b95ab6150006d1550, 0x7372e72e0000f71f944372e0007096b36b847a7b164e72d00007c2020ff4457090004b56bc6bc0007b17a66b36d207c2020ff21210a08f4456bc0006d10bd0e509870509d7367d20e33932747db1e31ac7181b31c07207cb39652565c3a16b1, 0xef1f206d07c2020ff43e7310003a10bd0e57d21e30987050e309d7363932741ac7181b31c07207cb3967db52562b6136bc1b96d13570157c942707265c55208f10a21264e64f7096ac4ba72d61569449d72e73000008f21210a72e72e000, 0xe509870509d7367d20e33932747db1e31ac7181b31c07207cb3965253570157c942707265c3a162b6136bc7307f46427316b87326157386d066e2607fb6130007333346cf7380000ef1f206d08573373300020a10443f73300069467e7f3732, 0x73a00001d2d025f3025b073a0000bd0e509870509d7367d20e33932747db1e31ac7181b31c07207cb3965253570157c94270723a164230a2dc5b77306940847f373166e6b873864200001d2f32b924d5ac7300006a46c17317386b86420000bd, 0x73c73e00069449d07373b73c0000f71f944173b0000bd0e509870509d7367d20e33932747db1e31ac7181b31c07207cb3965253570157c94270723a164273a6156a46947317f36b86b766e69769833c33432d1c666d64200001d30a2682dc73a, 0x4270723a12020ff07c32f02373c5856292f32b96ec7a973f31574000001d73f73f00030a2dc2685ac73f0006426210bd0e509870509d7367d20e33932747db1e31ac7181b31c07207cb3965253570157c94270723a173a6151c628d2020ff07c, 0x30232e2756f233a3516a230a2682dc5b025f0002752e43135b12750007f46ef6f250734c7416d835374100065662280432633c6946b712774100062162f0bd0e509870509d7367d20e33932747db1e31ac7181b31c07207cb3965253570157c9, 0x6c97177792f32b96ec73f6a437673173328d70066e1c67fb25f0000bd0e57d21e33570157c94270987050720e339364262f6216ed64e64f7e373e7406b26b86b733425f25f00001d25f25f0007f463463933b33a6ef74125f6cf25f0002d025f, 0x6d07420006347e933a6ef6f234c7410006ac6b86b162a34609410f21737665173e7400000f71f907344473e0006b933c66966531b3760000bd0e509870509d7367d20e33932747db1e31ac7181b31c07207cb3965253570157c94270723a125f, 0x77f6d034c2607437400006c76c833b74300028d6ac65c61325f0bd0e509870509d7367d20e33932747db1e31ac7181b31c07207cb3965253570157c94270723a16ed64e64f74046a74262269f31b3466586ea3207400006b76b874173a260334, 0x8036e96e834b3246d762e34355070073a74400065c61325f0bd0e509870509d7367d20e33932747db1e31ac7181b31c07207cb3965253570157c94270723a16b26b86ac28d74055280365148d6b17f330a2dc5b773077968b71777d73a77e738, 0x7177797490006b96b173a74934b31f62e6d03437490006e96b024e7413337490006b96b148d6d733c34b6b074500074065c61325f0bd0e509870509d7367d20e33932747db1e31ac7181b31c07207cb3965253570157c94270723a15527316b1, 0x7181b31c07207cb3965253570157c942707265c3a125f74074464e64f74946a2020ff07c73c2f32b96ec61573f00f4896eb64933674000064f64e6ed65c6b16b962a31b7493466e96e834b32062065833c7490006ed65c74530a2dc5b7749730, 0x3526a333a33b6b974000009870507f3a11f227f7f36947087006397fb0f310e2152a44e774000065c0bd0e50987057d20e31e33930720153577c94276137407771542f32b96ec73f6130006130bd0e509870509d7367d20e33932747db1e31ac, 0x5fb46a6396b114a3436e95fb00065c6130bd0e509870507f55409d73671e3fe5c27403a16fa2d01957086940031f92861c55fb10e2152a45447e96346e26f261d33a3516a25fb00009870507f74076a6356fa2d01957086940033271c56f16f0, 0x10a2a04ea4ed00023e0cb7cb3e516e09d73671e1c17c31cd40f0225c209870507f3fe28b70877764e2833a16941f90140f74910bd0e51003e405c62252331b6215fb33d2ce6885fb00065c6130bd0e509870507f55409d73671e3fe5c27406ed, 0x1df00001d2332330000cb3a11f91fc69a1fc00028928669a5fb0000f70f969a5230002830cb7cb3e516e09d73671e1c17c31cd40f23e02209870507f0bd0e51003e401405c3fe5c23a128b7086947774910f71f94ed32e5235fb62171b6d1212, 0x7f0bd0e51003e405c5235fb3a137975436f42142f0e43f01d136915137d2703b23dd7bf3f20313946216d862f7e31a510d51d2331df6b22912020ff4e81df00009d73671e16e1cd09870540f0143fe0cb5c207f3a132e60d6c91df10420a4fc, 0x9d7360cb7cb3e571e16e1c17c31cd09870540f01407f0bd0e51003e405c2834ed5235fb23e02228e0381df3b251d10a10e6d705c0002a02a46d73b200023e7cb0cb3e516e09d73671e1c17c31cd40f02228e0381546ed2834ed1fc098705014, 0x3c238335a3e712e12f3af3ae16f04e3ed3671cc23e0006fc6fd1df0007cb23e4ed05c6560381df62b05c0000cb7cb3e516e09d73671e1c17c31cd40f23e0221952830987050143fe5c207f3a10387156d17ed2860f71f921210a2a04ea1df000, 0x684293637d03593e616b1707dd3b73c20000687c723e6f66f96fb6fc6fd28376e4293637d03593e612e1707dd3b723e0000cc7e57dd6fe38312e2830003e00687517d63c93e871671a71871d71c1315a92207c31c17e23570150697c94270cc, 0x7d006903540a3e80007cb3ef1c13d21e320942035936a74e74f23c35d3d43d93d77551d13e600007f3b91000cb55442f71e23e3793c900023e3c93a123e00023e0687c76f66f96fb3c276e7d50cc1e53833893d73d823b1333f83ac1cf3c9000, 0x3dd2400d051d1163862190000b67290b93673f81b21cf3b73cb12e51d00016e3e73e64137654ed7d04293f91e63e836251d07f2093e800016e3623580e37db1333832743a321951d00041316e3f21c14683584174161504ed0001c13e83f0000, 0x7150003d274f06c12e3b760d00041342274f7d03f93ea1e65a900042274f7d04293e73b53a31cb1d07243693ea2741b20e97df7db3b139a0d03ea00012e1333b74220003e72091fb3d27be7d907f42241b3a42197d05821e67de2e73f836040a, 0x3950001e33a93e800016e3e63f02191e30157d01e63f92190003e816e3e73e64132195a937460d7d04293f91e67153a37163690b92417293c70e346836039b1162190003b51b272f3b13563670d00cf0b67df3dd7160003e612e3b715117040a, 0x7d01c13e57c316e71e1cd5a940f3c900001d7025a90000cb3c975471f3da1e60151c13e57c316e1cd42f3c90003f97c93ce1e61e60003a10cb1e63f900007f3b91000cb3a13c916e2193b61e33e839323e2743954183c90000690e9395358150, 0x1cd0000bd0e509d7361ac7181b31c009870507f1000cb05c7213c960d0153573a97c94273af40039f1510357547237c32745841cd16e05c00009d7360cb1c13e57c316e71e1cd4164172ad36f60d00007f7c76fe1df26920c3b91000cb3c90e4, 0x4b530472e7160004054277c940500042b4054050007284054050001e33577150003d216e1e32093e53753f23c846f70200009870507f0bd0e510005c1cd39609d73637e41042f0643c958400009870507f0bd0e510009d7360cb71e274393, 0x157c94270723a16e34ba65b6e671600400871a28e24d33566f63634932263f25700001d2572c724d71d2b924d0002f32fc5aa71d0003a16d16e34ba65b7166e671a71c71a0000cb3a16d13496d463f55232262a71c0006566a46225522ce71a, 0x6ec5ad7400000cb3a166908472e7290000987050bd0e57d21e30723570157c94271b92c72577237280005ec2fc72372300001d26f71a7230003102e05af71a0006d10bd0e509870509d7362747db7d21e30921ac7181b31c07207cb396525357, 0x66f66980867571c65833c7067f455208f10a2126ed60863535234d6486f13130062e45b20720000bd0e509870509d7362747db7d21e30921ac7181b31c07207cb3965253570157c94270723a172908474055272e77764e64f49d7440002f32b9, 0x6b22550237eb74c00076b71c7440001b978b6b20016ed73a62502363533b3366486f134c71c00062b1b96d10987050bd0e50e309d7367d23932741e31ac7181b31c07207cb3963570157c94270723a12576f87282e031033d6b9744694304740]
private def sub_c_0_3 : List Nat := [0x25574d74d0006d27b46ed6bd7eb08520a10444274d00005c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a174473c73c00078b6b200162664f6ed64e07c2020ff62573c61502374c62f21210a08f70973c00078b6ed625626, 0x21f5857570001546ed64f64e6bd2555817eb7530003102e06f874074000015405c58470209870507f0bd0e51001cd3960cb3a169477903268871774d33d75000066f7f30f70731f974d75072e74d00063031562f7a958508520a104442750000, 0x3a169477777903200364e71775834c73a34563631b2ce6887600007f36d17ed72e7580000cb58461305c70209d7360bd0e516e71540509870507f10039315462264e31b2ce7507407576e67500006e36ec2b92f38034ba14a73f6157533467c8, 0x73c05c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a16137507602b96ec2f374073f2577576d162b7ed76161525700055208f10a21272d7610007500cb58461305c70209d7360bd0e516e71540509870507f1003931cd396, 0x3a173c25777024d6d17ed69403272e25700005c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a176824d15469477903271774d32e7700007672fc7680005ec2c776276700001d7627620002dc76076200030a2685ae760000, 0x77873f6d11b955224d66e6557387316b87780006947745526c16557387316b86b224d77800063069466a6517f02557337318046d03307726b624d77400069f6b973177200005c58470209d7360bd0e516e7154050cb09870507f1003931cd396, 0x24d25f7780006946156ec2f32b930477877c73f6307745526d86c17336cf5857a935370677f77a24d7740006b279e73177f0003046946d11b955224d7f47067fb77a77c00077a6d03332606b973177a0007387336b96ce33377a0006942f3615, 0xe51001cd3967787f366e7336c90847316b24b509d73616e71540539325f76824d32e77c69869773863058532d7a965435325f0006d86d655277c0004b505c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a169477400162b, 0x39305c70209d7367154056137407576e62f36ec2b92571cd3963a125f73f5527f07a648d77262c3415853307336d07aa0007f00cb09870507f0bd0e510016e39361362231b32267f7f369768f7407577a600005c5847023a10cb09870507f0bd, 0x1d26830a2dc6947306c967573a2680006d12ef5527ad0000cb58461325705c70209d7360bd0e516e71540509870507f1003931cd3963a17aa6d162b0725527746157ab7f366e7aa0007387316b87ab0005840cb09870507f0bd0e510016e, 0x66966e7337ab6c933d73a0446d43497c20004b565c65605c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a17f369a80869966431d7317ad6b93452686f76e373364880334c23a7b26e76366d033f0d57c20000ad3456e67b2, 0x6e926f2e03105af26f00005c58470209870507f0bd0e51001cd3960cb3a165665c7c25526d13456e38036e63497c47316697f380867f7c500028d69c7c400065c65605c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a17c2, 0x55034334273a6cd7ca00005c58470209870507f0bd0e51001cd3960cb3a166f7c67c60006d77f065668232e7f36b277f68769b73165b58934b66b65a32d7c60006d15ec2c72fc76866f6826d732e7f365b14a34b26f26f00001d26f26f0006e3, 0x3963a155226f7316b26517cc7687f37c66c96cb7337c60007a86517cc00005c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a15526d16d27b426f00177f6257c67ca7f331d69a26f00065b6558036e33456e86e932434b62e, 0x5c58470209870507f0bd0e51001cd3960cb3a177f6257cf0007c67c505c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a16877ca7687316b27ce0007c505c58470209d7360bd0e516e7154050cb09870507f1003931cd, 0x7f46d469b6557317387d26547d332d7c500069368f3497d30008033246ab7d20007f331d69469a24d7ce0007c505c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a17c64b57ce7f369a31d7cf76866f32e6c96397337007c6, 0xbd0e516e71540509870507f1003931cd3963a162b07233d6bc0047aa7c565664e64f7ed7c67d400073a33d6d16e33053467c600005c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a17c57c66d11b97ad28e5527ce66f67a, 0x70209d7360bd0e516e71540509870507f1003937c565664e64f34573a5816c97d80000cb58461305c70209870507f0bd0e51001cd3963a12577aa25f7336945527d67f36e368b8037d70006c933d6d16bd3457d60000cb58461305c70209d736, 0x2607e40006947f369869732d77f65f77f0007d47d805c58470209d7360bd0e516e7154050cb09870507f1003937c565676a73a7e000005c58470209d7360bd0e516e7154050cb09870507f1003937d76567d873a7197177d80000cb58461305c, 0x6945527f37e46d66d769869732d7ea67167100033d7e568a7ea00034a34b4967e50006d27b46d105c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a130a5b72dc73069477977f0037f371776834c7ca73a7317ab6d06b8743, 0x4fd0003a10cb12e7d800007f0a60d90bf5ae7d700001d0a60a600067105c58470209870507f0bd0e51001cd3960cb3a125725f7d75526d07e425548d7723307d40000cb58461305c70209870507f0bd0e51001cd3963a17d47d87e02577aa25f, 0xbd0e51003965847020cb16e3e83a13e739540c7db3930173ec1ce01903137071535a58c7d876d3a23820b66d162b7ed07221208f10a70928d6b86b766420510372e5014fd34933d0447e000065c62b6d167a6696bc7ab7ed4fd21208f10a709, 0x4183a13e739535a7db01758c7d876d3a23820b63931ce66962a1fc52373e32280850050000005c58470209870507f0bd0e51001cd3960cb3a17b43046bc6d272972900007f75e2dc75d23275a75230a7d77ec00065c65605c1cd41809870507f, 0x47f6b820207c44650000065665c3456e309d7360bd0e575f09870558405c70216e7154050cb07f1003937445b77ec1cd3963a16ed64e64f30509421710f50074220207c44650000065c58416e71509870507f0bd0e510005c1cd3967020cb3e8, 0x58416e3e80177024183a13e73953ec65665c7e03456e350071746a14a71962a6e664e32250000065665c3456e309d7360bd0e575f09870558405c70216e7154050cb07f1003937445b77ec1cd3963a173a72964e64f50030562162f09421710f, 0x35a04e58c7d876d3a23820b601566f7e032e7f06d66d76c976a30e21410e10420a62650504633261861800008f21210a6267e00007e060876a32e78b6b27096266260006b46c97b732e6b26267097e00000cb09870507f0bd0e510005c1cd396, 0x3f167a6b46086180006267ec4eb4ba34b6e97f10007f46d134d3526eb6f13357ec0006ed6416260000cb58416e3e83165000bd0e576b2fc09870507f05c70209d7367154052c76211cd4181003963a13e739540c7db3930173ec1ce019031370, 0x9d7360bd0e516e7154050cb09870507f1003931cd3963a11b962b7ed2c76bc64e64f7f17236e33054ba7f20000cb58416e3e831650005c70209d7360bd0e571540509870507f1003931cd3963a162176b6187686d128e07221208f10a7f1716, 0x5050005007f205c1cd41809870507f0bd0e51003965847020cb16e3e83a13e739540c7db3930173ec1ce01903137071535a58c7d876d3a23820b609d73640576866f7e032e7f06d66d76c976a21410e10420a32f50569c33221400005c584702, 0x70507f1003931cd3963a16b274420266f6873155051db8087f500050005c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a121478b74464e64f66f7e06827f073b1db69b3192140007f36b276b20250573b0000730ff07c73b, 0x9870507f0bd0e510005c1cd3967024183a13e739535a7db01758c7d876d38209d7367154053935006187f22144b562f64e7f576866f68731564532e1fc5231db6c97ac08510420a07344221400005c58470209d7360bd0e516e7154050cb098, 0x3820b63931ce09d7364056ca76828e7ad7f46d47ce67a7337386cf5856547d210620d4f331a7d34f30006b266f6877f36948086186ca0006b37b132e5006c979f6957a175b7a37a07a56ca6180006613326b76b833c5000000cb58416e3e8316, 0x58470209d7360bd0e516e7154050cb09870507f1003931cd3963a17316b24f35526d16517cc7687f366f32e6c96cb7334f300009870507f0bd0e510005c1cd3963a10cb5847027316b21f20ef16e7153e84183e739535a7db01758c7d876d3a2, 0x4183a13e73953163ec21426f65665c7c25526d13456e38036e63497c47316697f380867f21400005c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a14f326f4b508465569a31d7ad7cf76866f32e6c963973370026f00005c, 0xe510005c1cd3960ef58470209d73616e71540539326f24d4f300177426f0002b97302f32334e75dd27a4f30001cd05c0bd0e509d7361ac7181b31c00987057217203c916e41026f0000cb09870507f0bd0e510005c1cd39658416e3e8017702, 0x76d3a23823163ec0b63931ce09d7364050155526d16d27b47e477c7f06d721510e30e4404f60467a626f6944f37f304600005c58470209870507f0bd0e51001cd3960cb3a177977f00369771733531b32e6364f30000cb3a11f209870507f0bd, 0x21405c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a10467787f308466e7317336b26c925f73224d6157ab04600005c58470206d0cb3a11f209870507f0bd0e51001cd3960ef21416e7153e84183e739535a7db01758c7d8, 0x6d110a58470208f3a10cb21262b21441816e3e83e739531640c7db3930173ec1ce01903137071535a58c7d876d3a23820b66130726bc7096ed64e64f26f28d6b86b762220510345b50133d34904401900031b28d4596586ac3203466ea26f000, 0x75030a5b72dc3457306e369477703207364e64f1f93050942172050190007bc4a020500004621405c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a11b901924d6940327580190000467ed09870507f0bd0e510005c1cd396, 0x7175ec2c72fc33520532e76225f5526d76bd2557336d06c83443526c72140000326d167e5522050000157c93da7d03d33574273ed1302791e93e104600005c58470209d7360bd0e516e7154050cb09870507f1003933a121404601973c770613, 0x191301ce3ec04658c7d876d38209d7367154052142b96ec2f324d6b21b900173125f73f7746b55527f32ff2046d75c821510e0a74f004600025705c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a169477777977f0037f3, 0x5c58470209870507f0bd0e51001cd3960cb3a12570467aa6947777797f371720569769864232d5527e46d769f48d77273133c65b65a34b0460000cb3a12571f209870507f0bd0e510005c1cd3960ef58416e3e80177024183e73957db39335a, 0x3513570007c505c58470209870507f0bd0e51001cd3960cb3a115466f64e64f7e03197f01db30e0007447682ff0007c50cb09870507f0bd0e510058416e39305c7021cd3963a16d11b97ed28e7f221208f10a7287f13f17166b467a608204000, 0x10420a4423700000467c50bd0e509870507f5840cb10016e39305c70209d7367154052042ff1546ed66f1cd3963e84183a13e739535a7db01758c7d876d38230e7e068569b6996d71fc52373b21510e32e35776a10620d4fc3700006347e9507, 0x3056ce6cf09421710f26020207c4463d30000467c509870507f0bd0e510058416e05c1cd3967020cb3e84183a13e739535a7db01758c7d876d38209d7367154053932042ff15466f64e37068731564562162f1fc5231db7f57ac32e0736c9085, 0x1001cd3960cb3a16d10724fd21208f10a72e7096643e100037004677722f72978e3da0000cb09870507f0bd0e510058416e39305c70209d7367154050467c537065674465c1cd3963a14b56217ed62f64e64f46a30a5b72dc34573a7d76e3581, 0xdb0190000467c564f64e0cb09870507f0bd0e510058416e39305c70209d73671540537065674465c1cd3963a130a5b72dc3457d76e35813056756ce6cf09421710f26073e66920207c44640c0003d304637065c05c58470209870507f0bd0e5, 0x10058416e39305c70209d73671540537065674465c1cd3963e80174183a13e73957db35a0191301ce3ec58c7d876d3823e130a5b72dc34540c7d76e330559676a63e67a6d034609421710f2607e81f41fc52331f73e4fa21510e6751fe5914fc, 0x63552373e35269469a6480774894446f11f709911244904600005c58470209d7360bd0e516e7154050cb09870507f1003930467c537065665c3d33da64e64f0197c66c962b76a5813450190000467c53da64f64e6ed3d30cb09870507f0bd0e5, 0x1003935b77c574430a7d76711cd3963a16d27b46ed64e64f30509421710f24e31f04658147f6756b873e66920207c4460460007c56ed0197c309870507f0bd0e510058416e05c1cd3967020cb3e84183a13e739535a7db01758c7d876d38267a, 0x62532f3346cf1300000cb5846137d46563456e309870507f0bd0e510016e39305c70209d7367154057c57446711cd3963a10463467616e666962a71632264e0460000cb5846137d46563456e305c70209d7360bd0e516e71540509870507f2dc, 0x10a6647090720006710cb58461305c70209d7360bd0e516e71540509870507f1003931cd3963a17d47c565674430a5b72dc3457d76e304662162f13047f09421710f6b820207c44604600046a1307b17b76b36b432f13000064f6ed64e1c96b2, 0x7360bd0e516e7154050cb09870507f1003931b920424d21407200005c58470209870507f0bd0e51001cd3960cb3a10466d10722577aa5527320460000cb5846130460726d167105c70209870507f0bd0e51001cd3963a17c54fd7ed75821208f, 0x7367154050720461c97c52ff1cd3963a176b7f530e69b69973b1f400007204605c58470209d7360bd0e516e7154050cb09870507f1003931cd3963a125725f21455224d7e46b20017316156b66b52556bd3307336d01c900004605c58470209d, 0x7c33e84183a13e739535a7db01758c7d876d38230e7e02146996d752307309310e45801700065c69333e2046e932e3436392140006e367a66f3456e934b34362e6ed32420400079d6311f70000bd0e509870507f5840cb10016e39305c70209d, 0x66f6ed64e64f1f42c732e6c91f776a6393355817237070176216876d832f7e333434a72b0170000bd0e509870507f58405c70209d73616e7154050cb1003930461f42c71c90727c52ff66f32e6c915464e64f76a5817231cd3961040856ed019, 0x3970b405c3f73f63822791b23670720000b40b93f705c0003d20460460007be07f0467d93f50460007be4252e704600041307071e07f0977cd39101701900009809d0bd0cb7057360e507f10005c58416e7027153934050460721c97c52ff154, 0x75e6fd4a44a64ab04b36877535c7c92204123700002097cd38916e25f3a430e00007f0cc25f00041301958e2743d21c91f42570007d04297da07f5541f400007f41b0464233f50723de1c90003d27be3a407f36b04e3600d07d97c94250ce381, 0x75c76f4844a475275a23275d75e4a64ab04b42920942b71e25f70438051638a3687d03704683e735642c42d16c04b00016e2093d976475242970d7d040436342c3be7567cb3d64137767057c70cc76675a20c35a75c23226906776f75d6fc484, 0x7d03b73b63d24ed74f2094200640000173d220924937a3da0003950975163d30007057da09830d2093950003b904b30e00020937170d4047563d670573704b09227438904b00070d4047563d670530e04b04b0007c720c2693717371df764766, 0x3c77db4117053f50d23d642775604e3d53fa7010313693e241601623c36a0160007ba0160160003d73d91ca3ba0000642190cb16e3e64133f27bf3d235e4682094163893750310673fa40804e0e43a439709238400016e3e63f03a13843ba064, 0x3d20cb2093d935e1c122012f35d3b616e2f50975120e940c0002703d22091c13f23ce1e61ca42837b04e3743e20007cb3d21c13f23843e63bf37a3bc37b09737425835b3fa41e2703e10003f23d20cb20937530d0673be4241c135d35e7bf, 0x3d93847d04290cb16e3e63f04133970e37db39d38038d39c3684682740e935c39035640a01214e3ab3690b80640007ba0120120003d20cb2093753f237f42d40c4203bf7db38442442d0003d93c803342041412f71e3b642d00035c385033420, 0x973bf3cf35d37406c3d00333690e90e639e3850b812f3a62190007cb3f27bf06535e37506730d3bf3bc2493e20332490003d20643e609714b3e200039f3a53d22093f23db2703e235e37504e4283f50cd40c42d3cd368064097219000064219, 0x23c0653db3ec2703843e637a37b41e37404e06500021923c7cb3d22091c17bf3f20652493ce1ca07016e37b09730d35d06c3d03690e939e0b83dc2700d13e33af1e60650007cb3d22091c17bf3f23a539f2190652493ce1e61ca07016e37b72a, 0x2091c13f23e130d16e3ef3ca3ba1323d835d37406c21935e40b3bd4124850d236a3dd0b92190007cb3d22093e130d16e3ef3ca1b20651c13f23d837406c3d93cd1cc3dc3ed27023c3fa41c3ae3a80333f50923892190007cb3d22091c13f2219, 0x3c53c13785540927fd1fb41323f4147cb3f27dc3a53fa3bb2704284263d038a39d38052a1ca0d214c3d936a1cc0b93dc3dd40b3d00007460cd1ca38d3d000035b0673a50003d21e32093ba3e53cd2200163c73b73b621915041639f0007cb3d2, 0x1958e1cd27425730e2095543d339740c0190003e53ed40c0000173f23d235e2093753da16e70238406739f35b0333a43fa3e22700cd4283ed0003f206716e3d03a53db4262703e200027427673609d3d57563d670574a07f73737273d37738f, 0x7d01f44293cc7d54137cb41441514f25836723f23d4843cc0003f63f81cb48400030e42d5540973f27bf4441cd3fe3bf39641859303144400030e42d5540977cd7dd25841444400039739541e3da42d00025739539841e00007f41b257000413, 0x71e41307007f09751230d7d13cc7d07cb3160693eb4143e923f3aa0000cb07016e74b07f0977cd51230d3d938d7fd4a07dd0690e941339d38c3587cb0b41324144153aa03314f23d36706900030d5123b31700e93584a000007f2090977cd30d, 0x7690920973a416e4f30003b87d82764133d57cb7563d670507f73774a37273d37738f3c53c13784a47467483e77d03be4ed0007467474a40003d02743674137cb41541414d4a000030e42d0975544443aa0cb1cd3a939637e44400016e74b3bf, 0x3c276976e0c40002572093d73d82207db1007fd38d39e4203ce13311638235816e30d3b33b30002572093594f616e30d3bf7d10975127d071e75939e7487370e837239d73d4a437737838f3c13c54fa0002573830920cc3a44f600025720938d, 0x2093d83d73b337175242973775a16b06823242430d01475d3fc75e1ea4a60c44ab3704f40140004284267c90c40000c423e0687c76f63c26f975f6fb6fc75e76e7d56fd75d0cc1e53832833d87731d01333a20680003e006875135e3887e20c4, 0x3d57cb0307564143d670507f0923707fd3b00334ed4a03710002747362764133d509d7562093d670525f74a35a5543a53f24a07cb3b64ed38141541401438a39d2ad3e73d93be23e3700000e91163bd35c22023e0004f34fa01412e014000257, 0x46f50100044407f2097db16e10035a4f446f4137cb4fa00007f2097db7d54685544f40007e130e44400055442d4100003961cd2093aa52a3960003913967cb3960000193717cb3c20004443d207f7da3970704103711c937100040c017274413, 0x38f3c53c13787463e763114d36727600041441523f23d6133f83f63d73d91cb63100036b38903358c14d36735623d3685c83f861300011605c39e39b07f0cc5c800038238c13258c00036839d3560b81b23ac58400016e2744133e53e77cb4a0, 0x38b1cd5014fa20c3a44842695842761df6fe28312e67158400027471e3ad3b807205c0b43f73f62796423eb0e430d2090cb5c267100071e42b4683671b238225f3600e70d03db64200001707f20925f38927641373774a7cb37241441573d377, 0x3c80920b76f636038437506739f6f90003d90cb7053d64b17563d52743c87cb4164172ad0356ca36038522037404e0673fa6f60000d00e73fa6ca0000e70d00b73db0b70000707da39530d1c91fb68500016e3d73d93e74447c707f1007db35a, 0x6fb6fc0000c47053d64b17563d54192744052e740605042a36239b0d16fb0000d205036242a00016e3b54067cb4164172ad1510353fa36d0e70673604060003974297d042c0e739a42a70a70b70c70d7be4197d97c941900037058e0cb209389, 0x3b07c901570a6856fb3b000004b7db1005545017fd70a0003a40cb3d96fc04b7db1004f36fd5543d07fd4137093803b606540c4a046f7090004130cb7fd14c7023be41541446f2ad4a03814ed23e39d70900001d76e6fd0003973ed6850706f9, 0x72900007f4441003e758c7213685c82763ad1df12e6fe72800035635c12f7210003a43b04a03b870c0003b007f70b7050983b00003d270970b00007f0467e17054053d63d57567090007093b03e53d83d70c41331ea3b43b00007093a412e1ca, 0xcb0175257057e610073c00070509816e3a46fb73b00030e1003960172093aa4f37db4104fa58473039600007f70c3701cd7c720c2694441007283d838a22027635c1df72a6fe1cf0143ac6711337300003ab72972a0003683f83f65c873558c, 0x1162093950d03620e741c3db3f50500b575c3ab3f63ac76273513241b0007653d83881cb7620007013874001d07cb38875c0003d871374a3b67500003d77131323b774a0000d00e73db74700070541f3d670d75640474600044416e2090983a1, 0x16b00038b38114d61336723f76200044430e3d275c00016e0980bd0cb1cd0171e37050e53967db5250e500025739539600039670507039539b39a09873b73c7341167467470b73627500b54843f83f638841b23c3f03950003a425f39b41b39a, 0x79f7640004137397cb73900038e3ff0464237c97390003c273c0e516e3964444133d57cb7564154143d62ad7051004fa5847db70c7303707626133be23e39d16b38e0003b63b87d873641338e7393ca3723be73d16b37774838f4a43c53783c1, 0x7750001fb16e76837070d38940425f7567053d677300001730d3da3aa1f477200034d32765177000032c32b50776f0006b232e76a6cc33276d7f37a86cb76e00066180876d0006b37b16b232e7647177797a17a37a53f37a880861876600079d, 0x3042577800007f07058e7be3890d036004e04c0303734164171e72ad38503000007f7050983d67563d50707be2e77d97cb0303647763fc0300002703f47de77600004e04c4683643734181e72ad3853640000d00ce3643640003f83f60b4, 0x2407b70000177c707f20c2092693cc16e7a63a436b25f3893a52761df6fe01477567112e3d83d71331cf3ac7aa00016e0171fb79f6fb0927fd38942b4137cb46f4a03b64ed7a60001fb77307f0467057783d62747563d579f0004237787c9778, 0x2413877c50000464231e64250343940000157be07f3f40700301fb5820723603de0d00ce7763613943dd3fc0340340000342403623f80b903400007036b3a47137460467be1c942304e7d07de1e63603cb3dd7b74251cf0ce3867c20003dd3fc, 0x7d40003a42097c529029f7cf7d40002dc70d30a7c67cf0002fc2c75df7c60003c72401514187c50001502403ac2400003673a004e7c20007750177053d67563d50703a47c212e6713ad3941cb7247c52093f73c74182403940001cb3f77240b9, 0x23200004e3a50673fa3db41623d7aa0000177aa7050706853d67a67563a43d57d425739b39a2097467127500d00e74843db0b57120000177aa7053d67564043d50706857a636b3a47753943b73b63a81b20b43ad1337c22797d40461c93dd7de, 0x40c7757124294a60003ed7a636b3a40174a67cb3be3c87d03a542975f75e23241441523d36714d3b64ed4290000174137634ab4a675e7aa23238975225f6ca3604a60004164172ad7520002dc29029f7cf4047563d670575d23275a75230a7c6, 0x1d00b911639b1d00003fd3de0153827650d01d07be41c1e50e73d11d000001d3e07510687e20b90cc3823e000003304e0663fa0660003890d004e04c3731e738516e3642ad7cb41636400001720977216e4a640c3a47a64a600001720916e773, 0x7056854232df2ca3d62fc30a7c975642504c3d529f2905df0660000157053d67563d50347cd16e2093893f40d036004e04c37336c3643c73fc1327de06636d04c00001d3b40153a23de3fd7cb0354134173fc23b36b0663e01d03600660003de, 0x25f1e50cb1cd38936416e5251e31e50001cd0cb5c258e2923640005ec18c2c75c329200006639725f39d07f20904b7db1d030d5120e91e500004b75f75e2092dc16e30a7732327044137cb4142a22927c61d00000174a63d207f0467be7e170b, 0x9107e4653e000080834466b06639707f1e536c20904b10036839c39d38a10537316e30d5120e93d100007f04b2097db1007fd4203443a43b070a3b83b53d90d212f3b454c19937300039707f0cb1cd3b93fe7db16e5251e336c00006639707f, 0x4b2097db1001d01d00000980cb3b936470516e7681003933640002573e00983a10cb1cd0173b97053fe10016e7e63e00002572093e016e3a43b03594f66fb3e000025704b2093bf3df42b5ec5b73d57563d67054f31005543cc36618c1a13f2, 0x31d76f63464834433566b6c86f17702ef3d12573e036420904b1d030d41e4f31005543cc39e5122921c137b37a35917035d3ee3690b83930002573e036404b75f75e20916e1d070539739839a7343d67126ca7563883d57cb2327521d0000364, 0x75d00030d3bf2f442e37a1f47da71e07f09741335f7cb41441503314f36723f23d3f63f81cb75a0001cd3643fe7510003d10974a639d3f420936c3644ab00030d5120e93f400039741e4a63d100076e6d066f67a6b37b16b27f369a80869976d, 0x6357706b26eb3356f135232c65433b6b37b15966d033362669a6f035564f64e66f3d10974ab75120904b7cd4f330d5123cc0683f241355437a3ce25842e1f975a41428675d6ae6aa3112a62175723d10003203426db6923453052173112a6572, 0x3977db75f75e42b2327c60003b03b83b50d23b41991b04e23b400004b75f75e20916e76370539739839a3d67a67127347563a43886ca3d57cb23275276300004b75f75e20916e4f67db1004f33b023235a52a3e53a527676300076e67a39362f, 0x3b93641e37157364053b900016e20904b7634a63977db10035a36839d39c38a1051143b47683a57cf4843563e70b81b23ac7d40002093d97c64137634a604b39710039c39d16e35a7db7683a57047cb4154143be2ad23e7cf00004b2097634a6, 0x1de54653d16812b1481a02432425516535153e92da2217e848e0c30007bb2422420007ba14814800012313e15d5765e11de1dd69d1de00064e64f1773d10006b37b139362f63576e67a7706b26eb3356f13526266f05966d066f3d116e7d409d, 0xce0d02782792623863817c21cf6421b23d13cb1153b71800c34d80fc12313e15d7ef0c30004d812313e15d50857620f0fc00063567a62f7706f132c69a3b718038666f6b37b135262630a5966d06543336f06c46eb63e76a64f6ed0c30fc5b6, 0x6cf0fc0006b37b16b276e67a66f6d039364e62f76a63559663e7706eb3356c46f16f032c35269a6263b93d207f0462577be7e17053970704230983d60f77c970b68575642504c79f2b430a3d536b1c907277546867129f2907de7d03603dd7b7, 0x3b900032e6c976471732f7797a17a37a53f37a88086183930006b37b11a06755856cf6ce7f31de22133465565b8032042da00069b65a6ab32d80366b7d32210003423436936e73451de0000ef06d08510412b1a000017619643212b000106104, 0x2201c17bf3f207d20348a7da0007bb2222220005856ba7d90007bd0430430004b506e4b944009f76e00064e64f1f35b600037a3cf5150007bf3f264e64f06e06e0004b564e62f62166f31564532e1db6c97647177ac32f7797a87a13f37a37a5, 0x35d16e09739e37a3690b83dc0d13af4845b75154b51163f27cd2583855b630d7dd4134143e142e51237476e0430917d902a7e276e0004b55b606e7bf6ed62f6217e332f20a30329757c57622230c4b904304569c69d7da7e20007da33c7da000, 0x34c3061f76115941d84b90007bb0d37e80007ed5b71a14b506e3f264f64e62f6217e20434b946524b07e63665234c8083196eb64969b3277e400053f7d932f7e20006d11a15b753f53f0007ed3e50703d20c50171dc6f40143ce20937b06c1c1, 0x34c3061f76115941d86110007ed3e50703d20c50171dc6f40143ce20937b06c1c135d16e09739e37a3690b83dc0d13af4845b75154b51163f27cd2583855b67dd41341406542e30d51237406e64e6ed62f76e7e40914b944024b7e80ba63663d, 0x4b91cb24176e7e20437e44657e80ba02161124b5345a61353005e56110000c60434407e40000705b71a152f0c50171dc20916e30d0977dd4137cd2584143e15127e309130c4654400217e80ba61124b5345bf1353005e576e00020930d63663d, 0x2177ef7f200021c3142aa5787ef00020a2973035777e40003e50700176f40143d23ce20937b06c1c135d16e09739e37a3690b83dc0d13af7ed4845b75154b51163f27cd2583855b67dd41341406542e30d5123741a106e64e6ed62f62152f1dc, 0x9130c4655bf02130057a7e20005b71a10707e24db07e48a7f63005bf7e20000dd05b1624397f60000c50dd7f55a85a800001d0aa7f500064f64e6ed63663d45b34c48a6eb64907e03c21c3142aa76d7e43276ce69b1de3196ab6527d33112a6, 0x7ed1a10173ce1c13d220937b06c36935d6f407016e09739e0b84845b75344b564e1787cd13501437a3dc0d13af1e65151163f22583855b630d7dd4134143e175942e51237406e6ed62f6217e80ba5a87e24b95b84b90005b71a17e31cb2417e2, 0x39e7dd2583691160b84134143854843dc0655b65ec0d13af2926111d50bf7f224b4b94b90007ed3e51a10173ce1c13d220937b06c36935d6f407016e09739e0b84845b75345154b51163f27cd2583855b637406e1354b943e4e50214b90003e5, 0x1f764909911233645376d0ea32727a69b5f63191d37274974fe1fd01a0007bb0ea0ea0007bc4534530007bd7bb01a01a0004b562162f3933b964e7ed0177123f21c13d23e53ce06e20907016e6f418c37a37b5153740977cd30d01442e06c35d, 0x6eb1f76490991121ae3364972ca54b11e18557343c1dd0857d94970007ba18518500065276d31932769b4970004b93ed7cb3b97ed0177053d67563d529f29004e3600d00cd4b562162f39364f64e6ed5df5eb2ca03f01a28063663d34c1066eb, 0x57f7d969c32f01a0000c61dd57f4431ec57f0007bb1ec1ec0000175a86cf7d93341dd54b57311e5a800001708510419646d43212509f5731ba11e5275a800001d1ba1ba0003b92df4b93ed4b562162f39364f64e6ed7ed01763663d45b34c106, 0x177053d67563d529f2904b564e4970c61dd2805875735fe1be1fd05345e45009f1be0007bc4504500003b97ed0177053d67563d529f2904b93ed4b562162f39364f64e6ed7cb01a2df0474972805fe2f00533e95a82ca6527ac31969b0730f7, 0x43b05511d1361255710550007ba1361360000730f71804364970003b97ed0177053d67563d529f2904b93ed4b564f64e62f62108532f5811041966063457073201be5df2ca76d65831969b0730f71804361be00062f1961044b93ed0853b97ed]
private def sub_c_0_4 : List Nat := [0x1254c01c24692424bf06a0520001c21dd5b84c000001d1c21c20001221236c90550007752627d027936716c3e917705505904160f5285b00520e209f1c30ac4400520007752621062793671b23b701749703269b1de31965a65225010b4c053d, 0x2793670d00ce3811b23b764e64f2b33ad4b93ed7d03b96ed7e37ed0175df2ca03f0526067d918d0ff1d610b44543912505200077526262162f3347d027936716c3e91b23b74b564e64f1770cd3ad6ed7e37ed01705205516113e1855e1576041, 0xd00ce3813677b740916c3e91b23b74b564e64f1773610177053d67563d529f2901e72b33ad62162f3931be6c96755856ce6cf1060522df7d966b1dd31957369b1fd0f71805a54d815f0520004b562162f3936cf6ce5856756c936b3a404e775, 0x6cf10626215f1be1251c25b80e209f26d1241da54e1240004f54e628026d0005731ba1fd1d74ee1be10b1be00027966b5ce31926d6531be0004b564e62f13e29b5eb2804cd53709f15f0004b93ed7d07ed3b97a67757de3dd2793a436b04e360, 0x7053d67563d529f2903d91e72b31cf38c3d87b73fc0723ad7d07e130a2fc62162f39301a40916c3e90520475df2ca12408532f58110419676d34549770769b32031965801a0005df7751cf38c3d84b56ed62f6217e364f64e7ed0176c95856ce, 0x36b3a477542907f0467be1c97de42304e7d03dd7b70cd3602794250d03670ce1e738101a3c43bb7cb16c40901a0007ed3b94b93ed7a636b3a47754297be04e0461c907f7de3dd2793673600d04230cd4250ce3811b23b74b564e64f177778017, 0x7f30d20901a0004b93ed3b97ed0177a63a401a20121120907f0462577e17054232fc30a3d60cd7564253d503429029f57301a0007ed3b94b93ed7a63a401701a25738838d76939b39a4297cb1163f836241b3f001a0004b93d97ed3b93ed7a6, 0x2805267a16c00006d0ef17643315f0007b96e31240000ff07c18d4390690000731800f743705200019608510443b0470000174b93ed01a07016e74b06907f7d13bf30d09771e7d05124133eb3167cb3e941423f01a0004b93ed01701a6851f4, 0x26d0000e21b43f61b400005301b0375d901b0002df1dd7d92110001261256d11f40001763d17b14b57b43f13046b36d26b410a08f1a204705206963565b3461247b816c66962a0281be0006d110a15f28e34d6eb3356366c46f1047352626304, 0x16e7a60723a370509870b36b7751c97de3dd2797c27be42504c3a53600d00ce3811b23b71be7d07b73861cf3cb3613d67563d529029f7e130a2fc0551961616c96cf6ce13e1852625761f41c22115df01b5e103f0415294691b408f43f5d109f, 0x3b71e736b1b429b3c42805fe2f00535d421124253d17b5464e20b10b100045e5280412110006ce6c91b41fd1da5735e12111b40006ce16e3b736b5761f41c221153555101b5e11b410e04143f43b09f08f5d11b40003d225707f3970464237c9, 0x36b7751c97de3dd2797c242504c3a53600d00ce3811b23b71be7d07b73861cf3cb3d67563d56423613fc29029f7127e130a2fc6755856cf6ce2620b105949769b1de31966b0666583493206e16926e032b0b10006ce6c46cf5856756362b416e, 0x2577750461c97de3dd2797c24237c942504c3a53600d00ce3811b23b73d67563d564229029f0723a37e130a2fc0c326d0b10855813452145234974d86941591366000b100063607f70509870b3d27be2b426d2573970464237c916e7a60723a3, 0x4237c942504c3a53600d00ce3811b23b73d67563d56420723a30c36b37b10fc2da6ed64e64f01a0b13356eb64964877034d35269b7e331965b6652041e533e7d90b100063607f70509870b3d27be6b37b164e2b43976b201a64f6ed16e7a636b, 0x3974230987a67c970b36b1c907277542504c3a57de3a33603dd0ce0d02793817c21b23b70b132e6c97170851041961a07796ed64e64f01a5813452144978086180b100016e07f70509870b3d26b23977a636b2577750461c97de3dd2797c27be, 0x4161ca2193d401603100039716e2113a40c43b50927c939d39c4270d126d00039716e36477325f7cf2093ad39d38a1cb0b93f721100039716e7d820904b3b01007cf38a12e1b40000174a676315900016e0c36b37b16b23d207f0462577be705, 0x3f27bf09e3693583b71cf0b914c3f87c04133c323b23b0004120d23dd3160003d20cb2093753f24203bf3c83840673cd2da00016e3d21e32093ba1c17bf3f20673e23890927053973983623d60d275642740404e70d3fa41a41f0310e4750418, 0x6397e758133168f34570672b7074eb23b01a3971003801b435838338300016e39730e1003801b43b839c39d69a0f926d1f86f51b22d335800034d3526f123b0003d937535e3f27bf09e3d82203c03ca13236935823b0b936a09e0003d83d935e, 0x6f52d12207db3163d03a33e93a30000b96393443311066384d80551604fe5d81ee0514e64b20a23a30007bd7bb0510510007bb2b22b20006b37b17666756946b27647a17a37a53f37a075b6951f73350c365733e65176d0b130e16e6ed64e64f, 0x6e66e733f3c00006b37b17666756946b27647a17a37a53f37a075b69576d69969a0b130e16e0c339710035a36839d39c3800f81b44f63b821126d36c3a43b56fd3f21c13e570236a1f80312da2095ec2b24137dc07e74f3d909e27f29723c0b9, 0x6481063354d80551601854fe5d81f61b815205150853845d1081430a250d1080007d36833eb00027f2b22dd2a05e73a30000c376667565733e69969a6946b20b11596b37b17647a17a37a53f37a075b6953833a331d31c6936383453c0383000, 0x3a02703fb1503dc3f27dc6fd41370223c3e909e5b75ec3b535a0317660c36b37b169469a69976d65165767533e0f838307e2976f52d11086ed64e64f5813457076933586f74b76483351080000d27660c36b37b16b22b227f3a33eb31d6f75e9, 0x62e6343583516533830006cf6c72972d132b5f33580001b23276eb3356f16f032c1151b03556921101ab4e31600006b20b115916e30e3971003801b44f626d1f83b839c39d21136c2093e53d93682da22036a0b91c174f3160e81b23a47db3d0, 0x4290002203532134924270002da6b37b15b606e64f64e6ed2201c13f27660c36b258134570732065807e7da38369b21462168353209148a49311e1f44654090006b37b164f64e0c37073206ed0d27666b22ba2861606495074eb33533e6e9343, 0x3d0003496e86e93544f500013415256b4c00001dc1dd6d14b900030e15939716e1003801b44f621136c2097db26d3e53d93682da2206fd4133a45b75ec3b535a0317021c139d30a2fc49249310e2dd2a04297d71d54455730214a600001d760, 0x35a09139c39d21136c2093e53d93682da22036a0b91c174f3160e83b81f81b23a47db3d03a02703dc7dc6fd41370223c3e909e5b75ec3b503130a2fc4a61f44b94297d71d503d4b043e0a003d0003f209103d0216584c04f53493204723466ea, 0x3a47db3d03a02703fb15070209e6fd4135b75ec3b535a0313f27660c36b37b16ed64e64f06e5b64095856cf6ce66b10619909142703d69d7da3336586203493203486916924a603d0000f81834d84a600015939716e30e1003801b44f626d3f2, 0x7e5ec5325374c624624763c2460005ec07e4b253700027f2b28036e33456e93434096cf2972d15e95280006ed3244090001086b20b115916e30e3971003801b44f626d1f83b839c39d21136c2093e53d93682da22036a0b91c174f3160e81b2, 0x6835a865b68f69d69b0c36b25375463341036795b831c54600043e11e1d543160b1525b80008032045a800065222054657f69d2035a50000952183544a757f00068369b1b27d269e69310e1a53456e735465a0f81834d95460006ed0f3537000, 0x3dc09e1c17bf3a46b22465375a533133c10367954618331c1171ec6384314a318572755c24600069b2b21b27660c36b37b16b266b65268358507e2972d13a369d5a869368f65b3456e73545465327e365a10e1a50f81834d95460006b37b1766, 0x6b37b110803d2b227f7f369752869368f7d334509666b6e75852182972d124605106a5d84a315e11b1d255c03d0000c37667f36b37b10d23fb1505287d366b5852973eb2d13a368f2093e53d92da6933456e72183543f265207e3c009665b69b, 0x10800069365b3453346e66e765a3541080006b20b115916e30e3971003801b44f626d1f83b839c39d21136c2093e53d93682da22036a0b91c174f3160e81b23a47db3d03a02703fb1503f27dc6fd41370223c3e909e3b50d235a0312fc7660c3, 0xc36b21586cf33e5813453831bf7da6a91580006e96e83541bf0002862ba0d22091061993432460f94d811b1584fe1bf5286c914a5816e93451580001d81fd5991f44b95315280006923456e32e12a65f724600069b32d67910852864e64f319, 0x4f63b821126d36c3a43b56fd1c13e570236a1f80312da2095b70d241374f3d90b91b22207db3163d00e83a02703dc3fb15003d8081087f364e64f3196781583053456914eb32016003d0002093e53d92da6b37b17f35b606e64f64e6ed09e766, 0x7cb35e3d915812f3ca1b40003d207016e14b0971580007bf3f262b6b37b16b264e64f06e5b66263057ec6495073350b16de09a21d4951080006e233d3226360b100016e7660c36b37b16b20b130e2fc30a15939710035a36839d39c3801b4, 0xc36b269b21126d3eb7d366b5852972d13a326d00065b69b35e7bf3f232d1fa0746791063441993346547ec7f410e5074df3282466de26d0007bf3f23491bf4ba6ea0952184a324600062b6b37b16b264e64f6263053197ec68f6490b1335211, 0x27f52832d6793443346542217ec3425075463283356326de0b16e73a00006ee6ef3285460003eb7d32dd2a066b5ae5852bf2975e75280003ca3ef62b6d17f32ba2867ed2dd2a05ae3835dd2bf6cf15719955c3a00002972d15f23830006d1766, 0x3fa27010039c39d35e35b3b03b50d236a0b93dd0e83dc7043d05ec3ba7020643cd2202fc1c17bf62b04468f31032d1fa0745d067907e1063346545284be7f410e1fd0a44fc0a400007432d1fa49852800062b6d17660c36b23a069b65b2112b2, 0x3ca3ef6b25ec1b43803682fc09e6d17660c36b37b126d1431631263a02660a43495a56d46362dd3355d96eb0082e834d3105c65462286040a40007bb2e82e800034932263f5a500065b69369b3f216e40c3973d230e7dc3e51e32093757db033, 0x7f369b0a46ce2972d13a36d43eb6d50911fa07421349f0a400003d16e3e53d21e32093ba3f240c39730e7dc7020643cd1087f369369b4f441327f7db3751007043e235b3b03b52b20333fa27039c39d35e0d236a0b93dd0e83fb3dc3d023c3e9, 0x3e51e340c70230e2093970647dc7db3ba3751004f43cd35b7044133b03b53e21080a469a8086752972d13a32ef3eb31d0a400003d16e3e53d21e32093ba3f240c39730e7dc7020643cd1087db3751007043e235b3b03b54f44137bf6d17660c3, 0x2e02a55e040800006438d10e1060ef44e3a70002093a77be3a00007cb41316e5824683c775241126d0357d036d40806726d00001d76c26d0001a219617646d2660003b63b81a219617646d1260007ed2ef31d10800003d6d116e7660c33f23d2, 0x3851e81e80003b63ca7133c83e745100001d7713a00007cb4132207650cb06d6d108f6b24442fc6b37b126d3a03630e339736011639b10e0ef3a73630007bc4513a700076516e3893a742b2742904121c93634112c736300031040841100042b, 0x1e81eb1e80004173893c704d3d93c81323ef1eb00025f7050983d67564043971eb04d3d774a1ea71142540170d70e70f04d0001eb25f7050983d67563d54223b10d035604e04d36e3627cb3ea3fd04d00038916e1b23ef3c84181eb14d6ca402, 0x70d70e3f236036770f7cb0e70d06ca40171104d3b63ab7130b523d3e739b3863be0e41ea41a4037c904d00025f39704671520904d3d93881323ac1cf3f83f60b404d00004616e7152094173893c725f7053973d675640470d70e70f401711451, 0x1160cf0e67df39e41c0d20e400004616e71520904d35a0e41ea7cb3f235b06704d00016e35a46f3673566312747290b527938b3ac1321ea00016e35a3813ca46f3673560b53ab27423f4140e400016e71504625f7053973d67563d5404274468, 0x3ac3f70b43ad1333d92203cd37c17040a1ea0003973873bd0b61165c83ac39b3ad1700d241c0b60001e816e71504d3873bd0e425f7053973d67563d52744683f23673567cb0b61165c83ac39b3ad1700d23fd04d00016e35a3a53f23673560b6, 0x2744683673560b672a0b527938b3813ac13258c3bd0e404d00016e1e804d4134683563673f227404671520925f0e70d07053973d675640441970e70f4017110b61ea39b0b51163ab3f836274a72441b3f03880b60001ea2793f83f60b41ea000, 0xe40004f638839b39a7651160b60000c316e6d176667508569a10808f06d12612f6b269976f31d6346b37b16412202663b719a6f51a647707735d04d3880f910e1064d604d0007cb3631514137c94003a004d04d0001e804616e71520904d413, 0x10035a39d3680f910e1063564580777c32094f47db41346f7cb0b60000c316e6d176667508569a10808f06d12612f2204440cb04d0b61e839707f10020935a38936835646f4687cb41304d0000ef1040e444e1e80006d110a7ed2ef7f331d69a, 0x856b269976f22044416e6b37b106d31d6416486347ec3356e26365a504412612f04d0b62571eb0172093d823f20a1f248c04d0006d12126d56d421323f0003971ea4f62661eb00039738007f1001ea00006d6d110808f08544416e1e839707f, 0x21208f10a44725f0003a13d82091eb00021d2202570b610035a1133a10cb0177e60b60004f62572202093d80f03e712f70a3b04847c21cc1130004f338839b39a7651160f000039b39a1131160f04f70b600003d6d10a469a10808f0c3766675, 0x8f08522044416e07f1001eb2660cb2097db38c10e1064fa36336e12f4a03677751cc26600008f3b63b80471a236e0001ea36835612f3b81a219643b36300035a08525f3e726636812f06f35626600023f20a48c2660006d16357ed08510420a, 0x10804d6ed64e64f5b66266486343057ec3355076360b16de0b62667053970983d60e436e75612f3d53634685823d825f3c836d3a46fb04d00058e7cb41641703515036d36906704e70136d0007050983973603671cc7756fb4b10b73630006d1, 0x177752093d07db26d0004442663974fa0cb1cd5257db26600016e0174fa5827053d83d672e7563d54683c73c87cb26d0357c93743a025f26600041316e46804e0677523fa25f0002200a444403d62b6d116e7660c36b37b16b269a69967576f, 0x7ed5b66267f13057ec3106495073350b16de3550b626626d12f3b63b87d836339707f1001eb20939c39d3e77db3b02c736e4137cb3be41541423e2ad04d00029040836e0007f37ed6d11a208f0e405236300044416e3563673631cc07f100368, 0x26600007f16e1cd2664fa20970c26600044431007f10016e35a4203681cd2094fa2fc2c737036e4132767cb3be3c44150b66134ed26600038916e3a53e63b73b61b26313670b60006b20a44442fc03d62b6d116e6b37b122004d7f36ed64e64f, 0x73b3740983d61e87562573d52c736e1e800073b70509803474620937437400038916e7504442c772336b3747527cb4513c841814d48423d7c23740003856ca37400004670b4237c942503403400044416e07f1002667db2093a10cb0175257e6, 0x7757de2b40d07c93dd4252790ce2e67c23811af1b21775531770002c736e36e00064837c3870006ef6ee35537c00004d6b20a44442fc03d6d17660c36b37b17f306d69a69967576f10831d08564808f6413357ec6366e25a5044310266705397, 0x4253d546827435c1c97750ce7de3867b71770000a403d7666b37b104d1e864e64f17704d0006b24442fc62b16e6b37b13253056417ec5073873356360b16e26de3103552667053970983d67563d573b37446827435c36b36e0462577be1c9423, 0x7b16b264e7ed7f130514d37407f1007db2093a10cb0175257e61770004443102fc16e1cd17720914d3d93d73a473b70a14d0001cd20936e3703d93d741336b3e74847cb41541423d14d7c214d0001cd16e07f0462577be7053974233d67c9756, 0x69a69976f31d6486413357ec6366e25a504414d37407f1007db2093a10cb0175257e614d00004d0a444403d16e7666b37b16b21777f369a69976f31c6486413357ec6366e25a504414d37407f1007db2093a10cb0175257e617700044416e6b3, 0x342091310004446d116e3d97db3893d73c639773b1770b739a0e475869a67510820a08f2125871e80003e74842403c74227243ad17700044416e0983a109d0cb0173e87057367db13152513100004d0a444403d16e7666b37b16b217764f7f3, 0x3ac04d0007c720c2693a02763b11df2832760003a016e39773b37036b4843a53603b139b7340b57473e80006d10e475869a67510820a08f2125873b10006d107f2573970e475869a67510820a08f2125873a00002097be70b1e91e80001311e8, 0x983d67563d514d2575527383eb7f432d6541e80003d73d93102fc16e2c772336e3c617714d0006b37b16b20440085a53356361310000a444403d16e7660c304d14d1311cd1e83d93d73e73a03e81004fa70a38b70c48427636839d3560b81b2, 0x16e07f0462577be70539773b4230ef0983d67787c97564253d51e767146827435c36b1c97750d00ce7de3813dd58c2797c21b23b71a05856cf33427665432d7d366b2830006d17f408f10e3a727600065b69369b4446d13d93d758470539773b, 0x1002667db35a2201cd1eb38c1134fa70c26d36e12f4133813e77cb3be41541423e2ad1e80004443102fc16e70539773b0983d62c77467567237503d536b36e37422038b1cc7754840f037400038916e7c274712f36045125f38b00006d65b69b, 0x6cf33465508f10a3a72010000a440934b6411e80002ef7ed3240a400003d7666b20a44442fc04d6931313101e873c07f7050983d60342012167563d52902a557404d0000a444404d69376603d13131069b2116b22fc16e0c36b37b11e8283374, 0x2b37e12fc01a69b3196ed0476c932e66f5856ce6cf66b2622df7d35513433531614f56ab65810133c51f2a42a13c41610003464ba69d29f30a5df1d72c157354e1c21615b016100076a67a32e28300015f6b276b0692110003976d106d0ef1a0, 0x6ca36016100004b2093aa3703d32fc2a12a100029004b75f75e2c72327f14ba4116e32a10007d870b7be07f6853aa0464237c942504c4683600d00ce38121127436b7751c97de3dd2797c21be1b27b73861e76423fc39429015f6b37b164e64f, 0x27446867136b1c97753607de0d00ce3dd3812796427c21b23b73632017ed62608f10e1a216116100015f6b37b164e69b64f3192112830476c932e66f58566b7d301a7d83aa16120904b3b02a17cd3897db74675012e6fc3c836b7757cb7527aa, 0x2ad7051007db5844fa35a26670c1132203707626131eb38c23e3e73be11300073c30e3102fc2017db73b37414d14d00036e42b20100003d04d4ba6b37b11e86ab6576d116e7660c33d207f0462577be70539773b4230983d67c90347564253d5, 0x245082010f514d4d826600045e4320a22010002972d13a317100069b6b25077bf3f27660c36b37b16ed64e64f06e5b664953231966507e48b11e1ff46c49514d0714760710007bb17114d00030e16e73c14d7364133d509d7cb7564154143d6, 0x69b6ab3ba3843cd0713352666365a56a907e17100d2b227f2dd2a03d023c3e93ca3ef09e11714d1525d905e4882c12102100007660c36cf6ce00d1061993094d856e0f51494e22c10003ca3ef2091d51fd1ff5af2cf3a32972316cf6ce106199, 0xe12c100001d1c81c80006b20c376616e03d6d162b04d4ba65716130e2fc6b37b11e86e96e33101137bf1e37023e535e40c1ea39710039d39c3f24f44132097db3753a53b03b57045ec3e26f836a7dc0333fa2700d20b93dd0e83fb7f47ec507, 0x39d10600d2b269b2dd5070333fa27039c0d236a0b93dd0e83fb3d023c3e96f85ec09e7bf3102fc62b3356365a52662102c10f55084e21d819f54e0f500030e1000e10c90b00f55b24d81e011b15759a0f500001d0b00b00001c812c21d4e25d5, 0xe83fb7bf0f554638766b53709150d44e0240f50006b203d04d4ba6e36b37b11e86e916111370216e1e33f230e40c3974f44133ef3ca7660c36d12097db3e53753a53b03b51007043e27f46576ab1ea3ba3847dc3cd7ec0711716cf6ce19935e, 0x1b60006b203d04d4ba6e36b37b11e86e916111316e3e535e0c340c30e39710039d7666d17021e33f24f44132097db3753a53b03b57043e27f46576ab1ea3ba3847dc3cd7ec0711716cf1066ce58527f69b2a010e0333fa27039c0d236a0b93dd, 0x3dd0e83fb3dc3d023c3e93843cd1b43ca3ef6f83683ba1ea1c17bf6ab65762b7660c369b07127f2b21715856cf6ce1061994a63336aa0f506a0515d916305e4df43b3530240826403a350d4c51d80eb1b84fe0710001b81b66981b800001d1b6, 0x5a56a92c107e49548b09a0611fd5d55080b00710007bd06106100003d6d116e1616b204d4ba6e36b37b11e86e91131e320930e40c3977db3f23e53753a53b03b57f41007043e22dd7024f44132a035e39d10e7ec7dc0333fa27039c0d236a0b9, 0x6e91133f216e40c3977dc1e32097db1007043d04f44137023e53753a53b036a23c3e93ca3ef6f83e23b53843cd39d3ba09e1ea35e7bf3106ab65762b6d17660c37ec7f45072a02dd0717f32862ba06e5b66493833356cf6ce00d636106334199, 0x3ef2093b03b530e1001b80551991404e66791ec0f84fe1b80007f369b3ca3ef30e1006d14a667967d3346553a323102420114d4d855c0bb1b800006a0515d916305e54e47714d05e0002bf2cf5af0f500016130e6b203d04d4ba6e36b37b11e8, 0x716266417f353769b0f51b808426633433b6cf6dc2972e52aa5fc03d00050762b6d40846d534e3346ee67933532b2102660006e16c733d21000016e2093b03b52b227f3ca6d12a02dd1713a36cf6ce02414005e1061b81b80007f369b27f3ca, 0x53004d00016e7660c36b37b16b203d62b04d4ba6e36571e86ab6e916130e2fc3101133f27bf3e51e340c70235e2093971ea09e3751007db4f47dc3a570439d39c0334133b03b55ec3d03e26f83fa3ef3ca36a0d227023c0b93e93dd0e83fb150, 0xc36b37b16b24ab3da39709755439d18c1583f42582093fe37e0cb5c22c740f5ec02204d1616931311b86f81610007222e05301b80000cb3a16d17f369a67510820a29707116100027f3a10cb1f22122a057c0710004ba1e86e36e97222e06f8, 0x6ce6cf5853741de3452216e333480365b38b00066f27f1f22ed36e6756cf6ce7f31de6936e980337400020a29756c36e0007bb2ed2ed0003033066cf3090003d241e09739e7cd7250173e472639d0e85a940f2660007cb3d230e3f276666f03d, 0x30e3593b335e27f1f22ed36e6756cf7f369b38b6d13a02ef7f40843347d26543eb32d38b00027f2ed1f22123943a00002a030b56d3940007660c37cb16135e3d230e35966f03d41e2661cd3b320930d09751237a42e30927f1f22ed36e6757f3, 0x3920003d23bc0977fd3f27cd0331c162b1b96d11f235d06c0f31f836939e12e0b80a11163b738539275971e74b2f74133cf58f27f1d51ba56d5bf5a62340ba3a637f12f39200076666f03d7cb3d21612661cd20930d0c341e09751237a42e309, 0x3693cf70335d5127fd3f27cd0332ed62b6d11f23925911bd1d80f339e0680b80a11164134143dc5c15a738527f0d156d3af2340ba3a637f12f06800001d1bd1bd0007d03d23bc0971c12ed2092513cf35d06c3927030f33693af39e0b80d13dc, 0xd13af3ee75962b1b906856d3920db2f758f1d51ba1fd4e64f20c75ae60a23703643f0580266c16cf30603600056d6d57f462b1b95911bd1d81fd58f0d94f04e50c75b060f2370364880216a46a33003920007d01c13d23bc0973e420925106c, 0x1703692793ee5ec42e18c7bf0363a005b6d47f434926c1a446507e76d6587f369b32d1fa07449e0680007d03e43d23bc09720925106c3cf7033b77dd4137fd3f27cd0334142ed1f26d127f3946d57bf6d40902ef1c135d5120e939e3690b83dc, 0x2195120e63855151c17bf6b37b16b262b1310686ed64e06e5b66267ec5076493350b16de21d35509a4940c70007cb16135e3d230e35976666f03d41e2661cd3b33f209736603320955437b38c14c2195120e638551523f6d16b237a0651c130d, 0x3692793ee5ec42e30e3b355418c36635e3f26b37b10c73456e66e73491aa09635427246607e76d69c61e30532264f63663c3a07f33353c06a06da6d922133b0c70007cb3f21613d276666f03d41e0973662660331cd20930e55437b38c35914c, 0x973e039e36420904b4f35543cc2921c137b37a3ce35d06c3ee3690b822100041351230d39e36839d38a52a75a37f2170e81f914f42e4143112862a657214f0006b27cb76666f03d3d21612661cd20937a35914c0651c141e09751230d170, 0x3f26b37b10c71e50684ba64e06e6267ec6493356365a517824b6a945d07e0680001cd20930e76666f03d41e55471e0970c36b37b16b23456e333e80367558564e64f14f69b31966b0663496581e50000972210661e536c39d20930d5120e9066, 0x18c35e6b37b16d123f0c73a00366d405b26c1a446507e76d7f36934ba1e86e91e50006b37b16b27ed7f10c70007cb3d276666f03d1612661cd20941e09730e55437b38c35914c2195120e637f6b237a0651c130d1703692793ee5ec18c36635e, 0x5f82722af0007bb2af2720007666ce6cf6b37b16b26936ea4eb3423276924b76eb3352210000687cb3d276666f03d1612661cd20941e09730e55437b38c35914c2195120e637f6b237a0651c130d1703692793ee5ec3f236603338542e5153b3, 0x27c27c0006cf5857cb3d22661cd20937a35914c0651c141e09751230d1703692793ee66f5b730e5541a15153f236603337b38c2190e638537f12f39e3dc0d15ec71e18c35e7bf3436e92a614f69b31966b06609142766546554053202103e5e5, 0x41e09736603330e55437b38c35914c2195120e63856b37b10c335e3b330d37a42e3090681e53745b606e64f64e6ed0651c11703692793ee5b71a137f12f3a66b25ec18c6cf2213432af6e922227c3112175341356363356eb6497ef27c0007bb, 0x30d37a42e3090681e53745b664e0651c11703692793ee5b71a137f12f3a66b25ec18c27c20a2972af36c36e1532e853459e24211a53824200022253413515359436c00069403249175a1f95702af0007cb76666f03d3d21612661cd2095153f2, 0x12f0681e51a15b73746ed06e5b624269a69976d6516576750f807e7da33e29746554069305b02a0452f66037d71384d31380007cb76666f03d3d21612661cd2095153f241e09736603330e55437b38c35914c2195120e63856b37b10c335e3b3, 0x35e6b37b16b220a2975815b56d165134521475a1f959e2420006b27cb76666f03d3d21612661cd20937a35914c0651c141e09751230d1703692793ee5ec3dc3f236603330e55437b38c2190e63850c342e3095153b318c39e35e7bf6b37b137f, 0x24b2725b400c00076666f5b71a16cf6756b25ec03d30d18c0c32213436e93112173465a153f1f91b703253811a1b70003d23f93f51e62090973ed35e3f439d27c00076666f03d7cb3d21612661cd20930d0c341e09751237a42e30930e3593b3, 0x41e09736603330e55437b38c35914c2195120e63855b606e27c39e37a0651c130d1703692793dc0d13ee5ec42e3b318c35e7bf0c31a15b72921b73456e33052a631121734634300c53f7d97ef1cb09142764946569d33502133303e6365f876e, 0x55437b38c6ce10567537a35914c0651c151230d1703692793dc0c342e3095153b335e00c6d12a030b5b56031da27a5e10d30c61b70007bb5ff50d0d30d30007666b37b16ed64e64f1386b201a2426ce6cf7cb66f03d3d21612661cd2095153f2, 0x1703692793ee0c342e3093b335e1b775a0542e80d869b03231915666b51809126c27a56c1224d712f1a43a64632271b70007ba1561560007bd0540540001617cb3d276666f03d41e09739e6b37b16ed64e64f1386b201a2426cf2661cd20930e, 0xd869b03231915666b4d743609142726c12f1a45404650791cb0001617cb3d276666f03d41e09739e6b37b16ed64e64f1386b201a2426cf2661cd20930e55437b38c6ce1055856756c95153f236603335914c2195120e63855b637a0651c130d, 0x3330e55437b38c2190e638542e5153b318c39e35e7bf0c36b37b16ed64e64f06e5b601a2426755856cf6ce1051b71411cb00c6d123f0c76262a030b7ec6493356365a524b2af69b31966b65809126c07e4b000c0002861f95712af00075a054, 0x3692793ee5ec3dc0c342e3093b318c39e35e7bf6d162b1e57ed2a030b2426755856cf6ce29b1055b51221da1cb5e16030c627a0d30c60001386b27cb76666f03d3d21612661cd20937a35914c0651c141e09751230d1703692793ee5ec3f2366, 0x6755856ce22110534365a6ab14f69b3190f866b51809101c2274c301c0007bd01c01c00038b00c7cb76666f03d3d21612661cd2095153f241e09736603330e55437b38c35914c2195120e63856b37b15b606e64f64e6ed6b237a0651c130d170, 0x6b25ec42e3093b318c35e62101a33437f06812f3a601c20a70736c32036e15353446b24b07e63676d6583353196eb64969b32701c0000c36213346b201a6b37b164f64e3d276666f03d2661cd20941e09730e55437b38c71e3f236603339e35e, 0x30b5b56c96ce1da1fd5e10c50434880214ec5730d90680000c338b00c29b7cb76666f03d3d21612661cd20937a35914c0651c141e09751230d1703692793ee0c65b730e5541a12415153f236603337b38c2190e63856b37b15b606e64f64e6ed, 0x3e07962052f30f2a41dc0c557643b12200c0000c67cb76666f03d3d21612661cd2095153f241e09736603330e55437b38c35914c2195120e63856b37b138b5b606e64f64e6ed37a0651c130d1703692793dc0c342e3093b335e6b22422a0212, 0x3d3d21612661cd20937a35914c0651c141e09751230d1703692793ee0c65b730e5541a138b00c5153f236603337b38c2190e63856b37b15b606e64f64e6ed6b25ec3dc0c342e30918c39e7bf29b01c2420686c96ce7d910509142746569d333, 0x17038c3692793dc0d100c3af00c0006b37b138b64f64e6ed6b27cb76666f03d3d21612661cd20937a35914c0651c141e09751230d1703692793ee5ec30e55437b38c2190e618c0c61a15b700c6cf63d24224b01a53437f17800c0007cb76666f, 0x67803d26003d0006cf6b37b17f36ed64e64f59663d63458132232c3456586a93294ba6de03d00065865234901c00076666f00c00c00003d01900c37100c00076666f03d7cb1c13d230e16141e35909755414c39e2661cd20906530d37b37a512, 0x80461e65c3220d30006b162a6b96b36b87b133c64e6ad3220c60000842ef62f33463433a33b6f26ef34c0c300000c65665c28d01c6b86b37b103d6792606d067833406864e64f31903d00069a6697f306800000c65665c28d01c66432d69b, 0x1e33e53cd2093d95b64271e500039707040c1da0007f37e363532733b6eb6f134c1cb0006b37b16ed6b76b81616d17c474135326066c1b70006b37b164f64e0c646a33d13830516100034634b6e36e933d13800028d62a0c63466a94f50d30c6, 0x3f240c42439f3977dc3740007f33d230e1da1e50193712422a628603835935e2093b375a1f937a30d21742e31157236c0003d230e1da10022139d3713f403820924200001740c3ed6f42210001da3f27bf0903d230e06e1c16ed16e7023847dc, 0xbd4131b31c00001ac42b1b30002dc2d030e71e29629f1ac4101ac00030230a5e11ac00016e3744137527201c038b4441b37181ac0bd0342097db3893c373b6ca36025f36d36b3e76fc0bd0004133f23d260d40c30e4f439738b00016e7cb3e6]
private def sub_c_0_5 : List Nat := [0x73a2d02dc7507563d53924183c817737400037170244430a30229629f5e139200037170273c01744430a30216e1004fa7db58470c7302d02dc3be7d036d7484a43783c13c538f37773d37273729629f5e137400016e35a3c94130b636d0007cb, 0x36b1c97753607de0d00ce3dd3812797c23d11a31b25511b70003964441c00980cb1cd3a970537e7db73c1c00003964442093aa4101c03743971007db4fa58439d39c1b37304154143be2ad23e1c000001737170244416e73c37470573b7463d6, 0x3283940006e36ac33d39200064e64f31936c00003d00c6b76b866465c6566b37b169b7f36ed64e64f0c31b762662e3452606e330566c34614a7c41cb62a36c3961c007f0467be7053970704230983d63f503470b6857564252df2b43d5274468, 0x37170244431330216e39f73b3a725773c39a7342d02e40d00e761b3a900006d08f10a0ef3a73a700001737170244431330216e07f1004fa73c7db58470c7302d02e43be7d036d7484a43783c13c538f37773d3727372962a95e239f000676677, 0x2201fa2184a23c300007f0bd1cd20930e31330216e7cb4fa41370c2962a92d02e45e23bc00037116e7024443023133a939707f10073c35a36839d39c7db58452a42046f26d73072170c3be6f93ab2d02e423e0b83ac14e4142962a95e23a9000, 0x3d23ed2093ce30d37a3a042e3c900039707f30e1003683c30195547cb3c63f21cd25874b15838526e30d38a35e42e3a03c300016e1953fe7cd2d00cb5c21c56fa3c600039707f30e10036835416e0bd35a1cd4202093bc3f27bf1c13ba095074, 0x6e76e63546da6d933b3cf0006b37b128d01c36c6b76b826033466e70039233d8036e66e73413493547c462c31963339433a6c56d934d6f134c3a93c33c916e0bd40c4447cb3bc30231341373b3a72962a92572d02e45e23a90000170197cb, 0x2577be03470b4232e23f54253ff3fd7762bb2744683dd36b7753602790d00ce7c23811b21811a95603d700037170244416e3971ea07f10073c36839d39c35a38952a58410246f53770c72173a3b83ab1760b84ca3ac1913d70007a55617a33d3, 0x15830d51225151504e35939e38c5651701161aa47d42011c2184a211c00030e16e0bd30230a1cd2093e073a1ac36b4133a57cb3f21ac0003a442b6fa3d05b74135d27cb2493e53e000034536c6e38036e76e635437116e7023d701737407f046, 0x3df3fe1cd25820915825151535e1eb04b1fa2184a204b00004b2097fd3894b15014207055125543cc3f237b25838c3bb0e604b00030e4101a11953493412d02dc11c7cd0cb5c26fa71411c0007bf3f20951c142d09730e4103541cd2582097fd, 0x3d207f0462577be4447cb3970704234130193f54050bd4252e26712744682bb36b1c97753607de11c0d00ce3dd3812797c21a91815601aa0007d07cb11c11c00015117040a11c00035434934130e1ac01941042d0977cb3f27bf1c109507411c, 0x39f73b3a725739b39a3887462097507347470b70b548438800036c3c32bb2bb0003c90bd16e40c7cb41329642b4443023bc3132a93a72572d02e45e22bb00001c36c3456e380368b6e66e73413490d335462c3193cf34c64b33a6343d33d704b, 0x6fe15f1a23bc0006d13973a739f0006d13d207f2573973a738800036c0082bb37116e70244430231338839707f10073c36839d39c35a38952a58442046f26d70c7307212d02e43703be3ab23e0b83ac14e4142962a95e22bb00037170216e017, 0x3bc7db39173c7cb37139100030e1000b639d36808f06d1cd2093aa7fd38a3f41ea4204fa58426d0123b81761a24333bc00030e1007c70172093aa20c7fd7db7722694fa58470c7303703bc4137cb3be4154140b66134ed0b600010a08f6711df, 0x4f415841441340c3e53ca3ef36839d39c2da1b41901a510210e4db3980003f27bf0740951c130e35439835e1003e536616e3712663c91cd03336820938537b5151fa2184a23950007f43883913953910007f438830e6d139f1000b639d53710e, 0x6b86b37b16b236c7f30683a966d1aa6d162b7f413833d4966e62bb34134923b62c6f231933a6406343883913953c303d0003c339707040c3c30001c130e1003982093a10cb0177c31f221239d39c20610253710e4f03c30003f27db35f1cd033, 0x10a44e3e000073942b3cc3d300075c00c6b27393c22fc2c72903cc3cc0002b91b73cc0002852f35db1b700075c3c273c0e516e3967db0bd39741f3c875077c03d00000c65665c28d01c1b732d03d00c00003d00c65665c28d01c6647a83f36b7, 0x6397e96345073873553353ea3e700023b6b37b16b23c264e64f5811133e87c834b6e93ea0003056de0b13e800075c6d66d808f6c06cf6b37b16b23c273c16e73939606d03d4683d300333523b6c80851263e03971005843687213e70001040ef, 0x34c74340a00075c73942b3c22f32852b95dd40800075c75f4010006b23f032e3f60006d169f1b33f00003536b37b100c6b23c264e64f6ed59631b58135763411362168335170750734a33b32c65a3ea0006c06cf6b37b16b26d66d83e76ed596, 0x34a6aa6e080311368b4110004016d16b275e73942b3c20e540a2324116c140a0004016d06d16b37b16b275e73942b3c20e53cc2320032556d73353446c76c835241100075c6d06d16b37b100c73942b3c26b869f2602dc29f30a4085960031ef, 0x7537701136e26e134341b0002556bd6b269f6b37b10033357f069c6d76d66513c24116c73344177f364e6ed75372c11341a0003c269769832d65a34334a68b6ea1134170006b26b37b10033353c23516f26f06c632733b33003269769832d65a, 0x6b26b37b100333569400c3533518047a96f241123b08440a0006b37b16b273942b65169f6d66d73cc7790037173353f640a41a08441b6c73523515073cc00065141a0842556b269f6b37b10033357f069c6d76d63c23443316c64173517f36f1, 0x8047a93ea40a7db0bd41841a39773b41f3c86c175061017765124d41b0034113356c73e70003c27f365b80334b6e36e911341b00075c3c273c0e516e3967db0bd39741f3c875073341a0003e76c06306b37b16b23cc3d340a0036c733540a000, 0x36872141c0006f26f034d4110003e76306b37b100c6b26d06c13442557a93ea3d36940037f33351e46c863234d34e6f040a00075c3c273c0e516e3967db0bd39741f3c87505523ea00075c6306b37b100c6b23c273c0e516e3966cf6c03e7353, 0x6c95856bd7507a93ea17735377424d7f308469769833432d65440a00040a3e76306b37b100c6b23c216e7394683cc3d36940037f333569769831b32d41c08433441765441700075c06d3c273c16e39608f4113286325850851263e0397100584, 0x6b37b140a4173d30033350326ed64f64e3c262f21f62158572c58111341a00075c00c6b23c273c0e516e3967db0bd41839773b41f3c875017724d69403274d41700075c3e763000c6b23c273c0e516e39640a4177db0bd41841a39773b41f3c8, 0x5e640303704f4b80370001cc23d3c44510003b63b71b244e00039610a08f0521a244700039610a41108f00c6b23c24225856c47a934d34e3e83463436e36e911342400039608510445842200000c6b37b164e31b6b23c22ce11368841e0006b2, 0x1df24a26a26920c0377c742400075c7392743967753c216e46836727967163073c0e541f36075074d3d913226d03711c7654513160370003967de3be3cd7650e64510003c216e7394683600b536127927436b42b3963be7de4513c43dd28042a, 0x3bd3ab0d21510b83a23a200075c39739d10046600040a4173cc41a08f3d36940320736b26b37b100333577971773942b2c72903c216e4682746ed64f64e3e763000c0e53966717750f74247eb6357a923b34d6206f133b4473b63b744e6fe367, 0x39c06472135c3563b83ab2200120b81cc3ac3163ec16d0120003a439707f0cc20938a38939c39d36852a51612e0b93be3d93ac14c15141346835c3563a20120e816d3ab1cc3db1e741d7c90d240001200012e3be39c39d36835c356220012412, 0x14e4034022b40cc23b34d6206f10c835516d00041134d6c46f16dd1142ab33a33b7c85e66ae12e30527d5265f90c80c80006ae62732012e0006b37b16b26c84eb3463436e90cc0003a43ab3f812f3565c872a3970cc0640000e53961ea36839d, 0x14e0d20d14024032b40c80c80007393966716fe4471e700075c3e76306b37b16b23c273c16e73939640a64e64f6ed41727442b4683cc2903d32c700333541a41141e42439746610058439c36873001235c3563be0640e923e0b83dd3ac0d20d1, 0x44319b11d4370370007ba19b19b00001d26726300001d2631e700075c3c216e73946842b27473c0e57c710058420c7302691df1e73680120c83be0c800075c3c273c58410041134d6f135516e39635c7213562203ab38138c0b823e0e93ac3dd, 0x6b37b13d300333541169473942b2c72903c216e46827408f6bf3e763073c0e539664e64f6ed03241e0737f10cc23b34d6206c46f16dd33333b7c86533050c839741f6717750f710a75044774d3b63b771f44e3d91b036724a0371e71c3263548, 0x73c0e516e3967db0bd39741f3c875077a03d6c03530cc00000c28d80469f6b37b164e64f31526f0c800016d03703d4170370003e716d6bf3446d86d66306b37b100c6b23d36940033354110377f369769831b32863203700075c16d6d66d86b2, 0x1ea46610058410e39c36838a3bc10235c7210f30643b86390b81a23f74dc11e1855024e01c30a85431e700075c3c216e7390376b863000c28d8040c80cc46806d69f73c3962606ce6d03340856a408f1263e039710058436872116d00075c3c2, 0x80327d6e33cc3e700030e3c231038e3133a23cc00042b2a52a92ab3a20002e02e45e32ab00080334b6e927d0001a208f39610a15f26700075c03728d16d6c01c63c216e7396b863000c8040c80cc46827469f6b76b37b16b273c0e5396397, 0x32e7177793d37db0bd41873b41f3c824d75017716d0006b37b100c3c216e7393966300376b76b828d69f8040c806d0cc16d6c01c635308f6bf1e76710ef10a2673b71a643317a7e963438734f33a6f23266947f369731b6323e76de6df33f037, 0x3022d01381e741269433d7f368b41700023b6e241200075c73942b6b37b100c3c23132e42a93267797172963022d05e240a00075c73942b6b37b100c3c21f70032963022d01e74000002b92f32855dc1e700075c6b37b100c6b23c273c0e516e, 0x41d6e648400069769832d47d00075c62269f28d0376b37b100c6b27393c21c63ea42b40040a4177177647797a12b97a37a53f37a866165731b80363741234141d6e64240002f328541a41d00042b3102e02a55de41a00075c7393ea42b3c2296, 0x7644847a17a37a53f37a865780365b33b6f134d09966e44f3971ea4661005840f33687300127213be3b80dc12b05a0000ef11210444f44f00075c40040a73942b6b37b100c6b23c27177647797a12b97a37a53f37a866165731b8036376e2341, 0x1e72d00426c97644846377a17a37a53f37a865780365b69033b6f134d0996d866e3476e641a6e132363844f3974661005840f310336844c35c08022020b4ac5701f604200075c40040a3c216e73927436b46806d6b37b16b273c39630205a6c9, 0x6377a12997a37a53f37a865780365b33b6f134d09966e44f3971ea1005843687213903b813f1ae17646e08000075c42466d32d00c62231b03740040a7fb47d73942b2b93c216e27436b2854682f362e28d80469f6b806d6b37b16b273c0e5396, 0x28d6b803700c7393c242b05a0426617a83f30802962d01e70420006b37b16b27647a57a17a30800000376b828d69f62242462e7fb66d47d05a00c31b04208004200075c40040a3c216e73927436b46806d6b37b16b273c3960262966c9764484, 0xc7393c230239280365b33466e3ea42b2962d01e70dc00075c42469f06d0376b37b100c3c273c0e516e39666d7fb47d0427db0bd4183ea39773b41f3c866e0ef75005a1776150420003976c908510445005a00075c42466d7fb47d62e62269f, 0x75c3c22f373c0e516e73930212b7db0bd41873b41f3c861575017712b00042b2852962b92d05dc12b0006b86b37b10dc77900371739280368b65b33d33466e3ea40a6e233b34d6f10dc0006b80dc7000803343f365b7a88036570dc00075c6b8, 0x2f304273f3496d40420007576e76d83470420dc7a93c03416ce6d073304200062263024d6150010dc0002ce64504200003716d6220c80420370000376b37b100c6b828d69f6220420dc7f369466165731b80312b7006373346b16ad341042000, 0x6e621709410f73e0dc0002f32b96ec73f6d11b962b24d6150420dc4ba6e96e85506cf0a455208f10a21261060802863e04200062b1b96d16b17617ed7747317f36b866e7380dc00024d7407576e604255208f10a2122ce72d62a0420006ec2b9, 0x7580dc46a6bc29973a64e6ed2026b874221b62f2ac47f0dc0000927050981fb6f63977583d67564197f374446a6bc73a64e6ed5056b874221b62f47f2ac2990000927050981fb6f63977587f33d675641962a62172e6d27b464e7493223456e3, 0x7f30920b739a7050981fb6f63d675641939741f7442fc7677583d871374a3b621b0000927050981fb58e6f60dc0304254231e60300000920b739a7050983d67564191fb41f0dc3d871374a3b60dc0000927050983d67564197f37441fb6f6397, 0x16e41f7503970dc0327ca7316b877a73874329900074477f21b0007050983d67564b14193d52741fb39716e4057780b76f641f39a75004269477777900303071703277f20534c7ca73a7317686b877a7437380300003bf16e38903021b030000, 0x36239b0d10300007050981fb16e3d67564b141903004641f7503970b76f639a04269421b2057580420003977050983d67564b14191fb16e41f7506f60b739a21b29976821b0007050983d67564b141977777971773a00334c6940b739a1fb6f6, 0x29f2dc40804200075c0e516e7db0bd41841f0163c875017703000016e7050983d61fb7563d54042740303f23d23ba70d41f7501ca3753c80673843cd2200163c73b73b62191504160160007050983d67563d52744b10300420c42e740605042a, 0x63663d2773350500007ed6b37b164f64e6d100c6b226f41e7f10500003c273c00c0370306b37b173916d04240040a7797173f63921c00040504ba7ed62633d4120420006947f347d73267d41705000075c7393c273c00c03703042b12b62b30a, 0x1e769466e36b3a50e539626746639c36838a0e923e35635c0641cc0b83f73ac3dd7f714e0d23903e32bd5f422701e1375ba4631bd0a82341c35764ee0df0a800038820916e30e3e539639f7db4fa5847300b70006b37b10030426b26ed05063e, 0x6d04273973c00c0370302746b23353e732a3cc6b76b865b6ea1020a81914396cf7e963d6de31b63233f6d012607a07a00075c6b37b100c3c216e3a47396b82603346d06cd67766e2963022d036c3f02670a83970a800075c1003c216e3a4739, 0x3456a96e680307a00075c6b37b10036940423c216e73973c00c0370304682740e53966d10040507f37320b769769847d39f3d967d1000b601239139c3681ea4663be35c7210640b83ac07a63623b31b6c841c0500003c216e3b81a239610e08f, 0x3703042b6b37b16b275e0e569400305023234c6b76b828d6360c464e6ed45916d0c36ac6ea74124e26005000002864e64f31b32065816d00063600c28d8046b87f307a6ac80365b0a86d07432600c40006b86ac3348036c76e233b0a8000349, 0x73c00c0370300503d31c328d6b873942b2b92606ce6d03341ca41d6e38036e634980461e63c5812050006ac6b18031ca0006b37b16ed1c363e63d2771c30006b37b164e28d6b800c45916d6ac6ea47f24e5962601c30004010427393c273c00c, 0x6581f137500061e64635029900075c0422056cf3c273c00c0370300503d31c328d6b86b773942b2b96b37b141d6e38036e66e734935480461e6365813266476d933a22700075c0507393c273c00c03703042b30a29f2dc40821b00075c0423c2, 0xd20d13904024032df2935dd50b23422245f0370006d16342ef33a7e941138732622700021b2050423c273c00c0370300503d31c328d6b86b37b12271ca0a832629939a38764833b1ca0006b37b139137566d39a00028d6b37b132531a640652, 0x73c0e516e7393966b300c7b103703027442b4680420502f33d32852b96b76b828d1c306d20521b6d11ca22739139a7fb61e66e39f08f0b71005840b639c3680121ea46610235c7213563be0f30643b80e923e3bc0b81a21760df3f73ac3dd14e, 0x3466d21ca00007f07070509870b3d27be0346853d67563d54683600d00464233f54250ce38127436b3972577751c97de3dd2797c21b23b76717f336c4b57b46d208f10a1a205205000000304200778f79379179200700078b78d04200075c3c2, 0x2577be7053970704230983d63f503470b6857564253d527446867136b1c97753607de0d00ce3dd3812797c21b21813b705066918d0ff4d50ea20536c06d17621b0500000ff07c43121b0001b23b76e378b1ca1be6e64ca3490d32050004b57b4, 0x67a02323400065c01c66869a00c3456e305020536c0688033cf6e66e734c3490d363661e34131962864b33a32864c6f13366c532f6c904b3d704b0006e340d1ca6e66e734920561e2050007ae32232034133f63c20500065c01c00c3d207f046, 0x33d06863e62a02304b00066869a7f306823406800004b62b65c01c66869a00c36c7f306823433d0500443490d361e2bb31962805000061e3196406d46e34ba6e704436c62b6d13412bb64b33a32864c6f13366c533466d3913c33952bb00000c, 0x6d13f21da10005022139d2bb1e311916e37105000030e1002097fd7db3f43a516e7dc3103133a43d00066f85d52bb00030e1da10035935e3e516e0193712861192a014c2093b32195121f921275a30c57105000066865c00c04b62b05020531e, 0x5039608f07c07339539710039d39c10310e4540eb44a39a05000039a16e0193717cb39a00030e39539710007307c08f41035a73c58406f39a39a0003681ea7213b81801a218d47439a00007307c08f3960ff10a0f745439500030e3503457ed, 0x7753607de0d00ce3dd3812797c21b23b718018d4d506800066804b33c6b969a65c00c3456d162b33d6790682340233317ed63e63b31e36c66b0503d207f39539705000034562b33d00c02363e31e62664f6d163531833b6f16eb3227ed23430e, 0x2ba2e12c85f03bf0007f31c002363532733b6eb6f134c39b00034939a0ad34136c39b40d39a0007ae62c39b00000c67902333163e0d539a00000c3d207f0462577be7053970704230983d60ff0f73f503470b6857564253d527446867136b1c9, 0x69a65c00c7f346a06830e39a0446e639b1da10014f01740c3ed20916e3ce1f920230d51275a59c30039b00030e1da1007f300c3bf3714102422661197d535e20901414f14f0001da3f216e7027dc38b1ea35a0bd35b2a628629114c3a43b53e2, 0x7bb2eb2eb0003d230e1da10000c0193712422a629111935935e2093b320237a30d51221742e3113005743c30003d230e1da1003f201740c3ed3742094f416e3ce20237a30d51241321742e3113002a62915743740000506e366804b33c6b9, 0x9e14c0333a45b61033b536a3fa6fa3d05b73e22e10d22c80b923c2703dd3e90e83dc3fb3d311f3d71371576055c92eb5c124313700030e1005574d50bb3d700000c3d315c05743e0eb4fb4d511b3d30007bd0570570005e02eb56b5c12233d3, 0x7750d00ce7de3813dd2797c21b23b718d1a843a1370000506e365c66804b33c6b939a6e61ca64f36c04439b03246a23469a00c3f23d206e1da30e10037439d39c3c316e70238430a3027dc1e338b3e51ea35a0bd35b3cd2092a62913ef35e3d9, 0x65c66804b33c6b90506e339b2341378036e634934162c0d530562804b00066804b33c6b939b2340506e365c00c46a39a0446e613739607c1c009407f0467be7053970704230983d60ff10f3f503470b6857564253d546827467136036b1c9, 0x3a02bb00038830e6d116e39b39606d07c08f73c39f7db5841000b61cd3681ea4fa7213b817618d1a24693c300030e3f21da1e340c3e510039d35e2bb39b0006c86c535039a00033832c6de3740006347e93386de1370000ad7b26e662b33d050, 0x7f331d6d030413734966b3c033134563d5a51370007f330431d05002301c6e63456d110864138813733166b37464839a23b3503c30193712912a027f2bb3a10cb1f220221257913700042d0973713c939d0197cb3f22092bb38d37a30d38a42e, 0x1937141042d0977cb3c939d38d20937b37a30d38a3f40f042e3a009700001937127f2a02913a10cb1f220221257938d0007f331d68c6295a537400001c1378036e334562b33d2347f331d30468c3495a566b63d33113700001c00c050234023, 0x16e39a0981cd1e370573c7db39a0006d138809716e30e32d0b70f01da70238b40c35e1003ef3ca36839d39c1b21831990f81064d739a0003882096d10970b73d916e30e39606d07c08f39f1000b64fa3681ea7213b817618d1a24690f000030e, 0x58410031000c07c06d39662b33d32f5856ce6cf39a2ef1b91ea38a36839d39c7210f81065373b83ab17618d0b84313ac0d90a60bf19a71a4d81c711b3d74fe1fd11b00015611a59a3d700001d1c71c70000d432f28d6613c30006d138830e097, 0x3964440e516e00c7c707f1004fa20c73c2697db58470c73037011b0ef0ff3d758c05c3f036d6fe3be1df7cb41311b00007c06d17618d4313f000005c3ad05c0003960ff0ef07c06d3b63b817618d4313d700044407f73c7db16e0e54fa70c370, 0x8b4b44b02520760001831b232d0a347c0760760000e516e62b1b91f53d91323d84a71ec1c74c625253d0a32264e80a300001d2522520007ba12a12a0004684853c73c70001f21f53d81f50004440e573c2160342160003102a5216574216000, 0x7ab0760000e57053d67563d500c16e3973d73960ff0ef73b44431007c06d32d62b33d32f58566b3496cf6ce1b91373f03b71b217a19943111e15a13a43e2161f53d96f613236b7753a83d87c53c77c20e22a536027926a5740b512a361076083, 0x13780337467a32f6cf6ce16e0763d21da70238b40c3e535e30e1003ef3ca39d39c1991064a60760000e516e00c04b62b65c33d32d13780337467a32f5856ce6cf39a2ef6d53c36971e839611b7053973d67563d50766710340bd73c7463c8750, 0x1004103f229136839d39c10508335935e3662664201cd25826e3b342e4302022fd08b0a30001f227f2ed56b08b0000193717cb3d230e1da1004101c13f227f3f41585372092583a10cb7c337e1f220d40f4e629b08300062b65c33d00c04b32d, 0x5841000b64fa3681ea7213b817618d1a24690150001083eb0a300062b65c33d04b32d13700c80337467a32f5856ce6cf39a2ef0760193717cb3d230e4100a30173ed74b3ce37a30d42e0e20760002022fd29108b0e20000193717cb3d230e1da, 0x970f00e50760006d13d21da30e10009716e0150e570238b35a20927f0bd2a07043e22b22dd11b0150002912c85e411b00016e38830e0151da7021e338b3e51002093ef3ca3d970413221e4a101500016e38830e6d139606d07c08f73c01539f, 0x6356f73366eb6f134c0a300004b32d65c00c0763456e38030506e634966b5853c032f6d007600004b32d65c00c0766e30448033490ad66b5853c032f6d007600062b65c00c33d0763f13046b47f332f67a0760006d104b32d00c0760a3015388, 0x26910009407c3967cb4131df0120ff10f6fe6711a818d43a21600030e00c0a332f6cf6ce1da10013741040c38b70239d39c3ef3ca1051994a61ec0001da16e0193712422912a603835935e74b3b337a30d20221742e3115742fd13700000c67a, 0x3be7d022636839d39c7213560f81050e923e3b83ab0b83ac3dd19a14e0d20d14d841440313629a51813600030e7db1000e50ff10f36d7484a43783c13c538f37773d3727376711a818d43a22600030e41073c0e54fa7db58473070c6f97c720c, 0x22b0003b73b63ae1b226a00038935a46f3963d958c26d0fc10b3c44d82800ea50a50d28a10b00039610f0ff09407c1a818d43a22600009407c20221744621600030e41073c0e509400c07c39632f6cf6ce58532d1004fa7db58470c7306f9216, 0x77536b3d90e57053d67563d500c0ff73b07c02362032d32f58566b6cf3c83be46829f6717de36001b2263b73b61b218319a1327c226d10b3bd27924a0b53c40d00f110c2403dd36128026a42a50a40322b0104b20100007bd01001000001d22b, 0x7c20100001ca64f64e6ed0a31ec01001000001016e0193717cb01000039630e00c41030a0e573c13670539773b7463d60ff10f2dc7507563d52163d96fc36b0107cb0bd25f6713602263b73b61b211c13215126d7653bd3cd0e6010000397396, 0x27467136b7751c92267de3b73b63dd1b22797c20a300065c3456e307646a04b32d00c0a302332f3c31305856cf1ca66b3436ed3496a76296880103d207f0462577053970700983d603470b7563d527467136b7751c92267de3b73b63dd1b2279, 0x2e12c80d25b76fa1ca3cd5b61831b239c0f82a629138a36830230a06e64f0ad10b1365f81034d53d311f10b0001ca06e3f211134b4da68310c19d0914721360007bb17410c00014f40c10b0003d207f0462577053970700983d603470b7563d5, 0xc1033344d54b611f0a02234e514f00000c07665c3456e304b32d0107b20a330e46a1c013741070238b3ef3ca3f21da7dc10035a0bd0333fa2701e32093e53d940c52a3d438439d1ea14c36a0b931640b3fb1503dc7043d023c3e921e3e2, 0x3ef3ca3f21da7dc10035a0bd0333fa2701e32093e53d940c52a3d438439d1ea14c36a0b931640b3fb1503dc70421e3e22e12c80d26fa1ca3cd5b61831b239c0f82a629138a36806e1c164f6ed0ad32f7e310b67208714f5f83431366346f7010, 0x1da39b30e10016e0193711192a074b37b37a30d5123d842e30f3e124921213614f0002fd2022915731360000ad33d04410b00007604b00c0106353366eb34c6f16f032b01000000c07665c3456e304b32d0107b20a330e46a1c013741070238b, 0x6b923b6eb32665c6693220528086582c933c18e54b05200015f6217b43f13046d26b405204765b6353461247b816c66962a0281240008086c966a67567232e19d65c34633d6e31ec0005896b133d3416e619d00015f69403205217400000c3d2, 0x80869a7050986850704683600d00ce38127436b7751c97de3dd2797c22111be1b20696211ec04763505232c6f11ae34d55368267f2c429f30a2df54912415a5df16c00013a13b41312400017415f12464e64f2b36ed6211b26d116c62634d62a, 0x66434c06962b05262a63532204704467533d05200080869a2573d207f3977be0464237c94257e140504c67121117415f16c66465161801a67504763532c34d6f116c0003d225707f3977be0464237c94257e140504c67115f30464e64f2b36ed, 0x67504704c00021115f6216691ec04776a67a32e0980003d225707f3977be0464237c94257e140504c67115f3046ed69a07027436b7751c97de3dd2797c27050986854683600d00ce38116c05264964832c05200015f30464e2111be33565665c, 0x7752790d00ce7c23811b23b704c1a20980004443c231365c31016e6d108f3967cb0bd41342b2a52742a92ab07f0680721c93973ad0e411c3b704c1a20520002573d207f3977be0464237c94257e140504c67121117480805209806966461867a, 0x73c15f3a23d54154147562ad3d67051004fa58470c7303707626133be23e39d16b0520003c273c0e516e3964447db3c839774676175015f0003c20e516e6d108f39607f0467be42306803470b3973f50e44253fd3ff7764682746713dd36036b, 0x2797c21b23b71a206909800065c04b32d07646a01010b6d063e0520d55a533f31e6e76e34ba05200000c07663533604b65c32d46a01010b67a32c6f163e6eb7ed1b96d104431e6ed6267eb66b3506db4ba14f4443963c216e0e5310313052098, 0x4d715f0002a009830e1da7db3f210035f03341037a30d51225115842e30f1eb35e13621214f0000e53713c21191190003d207f0462577be42308f3c270539707073b3f50e53d610a4250347563d546827467136036b1c97750d00ce7de3813dd, 0xf10006ca0f12802a250a0f10007ba18916c00039610a08f1a20690690003aa3c239600c6d109820930e7db0bd3977463c83957504fd16b00009820930e32d3f21da1007db4f435f41303341414f16e40c3ef3ca36839d39c1b21831990f8105, 0x7ed6d171e00c09830e4104683f208f07c3961cd20942b05232f6b43f162623b64965c04b32d46a10b6c40236ed62964e58566b6cf6ce3c31b93977463600ff39510a6717504fd3d90693b71a64393b618319913213a16c0f138c0fc4d64e20f4, 0x32d46a10b6c409830e6cf6ce3c31b91cd71e2742094104683f239607c08f0f17c710058420c2691df0691ea36839d39c72110e0f81053b83ab18d1a20b84393ac0fd19a4e24d817b06900071e09830e4104683f23966716fe069069000076010, 0x7ed10b05232f3c36b45856ce6cf3f166b62634904409811915f38e16b0693500f16c26493360100004443c231365c3100e516e3966d100c73c38e3a20bd7db3c83977463957504fd0f100000c05232f6b43f10760106267ed6d123b64965c04b, 0x696496de3cc3376f207600034d23b6eb3cc06900038e3c216e46808f73c39630e0730523971ea10058436839d39c72110e0f83b81a218043705200007308f3c216e39610a0f76713633b73b61831a643705200004b32d65c00c07646a0106d1, 0x3456f76e33466e66e73223546d934c23b6f264a3370760003c273c0e516e39630e32d62b10b0767db0bd39774673b4183c87501777163b15a563504434d23b3102e06f86eb2e43130065b207600032d01c0520763045a507600004431e68c4ba, 0x62a38e3c230e65c04b32d01c6b933c66900c07662070631c30431e2ec6e33466e66e73220d535433f63332b3376d964a3186f13130dc42b27e2a92b12e45da0760003c273c0e516e30e7db3890bd74673b0dc4183c87501770dc00032d01c076, 0x25908920c4b27c70fd3610890000780796bb0fd0000850896cf0890001a81804380f40003c216e38e27436b46873c39630e32d39710058436839d39c7300124203560f81053be0640e923e0b83dd3ac0d10d214e40328829a5180f1000010621, 0x47826927924a0b525907820c4b27c70883610780001a81ae43d16b00018417e3b743d1a80fd00039610f33c6d27b470632d24e33066b35309464f64e6ed3c20e516e38e0733270f763545a0f43b73b66fe1831991b21df7c247826927924a0b5, 0x20c7c70783560b53610f936207747108807800039610f7753c216e36b24e09434b63400c07807745c10e4d60a953d4bb17407800001d24c17400039610f09445a07807800039610f3300943c20e516e38e33c4381a83b73b66fe1991b21df7c2, 0x4490760006d27b464e64f3056e36d114a1c024e3306f76ed64834c6f109432d68863433c7063c230e30a0e516e38e39600c42b27446829f0f12dc36b01b67177510f0896755816350991120fd16b3b73b671f6fe1991a61b21df7c226927924a, 0x3457336e36d08033306e60d508900005a6397000780003c273c0e516e39630e0106b966965c04b32d01c62a6210766d16d23456f77b46e36ed64e64f64832230534c14a0946f11c00787db0bd0dc3977463c867510f75021758163509911221c, 0x3612791830e516e32d3be3c47de15523d3dd42a4032e72be04f55d3621251a50f962d4d81180e35950e30000e70e33600e30007f33043966d11080b63a70a90003960ef30406d3c273c0e516e30e7db0bd74673b0784183c87501777ad73a268, 0x7f332d0506753960ef30406d31d3c273c0e516e38e30e6e66e73493220d55a533f6f730a2dc6d06341a00851043b73b66fe19a1b21df4327c235626927920c7c77467507333d913226d0e311c7653cd3160e60e30003c23961b226d3560b5]
private def sub_c_0_6 : List Nat := [0x7213560f83b83ab0b83ac1840a96d11083745a58030440693876de3cc3376f206900031d32d3456f76e36348030506e66e70d533f1986d04d81060a900032d01c33c39931d7f33c216e38e39608942b27446867136b7750a93456e30e3803089, 0x1da10039c39d3683f24101e33e538b35a1ea70220909e3d90bd3d43ef14c7043a521e3e21716d033066b80a10537307600030e65c04b32d01c0106b933c6693963c238e16e0e573c0767f331d3993046290893971007db4f458436839d39c274, 0x894101e33e538b7022093d92da3d457f2030760003f216e15801937125829737e51a40f28908900001c33c39930e1da10039d1c13f26d162b10b10810e07616e1580193713f42582a020937e3a10cb7c340f2121fc2894ea0760007f367530e, 0x3f441342016e7023ba3d42030897b43f131e6d26b46e37c86e66e757f0760006ed06e5b67da08900004b30e0691da10039c39d0f83683f20106b965c32d01c7bf07d1c133c6697f331d6290763456f76e36348030506e66e76750d533f6d0106, 0x6e757f0e70000a93e516e3710196210897b43046d22861f92a021230b5710e30003d23e507016e5152097253e45c27264211ce71e3db3fe1e90a900030e0691da10039d3683f20106b965c04b32d01c7bf07d1c133c07662a1192094f47fd7db, 0x3e12f635d0114202030e30e73456d11083a001100030e0691da1003f20106b965c04b32d01c7bf07d1c133c66936807635935e3663e516e0193712661cd0334202093b326e0a930d51225142e2032f60e30e73456d11083a00760006e38036e6, 0x2b40760000701b23b73c273b3977f331d39906d0ef17630462954b2762b03456e38036e66e71a935456306900065c04b32d01c0106b933c66930e0693f27bf1c11da07d10007601740c3ed2094f47fd3ce16e7db51537a30d51225141337142e, 0x113d207f0462577be4233c270539707073b3f50e53d64250347562c93d546827467136036b1c97750ce0d07de3813dd2797c264218e1b23b706962a76b6211be0767b431e6d26e30e33460100001b26e66e71a92e23545630e30006ed64e54b, 0x1da1001c10cb1cd7c302226602f40f0fd00075c3d21da1000173ed40c74b7dd3ce21216e30d5124131f937175a30f2862a05710700006686793330690003f131e6b462a63e32f04b0001b900134533d66f01100065c04b32d01c0106696b933c, 0xb93fa3dd27016f3fb15528c5f25170c20700005135ef0bf1550007ba3de72f12d16a06742c12d00075c3d21da1006d17f37ed07036839d16e0193712862a00fd74b7fd7cd30d5125153f438a4202f630f35e1f923f57111800075c16e3713d2, 0x1c93dd7de16a0000b93f83ad27936744e1801a24371580003c20e501069b6990340dc11800075c7f37ed62b6d13f23d21da07010039d1184101e33e538b35a3807023847dc20935e2862a014c3ca3ef0bd70410e0f912d36a0330312ba2dd0d2, 0x4b0003c216e6d17f37ed08f07339610a0f736316f3b718900075c2743ad67107239739d10017e00075c3c216e73946827408f07339610e0f91583f73ac16a73c16f3ad3b86717357213973681001580001841a643716f0003c216e39607f046, 0x1069b6997f366765c1896e633c3490d361e65030519800066801065c6e66e73490700d562c66b62931a18900034133f67807000001069b6997f366765c00c3450116d162b7ed33d67804b6260690703963c216e11873915817e18939746607f, 0x7c741f36236175024c3d958c13226d0d06ca7654513ae23d3dd7c904f40317e00039610f09473e21724c0003963c216e11873917e27419807f07216a3973f82791ce6423b621100001069969b3960f707365c3633456e309410f0f41ce00004b, 0x1c97750ce0d07de3813dd2797c218e1b23b73631be3450766e30e31ca06800007309407c3960ff10f0f745521100075c11873942b3c216e4682740e539619804b6e301069b69917e21173c4667751ce3b63b76fe44e6421df3562792690b520c, 0x1a601b13226d4513dd3bd42a2401514033c42e704f28026a4b203e5b40e307b55513a11e57b07b0007bb2ae0e300001066733c3c20e516e39669b6997f365c07f0467be42306803470b7053973f562a76b3d64257562c93d546827467136036b, 0x3b61841b27c225907b6e33456d17ed0e408f39543762a1a631e70607b0003c216e0dc38e46836027439639777542b36b3b63b71b27c20b536127971f0b473c0e57467506714447f31ca2114ba24c6ed64e64f70608462a76b29f30a2dc3d924a, 0x33c3c216e39665c39767107b1893450b43633b706800066801069b1846993960f70737f365c00c3456d17ed0e408f39543762a1a631e7060b400001069b6990680dc38e2743963977756710f73c216e36b42b66733c6680737f365c00c1ce3b7, 0x2dc1b31df67826931f06920c10e1a67c706841f01c75024c3d913226d4513dd3163bd0d20cf11c15040340228751c3537d933e07b7eb1992d556505c00076a6356cf7b607b7e96ed7776d37b307b0006b37b507b00001069b6990680dc38e667, 0x7307c3967f36e30ff0f73956d27b464e64f30509410f45506800075c17e73911804b6e31984ba29f42b3c216e4682740e539601069b6997f31ca6ed14a66765c00c0f705c7751ce2113b63b76fe44e62176b3673563462791166d216a73c, 0x16f1a632201b09307b35355e2bc01c68833c2031d24fb48a0cf01f0690007bd01f01f0000d90bf5df0cf0003466d21ca6ed7d933e07b7eb10529a52207b0000e520916e30e6e307c0940730683971ea1004fa5843687213b81a818d1804750b4, 0x46836835c0640b83960e57c720c26938a42b7280123be0e93dd0d10d24033563ac23e14e40239001069b04b6e31987213b86990731ea09466714a4ba1b36780690f90f41801ca7f35b62202dc30a29f36b6ed64e65c00c3460b410731f76b62a, 0x5f007b00075c3d21da1004ba7f313741040c3bf06900075c19804b6e301069b6997f300c3c207311873916e46809405c3971ea07f10073c3685847213b81801a806962107c18d47505c00075c17e05c39707f10039c3c216e73c584118739274, 0x31157207b00075c3d21cd2091da10038c3f24f44137fd0334142862a67f376b1ca06e7bf00c16e7dc3a53e540c70452a3ca3ef2193fa3b039c3e221e27036a2ba0d22e10b93dd0e83fb07b48b12009346c14d07b0001d512055709300002003c, 0x1003f21cd2097fd03307b3853bb0675122510e638c07b00005c3d21cd20907b3d90a907b00075c01069905c3f21da1cd4f441369b3d21007fd03341428619804b6e32a620900c0691ca4ba7f36672205b61eb07b24230d37a35e42e21775a1f9, 0x6c03340930006ed3917fb62b0373c273c0e512b6cf6c003005c65b0f032f66e07b00075c73942b2b96ed3c28034096e36e941d05c00001065604b00075c01069969b7f304b6e31984ba05c3d21da07b7db2090e503837101000075c05c3d21da, 0x6ee3360dc00075c7393c273c03042b2b962b12b41d6e60085a53266360a900004b07b62b12b6ed3916d10376a36220a96a46b933c3338046bf0cf3ea07b00075c04b7393c242b05c2b96b141d6ad6e73470cf0003c20e50930f06c10a90006a3, 0x75c3c273c0e516e0a97db0bd41873b41f3c824d7501770a900075c3c22fc73942b2902b92c71b70a90006ed39162b0373c273c0e504b12b07b03005c0a96b10f06d40dc0e46e270633666e6c432f07b0000236c833633b6f10e40003263506eb, 0x32d1832be2e76cf6ce5855592d516f00075c6ed0373c273c0e516e3960b711811c39741f7317501200003c216e73946858473011c00008465569a31d11800075c0373c273c0e516e3967db0bd4183ea39773b41f3c87507311776557ce107000, 0x73c1203d916e7394682746d16ed0370e53966710ef16f7c70b620c1182690ff1df3f06fe16f0003967756ed0ef39162b1b906d3c216e39f3601183d70ff3f03b744e17a13236726d21b2794511911853dd3bd70665442a24015166e69b40332f, 0x6ed3c273c16e7393966d11b939107b28e0a91074681203d916f3974661000f33687213b817e18965b7f331d69a07b0006ed3c28034096e36e911318900075c4663c216e1ea0370e53960f03f010370665466e69b32f6cf6ce5850f117e0003c2, 0x6e66e76a735417e0006ed80340905c6e36e901116f00075c0373c273c0e516e3963971ea4661004fa5840f31033683f07213b812000075c03707c06d3c273c0e57393960ef0ff1077c77db20c6712693f01df6fe1070007bc44b10700075c, 0x69a14200075c3c20e57396fd73c7db00103739617e1986931b32f312b3262852b93361b10fe6c443432f66e08e1b71ce1621422dc5dd08e0001a21a66d71ce00007c18d4691b70006e26933261b300075c3c20e57396fd73c7db01141d2b9198, 0x75c00100707b6ed06d0373c273c0e516e7393961073971ea4661201007db4fa5840f339c36827435c7210643b80b83f01763ac16f17e08e19831d1427066ea65a32634a3231106e262d6241b10fe0fb4e44cb19208e0007ba1921920007f331d, 0x3260fb39773b41f7500fe0bd4183c81777740fb00075c2b93c22f373928541d6ea6e232334a62d3426c73526d830a29f2dc5dd0fe00075c00112b3c22f373c0e57397db6fd1982852b96ea6e232334a62d3426c73526d830a29f2dc5dd0fb000, 0x32e14265b6933931130fb0fe0006cc6cd3c00fb0006ed08e0fb6e36a880308e00075c6ed3c273c0e516e0fb80340916f6e97db0bd41801173b41f3c87407501770fb00075c08e79e00100707b6ed3c273c0e516e39665b7f331d14270665a12b, 0x3d90cf3b63b744e26d17a1324331251621a64407fb33362d66c1ee45159f16f0003966a448d55219800075c7393c230a29f2dc5dd19200075c3c273c16e0e541f75039704b3960bd0303c86a448d55216f00007b6ed3c20e57397c60a918966f, 0xcf1ea4663680120f335c7213be3bc0643b80df10e0c57f51761a27fb45f5ac33362d66c2430cf00075c08e0fe6b933c6ed31d3c204b2f307b06d73c0e516e73939639773b41f0ef2b975016f4682856713601926226a448d19880408f10a267, 0x3ac3dd0a60d90bf14e0d245d5aa39040216f1b62e258853014716f0007bb24516f00075c6ed6e38036e66e73543c208e0fe04b2f307b06d73c0e516e7393966b965b31d65a33c16f1007db4fa5846fd11c2742852b91926226a448d80408f0b6, 0x73c0e57393967c77db20c2691df16f0ef0ff6716fe3f016f00075c04b3c20e57396fd2b973c7db28527411c5844fa10003707c3548032f306d16e3961ea46612039c3680120f36b065a35c7213563be31d0642183b80e923e0b83f017618d3f7, 0x6000075c3973963c20e503773c16e41f7507316fc77536b3d90ff3d70ef73b07c06d7393f03b744e17a1327c221b3c72791cc19113a11e15a3604516b043e5750b53dd1b124015136142a5a240306004f4a70600007bb1f01b100075c0373c2, 0x7507310cf28541d05c6711926ea3f03b717a21b1916b06a334a6d66d816f1b10003971da39607c06d08f0ef10a0ff44a16f0000bd3c80cf00075c08e0fe6ed0373c273c0e516e7393966e38036e66e73540cf16f39741f7507310606710bd3c8, 0x7b6ed03773c0e57393961b17c77db6fd20c28505c2b926941a1921df6ea1ee4661200f36b06a334a6d66d83bc10e07b0007393960ef0ff6716fe3f01ee00075c0603c208e0fe04b2f307b6ed06d03773c0e516e73939639773b41f0ef0ff2b9, 0x8e0fe04b06007b1b173b41f75005c0bd4180300cf1776a47403ea74505c00075c08e0fe04b3c21b173b2b907b06073905c41d6b105c00075c07b0603c208e0fe04b2f373c0e57397db6fd28505c2b941a6b11b100075c0603c208e0fe04b2f3, 0x7866f32e08e00075c3c216e73c0cf0bd4180e57db41f75017773b39705c39604b03062207b7407576e665b2ce7f306d0ef77407807b0003c273c04b0306a46226b96b174534661d3ea6e833c16d07b00062579e06000075c3c273c0e516e6ed, 0x8e00075c05c0603c273c0e516e3967db0bd4180cf39773b41f75017707b0a908e01a64e64f0fe1137f12ff66f32e7e06c976a68220a2140851040f71f907344207b00075c6e33054ba14a2ff32e66f0fe0003c273b3970e539606d7ad0ef79f, 0x40173907b42b05c06075e3c20e564e64f6211b12322a17f13051131f000064f64e0a905c3c266f28e32e6c97641f776a7a13355817a31137a52147073f33200fe75b77b69a69968e68276f14a6f14eb34d1b10006953327af08e0fe0006587b0, 0xdd0aa5ae0aa0005db56f1d224500066f32e6c91266826d741b23d00075c08506d3c273c16e39608f3e012639710058436872112600075c06d0603c273c16e3966d16412ef28e08f41b7ec39f6753871005840b63353686c872108512621e000, 0x46827473c0e53967c711c20c2691df2456711a06fe24500075c3c273c5841000850e516e3961ea46639c3680121060f935c7213be0642133b80e923e0b81963dd3ac0d20d11844034362880565db2451d21ba4ff0c50aa24500001d0aa0aa000, 0x12b63970023d0006d021e7e933334462025535223b64832623d0003876c832621e00075c3c216e73907b46842b05c0600e53962fc0a92c72901f006d21e7c666f32e6c963970023d6876d808469a8086991db2453970780ef1f00003c216e739, 0x1ce1844e055a0c224c00075c3c216e7394681266d727473c0e53966390787c710058420c2691df2451ea46639c36810610e35c7210643b80b81963ac4e01ce24a0007393966711a06fe24500006d3963970780ef0780001f06a46b904b05c23d, 0x3b744e1df1a51847c23562692790b520c7c741f3617507333d913226d4513bd3dd24015142a40304f3620f910e5194d613e04f00075c3c216e73946827473c3963971ea46610058411c10e39c36801235c7213be0643b80e90b81963dd3ac0d1, 0x42b04b2b93c216e46812604f7457f341d65b6e380304f00075c1f06a462273907b04b28542b2b96b93c216e27436b46805c73c0e539612648d7457f06d76d636533c41d7a96e333033e65b6e66e735434165a32d24a24c6717751041a02453b6, 0x3c216e73927436b46842b03773c0e53966717750ef10a0b626741f3603b63b744e3a87501a61991847c25522790b52713d936113207708807908244a4c60a707700047707735d0f910e1064d60770006eb6c432613e00075c23d1f06a473907b, 0x75c73907b42b1f004b2b96b93c216e46827405c73c3966a423d04f6c912b6bd6cf6ce13e33334d62038732600f41d6e380365b6e66e70773971ea46610058410e10639c36835c7210643b80b81a23ac4e019a04f00075c33335465a08f06d, 0x1d811a57005900075c15d05946d05900039707f6727f36763c26c966565b8036e307779e33c6b911332e6e96cf3430770008036e36727f36766976c907713833d6206e932407700075c6e339707f7393c26cf6ce3436e965a0f169b2b941d077, 0x4f1926d105c2ef39f0b646610039c16e73c58427446836835c0640b80e50b70123be0e93dd0d20d14031ea7213b83f77f71cc3e31761a223e62b12b08f64106d6b96cf6ce58513e33329a07734d62931b38721e7a93260593532df41c1e755e, 0x75c04f62173907b1f004b28542b2b93c22f363523d1926d162634d23b6eb32605900075c73907b1f004b28542b2b93c22f316e46805c04f1926d162b6412ef12b05912621e35223b64832604f00075c39673907b1f004b2853c22f342b2b9, 0x73942b6e33054ba1927533467c821f58505900075c05c7393c207b42b1f004b6b92f32b928504f64e64f62a6210590776c912b6cf6ce5853337a908241d2ce6e33050443461927f004f0006b161d08200075c73942b04b2b93c22a858141d077, 0x980970e520916e0a73971da41f6fc3965527500a700075c0980970e520916e1007db35a27437041338e3b07023e23b529127f2c82b207b0a70002a02dd5e407b00062132f4b564f64e6ed65c46a4ef28d6b86ac6b733433e6347a433a077000, 0x42b03762f7ed0771920b500f07700075c13e3366b43f15856c93266490073876ee6ef32a66b35034e6bd6d809809716e0e52090a73a436b16f1007db7043a53965840f00b673039d1ea3680120f37213be3bc3b80df0c57f53f07d70b500075c, 0x42b75e3c20e51131b17f12320a900004f05c0370a900100762512b3260e407700075c64f64e04f05c0377393c204b46a2f328512b05941a0770b53876353262c26e261d0590003366eb3266f133b3526200b500075c04b46a12b7392853c22f3, 0x4f05c0371b904200100762578f2f27917927947950b70df2e42a90f14891a600075c73942b3c23022962d05e20f10000df63533633b6f10df00032f3347986746347e96996f232b0df0000b70df0b70007bb7970df0007bb7960b7000401739, 0x19200062f7ed0231c019200075c05907773942b04f05c0373c20a91b90420010076251a678f1927912817927947950b70df4893132e40f10f100075c05907773942b3c241a1e719266f1b10013022962d05dc1920001b97f11e700075c73942b, 0x6d86d634623d00075c73942b3c23132e42a95e21f000040173942b75e3c20e523232e66f1a600040105907773942b75e3c20e50f17ed1923b92320f100004f03762f32f6c907705c04200762578f1920237913157921db7948087957980b7, 0x64e04f05c0370590770f16e33054ba14a1a600762524a1c034c0e405900075c6e364e64f3054ba14a1a662500773942b3c266f3022962d01f023d24562f7e333463433b3516f224a00066f64e64f3056e30373c23467f06821db0b436c69b245, 0x2962d07911f07920df7940b77950590000a973942b0592b904b1b13b91a600040173942b0592b904b64f64e04f05c75e3c20e50f12321a67ed3050a90a900040173942b75e3c20e52322a17ed1a60000371b96250010071c034c0e40f100064f, 0x75c03704f1a664e64f3c273c0590cf7db39716e0e541f7500a90bd41817773b03007774032646a00f12b2160006eb6493361a60003960ff6e330510f2160a900075c04f05c0377393c242b0592b904b0a966f24a1a604200100762519278f302, 0xdf71c7a611301a1e70590000770df1b13b90df00075c07766f03704f64e64f3c273c0590cf7db39716e0e541f7500a90bd41817773b05c0420010076251926fa78f3022d02320df7917920df0000372450df7940b77950df00001d275232000, 0x1db7f310e1dc22227a69b5f445d1fa0bb1bb4f905d00002a0276d76d62a319200004b32e3936397000f10003c20e57390f17c60df0003c20e52ef0f00a900075c04f0373c273c0e516e64e64f0597db0bd4180cf39773b41f7501770a921604b, 0xdf66f0f11073971003683c273c58439c4660e54fa3967db11c16e7392740123be23e35635c0640b83ac14e3900e93dd0d20d14036251031ea7213b83f00d63f717618d0016fd2d029638a35a30206d07c1ce1b708f05d1927f06826d75e15ff, 0x7db2740e54fa36835c0640b811c0123be0e93dd0d20d14031ea7213b83f77ee3ac18d6251033f023e0016fd2d029630207c05d66e6d87f30ec69a8086991842881db4352130565dc1d24ff5700c57f51bd5bd05600075c05904f05c0370a904b, 0xdf66f0f10010076251073023971ea4661007db4fa5846fd39c3682742962d035c7211f00643b80b81763ac0567e333463433b6f23516d86d61ce08f1b705600075c39605904f05c0370a904b0df66f0f110746639710039c3c216e73c584739, 0x75c05603705c04f05d12b07705906d3c273c16e7393966220d632f7e35856bd7a935303d6d846816f08f1005840b63681ea7213b81761a21b703d0006c121e0b50d60006c963932f70005d00075c03705c04f0590a906d3c273c0e516e73904b, 0x7db39710a0f742205200003d22f78e04f79205631712b3266360590007b46d24b56eb79334d6e36da1ca05600004f78b79004f00077778b04f04f00078c79d78f04f00075c0373c273c73905c04f0590a905603d03030a29f42b4082dc03d000, 0x32b62764a6787ae31a33065805200075c03d3f16b403722f78e78b05904b32e04f7920563356c832f4b57b46d24116363c20e51547397c608f30473c3966e30441ca65b6e26e77f30732050d532207035464a3553376c762733165a31c620052, 0x4f79205678b05904b3353f16b43040373c21137946dd79579c0b779b79905c05c0007bb79a05c00003d4b57b46d222f78e04f79205678b05904b33541132e3f16b440d0373c26c832f0521136e27071ca6e91bf34b55066d62e6c7323324355, 0x68b6e67f32ce05900068b6e66e735468a4b70520000373c20e573903d78b4b57b422f04f3f11546d278e7926b405605904b7c632e33563605234d6f105c6e30441ca2b76e732c35465a6796922050d533103d00003d7b46d24b505234d22f78e, 0x3d77777971700232e0041c00376941276e33c28037c80327450b407000003d77700477971705c04b0596226361c005c0006e377705980364e2ce31b68805900003d7770020046e37797173c20e57397c632e66f6300598037c875305c000694, 0x6366cf6c43276c86f234368a6e132b68932068831b04b66f7c605c00003d7770020046e36940373c20e573912705c0700528037c833e6ed0326357530b43277c66b90826f16f033a05c00005c03d77777971707068b4966e635468a4b7070000, 0x47797171c032e62204b05905c00003d7770020046e377971769405280364e64f6ed03205c1c032e62223d04b31b6883206e06af0706346f16e134332763505200035133a6a307000003d6e305280303277764f64e05c0020046943c20e5739, 0x7810777847851273c211304b73c16e7390303454686d167d12623b6c80a90000777830770007bb78207700077769405c7f347d66065f0e40700006ed76b6250e405c00003d7773c20e573900400205205c63605904b66f7c605200003d777002, 0x3526f10a900005203d77777971733d6363c203707011304b0e46b933c8046947f369731b69800377d77e78078107778478512716e73948d0cc41146832833a1266326c76d03440b400003d6947f347d03777700305277971733d07077d77e780, 0x6943c273c0e516e3960d60cf3970df74d7500ec00075c41f0df00075c7db0d60006c87eb23b2550cc0003273526f10b400003703d69477700305277971733d07077d77e7807810777847851273c21137f347d0a90b46a365a34b65b32f6c8336, 0x19a43618412b0003961040854971961b10003c216e73946808503d69407373c0e53967c712658420c2691df12b1924663681060f97213b819618043612b00075c1ea1920000850737393966710f71046fe19618043612b00075c10012600003d, 0x305277971733d07077d77e7807810777847851270a90327060b46f20736363c211304b2ce64e4596ed3960cc32f6b93376de34b65a0ec12b6c73516d608f15846610a0f742215800008503d6940733c216e73939612b3976710f71041b13b7, 0x4b0a964e45912b0e433c6b90a90003c205203703d77777971733d07011304b6360a964e31b2ce45903269400377d77e78078107778478512773c7060b46f21586c803034532f67b6b935333767c6de34b65a12b32b6c712b00003d694037777, 0x34b1840006c86e233e3436e918900003d7776947f365b18927d80362e6e96e85501840007776946b112b7f327d80347d66d6e96e85501580006b904b64e64f6ed2a85966d033312b00078a6dd11300005203d7777797170373c233d636070113, 0x11318419a6c86e21b733e6e91130006e218934b40962e1b700069432733603247d65b27d65419a0000a903703d69477700305207077971777d77e7807810777847857867881131273c20e57390e41581840321e77c63276c86e218933e6c06e9, 0x3c216e73946827473c39639746612658411c11139c36801210235c3563be0640e923e0b83dd3ac0d20d114e4032a729352119a00075c01201200080333e6351840000a905203d77777971700369403707077d77e780781077784785127786788, 0x16f1265840b63681927213b818d1761a24690b60003c216e73934b6d73ea27436b46842b03d77740962073c0e53966b919a6710b67752670df3603b63b744e7501ab1907c21982793d913226d4513bd3dd24015142a4032e72cb2e3562132000, 0x1271130a977777971732733631803265b6d127d1c06d713200003703d6941271130a97777797173c273c16e7393966f26e21846e91bf6e834b1e84091c062062e6446d734308f63506d7f33ea69769847d4683286866c531b33162332e13207c, 0x33633b6f11ea00077769465f62547d6ed7f31bb00071777d77e1320001130a903d7777797176940371270b61326f16dd35219a6ed6266201c033b1bb76b6b132e0b60003463526d71bb0006947f380347d65b65433b19a0000b603703d694, 0x7840777817801321b91c01bb79e1ea6f26e221633a62465e32b22232549d7f36357e33516d86d613805200033a3556326233323316a266d3512220006e26f21bb7776946e140964c6343436357f369769847d66e32834b6c568633131b623216, 0xcf1776fa1c011300075c2321c000003d7777797173c20b673b2d00a90520037392961f01130003c203d7777797170a905200373c0e57390d60b62962d01f00b600075c6fd0b600075c3020a900003d7777797170036940370520a91130b6785, 0x326971073970d60b63cc63002366f6c16d032a31b6c56233316c027d6ea6de33f1c000003779e07c03d6943967f30736350230b63970ff0f71771c00007bc45617700005203d7777797170033c273c0e516e0a90b673b0df2d07501130bd418, 0x3971924661260d64fa58439c36827435c7210643b80b818d3ac1ce12003274c07318008f47412000003779e0236d003d7770030521b934c66f6301c033b6947f312069763432a31b34463212000003d7770030521b934c79e0020373c273c1c0, 0xec3970df0327507316b919833c10700003d77769403739679e07c1200b63970ff1070320730f71770b600003d7770030521b934c79e6940370236c112010703274c39512000003d7770030521b934c03779e0236c107c6943c273c0e516e739, 0x73c0e516e39611c3970df7501200327311776b933c11c00003d6940843c273c16e0e50df75039705277700339619839f34c17700011305203d77700369439675874d34c12000003d7770030520b633504b1130373c273c0e516e3960d60cf030, 0x7f30ef69732a1200ff0233f06d066e3b716f39f19134c21b48d6d76d625517a3e73317e96346de35133f6df15800003d6947f347d1077770030520b63351130846b965b3e780366d6e33333cc6ce15812000010703d7770030520b63350373c2, 0x3206812778578407716f6e330521106800078078116f00003d0327770030520b633504b7791326940373950686d178034c7816227f048d0777a978433178559632f06800073910739639767103d7770030520b633504b1136940373c216e06d, 0xb818d1803ac3dd43514e0d20d10f640329a5243507f01ce08f47401200064e04b6b962a33c45912b6cf6ce33312b00003d7770030520b633504b11339715864e06862a6b933c45912b6cf6ce33315800003d7777790b613200369403764e64f, 0xb818d31b3ac6321ce3444dc6c010e0120001581263c273c11c3d973905203d7770031072a916e4682740b633504b1136940373966ed03207312b07c06802345b19246601239c3686d063562f5967eb1033be35c7213561057a90e923e0643b8, 0x32a77700369478558578463207731b16f62200434c06400011305203d7770036940373c273c0e516e7393960b633504b10727446811c3d91587c712620c2691df0127f31206970231ee32a6d066e19246639c3680f010335c72134c0643b8622, 0x7f347d65465a7770030521bb33504b69732a7791321130373c273c0e516e39612732f0f034b6d034c68b62216f31b07763278478678806833f6ea3cc0d60cf3970df0b67500b600065b73169f6b87617386c10b60006de33678a6db06800004b, 0x6940593050b661d0cf00062162f2c26b86b01276cf6ce3433426ea0b600003d0640327770030520121bb33504b1133c273c0300ec03000003d7770030520121bb3357791321136940377f369747d65a6540641270b634b65b06400001203d694, 0x62931b0300cf16f3cc0df0770b661d08234c7846ea67b78578632035078806801200003001203d7770646ed62064f64e0030521bb33504b77913211369403716f3cc0770b66b061d7846ea78534a4ef6bf5963420df0007776ed62964f64e04b, 0x70973903427436b39607f39777516a2797c244e67132634c6d10302677320370006d16943c216e0e501270973903427436b39607f39777516a2797c244e6710327ed44703000003703d6947777790030521130121bb13233504b06464e64f6ed, 0x73903427436b39607f39777516a2797c244e67106d0ef1760520991121ae43405200001207f3973960ef0373c216e0e570973903427436b77516a2797c244e6716ee6ef35032a65233903d28d0ff3f00520003373396b903d0003c216e0e5012, 0x640030076ed2850cf6480f07ed6210df29f1a61c30ec2906000f00000646ed3c20e501203473934d3526d16200df29f33b12b0ec2906000f000075c2fc0ec00075c30a0df00075c2f30cf0004b57b434d6d20640000376eb3c216e0e5012709, 0x15800001207f3973960ef06d6eb0991124531200006eb1546ed6496481076211131a633b32732c66311c0004b564e64511368731b11300031568311300034d3526d71070000371f70520f064977704f0567920f00001f76eb3c20e5012034739, 0x55b1580000f01543c216e0e501270973903427436b39607f39777516a2797c244e67111c0ef1206ee6ef32a1582677f065233903d28d0ff3f01200003c216e0e501270973903427436b39607f39777516a2797c244e6716c16d81a034e58566b, 0x39607f39777516a2797c244e67162f7eb4472551770001203266940f06303c20e50127097be07f16e7390344683600d00464237c94250ce38127436b39639777516a2797c21b244e6717f369769847d32a31b2bd1816325851a06d03442d2197, 0x1586650ec2906d12ca0df29f5df1770006eb64931815800034c3351b91200003c216e0e501270973903427436b39607f39777516a2797c244e6710f01203266941580321771b15856bd21f4470f00001546ed3c216e0e501270973903427436b, 0x1f76eb3c20e50127097be6ed36c1a664915864817708465b2df1917d933e15800034d6d27b46ed7e964e6e335217a6206e96e81bf33b55079e32e62a3761813271910007ac68c1810006d16d734517a0003c20e50120347097be7391a6007, 0xe50127097be07f16e7390344683600d00464237c94250ce38127436b39639777516a2797c21b244e6710b81b134c6b46eb3f13276491770003c216e3963b73ac3820b93f83ad0b836339c0b80001f766f04b00c03269b67a15804f056792158, 0x36b77516a2797c244e1ae1120997be4683600d00464237c94250ce38145343478b1be1770000f004b66f1201f76eb00c15830469a6996756ed1a600764964862176f2832b733e1911580000f004b66f1206eb1581773276351580000f066f3c2, 0x7f3973960ef3c216e0e570973903427436b77516a2797c244e6710ff3f01980001f732e78b00715800001207f3973960f004b66f12015806d0ef1776ee6ef3503396528083287f369b0f00007393c20e501203439607f3976716eb16e709274, 0x3157f00981ee00015404b00c69b68736c0981db7f01df00000115404b00c3c216e0e501270973903427436b39607f39777516a2797c244e67119879e06058911814226765b7f04091c065a1ce00015466b62c31a62532e6226567a91c0000012, 0x1bb79e0ff18d07c1980320730f71804351df0000f03c216e0e501270973903427436b39607f39777516a2797c244e7be4683600d00464237c94250ce38164267100c04b28e15834c3351ce76b0ff18d07c1df5231ee1db8080731804351ce000]
private def sub_c_0_7 : List Nat := [0x69477777903262a44771774533d0591ee0006211ce0f03c20e50120347396eb1f711c1580a929662a02864900334d2850cf6d10df29f6031ee0001ce3c216e0e501270973903427436b39607f39777516a2797c244e6716b278b001007326694, 0xff18d07c1f03261a64b57b40986d220c0003c216e0e501270973903427436b39607f39777516a2797c244e6716940320730f71804351f00001df1ce0f03c216e0e501270973903427436b39607f39777516a2797c244e6716211ee326037335, 0x27436b77516a2797c244e67115817728d62269f6ee6ef80426734e6d81ee0000f01ee20c6b37b16ed0371586496486b833b0370001ee20c1df1ce0373356220c80370001ce3c216e0e501270973903427436b39607f39777516a2797c244e671, 0x7ea1df0001ce0370521df3c216e0e501270973903427436b39607f39777516a2797c244e6711ee32633569469f7f326747d08466e20c1ee00028d20c1c620c0006a366d33420c0001ce03705201207f3973960ef06d0f03c216e0e5709739034, 0x39777516a2797c244e6710f01ce03706d0ef0521ee1981df1581776a46ee6ef26703d48d0370000371ee1981ce0521541df0f03c216e0e501270973903427436b39607f39777516a2797c244e6713263356947796a47f371726747d6d76d6745, 0xf000004b01207f3973960ef06d1776ef6ee3c216e0e570973903427436b77516a2797c244e6716220522676d86a434e19880428d05200001207f3973960ef06d1776ef6ee48d69f3371986b90520003c216e0e501270973903427436b39607f, 0xdf29f7b40032850cf5dd2df8046360a929660305200065801c1bf6b18032110006ef6ee6b93374b53871df6a01ee0006b90846552616b123a3491df00001207f3973960ef06d17737c1f70371986b80f03928036e26da33d1ce0006c86c7334, 0x16e70927436b77516a2797c244e0ef06d1770376c81a05856366ef6ee66f6bd7a926734e6d81ce00001207f3973960ef06d1776ef6ee1f70373c216e0e570973903427436b77516a2797c244e6717be04b0521ce6b93371ee2112672bd6d16d2, 0x6551182617a96e26da34e3456d51ee00001207f3973960ef06d1777393c20e503467116e70927436b77516a2797c244e0370521586c81a06b43f138737c26738866a7f365b8034096e36e13451ee0000521583967393c20e501203407f397671, 0x1586c81a06b43f10070033870ec2901ce1ee1980f000c7d22850cf6e26da2a521660105200075c31021600001207f3973960ef06d1777393c20e503467116e70927436b77516a2797c244e0370521586c81a06b43f13875856366ef6ee1ee084, 0x7c244e1760ef06d0991121ae4341ee0003491776e36e68031ce0006b23c20e50120347392900ec6b37b100c3452a52163887322850cf60117700001207f3973960ef06d0373c216e0e570973903427436b77516a2797c244e6711f717737c052, 0x1038034962226f26e233a33d6f16e63413542e21a90d54ca16c5694d10ca0ca0000371ee33b6f122200019800c0376366c46cf6ce5852607a91ce1ee6c86e23348033436ab21b0007393c20e501203439607f39767116e70927436b77516a279, 0x39777516a2797c244e67133d6e63413496be26732e7c423200062b0fb34521b0001986b20527393c20e501203439607f39767116e70927436b77516a2797c244e1760ef0377be4683600d00464237c94250ce3811b26426c921b32e6b76b8392, 0x44e0ca1a01986b37b11778036e36573457f338866e1770003967393c20e501203407f39767116e70927436b77516a2797c244e0ca1a019800c0372326366c86d02226b81771ce3c07a917700021b6b23c216e0e501270973903427436b39607f, 0x6f123266e7f332c6630ca0000371ee6f13c216e0e501270973903427436b39607f39777516a2797c244e67126735269e2320006b20376576dd6ac7f37a81ee6cb6c832e1ce0003967393c20e501203407f39767116e70927436b77516a2797c2, 0x3960ef06d0373c216e0e570973903427436b77516a2797c244e6711ee2226f16f06dd6b82326d835119a39966e1a005a13e32e1770001980373c216e0e501270973903427436b39607f39777516a2797c244e6710ca1a01771ce8036e21ee222, 0x27436b77516a2797c244e6711a005a33d6cf3343436ab19a0001986b37b16b201207f3973960ef06d0373c216e0e570973903427436b77516a2797c244e6711776e28036ac6e91ce3431a005a6cf32e1770000ca1986b37b100c6b201207f397, 0xca1980376c86c12222321ce0001771986b20373c216e0e501270973903427436b39607f39777516a2797c244e6718036e36577f37a819a66e6cb26733d00e6c81ee19a0008036e31771986b37b101207f3973960ef06d3c216e0e5709739034, 0x127097be07f16e7390344683600d00464237c94250ce38127436b39639777516a2797c21b22327006cd6cc6de2d41973552e61af5671970006c86cc3412320001ce1986b37b16b201207f2226b823232e66e07823e2220007f331d66323e000, 0x27436b77516a2797c244e67133d49632e6e628d62269f0d33472676d80d300019a1770ca1986b23c216e0e501270973903427436b39607f39777516a2797c244e6711ce22219733d49632e6e628d6220d334769f6d82671970000376f23c20e5, 0x373c216e0e501270973903427436b39607f39777516a2797c244e67119800c0ca17719a1971a00d36366c46bd5851ee2677a96f26d834e6de6323220ca00039601207f3970ef06d1986b37b119705a19a1770ca6b23c216e0e5709739034, 0x6363c216e0e501270973903427436b39607f39777516a2797c244e6716d86c11a06c45851ee7a96326f234e1970007f30373c216e0e501270973903427436b39607f39777516a2797c244e67126766a1a06c81ee0d36f117700032c3526810d3, 0xca65b7f33040376363c216e0e501270973903427436b39607f39777516a2797c244e6710d55a55853451a03c06d01980001777f30376363c216e0e501270973903427436b39607f39777516a2797c244e67166f6c11971a080e585197000037, 0x36b39607f39777516a2797c244e6711988036e319a2677d617a1a06c81ee3526f11980001988036e30ca0846552611972ef34519a0000ca3c20e501203473965b7f36941771971986e623a3452a52166b66b92ef0ec2901422850cf601198000, 0x36b39607f39777516a2797c244e6718036dd6e96e81ee5506c86cf1a019a0001980ca3c216e0e501270973903427436b39607f39777516a2797c244e6712671776d265b7b480327d6e96e840955062e1770000373c216e0e5012709739034274, 0x1a06d00ca1770846556f132c69a6f02783556ea6b11976360521767be4683600d00464237c94250ce3817f43516a133a65a3542736ad6e62ca33018e7a96322df2b454919b19e5481ce0007ba19e19e0001980373c216e0e5012709739034274, 0x6e21ee6f16f06c435527832c1a069a6d01ce3997fb79e3337003442622906a17a96322df1a33472b46ad5512ca10132554950c16c1852245360520003967393c20e501203407f39767116e70927436b77516a2797c244e03719819a6e21ee6c4, 0x62d63335117700001207f3973960ef06d05a7001760000ca0527393c20e501203439607f39767116e70927436b77516a2797c244e1760ef0377be4683600d00464237c94250ce3811b26421c97767b73fc63619817708465519719a6b16ea, 0x3c216e0e501270973903427436b39607f39777516a2797c244e6716b16ea6e228e1ee6f16f032c69a2850cf1767fb6743523511a06d86a10df29f33a65a3546ad3326cc0a92966031760007f33040520ca17632e79e06070665a323342177176, 0x1ee06d0001980ca65b7f330405201207f3973960ef06d05a6cd6cc1bc05a0001760ca65b7f330469405201207f3973960ef06d3c20e503473919700107805a0fb0ec2901422a52162850cf60119800033d32e6a81970000ca65b7f3694052037, 0x39607f39777516a2797c27be4683600d00464237c94250ce3816f11ee6c52e61af0ef0ef0003c20e50127097be07f16e7390344683600d00464237c94250ce38127436b39639777516a2797c21b233d4966e63542e21a95690ef0000376f26f0, 0x2850cf05a33d0a92966e60ef1a066a2676a434919a6d405a0003c20e50120347390df29f60319a00005205a49617633d6e63540ca19d1986b965b06d0ef35533a6c565a32c0ef0000ca05205a19d17606d0373c20e501270916e73903427436b, 0x77516a2797c244e6712850cf0ef26727d6d16d719a0ef0003c204b0cf7390e501203428505a8036e305233d6e92960a90ca6a40a419a0ef0000520ca3c216e0e501270973903427436b39607f39777516a2797c244e67165b7f369417619804b, 0xca16e70927436b39607f39777516a2797c244e6717be04b6b90ef6947777f30841e869869726727d61d3286d762e33c33a0df29f34364c6c58042d42df5e106d00004b3c20e50120347390522960a905a8036e333d16e70927436b39607f397, 0xef6e96556cb3452677f01766b948d3300520006e93417177196c93321db61e0fe31a75b68d77b1760007f32610ef00005a8036e30520ca33d6e932406d32e78b06006d00005a8036e305233d6e93240376dd1ee3c20e50120347392960a906d, 0x1270973903427436b39607f39777516a2797c244e7be4683600d00464237c94250ce3816713d11be78b05a0003c216e0e501270973903427436b39607f39777516a2797c244e6710ca05205a8036e306d6c971762b0011a07196cd6cc078409, 0x7392a500106d2900ec7792850cf6010780007177190526ed63964f64e76a6c905a3c20e50127097be07f16e7390344683600d00464237c94250ce38127436b39639777516a2797c21b204b46a6b92772a845933c18e2c907606d0003c216e0e5, 0x1e26ae65960734336c2ee2ea65a5cd2501980000120464237c94257be05264e64f2b36ed05a3c20e570907f16e7390344683600d00ce38127436b39639777516a2797c21b233c18e54b0ca00005271771964f76a6c964e5813c22160e5012034, 0x8f10a1a204c04c0003c20e50127097be00106d0ec03405271771964f76a6c964e5817392a52ca2902165e02e20ca6ed6390464237c94252b305a07f16e4683600d00ce38127436b39639777516a2797c21b21c97767b738654b60c11e5741c7, 0x6d05271771964f76a6c964e58100162b34507866f04c39304c00007862b05271771964f76a6c964e5813450017797647a17a37a53f36ed6393c216e0e501270973903427436b39607f39777516a2797c244e67162119833169575b77b682, 0x7c212f1b219856f54b33169549a75b1fe7a01a000075c80019800006d0527177196ed6c939601207f39776a1043c216e0e570973903427436b77516a2797c244e67119608500162b03701a2141b169a69968e76f14a6f16e20991121ae43c01a, 0x180000127be04c01a3c20e57097177197790cf06d2ca0010ec0347392902855db2bd16e27436b03b7647a17a37a53f30526ed6390464237c942564e64f2b36c976a08505a1c907f7767d016a3963977754683600ce7b73861cf3cb0d0381279, 0x27436b03b05264e64f6c976a7073200ca6ed39607f39777516a2797c244e6711960854683600464237c94250ce1c97767b73863610d03817d007268c14a1a011a1b61d446266260205d0183e925c2535bc4c404901800075c0180180007ba018, 0x39705276a10408516e2741c97be0464237c94257767d016a7754683600ce7b73861cf3cb36b7092ca04c01a2850cf5db03b0187a81d30bc56f4421fe0180000127be04c01a3c20e57097177197790cf06d2ca0010ec0347392902855db2bd16e, 0x187177190017797647a17a37a53f30526ed64e76a6c93c216e0e501270973903427436b39607f39777516a2797c244e6717a877b1b105d75b6656957af7b001a0000013c20e501203473906d2900ec7177197797647a17a37a53f36c939607f, 0x66175b7b06957af01800001a01805271771964f76a6c964e5816ed62b03704965832070734507832268264464d23b04900001a0013c20e501203473906d2900ec0527177196ed64e77962b0378087ac2850cf64d64c3526440df29f600049000, 0xdf29f2df5df0720007ac65866504c3203220d33466e806d0006ad6523206ea32234963004c0000526ed01803763664d64c01a33b76b62a32e04900062962532e01a0000526c971700176476a7197797a164e7a37a53f301801a04962132f7a0, 0x4683600d00ce38127436b39639777516a2797c21b244e1c97767b738664267132e0ec2900d406d2ca33c10133166b07266f3652850cf08f10a1a25db5510472de6d065351f2621d423307854307800075c8050780003c20e50120347097be739, 0x4344730353c42805e65d913a22b2f05273e909f01b0000526213040496ed64e03735262007804b6b933c33a45916d6e00780000523046ed6213526206267e976b64e0497ac0120464237c94257be64f2b369401805a3c20e570907f16e739034, 0x62130464e0497ac0120464237c94257be64f2b36ed05a0377393c20e503470907f16e4683600d00ce38127439639777516a2796421c97d07767b738651d36b7c212f1b244e3fc6710786f10991121ae34d5536d165136567f2c40df29f2df01b, 0x2261a000005230464e0497ac64f0180373c216e0e501270973903427436b39607f39777516a2797c244e67162101b63510108f10a1a20470d467219d3466e307833d01b0006d136566a5813450786e21841010006e96e868c35407800005276b, 0x10100001b05230464e0497ac64f6943c20e50120347393226581a01b558132f2a521600c28d2850cf0ec2906011a000030404905264e32218101b7ac0183c216e0e501270973903427436b39607f39777516a2797c244e6710d467233d5006e6, 0x6f135210100010101b05230464e0497ac6ed6940180373c20e501203473966a0d46720a92965001ea3360986206256f16f07ed0f13512850cf6d819a1a000001b05230464e0497ac64f0180370126351011a00786e20a37c86b26610d428d32e, 0x4683600d00464237c94250ce38127436b39639777516a2797c21b21c97767b738669430464e0497ac01b1a01016b200c6516612850cf28d32e0ec2902ca5db0ca6621d46577c847a07619801b0001a010101b0523046ed03732f1ea33662f620, 0x2900ec6b37b104901b05205a16e2741c97be07f0464237c94257767d016a3963977754683600ce7b73861cf3cb7090d038136b2797c21b25db0761d319807600031b65845916d1bf6ea7c810100001805205a3c20e50127097be07f16e739034, 0x77516a2797c244e6717be2ca0ca07669d0323531b166b7eb1a00006b86b37b104905264e00c01b3c216e0e501270973903427436b39607f39777516a2797c244e6717be1012ca0760321b144762f1a00003c200c0cf7390e50120342856b26b8, 0x1bf6ea09410f18433b6f109911216b0990000526b37b164e00c04931b6ed0376201a065865245916d3481bf6ea7076e118462f3521a00001a06b20186b832e0526b37b16ed62064e00c04931b01b3c216e0e501270973903427436b39607f397, 0x28d2ca32e0ec2901120851961041b133403254f2850cf1d95db03b1d30bc44208500001b0520376357eb33b6766f13271120001a00526b37b164e00c04931b0373c216e0e501270973903427436b39607f39777516a2797c244e67165845916d, 0x6350981ea3366d26f17b43526ed62008500001b01805205a3c216e0127390e50342741c97be07f0464237c94257767d016a3963977754683600ce7b73861cf3cb7090d038136b2797c21b244e6716b36b200c7b164e64f6ed0492b331b1a0099, 0x5203763562f3363526f11040000856b43f10526ed62562001207f3973960ff3c216e0e570973903427436b77516a2797c244e67118d07c1f00180373366f16f06c43523510a92960f17ed6d82850cf19a09900001b05203701208532f127, 0x67118d07c1f064f64e0183553513e80a36e31966cf3436e97d60987ed6d83450980000520856b43f164e64f0370186f23553e86ed6256203c20e50120347390a929632e0f116b33d61d2850cf7ed19a1960003553516d86d61384966de32016b, 0x5a0374683600ce1c97767b73860d038112f1b23fc54b0990986f12c45531481046142f00533bb46b2800355ee03500075c1681040000370996f20520856b43f16ed62010401207f3973960ff3c216e0e570973903427436b77516a2797c244e, 0x35516b3e80a36e379533d7946e97921e805304b39304279178f0350003c20e50120347392850cf19a0530000520856b43f11a607c3c216e0e501270973903427436b39607f39777516a2797c244e67118d0464237c94257be64e64f2b30496ed, 0x16a2796420a929632e6b828d0c839210345916d1f06ea0534ba0530000520856b43f16ed64f64e01b7980b70180373c216e0e501270973903427436b39607f39777516a2797c244e6710ff18d07c1a61f00350e41ea0a92966f26357e3334634, 0x2627be16e4683600464237c94250ce36127909c0884c70880000856cf0526b43f164e04903500c31b6ed11233407c00003500c6b20856b43f104905264e0187393c20e50120347097be07f16e4683600d00464237c94250ce381274396397775, 0x2b36ed05a0373c20e570907f16e7390344683600d00ce38127436b39639777516a2797c21b244e6710531c36ce5856cf66b07c62054b2ca65845916d3481bf6e06e10886ea0941a84820530000127393c20e503427416a39607f397775278355, 0x1a84de03f0000530350120464237c94257be0520856b43f164e64f2b36ed05a3c20e570907f16e7390344683600d00ce38127436b39639777516a2797c21b21c307c03f54b03f0000520856b43f164e04903500c31b0120464237c94257be64f, 0x16d6ea6e04ba33a18b0725532c508800075c15a05300003500c6b20856b43f104905264e0183c216e0e501270973903427436b39607f39777516a2797c244e7be4683600d00464237c94250ce38164267103f32e6b828d39210345916d6ea10f, 0x3c20e50120347392850cf6000980000356b203f05373913a0520856b43f164e04900c31b0120464237c94257be64f2b36ed01805a0373c20e570907f16e0344683600d00ce38127436b39639777516a2797c21b232e6b828d6b70c8392652459, 0x7269d0323154470990000350520881c30c70856b43f164e04900c31b58566b6ed07c6203536b203f05373913a01b3c216e0e501270903427436b39607f39777516a2797c244e6716ea6e809410f1a823d0df29f0980321800730f7438099000, 0x300326884473456d80350000520856b43f164e04903500c31b08858566b6ed07c6203531c36b203f05373913a01b3c216e0e501270903427436b39607f39777516a2797c244e7be4683600d00464237c94250ce3816710c709916d2ca18e076, 0x120464237c94257be2c90ca03f00001b0523c216e0e501270973903427436b39607f39777516a2797c244e7be4683600d00464237c94250ce3816710856b43f164e6ed04903500c31b03f0881c358507c66b6203530993224592ca18e07669d, 0x7f06d766b0b46351b16bd7d619d6e309410f0f408500005215464e0493226ed03562101b0180373c216e0e501270973903427436b39607f39777516a2797c244e67103268844733d6bd17a0cc1b107c0000350526b962a02864e03f459076000, 0x183c20e501203473915464e04945931b07c2850cf08565b03f6b932e0ec2900886e375334607c0003c20e50120347392a521660108800005203562101b0180373c216e0e501270973903427436b39607f39777516a2797c244e6710730f7447, 0x64e36c2b401c66b2ca2df54918543b54e04104100005203576b0180373c20e501203473907632e0ec29007c6360302ce2850cf0440880300007393c20e501203407c29f0df34505203576b01803732e0ec29063609805907c00005203576b621, 0x730f70f404700003005203576b01804b32e66f03763662101b05a3c20e50127097be07f16e7390344683600d00464237c94250ce38127436b39639777516a2797c21b244e6423616716d10b810a08f1a265b67a69b4ba0fc0476e35856ce31e, 0x65b6e64473226d264e7b403000003005203576b01804b32e66f0413456e33c20e50120347392900ec6217097be1ca34604767a69b33e36c7d901c0722ca07300039601207f39710f09401b3c216e0e570973903427436b77516a2797c244e671, 0x69b05203576b01804b32e67a65b66f3c20e50120347392900ec6217097be4ba1ca34633e36c7d96650722ca04100005203576b62101b0180373c216e0e501270973903427436b39607f39777516a2797c244e67103004b32e63666f041345073, 0x36b39607f39777516a2797c244e67101b0520356210414476d27b476b01804b32e0300370470736e96351b73436cf07600065c68e3276eb6dd33507300005203576b01804b32e03062103765b67a69b0416e96dd3436c767919132b6f2041000, 0x7e92ca7066d70723317a907600003005203576b62101b0180373c216e0e501270973903427436b39607f39777516a2797c244e67104b32e0414476d27b46ed0766ea6e23277e96f16c432c1b16926d03420410003c216e0e5012709739034274, 0x39607f39777516a2797c244e6714476d27b46ed0760476e96dd34b32762e6353430470003c216e0e501270973903427436b39607f39777516a2797c244e67101b0520356214476d27b40496ed6d104103076b0377be6b16ea6e20ec29016d0b4, 0x7d016a3963977754683600ce7b73861cf3cb7090d038127964251d36b7c212f63564d02864e2b431b66503f6b932e0ec2902ca0fc5db03b1d30bc56f1fd4e94420253c45e628001800003005203562101b0373c216e0e501270973903427436b, 0x7b73861cf3cb7090d038136b2797c21b264e6ed0492b431b7e966503f6b90ec2902ca1e75db1d319854b3317a96760723437f06e93460120003c20410520470320cf7390e501203428503576b01b01803716e2741c97be07f0464237c9425776, 0x1260300000123d20250000121da01b0000123f201800003703503004765b0180120641ca6dd0120000183c20410520470320cf7390e501203428503565b03076b62101b05a16e2741c97be07f0464237c94257767d016a3963977754683600ce, 0x1ca78a65b78832f78678407716f6e66e73540353263170370b51ea65032e3256b063b3410370003f13176b463e32f03700004b2830350006eb22f78e78b6e303404b33532e6dd63631e0340006e36eb22f78e3263176dd63633d03400001b025, 0x27c20916e7023840413ba3cd08903f00075c7dc04100001803002504e7fd35a0cb0e55c270803f00003759662f6ed0320b528d1c36b826033b67764836c3266766583403416e103b0000327b178b4b522f3f13047190646b378e6b41326eb034, 0x3f0460470491cd2582090523fa5122510e638c03f00075c16e3d21da10074b7fd7cd5154200890520000250477cd3fe0cb5c270804900075c41004700001201b03001816e70204135a0bd3fa03304600002501801b01227003f4284261e63f9, 0x306ed64f64e6c963946a2a82776b945905a01937104728b20905230d5122513e10e638c07200001801b02501206e6ed16e0e57023840413e52093cd3d97da5b605a0000376ed64e03276a03b6b962a31b6656767eb03f03b000030012025018, 0x7f330427f1f20767f42ef7060f369607c0006d127f1f20152a02126b829420657907600075c3d21da7db2090e51e30cb1002661c17c302f40f3fe3715c228b2420226d17ed6fa1957082d07770051c562600423b13833d6e2005000025012, 0xa438d63a08800075c0100053d21da7db2090e53e41000cb1e32663797541c17c35c202f40f37101739d0b93691510b33fe59314e39c60d3a17f36946f307c0856b163a0ef2ef07c0006946f362b7082b96e56ec3042480440085a5326636085, 0x6e32e07226f808f69869732d67d0856d127f1f26b90840942a02121e865a10e33c1021904e70980ee6404dd49d34961e0850001b211635310d1a54db0980007776690286e56ec2b962a24863a0940006ec6e52b952e08f0006d18030e56ac6e9, 0xf6c14896220886a43c309400032a7ac64608800075c0100058036e307c3d21da7db2090e53e41000cb1e32663797541c17c35c202f40f37101739d0b93691510b33fe59314e36839c60d3a10882e07226f808f08577767e076085000010803, 0x100053d21da7db2090e53fe0cb5c21e38036e30853456f340e6e86e969769871b55032d09466d34b08500065c0940847f366e0996f300334c0a81270236cf6ce6b03433426ea0940000846226d80931c635328d7a912758509900065c6946f3, 0x527f3a10cb1f21000173681e32663fe5931c17c302f40f39d3790b936914e37f1517541d13e442137d42f5c26e52b96f36d106207638d7b16b30620006d13d220960d1e37bf3f24b56d56d40902df55f12914316306256d05106200075c07c, 0x40f3fe37101739d60d5c23a177769769800332d09407667e0940006ea01071b34c0946e209c0a36e10940006b16b033b0a300009c66d6543423346d009c00010e2152a43526c73425446d009c00075c07c08565b3d21da7db2090e537160d010, 0x4644dd02b13c52102b0007bd02b02b0007bb0ed07600075c3d21da1001c10107db2090cb3a10e57c31e360d37126602f40f00507c08565b06277768b09434567e07606200075c07c08565b0100053d21da7db2090e51e30cb1002661c17c302f, 0x4200651cc3dc0d13af3ee1c13690106d11b923f3a00366d56d47322ef05b26c6ec6e51df0e26b76b828d1f11023006a96580440754631461a437f0de4e70ba0a107602b07c13c4dd12a5041d51ba5a602b0002ed27f08b5d71d507c0007226f8, 0x6e56940037f334c6970855901ff5984f80e108500018217331b4c90850006ec0766947f307c00024f6ec69707600075c3d20621cd20916e30d37a42e2ed3f21da4f41007fd03341441327f37b1eb14b35e1f235951217001438c39e5153e10e6, 0x1f23591703dc0d13af0855381ba59009480452d0914630757276610850000c51dc4f009400075c3d20621cd2091da10016e51230d3f24f44137fd03341437a42e14b35e37b1eb0e26b830039e38c6b71026b37b128d6b202b2ed1f23e10e6010, 0x1a12ed2700101d51ba5c35a660e09f24424b3a653812f17354a09400075c3d20621cd2091da10016e51230d3f24f44137fd03341437a42e14b35e37b1eb0e26b830039e38c6b710228d6b20100140655153e10e64201cc3ee07c02b5b71a12ed, 0xea0c51dc6976984f91fa09f0004630756610ea7274d252d0c509c00075c3d20621cd20916e30d1da1003f27fd03314b35951217001437b38c39e37a5154f44134143e10e64200651cc3dc0d13af0ba42e35e1eb0e26b830028d6b23ee02b5b7, 0x7fd03341437a42e14b35e37b1eb0e26b830039e38c6b710228d0100140655153e10e64201cc3ee07c02b5b71a12ed1f23591703dc0d13af7bf0ba09459080409109c6e517309f69403e7f30ea46969769806a1fa44103e0006e51736945497f3, 0x37b1eb0e26b830028d6b20100140655153e138c0e64201cc3ee07c02b5b71a12ed1f235917039e3dc0d13af5381ba59080409146307565866101c1bf72780352d6ea1dc21858f5a430706a00075c3d20621cd2091da10016e51230d3f24f4413, 0x4130e26b830003e12113c08b03e00075c3d20621cd2091da10016e5123f24f44137fd03341430d3e137b38c0e614b01401008503e37f06a6e51826946977f303e00075c3d20621cd2091da10016e51230d3f24f44137fd03341437a42e14b35e, 0x27f37b1eb14b35e1f25123e138c0e64205151c17bf08b15a6b278b79e0850570e73456b16b03240940006b262579e29120230056b08500020311e6b506a00075c16e3d20621cd20937a42e1da1003f27fd03314b35e35937b1eb51230d4f4414, 0x16e5151da1007fd5123f24f441303341430d3e137b38c0e642003e6b906a09402b37a42e2ed27f1eb14b35e1f21c17bf6b278b79e08501f0e73456b16b032409c00075c03e02b3d20621cd20916e30d37a42e2ed3f21da4f41007fd033414413, 0x14b35e1f25155124f441341430d3e138c0e642003e6b906a37a42e2ed09c15a5900100140651cc3ee07c02b5b71a11c17bf0e73456b16b08033243126e861d62048a5a408434a06b20e69407858f6e552846368005b09f00075c0621cd3d2209, 0x30d3e138c0e642003e6b906a37a42e2ed09c15a59002b39e01009f33c1028040910a40b86e38036b16e634909f00075c3d20621cd2091da10034520e5045a40e00b800075c58f4450dd0a400075c3d20621cd20916e37b1eb1da1003f27fd033, 0x20916e37a51551230d3e137b38c0e64201cc3ee07c02b5b71a142e2ed1eb35e1f27bf06a09409c15a59009f07d01f8041ef0913a00846946616e507546306a00075c3d20621cd20916e37b1eb1da1003f27fd03314b35e1f25155124f4413414, 0x4133d21007fd03341414b01406520916e37a51551230d3e137b38c0e64201cc3ee07c02b5b71a142e2ed1eb35e1f208b59001f8041ef0913a00846946616e507546301f00075c03e6b90100621cd3f21da4f44133d21007fd03341414b014065, 0x3e6b90100621cd3f21da4f44133d21007fd03341414b01406520916e37a51551230d3e137b38c0e64201cc3ee07c02b5b71a142e35e1eb7bf07d01f0571ef3a00846a06946610916e507546301f00075c3f203e6b97bf07d0100621cd1da4f4, 0x4746e506b00075c06a02b1a13d20621cd20916e37a5151da1007fd5123f24f441303341430d3e137b38c0e642014b0140651cc3ee5b746503e01007c42e6b50d94390dd2110754746e518269477777937f7f37174572f72520d85c908b00075c, 0x6e861d62062934a0847a907833052866c08b00075c01f06a03e6b902b1a13d20621cd20937b1eb1da1003f27fd03314b35e1f216e5124f441341430d3e138c0e64203591705151c17bf01008b33c0e74803456b16b032434b48a62908406b694, 0x11022c50457920e06b00075c69466a6e50942f843553e0d722c2535c951e0dd09c0006ec6e553809400075c01f03e6b902b0623d21da1001cd7fd20916e5123f24f441303341430d3e137b38c0e64205151c17bf01033c0e73456b16b0803324, 0x1cd3f21da4f44133d21007fd03341414b01406520916e37a51551230d3e137b38c0e64201cc3ee07c02b5b71a127f1eb35e1f242e39e06b09102a08b6b52118046a00d90754f13a01ef09c7f365b4578030ea6e337f34512f1826e96e83a6538, 0x16e37b1eb1da1003f27fd03314b35e1f230d37a42e2ed06b59001f06a03e0104f44134140140655155123e138c0e64201cc3ee07c02b5b71a16b521180407531b0914744bc6e51821730a669437f4c97f30ea45707c00075c01f06a03e010062, 0x2f901f00075c06a03e6b902b1a13d20621cd20916e30d37a42e2ed37b1eb1da1003f27fd03314b35e1f25124f44134143e138c0e64203591705151c17bf01f06b07c33c08b0e70913454806b16b030c31258f5a420e01f00075c3d20621cd209, 0x7bd04002b00075c3d20621cd20916e37a5151da1007fd5123f24f441303341430d3e137b38c0e642014b0140651cc3ee3dc01002b1a15b703e6b906a01f2031d76b51ba5c309452f6947770032d97f334c65b8036e33452d66e931261a61c, 0x4f44134143e10e64200651cc3dc0d13af2703ee1c17bf0106216b962a02864e6ed06e5b605245931b24b8046b165809126c61d1bf4274ba34614a1a174145f33317817366c24e6bb37f6fa19546753b08702b6ec55953169403a0bc0c543702b, 0x6ac6e91bf6e82022fd3126585a407512a1c71e252e61a1d30bb03c0c144104000030d4910321f975a03a6ac2912022fd56f03e0002172a631157203a00075c01f3d20621cd20916e30d1da1003f27fd03314b35951217001437b38c39e37a515]
private def sub_c_0_8 : List Nat := [0x3d20621cd20916e37a5151da1007fd5123f24f441303341430d3e137b38c0e642014b0140651cc3ee5b702b01f35917039e3dc0d13af42e35e1eb01003e6ec6e56f30402173111376b26b83005a41211ba53804000075c20910051230d7fd6e3, 0x755a462946320e10209102a51e1360dd04000075c0106e53d20621cd20916e37a5151da1007fd5123f24f441303341430d3e137b38c0e642014b0140651cc3ee6ec5b702b01f42e35e3591eb2173111376b26b83005a41211ba53806a00075c, 0x6943046e536c46346465308a06a00075c3d20621cd20916e37a5151da1007fd5123f24f441303341430d3e137b38c0e642014b0140651cc3ee5b702b01f42e39e35e1eb0100406943046ec6e564e6ed06a6e36ac6e91bf0782912022fd312181, 0x3d20621cd20916e37a5151da1007fd5123f24f441303341430d3e137b38c0e642014b0140651cc3ee5b702b01f42e35e1eb7bf0100406b76af2021372fd6e36e91bf3126585a407524f12a1c706a03e6e546346409108a61e61f65331903e000, 0x75c3d20621cd20916e37a5151da1007fd5123f24f441303341430d3e137b38c0e642014b0140651cc3ee5b701f02b46a01003e6ea16d04006a6ec6e506b03e0006fa19553b06b0007770036ed34c62964d64c33b06a00013063e04000075c, 0xe66e506b46226b0ac02608751e52213c0c24d252c0bb04000075c01f02b46a3d20621cd20916e37a5151da1007fd5123f24f441303341430d3e137b38c0e642014b0140651cc3ee0105b703e34501c20524f64e6ed45962906a45b6e506b03e, 0x37b38c0e642014b0140651cc3ee1c135917036942e39e35e1eb01003e6d17ed23f30b2a01366b36b76b87b110264e64f6ed62626f45b13849632065807524f0406940322af75a03e00075c1956fa1cd20910016e5124f44137fd03341430d3e1, 0x2093e10e608a08b52226c3535cc08a0000ac10d5cc08b00075c0c20db52c08a1d31fd59908a00030f2122a057608a0006940322af75a07c00023f12504000075c01f02b46a3d20621cd20916e37a5151da1007fd5123f24f441303341430d3e1, 0x38c0e642003e04014602b1a17ed6d130b1366b37b164e64f26f6b86ed45b46a6261384963206580750140651cc3ee24f6fa19507c6e546208702670836c5b63006b71b935917039e3dc0d13af1c136908a2e858f1d71211ba60e52b0e308a000, 0x8b2e92eb09c5a45991e212a1c71d252e03e0001211ba5c55c609c26409c0006946ec6e553a09c00075c58f1d71fd60e59127230161a08b00075c3d21da1000621cd7fd01f01016e20937a42e3f24f403341441330d37b1eb51514b35e5123e1, 0x1da1003f27fd03314b35951217001437b38c39e37a5154f44134143e10e64200651cc3dc0d13af3ee42e35e1eb01003e1a11460406d11b97ed30b1366b36b76b87b130064e64f6ed5b662626f45b13849616139230532065824f07c6e570808a, 0x4f441303341430d3e137b38c0e642014b0140651cc3ee6d15b71a102b01007524f31b46306a6e508b0006d749202a08a00030b2122a013607c0006ec22a07604069456f2f40760006ec0766941f904000075c01f02b46a3d20621cd20916e30d, 0x6e532f35306b5cf09f25a04000063e6356b83366eb34c6f13526206546ed32c77767a31709f0005990405c509c25a62504000075c5c525225a5c962957a15d24b13553509c00075c01f6d27b464e3d20621cd20916e37a5151da1007fd5123f2, 0x3d20621cd2091da10016e5123f24f44137fd03341430d3e137b38c0e61eb14b35e37a42e02b28d07c6d27b40524205155b606e6ed64e0140651cc3ee6d15b71a12fd20229146a1c135917036901057358f02a08a2a408b0402e869466a67f6ec, 0x5123f24f441303341430d3e137b38c0e64205156d27b45b606e6ed64e37a14b0140651cc3ee6d15b742e02b03e28d2fd1eb35e20229135917039e3dc0d13af1c136909102a5df03c48a25a08a2e82e967f08a0005905bf24b08a00075c03e01f, 0x5155b606e6ed64e37a14b0140651cc3ee6d15b71a142e02b28d2fd1eb35e20229135917039e3dc0d13af1c136908b09f62957a24b13545f0a40006d27b46ed6d125a80c5cf5ae35303c67f4bc05409f00075c01f0623d21da1001cd7fd20916e, 0x3e138c0e66d27b40524205155b606e6ed0140651cc3ee5b72fd20229135917039e3dc0d13af1c136908a08b0a409f62048a2a403c5df08a00075c03e01f3d20621cd2091da10016e5123f24f44137fd03341430d3e137b38c0e66d27b4052420, 0x5b606e6ed64e0140651cc3ee5b71a12fd20229146a35917039e3dc0d13af1c136908a5c525a62048a62503c09c5df2a404000075c3d20621cd3f21da4f44131007fd03341420916e30d37b1eb14b35e37a42e02b03e28d07c6d10401dc01f512, 0x5155123e138c0e64201cc3ee02b03e28d2912022fd07601f07c6d16d27b46ed04030f62080c04000075c3d20621cd3f21da4f44131007fd03341420916e30d37b1eb14b35e37a42e02b03e28d07c6d10401dc01f5123e138c0e64205156d27b4, 0x1eb35e0143e142e0e60654201cc3ee01f02b46a03e28d2912022fd07604062f7ed1a15b708a06b1302ac1370100006e51396940322f41f956f08a00075c0100623d21cd20916e30d37b1eb1da1003f27fd03314b35e37a42e4f4413414014065, 0x3b0376ed64e03202b7e927731b03e6b966503f0400007e90b53346b803e0000250300120327ed1130050101cd0472090cf0a90df7046fa6ec5b75c902b00075c3f21da0621cd4f43d21007fd03341441320901016e37b14b30d51237a51538c, 0x3703203b0720401c302f33632f13e03b0000250120306ed64e62165b6b962a37661d45905a0220473680fd22120939e25111638c02f0003d20221e33e52093d92da08902200075c3d21da1001c116e3710520cb1cd7c302226602f40f022000, 0x6e50fd2097fd7cd30d51225137a51503307e3e13061eb38c42e14b2490e631470335939e21c06c42006510546b5b61cc48a3ee1d51ba1fd6ec57759252b4611411530bb0754d708b0000127bf08a0000121c10760006ed64e63e1e47eb040000, 0x1207608a06e6ed64f08b16e0e57023840410463e540c35a2090bd3cd35b27035e3d946639c07e7042205b63b04281065ec48a36a0d21fd0b93dd4b20e83fb3dc2230a043f4e602408b00003001207601b02501806e6ed64e0193710472aa18c, 0x37104718c6e50fd2097fd7cd30d51225137a5153e138c42e0e67034200651cc3ee5ec6ec09f1136bd34d08b0001a15b753809f00001801b02503001216e0e57020410cf0ec2090bd7045ec6ec3d05c731b6305b70df5c509c00001b025018030, 0x6e50fd2097fd7cd30d51225137a5153e138c42e0e67034200651cc3ee5ec6ec0a409f70711c1136303203267e935231b68f6e13430ac0006f85ec6ec6e518c7225390a400002501203003b0376ed7e37ec64e0325856ce6cf13e33408b09c019, 0x7e35e3d946639c7042205b63b04285ec6ec36a0d20b93dd0e83fb3dc0b85b70df5c508b0000120760376ed7e306e64f03211c1133267e93526f13342aa48a4b21fd1ff22357d0b800002501203003764f64e58103b7ec6ed03201937104718c, 0x75b36c6900fe32008b0000376ed64e03204008b6c91f705d3260806363f331b7a86577a014a75b68f6957e708b00001b01802503001203b0376ed64e0327e37ec08b0ac16e0e57023840410cf0ec04609c3e540c38b35a2090bd2973cd35b270, 0x35316e0e57023840413e540c38b2093ca3cd35e3d946639c3683ef12f10e0f81831a54d90c100002501203005a0220473680fd22120939e25111638c0ba00064464c3520b800003b0376ed64f64e03208b32e6c905d0803f37a86577a061814a, 0xc70660ca00003001216e0cf0ec0df7045ec6ec5b75c50c700001801b0120250300376ed08b6217e965b03b64f64e0326c962b7641f776a14a5817a13263437a36e97a53453f30b831b45932268c77b75b6950fe3313440ba62065a6bf6660ac, 0x6ed6217e904034323b2556bd7f06d63310ac65a16e0e57023840413e540c38b2093ca3cd35e3d946639c3683ef12f10e0f81831a54d90ce00034d4113466f16dd3553226db0cc00001201b02532e6ed6eb11c64834d0051916d11cd33e2097d9, 0x3b0c132e04008b65b6210326650ca3266360ac04000001201b02508b66503703b0c132e0406ed6217e965b64e0320cc6d10ce0051cd2090c70667a97d93310ac6200ac0000ce6d70ce00001801b01202503008b03703b0c132e6650ba66665b, 0x69246c24710c5300c100075c4f40ac00000c0403360f132f6c408b0000606251ea0400000376ed03203b6b20010070606253261ea03b00003b0376ed64e03208b62165b7e90c132e04036c31b6666363266eb64835219162024e33303b000037, 0x6ed00c04003508b6217e965b34369b36c66504b06e64e66f6361190cc0ac2097fd6d14130d603307e20441433e24e7d906609116e3840411d01593a53e53ba7043ef3ca3cd21946639c38a3b05ec3e25b774e1995b61064b02e148b4a61d611e, 0x7d941406609116e3840410ec1d01593e53ba7043cd38a3d45ec3e25b648b4921d64b90c103500075c4290c100003703b69b36c04b00c6ed64f64e04003508b62165b0c132e28e1db6c95812143450b87f00cc08b00001b01802503001203b037, 0x351b900100706062548934c33633b1db1137f06343346763316583203404966dc34603500001801b03001207602508b03703b69b36c04b00c06e6ed0353356eb1f711c1a664815811962165b6653521910ac2097fd34d64133e4130d603307e, 0x1991060f84d70ca00011325534608b00003203503732604b03b33503b00069b04b0356350321b978b00100776b64e64f6ed36c48934c7e31db1137f01381b330533d03b0001f764905604f79203700003203764e64f6ed03b00c04b69b36c08b, 0x50101cd0472090410cf0a97046fa6ec3d05ca0ce00001801202503003503b64d03204b31764f64e6355816e331b32268f4596ed02f0ba24e47f5856cf7e37a908b34335300501065a6530473e540c38b35a46f3ef3ca18335e46639c3681b2, 0x16e0e57023840410463e540c38b35a3ef3ca2090bd2a62913cd35b21927035e09e3d946639c0870135b63b042842636a0d22e12c80b93dd0e83fb1505f833463448f35120b6bb0d00007ba01301300002501801b03001204b31764e31b7a97f0, 0x3503b64d04b03231764e31b32268f45928d6350726ed64f6f26e35810ca02b03f3466b97e334b0ce0d00193710470492a629125814b1cd35935e2090d721730d37a20242e3112fd5740ca00075c3b30d700001b0250300180120766ed7e306e, 0x3503b0ca6e264d04b03231764e31b6ed63502f3c32c20b661d02f00001203503b64d04b03231764e31b6350726ed45932228d68f0ca33d02f0ba7e332f0237d65856ce6cf7a934335365a6a26530053451cd2ef15f0ca00001803002501b012, 0x32e2b71ca6e331e1896c767932b02f00001202503503b64d6f203203763504b31764e64f6ed0720ca6e202f02b61d3763347e363413834b16b0b60ce6e901032f0d004702b0006d16b20b60b60000b66f250734c69f0b600033a35169d0b6000, 0x74e1995b610636a4b02e14a623c24765a3e90e448b1d611e5af5301670d800066f69b03503b6f26350ce1844ba24e6cf1de6e169232b0d000000c68e6e93431e86cf2041270ce0006c767932b0ca00069b00c03503b64d6f203222f3f178e6b4, 0x1520dd00075c2c10dd00001b01802503001269b66f1197fd02f36c0d001c07e0ac2090d603341441306e00c03503b64d6351844ba24e5856cf1de66b09106616e3840410ec1d01593a53e53ba7043ef3ca3cd21946639c38a3b05ec3d03e25b7, 0x2fe0e61700654203691cc26b25a5cf0e300001802501b0300126c46ce64e64d3220ac2090d67fd03341441306e6f263516e3840413a52163e540c3ba7043ef3ca3cd2193b035e09e4663d06f81995b636a1060dd48b23c49511e3e906146c597, 0x6e64e64d5856ce66b0910e365a15f0dd04730d51225137a51514b3e138c3590140e61700654203691cc26b3ee5ec24b4b00dd00001802503001201b0763530ba0ac2090d67fd0334144130e40dd04730d51225137a51514b3e130f38c359014, 0x46c5084953fb1521340c90e102e48e0dd00075c0e10e100001801b0300250120ac2090d67fd03341441329704730d51225137a14b3061eb42e35e20a5b50e300001802503001201b0763456266ed2ef6d17fd36c01c07e0ac2090d6033414413, 0xdd0d800001803001202501b08a6ed3452ef6d17fd36c01c07e0ac2090d603341441332e06e6f26350dd32f0e316e3840410463a53e540c3ba7043ef3cd2192703b035e09e46639c3d03e274e5b636a1060d248b23c0b93e93dd11e1fd1ff0e8, 0x68c77b0d000003503b64d63503200c69b02f64e6ed36c0d06c962b76405d7a162165b7a321414a7a532268c2043f30fe77b75b02f00002f32e0d86930d00d000003b0356f269b32e0ca66f11902f36c64e00c64d03203763532268f0d83436e3, 0x1201b02503503b6e20d064d02f03231764e31b6ed6f26351897071846c762e16d6e93511e81b76d86830050661cd0c72090d800003503b64d02f03231764e31b64f63532e6c97647a17a37a53f30d03203227070d00006c968f0fe14a75b, 0x3231764e31b6ed6f26356e20d85856ce6cf7a93436e16e94ba08b0050e11cd66509c2097fd7e301937104724230d51225137a5151a135939e01438c1701160653694201cc26b3ee09409c00018c5ec09409400001201b0250050661cd7d40e1, 0x31764e31b09c32268f4590d04ba08b0050661cd0c72090050000120300250d816e0e50cf0ec2162097045ec6ec6f85c60d80000250470d80a43df0d80002b92c76e518c0d80d80007ba2e01a75560d800002501201b0300760d003503b64d02f, 0xd223c0b93e93dd0e83fb3dc0d05ca2282436055c12eb00500003709c2e85d35971c80d000075c2f209c00075c13708b00079479502f00003503b64d63503202f31764e64f0d009c0d86e358100558500500001201b02502f03503b64d7a9032, 0x176b05c1b564e64f6ed78f7e362579133479263416b35535133a3e865336c32b6747980b702f6e36a608b3200473e540c1e338b35a6a57023840410a90460df35e19246639c2093320bd2a63cd35b27014c3ba7040335b642836a6fa3d05b7, 0x1b617469b5455d322812209c03503b5700d059d02613f4b91c20ea5b00610c24480ed0006c26f13550ea00020f1f659d0d000075c30803b00075c31303500001237170202b00001201803002501b03203563503703b6f202b0056b21b978b042, 0x4135b4280d238b19214c36a0b93dd0e83dc32b31907462433c2564be0ee00001803001201b02504704627040c39c4663e535e7020bd35a04135b4280d238b19214c36a0b93dd0e83dc3fb1e32097043d023c3e96fa4263ca3ef1b209e0a96ec, 0x2097043d00415ca35563204627040c39c4663e535e35a35b4280d238b19214c36a0b93dd0e83dc3fb23c3e90335c90df03b5d32396090260ee69b0754bf05b6ba7f00f100001b03002501208a01807604704627040c39c4663e535e7020bd35a, 0x28e0ed32e0462703e535e0bd04135b4280d219214c36a0b93dd0e83dc3fb1e32097043d023c3e96fa1b20a96c20f11c20f42635455d312203b0610d059d5761d20265ab4480c20c20002372362356d80f400001b0300120250180477020bd1e3, 0x3001202535540c46639c11438b0477023ef3ca1b028e0ed32e6b26320bd1e32097043d06fa0a90415ca0c20d032f31a79e65565b65465a34b0c20006b262579e32f0d000001201803001b02535a07e35540c46639c11438b0477023ef3ca1b0, 0x3e535e0bd35a04135b4280d219214c36a0b93dd0e83dc3fb1e32097043d023c3e96fa1b20333ba3843cd00527f0a907e0c20cf0f109c69b5d332b2391c82630ee69a6091db53c0542e80261404bf56e0901f362d0c200075c1560f100001b018, 0x57020bd04135b0462704264282b203327f0cf09c69b5d332b2391c826369a6090542e80264bf48e0272d911b05400002702a02700002a0296d602a00001b03001202508a01835540c46639c11438b0477023ef3ca1b028e0ed32e632046270, 0x2b26fa09e27f0a932e28e6b20ed0c26b532f2912c86c205402603b2fa0615c95d72630511524344600a202600001201b0180415ca7020bd0330055d32392636095c90260df09c0a705b6874bf0750260006ba7f009c00001b01801208a025355, 0x5b75c905100002503001201801b1cd2090477040410cf0a96fa6ec3d05ca03b00001b01803002501238b0477023ef3ca1b040c46639c1143550462703e535e0bd35a04135b4280d219214c36a0b93dd0e83dc3fb1e32097043d023c3e9005426, 0x33d6e30540000250300121e32097046fa38b0477023ca3ef1b20bd40c39c4660a900537c3556c563202604b03b0cf6ec31b62205105406101565b63a80333d6e30260006b86b733a0610002ef7f431a66d65405405400033433a6b90540000df, 0x42838b40c19214c3ba3e53843cd3ca3ef0a90052dd0156b83926b71908034960c26de04432a33d6e20ed00008a0180120250058030952184a311a1d247e5ab19c2bf5550c200003002501238b0477023ca3ef1b240c39c46600565565b63a803, 0x3372dd0a76236b83921908034966e20c233d6e60c20000120250477020bd28e04b03b0540ed66e2ef7f46d56d434e63231a66d6543340ed00001b02503001801228e05435a04b0751e32097046ec0470cf1b96d16fa7020bd04135b046270426, 0x9c7a962c32f64c3256c56243370ee0f100075c3980ee00001b0250120300180ed1e32097046fa0477020bd35a04135b04627042642838b40c19214c3ba3e53843cd3ca3ef0a900504b05403b0cf6ec07505162231b7a96327f032a34e6a26d8, 0xfc0008034096e36e90110f80000250120300c232e6b21580ed0261e32097046fa0470a90050cf6ec3260510f16250f70a765b8034096e36e133d0f10007f06d66d71c07e565a0f700002503001b0126b21e32097043e535e79e0a77f06d66d7, 0x1b02501208a01869b32e1e32093ba3e50470417023843cd4966930116e60952183540ff1db0ad7f00ad00001b02501208a0180761e32093ba3e504770209e38b3ca40c1923ef0130413843cd32d0741fa4a20ff0000056250f869317e011, 0x952184a311a1f647e4af19c08c47b08c0007bd08c08c00001202566e65570200569b6870fc1ac3346340f83eb6933283496de0f80000250120300c232e6b20261e32097040050f10fc79e0a70ad8030f86e36340113346e86e96c53943420f1, 0x300181e32097046fa0477020bd0a935a0050260ed0c232e1586b20f165566e32f0f803b0cf6ec0753260516f109c08c8036e333d6e932434363402600001b02508a01801238b04770240c19214c1e32093ba3e50413843cd4966e233d6e36e6, 0x3d230e01740c3ed74b7d53ce16e37a30d41337142e0e208c00001802503001b0120050471e33e57020410a920935e0bd7046fa3d00266f26ef0350063265d300c04b69b33932e1206b56230fc6870a77f06d66d76520ee319624026000025012, 0x1207602519516e00500c04b32e28e0fc79e0c27cd3fe2660cb3a17c35c22d037e1f22026fa40f7140ed6870f100002501937129127f0973b26d75792150ed00001802503001208c16e3710191cd25820914b38a30d37a35e42e0e20c2000, 0x491cd25820914b37b30d37a35e1eb42e0f832e01f6227a97f03a06556d80c239280349634768f6de32a34e6f202600001803001202500516e1cd20930d37a42e2ed25814b35e37b1eb1f251237101927f6b20850c265b8034096e36e933d0f8, 0x1950f10193716e50491cd2580f82097fd14b32e37b30d37a08735e01401f1eb06c42e0653692793ee6fa6ec4620751040c265565b3a08037456e333d10a00028d39269f6526588033a04966d834710400001803002501200502616e0193710f1, 0x1111ab3875e53261034de11e16c5044e41c71e00c90b053311300002610a49610f34133d6e611200003002501b08a0180123e50470417023843cd1e32093d935a6e21b36ee6ef32a09b21d68f0952184af10f00003001b02501207601800516e, 0x5330b00001021036b611600000511280302610a32e05411339211300001801203002501b0477020bd35a04135b0462704284262c838b29132e3ca3ef40c39c4663e535e0d219214c36a0b93dd0e83fb1502b227f1e32098036e333d6e86e9324, 0x3843cd38b3ca12f3ef40c36839c46619235e0051128036e311333d6b20076e81bf6e93263241111ab6f26dd6251160b03326236584dd31b18a64c4e411411200001203002501b40c1921e32090477023e509e4de11f18a5044e41c71e00c90b0, 0x2610a0471e33e540c38b70238404120935e3d946639c3683ef3ca3cd12f11204b69b32e3320fc1161136930113416e60260006238036e30116e81bf6e96581111ab3194dd62419011300001b01801202503002610a1e32093e53d9047041702, 0x55c0bb05600001b0300180120250477020bd35a04135b04627042642838b0260054b57b404f3f16d27926b40561716c867a32604f0000250300120050267b178b4b57b41546b332e6d206201f1cd0542090a770402600001801b012025030005, 0x477020bd35a04135b0462704284262dd38b2a040c39c4663e535e0d219214c36a0b93dd0e83fb1e32097043d023c3e90052b23ca3ef27f00c04b66f67a0a70ec5ec17165b1ec6ce6cf8031991056e30ce2166f80f53a323102405e20114d4d8, 0x35509a21d4ae0f500003002501b0120183e50470417023843cd1e32093d935a6c832637c6ee6ef32a09b21d05e05e00001b02501208a01807638b3e535e0477021e32093d93d40413843cd6d067634408620b4ac05e00001801208a03001b025, 0x1802501238b0477020bd35a04135b04627042642800505e1716cf6ce5856e38036da3266360f50f500001b03002501208a0180766f238b3e535e0477021e32093d93d47040413843cd35a00565b6e20a73346b80d86e66e7096322342218632, 0x1d20bb1121190240793a34992bf2cf1ba5bb0bb00003002501b0180120470417020bd1e32097043d038b40c19214c36a23c3e93843e54421fd59b49905711900001b0300120250180477020bd35a04135b04627042607572767211200001b030, 0x4262b23d93d427f1715856ce6cf1052603430a76b93330bb5ad2cf1e03a328c29507b58b1d50bb00001803001b08a0120251e32097040050a738b0477020bd35a04135b0462704264281710cf40c39c4663e535e0d219214c36a0b93dd0e83fb, 0x38b0477020bd35a04135b0462704264280051716cf6ce1e32097040d82166f80bb65b2600a70bb00001b0180120300251e32097046ec0470cf38b7023ca3ef04627040c39c4663e535e0bd35a04135b4280d219214c36a0b93dd0e83fb150005, 0x17a3452972d110e6d61a54e00f51221855d85064dc1524b90bf54911200075c15d0f500001b03001801202504f0477020bd35a04135b04627042642838b02600505605e1716cf0f50bb10f8033436e90bb00010f6ea10f00001b030018025012, 0xdb43b02900075c0db0db00001b0180300120250477020bd1e32097043d004132231b5cd11900001201803001b0256d10470417020bd1e32097043d038b40c19214c36a23c3e935a35b0462704264283ca3ef4663e509e35e1063436e97d60d8, 0x6d138b7023ca3ef04627040c39c4663e535e0bd35a04135b4280d219214c36a0b93dd0e83fb1503d023c3e94262b23d93843cd12f03327f3688031126cf2972d15e90f34096e92166f817a34510e6307f06d61191a55104ce0291525d80580f5, 0x35a35b4280d238b19214c36a0b93dd0e83dc3d47043ca3ef69f7f06d66d75ec69c1a535107e0f00e74c611e1ff2654654af08d08d00002605e0bb6d104f00502965b10f7d60d834532f69f0db00001802501203008a01b1e32097046ec0470cf, 0xdb6e380365b10f6e66da09632663608d32f5856bd0d505e0000120256e38036da3266d11e320904765108d0c70c408d00003001b02501807601208a6f26e38036e66e73541e32093e53d90470417023843cd2186da04627040c39c46635e0bd, 0x3066e65538b0477023ca3ef40c39c4663e535e00c69b66f23432f6ce6cf1991064a665a6541de7f40bb00004f0260050bb6d105e66f67a0db3456930ce80305e00066f00c0056e38036932b76e65856ba3490db0000300180bb35a02600505e, 0x6de3491120006f28034097d26e36e90f00d806112100001b0180250120301e32097046ec0470cf7020bd3d00410056f263634e63231b0f51128036e34f56e92166f85cd11200010f6de3221120003243216de0f50003263506ee0ce000025012, 0x510f0d86e66e709608d4bd2655c54bc05b08d0000120250bb66e6551e32090470051120c712110f1253456da3266367a980458528d32f11200010f3453496e61250008032ac1210000bb66e6550052ef6d56d40ce6f211234e58532f12110f, 0x300180bb66e65535a0056837a980407558532f28d07e08d8036e30d86e86e932434a7e308d00001b0250120300181e32097045ec0470ec6ec0cf04627040c39c4663e535e7020bd35a04135b4280d238b19214c36a0b93dd0e83dc3d023c3e9, 0x7a91991060f308d6240f533734e6236d831b12501c6588031bf10f00063280e0f57986a70b702f0f50003251794cc08d00004f02600505e65566e0bb1126306d808d3536c009350734e12110f6de0d83476e705e0008033436e36e90d8121000, 0xb780302f6e302f00001b0180300250121b94896c86366f26b238b0477023ca3ef04627040c39c4663e535e0bd35a04135b4280d219214c36a0b93dd0e83fb1500054262b21e32093d93843cd12f27f3686550bb32f2c82910235856ce6cf5e5, 0x65b6b56b60fc8034093370cf6ec6e36e93452166f81196325853301712972d16bf7f06d710e3515106c729d1065e850e0c902f00078b76b79e0f36250b700002501203010f1b94896c86b21e320970400532f0230a75850fc66a6ba255798125, 0x30d5121f542e3092f136e04f00003001801202501b0260050471e33e540c38b35a70204104620935e19246639c36827f0bd35b27070414c03342842636a2b20d20b93dd0e83fb04f05e1b904200778f4897916f26366c879210f02f0b706079e, 0x16e37101900506079e65565b6b56b68034093376e36e93450830f525529704f14b2587cd0cb3a107120a10f0005853306bf04f05e6c76c03510830000120253da46610608305e00002501b01203037101927f35935e26614c1cd2192090d7421, 0xc16e37101929727f0cb3a11cd7c35c21f220a3fe26637e71040f01f09328d1121c61250002a421557c11200001202f16e0260056b21b978b04200778f4897916c879210f0c232f0232666cf62505e10f0000120300180256c86366f278b1b9, 0x42e38c0e638512632637c6ee6da32a09b21d0d868f6ea0953542184ae1290005856366e27a90d86e66e73493476bd6d83a012600003001202516e37101927f29712520937b30d51237a1eb3e142e2493092ed1f220a56c12500007602501232f, 0x13700002501b0126cf3346ce16e37101935935e26614c1cd0c22192090d700c6b87a742130d12112642e13600002501b01203008a0180766cf33416e37101900505e36635935e26614c1cd2580c22192090d700c6b87d242137b30d512515507, 0x26637e46671040f0f301f6966b82020ed1360000051256b41293f112900001203001807602500516e37101927f5856cf1293877e313614b2587cd3fe37e0cb3a17c35c240f1f220d29b1122ef48963613704b66f4ab1290000256f37a96d8353, 0x6ee6ef32a03d66513900008a02501201803007616e3710190051296c866e6d067a32637c6ee6ef32a09a6763440866341362097cd37b30d51251525838c3e10e638520b21d4ac12900007602501216e37101927f0cb3a11cd0177c35c21f23fe, 0x2501212913900565b8036e365516e6e513a13c2090cb1cd5c23fe6ec2b971024801f00f00f00003002501216e37101927f37b30d51237a1eb3e142e2493092ed3a01f236e6cf6bd12101013c0003266ee6ef32a03d66513a0006c867a326, 0x502602f16e01937110f12965565b80313900f04b66f04d20937b30d37a1eb3e142e24913a3a02046d100f0007b43f16d26b430b2a021220a29730357613a00002518c16e3710190cb3a11cd5c27513fe5ec6d12c704d3f16b429720a07104d, 0x6e58036e316e0cb1cd5c23fe0496ec2b92486e827d6e932455062e10f00002565b65500504b02632e66f67a02f04d20902f00001202567a00565b80365516e37101937b30d37a1eb3e142e24913a3a02046d102f00078b79e0fc026000012025, 0x6e932455062e13900001202503002f00565b8036e365516e3710192097cd37b30d51237a1eb38c3e10e942e24913a3a01290f806040904f6e97d612900002501216e30d01937b1eb3713e124937a42e3a08036e313c33d32e74501f129000025, 0xb53360f10341410006b239232e13f00002501216e37101900565565b8036e302f10f2097cd12937b30d37a1eb3e142e2493a06d27b413c33d0f827d32e6d701f1290006d18036e36d01393456307f02558043306b66b90d813c0008036e827d, 0x6b869f33b34d6eb6f132604d00002501212916e3710190058036e314113901110f2097cd37b30d37a0c21eb3e142e6b22493a00d801f69f0110000250051398036e316e00c04b66f67a0110c204d7cd0110000058036e312900f33d6e932413f, 0x6e516e3710190d86e61411313497514ab2097cd35935e01437b30d51237a5152580d706521938c0e642e3853a01cc69c3ee25b6ec09f1310006e66303221416bd2551253c06d014100034d6eb13e3261254116f16d03553c063214100001201f, 0x1201803018c6e516e3710197514ab2097cd01437b51237a51525806521938c0e63851cc3ee6ec5ec09f14800002503001216e37101934d3c96eb4663266f141233b62013620930d37a3f438a42e35e3a014100002501201801b0306b204d18c, 0xc2b76930977d60db0db00001207602516e0051310c20977cd3fe26637e6d10cb3a17c35c240f1f22026f30ed1310000056b36b27b104d1316ea1416d11486306bd7f06d66d725512569c35234a6d06e133f32633968f64631b13100002501b, 0x37101900f00510a0491cd2580c20f820914b32e37b30d37a35e01f6b81eb42e10462233b31b63232a6f12aa31421c0db10a0001f22ed27f56e0db00012916e00f0050110db1310490c26b204d32e01100004b0f132e78b13100002516e005131, 0x1166e12900f00510a12510a0001256b233632f13e12500002516e1256cf13e3343366b80db7cd3fe0cb5c271012500001803001202516e3710192aa1cd25820914b37b30d37a35e1eb42e21c3140db0db0000180300120250114b512916e, 0x15878b0260fc33633b1ea1206870a70ad6d66d78037e56dc05600001100f0050bb66f67a0f165b0268031396e33456d134d05603405600066f04b00c33632f6eb6c41200f100000f1290114b566e10a00c04b0f133632f0236eb6c40fc335011, 0x32e6b86a30ad3516d80bb00002501203015400f0566eb3266f133b6f00111e32097040056b20400ad66e6d832f3510ea6a365433262331a1db6583413476dd4968030bb0000a73526d70ad0000250120300111e320970400f00500c04b05632e, 0xf6eb3266f16f033b3551141b00bb0516d128e6b82912c80a75e566e7f46d56d40f332f6540910ea0870fc80349634768f31a0754d05114bf10c2392655470bb0006db4f50fc00002501203000f0566eb3266f133b6f00111e32097040050bb, 0x66d68f37507550b4c922d0201724610ea00001b0250120300180111e32097046fa0470a90566ec0cf38b7023ca3ef04627040c39c4663e535e0bd35a04135b4280d219214c36a0b93dd0e83fb1503dc0054262b23d03d93843cd12f03327f368]
private def sub_c_0_9 : List Nat := [0x3843cd12f03327f36800f0bb3362aa2e56b213f32e8036b86b728d49633b1031905ed0f30ea62269f80434d66e6d820c34768f31a07550b4c922d0201724610bb00001201808a33628d6b76b87020bd0330050516d134d66e7f46d56d43341f1, 0x5e80ea0000110050bb65b05480332e6e378b06033d4096e90bb00001b02501203001808a0111e32097046fa0470a90566ec0cf38b7023ca3ef04627040c39c4663e535e0bd35a04135b4280d219214c36a0b93dd0e83fb1503dc0054262b23d9, 0x3526db6a33455a503400001b0180250120308036e31e32097041396f80472166ec0cf7020bd35a04135b04627042642838b1b978b0076b56b63453266301190ea13e6f16f03553526326d73301716d00ea0002b227f2aa2e534d13c6bd2972d1, 0x6f010a32f66e0a735217a0ea0006b20610d810a0006e33366b26570d828d6a903434d66e0993454f56d40ea0006d169f3450340000bb05601100f00565565b8031396e30ea0d86b903406434d13c0290290006e36eb0343266366f16f035533a, 0x1530000120052b270227f6e91292aa2e53366b26ac13c14166e34d6d10c76d76d634a1510002972d15e81410006ce6cf34213c0006eb6dd3261290000052b227f8030ea1396e96e866e3245506cf2972d15e91250006e30050ea6eb13e3266f1, 0x3fb4262b23ca27f6b269e07b2bf5683a314015600066e3541101ab68f1536eb3266f16f01153551b04e31530006d03427e93231ab35433606434d6b26d115334a6d769e66d0c774331a28d3262991530006d16b26d661f0c76b828d1031904dd, 0x39c4663e535e0bd35a04135b4280d219214c36a0b93dd0e83fb1504262b21e320970427f1562c80150ad11b0c717e2d656a5f81470ad00001b01803001202504704627040c39c4663e535e7020bd35a04135b4280d238b19214c36a0b93dd0e8, 0x3553526546200f351131a1e468f33f14700001b0300180120250477020bd35a04135b0462704264282b238b27f28f29e0ad2db2c65e40ad00001b01803001202504770238b2aa6eb3266f13ef3ca6f01b03520a333b63602829e28f04627040c, 0x2000814ac0630007bd08108100002501b08a0180126d16516b26d06ec0417023843cd2093d900509521833f6762550755b70c74a36b87c40c411a09132647e4633cf19b0c400034d33633b35269e1560006d066e0056eb3266366f16f033b115, 0x36a0b93dd0e83fb1500bb0291256ea36800527f03314733666e34d0c468f0756d16516b20643d93843cd12f1536d01513d023c3e92b23d409e32632a64631b6300c76b76b82600a31901037410f33254ca64715211710c14d5da4f147e0631fd, 0x7040bd35a35b0462704284260d219214c36a0b93dd0e83fb1501256ea15366e03300527f1471562e56e106306300001b02501803001207605601135a00f38b0477021e32097040bd04135b0462704284263e535e40c4660d23ca3ef39c19214c, 0x39c19214c36a0b93dd0e83fb1501256ea1513d93843cd12f03300527f36866e6d01530ad14706333634d6cf6b26d16bd2600c706300001b01803001202500f0110471e32093e535e40c46639c36838b7023ef3ca3d90413843cd12f0560bb029, 0x32f1416b22c62e56eb3262b50a80ad5ec0c400075c71d0ad00013c0a30a30006cf13e33433634d6b06b26d16bd0c70a300001b03001801202500f01104738b1e32097020bd35a04135b0462704284260560bb0297043e535e40c4660d23ca3ef, 0x2aa6eb3266f16f00a833b11514715165432b68429d5e71dd58a1fd1ff5081531060a300058d5fa4b91530007ec3510c76d81510006b26d169e0c73516d81470000127020a332f1710c42aa6eb3266f133b35269e0a30000120256ec2b270227f, 0x3ca12f35a53c4620750a800001b01801203002500500f01104738b1e32097047020bd35a04135b0462704284260560bb0293e535e40c4660d23ca3ef39c19214c36a0b93dd0e83fb1501256ea0630a32b23d93d427f09e32f2972d10c46b228f, 0x3002508a0477020bd35a04135b0462704284262e538b2aa40c39c4663e535e0d219214c36a0b93dd0e83fb3ef1e320909e6e11154e217d12c5081d81bd5e80a802414700001b0300120250180477020bd1e32097043d03e53d90413843cd38b, 0xd24262b227f11515350e5e80f30a22bf5b30a200001b03002501208a01804704627040c39c4663e535e7020bd35a04135b4280d238b19214c36a0b93dd0e83fb1e32093d93843cd3ca12f3ef3682310240a817d4e143c09b15300001b018012, 0x6300001b01803001202538b0477023ca3ef04627040c39c4663e535e0bd35a04135b4280d219214c36a0b93dd0e83fb1503dc2bf2cc5bb5fd23815300001b03001801202540c4663e535e38b04770219214c36a0b90bd35a04135b046270428, 0x4263e535e40c4660d23ca3ef39c19214c36a0b93dd0e83fb1500560bb0291256ec0052b23d93843cd12f27f3686ea0630a35856ce6cf13e13c3341061993362aa2e565a6b06b25ec1473260a25ed6d90f31535e82310240a81724cd2014cc06f, 0x4663e535e3362aa2e56b21415856ce6cf3341061992600d85ec6e66e73540a26360d57a96bd34734d6d80a200002501203065a1e32097046ec3260a26d90a200001b02501208a03001800f01138b0477021e32097040bd35a04135b046270428, 0x6eb13e32632f6366f16f06b233b11510a0613551b06e66e75ec09635432265a63232b3c066c3513477e38040f307e5114d04c602e10c0af43d02e00001b0300180120250477020bd35a04135b0462704264282b21e320970438b3ca3ef27f40c, 0x6eb3266366f16f03523550a26e63c03226320a200010a17a0a70a200001b03002501201807608a04704627040c39c4663e535e7020bd35a04135b4280d238b19214c36a0b93dd0e83dc3fb1e32093d93843cd3ca12f0337043ef27f3680a2, 0x35a70204104620935e19246639c0bd3ef3ca35b27070414c42842636a0d20b93dd0e83fb1500560bb0291250630ea02e66e6d00a233634d1566b26d10a36c73260a869f2550d83c000f0006b23450c73cf6b80a80006d16b23442602550c70a3, 0x4280d219214c36a0b93dd0e83fb1501e32097043d023c3e90352aa4262b227f2e55da1523d93843cd12f3683366b23356b76b828d19033b1035ed0f34ca4c931b0290000056e368b80301100001b02501803001200500f0110471e33e540c38b, 0x35a7023840410462093d946639c27f0bd3ef3ca2aa3cd35b27012f4284262b22e502965565b66034d8033356d16e30546b963a34c7d648d1416d025533002900001b01802501203038b0477023ca3ef04627040c39c4663e535e0bd35a04135b, 0x6300001201f09905600002501200f77700369400502916e0db1ad7cd3fe3c60cb5c22e400602e3366b233501f69f34d66e09902900002500565565b1398036e36f87222e053302e00001b02503001801200f6977770030050471e33e540c38b, 0x5634d1566d16c70630622920560003b22556d734410e2156d05440630000256360cb16e5c247d77769400566e7320565ec2c718c3646d80630a36ea0af34a65a6e133b0560007e36c005e0af0008036e96e832434a7e30a30000250596f81b8, 0x59337940f46639c75475536913314e0b305665565b34d8036d16e36706d710734b27d21033d06305600001202900f47d0053366b205632e01f69f34d66e20c0560000760120253366b216e0050db7cd01746626637e40f0cb5c27c33fe371019, 0x1413446d006200000f69847d69777700300565b66080334b6e365a06221061e62c33106200031b31906232e33563606200062262834c34564b6e133a06200001b02507601203002900f00516e0db0193710d67cd3fe26637e0cb0177c33e45c2, 0x8a6b270234426019910532e0ec5ec63631b4cc50f15214d0af0245bf4622440bb0002312306d00af00001b03001801202534d6d10560477020bd35a04135b0462704264282e50052b238b2aa27f0297f06d71070623366b269f32e6bd2556c7, 0x35b0462704264282b214c36a00f6986971fa12f03327f07447d6940bb0ea10a09149e4c21f44b921362d1792435290bb0006b20052b227f00f69847d0ea3536bb62d1416d013f32e3a98036e149632310a0006b27c432e7d96d01410ea000012, 0xb93dd0e83fb1503dc1e32097043d023c3e94262e50052b23d93843cd12f3d42aa27f36809e02900f3361566b25ed0f30bb6c713f32e8036b76b828d49668b1901032103541101ab4dd0bb00008a01b0120180760256d15b70df0057020bd041, 0x120250561e32093e53d90470417023843cd38b3ca12f3ef40c39c46600f00534d6d10620bb65b6608036e334513963a32e06200001b01803002501206234d05638b0477023ca3ef04627040c39c4663e535e0bd35a04135b4280d219214c36a, 0x6265566e7323361416b26b40bb13f32e8036b76b828d20c4963341aa0ea0290006b76b828d19033b1036e13541101ab4dd0ea00000573266e65569847d6976365856cf31b7a963233432865a65434313c35368b6e06d83450bb00003001b018, 0x7880bb0007770037796941bb13232e16f6b807732f78578406200032a3286f005600001b02503001801200f69847d7770050290560471e33e540c38b35a70238404104620935e3d946639c36827f0bd3ef3ca2aa3cd35b27012f4284262b22e5, 0x300183c625812f00078578700d78978a00d00000f47d77700369400566e73210a10a00033b3346f16c334c12720c6b232e10a00002900f01147d6977770037796941bb65a65406213232e66e16f6b835234b0776f149678432a354785786068, 0x508c36838539001534c6976980746940471e33e535a1923ef3ca0410460350a90bd2093d914c35b2707041fa72f4263d00066fa0a72b25d36d76d60871a549c1d81225b14792db14d54e14700001802b03002512f04735a0bd03312f000025, 0x2f315769415900002501b01202b35935e3e516e3c60191cd2090d730d37a3a042e0d70006d169f34c15600002510a33b6f100f0117770037796940056c300d33478407716f1326b21470c23c615300008a01b02b03001802501200f77700312f, 0x38b35a1923ef3e64663680410460350a90bd20909e3d92da14c10335b2707041fa36a72f4263d00066fa23c1715d61595d308715d00001808a02501203001b20900f01169769807449c1221fd20847950415915d5a015900075c0e015d00075c, 0x10a00002900f01169700533d0bb33b6f132a15310a8036db1bf0bb0000250290bb10a00f69733b6f132a77700300515d32f1470c23c610a00001b02503001202b01800f77700312f69732a01133d6980056b213f32e1560d714b2210471e33e5, 0x1e33e538b1923ef3ca20909e3d92da0131fa20b49b15300002516e1ad0c27227cd3fe0cb5c22e42e00066f853315d00001277700300533434066e6d06327a732201563034c1530008036db6dc1bf3241e834563463034031b6321470006c2585, 0x1515d3686d034c1e33e538b35a1923ef3ca63020909e3d92da09601331b1fa4a363220734408649b01300003008a01802502b0120766f101169769807447d7770030056db6dc1bf35415363466d32134863261e33c6aa08c32f3686d008615d, 0x1923ef3ca3e60410460350bd21620909e3d927f09614c1903cd35b2707041fa4a336a72f4260066f812a1e12b247e5b214d2c654d53080422e34907b66e20c15f00003002502b01208a01807600f01169769807447d77700369400508c32f127, 0x1201803002b01016e33409363404f14b0e910e25840f52029416800066e20c16700001202503016e0cb35e3ed2f52094660e951216100008a01b02503001801202b7770036b233528d6b701103469769807447d6940050471e33e540c38b35a, 0x16843030d0e82093a11cd7c31f221240f20629457915f00002501801203002b16e3c94666b23356b739c1023680192a01611686d07a766d16a3662661cd2584203ce26e3a042e16800001201803002b01016e14b0e910e25840f52029416a000, 0x15f39b16e15d1610196b227f3350340101672a03c91682bb46639c4303a11cd7c30e81f221240f20629457915f00001203002507602b00f0290bb33b1530057776970111476f147d0030136b233503415f16e01001927f1611672a03c946639c, 0x563016731b1716326d015908615900001203002507602b7770036b233515647d00516e16101001916727f2a03c916846639c43030d0e82093a11cd7c31f221240f20629457916800001202503007602b02933b6f10bb00f01147d777003005, 0x23c3e92203d81b27bf07f28e7ec33563550763631b67b09135367c3581063836ce5851990eb2310246e443b11d1571641f45710eb0005f25171d80eb4e64ee2251341f416a0eb00043345f0eb1c26401c416a00002b08a01814c6b200f47d697, 0x33d33a6ac7a44ba0c60006947f37ed16e1e31fb0160923ba35a3f238946f4684133ca58c3d006514c35977762610e3a50673db2704286d14262dd2a006e0333bb5b664f64e2ba28600362b1b93ef0d23843ec0b93dd0cd39c0e83fb1503dc368, 0x6db00d0006d17ed2dd2a07776266ed64f64e62a62910311d2912c85ef11d00028d6b76ac1904ba0986ea67c32031965811d0006d17ed2dd2a07776ed64f64e6940030041b962b77977d77e7807810777843837850c628d6b86b726f33445b634, 0x3ca58c3ef0334077f32862ba7ed6ed6260eb0c663534d3526f100631300d3106f833d63e7eb2ce7a95d535000d0006947770030041b962b77977d77e7807810777847ed6d10c663534d00d6263526f164f64e11d31b26f67b78635078878a1bf, 0x1035e46b82910e00007ba16611d00000631332a5d50eb0002dd2a00c634d3526f10c60006c86f23286325852972d15e70c600077700400369462b6d10160923f216e35a1e31fb3893a50673d03db27042846f46841306514c3594260cd39c3ba, 0x1c701d63a11b6b86b76ac1031904de50419c10c1d55490ae00001d0ae01d00032a0063f216e09235a1e31fb3893a50673d03db2704284262b246f46841327f06514c3590cd39c3ba3ca58c3ef1b203340707f0eb31011d0e063a54716c4de0bf, 0x1fb3893a50673d03db2704286d142667e2dd46841346f2a03ba0333bb1fa0750322b227f7770040031b906514c35907f2203d83ef06c3ca58c63f0c62463350e00ae0c60006d12dd2a02b227f1b90920cd39c3ca3ef1b21fb3893d006507f6f8, 0x673d03db2704286d142667e2dd46841346f2a00322b227f7770031b906514c3590cd39c3ba3ca58c3ef0c649d31b6406363356280eb65b34b65a33c1021900980c600011b28d6b81031900980eb00000d69869732d67d3f216e01609235a1e3, 0xcd39c07f3ba0333bb2203d83ef06c3ca58c1b277700300400d03269769867e27f2b207532d1fa2a02dd67d0c632e33d0ae63a11b6b76ac0eb4ba64049d63f2460e06e234d3526f100400000d69869732d67d3f216e01609235a1e31fb3893a5, 0x3351561680471e33e540c38b35a1923ef3e60410460350bd20935e46614c3cd27004e3ba70438a10336a72f1fa4263d000623c5d615934c00400d00062b1b96d10160923f216e35a1e31fb3893a50673d03db27042846f46841306514c359426, 0x34462363433c6240f203216e1610c20197cd26637e40f27f3a17c36961f200d00001808a0250120866976980741e33e52092da3ba1fa20b49c03200078678806878a1bf01600001b02503001802b01200f1530057776970111476f16980036b2, 0x39c1ab1b01151104e406700002501202b16e16101975127f2093ce30d37a1f242e2ed30336e04e00003002501207602b00500f7776970110290bb33b1476f100377969415f00d08c32f12701501646639c3686d034c78463007731b16f632132, 0x35b27072f4261710130000bb02900f01147d77700377969410a00d1bb65a65413216f0777840676b812778635234b7886f101606801300d00002b0120250300117770030053357ec6f16f035235166e6d834570704e3e540c38b3ef3ca35e466, 0x2680332e20467d7ec01600002b00f01169847d69777700502905600d65565b8036db1bf33d10a14735266d67d17a34563031b6323446d001316e1610190e32973a107120a00d00002503001b01201802b04740c38b35a1923ef0410460bd14c, 0x11611333233c62449d6323393286f201600002503002b01200f01169847d77700500d00c04b01608c46639c36802613133d32e3e538b3ef3ca69365f35e1b28031ea1161bf3366db11333900d00067a0f102600000d04b00f47d77700565565b, 0x3ca1141ab1b21b04e302900000f47d65f00d69777700331b49d62402934c64464334a0290006f264c33a02900032a3286f202600002b02503001200f01133d00d69847d69777700500c04b13169308c32e3e538b3ef3ca46639c36865f35e1b2, 0x6720934c7046d70a702900002b0123e538b3ef3ca35e1ab1030b006700001202516e0100976d705600001202b00f01133d0058036e96e81107771e83241bf69769800d02647d00365f02963262333233163462e34b34a6d834c01f6f238b3ef, 0x6800008a02b01801b0250120953540471e33e538b3e60ff0412093cd2183ba05600002503001200f69769800d01602601133d7770037796940058036e91bf6e813f3241e808c46639c3681106db02913232e16f07778478512727d61d0561e3, 0x6b816802900058533f6bf6d034732f61e28d02900002500d00f01169869777700333d0160260296de4966e20563c60680f832e01600003002501200500f69769802900d0160266de49605677700301133d6e23c60c212f14b47d1560d7010167, 0x16e01927f16101147d77700315d0346b81672a00683a11cd7c31f221226637e40f20629457903400002501202b16e0191612093ce30d37a3a042e06800001201600f69769800d04b02601063031b6325850117770030056de0296ea6df15d061, 0x66d0b63510747326d804e07f00002b16e0192971610683a107120a0740006366c86f204b31b63258532f6b80610f003400001201600d00f69869777700369400533504b01002663031b6325850298030341396ac12702900007601202b010005, 0x2900001600d00f01169847d69777700377969400513216f0777840296f26c832803478532f0290000346366c86f200c31b63258507f65a65409204e0ae3516c73433406de0340006d86d60740ae0006d17320740920006c86f27770030f0334, 0x16734c07f00001277700331b63034c00407000004b66f12004e00001203002940c36801600d00f69869767a6d00260326c503400002501207601600f47d77700300516e1610296b21b907065f0c234c0237cd26637e40f66e3a17c32021f20ed, 0x11407f3516360470bd35a04135b3e535e1e320933410665a3b43436bf6e26de0d53400b600065466d33407f0000250120300340291e320970404701600d00f69869777700304e07007f02663258507000047d77700300532f6b2335156013732, 0x40c39c4663e63e535e1e32093ba3d419214c36a0b93160e83fb15035a72f0d20bd04135b4262b270427f3510b66796cf2972d10bb0c634500407f0006e21898035e96e93240c600002b6d86d61710bb00001b01802b02501203040c39c6f2466, 0x77901666013216f07778400565b80365500c2047856d117102900000d00f01169847d6970050160290340706f232807f0f06c70b665a6323436de0b10160000f06c765a3433406de0b600001b01803002502b01207f6f238b3ca3ef047046270, 0x65a65569704740c38b35a1923ef0410460bd14c35b27072f42602931b03463258533117161e7f00290000250300121e320970404700434503400001201b03001802502b0470bd35a04135b04627042638b3ef40c19214c72f00f694777003011, 0x1200501665b80300f6600117770033436e933d02963663004e33503401002900000f01100501665b8033436e933d47d65a65569702902f31b63258533109207461e3457f002900002503001b01201802b00f01100501665b8033436e933d47d, 0x2602966d27d34b33d65a6cf02f02900000f01666065b65501169847d69777700300532802966d27d34b33d65a8066cf02f3356c73510700700000700920ae3450700000340136d60700006b933c02f03401348d02f00001201f07448d02f000, 0x1f02e63035380402e00001202500f01666077700300d0296c833565500516e1611ad01f6d60681cd5c23fe0062e402e02e00001203000d02900f69769867a0266c56d040c03236802f00000f01666065b65500d01169847d69700507050704b, 0x5465466d02616e16101f33c6c50197450683c97253a11cd7c33e446639c3687260d63fe26637e40f21a42110211036f37d2981e90715031fe78500d00001202900f01666000d69847d69777700300567a6d06c80263356c56b934433066d02f, 0x1eb3e142e7cc2493a001600000d7177190058034096e901100000f34c00f0007a233532665600f00002503001b01207602b00500f69477777900369747d69801100d01665565b66080313216f07778402902e33d32e13f27d6e81bf6e904b6b9, 0x71002e02f0006c932f6b83346966390f302e00002501202b00501927f00d6c92093ce30d37a42e3031f22ed36e02900000d7177190017797647a17a37a53f300570066e63901165b69301613601f00001202516e3710192097cd37b30d37a0c2, 0xd71771977900162b6c900516e16101927f01f2970293a11cd7c35c202f1f220a3fe26637e40f65565b0741120116d72146f301f00007601202502b00d6c932f00c00516e01927f1617177197790013a11cd0177c35c21f23fe26637e40f466, 0x6cc66e63908620b0111b36ea69333f6ec0cf68f07549c11a1d247919447e0546dd6f16f005f0483551151b05ad4e301d0110007bd0480480007bd05f05f00034d3367cc05400000d00565565b80327d0116e962e34370003200007601202b025, 0x2c35e756a2d70700001c149e49f31d04800003002b08a01802501201b03201f0470410bd1e32097043d038b40c19214c36a23c3e935a35b0462704263ba3ef3ca1b23684204663e535e00d7177190017797647a17a37a53f362b1f700f7006cd, 0x3ef3ca1b23e535e40c46639c3687077a86578031b30ea0c76d87045ec7a075b6956ec35a19214c72f0bd04135b0462704262d12973e63ba3d436a0b93160e83fb2b242027f5003320757b07af61e3530902137e304811a1d247b0ad14419e19c, 0x117072972d132f00c7a87cc6570138031b30ea0c76d80700c42aa6f16f033b35129d6206c05e70f31060c550d01100001b03002b08a01801202500501f00d6c97177190017797647a17a37a53f303232f7cc01300c1e320904762b1f700f38b, 0x2f0000121e302f01f00003001801202b01b02500d7177190017797647a17a37a53f362b1f700f6c900501f0471e33e540c38b35a1923ef3ca3e60410460bd20935e46639c36827f14c1b235b2703ba70436a72f4263d40b92b23160e83fb032, 0x3f37a87a075b6953340ac2097fd4130d608703303204702916103200008a01801b02503002b01207609000d71771963900516e3840413e540c3ef3ca3ba52a3cd1b44663681903d40f32131034c94a917920b63803200000d6c90050ae6d8013, 0x6b728d6b862211907519010349c50b11a22e02046103200000d62b0113457177190017797647a17a37a53f36c932f00c7a87cc0d86b728d6b862266180431b01f02f35303209302f00003001b01802500d7177196c932f0017797647a17a37a5, 0x7177190017797647a17a37a53f302f66e01604704627040c39c4660ac4133e620952a3ba3d419214c36a0b93160e83fb6cd6cc3e50413cd20b7006390f30117046f83682167fd0d603327f3ca3ef08662b34517a6c00a700c7a80d80cf6ec500, 0x3e63ba3d419214c36a0b93160e83dc3fb6cd3e50413cd20b7006390f37046f80d63d03682167fd03327f3ca3ef08662b34533233004b28d6226a20cf6ec0a73531a51195cd51007502a0f449c46311a07000001b03002501801202b08a00500d, 0x3ef3ca1b236804721604162b34571771977900161e50b7f029122e00c6a95d00d80534dc54119c07100001b03002501808a02b01201100d02f6cc3410057177190017797647a17a37a53f366e01640c46620952a03210e04704627039c0ac413, 0x7006390f30117046f80d63d00472160417fd0330ac41327f6cc3410700710a607f5d003200075c0d907f00062b3457177190017797647a17a37a53f36c965808e07131a7af75b77b69a7ac0d862207100001b01802501202b03040c19214c36a, 0x2097fd0164130d604740c1923ef3ca3e63ba70452a0463a546639c14c3d43e22703b536a0d20b93160e83fb15003267a6c81250a205403200002b01803001202501b00500d7177190017797647a17a37a53f302f66e01640c46620952a03210e, 0x1e35c23fe7226f82e058608f04b03200001202501100d71771977900100502f70066e6390320cb1cd0e51e35c23fe7221366f82e004b58602f00001b01802503001202b02f66e00d6cd0117177190017797647a17a37a53f362b1f700f0050ac, 0x3a34762cd0206a907b2c002000000d01103200502f65b80365562b34571771977900116e1610680296d77f07006cd6cc34b6390540d86b948d3300540007177190017797647a17a37a53f304b66f1760540000120257177197790010cb1cd0e5, 0x7047796ec6f862b3450010d86220472160cf11963702f6b904627040c39c4660ac4133e652a3ba3d419214c36a0b93160e83fb0057fd0d63e23a53b52b23e50413cd3ca27f65b8036556c96cd08620b33066548d07549c11a1d24795ad140187, 0x6b90200132972d10bb6d77cc48d1a510e34b33c07d2030705ad1d259b15b07f4dc02000003001801b01202508a02b0ac41314c36a2090d67fd2d81e05e702a0f429c58b13b22d46507000001b03001802501208a02b00d717719054011032209, 0x3000d0110320ac4130543ca3ef04704627040c39c4663e620952a3ba3d419214c36a0b93160e83fb1503dc0410d67043d023c3e90057fd3e23a53b52b26f83e53cd21627f02f65b65562b3457177190017797647a17a37a53f36c90d80cf6ec, 0xfb01f16e16102902000002503001201801b00d7177190017797647a17a37a53f362b6c900501134502f6550322090d60540477040412163d06f802004b66f5ec0ec0706cc69501375b68277b0110003323415d007000001202b01808a02501b, 0xd7177190110056e38036e662b1f70017797647a100f6c965b0fb32f7a37a53f37a87a075b6957e701f0ac4137fd2097cc00c6e70473e540c3e63ba52a0130410c73cd3d46d834768361e05607e66233c20357f01f0000050116e380365b00d, 0x110000057fb39933400f0000056a428d6b81c63347fb00d00000500d6c971762b0017641f77197797a17a300f7a53f30116e380365b0fb6e66e732f7a87a075b6953c07e702001f28d61e66134705666c00500002503001b02b01201807608a, 0x56d86a438b3ca3ef04704627040c39c4663e63e535e1e32093d93d419214c36a0b93160e83fb1500bd35a3a53b50d242604b27f2b200d2912c832f6c900f0115e50ef31d49665a34a01f00000500f7f369433467431d63433b37c3513266f2, 0x462704262c82913e63e535e1e32093d93d436a0b93160e83fb1500d21b23680290f94d918365934a3206b033d6e36e62a62e15f802900002503000501232f40c04765a34a4966af34333d6746e302002900075c3bf02000001803002501202b, 0x14c36a0b93160e83dc0bd35a3a53a40413cd04b6a46d801f46a5b60c864e64f6ed06e3156fa29131b7e37a980408705a02933410348f4b61fd2250a04e502f00001803002501200502b38b3ef3ca1a540c46639c10d19214c0470bd35a3a53b5, 0x6e233d0290000251546ed7e304b62264e31b64f0c80720477f06d648d02905a02900002503000501240c04769477978413207716f6e330502005400001b03002501202b01807662215404704627040c39c46638b3e63e535e1e32093d93d4192, 0x3223651810138036c980e19d07000002b02501b01801202f6221543e504704138b3e63cd1e32093d904b07264e0296b908916d48d4594966e83460290001546ed64f64e6220c811c04b07202f32f7e37850543260b56f216b634334029138305, 0x3416d748d6e610e1a52032166f80775024dc20e0535a305300001b0a607f5c607700001b02502b01208a01807638b3e535e1e32093d93d40470413e63cd0bd33d19d4966e603b6327a935409521832a7f041135509a21d4ae0710000057f331b, 0x6391064580275e74b92d65020a60bf5bb08600001b00501802502b01203004b62202f02938b3ef40c4663ca1b239c63a0706b90470bd35a3a53a47f36946ec0cf15404627042619214c3b53e50413e63cd1e32093d935e0716c962b6370bb013, 0x6f833d6c96376390130873436d748d36510e33c20307508605300001802b01200508a03001b02538b40c19214c0470bd35a3a53b50462704266c92d129762b2b227f15439c4663e63e535e1e32093d93d436a0b93160e83fb0d209e65a31d0f9, 0x7f369405307066a0a76b800933477067431d38763432606141100900032f01369f07000001b01203002502b0050180297f302f6221540470bd35a3a53a43e504138b3e63cd3ef3ca1b240c39c4661e32093d935e04b6b963a0700538030ef6e3, 0x32a02610e3534e01f402f19f5066171d82b656802600075c1621636d102f00062204b00f0296d800d35332f7a958502900003001802502b0470bd35a3a53a40706ce6cf6bd2600a702900003001802502b0051540470bd35a3a53a404b02f029, 0x1864b956605300001b01802b0120050300250476940cf15440c39c46638b3e63e535e1e32093d93d419214c36a0b93160e80410bd35a3a53a43d023c3e90462704263b509e3ca3ef6c913e5856ce6cf6bd0d434d7a980e1063331992dd632706, 0x2b00508a0180760300250096220470bd35a3a504627042638b3e535e1e32093d93d440c19214c3b53a40413e63cd3ef3ca1b239c46609e04b7f36940cf6ec0296a46b963a0262d10bb0136d765148d10e1a533c20307d0e72166f80774dc502, 0x40c39c4663e63e535e1e32093d93d419214c36a0b93160e83fb1500bd35a3a53b50d242604b0090531c364e31b0700933c32912c832f0232862ba0996bd5f110e2a02dd0f91550090001546ed64e62204b62112b6b90820ba45907000001b012, 0x2c832f01f07b66a01f0000250300050120090011540076b262240c04704b64e64f6ed76b31b6257e302333463433b16b6f232669400265d33d05a3386af6a234a3206e96de02005300001803001202b00502501b62215438b3ca3ef047046270, 0x27f6940cf6ec01f6a46b963a0b706079e6b50ef31d70620307d6a810e33d2166f80261190bb0133531a536551007502a0f449846311a00900000503001802501202b38b40c19214c0470bd35a3a53b50462704260532b227f7f30096b2029291, 0x2093d93d40470413e63cd33c20307d57f01f00001b03002501200501808a02b07604704627040c39c46638b3e63e535e1e32093d93d419214c36a0b93160e83dc3fb0bd35a3a54263b53a40330413cd3ef3ca1b236804b1546220090010537f3, 0x10633370610e02a6364110d57a931b0916323376b56ad80334b6e368d2166f80f907745845407902900032632a6ee02a0000057f36946d13456e38036e66e734935401f8046363266da6d90d302900001b02502b01201807608a38b3e535e1e3, 0x6b18033436e90790000773450770006e380323a6e734901f6a00770006d42ef1df05300001203002502b01800508a6b904b0470bd35a3a53a47f36946ec0cf30400938b3ef3ca1b240c39c4663e535e63a0290130d413e5856ce6cf07534d, 0x530ef6390df5b70a96fa5c90790000056b90090290530776b10790ef07b6cf02900003001802501202b38b40c19214c0470bd35a3a53b50462704262b227f3ca3ef39c4663e63e535e1e32093d93d436a0b93160e83fb1500d22972d15e907b]
private def sub_c_0_10 : List Nat := [0x5665a6800ee0860006d17f401308e00003001802502b0470bd35a3a53a46946ec0cf3046390a96fa33d05122704401a5a508600001203001802502b00502904b0470bd35a3a53a47f36946ec0cf30400938b3ef3ca1b240c39c46663a6b1079, 0x6e30448035a56e705635467333365a01a31d01a00002b0250057f33043456e38036e66e73413493540d51ac62c6c958163833365a62931d08f00002500503001b0127f33e535e1e32097fb0860ef31d05067408e0773450136e66e734935401f, 0x93ca3ef39c4663e63e535e1e32093d93d436a0b93160e83fb1500d23a43346b82912c832f5e566a0ef31d0a765a7f40293456ea34a34232362d0790006e66e73540290000250057f330400904704b6b902907908608f6d162b10b05301333d, 0x2b236a0b93d01b208f4de01d4c50950815414c125401d00001b02519b10c1934c854e0c508f00002b02501203040c39c46638b3ca3ef1101ab4de08600003001802501202b00501a00f38b40c19214c0470bd35a3a53b50462704262b227f7f3, 0x40c36839c4663e535e04b6ea01d3cf3266e20ea01d00002b00502501203001b08a0180763e535e40c46601a0797f367432f6b81036b738b3ca3ef19007b0ef6ea08604b35a28d6610750f365719214c0470bd3a53b50462704262d13a46946ec, 0x3e535e38b19214c36a0b93b50d20462704261e32093d93d40413e63cd6742d132f07b28d0ef66107501d34507a0a86e66e70298043260962186364c54a225e1d25b901d00002503002b0120050797f367407b0ef01a32f6b869438b3ef3ca1b2, 0x1a00f07901d7f408e0156746b76b831d22701a00003001802502b00507904b0470bd35a3a53a47f36946ec0cf30400901d31d07b6396cf0a96fa05101d00001b01203002b00501807602507901a04b0470bd35a3a53a47f36946ec00940c466, 0x2dd2912c85ef03100002b02501b01801264e3e504704138b3e63cd1e32093d904b6b908916d4596e86b14ba08100004b01d64e64f6ed27710126f05a32f6b907a0007773f101d6b407900004b7b13176b362a32f01d00001200504b7f3694304, 0x3001802502b0050120470bd35a3a53a404b00900401a7ed62b6d140c07a6b43f164e64f6ed62627731b26f08103e0313c31a61380503266e203e00075c3d21da1003f27f37ed6d14101e338b35a3807023842092862a014c3ef70412d0312ba, 0x74107a00064f64e04b58132f34528d70716d03e00003001802502b01201a0090470bd35a3a53a404b6d17ed00403e07a01d64e64f6ed7e903732664d26f08132f01d0007ed62b6d16b46cf3f164e64f6ed6267e913803730532633d6e207a000, 0x40c4663e535e6346cf0a96fa07a7851a634c08105a0516940540026250403453386e26af0693206e96db11106707a00003001802502b0470bd35a3a53a40cf6ec05105100004b31b16d4596586526af6e034833a6b008100028d6b76b86610c3, 0x6bb33303e00000501204b01a64e31b64f07201d00903e07a3346b86257851a60540513c31300692ac03e00003001802502b0470bd35a3a53a40a96fa05105100003001802502b00501200901a01d03e7e304b64e31b64f0720470bd35a3a53a4, 0x1d0006d162634d23b6eb32601a00001a0796ed00900900001d01a00904b07203e62a27763d06a05100900002b02501b01801201a64f64e01d0093e504704138b3e63cd1e32093d904b31b03e6216b908916d4596526e86ea2a80821e5346741, 0x3e05101a00002b02501b0180126ed64e00962f6353e504704138b3e63cd1e32093d904b62211c0c83260b57c16b90cc08948d03e00002b02501b0180126ed64e00962f6353e504704138b3e63cd1e32093d904b1c363e0b56b912b089082459, 0x13403e00001264e31b16d4596526e86ea1e523d05400002b02501b01801262264e00962f3e504704138b3e63cd1e32093d904b6b90700897c116d48d4593466e803e0000053270b46f16f070606133a1ea6b901d00000962f63576a04b01a01d, 0x1d03e00434c00400003001b02502b01801206e6ed1e32093e53d904704138b3e63cd5b600959676a3ca3ef04627040c39c46635e3d419214c36a0b93160e83fb15035a04b6220c803e29105405a6a21e57a97eb0873314906251221fd47057a, 0x1b00501801208a7f33656943261f76eb6ec0cf04114c36a23c3e92093d96d06c10d434d21e6ef6ee0ef09b21d6da2166f85cd0964af12a2074874ad14916902405857701a00003001802502b0120090470bd35a3a53a404b63562f01a694003, 0x9b21d4ad1222074864af14916902c05f57802400001b01802b0300250120057f36943261f704704627040c39c46638b3e63e535e1e32093d93d419214c36a0b93160e83fb0bd35a3a53a43d00413cd01a03b33d3416e36e680301a00002502b, 0x4b32608836501a0788036b16ea0246c10a728d66101a00001b02b03002501801208a6943261f76eb04704627040c39c46638b3e63e535e1e32093d93d419214c36a0b93160e83fb0410bd35a3a53a43d023c3e93cd03b0875003366ef6ee6da, 0x1b240c39c4666a463a03e0006eb3876483361076a403b0006e202402c00002502b01203038b3ef3ca1b240c36839c4663e535e6b16ea0ea3361ea6f16f06b01151b01101ab4e402400003001802502b0056220047f36940090470bd35a3a53a4, 0x1200502b01a0047f369438b40c19214c0470bd35a3a53b50462704262b227f3ca3ef39c4663e63e535e1e32093d93d436a0b93160e83fb1500d204b02c8030ef6e36e86e96ac11103b12903e2912c80675e503b00002503002b01238b3ef3ca, 0x6f26c87006cd6cc23208720b6de35509a21d4ac06900005a34d0670000056f16f033a35270605a00001b02502b01208a01807662200938b3e535e1e32093d93d40470413e63cd04b7f048d7a933c07d2033300e76cd6d033d03e000030018025, 0x58030ef6e305d33d07100003001b01802502b01200503b01a6220047f369400938b3e535e1e32093d93d40470413e63cd35a04b6a46b903e0676c806a33d6e307180303e00033d0716e63220710000057000696390ef06a00008a018076, 0xa73360d36f107a00003001b02502b01208a01838b3e535e1e32093d93d40470413e63cd35a6c86f207106933d4966e60293416c535509a21d07906900003001b02501201807638b3e535e0477021e32093d93d40413843cd35a0962184ae079, 0x2b01200508a0180047f300901a03b03e07d65780338b3e535e1e32093d93d40470413e63cd35a6c86f206a06133d4966e60293416c509a21d07906100003001802502b0050470bd35a3a53a406933607a1ea6f16f06d870635107d0000057f3, 0x1101ab4e403e0000057f36946c80517006390ef6e221b03b00003001802502b0050047f30090470bd35a3a53a404b62201a03b03e07d28d65780480306106a6c16d81c67fb70033d4966e634701a00000507a6b877033b6f106a00003001b025, 0xcf40c4663e535e38b3ca3ef0248030ef6e36e86e96ac1290401111ab0b00a607f5c506100002502b01200503004b00900403b7f369438b3ef3ca1b240c36839c4663e535e0517006cd6cc6390ef31d21b1bc6ea0ea3361ea6f16f065a1151b0, 0x1f63680401f0000057f36b96b73360a76f10d306100000503001802502b0470bd35a3a53a45b70df0047f369400904b32603b03e6d06360613456e38033c06e60d503e00001203001802502b00501b04b0047f36943260470bd35a3a53a46ec, 0x63601f06a0248030ef6e81bf6e96ac1816485503366467fb6b934f6a07a933001f0003456e38033c06e60d506a00001203001802502b0057f36940090470bd35a3a53a438b3ef3ca1b240c39c46604b06106a63a3456e38030fb6e76e6051349, 0x3e909e3ca3ef02a32a08833664628d6b76b86512601021907fb63d0980f33254ca11715210c4f16121d52d756407900069404b6ac07833602a0790000057f38030ef6e86e907855008863d02400000500904b0047f369403e1f70516d06eb03b, 0x7f36946ec0cf3d00410246b10795cb0dc28d66102400001b01802b0120050300250047f36eb04b0246b10790096d01f700769438b40c19214c0470bd35a3a53b50462704262b239c4663e63e535e1e32093d93d436a0b93160e80413a43d023c, 0xef3491ea6e626033d6d003e00006106702400003001802502b0050047f36940090470bd35a3a53a404b0df5b703e6eb1f70516d001f0243456e38036da3c06e60293496d96be0d334d01f00001b00503001802502b04b0470bd35a3a53a4004, 0x9021328d6b71036611900750884ca4c21170f40ab4e705300000501a01f62b6d10047f369400904b03e3266eb00834d33d0537f46d03367fb26003e00003001802502b00501a01f62b6d10040090470bd35a3a53a40240537f42ef6d47fb399, 0xef02c00001b01202500508a01803007602b01a01f6d104b0470bd35a3a53a40047f36946ec38b27f04627040c39c4663e63e535e1e32093d93d419214c36a0b93160e83dc3fb0413cd09e3ca3ef3266eb34d0537f42ef1086d56d43363990f3, 0x2500507608a0180126f26c862b7f36942093d90ef31d6e205049633d0750080440290963412184a26c51f609a4af0530000056f22ef6d56d40ef34e6e26de34903e00003001802502b00501a01f6d10040470bd35a3a53a403e05302402c2ef, 0x35e1e32093d93d419214c36a0b93160e83fb1500bd35a3a53b50d24260413cd04b0047f369401a01f02c03e3260ce02a6ee6ef6d465228d03d01500400002b62b6d12b227f6c86f203e2a02dd0535ea1386e233d0445a534164c6c535503e000, 0x6e801500001262f63504b00401062215464e31b0c811c6ed3260b501d6b936506700900000501204b40c0090047b177722f3041543176b378e7f363e62a03105100400001b01803002502b00501200938b3ca3ef04704627040c39c4663e63e5, 0x516e0192911612093ce30d37a75a1f920242e56f2fd01a00001b02500503002b01200401015463562f00969401d16e01949176a11c64e62216104b6b90707c112f3c614b1cd0142093ce21937b30d51237a75a1f938c0e642e03a05216d459, 0x64e16e01928601a1cd0fd0493c60156f216b63433406201d0590150006e26b034301d00001200401015433601d6f16f06d835101500002b0120250040106220c811c15416e01976a63562f00969449101d01501a1cd0fd3c600900002b025012, 0x14b37b30d51237a51514f08720239e01438c06c3e10e642e6d80653693852fd10d2795b63dc3ee0d16fa24b3af45e13517856b37f7e845201d0450a50150001d603c0c043e01d00002b0050120250090040101546ed7e304b0726220c811c64f, 0x33c08205933d00900001200401001507062115404b00907264e62216d48d4594966e834601d00001801b03002502b07601208a00401015404b00907262264e31b0c806e6ed16e0191617e332f2910156943653c380e1950491cd2582097fd3ce, 0x16e01927f0101541616a46d80150c205d08c32f7cd3fe26637e40f0ef4667003a17c35c22b90fb0f37fb1f26ec2486966ea6b034a01500001200500900401028d00d1c67007fb01500001200401062215404b6ed0090720156216b907001d03f, 0xb363a0326e38030fb29720a0741126d701d00000507601202502b0150040101540097f36940017647a17a37a53f316e01927f16104b0163a11cd0177c31361f226637e40f46663902e70001600001207600502502b6c904b0040097f36946e5, 0x1062216104b6c90150166b901d1cd2093ce06830d37a1f27f048d42e7a93302ed6cd36e30301500001b02507601203002b0160156c900416e01900927f0101610d67cd3fe26637e40f3a10177c33e45c25933791f246639c75475536913314e, 0x876e663233d32a34e6e26f00db01600007603001b02b02501200501804b0097f369400416e0491cd20937a01925814b0140651613ce37b06c3692793ee6ec6fa7fd1956e50106227f03657a907508746201600002501202b00416e01900927f, 0x66a25542e3302ed6d036e30301d00000503001b02501207602b01804b0040097f36946e501062216e0191611950491cd2582097fd3ce14b37b30d37a01406c42e0653692793ee6fa6ec0160686a46d80c228d65710480480307531b496462347, 0x3b21610093a11f27c301501627f7f301f66a6cf21220d29b57c01f00007601202b00416e1cd26637e40f1610093a11f27c301927f01029720a0741126d701f00000502501202b01501600416e01900927f7f30101612093ce06830d37a1f248d, 0x1cd5c210f3fe6ec6b12b924801f6d03c02550243266eb6da34d01d0000250050120150160040100097f369404b6b901d10f16116e5c26ec1cd3fe6e56b12b924801f6d03c02551546c802402400000507601202b00416e0190101cd26637e40f, 0x6801d01f01d00001200502501d0150160097f369400401015416e04b0680976b204d13621e01d00002501207601d00900401016116e0c27cd26637e40f3a17c31f22020ed02400001200502501501604b0040097f36946e501016116e6b901d, 0x7336e37f14a7e86ad4e607e0fa44d0100000040056361480a431b6d71893650b401500012814516557601000000428e00d00000415800900001204b00401062200901501601d6c16a46d800d00f32f3535857a900400001200900401002469f, 0x17647a17a37a53f36ed63964e6c964f58106e1f733518c16e01929762b1610fd6362097fd7cd3ce0e337b30d51237a51520a7cc38c06c3e13060e90e642e70332f1f83690104200652795b63ee5ec24b01566f5b7345534707189135178320, 0x75b6957af3320160160006527b00160000040050011f73350156d76820b401500000500401b0257177190013937797647a17a37a53f36c958162b34570707332014a0fe6ad75b06677b67f80801500002503007600502b004018012717719779, 0x7601202b0050107177196ed63916e0196c92971610152a00e33a11cd7c31fc21220a26637e40f5835fb0150000047177196ed63964e6c964f58100162b0150163454eb14a3436e90150000047177197790017647a17a37a53f36c97f068277b, 0x34c0150000050046c971762b0011f771977933564e64f6ed58101062132f00c1480d86456d831572c31b1db0100000047177196ed63964e6c964f5810011f733577962b16e01001528b1480d80e36d77f06d670734a1db6e131b35264d010000, 0x2b0120254b56ed6217e364f64e7ed01016e01915832e6b262533463433b01501d7ac28601a1cd0383c616b6f201d00000401202b0056214b56ed32e62533b6b215864f64e7ed16e0191db31534f03834c3e808b4f568c28601a01d00064564d, 0x1d0fd20937a01930d42e5157030651613ce37b06c3692793ee4b57fd7cd3e138c5120e64205b630906e6ed64f64e6216456d866f11c31521f24b80458517507e25b29732f58120a18c33545d72c1350d836e6944912e81f957001f000004005, 0x80e28601a02400003001200500401b02502b01f16e01d0fd20930d51237a42e3091613ce4b564e7ed0196b200c14869449175a1f90245857a906616d4596ea6e803a02400002b16e01916129720a57002400007603002501201800402b00516e, 0x6ed6b276b62502302400001202500502b16e20930d01d0191613ce37a42e13a6eb64931421c2aa34d3277e466a01f0000044b57ed6216ed01d01f02463645b34c6256490030f114801d00001202b00501d0fd4b564e62116e01902432f585, 0x6d16ba09c1a126c09153446517802103c05737f52f5db4b90c502e0210007bd0bc0391d344302e00001202b00401b02516e37a42e30d01916129758120a5b56d102c7ac67f36506634565870732002c00002b00516e01916128675a1f957002c, 0x20937a42e30d1613ce58580e75a02130b02e02100000502b16e0191612a02122af02e00007603002b01200501800401b02516e1613ce20980e75a01928630d37a42e51570306537b06c3692793ee24b38c5120e939e3dc0d13af3e10e67cd7fd, 0x37a42e13a02433563664e51230900c31b0315856c40d428675a1f902e77000b03100000401b02502b00c7a916e0191616d109c00b06603a4596e200b00001202b00516e37a42e30d01916129720a5b565128675a1f957003100002501200516e, 0x1203007600402b00501d16e0191610fd2093ce37b30d51237a51506c42e70336930913a06527964e64f3ee01f02418c5ec33563602c5856c402180e77003128675a1f900b30b00b00003002501200402b0050fd01f16e20930d01d0191613ce, 0x32601a00002b00516e01928601a01000000402501202b00516e01901001d00b32e6b278b76b1b56ed7e301f20914f66a28601a00b00000402b01202501000b32e78b6ed76b62533463401d7e97e364f64e28e1581cd0383c616b6f201f000025, 0x63e64e7ac66b64f69416e0fd20937a42e30d1613ce62f6350196d12550d306614864865804c04e4f52173112a66f17ef01d00000402501202b00b62f63576a16e01916115832e6b278b76b6ed0403c61201cd2093ce30d37a42e07c010694682, 0x37a01930d42e5157030651613ce37b06c3692793ee00b63e30464e24b7fd7cd3e138c5120e64205b606e6ed64f62f63576b18c5ec01d2a034d2126eb3356f123b06d07e4b345d24113557e01d00001200501b02500402b76b01a00b3046ed7eb, 0x1f00000400501a00b62f63530464e01d01f6b27706516576eb34633547a23b70601d00002501202b0053046ed69416e01a0fd20937a42e30d1613ce00b62f6350191a633607c0b50d304e6f101f00007603002500401801202b16e01a0fd209, 0x64e6d11613ce75a1f928637a42e6d063e31b7a90e10fc04c03a02c0000040120180766eb63e62f6356b36b200c7b133564e6ed06e5b605a31b7eb66b25569d09142702100002501200516e16101a0fd3ce20901d75a37a42e30d00b62f30b02e, 0x64e64f6ed59676b7eb3352556f16f005a32c35502c75d6ae65903a36c0fc66b00b00002503001200500402b00b63501d3276eb01a0fd7fd16e2095157cd01930d3e137b38c5120e642001f02101076b3356f16f03556d27b46ed7eb25559664f, 0x1d00000500402500b7f369416116e1cd5c23fe71001a00000500469969a76f01000002501203000400502b16e01916100b63562f01a0fd6d02097fd7cd3ce37b30d51237a5153e138c0e642e42001d2861f975a3276eb01f6d20216d17b4010, 0x402b0174660e51cd26637e40f60d7c33a10cb7f34b511869a1fc5fb0600f932e6c963929720a1064e902c0000050046d80e51cd7f369400f32f3536c901f0491db80801f0000127f40e51cd3fe0cb5c21e366f63058513701f00002b36e303, 0x4e801f0000120040050256d80e51cd2663fe0cb5c21e37f36944b501f02c66f6e56ec2b971006079e0ef31d05e70617e65a6cf24834a70701f0000050120e51cd3fe0cb5c21e37f369402c02e02c00002500470871000102e000076012025005, 0x120040250e51cd3fe0cb5c21e328e1a15b77512dc0016ff02c00007601202503000500402b01739c4660e51cd26637e40f3fe60d0cb5c21e37c33a17f36944b56d801f6c102e14269a8081fc5fb0f91db3537fb39970032e060116291202, 0x310000050120040257f36940cb1cd0e51e35c23fe01f6b200c71001f0000120040250050e51cd3fe0cb5c21e37f36944b501f02e7103641422ef01f00001202500502c0e51cd3fe0cb5c21e37f36941b90010076f334c1426750400d06c802e, 0x30c5c403100002b01203001802501b0054b501f2090d66b20c279e7060ac41316e5121613ce1f230d37a42e2ed27f08531d65a1420ef0017fd03314b6d835334a4966306c17a904f5850320007ba78b0846216556b56b669433c17f62569a31d, 0x14b0140651613ce37b06c3692793ee30d42e2ed3e138c5120e64201f251527f7f36944b56b21b90010070850c20ef31d14279e6b56b60316a865a6ec32670620325b0321a15b734509f06b6ea18f13d63634a32337f56b62d0da3304e57a90a1, 0x3e138c5120e64201f239e51527f7f369414828e23f2ef7f46d46d50360ef7fb39926c0941461a437f0de4e70f20a10323335c03002fe6ad6ae3470320006d06ce04f03200007603001801b02501202b00500401f20916e37a0ac4130d67fd033, 0x1200502b0040ef03116e01f20937a42e1613ce30d0d67fd03314b0ac4137f36946c104f0d413e0db02a12603600007603002b01801b02501200500401f20916e37a0ac4130d67fd03314b0140651613ce37b06c3692793ee0315ec30d42e2ed, 0x500402b6d803101f20916e37a0ac4130d67fd03314b0140651613ce37b06c3692793ee30d42e2ed1f227f7f36944b50ef03632e6c97647a17a37a53f301d7000fb6cd6cc7fb0a43323536ea61e6a033f0fe0e275b7a001400001801b030025, 0x6c870032e0140000046c967532e03200000501801b01202502b00403101f20916e30d37a42e2ed1613ce1f20ac41327f0d67f369403201403601d6c932e0d413e6cf0db12102a1260140000044b56c132e63970003600007603001801b025012, 0x69416e01927f16101001a2093ce30d37a1f242e2ed01d6c801f6d10d31486c101f00000b01406801f00002501801b02b01200500401f0ac41327f2090d67f34b516e16130d37a3ce42e1f22ed03101469914269a76f6486343356f10db03201d, 0x79e6b56b60600743370830f501f00000502500b7f330416e6c401f6b203100a0970746b66c806700a00000500b01f0311b96b26f06f16c47f330416e0d300a6c88030d032f6a86e26b56b634508325500a00002b0250120050046f16c400b7f3, 0x6b203101f0360db0d37cd26637e40f6c70177c302e46606301700000500b7f301f66a1b96b230416e6c86f20d032f0ef6b56b66a86e234525508303600000502500100b7f369430404278f7917920310076b200a63616e34d4110680976c802e, 0x500b7f300a01702e01434d0686c801a07403200a00000502b02501201700a16e01900b27f7f31616d166a01f2097cd3ce30d37a0db1f242e6c82ed01d02e00002500416e75101a66f01f00000501207602502b00a00b7f330416e019161, 0x310016b200a7f330469416e0680971cd06004914201700000500b7f330469400a0171b900100748900a00002500500400a00b7f330469416e3356eb0176d101f7cd0db38714214802a3650170000056eb00b7f330401434d06838701a142017, 0x402b00500a28e00b7f330469416e0196b200103101701f2097fd7cd37b30d51237a5153e10330c238c0e642e70338579e0605890651cc1420f73ee6e55b71a16ec06b01700000501700100a00b7f369416e1cd02c04968201f00002500500b, 0x1901406807401a70014263900a00000501700a00b7f365101902c01a68201900002b02501200400500a01732e6c900b7f330416e01927f1612097cd3ce30d37a0c21f242e2ed01d7006cd6cc6393320ef6ad34133f6ea019000025018012030, 0x2b0313ef03600000a01238b03100000433502e00000432e02c00001d0045ec01f00001a00a3a401d00000b0170180193a501a00000b02b0bd01900000a03035a01700000400b0ec01400000a02504700b00000400500b7f330400a01732e6c9, 0x1a42604c00004b01227004b00000b04604b00003c03e1060490000051420450000041db04200000503c03e0f903f00003d02546603e00000a01240c03d00003a01235e03c00000a0123e503a0000360386f503900000a02b0313ca03800000a, 0x1808a09006300000a03e05303c00501b01a05706137306200003a01202b00a05e09e06100005702520905e00000a0121e305700003d03036805300004c04f0310bb05200001a04e00a3b504f00004d02b03114c04e00000a03d19204d00004b, 0x80804201002c6c900902e30404563964c70004905206206363806663706806d06f06600007606c06b42706f00006b06c1f306d00003a05e3d906c00001701905342006b00001801706f068000042065658341347707066000004332065000, 0x3d407f00007903c03e0b907c00004e01236a07900006104d05705505500005303351807400001701801903303300005303e03c03603800507254c0730000380361b207200002b0312a007000002b03129706f0000043b906d00006c06b5b6068, 0x57c08e08f07300005720f08f00007f08c58008e00008603603815008c00008628208b00008627b08900008504b3fb08600008203e0830e808500003d03039c08300007c07f03c03e08131608200000a02b0313e608100006c00a01202b03c031, 0x6c964e64f76a5813457076e107308900008303603807203e2d307300080804201002c6c900902e30406664e64f6ed06876a06d63906f04907041107306565834107470706d00034733f32062d07400069a03f69980800d00907307405508908b, 0x1700407e07e0000930945c709700001d00a0193d009400000b01b01804109300000405e00b0c709200001d6ec09000000b0cf08e00002c6c900902e30400d80869a01003903f06d08904563970008b3450506e380306d0007076e107308b000, 0x1206e06e0000360381b00a200003e0831140a100034d09c62109f00000a09b09c00003001802501202b38b40c19214c0470bd35a3a53b50462704262b227f2e52aa14109b0000040d809a0006c96e358114a64f6e66e7052347099000018, 0x1f0143046ed06e0683156390a40a50700490a60a80ad0aa0ae0b05170b100004f00503c0be0b000002b0052840ae00001b0aa0aa00075c0aa0aa00000400b0ad0ad0000530335240a80000570251d50a600004c04f2dd0a500001203a48b0a4, 0xc20000c00940933e90c000007903102b23c0c000008629d0bf00001204e4810be0000720534e10bc00005711e0bb00001203a4a50ba0000057fb0b900006b06c2130b700000405e00b1510b600003104f02b04c1710b30006c906f694090092, 0x1701807507500002c6c906f69406d09008e00d09200902e01f01430404209707e06563709909a07814a6e209f6f16f03550a10a20b10b30520b60b70630b90ba0490bb0a80bc0be0ae0bf0c202f6030990000c004d02f02f00004d0c015e, 0xb30ae0b10b86390bf0000041210b80000050ef0b100069400d09202c6c905270700902e6e209c6f16f03550a10b60a20b90490ae0656a06ad3470ae0003046370bc7ac0a86446383250ae0000380361990a800030464e6ed6217ac0b864d09f, 0x1801708708700069406d09008e00d09202c6c900902e01f01432f09907509f0b30520bf09a6e314a6e76e63470966a007e4bd0c35c54bc05b05b0000c005b05b0000c22650c300008504b3dc0c200001701809609600009906d02c6c9304694, 0x6cd6cc0b96390650870b10960970fb07509a0996ea6e24120c433f0c50c70c868d05f05b0000c005f05f00007607c4c50c80000930945d00c700000405e00b0c50c50007ec34a0c76d80c50000c225d0c400007c0764c109900000531d096000, 0x31b6230656be63234e0cb0000014966e20400960c479e1ea0c70000a965a34a0c40000057060a900000133d07d6e36a880309900000a07d07d00000a05105100000b0a906d00001d6fa05f00030469400901401f02c02e06d08e09005b76a700, 0x5d30930000043390cd00030480307168e0cb00001d00600600000412009900000b03503500030404506004006968e6e280306900000a06906900000130469400d0093260516d80990c70cb8030780780006d80c78030b16e86e904034a6f2644, 0x2c80d700003e03c1030d600002b0312910d500005b0013046940090780a779e0600a90b10450cf3264120d10000041970cf00001d0a70a700000106d05f3040090788080450420600690350990066d80cb4963476580650cd093078000094093, 0x5701801b0ac0ac00008504b6190e300000502b0792290e20000361880e100008203615c0e000004d06111f0de0000360381900dc0000530335140db0000530724d40da00000900603506d05f0650cd0930d900000b0121e50d800004c04f, 0x6580426723530746d849613807400005b00105f30469400d0d16ed76b63562f5966250d50d60d70400a50700b580869a03904203f0d80d90da0db0dc0de0e00e10e20e309d53b02f09d0000ac09d09d00073609d3d57563d67057f51c24ec09d, 0x57f307400000d00969430405b00109d0746ed0b10960454963260510ac79e0cf0a90c44126d805b00030432f0a76746d83340c40ac0003040600d06257e333463467433b0746f232b35133a6530740000013046940090993260d9808623, 0x1203a4930e200004c04304300006104c0250574b90e000009d0ac07476b08402c0a50706c90db0dc00002b04f03104c3830db00005b07476a62f02c76b0d50d70d10da00009d0ac0a50705ef0d100003100502b2860ac00004c00504f2ba09d, 0x5ef0270e50e20e608f0e80e90815550820de0ea0810000c004d0314c00ea0000822fb08200003a08159708100004d14d0e90000c004d1520e800001204e4720e600004d0311430e500008a01903108601702702700006806e0e00430e2043000, 0x61e0826d83530b90da7003340bf6ad34105b0000053990da0006c90137000fb0b909a41208200000a01301300000461808100005b0da0dc0810d50d74b50d105b00005b07406806e6ed09d0ac00d0090dc05d0d50d702c62533463433b0d1043, 0x361a508200000902e05b00d80868269a01003903f08b3450506e380305000004c04f2b208100005b6d27b46b27cc02c3f371708077908000000d00905b6b36b200c7b102c02e6c97177790920803f37a87a065708175b14a6950657b07af64e, 0x6c908032f62105b6d27b471777912700100d0920b83657f06d76d60ae6a00820bf09a07e0650dc6e36e66e70de0e509504e0dc00001204e48304e00001808a09509500004d1930e500004d1860de0000720534df0dc00008303e10d0bf000038, 0xdc3657f06d76d66390756a00820bf0b10960e607e0650ae0e96377a909a33c3250ea6e66e70e80eb0950ec0ed0a60ae00001203a4a80ed00008504b60b0ec00006b06c2180eb00003000a4cf0ea00007607c4be0e900003e03c0f30e6000049, 0xc76d60cf0000ae02c08062f07807800007807407800008005b6d27b400d00971700177902e0ae76a7006cc6390650b10960450fb09209a7f06d66e26ea6a01ea0c40ae00000101f01405b6d27b47177790806c912700d32f621081050090092, 0x3e86f20e20020340200a108f03d6e90d00dc01500003c03e1110dc00003005e5090d000005720e03d00001200500b03d03002002000000a0340340000170180910910000780ae02c08005b6d27b400d00907469466a0d032f0b10450cf326051, 0x63433b1b566a7e30800090206e333d6e86e90dc0e934a6d60996f20a10a20ec0dc00003000a4e40ec0000360381ab0e900000d0cf00962105b6d27b40ae02c6ed62507833463433b0151b566a7e306806e64f64e08031b0427f034f099091051, 0x1505b6d27b400d76b79e0600781bb0450f705105100000458907800005b6d27b40090ae02c0780cf64e64f6ed6217e362533463433b0150dc49630532033d6de6e20cd0996586d632934a6920150000cf62105b6d27b40ae02c6ed625078334, 0x940725420ef0000860790c201d01902b0f40ed00003305351e0dc00003603e03808309809800003e08303c1160cf0000936356343340930000cf6de09332033f17709300032a3296920cf00005b0096946823260ae00003c03e10e07800002c, 0x400356ed00600001d07a03500002c08005b6d27b46d60060350060000c76e26ed04003500005b6d76d60820157e50787f00420800d549606d05f02c6d27b40090350060d96230ae0746ed6250930cf7e90980dc0e10270ed0ef467087006000, 0x8081840b505f00005102c01505b6d27b400633d6e617e34105f7f06d76d662c30562406d00600006d33c06d00003c01201b03005e0ee06d00005100633d6e634100d34905f05f00002500b02b1ac05f00002c01508005b6d27b40090060996e2]
private def sub_c_0_11 : List Nat := [0x907a6d70991ea0870740a30cb03b07a00000a03b03b00008005b6d27b400d6ed80c08700004205f00605102c01508005b6d27b434b06d27d6e96ed36c02065e66a8081840b507a00000605102c01508005b6d27b433d0716e30026ed02066a, 0x602c01505b6d27b404205f07a0a962527d6ed04200004205f05101508005b6d27b400d00907a6d60991ea03b6ed36c63565333474107a00000909900605101508005b6d27b400d07427d0cb00f03b03b00004205f00605108005b6d27b400d, 0xd302c00007405b6d27b400671777900101500d14a27d68e6d709202000001508005b6d27b40090510060427f009902007103b03500600000905b0427f009900605102c0150806d27b400d6ed62580c04034b63532f66a0206e36e933d020000, 0x660000570251d206500005711a05f00007607f4a205600000a05605100002007405b6d27b40067177790010fb21b09a06604200002b03127f03b00007400900600102e6c901508005b0206e26ea03502c6f16e109c3546cc6ad065020000005, 0x4205009a09008e0926e60296e77f06d76d63650eb0953410510780820756377a930564b35164c0960e60c40560c80ea06d05f0650660c30e804b5380710a601500004d07107100075c07107100012415a56b07100004b08561604b00006b1ed, 0x2e36509f0420000040fe02000005b6d27b401564e00676a6c964f58171777900100d09a34501601600005b6d27b400671777900100d07402001514a6e309a34568201500002003b07400900600102e01f01405b6d27b47177796c901508000d, 0x900d05b6d27b40066c971700176477902e7a17a37a53f301564e64f76a01670732002075b77b04209280869a01003903f08900600000605b6d27b47177790017647a17a37a53f36c901564e64f76a01670732002075b77b0806ed05d009, 0x3e03c11504b00000532c0420006eb6490160200000053270160006d27b46ed6510150996491a664862102c01500000666a6516946d27b464f64e6d163605c7ac09269a01003903f6c700d6d058108b34501500006200900d00003e083105009, 0x150200990166f06f10a204b6c406806e6ed64f64e6d105c1277e90500560a980c6d058104934505b6dd70705533e32005d6ad06207e0a40620000571ff06200003005e50805d00003000a4e205b00002500405700b7d40560000050b4050000, 0x9963609d0ac64f64e6d10166c46f10420626b200c02100e09231b06f06d58133e03407a6ea16d02269d0d80c466b33100e00001205302202200008c0715f307a00004f03e03c0d207100004c04f2d106d00006b06c0170210210000066d27b4, 0x4d03114908900004f04c2e108700003102b2a60850000066f26c86e20626ce6cf0563436e10800000066e26f26c818970733e6346e90a10a20340e90ec06200003e0831100340000066c86c45813456dd6e21840210000066d27b4015020, 0x9f0930a302d0ae00e00007607c4bb0ae00003102d02d0007bd02d02d00001d2470a300007107c5be09f00001b0250c90980000830c20b208900008906109309804a04a00004c04a04a00003a01249509800008c0715fd09300004d06112c061, 0xe07466a65169408103b6d16c832f06f06d0153456e38036e66a834909267f80802100008c0710c60150000066d27b46d164e64f6ed06e06801502009963600e6c86f20240210803456e330558124e0850876cf0a800905634304a05b089098, 0x2b227f3a43ca3ef09b6eb6f16f032c33a1b06547f40df5b702d2b82d95ac02d00001b03001801200502b02538b40c19214c0470bd35a3a53b50462704262d12970413a43d036a23c3e91e32093e509e14156828415e1235705dc1d202d000006, 0x460343427a96c709102c04b0ba08f03d0d002c00006b06c20304600000602100e07466a6516946d109c32f6f102c04269a09208e0906b602d04100000a02d02d00003001802b0120050257f369438b40c19214c0470bd35a3a53b5046270426, 0x416d002109201000d6c70210000066d163600e0416d006a0210746516d27b40400b10966ea02c0e433665a6f16f00340e904b0a20ec0210000066d163600e0416d006a0216d27b40746510400b16ea09606900100779e6b56b66a865a07e330, 0x7f03a01204804700007607c4c20410000047ec02c00009902069402a6ee0ce6520cd02a00069430409264869a6ed0960210006eb0740160200377770200006d16d27b400e0746940210991f700709204501064800e00000600e0746946d1, 0x571fd0790000720534d707500008310906900003c0050f606600000650e0bc04a06606904a00007209453c06900003817c06600002b0c20790860af04a00003102b2aa04800004503b0e60960750410470ed0480664e70410000830c20ab048, 0x32564704109703a02100000633133c07e03b01f0140206941f76eb0d409c6d00a80090480ba0a60bb0795aa0be03a06502f04a59d03a0000c005804a00003a0124aa03a0006eb0480206941f73360d666204a06606907544505f0794fc048000, 0x210070210000990203046946eb00e01401f02137c01034d09208e0907ed7f46d46d52ef0da0b90913500b70e664632504164709703a02100001f0140990203046946eb00e0216486ed0e604508e09002a34d02c6d46d50da0b90913500b7646, 0x6940166c410102207e6f06f104806806e01423b35162104333b0e304a0a604800007f07648a04a00000b0df04800003102b49104100064102c03a00002100e4b53040640a50700500ac09d6f102a04202a00007108c5f502a0000991f7020304, 0x63600e62134d0670cc6f130512e6ae01034502802800000500403603c08303e05303816002800000602163600e02803a09269404109d0166c46f16f00480a905862e0840560a50706d00db0160000051cb05800000602163602864e00e03a092, 0x3c05e00a01a03e3b403c00003803607205308d03a0000066d06ce09c02a0004b53f13040a50706b40ac09d0db02800002a0166ed01600002a0210166b204001600000601600c00e03a0280f10d50d76d062f5960d100d01600000664f64e021, 0x203040076940210083870b10456da6e209a0080001f70203040076eb02a00800d0100456340080006eb02a00e34d1f70203040076940210922ef00802c0b10e609a0b96ea3440480080000060203040a800934203a6e164704b03c048000030, 0x19f02c0000060210166c800e0280246ed64f64e6f20086366947ac0d458106209a3455a501c00c69969a03962b18102232f0ca02c03f4ba0736ae0220000570040dd02c00000e6eb1f70206943040070080376ed34d6482ef0100920080001f7, 0x252cc05f00001d6f805d00000b2160580000047f105700000b01d0c10560000252bf04d00000609d02100e04d02c03755803700001a00a56804d00000609d02100e05b06102c03705d5580480480000570251d804800004d17b03700004d, 0xa07b02200000602163600e0166c80286ed02401401f0220377ed6210430560800d734500c05909201600000600e0700a50210166c802802401f0140086360ac09d0db6c96ce6cf6c40a800904809803704d0560575a504405805d05f5af037, 0x380861440240000060160743046940216365a509a04401c00000601607469402109200c04569969a01003903280802203f32f04908b02434502801c0de6e307e8030e56ae6e604e09500c00000a07702800000a03803603008303e4a6024000, 0x9002333632f6c402300000600c01602179e6b665a02d13c0230000066b206062502301e00001607469401f00c2ef7f46d46d50b104500f0910b708e09001c6ea3476ad07e0ba0a60bb0ad0be06502f02404757101700c00001701901e017000, 0xb90913470a80093426e104b33b03c05b6ad6f016c07e02c0be02800000600c6d001602163606a1b92ef01c04502300000601607430402163600c6b21b901e0b102334506a6a86ce32f00c00000600c6b20160746940210b10960456e26ea08e, 0xe433665a6f16f00340e904b0a20ec0080000060281b90230160b16ea09600c6d00216c800879e6b56b66a865a07e0463303420346be6c709104b0ba08f03d0d00080000060230160b16ea04500c6d00216c807469400800e0927f46d46d50da, 0x7430469408103b02100c23b6c801301e6cf6750b80926e201c00d00008c0715ea00c00000601607469402100c6d00082ef02309201000d6c700800000600802100c6c80160743046b204002300000602302100c6c80160b10966ea0286b2008, 0x666f01000000800663000e00000815400d00000e01600800d0b101001c6b21b90a73456a800800001001600d04507469409201c01c00000601600d0b100e0210084114126e20b934d6c46f10b304b6d000903c01000000600e0080700a5016, 0x160216f20230a732f6bd01600000d01000e00600801e0960b107479e6b56b665a01c3370b36de25534002300001000800e00600d6b205c0740356b601c05a09c02100000a02601c00000600800d6b205c6c86d007d3446b6255067016000008, 0x66d86c16b206f32f79e6b50a907e0bf08250d0230270de0be02600000a0304e002300000d01000e0066b205c0b96cf6c735332f3517a98046b66c633002100000d0060086b205c0160b96cf6c73526c86f205235101600000d0060086b205c, 0x801000e0010071b901648969400207400b2ce0cd02800200000a01202539b02800000b05400b00000800600e01000d6b205c07403b0166c16d801e0e60210490265856c480e7a963235334e0286f20160006b233665579e70602800000d008, 0x100700201648905c03b0286c16d801e0210b10960e60496ea0260c401179e00100000600d0086b20010071b901648905c0021396e26ea04003509679e6b60c40676d60280000060086b26941bb07479e74c1750d50d721f0d101600000600d, 0x7070150c40c50426e101400001000100200e07469408109a6e30118030a60296e66e765a0950960140160a301100007107c5b301600007c0764c601400007606c07f06b01808a0e701100000101400700000101f00200000600800d0106b21b9, 0x1507e0167a93530b70630ba0a60bb5aa0be06502f0240475710170180000080060010106c107469458533109c0b96c76f00b601600001000e8046ad34701500000800e00600d0010106d86c107469408103b0a93537a980458507e06f06d011, 0x746940180160b86cf02201600000800e0010070020100182ef6d807469409008e6e26ea01507e0167a90b70630ba0a60bb5aa0be0b006502f0245715c501701b44301600001b7f501b00000800e0010070020106d807469409008e0b16e26ea, 0x146c80f00130160140000066cf6ce0090a103c01600034d33b6f10140000080066c16d801401600f3346c733b3516f200f00000800100e0100066d807469401609a6e38036e66e73470157a933f3316c60b96c73510160000080010100066c1, 0xa90166f101703501801400000577001800000d00100200701000800e0060140a90166c700f07469409008e6c80b86e209a0116e66e707e8040977f00510a701366201c01700000600800f3526c86f201635105201600000600f0740e4651411, 0x1100000800600e0105850d401c7a905135365301800000d00100200701000800e00601400f07469409008e0a90166c70176c80b86e209a0116e66e707e09701505105265301c0110000060080166f16c700f23b02a25534401700000d00f014, 0x6d000903c00c00000800600100e01001400f07469408103b6c80116c06d70490b80a50700136e200c6ce58501c09a0e60a87a96ae6e603a34761f00c0000010100060086c801101400f0746940166c70b86e209a6e66e70180b3052255015331, 0x7c0764b201100000435700400000d00e01000800c64e31b00905023b36500900000e01000d00800600c6ed7e900b0a96d733141134d7a96f10d804b6bf00903c00900006c06b0127da00f00000600800f00c0176c06d741134d6c46f10b304b, 0xd80827a902333105504a0120a60bb01352f01200006c0c21c401300003005e50601200001000d00100800600200e07800b07e06806e6ed64f2556d66bd08200406f0493310230110550120134e60110000c20830a001300001d019225012000, 0x64e0780110a50126cf00458106265309a69404109d01300400008c07104c04f03102b35801300001000d00e00800600700100b07e06e6ed06800f0490126bf0a802302f0e30a60a404a33401200000d00e01000800600100200b07e06806e6ed, 0x1a00a56600900000572c00500000e01000100d00200700800600c00b07e06e6ed06800f0096c80040a96266c06d77e33310490a50a47a90a60d80aa0e36bf02f0a802300400000800d00e0010100060096f26c800c00b06e6ed06800f64f, 0x69404109d0090e000a0e25af0270a600f04a03f33107a00400003305351b00f0000252d600a00000e01000d00600800100200c64f64e0046c121f5855816d86ed62132f00509a77971769409d04106d7e308200b07e0090db1850270ed465009, 0x301008e00a00000100d00300300000500100401000d00e08800900000102000500000400102e00100000d00e00800601000200700100c64e64f6ed06e06800b31b07e0047ed6c121f6216d83155857e332f58106f06d0050bf09a05805d, 0x40010080066c100100000200100300509c0010000090060050d400500000100811c00100000200300434d0040000090080053650040000016eb0030000020016ee0020000020040cd00200000900a003007002097002000003010090003]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10 ++ sub_c_0_11
private def subTree_s : CTree := (.leaf 12 12 4095 63 4450 101 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 746529 183072 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 746529 183072 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 746529 183072 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
