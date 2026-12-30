import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1

/-! Proof of H4.R1.H3.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2: no induced 5-cycle in B6. -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

open private Pt Blk Spc Compat6 Compat6.mk Compat6.hpairs Compat6.hmatch Compat6.havoid Compat6.hunique
  U6 E6 degN dE tCols nCols usedCols freeCols
  B6 over6 B6_2 E_B6 score6 dE_eq card_freeCols card_Enbrs card_Nnbrs sum_dT_eq_three_card
  deg_le_five pair_other pair_mem_P_iff
  min_M1 min_M2 min_M4 min_M3_B6
  mem_tCols_iff mem_nCols_iff from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1

namespace E19NoC5

/- Pure-Bool M6 bitset checker for all 240 canonical F-assignments on C5 -/

private structure M6 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  deriving DecidableEq

private def M6.zero : M6 := ⟨false, false, false, false, false, false⟩
private def M6.get (m : M6) : Fin 6 → Bool
  | 0 => m.b0 | 1 => m.b1 | 2 => m.b2 | 3 => m.b3 | 4 => m.b4 | 5 => m.b5
private def M6.set (m : M6) (i : Fin 6) : M6 :=
  match i with
  | 0 => { m with b0 := true } | 1 => { m with b1 := true } | 2 => { m with b2 := true }
  | 3 => { m with b3 := true } | 4 => { m with b4 := true } | 5 => { m with b5 := true }
private def M6.or (a b : M6) : M6 :=
  ⟨a.b0 || b.b0, a.b1 || b.b1, a.b2 || b.b2, a.b3 || b.b3, a.b4 || b.b4, a.b5 || b.b5⟩
private def M6.disj (a b : M6) : Bool :=
  !(a.b0 && b.b0) && !(a.b1 && b.b1) && !(a.b2 && b.b2) &&
  !(a.b3 && b.b3) && !(a.b4 && b.b4) && !(a.b5 && b.b5)
private def b2n (b : Bool) : Nat := if b then 1 else 0
private def M6.pop (m : M6) : Nat :=
  b2n m.b0 + b2n m.b1 + b2n m.b2 + b2n m.b3 + b2n m.b4 + b2n m.b5
private def M6.popDiff (a b : M6) : Nat :=
  b2n (a.b0 && !b.b0) + b2n (a.b1 && !b.b1) + b2n (a.b2 && !b.b2) +
  b2n (a.b3 && !b.b3) + b2n (a.b4 && !b.b4) + b2n (a.b5 && !b.b5)
private def M6.compl (m : M6) : M6 := ⟨!m.b0, !m.b1, !m.b2, !m.b3, !m.b4, !m.b5⟩

private def allM6_23 : List M6 :=
  ([false, true]).flatMap fun b0 =>
  ([false, true]).flatMap fun b1 =>
  ([false, true]).flatMap fun b2 =>
  ([false, true]).flatMap fun b3 =>
  ([false, true]).flatMap fun b4 =>
  ([false, true]).filterMap fun b5 =>
    let m : M6 := ⟨b0, b1, b2, b3, b4, b5⟩
    let p := m.pop
    if p == 2 || p == 3 then some m else none

private abbrev F5 := M6 × M6 × M6 × M6 × M6
private def F5.get (fs : F5) : Fin 5 → M6
  | 0 => fs.1 | 1 => fs.2.1 | 2 => fs.2.2.1 | 3 => fs.2.2.2.1 | 4 => fs.2.2.2.2
private def prev5 : Fin 5 → Fin 5 | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3
private def next5 : Fin 5 → Fin 5 | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0
private def fin5To6 : Fin 5 → Fin 6 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4

private def validIn5 (fs : F5) (a b : Fin 5) (i : Fin 6) : Bool :=
  let fa := fs.get a; let fb := fs.get b
  if fa.get i || fb.get i then false
  else
    let am := prev5 a; let ap := next5 a; let bm := prev5 b; let bp := next5 b
    let ham := (fs.get am).get i; let hap := (fs.get ap).get i
    let hbm := (fs.get bm).get i; let hbp := (fs.get bp).get i
    if (ham || hap || hbm || hbp) && !(fa.disj fb) then false
    else if (ham && hbm && am != bm) || (ham && hbp && am != bp) ||
            (hap && hbm && ap != bm) || (hap && hbp && ap != bp) then false
    else true

private def get5 {α : Type} (xs : α × α × α × α × α) : Fin 5 → α
  | 0 => xs.1 | 1 => xs.2.1 | 2 => xs.2.2.1 | 3 => xs.2.2.2.1 | 4 => xs.2.2.2.2
private def upd5 {α : Type} (xs : α × α × α × α × α) (v : Fin 5) (f : α → α) :
    α × α × α × α × α :=
  match v with
  | 0 => (f xs.1, xs.2.1, xs.2.2.1, xs.2.2.2.1, xs.2.2.2.2)
  | 1 => (xs.1, f xs.2.1, xs.2.2.1, xs.2.2.2.1, xs.2.2.2.2)
  | 2 => (xs.1, xs.2.1, f xs.2.2.1, xs.2.2.2.1, xs.2.2.2.2)
  | 3 => (xs.1, xs.2.1, xs.2.2.1, f xs.2.2.2.1, xs.2.2.2.2)
  | 4 => (xs.1, xs.2.1, xs.2.2.1, xs.2.2.2.1, f xs.2.2.2.2)
private def get6 {α : Type} (xs : α × α × α × α × α × α) : Fin 6 → α
  | 0 => xs.1 | 1 => xs.2.1 | 2 => xs.2.2.1 | 3 => xs.2.2.2.1 | 4 => xs.2.2.2.2.1 | 5 => xs.2.2.2.2.2
private def upd6 {α : Type} (xs : α × α × α × α × α × α) (i : Fin 6) (f : α → α) :
    α × α × α × α × α × α :=
  match i with
  | 0 => (f xs.1, xs.2.1, xs.2.2.1, xs.2.2.2.1, xs.2.2.2.2.1, xs.2.2.2.2.2)
  | 1 => (xs.1, f xs.2.1, xs.2.2.1, xs.2.2.2.1, xs.2.2.2.2.1, xs.2.2.2.2.2)
  | 2 => (xs.1, xs.2.1, f xs.2.2.1, xs.2.2.2.1, xs.2.2.2.2.1, xs.2.2.2.2.2)
  | 3 => (xs.1, xs.2.1, xs.2.2.1, f xs.2.2.2.1, xs.2.2.2.2.1, xs.2.2.2.2.2)
  | 4 => (xs.1, xs.2.1, xs.2.2.1, xs.2.2.2.1, f xs.2.2.2.2.1, xs.2.2.2.2.2)
  | 5 => (xs.1, xs.2.1, xs.2.2.1, xs.2.2.2.1, xs.2.2.2.2.1, f xs.2.2.2.2.2)

private def allCols : List (Fin 6) := [0, 1, 2, 3, 4, 5]
private def degN5 (fs : F5) (v : Fin 5) : Nat := 7 - 2 * (fs.get v).pop
private def untrig5 (fs : F5) (v : Fin 5) : M6 :=
  ((fs.get v).or ((fs.get (prev5 v)).or (fs.get (next5 v)))).compl

private def uCR5 (fs : F5) (deg : Nat × Nat × Nat × Nat × Nat) (ua : F5) : Nat :=
  let t (v : Fin 5) := Nat.min (degN5 fs v - get5 deg v) ((untrig5 fs v).popDiff (get5 ua v))
  t 0 + t 1 + t 2 + t 3 + t 4

private def maxInRec5 (fs : F5) : List (Fin 5 × Fin 5) → Nat →
    (M6 × M6 × M6 × M6 × M6 × M6) → F5 → (Nat × Nat × Nat × Nat × Nat) → Nat
  | [], cnt, _, ua, deg => 8 * cnt + 3 * uCR5 fs deg ua
  | (a, b) :: rest, cnt, uc, ua, deg =>
    let base := maxInRec5 fs rest cnt uc ua deg
    if get5 deg a < degN5 fs a && get5 deg b < degN5 fs b then
      let af := fin5To6 a; let bf := fin5To6 b
      allCols.foldl (fun acc i =>
        if validIn5 fs a b i && !(get6 uc i).get af && !(get6 uc i).get bf then
          Nat.max acc (maxInRec5 fs rest (cnt + 1)
            (upd6 uc i fun m => (m.set af).set bf)
            (upd5 (upd5 ua a fun m => m.set i) b fun m => m.set i)
            (upd5 (upd5 deg a (· + 1)) b (· + 1)))
        else acc) base
    else base

private def nonedges5 : List (Fin 5 × Fin 5) := [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)]

private def maxIn5 (fs : F5) : Nat :=
  maxInRec5 fs nonedges5 0
    (M6.zero, M6.zero, M6.zero, M6.zero, M6.zero, M6.zero)
    (M6.zero, M6.zero, M6.zero, M6.zero, M6.zero) (0, 0, 0, 0, 0)

private def hasSmall4 (fs : F5) : Bool :=
  let u0123 := (fs.1.or fs.2.1).or (fs.2.2.1.or fs.2.2.2.1)
  let u0124 := (fs.1.or fs.2.1).or (fs.2.2.1.or fs.2.2.2.2)
  let u0134 := (fs.1.or fs.2.1).or (fs.2.2.2.1.or fs.2.2.2.2)
  let u0234 := (fs.1.or fs.2.2.1).or (fs.2.2.2.1.or fs.2.2.2.2)
  let u1234 := (fs.2.1.or fs.2.2.1).or (fs.2.2.2.1.or fs.2.2.2.2)
  let uAll := u0123.or fs.2.2.2.2
  Nat.ble uAll.pop 5 || Nat.ble u0123.pop 4 || Nat.ble u0124.pop 4 ||
  Nat.ble u0134.pop 4 || Nat.ble u0234.pop 4 || Nat.ble u1234.pop 4

private def checkOne5 (fs : F5) : Bool :=
  let sumDT := (fs.1.pop - 1) + (fs.2.1.pop - 1) + (fs.2.2.1.pop - 1) +
    (fs.2.2.2.1.pop - 1) + (fs.2.2.2.2.pop - 1)
  let sumDegN := degN5 fs 0 + degN5 fs 1 + degN5 fs 2 + degN5 fs 3 + degN5 fs 4
  let lhs := 60 + 3 * (24 - sumDT) + 4 * sumDegN
  let mq := if hasSmall4 fs then 22 else 21
  let rhs := 7 * mq + maxIn5 fs
  Nat.blt rhs lhs

private def m01 : M6 := ⟨true, true, false, false, false, false⟩
private def m012 : M6 := ⟨true, true, true, false, false, false⟩
private def m23 : M6 := ⟨false, false, true, true, false, false⟩
private def m234 : M6 := ⟨false, false, true, true, true, false⟩
private def m34 : M6 := ⟨false, false, false, true, true, false⟩
private def m345 : M6 := ⟨false, false, false, true, true, true⟩

private def allF5_p (f0 f1 : M6) : List F5 :=
  (allM6_23.filter fun f2 => f2.disj f1).flatMap fun f2 =>
    (allM6_23.filter fun f3 => f3.disj f2).flatMap fun f3 =>
      (allM6_23.filter fun f4 => f4.disj f3 && f4.disj f0).map fun f4 => (f0, f1, f2, f3, f4)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem check_t0 : (allF5_p m01 m23).all checkOne5 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem check_t1 : (allF5_p m01 m234).all checkOne5 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem check_t2 : (allF5_p m012 m34).all checkOne5 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem check_t3 : (allF5_p m012 m345).all checkOne5 = true := by decide

/- Bridge lemmas for M6 -/

private noncomputable def m6Of (S : Finset (Fin 6)) : M6 :=
  ⟨decide ((0 : Fin 6) ∈ S), decide ((1 : Fin 6) ∈ S), decide ((2 : Fin 6) ∈ S),
   decide ((3 : Fin 6) ∈ S), decide ((4 : Fin 6) ∈ S), decide ((5 : Fin 6) ∈ S)⟩

private lemma m6Of_get (S : Finset (Fin 6)) (i : Fin 6) : (m6Of S).get i = decide (i ∈ S) := by
  fin_cases i <;> rfl

private lemma m6Of_get_true (S : Finset (Fin 6)) (i : Fin 6) : (m6Of S).get i = true ↔ i ∈ S := by
  rw [m6Of_get, decide_eq_true_eq]

private lemma m6Of_pop (S : Finset (Fin 6)) : (m6Of S).pop = S.card := by
  have hcard : S.card = ∑ i : Fin 6, if i ∈ S then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  rw [hcard, Fin.sum_univ_six]; unfold M6.pop m6Of b2n
  simp only [decide_eq_true_eq]

private lemma m6Of_or (A B : Finset (Fin 6)) : (m6Of A).or (m6Of B) = m6Of (A ∪ B) := by
  unfold M6.or m6Of
  congr 1 <;> simp

private lemma m6Of_disj (A B : Finset (Fin 6)) : (m6Of A).disj (m6Of B) = true ↔ Disjoint A B := by
  unfold M6.disj m6Of
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, disjoint_left]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ i hiA hiB
    fin_cases i
    · exact h0.elim (fun h => h hiA) (fun h => h hiB)
    · exact h1.elim (fun h => h hiA) (fun h => h hiB)
    · exact h2.elim (fun h => h hiA) (fun h => h hiB)
    · exact h3.elim (fun h => h hiA) (fun h => h hiB)
    · exact h4.elim (fun h => h hiA) (fun h => h hiB)
    · exact h5.elim (fun h => h hiA) (fun h => h hiB)
  · intro h
    have hk : ∀ i : Fin 6, i ∉ A ∨ i ∉ B := fun i => by
      by_cases ha : i ∈ A
      · exact Or.inr (h ha)
      · exact Or.inl ha
    exact ⟨⟨⟨⟨⟨hk 0, hk 1⟩, hk 2⟩, hk 3⟩, hk 4⟩, hk 5⟩

private lemma m6_set_get (m : M6) (i j : Fin 6) :
    (m.set i).get j = (m.get j || decide (j = i)) := by
  fin_cases i <;> fin_cases j <;> simp [M6.set, M6.get]

private lemma m6_popDiff_ge {a b : M6} {S : Finset (Fin 6)}
    (ha : ∀ i : Fin 6, i ∈ S → a.get i = true)
    (hb : ∀ i : Fin 6, i ∈ S → b.get i = false) :
    S.card ≤ a.popDiff b := by
  have hcard : S.card = ∑ i : Fin 6, if i ∈ S then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  rw [hcard, Fin.sum_univ_six]; unfold M6.popDiff
  have hle : ∀ i : Fin 6, (if i ∈ S then 1 else 0) ≤ b2n (a.get i && !b.get i) := fun i => by
    by_cases hi : i ∈ S
    · rw [if_pos hi, ha i hi, hb i hi]; decide
    · rw [if_neg hi]; exact Nat.zero_le _
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
  have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
  simp only [M6.get] at h0 h1 h2 h3 h4 h5
  omega

private lemma m6Of_mem_allM6_23 (S : Finset (Fin 6)) (h : S.card = 2 ∨ S.card = 3) :
    m6Of S ∈ allM6_23 := by
  have hpop : (m6Of S).pop = 2 ∨ (m6Of S).pop = 3 := by rwa [m6Of_pop]
  cases hm : m6Of S with
  | mk b0 b1 b2 b3 b4 b5 =>
    rw [hm] at hpop
    unfold allM6_23
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨b0, by cases b0 <;> simp, b1, by cases b1 <;> simp, b2, by cases b2 <;> simp,
      b3, by cases b3 <;> simp, b4, by cases b4 <;> simp, b5, by cases b5 <;> simp, ?_⟩
    rcases hpop with h2 | h3
    · simp [h2]
    · simp [h3]

private lemma foldl_max_cond_ge_init {α : Type*} (l : List α) (p : α → Bool) (g : α → Nat) (init : Nat) :
    init ≤ l.foldl (fun acc x => if p x then Nat.max acc (g x) else acc) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact le_trans (Nat.le_max_left _ _) (ih _)
    · exact ih _

private lemma foldl_max_cond_ge_mem {α : Type*} (l : List α) (p : α → Bool) (g : α → Nat) (init : Nat)
    {x : α} (hx : x ∈ l) (hp : p x = true) :
    g x ≤ l.foldl (fun acc y => if p y then Nat.max acc (g y) else acc) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · rw [if_pos hp]; exact le_trans (Nat.le_max_right _ _) (foldl_max_cond_ge_init t p g _)
    · exact ih _ ht

/- Color permutation to normalize F(f 0) and F(f 1) -/

private lemma exists_color_perm (A B : Finset (Fin 6)) (hAB : Disjoint A B) :
    ∃ σ : Equiv.Perm (Fin 6),
      (∀ i : Fin 6, i ∈ A ↔ (σ i).val < A.card) ∧
      (∀ i : Fin 6, i ∈ B ↔ A.card ≤ (σ i).val ∧ (σ i).val < A.card + B.card) := by
  let C : Finset (Fin 6) := univ \ (A ∪ B)
  have hABC_card : A.card + B.card + C.card = 6 := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
    rw [card_univ, Fintype.card_fin, card_union_of_disjoint hAB] at h1
    change C.card + (A.card + B.card) = 6 at h1; omega
  have eA : ↑A ≃ Fin A.card := equivFin A
  have eB : ↑B ≃ Fin B.card := equivFin B
  have eC : ↑C ≃ Fin C.card := equivFin C
  let toFin : Fin 6 → Fin 6 := fun i =>
    if hA : i ∈ A then ⟨(eA ⟨i, hA⟩).val, by have := (eA ⟨i, hA⟩).isLt; omega⟩
    else if hB : i ∈ B then ⟨A.card + (eB ⟨i, hB⟩).val, by have := (eB ⟨i, hB⟩).isLt; omega⟩
    else ⟨A.card + B.card + (eC ⟨i, mem_sdiff.mpr ⟨mem_univ _, by simp [hA, hB]⟩⟩).val,
      by have := (eC ⟨i, mem_sdiff.mpr ⟨mem_univ _, by simp [hA, hB]⟩⟩).isLt; omega⟩
  have hinj : Function.Injective toFin := by
    intro i j hij
    have hval : (toFin i).val = (toFin j).val := congrArg Fin.val hij
    by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A
    · simp only [toFin, dif_pos hiA, dif_pos hjA] at hval
      exact congrArg Subtype.val (eA.injective (Fin.ext hval))
    · by_cases hjB : j ∈ B
      · simp only [toFin, dif_pos hiA, dif_neg hjA, dif_pos hjB] at hval
        have := (eA ⟨i, hiA⟩).isLt; omega
      · simp only [toFin, dif_pos hiA, dif_neg hjA, dif_neg hjB] at hval
        have := (eA ⟨i, hiA⟩).isLt; omega
    · by_cases hiB : i ∈ B
      · simp only [toFin, dif_neg hiA, dif_pos hiB, dif_pos hjA] at hval
        have := (eA ⟨j, hjA⟩).isLt; omega
      · simp only [toFin, dif_neg hiA, dif_neg hiB, dif_pos hjA] at hval
        have := (eA ⟨j, hjA⟩).isLt; omega
    · by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B
      · simp only [toFin, dif_neg hiA, dif_pos hiB, dif_neg hjA, dif_pos hjB] at hval
        have h1 : (eB ⟨i, hiB⟩).val = (eB ⟨j, hjB⟩).val := by omega
        exact congrArg Subtype.val (eB.injective (Fin.ext h1))
      · simp only [toFin, dif_neg hiA, dif_pos hiB, dif_neg hjA, dif_neg hjB] at hval
        have := (eB ⟨i, hiB⟩).isLt; omega
      · simp only [toFin, dif_neg hiA, dif_neg hiB, dif_neg hjA, dif_pos hjB] at hval
        have := (eB ⟨j, hjB⟩).isLt; omega
      · simp only [toFin, dif_neg hiA, dif_neg hiB, dif_neg hjA, dif_neg hjB] at hval
        have h1 : (eC ⟨i, mem_sdiff.mpr ⟨mem_univ _, by simp [hiA, hiB]⟩⟩).val =
            (eC ⟨j, mem_sdiff.mpr ⟨mem_univ _, by simp [hjA, hjB]⟩⟩).val := by omega
        exact congrArg Subtype.val (eC.injective (Fin.ext h1))
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective toFin (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, fun i => ?_, fun i => ?_⟩
  · change i ∈ A ↔ (toFin i).val < A.card
    by_cases hiA : i ∈ A
    · simp only [toFin, dif_pos hiA]; exact ⟨fun _ => (eA ⟨i, hiA⟩).isLt, fun _ => hiA⟩
    · by_cases hiB : i ∈ B
      · simp only [toFin, dif_neg hiA, dif_pos hiB]; exact ⟨fun h => absurd h hiA, fun h => by omega⟩
      · simp only [toFin, dif_neg hiA, dif_neg hiB]; exact ⟨fun h => absurd h hiA, fun h => by omega⟩
  · change i ∈ B ↔ A.card ≤ (toFin i).val ∧ (toFin i).val < A.card + B.card
    by_cases hiA : i ∈ A
    · simp only [toFin, dif_pos hiA]
      have := (eA ⟨i, hiA⟩).isLt
      exact ⟨fun h => absurd h (disjoint_left.mp hAB hiA), fun h => by omega⟩
    · by_cases hiB : i ∈ B
      · simp only [toFin, dif_neg hiA, dif_pos hiB]
        have := (eB ⟨i, hiB⟩).isLt; exact ⟨fun _ => by omega, fun _ => hiB⟩
      · simp only [toFin, dif_neg hiA, dif_neg hiB]
        exact ⟨fun h => absurd h hiB, fun h => by omega⟩

private lemma perm_Compat6 {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (σ : Equiv.Perm (Fin 6)) :
    Compat6 T (σ ∘ c) (fun i => N (σ.symm i)) :=
  Compat6.mk (fun i => Compat6.hpairs hN (σ.symm i))
   (fun i => Compat6.hmatch hN (σ.symm i))
   (fun A e he => by
     have h : e ∈ N (c A) := by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using he
     exact Compat6.havoid hN A e h)
   (fun i j hne => Compat6.hunique hN (σ.symm i) (σ.symm j) (fun h => hne (σ.symm.injective h)))

private lemma perm_U6 (N : Fin 6 → Spc) (σ : Equiv.Perm (Fin 6)) :
    U6 (fun i => N (σ.symm i)) = U6 N := by
  ext e; simp only [U6, mem_biUnion, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ.symm i, hi⟩, fun ⟨j, hj⟩ => ⟨σ j, by simpa using hj⟩⟩

private lemma perm_freeCols {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (σ : Equiv.Perm (Fin 6)) (v : Pt) :
    freeCols (σ ∘ c) (fun i => N (σ.symm i)) v = (freeCols c N v).image σ := by
  ext i
  simp only [freeCols, usedCols, mem_sdiff, mem_univ, true_and, mem_union, mem_tCols_iff, mem_nCols_iff,
    mem_image, Function.comp_apply]
  constructor
  · intro h
    refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
    rintro (⟨A, hvA, hAi⟩ | ⟨e, he, hve⟩)
    · exact h (Or.inl ⟨A, hvA, by rw [hAi, σ.apply_symm_apply]⟩)
    · exact h (Or.inr ⟨e, he, hve⟩)
  · rintro ⟨j, hj, rfl⟩ (⟨A, hvA, hAi⟩ | ⟨e, he, hve⟩)
    · exact hj (Or.inl ⟨A, hvA, σ.injective hAi⟩)
    · exact hj (Or.inr ⟨e, by simpa using he, hve⟩)

/- 5-line odd-cycle lemma: union of 5 cyclically disjoint sets of size ≥ 2 has size ≥ 5 -/

private lemma next5_ne (s : Fin 5) : next5 s ≠ s := by fin_cases s <;> decide
private lemma next5_next5_ne (s : Fin 5) : next5 (next5 s) ≠ s := by fin_cases s <;> decide
private lemma mem_NE5_iff : ∀ a b : Fin 5,
    (a < b ∧ ¬ ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val)) ↔
    (a, b) ∈ ({(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)} : Finset (Fin 5 × Fin 5)) := by decide

private lemma odd_cycle_union_ge5 (F : Fin 5 → Finset (Fin 6))
    (h2 : ∀ v : Fin 5, 2 ≤ (F v).card)
    (hd : ∀ v : Fin 5, Disjoint (F v) (F (next5 v))) :
    5 ≤ (univ.biUnion F).card := by
  by_contra! hle4
  let U := univ.biUnion F
  change U.card < 5 at hle4
  have hsub : ∀ v : Fin 5, F v ⊆ U := fun v => subset_biUnion_of_mem F (mem_univ v)
  have h01_sub : F 0 ∪ F 1 ⊆ U := union_subset (hsub 0) (hsub 1)
  have h01_card : (F 0 ∪ F 1).card = (F 0).card + (F 1).card := card_union_of_disjoint (hd 0)
  have h01_le := card_le_card h01_sub
  have hc0 := h2 0; have hc1 := h2 1
  have h01_eq : F 0 ∪ F 1 = U := eq_of_subset_of_card_le h01_sub (by omega)
  have hU4 : U.card = 4 := by omega
  have hstep : ∀ (a b : Fin 5), F a ⊆ F 0 ∨ F a ⊆ F 1 → Disjoint (F a) (F b) →
      (F a ⊆ F 0 → F b ⊆ F 1) ∧ (F a ⊆ F 1 → F b ⊆ F 0) := fun a b _ hab => by
    have hca : (F a).card = 2 := by
      have ha2 := h2 a
      have ha_sub : F a ⊆ F 0 ∨ F a ⊆ F 1 := by assumption
      rcases ha_sub with h | h <;> have := card_le_card h <;> omega
    constructor
    · intro ha0
      have ha_eq : F a = F 0 := eq_of_subset_of_card_le ha0 (by omega)
      intro x hxb
      have hxU : x ∈ F 0 ∪ F 1 := h01_eq.symm ▸ hsub b hxb
      exact (mem_union.mp hxU).resolve_left (fun hx0 => disjoint_left.mp hab (ha_eq.symm ▸ hx0) hxb)
    · intro ha1
      have ha_eq : F a = F 1 := eq_of_subset_of_card_le ha1 (by omega)
      intro x hxb
      have hxU : x ∈ F 0 ∪ F 1 := h01_eq.symm ▸ hsub b hxb
      exact (mem_union.mp hxU).resolve_right (fun hx1 => disjoint_left.mp hab (ha_eq.symm ▸ hx1) hxb)
  have hF2 : F 2 ⊆ F 0 := (hstep 1 2 (Or.inr Subset.rfl) (hd 1)).2 Subset.rfl
  have hF3 : F 3 ⊆ F 1 := (hstep 2 3 (Or.inl hF2) (hd 2)).1 hF2
  have hF4 : F 4 ⊆ F 0 := (hstep 3 4 (Or.inr hF3) (hd 3)).2 hF3
  have hF4_eq : F 4 = F 0 := eq_of_subset_of_card_le hF4 (by have := h2 4; omega)
  have hdisj40 : Disjoint (F 0) (F 0) := hF4_eq ▸ hd 4
  have ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (F 0).card)
  exact disjoint_left.mp hdisj40 hx hx

/- Main proof of H2 (`no_C5`) -/

set_option maxHeartbeats 800000 in
private theorem no_C5 :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro T hT _x _y _hyx _hx _hy h8 _h12 c hc _hpair N hN hmin hle6 _hno3 f hinj hB hedge hshort
  -- Normalize F(f 0) and F(f 1) via a color permutation σ
  have hf01E : ({f 0, f 1} : Blk) ∈ E6 T N := (hedge 0 1).mpr (Or.inl rfl)
  obtain ⟨σ, hσ0, hσ1⟩ := exists_color_perm (freeCols c N (f 0)) (freeCols c N (f 1)) (min_M1 hN hmin hf01E)
  let c' : ↑T → Fin 6 := σ ∘ c
  let N' : Fin 6 → Spc := fun i => N (σ.symm i)
  have hc' : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B :=
    fun A B hAB hne h => hc A B hAB hne (σ.injective h)
  have hN' : Compat6 T c' N' := perm_Compat6 hN σ
  have hU_eq : U6 N' = U6 N := perm_U6 N σ
  have hE_eq : E6 T N' = E6 T N := by simp [E6, hU_eq]
  have hdE_eq : ∀ v, dE T N' v = dE T N v := fun v => by simp [dE, hE_eq]
  have hB_eq : B6 T N' = B6 T N := by ext v; simp [B6, hdE_eq]
  have hscore_eq : ∀ M, score6 T (fun i => M (σ i)) = score6 T M := fun M => by
    have hU' : U6 (fun i => M (σ i)) = U6 M := perm_U6 M σ.symm
    have hE' : E6 T (fun i => M (σ i)) = E6 T M := by simp [E6, hU']
    have hdE' : ∀ v, dE T (fun i => M (σ i)) v = dE T M v := fun v => by simp [dE, hE']
    have hB' : B6 T (fun i => M (σ i)) = B6 T M := by ext v; simp [B6, hdE']
    have hov' : over6 T (fun i => M (σ i)) = over6 T M := by simp [over6, hdE']
    have hB2' : B6_2 T (fun i => M (σ i)) = B6_2 T M := by simp [B6_2, hB']
    have hEB' : E_B6 T (fun i => M (σ i)) = E_B6 T M := by simp [E_B6, hE', hB']
    simp [score6, hov', hB', hB2', hEB', hE']
  have hmin' : ∀ M, Compat6 T c' M → score6 T N' ≤ score6 T M := fun M hM => by
    have hM0 : Compat6 T c (fun i => M (σ i)) := by
      have := perm_Compat6 hM σ.symm
      have hc_eq : (σ.symm ∘ c') = c := by ext A; simp [c']
      have hM_eq : (fun i => M (σ.symm.symm i)) = (fun i => M (σ i)) := rfl
      rwa [hc_eq, hM_eq] at this
    have h1 := hmin _ hM0
    have hN0 : score6 T N' = score6 T N := by
      have := hscore_eq N'
      simpa only [N', Equiv.symm_apply_apply] using this.symm
    rw [hN0, ← hscore_eq M]; exact h1
  have hle6' : ∀ v, dE T N' v ≤ 6 := fun v => hdE_eq v ▸ hle6 v
  have hB' : ∀ i : Fin 5, f i ∈ B6 T N' := fun i => hB_eq ▸ hB i
  have hedge' : ∀ i j : Fin 5, ({f i, f j} : Blk) ∈ E6 T N' ↔
      (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val := fun i j => by rw [hE_eq]; exact hedge i j
  have hshort' : ∀ q ∈ B6 T N', (∀ i : Fin 5, q ≠ f i) →
      (univ.filter fun i : Fin 5 => ({q, f i} : Blk) ∈ E6 T N').card ≤ 1 := fun q hqB hqnot => by
    rw [hE_eq]; exact hshort q (hB_eq ▸ hqB) hqnot
  -- Work with (c', N') and M6 representation
  let F (v : Fin 5) : Finset (Fin 6) := freeCols c' N' (f v)
  let fm (v : Fin 5) : M6 := m6Of (F v)
  let fs : F5 := (fm 0, fm 1, fm 2, fm 3, fm 4)
  have hgetF : ∀ v : Fin 5, fs.get v = fm v := fun v => by fin_cases v <;> rfl
  have hF_props : ∀ v : Fin 5, (F v).card = d T (f v) + 1 ∧ 2 * d T (f v) + degN N' (f v) = 5 ∧
      (d T (f v) = 1 ∨ d T (f v) = 2) := fun v => by
    have hv6 : dE T N' (f v) = 6 := (mem_filter.mp (hB' v)).2
    have h1 := dE_eq hT hN' (f v)
    have h2 : (F v).card + d T (f v) + degN N' (f v) = 6 := card_freeCols hc' hN' (f v)
    have h3 : 1 ≤ d T (f v) := Packing.full hT (f v)
    exact ⟨by omega, by omega, by omega⟩
  have hpop_F : ∀ v : Fin 5, (fm v).pop = (F v).card := fun v => m6Of_pop (F v)
  have hdT_pop : ∀ v : Fin 5, (fm v).pop - 1 = d T (f v) := fun v => by
    rw [hpop_F v, (hF_props v).1]; omega
  have hdegN5_eq : ∀ v : Fin 5, degN5 fs v = degN N' (f v) := fun v => by
    unfold degN5; rw [hgetF v, hpop_F v, (hF_props v).1]; have := (hF_props v).2.1; omega
  have hf_prev : ∀ v : Fin 5, ({f v, f (prev5 v)} : Blk) ∈ E6 T N' := fun v =>
    (hedge' v (prev5 v)).mpr (Or.inr (by fin_cases v <;> rfl))
  have hf_next : ∀ v : Fin 5, ({f v, f (next5 v)} : Blk) ∈ E6 T N' := fun v =>
    (hedge' v (next5 v)).mpr (Or.inl (by fin_cases v <;> rfl))
  have hF_disj : ∀ v : Fin 5, Disjoint (F v) (F (next5 v)) := fun v =>
    min_M1 hN' hmin' (hf_next v)
  have hfm_disj : ∀ v : Fin 5, (fm v).disj (fm (next5 v)) = true := fun v =>
    (m6Of_disj _ _).mpr (hF_disj v)
  have hfm_disj_sym : ∀ v : Fin 5, (fm (next5 v)).disj (fm v) = true := fun v =>
    (m6Of_disj _ _).mpr (hF_disj v).symm
  -- Prove checkOne5 fs = true from check_t0..t3!
  have hF0_mem : ∀ i : Fin 6, i ∈ F 0 ↔ i.val < (F 0).card := fun i => by
    have h0 : F 0 = (freeCols c N (f 0)).image σ := perm_freeCols σ (f 0)
    have hc0 : (F 0).card = (freeCols c N (f 0)).card := by rw [h0, card_image_of_injective _ σ.injective]
    rw [hc0, h0]; constructor
    · intro hi; obtain ⟨j, hj, rfl⟩ := mem_image.mp hi; exact (hσ0 j).mp hj
    · intro hi; exact mem_image.mpr ⟨σ.symm i, (hσ0 _).mpr (by simpa using hi), σ.apply_symm_apply i⟩
  have hF1_mem : ∀ i : Fin 6, i ∈ F 1 ↔ (F 0).card ≤ i.val ∧ i.val < (F 0).card + (F 1).card := fun i => by
    have h0 : F 0 = (freeCols c N (f 0)).image σ := perm_freeCols σ (f 0)
    have h1 : F 1 = (freeCols c N (f 1)).image σ := perm_freeCols σ (f 1)
    have hc0 : (F 0).card = (freeCols c N (f 0)).card := by rw [h0, card_image_of_injective _ σ.injective]
    have hc1 : (F 1).card = (freeCols c N (f 1)).card := by rw [h1, card_image_of_injective _ σ.injective]
    rw [hc0, hc1, h1]; constructor
    · intro hi; obtain ⟨j, hj, rfl⟩ := mem_image.mp hi; exact (hσ1 j).mp hj
    · intro hi; exact mem_image.mpr ⟨σ.symm i, (hσ1 _).mpr (by simpa using hi), σ.apply_symm_apply i⟩
  have hm_eq : ∀ (S : Finset (Fin 6)) (m : M6), (∀ i : Fin 6, i ∈ S ↔ m.get i = true) → m6Of S = m := fun S m h => by
    cases m with | mk b0 b1 b2 b3 b4 b5 =>
      unfold m6Of; congr 1
      · cases b0 <;> simp [M6.get, h 0]
      · cases b1 <;> simp [M6.get, h 1]
      · cases b2 <;> simp [M6.get, h 2]
      · cases b3 <;> simp [M6.get, h 3]
      · cases b4 <;> simp [M6.get, h 4]
      · cases b5 <;> simp [M6.get, h 5]
  have hmem23 : ∀ v : Fin 5, fm v ∈ allM6_23 := fun v =>
    m6Of_mem_allM6_23 (F v) (by have := (hF_props v).1; rcases (hF_props v).2.2 with h | h <;> omega)
  have hmem_p : ∀ {p0 p1 : M6}, fm 0 = p0 → fm 1 = p1 → fs ∈ allF5_p p0 p1 := fun {p0 p1} hp0 hp1 => by
    simp only [allF5_p, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true]
    refine ⟨fm 2, ⟨hmem23 2, hp1 ▸ hfm_disj_sym 1⟩, fm 3, ⟨hmem23 3, hfm_disj_sym 2⟩,
      fm 4, ⟨hmem23 4, hfm_disj_sym 3, hp0 ▸ hfm_disj 4⟩, by simp [fs, hp0, hp1]⟩
  have hchk : checkOne5 fs = true := by
    have hc0 := (hF_props 0).1; have hc1 := (hF_props 1).1
    rcases (hF_props 0).2.2 with hd0 | hd0 <;> rcases (hF_props 1).2.2 with hd1 | hd1
    · have hf0 : fm 0 = m01 := hm_eq _ _ fun i => by rw [hF0_mem i, hc0, hd0]; fin_cases i <;> decide
      have hf1 : fm 1 = m23 := hm_eq _ _ fun i => by rw [hF1_mem i, hc0, hc1, hd0, hd1]; fin_cases i <;> decide
      exact List.all_eq_true.mp check_t0 fs (hmem_p hf0 hf1)
    · have hf0 : fm 0 = m01 := hm_eq _ _ fun i => by rw [hF0_mem i, hc0, hd0]; fin_cases i <;> decide
      have hf1 : fm 1 = m234 := hm_eq _ _ fun i => by rw [hF1_mem i, hc0, hc1, hd0, hd1]; fin_cases i <;> decide
      exact List.all_eq_true.mp check_t1 fs (hmem_p hf0 hf1)
    · have hf0 : fm 0 = m012 := hm_eq _ _ fun i => by rw [hF0_mem i, hc0, hd0]; fin_cases i <;> decide
      have hf1 : fm 1 = m34 := hm_eq _ _ fun i => by rw [hF1_mem i, hc0, hc1, hd0, hd1]; fin_cases i <;> decide
      exact List.all_eq_true.mp check_t2 fs (hmem_p hf0 hf1)
    · have hf0 : fm 0 = m012 := hm_eq _ _ fun i => by rw [hF0_mem i, hc0, hd0]; fin_cases i <;> decide
      have hf1 : fm 1 = m345 := hm_eq _ _ fun i => by rw [hF1_mem i, hc0, hc1, hd0, hd1]; fin_cases i <;> decide
      exact List.all_eq_true.mp check_t3 fs (hmem_p hf0 hf1)
  have hineq : 7 * (if hasSmall4 fs then 22 else 21) + maxIn5 fs <
      60 + 3 * (24 - (d T (f 0) + d T (f 1) + d T (f 2) + d T (f 3) + d T (f 4))) +
      4 * (degN5 fs 0 + degN5 fs 1 + degN5 fs 2 + degN5 fs 3 + degN5 fs 4) := by
    unfold checkOne5 at hchk
    have hlt : 7 * (if hasSmall4 fs then 22 else 21) + maxIn5 fs <
        60 + 3 * (24 - ((fs.1.pop - 1) + (fs.2.1.pop - 1) + (fs.2.2.1.pop - 1) +
          (fs.2.2.2.1.pop - 1) + (fs.2.2.2.2.pop - 1))) +
        4 * (degN5 fs 0 + degN5 fs 1 + degN5 fs 2 + degN5 fs 3 + degN5 fs 4) :=
      Nat.blt_eq.mp hchk
    simpa only [fs, hdT_pop 0, hdT_pop 1, hdT_pop 2, hdT_pop 3, hdT_pop 4] using hlt
  -- Setup C, R, eC, nC, trigC, InPairs, uCR_v
  let C : Blk := univ.image f
  let R : Blk := univ \ C
  have hC_card : C.card = 5 := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hR_card : R.card = 7 := by rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin, hC_card]
  let isTrig (v : Fin 5) (i : Fin 6) : Prop := i ∈ F (prev5 v) ∨ i ∈ F (next5 v)
  let eC (q : Pt) : Finset (Fin 5) := univ.filter fun v : Fin 5 => ({f v, q} : Blk) ∈ E6 T N'
  let nC (q : Pt) : Finset (Fin 5) := univ.filter fun v : Fin 5 => ({f v, q} : Blk) ∈ U6 N'
  let trigC (q : Pt) : Finset (Fin 5) := univ.filter fun v : Fin 5 =>
    ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ isTrig v i
  let NE_fin : Finset (Fin 5 × Fin 5) := {(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)}
  let InPairs : Finset (Fin 5 × Fin 5) := NE_fin.filter fun p => ({f p.1, f p.2} : Blk) ∈ U6 N'
  let degIn (v : Fin 5) : Nat := (univ.filter fun w : Fin 5 => ({f v, f w} : Blk) ∈ U6 N').card
  let uCR_v (v : Fin 5) : Nat := (R.filter fun q => ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ ¬ isTrig v i).card
  -- Part A: Prove 8 * InPairs.card + 3 * ∑ v, uCR_v v ≤ maxIn5 fs
  have hIn_valid : ∀ (a b : Fin 5) (i : Fin 6), a ≠ b →
      ({f a, f b} : Blk) ∈ N' i → validIn5 fs a b i = true := fun a b i _hab habNi => by
    unfold validIn5; dsimp only; rw [hgetF a, hgetF b]
    have hnot_a : (fm a).get i = false := by
      cases h : (fm a).get i; rfl
      exact absurd (mem_union_right _ (mem_nCols_iff.mpr ⟨{f a, f b}, habNi, by simp⟩))
        (mem_sdiff.mp ((m6Of_get_true _ _).mp h)).2
    have hnot_b : (fm b).get i = false := by
      cases h : (fm b).get i; rfl
      exact absurd (mem_union_right _ (mem_nCols_iff.mpr ⟨{f a, f b}, habNi, by simp⟩))
        (mem_sdiff.mp ((m6Of_get_true _ _).mp h)).2
    simp only [hnot_a, hnot_b, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hgetF (prev5 a), hgetF (next5 a), hgetF (prev5 b), hgetF (next5 b)]
    have hM2_chk : (((fm (prev5 a)).get i || (fm (next5 a)).get i ||
        (fm (prev5 b)).get i || (fm (next5 b)).get i) = true) → (fm a).disj (fm b) = true := fun htr => by
      refine (m6Of_disj (F a) (F b)).mpr ?_
      simp only [Bool.or_eq_true] at htr
      rcases htr with ((h | h) | h) | h
      · exact min_M2 hN' hmin' (by rw [pair_comm]; exact hf_prev a) ((m6Of_get_true _ _).mp h) habNi
      · exact min_M2 hN' hmin' (by rw [pair_comm]; exact hf_next a) ((m6Of_get_true _ _).mp h) habNi
      · exact (min_M2 hN' hmin' (by rw [pair_comm]; exact hf_prev b) ((m6Of_get_true _ _).mp h)
          (pair_comm (f a) (f b) ▸ habNi)).symm
      · exact (min_M2 hN' hmin' (by rw [pair_comm]; exact hf_next b) ((m6Of_get_true _ _).mp h)
          (pair_comm (f a) (f b) ▸ habNi)).symm
    have hM4_chk : ∀ (u x : Fin 5), ({f u, f a} : Blk) ∈ E6 T N' → ({f b, f x} : Blk) ∈ E6 T N' →
        (fm u).get i = true → (fm x).get i = true → u = x := fun u x hua hbx hu hx => by
      by_contra hne
      have hu6 : 6 ≤ dE T N' (f u) := by have := (mem_filter.mp (hB' u)).2; omega
      exact min_M4 hN' hmin' hu6 (fun h => hne (hinj h)) hua hbx
        ((m6Of_get_true _ _).mp hu) ((m6Of_get_true _ _).mp hx) habNi
    have h1 : (((fm (prev5 a)).get i || (fm (next5 a)).get i ||
        (fm (prev5 b)).get i || (fm (next5 b)).get i) && !((fm a).disj (fm b))) = false := by
      cases h : ((fm (prev5 a)).get i || (fm (next5 a)).get i || (fm (prev5 b)).get i || (fm (next5 b)).get i)
      · rfl
      · simp [hM2_chk h]
    have h2 : (((fm (prev5 a)).get i && (fm (prev5 b)).get i && (prev5 a != prev5 b)) ||
        ((fm (prev5 a)).get i && (fm (next5 b)).get i && (prev5 a != next5 b)) ||
        ((fm (next5 a)).get i && (fm (prev5 b)).get i && (next5 a != prev5 b)) ||
        ((fm (next5 a)).get i && (fm (next5 b)).get i && (next5 a != next5 b))) = false := by
      have ha1 : ({f (prev5 a), f a} : Blk) ∈ E6 T N' := by rw [pair_comm]; exact hf_prev a
      have ha2 : ({f (next5 a), f a} : Blk) ∈ E6 T N' := by rw [pair_comm]; exact hf_next a
      have hb1 : ({f b, f (prev5 b)} : Blk) ∈ E6 T N' := hf_prev b
      have hb2 : ({f b, f (next5 b)} : Blk) ∈ E6 T N' := hf_next b
      have hc : ∀ (u x : Fin 5) (hu : ({f u, f a} : Blk) ∈ E6 T N') (hx : ({f b, f x} : Blk) ∈ E6 T N'),
          ((fm u).get i && (fm x).get i && (u != x)) = false := fun u x hu hx => by
        cases h1' : (fm u).get i
        · rfl
        · cases h2' : (fm x).get i
          · rfl
          · have heq := hM4_chk u x hu hx h1' h2'; simp [heq]
      rw [hc _ _ ha1 hb1, hc _ _ ha1 hb2, hc _ _ ha2 hb1, hc _ _ ha2 hb2]; rfl
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  have hIn_bound : 8 * InPairs.card + 3 * (∑ v : Fin 5, uCR_v v) ≤ maxIn5 fs := by
    let edgeCol (a b : Fin 5) : Option (Fin 6) :=
      if h : ∃ i : Fin 6, ({f a, f b} : Blk) ∈ N' i then some (Classical.choose h) else none
    have hedgeCol_some : ∀ {a b : Fin 5} {i : Fin 6}, edgeCol a b = some i → ({f a, f b} : Blk) ∈ N' i := by
      intro a b i h
      by_cases hex : ∃ j : Fin 6, ({f a, f b} : Blk) ∈ N' j
      · simp only [edgeCol, dif_pos hex, Option.some.injEq] at h
        exact h ▸ Classical.choose_spec hex
      · simp only [edgeCol, dif_neg hex, reduceCtorEq] at h
    have hedgeCol_none : ∀ {a b : Fin 5}, edgeCol a b = none → ({f a, f b} : Blk) ∉ U6 N' := by
      intro a b h hU; unfold edgeCol at h; obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
      rw [dif_pos ⟨i, hi⟩] at h; cases h
    let stepAcc (acc : Nat × (M6 × M6 × M6 × M6 × M6 × M6) × F5 × (Nat × Nat × Nat × Nat × Nat))
        (ab : Fin 5 × Fin 5) :=
      let (cnt, uc, ua, dg) := acc
      match edgeCol ab.1 ab.2 with
      | none => acc
      | some i =>
        let af := fin5To6 ab.1; let bf := fin5To6 ab.2
        (cnt + 1, upd6 uc i fun m => (m.set af).set bf,
         upd5 (upd5 ua ab.1 fun m => m.set i) ab.2 fun m => m.set i,
         upd5 (upd5 dg ab.1 (· + 1)) ab.2 (· + 1))
    have hget_upd5 : ∀ {α : Type} (xs : α × α × α × α × α) (u w : Fin 5) (g : α → α),
        get5 (upd5 xs u g) w = if w = u then g (get5 xs w) else get5 xs w := fun xs u w g => by
      fin_cases u <;> fin_cases w <;> simp [get5, upd5]
    have hget_upd6 : ∀ {α : Type} (xs : α × α × α × α × α × α) (i j : Fin 6) (g : α → α),
        get6 (upd6 xs i g) j = if j = i then g (get6 xs j) else get6 xs j := fun xs i j g => by
      fin_cases i <;> fin_cases j <;> simp [get6, upd6]
    have hfin5To6_inj : Function.Injective fin5To6 := fun a b h => by
      fin_cases a <;> fin_cases b <;> simp [fin5To6] at h ⊢
    -- Combined induction: proves BOTH `≤ maxInRec5` AND exact final state invariant!
    have hrec_all : ∀ (l : List (Fin 5 × Fin 5)) (seen : Finset (Fin 5 × Fin 5))
        (cnt : Nat) (uc : M6 × M6 × M6 × M6 × M6 × M6) (ua : F5) (dg : Nat × Nat × Nat × Nat × Nat),
        (∀ p ∈ seen, p.1 < p.2 ∧ ({f p.1, f p.2} : Blk) ∈ U6 N') →
        (∀ p ∈ l, p.1 < p.2 ∧ p ∉ seen) →
        l.Nodup →
        cnt = seen.card →
        (∀ v : Fin 5, get5 dg v = (seen.filter fun p => p.1 = v ∨ p.2 = v).card) →
        (∀ v : Fin 5, ∀ i : Fin 6, (get5 ua v).get i = true ↔
          ∃ p ∈ seen, (p.1 = v ∨ p.2 = v) ∧ ({f p.1, f p.2} : Blk) ∈ N' i) →
        (∀ i : Fin 6, ∀ v : Fin 5, (get6 uc i).get (fin5To6 v) = true ↔
          ∃ p ∈ seen, (p.1 = v ∨ p.2 = v) ∧ ({f p.1, f p.2} : Blk) ∈ N' i) →
        let final := l.foldl stepAcc (cnt, uc, ua, dg)
        let seenF := seen ∪ (l.toFinset.filter fun p => ({f p.1, f p.2} : Blk) ∈ U6 N')
        8 * final.1 + 3 * uCR5 fs final.2.2.2 final.2.2.1 ≤ maxInRec5 fs l cnt uc ua dg ∧
        final.1 = seenF.card ∧
        (∀ v : Fin 5, get5 final.2.2.2 v = (seenF.filter fun p => p.1 = v ∨ p.2 = v).card) ∧
        (∀ v : Fin 5, ∀ i : Fin 6, (get5 final.2.2.1 v).get i = true ↔
          ∃ p ∈ seenF, (p.1 = v ∨ p.2 = v) ∧ ({f p.1, f p.2} : Blk) ∈ N' i) := by
      intro l
      induction l with
      | nil =>
        intro seen cnt uc ua dg _ _ _ hcnt hdg hua _
        simp [maxInRec5, hcnt, hdg, hua]
      | cons ab rest ih =>
        intro seen cnt uc ua dg hseen hl hnod hcnt hdg hua huc
        rcases ab with ⟨a, b⟩
        obtain ⟨hab_lt, hab_notS⟩ := hl (a, b) (List.mem_cons_self ..)
        have hrest_nod := (List.nodup_cons.mp hnod).2
        have hnot_rest := (List.nodup_cons.mp hnod).1
        have hne_ab : a ≠ b := ne_of_lt hab_lt
        simp only [List.foldl_cons, maxInRec5]
        cases hec : edgeCol a b with
        | none =>
          have hnotU : ({f a, f b} : Blk) ∉ U6 N' := hedgeCol_none hec
          have hstep : stepAcc (cnt, uc, ua, dg) (a, b) = (cnt, uc, ua, dg) := by simp [stepAcc, hec]
          rw [hstep]
          have hih := ih seen cnt uc ua dg hseen (fun p hp => hl p (List.mem_cons_of_mem _ hp))
            hrest_nod hcnt hdg hua huc
          have hseenEq : seen ∪ (((a, b) :: rest).toFinset.filter fun p => ({f p.1, f p.2} : Blk) ∈ U6 N') =
              seen ∪ (rest.toFinset.filter fun p => ({f p.1, f p.2} : Blk) ∈ U6 N') := by
            rw [List.toFinset_cons, filter_insert, if_neg hnotU]
          rw [hseenEq]
          refine ⟨le_trans hih.1 ?_, hih.2⟩
          split_ifs
          · exact foldl_max_cond_ge_init _ _ _ _
          · exact le_rfl
        | some i =>
          have habNi : ({f a, f b} : Blk) ∈ N' i := hedgeCol_some hec
          have habU : ({f a, f b} : Blk) ∈ U6 N' := mem_biUnion.mpr ⟨i, mem_univ _, habNi⟩
          have hstep : stepAcc (cnt, uc, ua, dg) (a, b) =
              (cnt + 1, upd6 uc i fun m => (m.set (fin5To6 a)).set (fin5To6 b),
               upd5 (upd5 ua a fun m => m.set i) b fun m => m.set i,
               upd5 (upd5 dg a (· + 1)) b (· + 1)) := by simp [stepAcc, hec]
          rw [hstep]
          have hfresh_ab : ∀ p ∈ seen, ¬ ({f p.1, f p.2} : Blk) = {f a, f b} := fun p hp heq => by
            have hplt := (hseen p hp).1
            have h1 : f p.1 ∈ ({f a, f b} : Blk) := heq ▸ (by simp)
            have h2 : f p.2 ∈ ({f a, f b} : Blk) := heq ▸ (by simp)
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · have := hinj h1; have := hinj h2; omega
            · have hp1 := hinj h1; have hp2 := hinj h2
              exact hab_notS (by rwa [← hp1, ← hp2])
            · have hp1 := hinj h1; have hp2 := hinj h2
              exact absurd (hp1 ▸ hp2 ▸ hplt) (not_lt_of_gt hab_lt)
            · have := hinj h1; have := hinj h2; omega
          have hdeg_lt : ∀ (u w : Fin 5), ({f u, f w} : Blk) ∈ U6 N' →
              (∀ p ∈ seen, ¬ ({f p.1, f p.2} : Blk) = {f u, f w}) → get5 dg u < degN5 fs u := fun u w huwU hfresh => by
            rw [hdg u, hdegN5_eq u, ← card_Nnbrs hN' (f u)]
            let S1 := (seen.filter fun p => p.1 = u ∨ p.2 = u).image fun p => if p.1 = u then f p.2 else f p.1
            have hS1_sub : S1 ⊆ (univ.filter fun q => ({f u, q} : Blk) ∈ U6 N').erase (f w) := by
              intro q hq; obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
              obtain ⟨hpS, hpu⟩ := mem_filter.mp hp; have hpU := (hseen p hpS).2
              refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
              · intro heq; apply hfresh p hpS
                rcases hpu with rfl | rfl
                · simp only [↓reduceIte] at heq; rw [heq]
                · have hne_p : p.1 ≠ p.2 := ne_of_lt (hseen p hpS).1
                  rw [if_neg hne_p] at heq; rw [heq, pair_comm]
              · rcases hpu with rfl | rfl
                · simpa using hpU
                · have hne_p : p.1 ≠ p.2 := ne_of_lt (hseen p hpS).1
                  rw [if_neg hne_p, pair_comm]; exact hpU
            have hS1_card : S1.card = (seen.filter fun p => p.1 = u ∨ p.2 = u).card := by
              refine card_image_of_injOn fun p1 h1 p2 h2 heq => ?_
              obtain ⟨hp1, hu1⟩ := mem_filter.mp h1; obtain ⟨hp2, hu2⟩ := mem_filter.mp h2
              have hlt1 := (hseen p1 hp1).1; have hlt2 := (hseen p2 hp2).1
              have hv : (if p1.1 = u then p1.2 else p1.1) = (if p2.1 = u then p2.2 else p2.1) := by
                apply hinj; split_ifs at heq ⊢ <;> exact heq
              rcases hu1 with rfl | rfl <;> rcases hu2 with h21 | h22
              · simp only [↓reduceIte, h21] at hv; exact Prod.ext h21.symm hv
              · have h2ne : p2.1 ≠ p1.1 := by rw [← h22]; exact ne_of_lt hlt2
                rw [if_pos rfl, if_neg h2ne] at hv; have : p2.2 < p2.1 := h22 ▸ hv ▸ hlt1; exact absurd this (not_lt_of_gt hlt2)
              · have h1ne : p1.1 ≠ p1.2 := ne_of_lt hlt1
                rw [if_neg h1ne, if_pos h21] at hv; have : p2.2 < p2.1 := hv ▸ h21 ▸ hlt1; exact absurd this (not_lt_of_gt hlt2)
              · have h1ne : p1.1 ≠ p1.2 := ne_of_lt hlt1
                have h2ne : p2.1 ≠ p1.2 := by rw [← h22]; exact ne_of_lt hlt2
                rw [if_neg h1ne, if_neg h2ne] at hv; exact Prod.ext hv h22.symm
            have hfw_in : f w ∈ univ.filter fun q => ({f u, q} : Blk) ∈ U6 N' := mem_filter.mpr ⟨mem_univ _, huwU⟩
            have hle := card_le_card hS1_sub
            rw [hS1_card, card_erase_of_mem hfw_in] at hle
            have hpos := card_pos.mpr ⟨f w, hfw_in⟩; omega
          have hdga : get5 dg a < degN5 fs a := hdeg_lt a b habU hfresh_ab
          have hdgb : get5 dg b < degN5 fs b := hdeg_lt b a (pair_comm (f a) (f b) ▸ habU)
            (fun p hp h => hfresh_ab p hp (h.trans (pair_comm (f b) (f a))))
          have hval_i : validIn5 fs a b i = true := hIn_valid a b i hne_ab habNi
          have huc_free : ∀ u : Fin 5, u = a ∨ u = b → (get6 uc i).get (fin5To6 u) = false := fun u hu => by
            cases h : (get6 uc i).get (fin5To6 u); rfl
            obtain ⟨p, hpS, hpu, hpNi⟩ := (huc i u).mp h
            have hdisj := Compat6.hmatch hN' i _ hpNi _ habNi (hfresh_ab p hpS)
            rcases hu with rfl | rfl <;> rcases hpu with rfl | rfl
            · exact absurd (by simp : f p.1 ∈ ({f p.1, f b} : Blk)) (disjoint_left.mp hdisj (by simp))
            · exact absurd (by simp : f p.2 ∈ ({f p.2, f b} : Blk)) (disjoint_left.mp hdisj (by simp))
            · exact absurd (by simp : f p.1 ∈ ({f a, f p.1} : Blk)) (disjoint_left.mp hdisj (by simp))
            · exact absurd (by simp : f p.2 ∈ ({f a, f p.2} : Blk)) (disjoint_left.mp hdisj (by simp))
          let seen' := insert (a, b) seen
          have hsame : ∀ k : Fin 6, ({f a, f b} : Blk) ∈ N' k ↔ k = i := fun k =>
            ⟨fun hk => by by_contra hne; exact disjoint_left.mp (Compat6.hunique hN' k i hne) hk habNi, fun h => h ▸ habNi⟩
          have hih := ih seen' (cnt + 1) (upd6 uc i fun m => (m.set (fin5To6 a)).set (fin5To6 b))
            (upd5 (upd5 ua a fun m => m.set i) b fun m => m.set i)
            (upd5 (upd5 dg a (· + 1)) b (· + 1))
            (fun p hp => by rcases mem_insert.mp hp with rfl | hp'; exact ⟨hab_lt, habU⟩; exact hseen p hp')
            (fun p hp => by
              obtain ⟨hplt, hpns⟩ := hl p (List.mem_cons_of_mem _ hp)
              refine ⟨hplt, fun hmem => ?_⟩
              rcases mem_insert.mp hmem with rfl | hmem'
              · exact hnot_rest hp
              · exact hpns hmem')
            hrest_nod (by rw [card_insert_of_notMem hab_notS, hcnt])
            (fun v => by
              rw [hget_upd5 _ b v, hget_upd5 _ a v, hdg v, filter_insert]
              by_cases hvb : v = b
              · subst hvb; simp [hne_ab.symm, card_insert_of_notMem (fun h => hab_notS (mem_filter.mp h).1)]
              · by_cases hva : v = a
                · subst hva; simp [hne_ab, card_insert_of_notMem (fun h => hab_notS (mem_filter.mp h).1)]
                · simp [hva, hvb, Ne.symm hva, Ne.symm hvb])
            (fun v j => by
              rw [hget_upd5 _ b v, hget_upd5 _ a v]
              by_cases hvb : v = b
              · subst hvb; rw [if_pos rfl, if_neg hne_ab.symm, m6_set_get, Bool.or_eq_true, decide_eq_true_eq, hua v j]
                constructor
                · rintro (⟨p, hp, hpv, hpN⟩ | rfl)
                  · exact ⟨p, mem_insert_of_mem hp, hpv, hpN⟩
                  · exact ⟨(a, v), mem_insert_self _ _, Or.inr rfl, habNi⟩
                · rintro ⟨p, hp, hpv, hpN⟩
                  rcases mem_insert.mp hp with rfl | hp'
                  · exact Or.inr ((hsame j).mp hpN)
                  · exact Or.inl ⟨p, hp', hpv, hpN⟩
              · by_cases hva : v = a
                · subst hva; rw [if_neg hvb, if_pos rfl, m6_set_get, Bool.or_eq_true, decide_eq_true_eq, hua v j]
                  constructor
                  · rintro (⟨p, hp, hpv, hpN⟩ | rfl)
                    · exact ⟨p, mem_insert_of_mem hp, hpv, hpN⟩
                    · exact ⟨(v, b), mem_insert_self _ _, Or.inl rfl, habNi⟩
                  · rintro ⟨p, hp, hpv, hpN⟩
                    rcases mem_insert.mp hp with rfl | hp'
                    · exact Or.inr ((hsame j).mp hpN)
                    · exact Or.inl ⟨p, hp', hpv, hpN⟩
                · rw [if_neg hvb, if_neg hva, hua v j]
                  constructor
                  · rintro ⟨p, hp, hpv, hpN⟩; exact ⟨p, mem_insert_of_mem hp, hpv, hpN⟩
                  · rintro ⟨p, hp, hpv, hpN⟩
                    rcases mem_insert.mp hp with rfl | hp'
                    · rcases hpv with h | h; exact absurd h.symm hva; exact absurd h.symm hvb
                    · exact ⟨p, hp', hpv, hpN⟩)
            (fun j v => by
              rw [hget_upd6 _ i j]
              by_cases hji : j = i
              · subst hji; rw [if_pos rfl, m6_set_get, m6_set_get, Bool.or_eq_true, Bool.or_eq_true,
                  decide_eq_true_eq, decide_eq_true_eq, huc j v]
                constructor
                · rintro ((⟨p, hp, hpv, hpN⟩ | hva) | hvb)
                  · exact ⟨p, mem_insert_of_mem hp, hpv, hpN⟩
                  · exact ⟨(a, b), mem_insert_self _ _, Or.inl (hfin5To6_inj hva).symm, habNi⟩
                  · exact ⟨(a, b), mem_insert_self _ _, Or.inr (hfin5To6_inj hvb).symm, habNi⟩
                · rintro ⟨p, hp, hpv, hpN⟩
                  rcases mem_insert.mp hp with rfl | hp'
                  · rcases hpv with rfl | rfl; exact Or.inl (Or.inr rfl); exact Or.inr rfl
                  · exact Or.inl (Or.inl ⟨p, hp', hpv, hpN⟩)
              · rw [if_neg hji, huc j v]
                constructor
                · rintro ⟨p, hp, hpv, hpN⟩; exact ⟨p, mem_insert_of_mem hp, hpv, hpN⟩
                · rintro ⟨p, hp, hpv, hpN⟩
                  rcases mem_insert.mp hp with rfl | hp'
                  · exact absurd ((hsame j).mp hpN) hji
                  · exact ⟨p, hp', hpv, hpN⟩)
          have hseenEq : seen ∪ (((a, b) :: rest).toFinset.filter fun p => ({f p.1, f p.2} : Blk) ∈ U6 N') =
              seen' ∪ (rest.toFinset.filter fun p => ({f p.1, f p.2} : Blk) ∈ U6 N') := by
            rw [List.toFinset_cons, filter_insert, if_pos habU]
            ext p; simp [seen']
          rw [hseenEq]
          refine ⟨?_, hih.2⟩
          rw [if_pos (by simp [hdga, hdgb])]
          have hi_mem : i ∈ allCols := by fin_cases i <;> decide
          exact le_trans hih.1 (foldl_max_cond_ge_mem allCols
            (fun j => validIn5 fs a b j && !(get6 uc j).get (fin5To6 a) && !(get6 uc j).get (fin5To6 b))
            (fun j => maxInRec5 fs rest (cnt + 1) (upd6 uc j fun m => (m.set (fin5To6 a)).set (fin5To6 b))
              (upd5 (upd5 ua a fun m => m.set j) b fun m => m.set j)
              (upd5 (upd5 dg a (· + 1)) b (· + 1)))
            _ hi_mem (by simp [hval_i, huc_free a (Or.inl rfl), huc_free b (Or.inr rfl)]))
    have h0 := hrec_all nonedges5 ∅ 0
      (M6.zero, M6.zero, M6.zero, M6.zero, M6.zero, M6.zero)
      (M6.zero, M6.zero, M6.zero, M6.zero, M6.zero) (0, 0, 0, 0, 0)
      (by simp) (by intro p hp; simp [nonedges5] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by decide) rfl
      (fun v => by fin_cases v <;> rfl)
      (fun v i => by fin_cases v <;> fin_cases i <;> simp [get5, M6.zero, M6.get])
      (fun i v => by fin_cases i <;> fin_cases v <;> simp [get6, M6.zero, M6.get, fin5To6])
    have hseenF_eq : (∅ ∪ (nonedges5.toFinset.filter fun p => ({f p.1, f p.2} : Blk) ∈ U6 N')) = InPairs := by
      rw [empty_union]; congr 1
    rw [hseenF_eq] at h0
    obtain ⟨hrec_le, hfin_cnt, hfin_dg, hfin_ua⟩ := h0
    let final := nonedges5.foldl stepAcc (0,
      (M6.zero, M6.zero, M6.zero, M6.zero, M6.zero, M6.zero),
      (M6.zero, M6.zero, M6.zero, M6.zero, M6.zero), (0, 0, 0, 0, 0))
    have hNE_mem_ord : ∀ a b : Fin 5, a ≠ b → ¬ ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val) →
        (if a < b then (a, b) else (b, a)) ∈ NE_fin := by
      intro a b; revert a b; decide
    have hNE_lt : ∀ p ∈ NE_fin, p.1 < p.2 := by decide
    have huCR_le : ∑ v : Fin 5, uCR_v v ≤ uCR5 fs final.2.2.2 final.2.2.1 := by
      rw [Fin.sum_univ_five]; unfold uCR5
      have hterm : ∀ v : Fin 5, uCR_v v ≤
          Nat.min (degN5 fs v - get5 final.2.2.2 v) ((untrig5 fs v).popDiff (get5 final.2.2.1 v)) := fun v => by
        rw [Nat.le_min]
        have hdegIn_eq : degIn v = get5 final.2.2.2 v := by
          rw [hfin_dg v]; unfold degIn
          refine card_bij (fun w _ => if v < w then (v, w) else (w, v)) ?_ ?_ ?_
          · intro w hw
            have hvwU : ({f v, f w} : Blk) ∈ U6 N' := (mem_filter.mp hw).2
            have hne : v ≠ w := fun h => by
              obtain ⟨i, _, hi⟩ := mem_biUnion.mp hvwU
              have h2 := (mem_filter.mp (Compat6.hpairs hN' i hi)).2
              rw [h, pair_eq_singleton, card_singleton] at h2; omega
            have hnotE : ({f v, f w} : Blk) ∉ E6 T N' := fun hE => (mem_sdiff.mp hE).2 hvwU
            have hnotAdj : ¬ ((v.val + 1) % 5 = w.val ∨ (w.val + 1) % 5 = v.val) :=
              fun h => hnotE ((hedge' v w).mpr h)
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨hNE_mem_ord v w hne hnotAdj, ?_⟩, ?_⟩
            · split_ifs; exact hvwU; rw [pair_comm]; exact hvwU
            · split_ifs <;> simp
          · intro w1 _ w2 _ heq
            by_cases h1 : v < w1 <;> by_cases h2 : v < w2
            · simp only [if_pos h1, if_pos h2, Prod.mk.injEq] at heq; exact heq.2
            · simp only [if_pos h1, if_neg h2, Prod.mk.injEq] at heq; omega
            · simp only [if_neg h1, if_pos h2, Prod.mk.injEq] at heq; omega
            · simp only [if_neg h1, if_neg h2, Prod.mk.injEq] at heq; exact heq.1
          · intro p hp
            obtain ⟨hpIn, hpv⟩ := mem_filter.mp hp; obtain ⟨hpNE, hpU⟩ := mem_filter.mp hpIn
            have hlt : p.1 < p.2 := hNE_lt p hpNE
            rcases hpv with rfl | rfl
            · exact ⟨p.2, mem_filter.mpr ⟨mem_univ _, hpU⟩, by simp [hlt]⟩
            · exact ⟨p.1, mem_filter.mpr ⟨mem_univ _, by rw [pair_comm]; exact hpU⟩, by simp [not_lt_of_gt hlt]⟩
        constructor
        · have hsub : (R.filter fun q => ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ ¬ isTrig v i) ⊆
              (univ.filter fun q => ({f v, q} : Blk) ∈ U6 N') \
              ((univ.filter fun w : Fin 5 => ({f v, f w} : Blk) ∈ U6 N').image f) := by
            intro q hq; obtain ⟨hqR, i, hqNi, _⟩ := mem_filter.mp hq
            refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨i, mem_univ _, hqNi⟩⟩, ?_⟩
            intro himg; obtain ⟨w, _, rfl⟩ := mem_image.mp himg
            exact (mem_sdiff.mp hqR).2 (mem_image.mpr ⟨w, mem_univ _, rfl⟩)
          have hsub_in : ((univ.filter fun w : Fin 5 => ({f v, f w} : Blk) ∈ U6 N').image f) ⊆
              (univ.filter fun q => ({f v, q} : Blk) ∈ U6 N') := fun q hq => by
            obtain ⟨w, hw, rfl⟩ := mem_image.mp hq; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
          have hle := card_le_card hsub
          rw [card_sdiff_of_subset hsub_in, card_image_of_injective _ hinj, card_Nnbrs hN' (f v)] at hle
          rw [hdegN5_eq v, ← hdegIn_eq]; exact hle
        · let Ucols : Finset (Fin 6) := univ.filter fun i : Fin 6 =>
            ∃ q ∈ R, ({f v, q} : Blk) ∈ N' i ∧ ¬ isTrig v i
          have hcard_le : uCR_v v ≤ Ucols.card := by
            let Su := R.filter (fun q => ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ ¬ isTrig v i)
            have hex : ∀ q ∈ Su, ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ ¬ isTrig v i := fun q hq => (mem_filter.mp hq).2
            choose col hcol using hex
            change Su.card ≤ Ucols.card
            refine card_le_card_of_injOn (fun q => if h : q ∈ Su then col q h else 0) ?_ ?_
            · intro q hq
              have hq' : q ∈ Su := mem_coe.mp hq
              simp only [dif_pos hq']
              exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, q, (mem_filter.mp hq').1, hcol q hq'⟩)
            · intro q1 h1 q2 h2 heq
              have h1' : q1 ∈ Su := mem_coe.mp h1
              have h2' : q2 ∈ Su := mem_coe.mp h2
              have heq' : col q1 h1' = col q2 h2' := by simpa only [dif_pos h1', dif_pos h2'] using heq
              have hN1 := (hcol q1 h1').1; have hN2 := heq' ▸ (hcol q2 h2').1
              by_contra hne
              have hne_e : ({f v, q1} : Blk) ≠ {f v, q2} := fun h => by
                have hq1_in : q1 ∈ ({f v, q2} : Blk) := h ▸ (by simp)
                rcases mem_insert.mp hq1_in with h' | h'
                · exact (mem_sdiff.mp (mem_filter.mp h1').1).2 (h' ▸ mem_image.mpr ⟨v, mem_univ _, rfl⟩)
                · exact hne (mem_singleton.mp h')
              exact disjoint_left.mp (Compat6.hmatch hN' _ _ hN1 _ hN2 hne_e)
                (mem_insert_self (f v) _) (mem_insert_self (f v) _)
          refine le_trans hcard_le (m6_popDiff_ge ?_ ?_)
          · intro i hi; obtain ⟨q, _, hqNi, hnt⟩ := (mem_filter.mp hi).2
            unfold untrig5; rw [hgetF v, hgetF (prev5 v), hgetF (next5 v), m6Of_or, m6Of_or]
            have hnv : i ∉ F v := fun h =>
              (mem_sdiff.mp h).2 (mem_union_right _ (mem_nCols_iff.mpr ⟨{f v, q}, hqNi, by simp⟩))
            have hnm : i ∉ F (prev5 v) := fun h => hnt (Or.inl h)
            have hnp : i ∉ F (next5 v) := fun h => hnt (Or.inr h)
            have hnot : i ∉ F v ∪ (F (prev5 v) ∪ F (next5 v)) := by simp [hnv, hnm, hnp]
            have hcompl : ∀ (m : M6) (j : Fin 6), m.compl.get j = !m.get j := fun m j => by
              fin_cases j <;> rfl
            rw [hcompl, m6Of_get, decide_eq_false hnot]; rfl
          · intro i hi; obtain ⟨q, hqR, hqNi, _⟩ := (mem_filter.mp hi).2
            cases h : (get5 final.2.2.1 v).get i
            · rfl
            · exfalso; obtain ⟨p, hpIn, hpv, hpNi⟩ := (hfin_ua v i).mp h
              have hne_e : ({f p.1, f p.2} : Blk) ≠ {f v, q} := fun heq => by
                have hq_in : q ∈ ({f p.1, f p.2} : Blk) := heq.symm ▸ (by simp)
                rcases mem_insert.mp hq_in with rfl | h'
                · exact (mem_sdiff.mp hqR).2 (mem_image.mpr ⟨p.1, mem_univ _, rfl⟩)
                · exact (mem_sdiff.mp hqR).2 (mem_image.mpr ⟨p.2, mem_univ _, (mem_singleton.mp h').symm⟩)
              have hdisj := Compat6.hmatch hN' i _ hpNi _ hqNi hne_e
              rcases hpv with rfl | rfl
              · exact disjoint_left.mp hdisj (mem_insert_self (f p.1) _) (mem_insert_self (f p.1) _)
              · exact disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self (f p.2))) (mem_insert_self (f p.2) _)
      have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2; have h3 := hterm 3; have h4 := hterm 4
      dsimp only [uCR5]; omega
    have h83 : 8 * InPairs.card + 3 * (∑ v : Fin 5, uCR_v v) ≤
        8 * final.1 + 3 * uCR5 fs final.2.2.2 final.2.2.1 := by rw [hfin_cnt]; omega
    exact le_trans h83 hrec_le
  -- Part B: Pure 40-line hand proof of 3*eC + 3*dT + nC + 3*trigC ≤ if hasSmall4 fs then 22 else 21!
  have hodd5 : 5 ≤ (univ.biUnion F).card := odd_cycle_union_ge5 F
    (fun v => by have := (hF_props v).1; have := (hF_props v).2.2; omega) hF_disj
  have hno_small4 : hasSmall4 fs = false →
      (univ.biUnion F).card = 6 ∧ ∀ skip : Fin 5, 5 ≤ ((univ.erase skip).biUnion F).card := fun hnf => by
    unfold hasSmall4 at hnf
    simp only [Bool.or_eq_false_iff] at hnf
    obtain ⟨⟨⟨⟨⟨hA0, h0123_0⟩, h0124_0⟩, h0134_0⟩, h0234_0⟩, h1234_0⟩ := hnf
    have hble_f : ∀ a b : Nat, Nat.ble a b = false → b < a := fun a b h => by
      have hne : ¬ (a ≤ b) := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
      omega
    have hA := hble_f _ _ hA0
    have h0123 := hble_f _ _ h0123_0
    have h0124 := hble_f _ _ h0124_0
    have h0134 := hble_f _ _ h0134_0
    have h0234 := hble_f _ _ h0234_0
    have h1234 := hble_f _ _ h1234_0
    have hm_all : (((fm 0).or (fm 1)).or ((fm 2).or (fm 3))).or (fm 4) = m6Of (univ.biUnion F) := by
      dsimp only [fm]; simp only [m6Of_or]; congr 1; ext i; simp only [mem_union, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro (((h | h) | (h | h)) | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
        · exact ⟨4, h⟩
      · rintro ⟨v, hv⟩; fin_cases v
        · exact Or.inl (Or.inl (Or.inl hv))
        · exact Or.inl (Or.inl (Or.inr hv))
        · exact Or.inl (Or.inr (Or.inl hv))
        · exact Or.inl (Or.inr (Or.inr hv))
        · exact Or.inr hv
    have hm_skip : ∀ (skip : Fin 5) (a b c0 d0 : Fin 5),
        (univ.erase skip = {a, b, c0, d0}) →
        ((fm a).or (fm b)).or ((fm c0).or (fm d0)) = m6Of ((univ.erase skip).biUnion F) := fun skip a b c0 d0 heq => by
      dsimp only [fm]; simp only [m6Of_or]; congr 1; rw [heq]; ext i
      simp only [mem_union, mem_biUnion, mem_insert, mem_singleton]
      constructor
      · rintro ((h | h) | (h | h))
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨b, Or.inr (Or.inl rfl), h⟩
        · exact ⟨c0, Or.inr (Or.inr (Or.inl rfl)), h⟩
        · exact ⟨d0, Or.inr (Or.inr (Or.inr rfl)), h⟩
      · rintro ⟨v, (rfl | rfl | rfl | rfl), hv⟩
        · exact Or.inl (Or.inl hv)
        · exact Or.inl (Or.inr hv)
        · exact Or.inr (Or.inl hv)
        · exact Or.inr (Or.inr hv)
    have hA' : 6 ≤ (univ.biUnion F).card := by
      have h1 : (((fs.1.or fs.2.1).or (fs.2.2.1.or fs.2.2.2.1)).or fs.2.2.2.2).pop = (univ.biUnion F).card := by
        change ((((fm 0).or (fm 1)).or ((fm 2).or (fm 3))).or (fm 4)).pop = _; rw [hm_all, m6Of_pop]
      omega
    have hle6U : (univ.biUnion F).card ≤ 6 := (card_le_univ _).trans (by rw [Fintype.card_fin])
    refine ⟨by omega, fun skip => ?_⟩
    fin_cases skip
    · have := hm_skip 0 1 2 3 4 (by decide); change 5 ≤ ((univ.erase (0 : Fin 5)).biUnion F).card; rw [← m6Of_pop, ← this]; exact h1234
    · have := hm_skip 1 0 2 3 4 (by decide); change 5 ≤ ((univ.erase (1 : Fin 5)).biUnion F).card; rw [← m6Of_pop, ← this]; exact h0234
    · have := hm_skip 2 0 1 3 4 (by decide); change 5 ≤ ((univ.erase (2 : Fin 5)).biUnion F).card; rw [← m6Of_pop, ← this]; exact h0134
    · have := hm_skip 3 0 1 2 4 (by decide); change 5 ≤ ((univ.erase (3 : Fin 5)).biUnion F).card; rw [← m6Of_pop, ← this]; exact h0124
    · have := hm_skip 4 0 1 2 3 (by decide); change 5 ≤ ((univ.erase (4 : Fin 5)).biUnion F).card; rw [← m6Of_pop, ← this]; exact h0123
  have hq_bound : ∀ q ∈ R,
      3 * (eC q).card + 3 * d T q + (nC q).card + 3 * (trigC q).card ≤
      if hasSmall4 fs then 22 else 21 := fun q hqR => by
    have hq_notC : ∀ v : Fin 5, q ≠ f v := fun v h =>
      (mem_sdiff.mp hqR).2 (mem_image.mpr ⟨v, mem_univ _, h.symm⟩)
    have htrig_le_n : (trigC q).card ≤ (nC q).card := card_le_card fun v hv => by
      obtain ⟨i, hi, _⟩ := (mem_filter.mp hv).2
      exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨i, mem_univ _, hi⟩⟩
    have hn_le_degN : (nC q).card ≤ degN N' q := by
      rw [← card_Nnbrs hN' q, ← card_image_of_injective (nC q) hinj]
      exact card_le_card fun w hw => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
        exact mem_filter.mpr ⟨mem_univ _, by rw [pair_comm]; exact (mem_filter.mp hv).2⟩
    have hdisj_en : Disjoint (eC q) (nC q) := disjoint_left.mpr fun v h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp h1).2).2 (mem_filter.mp h2).2
    have hen_le5 : (eC q).card + (nC q).card ≤ 5 := by
      rw [← card_union_of_disjoint hdisj_en]; exact (card_le_univ _).trans (by rw [Fintype.card_fin])
    have hq_eq := dE_eq hT hN' q
    have hFq := card_freeCols hc' hN' q
    have hqdT1 : 1 ≤ d T q := Packing.full hT q
    have hqdT5 : d T q ≤ 5 := deg_le_five hT q
    have hmq_ge21 : 21 ≤ if hasSmall4 fs then 22 else 21 := by split_ifs <;> omega
    by_cases hqB : q ∈ B6 T N'
    · have he1 : (eC q).card ≤ 1 := by
        have := hshort' q hqB hq_notC
        have heq : eC q = univ.filter fun i : Fin 5 => ({q, f i} : Blk) ∈ E6 T N' := by ext v; simp [eC, pair_comm]
        rw [heq]; exact this
      have hq6 : dE T N' q = 6 := (mem_filter.mp hqB).2
      omega
    · have hdEq5 : dE T N' q ≤ 5 := by
        have h1 := hle6' q; have hne6 : dE T N' q ≠ 6 := fun h => hqB (mem_filter.mpr ⟨mem_univ _, h⟩); omega
      have he_le_dE : (eC q).card ≤ dE T N' q := by
        rw [← card_Enbrs q, ← card_image_of_injective (eC q) hinj]
        exact card_le_card fun w hw => by
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
          exact mem_filter.mpr ⟨mem_univ _, by rw [pair_comm]; exact (mem_filter.mp hv).2⟩
      have hU_disj : Disjoint ((eC q ∪ trigC q).biUnion F) (freeCols c' N' q) :=
        disjoint_left.mpr fun i h1 h2 => by
          obtain ⟨v, hv, hiv⟩ := mem_biUnion.mp h1
          rcases mem_union.mp hv with hvE | hvT
          · exact disjoint_left.mp (min_M1 hN' hmin' (mem_filter.mp hvE).2) hiv h2
          · obtain ⟨j, hjN, hjtr⟩ := (mem_filter.mp hvT).2
            rcases hjtr with h | h
            · exact disjoint_left.mp (min_M2 hN' hmin' (by rw [pair_comm]; exact hf_prev v) h hjN) hiv h2
            · exact disjoint_left.mp (min_M2 hN' hmin' (by rw [pair_comm]; exact hf_next v) h hjN) hiv h2
      have hU_tot : ((eC q ∪ trigC q).biUnion F).card + (freeCols c' N' q).card ≤ 6 := by
        rw [← card_union_of_disjoint hU_disj]; exact (card_le_univ _).trans (by rw [Fintype.card_fin])
      by_cases htr0 : (trigC q).card = 0
      · -- Case t = 0
        by_cases he3 : (eC q).card ≤ 3
        · omega
        · by_cases he5 : (eC q).card = 5
          · have he_univ : eC q = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; exact he5)
            have hun : (eC q ∪ trigC q).biUnion F = univ.biUnion F := by
              congr 1; ext v; simp [he_univ]
            rw [hun] at hU_tot; omega
          · -- eC q has card 4!
            have he4 : (eC q).card = 4 := by omega
            have hcompl1 : (univ \ eC q).card = 1 := by
              rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, he4]
            obtain ⟨skip, hskip_eq⟩ := card_eq_one.mp hcompl1
            have he_eq : eC q = univ.erase skip := by
              ext v; simp only [mem_erase, mem_univ, and_true]
              have h1 : v ∈ univ \ eC q ↔ v = skip := by rw [hskip_eq, mem_singleton]
              simp only [mem_sdiff, mem_univ, true_and] at h1
              exact ⟨fun hv heq => h1.mpr heq hv, fun hne => by_contra fun hnv => hne (h1.mp hnv)⟩
            have htr_empty : trigC q = ∅ := card_eq_zero.mp htr0
            have hun : (eC q ∪ trigC q).biUnion F = (univ.erase skip).biUnion F := by
              rw [he_eq, htr_empty, union_empty]
            rw [hun] at hU_tot
            -- eC q = univ.erase skip contains an adjacent pair {next5 skip, next5 (next5 skip)}!
            have h1in : next5 skip ∈ univ.erase skip := mem_erase.mpr ⟨next5_ne skip, mem_univ _⟩
            have h2in : next5 (next5 skip) ∈ univ.erase skip := mem_erase.mpr ⟨next5_next5_ne skip, mem_univ _⟩
            have hpair_sub : F (next5 skip) ∪ F (next5 (next5 skip)) ⊆ (univ.erase skip).biUnion F :=
              union_subset (subset_biUnion_of_mem F h1in) (subset_biUnion_of_mem F h2in)
            have hge4 : 4 ≤ ((univ.erase skip).biUnion F).card := by
              have h1 := card_le_card hpair_sub
              rw [card_union_of_disjoint (hF_disj (next5 skip))] at h1
              have := (hF_props (next5 skip)).1; have := (hF_props (next5 (next5 skip))).1
              have := (hF_props (next5 skip)).2.2; have := (hF_props (next5 (next5 skip))).2.2; omega
            cases hs4 : hasSmall4 fs
            · have hge5 := (hno_small4 hs4).2 skip; simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [↓reduceIte]; omega
      · -- Case t ≥ 1: by M3_B6, dE T N' q = 5!
        obtain ⟨v0, hv0⟩ := card_pos.mp (Nat.pos_of_ne_zero htr0)
        obtain ⟨i0, hi0N, hi0tr⟩ := (mem_filter.mp hv0).2
        have hdEq_ge5 : 5 ≤ dE T N' q := by
          rcases hi0tr with h | h
          · exact min_M3_B6 hN' hmin' hle6' (hB' _) (by rw [pair_comm]; exact hf_prev v0) h hi0N
          · exact min_M3_B6 hN' hmin' hle6' (hB' _) (by rw [pair_comm]; exact hf_next v0) h hi0N
        have hdisj_et : Disjoint (eC q) (trigC q) := disjoint_left.mpr fun v h1 h2 =>
          disjoint_left.mp hdisj_en h1 (by
            obtain ⟨i, hi, _⟩ := (mem_filter.mp h2).2
            exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨i, mem_univ _, hi⟩⟩)
        have hcard_et : (eC q ∪ trigC q).card = (eC q).card + (trigC q).card := card_union_of_disjoint hdisj_et
        by_cases hsum5 : (eC q).card + (trigC q).card = 5
        · have hun_univ : eC q ∪ trigC q = univ := eq_univ_of_card _ (by rw [Fintype.card_fin, hcard_et]; exact hsum5)
          rw [hun_univ] at hU_tot
          cases hs4 : hasSmall4 fs
          · have h6 := (hno_small4 hs4).1; omega
          · simp only [↓reduceIte]; omega
        · have hle4 : (eC q).card + (trigC q).card ≤ 4 := by omega
          omega
  -- Part C: Global double-counting identities!
  have hsum_eC : ∑ q ∈ R, (eC q).card = 20 := by
    have hswap : ∑ q ∈ R, (eC q).card = ∑ v : Fin 5, (R.filter fun q => ({f v, q} : Blk) ∈ E6 T N').card := by
      simp only [eC, card_filter]; rw [sum_comm]
    rw [hswap]
    have hv4 : ∀ v : Fin 5, (R.filter fun q => ({f v, q} : Blk) ∈ E6 T N').card = 4 := fun v => by
      have hE6 : (univ.filter fun q => ({f v, q} : Blk) ∈ E6 T N').card = 6 := by
        rw [card_Enbrs (f v)]; exact (mem_filter.mp (hB' v)).2
      have hsplit : (univ.filter fun q => ({f v, q} : Blk) ∈ E6 T N') =
          (C.filter fun q => ({f v, q} : Blk) ∈ E6 T N') ∪ (R.filter fun q => ({f v, q} : Blk) ∈ E6 T N') := by
        ext q; simp only [R, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        exact ⟨fun h => if hC : q ∈ C then Or.inl ⟨hC, h⟩ else Or.inr ⟨hC, h⟩, fun h => h.elim And.right And.right⟩
      have hdisj : Disjoint (C.filter fun q => ({f v, q} : Blk) ∈ E6 T N')
          (R.filter fun q => ({f v, q} : Blk) ∈ E6 T N') :=
        disjoint_left.mpr fun q h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
      have hC2 : (C.filter fun q => ({f v, q} : Blk) ∈ E6 T N').card = 2 := by
        have hj12 : f (next5 v) ≠ f (prev5 v) := fun h => by
          have := hinj h; fin_cases v <;> simp [next5, prev5] at this
        have hset : (C.filter fun q => ({f v, q} : Blk) ∈ E6 T N') = {f (next5 v), f (prev5 v)} := by
          ext q; simp only [C, mem_filter, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨⟨w, rfl⟩, hE⟩
            have h := (hedge' v w).mp hE
            fin_cases v <;> fin_cases w <;> simp [next5, prev5] at h ⊢
          · rintro (rfl | rfl)
            · exact ⟨⟨next5 v, rfl⟩, hf_next v⟩
            · exact ⟨⟨prev5 v, rfl⟩, hf_prev v⟩
        rw [hset, card_pair hj12]
      rw [hsplit, card_union_of_disjoint hdisj, hC2] at hE6; omega
    rw [sum_congr rfl fun v _ => hv4 v, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_dT : 24 - (d T (f 0) + d T (f 1) + d T (f 2) + d T (f 3) + d T (f 4)) ≤ ∑ q ∈ R, d T q := by
    have h3T := sum_dT_eq_three_card hT
    have hun : (univ : Blk) = C ∪ R := (union_sdiff_of_subset (subset_univ C)).symm
    have hsp : ∑ q : Pt, d T q = (∑ q ∈ C, d T q) + ∑ q ∈ R, d T q := by
      rw [hun, sum_union disjoint_sdiff]
    have hCsum : ∑ q ∈ C, d T q = d T (f 0) + d T (f 1) + d T (f 2) + d T (f 3) + d T (f 4) := by
      rw [show C = univ.image f from rfl, sum_image (fun _ _ _ _ h => hinj h), Fin.sum_univ_five]
    omega
  have hsum_degIn : ∑ v : Fin 5, degIn v = 2 * InPairs.card := by
    unfold degIn
    have h1 : ∑ v : Fin 5, (univ.filter fun w : Fin 5 => ({f v, f w} : Blk) ∈ U6 N').card =
        ((univ : Finset (Fin 5 × Fin 5)).filter fun p => ({f p.1, f p.2} : Blk) ∈ U6 N').card := by
      rw [card_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun v _ => by rw [card_filter]
    rw [h1]
    let S_ord := (univ : Finset (Fin 5 × Fin 5)).filter fun p => ({f p.1, f p.2} : Blk) ∈ U6 N'
    let S_lo := S_ord.filter fun p => p.1 < p.2
    let S_hi := S_ord.filter fun p => p.2 < p.1
    have hdisj : Disjoint S_lo S_hi := disjoint_left.mpr fun p h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : S_ord = S_lo ∪ S_hi := by
      ext ⟨a, b⟩; simp only [S_ord, S_lo, S_hi, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · intro hU
        have hne : a ≠ b := fun h => by
          obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
          have h2 := (mem_filter.mp (Compat6.hpairs hN' i hi)).2
          rw [h, pair_eq_singleton, card_singleton] at h2; omega
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact Or.inl ⟨hU, hlt⟩
        · exact Or.inr ⟨hU, hgt⟩
      · rintro (⟨hU, _⟩ | ⟨hU, _⟩) <;> exact hU
    have hlo_eq : S_lo = InPairs := by
      ext ⟨a, b⟩; simp only [S_lo, S_ord, InPairs, NE_fin, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hU, hlt⟩
        have hnotE : ({f a, f b} : Blk) ∉ E6 T N' := fun hE => (mem_sdiff.mp hE).2 hU
        have hna : ¬ ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val) := fun h => hnotE ((hedge' a b).mpr h)
        exact ⟨(mem_NE5_iff a b).mp ⟨hlt, hna⟩, hU⟩
      · rintro ⟨hNE, hU⟩; exact ⟨hU, ((mem_NE5_iff a b).mpr hNE).1⟩
    have hhi_eq : S_hi.card = S_lo.card := by
      refine card_bij (fun p _ => (p.2, p.1))
        (fun p hp => by
          obtain ⟨hpU, hlt⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [pair_comm]; exact (mem_filter.mp hpU).2⟩, hlt⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => by
          obtain ⟨hpU, hlt⟩ := mem_filter.mp hp
          exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [pair_comm]; exact (mem_filter.mp hpU).2⟩, hlt⟩, rfl⟩)
    change S_ord.card = 2 * InPairs.card
    rw [hun, card_union_of_disjoint hdisj, hhi_eq, hlo_eq]; ring
  have hsum_nC : (∑ q ∈ R, (nC q).card) + 2 * InPairs.card =
      degN5 fs 0 + degN5 fs 1 + degN5 fs 2 + degN5 fs 3 + degN5 fs 4 := by
    have hswap : ∑ q ∈ R, (nC q).card = ∑ v : Fin 5, (R.filter fun q => ({f v, q} : Blk) ∈ U6 N').card := by
      simp only [nC, card_filter]; rw [sum_comm]
    rw [hswap, ← hsum_degIn, ← sum_add_distrib]
    have hv_eq : ∀ v : Fin 5, (R.filter fun q => ({f v, q} : Blk) ∈ U6 N').card + degIn v = degN5 fs v := fun v => by
      rw [hdegN5_eq v, ← card_Nnbrs hN' (f v)]
      have hsplit : (univ.filter fun q => ({f v, q} : Blk) ∈ U6 N') =
          (R.filter fun q => ({f v, q} : Blk) ∈ U6 N') ∪ (C.filter fun q => ({f v, q} : Blk) ∈ U6 N') := by
        ext q; simp only [R, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        exact ⟨fun h => if hC : q ∈ C then Or.inr ⟨hC, h⟩ else Or.inl ⟨hC, h⟩, fun h => h.elim And.right And.right⟩
      have hdisj : Disjoint (R.filter fun q => ({f v, q} : Blk) ∈ U6 N')
          (C.filter fun q => ({f v, q} : Blk) ∈ U6 N') :=
        disjoint_left.mpr fun q h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
      have hCeq : (C.filter fun q => ({f v, q} : Blk) ∈ U6 N').card = degIn v := by
        unfold degIn
        symm; refine card_bij (fun w _ => f w)
          (fun w hw => mem_filter.mpr ⟨mem_image.mpr ⟨w, mem_univ _, rfl⟩, (mem_filter.mp hw).2⟩)
          (fun _ _ _ _ h => hinj h)
          (fun q hq => by
            obtain ⟨hqC, hqU⟩ := mem_filter.mp hq; obtain ⟨w, _, rfl⟩ := mem_image.mp hqC
            exact ⟨w, mem_filter.mpr ⟨mem_univ _, hqU⟩, rfl⟩)
      rw [hsplit, card_union_of_disjoint hdisj, hCeq]
    rw [sum_congr rfl fun v _ => hv_eq v, Fin.sum_univ_five]
  have hsum_trigC : (∑ q ∈ R, (trigC q).card) + (∑ v : Fin 5, uCR_v v) = ∑ q ∈ R, (nC q).card := by
    have h1 : ∑ q ∈ R, (trigC q).card =
        ∑ v : Fin 5, (R.filter fun q => ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ isTrig v i).card := by
      simp only [trigC, card_filter]; rw [sum_comm]
    have h2 : ∑ q ∈ R, (nC q).card = ∑ v : Fin 5, (R.filter fun q => ({f v, q} : Blk) ∈ U6 N').card := by
      simp only [nC, card_filter]; rw [sum_comm]
    rw [h1, h2, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    unfold uCR_v
    have hdisj : Disjoint (R.filter fun q => ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ isTrig v i)
        (R.filter fun q => ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ ¬ isTrig v i) :=
      disjoint_left.mpr fun q h1 h2 => by
        obtain ⟨i1, hi1, ht1⟩ := (mem_filter.mp h1).2
        obtain ⟨i2, hi2, ht2⟩ := (mem_filter.mp h2).2
        have h12 : i1 = i2 := by
          by_contra hne; exact disjoint_left.mp (Compat6.hunique hN' i1 i2 hne) hi1 hi2
        exact ht2 (h12 ▸ ht1)
    rw [← card_union_of_disjoint hdisj]
    congr 1; ext q; simp only [mem_union, mem_filter, U6, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro (⟨hqR, i, hi, _⟩ | ⟨hqR, i, hi, _⟩) <;> exact ⟨hqR, i, hi⟩
    · rintro ⟨hqR, i, hi⟩
      by_cases ht : isTrig v i
      · exact Or.inl ⟨hqR, i, hi, ht⟩
      · exact Or.inr ⟨hqR, i, hi, ht⟩
  -- Combine everything!
  have hsum_R : ∑ q ∈ R, (3 * (eC q).card + 3 * d T q + (nC q).card + 3 * (trigC q).card) ≤
      7 * (if hasSmall4 fs then 22 else 21) := by
    calc ∑ q ∈ R, (3 * (eC q).card + 3 * d T q + (nC q).card + 3 * (trigC q).card)
        ≤ ∑ _q ∈ R, (if hasSmall4 fs then 22 else 21) := sum_le_sum hq_bound
      _ = 7 * (if hasSmall4 fs then 22 else 21) := by rw [sum_const, hR_card, smul_eq_mul]
  have hsum_R_exp : ∑ q ∈ R, (3 * (eC q).card + 3 * d T q + (nC q).card + 3 * (trigC q).card) =
      3 * (∑ q ∈ R, (eC q).card) + 3 * (∑ q ∈ R, d T q) + (∑ q ∈ R, (nC q).card) + 3 * (∑ q ∈ R, (trigC q).card) := by
    simp only [sum_add_distrib, ← mul_sum]
  rw [hsum_R_exp, hsum_eC] at hsum_R
  omega

end E19NoC5

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 :=
  E19NoC5.no_C5
