import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-! A finite completion and coloring argument for frames with eighteen pairs. -/

open private Block Space Frame CriticalCore E2 L3 highPoints inc deg volume
  neighbors counts Frame.linear Frame.size Frame.size_le Frame.cover Frame.has_four
  CriticalCore.sub CriticalCore.neighbor_of_eight CriticalCore.degree_le
  CriticalCore.vertex_cover CriticalCore.high_degree_sum_pairs CriticalCore.two_degree_lower
  CriticalCore.uncolorable CriticalCore.erase_colorable Colorable IsProper
  g2_nbr_card_eq_deg deg_eq_E2_add_L3 sum_card_le_of_sub
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
open private Obstruction quads Obstruction.frame Obstruction.core Obstruction.four
  Obstruction.eight_low Obstruction.no_tight_square
  E19FourHighPairs.frame_degree E19FourHighPairs.volume_sum E19FourHighPairs.incident_sum
  E19FourHighPairs.neigh_sym E19FourHighQuad.dual_count
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

open Finset
open scoped Classical

namespace E19Eighteen

private structure Geometry (L : Space) : Prop where
  linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  cover : ∀ i j : Fin 12, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b

private abbrev P := Fin 12

private def points : List P := List.finRange 12

private def edges : List (P × P) :=
  points.flatMap fun i => (points.filter fun j => i < j).map fun j => (i,j)

private def pairBlock (p : P × P) : Block := {p.1,p.2}

private lemma edge_mem {i j : P} : (i,j) ∈ edges ↔ i < j := by
  simp [edges, points]

private def pairId (i j : P) : Nat :=
  12 * min i.val j.val + max i.val j.val

private lemma pairId_comm (i j : P) : pairId i j = pairId j i := by
  simp [pairId,min_comm,max_comm]

private lemma pairId_eq {i j k l : P} (h : pairId i j = pairId k l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hj : max i.val j.val < 12 := max_lt_iff.mpr ⟨i.isLt,j.isLt⟩
  have hl : max k.val l.val < 12 := max_lt_iff.mpr ⟨k.isLt,l.isLt⟩
  unfold pairId at h
  have hm : min i.val j.val = min k.val l.val := by omega
  have hM : max i.val j.val = max k.val l.val := by omega
  rcases le_total i.val j.val with h₁ | h₁ <;> rcases le_total k.val l.val with h₂ | h₂
  · left
    simpa [min_eq_left h₁,min_eq_left h₂,max_eq_right h₁,max_eq_right h₂,Fin.ext_iff] using And.intro hm hM
  · right
    simpa [min_eq_left h₁,min_eq_right h₂,max_eq_right h₁,max_eq_left h₂,Fin.ext_iff] using And.intro hm hM
  · right
    simpa [min_eq_right h₁,min_eq_left h₂,max_eq_left h₁,max_eq_right h₂,Fin.ext_iff] using And.intro hM hm
  · left
    simpa [min_eq_right h₁,min_eq_right h₂,max_eq_left h₁,max_eq_left h₂,Fin.ext_iff] using And.intro hM hm

private def active (ps : Nat) (i j : P) : Bool := ps.testBit (pairId i j)

private lemma fold_pairs_bit (ps : List (P × P)) (n : Nat) :
    (ps.foldr (fun (i,j) acc => (2 ^ pairId i j) ||| acc) 0).testBit n = true ↔
      ∃ ij ∈ ps, pairId ij.1 ij.2 = n := by
  induction ps with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    constructor
    · rintro (h | ⟨b,hb,he⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨b,Or.inr hb,he⟩
    · rintro ⟨b,rfl | hb,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨b,hb,he⟩

private def Fits (ps : Nat) (b : Block) : Prop :=
  ∀ i ∈ b, ∀ j ∈ b, i ≠ j → active ps i j = true

private def candidates (ps : Nat) (i j : P) : List P :=
  points.filter fun k => k != i && k != j && active ps i k && active ps j k

private def removePairs (ps : Nat) (i j k : P) : Nat :=
  let cut := (2 ^ pairId i j) ||| (2 ^ pairId i k) ||| (2 ^ pairId j k)
  ps ^^^ (ps &&& cut)

private lemma remains {ps : Nat} {i j k x y : P} (ha : active ps x y = true)
    (hno : ¬ (x ∈ ({i,j,k} : Block) ∧ y ∈ ({i,j,k} : Block))) :
    active (removePairs ps i j k) x y = true := by
  have hn (u v : P) (hu : u ∈ ({i,j,k} : Block)) (hv : v ∈ ({i,j,k} : Block)) :
      pairId u v ≠ pairId x y := by
    intro he
    rcases pairId_eq he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hno ⟨hu,hv⟩
    · exact hno ⟨hv,hu⟩
  have hi : i ∈ ({i,j,k} : Block) := by simp
  have hj : j ∈ ({i,j,k} : Block) := by simp
  have hk : k ∈ ({i,j,k} : Block) := by simp
  simp [active, removePairs, Nat.testBit_xor,
    show ps.testBit (pairId x y) = true from ha,hn i j hi hj,hn i k hi hk,hn j k hj hk]

private lemma active_before {ps : Nat} {i j k x y : P}
    (ha : active (removePairs ps i j k) x y = true) : active ps x y = true := by
  by_contra! hn
  have hn' : ps.testBit (pairId x y) = false := Bool.eq_false_iff.mpr hn
  simp [active, removePairs, Nat.testBit_xor,hn'] at ha

private lemma active_not_both {ps : Nat} {i j k x y : P} (hxy : x ≠ y)
    (ha : active (removePairs ps i j k) x y = true) :
    ¬ (x ∈ ({i,j,k} : Block) ∧ y ∈ ({i,j,k} : Block)) := by
  intro h
  have hkey : pairId x y = pairId i j ∨ pairId x y = pairId i k ∨ pairId x y = pairId j k := by
    simp only [mem_insert,mem_singleton] at h
    rcases h with ⟨rfl | rfl | rfl,rfl | rfl | rfl⟩ <;>
      first | contradiction | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
       exact Or.inr (Or.inr rfl) | exact Or.inl (pairId_comm _ _) |
       exact Or.inr (Or.inl (pairId_comm _ _)) | exact Or.inr (Or.inr (pairId_comm _ _))
  have hb := active_before ha
  change ps.testBit (pairId x y) = true at hb
  simp only [active,removePairs,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_two_pow,hb,Bool.true_and] at ha
  rcases hkey with he | he | he <;> simp [he] at ha

private def Invariant (L : Space) (ps : Nat) (done : List Block) : Prop :=
  (∀ i j, i ≠ j → active ps i j = true → ∀ b ∈ done, ¬ (i ∈ b ∧ j ∈ b)) ∧
  (∀ b ∈ L, b ∈ done ∨ (b.card = 3 ∧ Fits ps b))

private def encode (A : Block) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private lemma encode_bit (A : Block) (j : Nat) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2 ^ a.val ||| encode A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

private def colorMask (a : Block × P) : Nat :=
  encode a.1 <<< (12 * a.2.val)

private lemma colorBit (a : Block × P) (x : P) (hx : x ∈ a.1) :
    (colorMask a).testBit (12*a.2.val+x.val) = true := by
  rw [colorMask,Nat.testBit_shiftLeft]
  have hge : 12 * a.2.val ≤ 12*a.2.val+x.val := Nat.le_add_right _ _
  simp only [hge,decide_true,Bool.true_and,Nat.add_sub_cancel_left]
  exact (encode_bit _ _).mpr ⟨x,hx,rfl⟩

private def paintSafe (acc : Nat) : List (Block × P) → Bool
  | [] => true
  | a::as => (acc &&& colorMask a == 0) && paintSafe (acc ||| colorMask a) as

private lemma painted {xs : List (Block × P)} {acc : Nat}
    (h : paintSafe acc xs = true) :
    (∀ a ∈ xs, acc &&& colorMask a = 0) ∧
      xs.Pairwise (fun a b => a.2 = b.2 → Disjoint a.1 b.1) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [paintSafe,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨ha,hp⟩ := ih h.2
    have noBit (b : Block × P) (hb : b ∈ as) (k : Nat) :
        ((acc.testBit k || (colorMask a).testBit k) && (colorMask b).testBit k) = false := by
      have he := congrArg (fun n => n.testBit k) (ha b hb)
      simpa only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit] using he
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,hp⟩⟩
    · intro b hb
      rcases List.mem_cons.mp hb with hba | hb
      · exact hba.symm ▸ h.1
      · apply Nat.eq_of_testBit_eq
        intro k
        simp only [Nat.testBit_and,Nat.zero_testBit]
        have hh := noBit b hb k
        cases hacc : acc.testBit k <;> cases hbit : (colorMask b).testBit k <;> simp_all
    · intro b hb hc
      rw [disjoint_left]
      intro x hx hy
      have hx' := colorBit a x hx
      have hy' := colorBit b x hy
      rw [← hc] at hy'
      have he := noBit b hb (12*a.2.val+x.val)
      simp [hx',hy'] at he

private def paintCheck (bs : List Block) (cs : List P) : Bool :=
  bs.length == cs.length && paintSafe 0 (bs.zip cs)

private lemma pickZip {α β : Type} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {x : α} (hx : x ∈ xs) :
    ∃ y, (x,y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b,by simp⟩
      · obtain ⟨c,hc⟩ := ih (by simpa using hlen) hx
        exact ⟨c,by simp [hc]⟩

private lemma painted_mem {xs : List (Block × P)}
    (h : xs.Pairwise (fun a b => a.2 = b.2 → Disjoint a.1 b.1))
    {a b : Block × P} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) (hc : a.2 = b.2) :
    Disjoint a.1 b.1 := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with hax | haTail
    · subst a
      rcases List.mem_cons.mp hb with hbx | hbTail
      · exact (hne hbx.symm).elim
      · exact hhead _ hbTail hc
    · rcases List.mem_cons.mp hb with hbx | hbTail
      · subst b
        exact (hhead _ haTail hc.symm).symm
      · exact ih htail haTail hbTail

private lemma paint_sound {L : Space} {bs : List Block} {cs : List P}
    (h : paintCheck bs cs = true) (hsub : ∀ b ∈ L, b ∈ bs) : Colorable L := by
  classical
  simp only [paintCheck, Bool.and_eq_true, beq_iff_eq] at h
  have hp := (painted h.2).2
  have ex (b : Block) (hb : b ∈ L) := pickZip h.1 (hsub b hb)
  let c (b : Block) : P := if hb : b ∈ L then (ex b hb).choose else 0
  refine ⟨c,?_⟩
  intro a ha b hb hne hint he
  have hpa : (a,c a) ∈ bs.zip cs := by simpa [c,ha] using (ex a ha).choose_spec
  have hpb : (b,c b) ∈ bs.zip cs := by simpa [c,hb] using (ex b hb).choose_spec
  have hd : Disjoint a b := painted_mem hp hpa hpb (fun eq => hne (congrArg Prod.fst eq)) he
  obtain ⟨x,hx⟩ := hint
  exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2

private lemma two_force {L : Space} (h : Geometry L)
    {a b e : Block} (ha : a ∈ L) (hb : b ∈ L)
    (he : e.card = 2) (hua : e ⊆ a) (hub : e ⊆ b) : a = b := by
  by_contra hn
  have hle := h.linear a ha b hb hn
  have hl := card_le_card (subset_inter hua hub)
  omega

private lemma triple_of_pair {b : Block} {i j : P} (hb : b.card = 3)
    (hi : i ∈ b) (hj : j ∈ b) (hn : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ b = {i,j,k} := by
  have hs : ({i,j} : Block) ⊆ b := insert_subset hi (singleton_subset_iff.mpr hj)
  have hd : (b \ ({i,j} : Block)).card = 1 := by
    rw [card_sdiff_of_subset hs, card_pair hn, hb]
  obtain ⟨k,hk⟩ := card_eq_one.mp hd
  have hkb : k ∈ b \ ({i,j} : Block) := hk.symm ▸ mem_singleton_self k
  obtain ⟨hkb,hkij⟩ := mem_sdiff.mp hkb
  have hki : k ≠ i := fun h => hkij (by simp [h])
  have hkj : k ≠ j := fun h => hkij (by simp [h])
  refine ⟨k,hki,hkj,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hkb))
  · rw [hb,card_insert_of_notMem (by simp [hn,Ne.symm hki]), card_pair (Ne.symm hkj)]

private lemma step_inv {L : Space} (h : Geometry L) {ps : Nat} {done : List Block}
    (hi : Invariant L ps done) {i j k : P} (hb : ({i,j,k} : Block) ∈ L) :
    Invariant L (removePairs ps i j k) ({i,j,k} :: done) := by
  refine ⟨?_,?_⟩
  · intro x y hxy ha b hbd
    rcases List.mem_cons.mp hbd with rfl | hbd
    · exact active_not_both hxy ha
    · exact hi.1 x y hxy (active_before ha) b hbd
  · intro a ha
    by_cases hab : a = ({i,j,k} : Block)
    · exact Or.inl (by simp [hab])
    rcases hi.2 a ha with hd | ⟨h3,hfit⟩
    · exact Or.inl (List.mem_cons_of_mem _ hd)
    refine Or.inr ⟨h3,?_⟩
    intro x hx y hy hxy
    apply remains (hfit x hx y hy hxy)
    intro hsub
    exact hab (two_force h ha hb (card_pair hxy)
      (insert_subset hx (singleton_subset_iff.mpr hy))
      (insert_subset hsub.1 (singleton_subset_iff.mpr hsub.2)))

/- Each profile uses four high vertices followed by eight low vertices.
   The low row stores four adjacency bits and a degree between zero and seven. -/
private def highs : List (Fin 4) := List.finRange 4

private def hcode (i j : Fin 4) : Nat :=
  let a := min i.val j.val
  let b := max i.val j.val
  if a = 0 then b-1 else if a = 1 then b+1 else 5

private def innerAt (r : Nat) (i j : Fin 4) : Bool :=
  i != j && r.testBit (hcode i j)

private def highD (k : Nat) (i : Fin 4) : Nat :=
  if i.val = 3 then (if k = 2 then 10 else if k = 0 then 8 else 9)
  else if i.val = 2 ∧ k = 3 then 9 else 8

private def rowD (row : Nat) : Nat := row % 8

private def rowAt (row : Nat) (i : Fin 4) : Bool := (row / 8).testBit i.val

private def rowN (row : Nat) : Nat := (highs.filter (rowAt row)).length

private def volMin (a b : Nat) : Nat :=
  2 + (13-a)*(14-b) + (13-b)*(14-a) + 4*(a+b-14)

private def rowOK (k r row : Nat) : Bool :=
  decide (2 * rowD row ≤ 11 + rowN row) &&
    highs.all fun i => if rowAt row i then
      let a := highD k i
      let b := rowD row
      decide (14 ≤ a+b) && decide (volMin a b ≤ 82) &&
      decide ((highs.filter fun j => innerAt r i j && rowAt row j &&
        decide (highD k j < 26-(a+b))).length ≤ 2*(a+b-14))
    else true

private def highEdges : List (Fin 4 × Fin 4) :=
  highs.flatMap fun i => (highs.filter fun j => i < j).map fun j => (i,j)

private def innerN (r : Nat) : Nat :=
  (highEdges.filter fun (i,j) => innerAt r i j).length

private def need (k r : Nat) (xs : List Nat) (i : Fin 4) : Nat :=
  2 * highD k i - (11 + (highs.filter (innerAt r i)).length +
    (xs.filter fun x => rowAt x i).length)

private def buildRows (allow : List Nat) (k r : Nat) :
    Nat → Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, minV, pre =>
    if minV = 0 && highs.all (fun i => need k r pre i == 0) then [pre.reverse] else []
  | n+1, hi, cap, minV, pre =>
    if minV > (n+1) * min 7 hi ||
        (highs.map (need k r pre)).sum > (if hi < 8 then 0 else cap) then []
    else (allow.filter fun x => x ≤ hi && rowN x ≤ cap).flatMap fun x =>
      buildRows allow k r n x (cap-rowN x) (minV-rowD x) (x::pre)

private lemma rowN_sum (xs : List Nat) :
    (highs.map (fun i => (xs.filter fun x => rowAt x i).length)).sum =
      (xs.map rowN).sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have h (i : Fin 4) : ((x::xs).filter fun y => rowAt y i).length =
      (xs.filter fun y => rowAt y i).length + (rowAt x i).toNat := by
      cases hx : rowAt x i <;> simp [hx]
    have hn : rowN x = (rowAt x 0).toNat + (rowAt x 1).toNat +
        (rowAt x 2).toNat + (rowAt x 3).toNat := by
      cases h0 : rowAt x 0 <;> cases h1 : rowAt x 1 <;> cases h2 : rowAt x 2 <;>
        cases h3 : rowAt x 3 <;> simp [rowN,highs,List.finRange_succ,h0,h1,h2,h3]
    simp only [List.map_cons,List.sum_cons,h,hn]
    simp [highs,List.finRange_succ] at ih ⊢
    omega

private lemma sum4_le {f g : Fin 4 → Nat} (h : ∀ i, f i ≤ g i) :
    (highs.map f).sum ≤ (highs.map g).sum := by
  simp [highs,List.finRange_succ]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  omega

private lemma rowVol_le (xs : List Nat) (hi : Nat) (hb : ∀ x ∈ xs, x ≤ hi) :
    (xs.map rowD).sum ≤ xs.length * min 7 hi := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hb x (by simp)
    have hh := ih (fun y hy => hb y (by simp [hy]))
    have h : rowD x ≤ min 7 hi := by
      unfold rowD
      exact le_min (by omega) ((Nat.mod_le _ _).trans hx)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    omega

private lemma in_buildRows {al : List Nat} {k r : Nat} {xs : List Nat}
    (hi cap minV : Nat) (pre : List Nat)
    (hs : xs.Pairwise (· ≥ ·)) (ha : ∀ x ∈ xs, x ∈ al) (hb : ∀ x ∈ xs, x ≤ hi)
    (hc : (xs.map rowN).sum ≤ cap) (hv : minV ≤ (xs.map rowD).sum)
    (hd : ∀ i : Fin 4, need k r pre i ≤ (xs.filter fun x => rowAt x i).length) :
    pre.reverse ++ xs ∈ buildRows al k r xs.length hi cap minV pre := by
  induction xs generalizing hi cap minV pre with
  | nil =>
    have hzero : minV = 0 := by simpa using hv
    have hneed (i : Fin 4) : need k r pre i = 0 := by simpa using hd i
    simp [buildRows,hzero,hneed]
  | cons x xs ih =>
    have hdSum := sum4_le hd
    rw [rowN_sum] at hdSum
    have hpre : (highs.map (need k r pre)).sum ≤ (if hi < 8 then 0 else cap) := by
      split
      · rename_i hlo
        have hz : (List.map rowN (x::xs)).sum = 0 := by
          have hh (y : Nat) (hy : y ∈ x::xs) : rowN y = 0 := by
            have h8 := hb y hy
            have hdiv : y / 8 = 0 := by omega
            simp [rowN,rowAt,hdiv]
          have ht : (x::xs).map rowN = (x::xs).map (fun _ => 0) :=
            List.map_congr_left hh
          rw [ht]
          simp
        omega
      · exact hdSum.trans hc
    have hvol := hv.trans (rowVol_le (x::xs) hi hb)
    have hx : x ∈ al := ha _ (by simp)
    have hxhi := hb x (by simp)
    have hxc : rowN x ≤ cap := by simp at hc; omega
    have hd' (i : Fin 4) : need k r (x::pre) i ≤ (xs.filter fun y => rowAt y i).length := by
      have hf := hd i
      by_cases hx : rowAt x i = true <;> simp [need,hx] at hf ⊢ <;> omega
    have hsub := ih x (cap-rowN x) (minV-rowD x) (x::pre)
      (List.pairwise_cons.mp hs).2 (fun y hy => ha y (by simp [hy]))
      (List.pairwise_cons.mp hs).1 (by simp at hc; omega) (by simp at hv; omega) hd'
    have hm : x ∈ al.filter (fun x => decide (x ≤ hi) && decide (rowN x ≤ cap)) := by
      simp [hx,hxhi,hxc]
    change minV ≤ (xs.length+1) * min 7 hi at hvol
    simp only [List.length_cons,buildRows,not_lt.mpr hvol,not_lt.mpr hpre,
      decide_false,Bool.false_or,Bool.false_eq_true,if_false,List.mem_flatMap]
    exact ⟨x,hm,by simpa using hsub⟩

private def highKey (k r : Nat) (i : Fin 4) : Nat :=
  16 * highD k i + (highs.filter (innerAt r i)).length

private def highOrderOK (k r : Nat) : Bool :=
  highEdges.all (fun (i,j) => highKey k r i ≤ highKey k r j)

private def canonicalHigh (k r : Nat) : Bool :=
  !((k == 0 && (r == 12 || r == 18 || r == 45 || r == 51)) ||
    (k == 1 && (r == 30 || r == 45)))

private def profileRows (k r : Nat) : List (List Nat) :=
  if highOrderOK k r && canonicalHigh k r then
    buildRows ((List.range 128).filter (rowOK k r)) k r 8 127 (18-innerN r)
      (77 - (highs.map (highD k)).sum) []
  else []

private def lowRow (xs : List Nat) (i : P) : Nat := xs[i.val-4]?.getD 0

private def adjAt (r : Nat) (xs : List Nat) (i j : P) : Bool :=
  if hi : i.val < 4 then
    if hj : j.val < 4 then innerAt r ⟨i.val,hi⟩ ⟨j.val,hj⟩
    else rowAt (lowRow xs j) ⟨i.val,hi⟩
  else if hj : j.val < 4 then rowAt (lowRow xs i) ⟨j.val,hj⟩ else false

private def degAt (k : Nat) (xs : List Nat) (i : P) : Nat :=
  if h : i.val < 4 then highD k ⟨i.val,h⟩ else rowD (lowRow xs i)

private def ePairs (r : Nat) (xs : List Nat) : List (P × P) :=
  edges.filter fun p => adjAt r xs p.1 p.2

private def commonOK (k r : Nat) (xs : List Nat) : Bool :=
  (ePairs r xs).all fun (i,j) =>
    let d := degAt k xs i + degAt k xs j
    decide ((points.filter fun w => adjAt r xs i w && adjAt r xs j w &&
      decide (degAt k xs w < 26-d)).length ≤ 2*(d-14))

private def highPairDegree (r : Nat) (xs : List Nat) (i : Fin 4) : Nat :=
  (highs.filter (innerAt r i)).length + (xs.filter fun x => rowAt x i).length

private def highPairsOrdered (k r : Nat) (xs : List Nat) : Bool :=
  if (k = 0 ∧ (r = 30 ∨ r = 33)) ∨ (k = 1 ∧ r = 51) then true else highEdges.all fun (i,j) =>
    if highKey k r i = highKey k r j then decide (highPairDegree r xs i ≤ highPairDegree r xs j)
    else true

private def weight (d : Nat) : Nat :=
  if d = 7 then 256 else if d = 6 then 16 else if d = 5 then 1 else 0

private def profileWeight (k r : Nat) (xs : List Nat) (i : Fin 4) : Nat :=
  (points.map fun j => if adjAt r xs ⟨i.val,by omega⟩ j then weight (degAt k xs j) else 0).sum

private def weightsOK (k r : Nat) (xs : List Nat) : Bool :=
  if k = 3 ∧ r = 63 ∧ highPairDegree r xs 2 = highPairDegree r xs 3 then
    decide (profileWeight k r xs 2 ≤ profileWeight k r xs 3)
  else true

private def profiles (k r : Nat) : List (List Nat) :=
  (profileRows k r).filter fun xs => (ePairs r xs).length ≥ 16 && highPairsOrdered k r xs && commonOK k r xs && weightsOK k r xs

private def chooseRows {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, x::xs => ((chooseRows n xs).map (x::·)) ++ chooseRows (n+1) xs

private lemma chooseRows_filter {α : Type} (p : α → Bool) (xs : List α) :
    xs.filter p ∈ chooseRows (xs.filter p).length xs := by
  induction xs with
  | nil => simp [chooseRows]
  | cons x xs ih =>
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx,List.length_cons,chooseRows]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · rw [List.filter_cons_of_neg hx]
      cases h : (xs.filter p).length with
      | zero => simp [chooseRows,List.eq_nil_of_length_eq_zero h]
      | succ n =>
        rw [chooseRows]
        exact List.mem_append_right _ (h ▸ ih)

private def decode (m : Nat) : Block := univ.filter (fun i => m.testBit i.val = true)

private lemma decode_encode (A : Block) : decode (encode A) = A := by
  ext i
  simp only [decode,mem_filter,mem_univ,true_and,encode_bit]
  exact ⟨fun ⟨x,hx,he⟩ => Fin.ext he ▸ hx,fun hi => ⟨i,hi,rfl⟩⟩

private lemma encode_lt (A : Block) : encode A < 4096 := by
  change encode A < 2 ^ 12
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  apply Bool.eq_false_iff.mpr
  rintro he
  rcases (encode_bit _ _).mp he with ⟨i,_,ri⟩
  have := i.isLt
  omega

private def pairBits (es : List (P × P)) : Nat :=
  es.foldr (fun (i,j) acc => (2 ^ pairId i j) ||| acc) 0

private def fullPairs : Nat := pairBits edges

private def blockBits (m : Nat) : Nat :=
  pairBits (edges.filter fun (i,j) => m.testBit i.val && m.testBit j.val)

private def clearPairs (ps cut : Nat) : Nat := ps ^^^ (ps &&& cut)

private def colorOrder (bs : List Block) : List Block :=
  ([4,3,2].flatMap fun n => bs.filter fun b => b.card == n) ++
    bs.filter (fun b => b.card < 2 || 4 < b.card)

private def greedy (bs : List Block) : Bool :=
  let bs := colorOrder bs
  let rec go (masks : List Nat) (bs : List Block) : List P :=
    match bs with
    | [] => []
    | b::tail =>
      let m := encode b
      match points.find? (fun i => masks[i.val]!.land m == 0) with
      | none => []
      | some i => i :: go (masks.modify i.val (· ||| m)) tail
  paintCheck bs (go (List.replicate 12 0) bs)

private lemma greedy_sound {bs : List Block} {L : Space} (h : greedy bs = true)
    (hL : ∀ b ∈ L, b ∈ bs) : Colorable L := by
  apply paint_sound h
  intro b hb
  have hb' := hL b hb
  by_cases hin : 2 ≤ b.card ∧ b.card ≤ 4
  · apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨b.card,?_,by simp [hb']⟩
    obtain ⟨hlo,hhi⟩ := hin
    interval_cases b.card <;> simp
  · apply List.mem_append_right
    exact List.mem_filter.mpr ⟨hb',by simp; omega⟩

private def bestPair (ps : Nat) : List (P × P) → Option (P × P)
  | [] => none
  | a::as => match bestPair ps as with
    | none => some a
    | some b => if (candidates ps a.1 a.2).length ≤ (candidates ps b.1 b.2).length then
        some a else some b

private def openPairs (ps : Nat) : List (P × P) :=
  edges.filter fun (i,j) => active ps i j

private def forced (ps : Nat) (p : P × P) : Bool :=
  decide ((candidates ps p.1 p.2).length ≤ 1)

private def firstPairAuto (ps : Nat) : Option (P × P) :=
  match (openPairs ps).find? (forced ps) with
  | some p => some p
  | none => bestPair ps (openPairs ps)


/- The table supplies candidate pairs for common search states. The search
   checks that each supplied pair is ordered and still uncovered. -/
private inductive PairHints where
  | empty
  | node (state edge : Nat) (left right : PairHints)

private def PairHints.get? (s : Nat) : PairHints → Option Nat
  | .empty => none
  | .node key edge left right =>
    if s = key then some edge else if s < key then PairHints.get? s left else PairHints.get? s right
set_option maxRecDepth 6000 in
private def pairHintsPart0 : PairHints :=
(.node 49530296030553057137266786304 54
(.node 29718420879597372514999730176 53
(.node 24765451132418342143863554048 55
(.node 14859512745054077008513859584 53
(.node 14859512376056145139539640320 55
(.node 14859512154605144262477611008 54
(.node 14859512080836182366148886528 55
.empty
.empty)
.empty)
(.node 14859512671285115112185135104 53
(.node 14859512449825107035868364800 54
.empty
.empty)
.empty))
(.node 24765450246758453823691292672 55
(.node 14869186586581211771572322304 71
(.node 14864349702711132537462194176 70
.empty
.empty)
.empty)
(.node 24765450320527415720020017152 54
.empty
.empty)))
(.node 29718419624939552325853249536 55
(.node 24765451501416274012837773312 53
(.node 24765451427647312116509048832 53
(.node 24765451206187304040192278528 54
.empty
.empty)
.empty)
(.node 24775125342943408775896236032 71
(.node 24767870017138289924731043840 69
.empty
.empty)
.empty))
(.node 29718420289148439768963481600 54
(.node 29718420215379477872634757120 55
(.node 29718419698708514222181974016 54
.empty
.empty)
.empty)
(.node 29718420805828410618671005696 53
.empty
.empty))))
(.node 34679854878374114768711581696 56
(.node 34676226035168165001869393920 59
(.node 34666554628016772817658839040 70
(.node 29728094721124507278058192896 71
(.node 29719630174351868618365468672 68
.empty
.empty)
.empty)
(.node 34670181405691789487296741376 68
(.node 34668972479800117264084107264 69
.empty
.empty)
.empty))
(.node 34678645657406594960184049664 57
(.node 34678643886951509448294662144 59
(.node 34676227215471555343128985600 58
.empty
.empty)
.empty)
(.node 34679852812843181671507296256 59
.empty
.empty)))
(.node 44577328940371706125156876288 53
(.node 44577328645142736152511381504 55
(.node 44577326652371958635104829440 54
(.node 44577326578602996738776104960 55
.empty
.empty)
.empty)
(.node 44577328718911698048840105984 54
.empty
.empty))
(.node 44582165971797723550433935360 70
(.node 44579747529862683933378871296 69
(.node 44577329014140668021485600768 53
.empty
.empty)
.empty)
(.node 49530295956784095240938061824 55
.empty
.empty)))))
(.node 59435628995533628745267809472 6
(.node 54482058918416183495944568832 68
(.node 49535135349978822052595892224 70
(.node 49530298318552804627318833152 53
(.node 49530297801872833777611309056 54
(.node 49530297728103871881282584576 55
.empty
.empty)
.empty)
(.node 49531507687076262627013296128 68
(.node 49530298392321766523647557632 53
.empty
.empty)
.empty))
(.node 54478432140759181224816148480 58
(.node 54478430960455790883556556800 59
(.node 54473596437174477933456130048 71
.empty
.empty)
.empty)
(.node 54480849992524511272731934720 69
.empty
.empty)))
(.node 59425957588976711766617621632 7
(.node 54486894622000886787304587264 58
(.node 54485686286260909734721748992 57
(.node 54485685696109214564091953152 58
.empty
.empty)
.empty)
(.node 59425957588976711711870157952 7
(.node 54486895507228429543249281024 56
.empty
.empty)
.empty))
(.node 59430793292255170283316447360 7
(.node 59430793292255170228568983680 7
(.node 59425957588976711766622339072 19
.empty
.empty)
.empty)
(.node 59430793292255170283325358080 19
.empty
.empty))))
(.node 59436237148683963527971471360 53
(.node 59436234713146292245261975552 55
(.node 59435628995533628800028639232 18
(.node 59435628995533628800015273152 6
(.node 59435628995533628745268858306 8
.empty
.empty)
.empty)
(.node 59435628995533628804324671488 20
(.node 59435628995533628804310240708 8
.empty
.empty)
.empty))
(.node 59436235967795105235153715200 54
(.node 59436235894026143338824990720 55
(.node 59436234786915254141590700032 54
.empty
.empty)
.empty)
(.node 59436237074915001631642746880 53
.empty
.empty)))
(.node 64381953045338033782714793984 57
(.node 64379535193536674937780043776 71
(.node 59438655664405979439864741888 69
(.node 59437446443438459631337209856 68
.empty
.empty)
.empty)
(.node 64381951274882948270825406464 59
.empty
.empty))
(.node 64386788748904722675565330432 57
(.node 64386788158753027504935534592 58
(.node 64384370897103363830630580224 70
.empty
.empty)
.empty)
(.node 64387997674778380500268482560 68
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart1 : PairHints :=
(.node 74295145283227514187743252096 9
(.node 69343385126086010680332799496 44
(.node 69342175905055414082433715840 9
(.node 69338548315966606198569959424 58
(.node 69333711432096526964459831296 59
(.node 69332504571717773439942000640 71
(.node 64390415821655586930518130688 56
.empty
.empty)
.empty)
(.node 69337340275284462332792537088 70
(.node 69333713497627460061664116736 56
.empty
.empty)
.empty))
(.node 69340966757901645815625023488 57
(.node 69339758127067806779217805312 69
(.node 69338549201194148954514653184 56
.empty
.empty)
.empty)
(.node 69340967052977493400939921408 56
.empty
.empty)))
(.node 69342780736990201258347892228 32
(.node 69342175905055414088741457796 8
(.node 69342175905055414084446490240 9
(.node 69342175905055414082434764674 8
.empty
.empty)
.empty)
(.node 69342780736990201258347875848 44
(.node 69342175905055414088743013896 9
.empty
.empty)
.empty))
(.node 69343385052317048784004091396 32
(.node 69343385052317048784004075016 44
(.node 69342780736990201258482077186 20
.empty
.empty)
.empty)
(.node 69343385052317048784138276354 20
.empty
.empty))))
(.node 74294540894131722357944373128 8
(.node 74294540672716741479660310284 56
(.node 74293936062196935188339511176 8
(.node 69343385126086010680467000834 20
(.node 69343385126086010680332815876 32
.empty
.empty)
.empty)
(.node 74293936062196935188473712514 32
(.node 74293936062196935188339527556 20
.empty
.empty)
.empty))
(.node 74294540894131704765758328448 9
(.node 74294540672716741479794511622 56
(.node 74294540672716741479794495242 56
.empty
.empty)
.empty)
(.node 74294540894131722353649421952 9
.empty
.empty)))
(.node 74295145209458569879305621120 9
(.node 74294540894131722358078574466 8
(.node 74294540894131722358077525632 9
(.node 74294540894131722357944389508 8
.empty
.empty)
.empty)
(.node 74295145209458552291414527616 9
.empty
.empty))
(.node 74295145209458569883733724800 9
(.node 74295145209458569883600588676 8
(.node 74295145209458569883600572296 8
.empty
.empty)
.empty)
(.node 74295145209458569883734773634 8
.empty
.empty)))))
(.node 40579678115364016102312857567232 53
(.node 74295145357041529671457476358 8
(.node 74295145357041512079271415298 9
(.node 74295145283227531779929313156 8
(.node 74295145283227531779929296776 8
(.node 74295145283227531775634345600 9
.empty
.empty)
.empty)
(.node 74295145283227531780063498114 8
(.node 74295145283227531780062449280 9
.empty
.empty)
.empty))
(.node 74295145357041529671456427524 9
(.node 74295145357041529671456411144 9
(.node 74295145357041529667162508802 9
.empty
.empty)
.empty)
(.node 74295145357041529671457459978 8
.empty
.empty)))
(.node 40579677510753451277615301132288 54
(.node 40574726959595916347439717548032 54
(.node 74295145357050528076766646064 20
(.node 74295145357050528073546207024 32
.empty
.empty)
.empty)
(.node 40574726959891145317412363042816 53
(.node 40574726959743526328826412924928 54
.empty
.empty)
.empty))
(.node 40579678115216397113726907449344 54
(.node 40579677511048680247587946627072 53
(.node 40579677510974866249695344197632 55
.empty
.empty)
.empty)
(.node 40579678115290202104420255137792 55
.empty
.empty))))
(.node 40619307309670353555859775160320 35
(.node 40619297638263796638790944030720 32
(.node 40599495433338509065672930099200 44
(.node 40599495433338509012909256867840 32
(.node 40599490596158770452542529732608 82
.empty
.empty)
.empty)
(.node 40599495434518812456014189690880 44
(.node 40599495434518812403250516459520 32
.empty
.empty)
.empty))
(.node 40619297639444100081895876853760 44
(.node 40619297639444100029132203622400 32
(.node 40619297638263796691554617262080 44
.empty
.empty)
.empty)
(.node 40619302472490614995457614544896 83
.empty
.empty)))
(.node 40639109514595641384003283451904 47
(.node 40619307310850657144064809369600 47
(.node 40619307310850656946201034752000 35
(.node 40619307309670353753723549777920 47
.empty
.empty)
.empty)
(.node 40639109514595641181742536065024 35
.empty
.empty))
(.node 40639114350298919640277488500736 34
(.node 40639109515775944774344543043584 47
(.node 40639109515775944572083795656704 35
.empty
.empty)
.empty)
(.node 40639114350298919917286772965376 46
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart2 : PairHints :=
(.node 121709321970284460016522825302016 82
(.node 81194020367652019817532650160128 44
(.node 81164309804052407110795737956352 81
(.node 81154402657034425179406094827520 55
(.node 81149452105803085258537163554816 54
(.node 81149452105655475277150468177920 54
(.node 40639114351479223307628032557056 46
.empty
.empty)
.empty)
(.node 81154402656813010207326051762176 54
(.node 81149452105950704247123113672704 53
.empty
.empty)
.empty))
(.node 81154403261349761034131005767680 55
(.node 81154403261275956043437658079232 54
(.node 81154402657108239177298697256960 53
.empty
.empty)
.empty)
(.node 81154403261423575032023608197120 53
.empty
.empty)))
(.node 81189064980643064934736712433664 68
(.node 81164317060264088290770664030208 32
(.node 81164317058493633293198230028288 44
(.node 81164317058493633205258774642688 32
.empty
.empty)
.empty)
(.node 81189064976659540992334961311744 56
(.node 81164317060264088378710119415808 44
.empty
.empty)
.empty))
(.node 81194020365881564732020760772608 44
(.node 81194020365881564644081305387008 32
(.node 81189075858319110319785109356544 67
.empty
.empty)
.empty)
(.node 81194020367652019729593194774528 32
.empty
.empty))))
(.node 81203933557602404880369351393280 45
(.node 81203931139750765374092053839872 35
(.node 81194030037288121794189693288448 47
(.node 81194030037288121561150136516608 35
(.node 81194027618550173925168365174784 83
.empty
.empty)
.empty)
(.node 81194030039058576879701582675968 47
(.node 81194030039058576646662025904128 35
.empty
.empty)
.empty))
(.node 81203931141521220697040472768512 47
(.node 81203931141521220459603943227392 35
(.node 81203931139750765611528583380992 47
.empty
.empty)
.empty)
(.node 81203933557602404603360066928640 33
.empty
.empty)))
(.node 121694457621910022772381926296328 9
(.node 121694457621910022737197554208008 10
(.node 81203933559372859965881240780800 45
(.node 81203933559372859688871956316160 33
.empty
.empty)
.empty)
(.node 121694457621910022737197567868928 22
.empty
.empty))
(.node 121699420871512137795907291709440 33
(.node 121699420871512137795843419668480 21
(.node 121694457621910022772381937860608 21
.empty
.empty)
.empty)
(.node 121704370210053396411139569483776 68
.empty
.empty)))))
(.node 121758839574954928231901994942464 71
(.node 121729128407482998853745537712128 66
(.node 121729124175283534618699350671360 94
(.node 121724177252010128068845043187712 67
(.node 121719225491189038869080723947520 81
(.node 121714273730957975263697468129280 68
.empty
.empty)
.empty)
(.node 121729123570525341798216589377536 67
(.node 121729122966210005943491678437376 68
.empty
.empty)
.empty))
(.node 121729126593725469658316405735424 93
(.node 121729125988967276837833644441600 67
(.node 121729125384651940983108733501440 68
.empty
.empty)
.empty)
(.node 121729127803167662999020626771968 66
.empty
.empty)))
(.node 121729136267566996793079464198144 71
(.node 121729129012167377676335696576512 55
(.node 121729129012093572685642348888064 54
(.node 121729129011945962704255653511168 54
.empty
.empty)
.empty)
(.node 121729133849125061753462409134080 71
(.node 121729129012241191674228299005952 53
.empty
.empty)
.empty))
(.node 121748936054050349379344096296960 71
(.node 121739025281362731062069175517184 33
(.node 121739025281362731062005303476224 21
.empty
.empty)
.empty)
(.node 121748940888573036217143383818240 70
.empty
.empty))))
(.node 162298902397922203117958664814592 54
(.node 121768752767266784577501330014208 23
(.node 121768752764905601613075783352320 20
(.node 121768752764905601336066498887680 20
(.node 121758846826738958488600926224384 69
.empty
.empty)
.empty)
(.node 121768752764905745728263857111040 20
(.node 121768752764905745451254572646400 20
.empty
.empty)
.empty))
(.node 121768752767266928969698688237568 23
(.node 121768752767266928692689403772928 23
(.node 121768752767266784854510614478848 23
.empty
.empty)
.empty)
(.node 162298902397774593136571969437696 54
.empty
.empty)))
(.node 162303853553395073902859159339008 54
(.node 162303852949153543038827596087296 55
(.node 162303852948932128066747553021952 54
(.node 162298902398069822106544614932480 53
.empty
.empty)
.empty)
(.node 162303852949227357036720198516736 53
.empty
.empty))
(.node 162313760096171524970217239216128 81
(.node 162303853553542692891445109456896 53
(.node 162303853553468878893552507027456 55
.empty
.empty)
.empty)
(.node 162313762514909472606180756946944 32
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart3 : PairHints :=
(.node 202878569025760589578403980509184 67
(.node 162333571973979829892046397636608 45
(.node 162323668453075394877656552964096 34
(.node 162323663617372116419121600528384 32
(.node 162318708226969501146640665280512 56
(.node 162313762515499624459642406436864 44
(.node 162313762515499624301351386742784 32
.empty
.empty)
.empty)
(.node 162318714274106383636291525804032 67
(.node 162318708230953025089042416402432 68
.empty
.empty)
.empty))
(.node 162323663617962268272583250018304 44
(.node 162323663617962268114292230324224 32
(.node 162323663617372116577412620222464 44
.empty
.empty)
.empty)
(.node 162323666034337447241674781622272 82
.empty
.empty)))
(.node 162333569556128190385769100083200 34
(.node 162323668453665546805866739531776 46
(.node 162323668453665546572827182759936 34
(.node 162323668453075395110696109735936 46
.empty
.empty)
.empty)
(.node 162333569555538038928034999828480 46
(.node 162333569555538038690598470287360 34
.empty
.empty)
.empty))
(.node 162333571973389678196875767840768 45
(.node 162333571973389677919866483376128 33
(.node 162333569556128190623205629624320 46
.empty
.empty)
.empty)
(.node 162333571973979829615037113171968 33
.empty
.empty))))
(.node 202848856654750550863037214752768 23
(.node 202829054449825245222811765571584 35
(.node 202824096036516704468170931439368 9
(.node 202824096036516704362617828835328 22
(.node 202824096036516704362617815174408 10
.empty
.empty)
.empty)
(.node 202829054449825245222757018107904 23
(.node 202824096036516704468170938810368 21
.empty
.empty)
.empty))
(.node 202834013460363356565445273452544 68
(.node 202829054450415541033179598028800 33
(.node 202829054450415541033115725987840 21
.empty
.empty)
.empty)
(.node 202838965220594420170828529270784 83
.empty
.empty)))
(.node 202858772262551151828534002974720 70
(.node 202848856655340846673459794673664 33
(.node 202848856655340846673395922632704 21
(.node 202848856654750550863091962216448 35
.empty
.empty)
.empty)
(.node 202858767428028464990734715453440 71
.empty
.empty))
(.node 202873627544129245928266544447488 67
(.node 202868675783308156728502225207296 81
(.node 202863724023077093123118969389056 68
.empty
.empty)
.empty)
(.node 202878568421445253723679069569024 68
.empty
.empty)))))
(.node 202898391181873178319923467911168 22
(.node 202878579304360309533649800265728 53
(.node 202878578095286780858442128031744 66
(.node 202878575676771058842530234761216 68
(.node 202878574467476439454415690137600 70
(.node 202878569630518782398886741803008 95
.empty
.empty)
.empty)
(.node 202878576885844587517737906995200 93
(.node 202878576281086394697255145701376 67
.empty
.empty)
.empty))
(.node 202878579304212690545063850147840 54
(.node 202878579304065080563677154770944 54
(.node 202878578699602116713167038971904 66
.empty
.empty)
.empty)
(.node 202878579304286495535757197836288 55
.empty
.empty)))
(.node 202898391180692586422196767817728 20
(.node 202888485242526231805107342671872 69
(.node 202888482825264888386207698911232 70
(.node 202878581722802244573266855329792 70
.empty
.empty)
.empty)
(.node 202898386343808284146864356327424 43
(.node 202898381509285597309065068806144 43
.empty
.empty)
.empty))
(.node 202898391180693019044770273558528 20
(.node 202898391180693018767760989093888 20
(.node 202898391180692586699206052282368 20
.empty
.empty)
.empty)
(.node 202898391181873178042914183446528 22
.empty
.empty))))
(.node 243388920079523323545883728151808 8
(.node 202898391181873754780675771336720 4
(.node 202898391181873610665487689187328 22
(.node 202898391181873610388478413113346 1
(.node 202898391181873610388478404722688 22
.empty
.empty)
.empty)
(.node 202898391181873754503666486872080 4
(.node 202898391181873610665487697577986 1
.empty
.empty)
.empty))
(.node 243388915243820045280881061922568 9
(.node 243388915243820045210512329310208 21
(.node 243388915243820045210512317745928 9
.empty
.empty)
.empty)
(.node 243388915243820045280881069293568 21
.empty
.empty)))
(.node 243388924915226602004457330835456 20
(.node 243388924915226602004400426977536 8
(.node 243388920079523323545940627816448 20
(.node 243388920079523323545940622574848 8
.empty
.empty)
.empty)
(.node 243388924915226602004457321400576 8
.empty
.empty))
(.node 243388929750929880462974020226368 6
(.node 243388929750929880462917126327746 7
(.node 243388929750929880462917125803328 6
.empty
.empty)
.empty)
(.node 243388929750929880462974034116608 18
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart4 : PairHints :=
(.node 243448346643125736366219036983296 66
(.node 243428540205410526565345871790080 55
(.node 243408722284448611171823383479552 8
(.node 243403772341149312858373816582144 23
(.node 243393871238686651031080623144960 35
(.node 243393871238686651031034463518720 23
(.node 243388929750929880462976182140928 19
.empty
.empty)
.empty)
(.node 243393871239867242651815751188480 34
(.node 243393871239867242651751879147520 22
.empty
.empty)
.empty))
(.node 243403772342329904479155104251904 34
(.node 243403772342329904479091232210944 22
(.node 243403772341149312858419976208384 35
.empty
.empty)
.empty)
(.node 243408722284448611171765415576832 8
.empty
.empty)))
(.node 243423586635922101648987923677184 71
(.node 243408728333062205964832538099712 67
(.node 243408728329078682022430786977792 55
(.node 243408722284448611171823388721152 20
.empty
.empty)
.empty)
(.node 243413690366653979100539279900672 83
(.node 243408738606422915495156024082432 68
.empty
.empty)
.empty))
(.node 243428529325077177256221769468160 8
(.node 243428529325077177256163801565440 8
(.node 243423593887706131905686854959104 69
.empty
.empty)
.empty)
(.node 243428529325077177256221778903040 20
.empty
.empty))))
(.node 243448336365705743340621243629568 18
(.node 243448336365705743340562187554176 7
(.node 243433497408463136805655077191680 82
(.node 243428545648232073200271821373440 68
(.node 243428540209394050507747622912000 67
.empty
.empty)
.empty)
(.node 243443400929515289610802652250112 69
(.node 243443398512253946191903008489472 70
.empty
.empty)
.empty))
(.node 243448336365705743340620169609216 19
(.node 243448336365705743340620155456896 7
(.node 243448336365705743340562187816386 6
.empty
.empty)
.empty)
(.node 243448336365705743340621229198788 6
.empty
.empty)))
(.node 243448342412844571385252057972736 67
(.node 243448341809857076844661064073216 56
(.node 243448341808603049528419749462016 66
(.node 243448341808529235530527147032576 68
.empty
.empty)
.empty)
(.node 243448341809930890842553666502656 54
.empty
.empty))
(.node 243448342414393764621071234891776 54
(.node 243448342414319950623178632462336 55
(.node 243448342412918385383144660402176 66
.empty
.empty)
.empty)
(.node 243448346643051922368326434553856 68
.empty
.empty)))))
(.node 243453299613462211407831602561024 94
(.node 243448352688713425620050720587776 56
(.node 243448347250096754849211782004736 54
(.node 243448347247367258223051345494016 67
(.node 243448346645633881070694213615616 54
(.node 243448346645560067072801611186176 56
.empty
.empty)
.empty)
(.node 243448347250022940851319179575296 55
(.node 243448347247441072220943947923456 66
.empty
.empty)
.empty))
(.node 243448352687680660153502118445056 55
(.node 243448352687606936227602063425536 53
(.node 243448352687533122229709460996096 56
.empty
.empty)
.empty)
(.node 243448352687754474151394720874496 53
.empty
.empty)))
(.node 243453294171820148508114731139072 67
(.node 243448352688934777541735980466176 53
(.node 243448352688860963543843378036736 55
(.node 243448352688787239617943323017216 53
.empty
.empty)
.empty)
(.node 243453293567504812653389820198912 68
(.node 243448352690188804857977295077376 67
.empty
.empty)
.empty))
(.node 243453298404388682732623930327040 68
(.node 243453297195094063344509385703424 69
(.node 243453294776578341328597492432896 95
.empty
.empty)
.empty)
(.node 243453299008704018587348841267200 67
.empty
.empty))))
(.node 243458257418986185929782105493384 70
(.node 243453304450346054465467948466176 55
(.node 243453303845661675642877789601792 66
(.node 243453303241346339788152878661632 66
(.node 243453302031977933423743495831552 69
.empty
.empty)
.empty)
(.node 243453304450272249474774600777728 54
(.node 243453304450124639493387905400832 54
.empty
.empty)
.empty))
(.node 243458241099595290467839275208580 58
(.node 243458241099595290467839275192200 58
(.node 243453304450419868463360550895616 53
.empty
.empty)
.empty)
(.node 243458241099595290467839409393538 58
.empty
.empty)))
(.node 243458258624740030254861826658178 58
(.node 243458258624740030254861692456840 58
(.node 243458257418986185929782239694722 70
(.node 243458257418986185929782105509764 70
.empty
.empty)
.empty)
(.node 243458258624740030254861692473220 58
.empty
.empty))
(.node 243463193463846406914779402211202 58
(.node 243463193463846406914779268026244 58
(.node 243463193463846406914779268009864 58
.empty
.empty)
.empty)
(.node 243463200717179233967318277029888 43
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart5 : PairHints :=
(.node 283958702536428815938669478022864 34
(.node 283953745335957227651954003410944 45
(.node 243463210388586799541202275271696 4
(.node 243463209784714185755284990463634 46
(.node 243463209176045139137626952454024 58
(.node 243463207970143855774365875437568 43
(.node 243463207968963264224017208311808 43
.empty
.empty)
.empty)
(.node 243463209176045139137627086655362 58
(.node 243463209176045139137626952470404 58
.empty
.empty)
.empty))
(.node 243463210388586511310826123558912 20
(.node 243463210388586223357459260506112 20
(.node 243463210388586223080449976041472 20
.empty
.empty)
.empty)
(.node 243463210388586511587835408023552 20
.empty
.empty)))
(.node 243463210389176086756346397593222 46
(.node 243463210388586799818211559736336 4
(.node 243463210388586799541202283662354 1
(.node 243463210388586799541202279467024 4
.empty
.empty)
.empty)
(.node 243463210388586799818211568126994 1
(.node 243463210388586799818211563931664 4
.empty
.empty)
.empty))
(.node 283953738082402742309743182741504 45
(.node 243463210389177095628570276006930 21
(.node 243463210389177095351560991542290 21
.empty
.empty)
.empty)
(.node 283953740500254237423813456297984 45
.empty
.empty))))
(.node 283953752589438979842650884542338 7
(.node 283953750171660794340882287427584 30
(.node 283953750171660506110470706692096 18
(.node 283953747753809299226812013871104 30
(.node 283953747753809299226776589041664 18
.empty
.empty)
.empty)
(.node 283953750171660794340846862598144 18
(.node 283953750171660506110488955846656 30
.empty
.empty)
.empty))
(.node 283953751985197485033811061771778 19
(.node 283953751985197485033810927586820 31
(.node 283953751985197485033810927570440 43
.empty
.empty)
.empty)
(.node 283953752589438979842650884017920 9
.empty
.empty)))
(.node 283953753193828147736061494726148 31
(.node 283953752589438979842657192791560 9
(.node 283953752589438979842657191235460 7
(.node 283953752589438979842655043751680 9
.empty
.empty)
.empty)
(.node 283953753193828147736061494709768 43
.empty
.empty))
(.node 283953753194049454621750480899588 31
(.node 283953753194049454621750480883208 43
(.node 283953753193828147736061628911106 19
.empty
.empty)
.empty)
(.node 283953753194049454621750615084546 19
.empty
.empty)))))
(.node 283958704954206596142850077380488 7
(.node 283958704349596121363756789288840 7
(.node 283958703745354626554908376600320 9
(.node 283958703744985601592645678812938 55
(.node 283958703744985601592645544627980 55
(.node 283958702536428815938681823039184 22
.empty
.empty)
.empty)
(.node 283958703745354626546114431045376 9
(.node 283958703744985601592645678829318 55
.empty
.empty)
.empty))
(.node 283958703745354626554910657744640 9
(.node 283958703745354626554910524084100 7
(.node 283958703745354626554910524067720 7
.empty
.empty)
.empty)
(.node 283958703745354626554910658269058 7
.empty
.empty)))
(.node 283958704953985289257161091223428 7
(.node 283958704953985289248364998184704 9
(.node 283958704349596121363756923490178 31
(.node 283958704349596121363756789305220 19
.empty
.empty)
.empty)
(.node 283958704953985289257161091207048 7
(.node 283958704953985289257158943739648 9
.empty
.empty)
.empty))
(.node 283958704954206596134053984358144 9
(.node 283958704953985289257161225408386 7
(.node 283958704953985289257161224883968 9
.empty
.empty)
.empty)
(.node 283958704954206596142847929913088 9
.empty
.empty))))
(.node 283988405843225442549658984382464 44
(.node 283958704954280455167940175400512 9
(.node 283958704954206596142850211581826 7
(.node 283958704954206596142850211057408 9
(.node 283958704954206596142850077396868 7
.empty
.empty)
.empty)
(.node 283958704954280455167940174810832 21
(.node 283958704954280455167937491111632 33
.empty
.empty)
.empty))
(.node 283988405841454555224135983693824 44
(.node 283978493256484651946858912940032 45
(.node 283968589736170513019847795802112 45
.empty
.empty)
.empty)
(.node 283988405842635146774484650819584 44
.empty
.empty)))
(.node 283988415512861112035616267436032 18
(.node 283988413095009472806357915664384 44
(.node 283988410678338425303370093821952 44
(.node 283988410677157833612283938340864 44
.empty
.empty)
.empty)
(.node 283988413096780360342987148886016 44
.empty
.empty))
(.node 283988415512861112176353764212736 15
(.node 283988415512861112141169389993984 18
(.node 283988415512861112070800641622016 18
.empty
.empty)
.empty)
(.node 283988415512861112211538138398720 15
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart6 : PairHints :=
(.node 284018109150983038673064254017412 58
(.node 284013166455629856784376508973056 69
(.node 284008222554670269775916438913024 18
(.node 284008217718966991317399735631872 44
(.node 284008212882083121238165625503744 44
(.node 284008203817427645188681074999296 31
(.node 284008203817427645188644576690176 19
.empty
.empty)
.empty)
(.node 284008217717786399767051068506112 44
(.node 284008212883263712929251780984832 44
.empty
.empty)
.empty))
(.node 284008220137408926357016790695936 44
(.node 284008220136818630511473712955392 44
(.node 284008217719557287092574069194752 44
.empty
.empty)
.empty)
(.node 284008222554670269740732064727040 18
.empty
.empty)))
(.node 284013156182121438466220131618690 58
(.node 284008222554670269916653935689728 15
(.node 284008222554670269846285187284992 18
(.node 284008222554670269811100813131776 15
.empty
.empty)
.empty)
(.node 284013156182121438466219997433732 58
(.node 284013156182121438466219997417352 58
.empty
.empty)
.empty))
(.node 284013164642683849220201776152576 81
(.node 284013161621697321641747851247616 57
(.node 284013161621107169946577221451776 69
.empty
.empty)
.empty)
(.node 284013164644011690534335693193216 81
.empty
.empty))))
(.node 284013174311581514107967325622152 58
(.node 284013171896238334562412596822016 57
(.node 284013169479714680762476240306176 81
(.node 284013169477206536058001063673856 81
(.node 284013166457400311869888398360576 57
.empty
.empty)
.empty)
(.node 284013171895795720791034624475136 69
(.node 284013171895058031172071337230336 57
.empty
.empty)
.empty))
(.node 284013173710438153542792002441092 70
(.node 284013173710438153542792002424712 70
(.node 284013171896976024181375884066816 69
.empty
.empty)
.empty)
(.node 284013173710438153542792136626050 70
.empty
.empty)))
(.node 284018107337741495885279537922048 19
(.node 284013174314901063350105515511562 70
(.node 284013174311581514107967459823490 58
(.node 284013174311581514107967325638532 58
.empty
.empty)
.empty)
(.node 284013174314901063350105515527942 70
.empty
.empty))
(.node 284018107337741784115692192137216 31
(.node 284018107337741784115655693828096 19
(.node 284018107337741495885298860556288 31
.empty
.empty)
.empty)
(.node 284018109150983038673064254001032 58
.empty
.empty)))))
(.node 284018126075574848734027460149248 15
(.node 284018123657723209364031611600896 44
(.node 284018116404168291781809679630336 44
(.node 284018109151204678816314540035920 34
(.node 284018109151204678816314539511504 34
(.node 284018109150983038673064388202370 58
.empty
.empty)
.empty)
(.node 284018116402397404245180446408704 44
(.node 284018109151204678816326884527824 22
.empty
.empty)
.empty))
(.node 284018123655952322038508610912256 44
(.node 284018121239871570169957634277376 44
(.node 284018121239281274324414556536832 44
.empty
.empty)
.empty)
(.node 284018123657132913588857278038016 44
.empty
.empty)))
(.node 284018126071960016557950362488582 58
(.node 284018125467497106750636849401732 58
(.node 284018125467497106750636849385352 58
(.node 284018124867240333753665713213202 46
.empty
.empty)
.empty)
(.node 284018126071960016557950362472202 58
(.node 284018125467497106750636983586690 58
.empty
.empty)
.empty))
(.node 284018126075574848663658711777280 15
(.node 284018126075574848628474337558528 18
(.node 284018126075574848593289963372544 18
.empty
.empty)
.empty)
(.node 284018126075574848698843085930496 18
.empty
.empty))))
(.node 284023060910918981386067680218892 54
(.node 284023059702435901652404285247364 57
(.node 284018126076166081310766332383012 46
(.node 284018126076166081310700850122530 46
(.node 284018126076166081099646157197090 34
.empty
.empty)
.empty)
(.node 284023059702435901652404285230984 57
(.node 284018126076166081310766348255232 46
.empty
.empty)
.empty))
(.node 284023060306898847488515891564420 57
(.node 284023060306898847488515891548040 57
(.node 284023059702435901652404419432322 57
.empty
.empty)
.empty)
(.node 284023060306898847488516025749378 57
.empty
.empty)))
(.node 284023060911361811339026141548418 54
(.node 284023060911361811339026007347080 54
(.node 284023060910918981386067814420230 54
(.node 284023060910918981386067814403850 54
.empty
.empty)
.empty)
(.node 284023060911361811339026007363460 54
.empty
.empty))
(.node 284023072998258688863148638732288 93
(.node 284023068164326153720519981006848 93
(.node 284023068163736002025349351211008 93
.empty
.empty)
.empty)
(.node 284023073000029143948660528119808 93
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart7 : PairHints :=
(.node 284023077836322718217588556578816 14
(.node 284023077832191206264124393131906 53
(.node 284023077231490306347939577483144 69
(.node 284023076022417047879911440666378 53
(.node 284023076018802368746991333166858 53
(.node 284023076018802368746991198981900 53
(.node 284023075417290487367560171880448 93
.empty
.empty)
.empty)
(.node 284023076022417047879911306481420 53
(.node 284023076018802368746991333183238 53
.empty
.empty)
.empty))
(.node 284023076627174970493214666559364 69
(.node 284023076627174970493214666542984 69
(.node 284023076022417047879911440682758 53
.empty
.empty)
.empty)
(.node 284023076627174970493214800744322 69
.empty
.empty)))
(.node 284023077832043587275538308812680 57
(.node 284023077831895977294151613435784 57
(.node 284023077231490306347939711684482 69
(.node 284023077231490306347939577499524 69
.empty
.empty)
.empty)
(.node 284023077831895977294151747637122 57
(.node 284023077831895977294151613452164 57
.empty
.empty)
.empty))
(.node 284023077832191206264124258930568 53
(.node 284023077832043587275538443014018 57
(.node 284023077832043587275538308829060 57
.empty
.empty)
.empty)
(.node 284023077832191206264124258946948 53
.empty
.empty))))
(.node 284023077835953270198449827483522 54
(.node 284023077835732710637588812136448 30
(.node 284023077835142126596828184969216 30
(.node 284023077833961967321683591168000 30
(.node 284023077833961823206486925377536 30
.empty
.empty)
.empty)
(.node 284023077835732422407195480555520 30
(.node 284023077835142558942418182340608 30
.empty
.empty)
.empty))
(.node 284023077835953270198449693282184 54
(.node 284023077835953216155253090586374 69
(.node 284023077835953216155253090569994 69
.empty
.empty)
.empty)
(.node 284023077835953270198449693298564 54
.empty
.empty)))
(.node 284023077836248499168422338793348 53
(.node 284023077836100880179836522860418 54
(.node 284023077836100880179836388675460 54
(.node 284023077836100880179836388659080 54
.empty
.empty)
.empty)
(.node 284023077836248499168422338776968 53
.empty
.empty))
(.node 284023077836322718217554188435456 17
(.node 284023077836322718217545600598016 17
(.node 284023077836248499168422472978306 53
.empty
.empty)
.empty)
(.node 284023077836322718217579968741376 14
.empty
.empty)))))
(.node 284028011461707419313980728446852 58
(.node 284023077836323150563118422294528 17
(.node 284023077836323006447947520016384 17
(.node 284023077836322718217597150709254 9
(.node 284023077836322718217597148611588 2
(.node 284023077836322718217588560774146 1
.empty
.empty)
.empty)
(.node 284023077836323006447938940583936 14
(.node 284023077836323006447921756504064 17
.empty
.empty)
.empty))
(.node 284023077836323006447973300324356 2
(.node 284023077836323006447964712486914 1
(.node 284023077836323006447964704096256 14
.empty
.empty)
.empty)
(.node 284023077836323006447973302422022 9
.empty
.empty)))
(.node 284023077836323150563161378278406 10
(.node 284023077836323150563144190017536 14
(.node 284023077836323150563135597969408 17
(.node 284023077836323150563127014342656 14
.empty
.empty)
.empty)
(.node 284023077836323150563161374083076 2
(.node 284023077836323150563144198408194 1
.empty
.empty)
.empty))
(.node 284023077836323294924578856767256 45
(.node 284023077836323294889394484677904 46
(.node 284023077836323294678349454134806 4
.empty
.empty)
.empty)
(.node 284028011461707419313980728430472 58
.empty
.empty))))
(.node 284028012671149963935455884365704 57
(.node 284028012066317903073884992212868 58
(.node 284028011462297868246726764695428 57
(.node 284028011462297868246726764679048 57
(.node 284028011461707419313980862631810 58
.empty
.empty)
.empty)
(.node 284028012066317903073884992196488 58
(.node 284028011462297868246726898880386 57
.empty
.empty)
.empty))
(.node 284028012066908352006631028461444 57
(.node 284028012066908352006631028445064 57
(.node 284028012066317903073885126397826 58
.empty
.empty)
.empty)
(.node 284028012066908352006631162646402 57
.empty
.empty)))
(.node 284028012671223777933348620996482 54
(.node 284028012671223777933348486795144 54
(.node 284028012671149963935456018567042 57
(.node 284028012671149963935455884382084 57
.empty
.empty)
.empty)
(.node 284028012671223777933348486811524 54
.empty
.empty))
(.node 284028012671297501859248676016002 57
(.node 284028012671297501859248541831044 57
(.node 284028012671297501859248541814664 57
.empty
.empty)
.empty)
(.node 284028012671371315857141144244104 54
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart8 : PairHints :=
(.node 284028025968595029069516780900102 70
(.node 284028024758414965816310313779200 27
(.node 284028019923892278943317930016768 31
(.node 284028019922711687287390376820736 31
(.node 284028012671518961858524470447952 33
(.node 284028012671518961858524469923536 33
(.node 284028012671371315857141278445442 54
.empty
.empty)
.empty)
(.node 284028012671518961858526080470656 9
(.node 284028012671518961858526080143056 21
.empty
.empty)
.empty))
(.node 284028019922711687428162359132160 27
(.node 284028019922711687392969262891008 31
(.node 284028019922711687322583338844160 31
.empty
.empty)
.empty)
(.node 284028019922711687463355321155584 27
.empty
.empty)))
(.node 284028019924482574788878321844224 27
(.node 284028019923892279048862590566400 27
(.node 284028019923892279013669494325248 31
(.node 284028019923892278978511026257920 27
.empty
.empty)
.empty)
(.node 284028019924482574718492263579648 31
(.node 284028019923892279092815004172288 46
.empty
.empty)
.empty))
(.node 284028019924482574894405668306944 27
(.node 284028019924482574867989337735168 45
(.node 284028019924482574824019610042368 31
.empty
.empty)
.empty)
(.node 284028024758414965781117217538048 31
.empty
.empty))))
(.node 284028024760185853256137292382208 45
(.node 284028024759595557437010545213440 27
(.node 284028024758414965930614291693568 46
(.node 284028024758414965886661878087680 27
(.node 284028024758414965851468781846528 31
.empty
.empty)
.empty)
(.node 284028024759595557401817448972288 31
(.node 284028024759595557366624486948864 31
.empty
.empty)
.empty))
(.node 284028024760185853176991782535168 31
(.node 284028024759595557542589431283712 27
(.node 284028024759595557472203373019136 31
.empty
.empty)
.empty)
(.node 284028024760185853212167564689408 31
.empty
.empty)))
(.node 284028025364132119262203401998210 70
(.node 284028025364132119262203267796872 70
(.node 284028024760185853352939547000832 27
(.node 284028024760185853317763764846592 27
.empty
.empty)
.empty)
(.node 284028025364132119262203267813252 70
.empty
.empty))
(.node 284028025965275479827378725195650 58
(.node 284028025965275479827378591010692 58
(.node 284028025965275479827378590994312 58
.empty
.empty)
.empty)
(.node 284028025968595029069516780883722 70
.empty
.empty)))))
(.node 284028027178628725185214341451560 22
(.node 284028027177447196595891426295808 31
(.node 284028027176266604975191194861568 31
(.node 284028026569885963587282988961666 58
(.node 284028026569885963587282854776708 58
(.node 284028026569885963587282854760328 58
.empty
.empty)
.empty)
(.node 284028027174348873394596367863558 58
(.node 284028027174348873394596367847178 58
.empty
.empty)
.empty))
(.node 284028027176266605124688269017088 45
(.node 284028027176266605080718541324288 31
(.node 284028027176266605045577253126144 27
.empty
.empty)
.empty)
(.node 284028027176266605151104599588864 27
.empty
.empty)))
(.node 284028027178037492441434504036352 31
(.node 284028027177447196736663408607232 27
(.node 284028027177447196675036936142848 45
(.node 284028027177447196631067208450048 31
.empty
.empty)
.empty)
(.node 284028027178037492406241542012928 31
(.node 284028027177447196771839190761472 27
.empty
.empty)
.empty))
(.node 284028027178037492547013524324352 27
(.node 284028027178037492511820428083200 31
(.node 284028027178037492476627600277504 27
.empty
.empty)
.empty)
(.node 284028027178628724912602029756196 22
.empty
.empty))))
(.node 284028028383348696158303568826244 57
(.node 284028027782647841278115295268738 69
(.node 284028027178628796996569317642002 34
(.node 284028027178628725185265884364800 34
(.node 284028027178628725185265868476200 34
.empty
.empty)
.empty)
(.node 284028027782647841278115161083780 69
(.node 284028027782647841278115161067400 69
.empty
.empty)
.empty))
(.node 284028028383127281186223659945858 57
(.node 284028028383127281186223525760900 57
(.node 284028028383127281186223525744520 57
.empty
.empty)
.empty)
(.node 284028028383348696158303568809864 57
.empty
.empty)))
(.node 284028028387110751085428674154250 69
(.node 284028028383422510156196171255684 53
(.node 284028028383422510156196171239304 53
(.node 284028028383348696158303703011202 57
.empty
.empty)
.empty)
(.node 284028028383422510156196305440642 53
.empty
.empty))
(.node 284028028387110805128625276882820 54
(.node 284028028387110805128625276866440 54
(.node 284028028387110751085428674170630 69
.empty
.empty)
.empty)
(.node 284028028387110805128625411067778 54
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart9 : PairHints :=
(.node 284028029594118244274835604897792 18
(.node 284028028987811569936821271400322 57
(.node 284028028387332220100705319948164 55
(.node 284028028387185582896771562999562 21
(.node 284028028387185582641751438413578 3
(.node 284028028387185582624159252368898 9
(.node 284028028387185582624159251304198 21
.empty
.empty)
.empty)
(.node 284028028387185582896771560901896 22
(.node 284028028387185582641751438429958 15
.empty
.empty)
.empty))
(.node 284028028387185582896775859048198 2
(.node 284028028387185582896775859031818 14
(.node 284028028387185582896771564080642 9
.empty
.empty)
.empty)
(.node 284028028387332220100705319931784 55
.empty
.empty)))
(.node 284028028987737764946127789510536 57
(.node 284028028387406034098597922377604 53
(.node 284028028387406034098597922361224 53
(.node 284028028387332220100705454133122 55
.empty
.empty)
.empty)
(.node 284028028387554616839845371318034 45
(.node 284028028387406034098598056562562 53
.empty
.empty)
.empty))
(.node 284028028987811569936821137198984 57
(.node 284028028987737764946127923711874 57
(.node 284028028987737764946127789526916 57
.empty
.empty)
.empty)
(.node 284028028987811569936821137215364 57
.empty
.empty))))
(.node 284028028991721369953322833317764 53
(.node 284028028991573750964737017384834 54
(.node 284028028987885383934713873829762 53
(.node 284028028987885383934713739644804 53
(.node 284028028987885383934713739628424 53
.empty
.empty)
.empty)
(.node 284028028991573750964736883199876 54
(.node 284028028991573750964736883183496 54
.empty
.empty)
.empty))
(.node 284028028991647555955430365073282 55
(.node 284028028991647555955430230888324 55
(.node 284028028991647555955430230871944 55
.empty
.empty)
.empty)
(.node 284028028991721369953322833301384 53
.empty
.empty)))
(.node 284028029592274479744134650285834 57
(.node 284028029592200674753441302597386 57
(.node 284028028992017526655956051168914 45
(.node 284028028991721369953322967502722 53
.empty
.empty)
.empty)
(.node 284028029592200674753441302613766 57
.empty
.empty))
(.node 284028029592348293742027252731654 53
(.node 284028029592348293742027252715274 53
(.node 284028029592274479744134650302214 57
.empty
.empty)
.empty)
(.node 284028029594118244274827017060352 18
.empty
.empty)))))
(.node 284028029595298835895527248494592 18
(.node 284028029594118244380362951360512 18
(.node 284028029594118244345195765432320 18
(.node 284028029594118244345169859346432 15
(.node 284028029594118244309985485127680 18
(.node 284028029594118244309976893095936 18
.empty
.empty)
.empty)
(.node 284028029594118244345187043409920 31
(.node 284028029594118244345178581368832 18
.empty
.empty)
.empty))
(.node 284028029594118244353956282105856 30
(.node 284028029594118244345212949512192 14
(.node 284028029594118244345204227489792 14
.empty
.empty)
.empty)
(.node 284028029594118244380345641500672 15
.empty
.empty)))
(.node 284028029594118244415564513837056 15
(.node 284028029594118244380388727455744 18
(.node 284028029594118244380380009644032 14
(.node 284028029594118244380371417595904 31
.empty
.empty)
.empty)
(.node 284028029594118244389149244129280 30
(.node 284028029594118244380397319503872 14
.empty
.empty)
.empty))
(.node 284028029595298835860351336316928 18
(.node 284028029595298835860325560221696 18
(.node 284028029594118244415573101674496 15
.empty
.empty)
.empty)
(.node 284028029595298835895518526472192 31
.empty
.empty))))
(.node 284028029595298836001097542533120 18
(.node 284028029595298835965895996866560 18
(.node 284028029595298835895552894615552 14
(.node 284028029595298835895544432558080 18
(.node 284028029595298835895535710535680 15
.empty
.empty)
.empty)
(.node 284028029595298835904304949231616 30
(.node 284028029595298835895561616637952 14
.empty
.empty)
.empty))
(.node 284028029595298836001071649030144 31
(.node 284028029595298836001063056998400 15
(.node 284028029595298835965921760378880 18
.empty
.empty)
.empty)
(.node 284028029595298836001080241078272 14
.empty
.empty)))
(.node 284028029595298836036290508783616 15
(.node 284028029595298836009883835301888 30
(.node 284028029595298836001114726612992 14
(.node 284028029595298836001106134564864 18
.empty
.empty)
.empty)
(.node 284028029595298836036264745271296 15
.empty
.empty))
(.node 284028029595889131705868642189312 31
(.node 284028029595889131635525669879808 18
(.node 284028029595889131635508485816320 18
.empty
.empty)
.empty)
(.node 284028029595889131705885952049152 18
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart10 : PairHints :=
(.node 284028029596479427595434069215234 1
(.node 284028029596185288505382357962000 46
(.node 284028029595889131785058168864768 30
(.node 284028029595889131776245982593024 15
(.node 284028029595889131705920320192512 14
(.node 284028029595889131705911728144384 18
(.node 284028029595889131705903010332672 14
.empty
.empty)
.empty)
(.node 284028029595889131776237390561280 31
(.node 284028029595889131714672244817920 30
.empty
.empty)
.empty))
(.node 284028029595889131776280468127744 18
(.node 284028029595889131776271876096000 18
(.node 284028029595889131776254574641152 14
.empty
.empty)
.empty)
(.node 284028029595889131776289060175872 14
.empty
.empty)))
(.node 284028029596036660772050396286726 54
(.node 284028029595889131846623448825856 15
(.node 284028029595889131811456250281984 18
(.node 284028029595889131811439074607104 18
.empty
.empty)
.empty)
(.node 284028029596036660772050396270346 54
(.node 284028029595889131846640624500736 15
.empty
.empty)
.empty))
(.node 284028029596184279760636346388234 53
(.node 284028029596110465762743743975174 55
(.node 284028029596110465762743743958794 55
.empty
.empty)
.empty)
(.node 284028029596184279760636346404614 53
.empty
.empty))))
(.node 284028029596479427525073912873988 2
(.node 284028029596479427525022364860416 17
(.node 284028029596479427516270305920032 5
(.node 284028029596479427516261715984928 5
(.node 284028029596185288540566730051352 45
.empty
.empty)
.empty)
(.node 284028029596479427516279027942432 5
(.node 284028029596479427516279025844768 5
.empty
.empty)
.empty))
(.node 284028029596479427525065320841216 14
(.node 284028029596479427525056733003776 14
(.node 284028029596479427525030952697856 17
.empty
.empty)
.empty)
(.node 284028029596479427525065325036546 1
.empty
.empty)))
(.node 284028029596479427586647772121120 5
(.node 284028029596479427586639050098720 5
(.node 284028029596479427586613280293408 5
(.node 284028029596479427525073914971654 9
.empty
.empty)
.empty)
(.node 284028029596479427586647765828128 5
.empty
.empty))
(.node 284028029596479427595416876744704 17
(.node 284028029596479427595408297312256 14
(.node 284028029596479427595391113232384 17
.empty
.empty)
.empty)
(.node 284028029596479427595434060824576 14
.empty
.empty)))))
(.node 284028029596479427656982024472104 3
(.node 284028029596479427630592667303936 14
(.node 284028029596479427621797652382752 5
(.node 284028029596479427604235532111650 46
(.node 284028029596479427595442659150342 9
(.node 284028029596479427595442657052676 2
.empty
.empty)
.empty)
(.node 284028029596479427604244122062112 46
(.node 284028029596479427604244119949092 46
.empty
.empty)
.empty))
(.node 284028029596479427621832142112800 5
(.node 284028029596479427621832137917472 5
(.node 284028029596479427621814832252960 5
.empty
.empty)
.empty)
(.node 284028029596479427630584075255808 17
.empty
.empty)))
(.node 284028029596479427630627031239686 10
(.node 284028029596479427630609851369474 1
(.node 284028029596479427630609842978816 14
(.node 284028029596479427630601250930688 17
.empty
.empty)
.empty)
(.node 284028029596479427630627027044356 2
(.node 284028029596479427630617368727330 34
.empty
.empty)
.empty))
(.node 284028029596479427639428494167844 45
(.node 284028029596479427639428494151464 45
(.node 284028029596479427630631323963172 22
.empty
.empty)
.empty)
(.node 284028029596479427639428628352802 45
.empty
.empty))))
(.node 284028029596479427657016510023204 2
(.node 284028029596479427657007794277416 3
(.node 284028029596479427656999204342312 3
(.node 284028029596479427656982156575776 5
(.node 284028029596479427656982154478112 5
.empty
.empty)
.empty)
(.node 284028029596479427656999336445984 5
(.node 284028029596479427656999330152992 5
.empty
.empty)
.empty))
(.node 284028029596479427657016384212524 2
(.node 284028029596479427657007924283424 5
(.node 284028029596479427657007920088096 5
.empty
.empty)
.empty)
(.node 284028029596479427657016510006824 3
.empty
.empty)))
(.node 284028029596479427657016518397482 1
(.node 284028029596479427657016516299816 3
(.node 284028029596479427657016514218532 2
(.node 284028029596479427657016514202152 3
.empty
.empty)
.empty)
(.node 284028029596479427657016516316196 2
.empty
.empty))
(.node 284028029596479427665801738719016 34
(.node 284028029596479427657017458298502 45
(.node 284028029596479427657016518413862 1
.empty
.empty)
.empty)
(.node 284028029596479427665801740848416 34
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart11 : PairHints :=
(.node 284028029596480436199455494115090 9
(.node 284028029596480364159452568653604 15
(.node 284028029596479427665815833546242 9
(.node 284028029596479427665815698181924 21
(.node 284028029596479427665810464968482 33
(.node 284028029596479427665810330783524 33
(.node 284028029596479427665810330767144 33
.empty
.empty)
.empty)
(.node 284028029596479427665815698165544 21
(.node 284028029596479427665811403329038 3
.empty
.empty)
.empty))
(.node 284028029596479427665815830269216 22
(.node 284028029596479427665815699361284 9
(.node 284028029596479427665815699344904 9
.empty
.empty)
.empty)
(.node 284028029596479427665815832366882 21
.empty
.empty)))
(.node 284028029596480292361276702723330 10
(.node 284028029596480292084267414063360 8
(.node 284028029596480148246088624769280 8
(.node 284028029596480147969079340304640 8
.empty
.empty)
.empty)
(.node 284028029596480292361276698528000 8
(.node 284028029596480292084267418258690 10
.empty
.empty)
.empty))
(.node 284028029596480364141860382592544 9
(.node 284028029596480364141860381527844 21
(.node 284028029596480364141856087609122 33
.empty
.empty)
.empty)
(.node 284028029596480364159452568637224 3
.empty
.empty))))
(.node 284028029596480364414533897453568 33
(.node 284028029596480364414472694304288 9
(.node 284028029596480364396945990487844 45
(.node 284028029596480364396880508227362 45
(.node 284028029596480364159452702838562 27
.empty
.empty)
.empty)
(.node 284028029596480364414472693223208 21
(.node 284028029596480364396946006360064 45
.empty
.empty)
.empty))
(.node 284028029596480364414477123456802 27
(.node 284028029596480364414476989271844 2
(.node 284028029596480364414476989255464 14
.empty
.empty)
.empty)
(.node 284028029596480364414533881564968 33
.empty
.empty)))
(.node 284028029596480364414538310749728 9
(.node 284028029596480364414538192404744 3
(.node 284028029596480364414538177613604 15
(.node 284028029596480364414538177597224 14
.empty
.empty)
.empty)
(.node 284028029596480364414538192421124 2
.empty
.empty))
(.node 284028029596480364414538326606082 1
(.node 284028029596480364414538325557248 21
(.node 284028029596480364414538311798562 1
.empty
.empty)
.empty)
(.node 284028029596480436199455492017424 10
.empty
.empty)))))
(.node 284028029596480436476464777547286 2
(.node 284028029596480436454540566335250 1
(.node 284028029596480436225842162503170 9
(.node 284028029596480436225837330730770 33
(.node 284028029596480436225837329698326 43
(.node 284028029596480436217043384176150 15
.empty
.empty)
.empty)
(.node 284028029596480436225842161389330 21
(.node 284028029596480436225842159291664 22
.empty
.empty)
.empty))
(.node 284028029596480436454479914733330 30
(.node 284028029596480436445746084056856 17
(.node 284028029596480436445684895715096 31
.empty
.empty)
.empty)
(.node 284028029596480436454540565286416 9
.empty
.empty)))
(.node 284028029596480436463334525566976 21
(.node 284028029596480436463273859747474 30
(.node 284028029596480436454540581077250 1
(.node 284028029596480436454540580028416 21
.empty
.empty)
.empty)
(.node 284028029596480436463334511349394 1
(.node 284028029596480436463334510824976 9
.empty
.empty)
.empty))
(.node 284028029596480436476464776482064 10
(.node 284028029596480436472067804778010 14
(.node 284028029596480436463334526091394 1
.empty
.empty)
.empty)
(.node 284028029596480436476464777530896 9
.empty
.empty))))
(.node 332307033626081781069133462347186176 33
(.node 284028029596480436476525429149206 1
(.node 284028029596480436476469609238290 21
(.node 284028029596480436476469607140624 22
(.node 284028029596480436476464778579730 9
.empty
.empty)
.empty)
(.node 284028029596480436476525429132816 9
(.node 284028029596480436476469610352130 9
.empty
.empty)
.empty))
(.node 284028029596480436476525443891206 1
(.node 284028029596480436476525443874816 21
(.node 284028029596480436476525430181650 1
.empty
.empty)
.empty)
(.node 284028029596480436476525444923650 1
.empty
.empty)))
(.node 332307068279940400322584282646183936 45
(.node 332307033626083846600172086897934336 45
(.node 332307033626083846600066559551471616 33
(.node 332307033626081781069238989693648896 45
.empty
.empty)
.empty)
(.node 332307068279940400322478755299721216 33
.empty
.empty))
(.node 332307068289611806879395824130850816 35
(.node 332307068279942465853517379850469376 45
(.node 332307068279942465853411852504006656 33
.empty
.empty)
.empty)
(.node 332307068289611806879646451578699776 47
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart12 : PairHints :=
(.node 332428752839479873782124252902473728 105
(.node 332347638060581628329110486680469504 23
(.node 332307073241374029551850027374084096 32
(.node 332307073240766983530691518227042184 80
(.node 332307073240163038201557320047001600 47
(.node 332307073240163038201302295626383360 35
(.node 332307068289613872410579548782985216 47
.empty
.empty)
.empty)
(.node 332307073240165103732490417251287040 47
(.node 332307073240165103732235392830668800 35
.empty
.empty)
.empty))
(.node 332307073241371964020916930169798656 32
(.node 332307073240766983530691518361243522 80
(.node 332307073240766983530691518227058564 80
.empty
.empty)
.empty)
(.node 332307073241371964021193939454263296 44
.empty
.empty)))
(.node 332347638060579267145592042564878336 21
(.node 332347563765436271566993173633859584 22
(.node 332347563765436271566993173619150344 10
(.node 332307073241374029552127036658548736 44
.empty
.empty)
.empty)
(.node 332347563765436271567045950188847104 20
(.node 332347563765436271567045950177282824 8
.empty
.empty)
.empty))
(.node 332347638060579267362041833959981056 20
(.node 332347638060579267361764824675516416 20
(.node 332347638060579267145869051849342976 21
.empty
.empty)
.empty)
(.node 332347638060581628328833477396004864 23
.empty
.empty))))
(.node 332388202879788931813796559974432768 23
(.node 332388128584643574907893844693516288 20
(.node 332388128584643574907876252493811208 9
(.node 332347638060581628545283268791107584 23
(.node 332347638060581628545006259506642944 23
.empty
.empty)
.empty)
(.node 332388128584643574907893844679855368 8
(.node 332388128584643574907876252508520448 21
.empty
.empty)
.empty))
(.node 332388202879786570702612719180185600 20
(.node 332388202879786570630832134427770880 21
(.node 332388202879786570630555125143306240 21
.empty
.empty)
.empty)
(.node 332388202879786570702889728464650240 20
.empty
.empty)))
(.node 332428698367100480363853225478062080 45
(.node 332388202879788931886131163295776768 23
(.node 332388202879788931885854154011312128 23
(.node 332388202879788931814073569258897408 23
.empty
.empty)
.empty)
(.node 332428698367100480363853161606021120 45
.empty
.empty))
(.node 332428752839479873782124193846660546 105
(.node 332428737971510330957119387361869824 45
(.node 332428737971510330957119323489828864 45
.empty
.empty)
.empty)
(.node 332428752839479873782124252888042948 105
.empty
.empty)))))
(.node 332469332517598853225229710412763016 68
(.node 332428762744210220689425503828839876 66
(.node 332428757793658989367519033421479936 66
(.node 332428757791240473645503121528209408 67
(.node 332428757791240473645503121513778628 67
(.node 332428757791240473645503062472396226 67
.empty
.empty)
.empty)
(.node 332428757793658989367519033407049156 66
(.node 332428757793658989367518974365666754 66
.empty
.empty)
.empty))
(.node 332428762743000925934929400477532160 67
(.node 332428762743000925934929400463101380 67
(.node 332428762743000925934929341421718978 67
.empty
.empty)
.empty)
(.node 332428762744210220689425444787457474 66
.empty
.empty)))
(.node 332428767697179303830705217694862788 55
(.node 332428767695970377939032994482228676 55
(.node 332428767695970377939032935440846274 55
(.node 332428762744210220689425503843270656 66
.empty
.empty)
.empty)
(.node 332428767697179303830705158653480386 55
(.node 332428767695970377939032994496659456 55
.empty
.empty)
.empty))
(.node 332428767698388229740391839416978884 54
(.node 332428767698388229740391780375596482 54
(.node 332428767697179303830705217709293568 55
.empty
.empty)
.empty)
(.node 332428767698388229740391839431409664 54
.empty
.empty))))
(.node 332550387861472788271232646138300168 21
(.node 332509823042265484930419936017288706 11
(.node 332509823042265484930419936007816968 21
(.node 332469332517598853225229710546964354 68
(.node 332469332517598853225229710412779396 68
.empty
.empty)
.empty)
(.node 332509823042265484930419936016207626 23
(.node 332509823042265484930419936008898048 9
.empty
.empty)
.empty))
(.node 332509823042265484930437528201203466 22
(.node 332509823042265484930437528199137536 8
(.node 332509823042265484930437528197008136 20
.empty
.empty)
.empty)
(.node 332509823042265484930437528203332866 10
.empty
.empty)))
(.node 332550387861472788271285422701678346 21
(.node 332550387861472788271232646147771906 11
(.node 332550387861472788271232646146690826 23
(.node 332550387861472788271232646139381248 9
.empty
.empty)
.empty)
(.node 332550387861472788271285422699580680 20
.empty
.empty))
(.node 332550417586540840955541279775395266 93
(.node 332550387861472788271285422705904386 9
(.node 332550387861472788271285422703806720 8
.empty
.empty)
.empty)
(.node 332550417586540840955541338816777668 93
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart13 : PairHints :=
(.node 332590997264055209914886892077748100 67
(.node 332590957649971444025524070806736776 79
(.node 332550447291057523641476264713260484 66
(.node 332550422540719956540936119350214656 66
(.node 332550422538301440818920207456944128 67
(.node 332550422538301440818920207442513348 67
(.node 332550422538301440818920148401130946 67
.empty
.empty)
.empty)
(.node 332550422540719956540936119335783876 66
(.node 332550422540719956540936060294401474 66
.empty
.empty)
.empty))
(.node 332550447289848228886980161361952768 81
(.node 332550447289848228886980161347521988 81
(.node 332550447289848228886980102306139586 81
.empty
.empty)
.empty)
(.node 332550447291057523641476205671878082 66
.empty
.empty)))
(.node 332590952693982777525178602853761024 34
(.node 332550457194578575794281412288318916 67
(.node 332550457194578575794281353246936514 67
(.node 332550447291057523641476264727691264 66
.empty
.empty)
.empty)
(.node 332590952693982777525178541665419264 22
(.node 332550457194578575794281412302749696 67
.empty
.empty)
.empty))
(.node 332590957643929693727403069290708992 47
(.node 332590952696400629020292673127317504 33
(.node 332590952696400629020292611938975744 21
.empty
.empty)
.empty)
(.node 332590957643929693727403133162749952 47
.empty
.empty))))
(.node 332590987358113871260448461147619328 55
(.node 332590982406353714010840911438417346 66
(.node 332590982405749029740104712336444866 68
(.node 332590957649971444025524070940938114 79
(.node 332590957649971444025524070806753156 79
.empty
.empty)
.empty)
(.node 332590982405749029740104771392258048 68
(.node 332590982405749029740104771377827268 68
.empty
.empty)
.empty))
(.node 332590987358113871260448402091806146 55
(.node 332590982406353714010840970494230528 66
(.node 332590982406353714010840970479799748 66
.empty
.empty)
.empty)
(.node 332590987358113871260448461133188548 55
.empty
.empty)))
(.node 332590987360531723061807306067938756 54
(.node 332590987359927260097956795966570496 56
(.node 332590987359927260097956795952139716 56
(.node 332590987359927260097956736910757314 56
.empty
.empty)
.empty)
(.node 332590987360531723061807247026556354 54
.empty
.empty))
(.node 332590997248339544320669295046557696 47
(.node 332590997248339544320669231174516736 47
(.node 332590987360531723061807306082369536 54
.empty
.empty)
.empty)
(.node 332590997264055209914886892077731720 67
.empty
.empty)))))
(.node 332591022013785879351302088904674756 56
(.node 332591012110870027851966414732660164 54
(.node 332591012109056417671543593923002368 68
(.node 332591007150046395871140471914889216 34
(.node 332591007150046395871140409653067776 22
(.node 332590997264055209914886892211933058 67
.empty
.empty)
.empty)
(.node 332591012109056417671543593908571588 68
(.node 332591012109056417671543534867189186 68
.empty
.empty)
.empty))
(.node 332591012109661101942279793024974848 67
(.node 332591012109661101942279793010544068 67
(.node 332591012109661101942279733969161666 67
.empty
.empty)
.empty)
(.node 332591012110870027851966355691277762 54
.empty
.empty)))
(.node 332591022007137451210308186424217474 79
(.node 332591017053566710010067483032027136 33
(.node 332591017053566710010067420770205696 21
(.node 332591012110870027851966414747090944 54
.empty
.empty)
.empty)
(.node 332591022007137451210308186290032516 79
(.node 332591022007137451210308186290016136 79
.empty
.empty)
.empty))
(.node 332591022012576289233000710622678914 67
(.node 332591022012576289233000710488493956 67
(.node 332591022012576289233000710488477576 67
.empty
.empty)
.empty)
(.node 332591022013785879351302029863292354 56
.empty
.empty))))
(.node 332591026966150499456673646018039234 31
(.node 332591022016811292737442949348495236 66
(.node 332591022014390342315152599020473796 55
(.node 332591022014390342315152539979091394 55
(.node 332591022013785879351302088919105536 56
.empty
.empty)
.empty)
(.node 332591022016811292737442949348478856 66
(.node 332591022014390342315152599034904576 55
.empty
.empty)
.empty))
(.node 332591022022250130760135473546956676 66
(.node 332591022022250130760135473546940296 66
(.node 332591022016811292737442949482680194 66
.empty
.empty)
.empty)
(.node 332591022022250130760135473681141634 66
.empty
.empty)))
(.node 332591026974612980193976102854346880 7
(.node 332591026974612980193976080305753538 31
(.node 332591026966150499456673698631401856 7
(.node 332591026966150499456673698618543556 19
.empty
.empty)
.empty)
(.node 332591026974612980193976102848826820 19
.empty
.empty))
(.node 332591026975217443103783417441700096 8
(.node 332591026975217443103783417436704196 20
(.node 332591026975217443103783397040590274 32
.empty
.empty)
.empty)
(.node 332591026975821906013590714849168834 30
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart14 : PairHints :=
(.node 664695201825413214769485686611906434 68
(.node 664614072187602112838766421935652864 44
(.node 664614067235841955697218934060089344 46
(.node 664614067231006252418509771659804672 33
(.node 664614052379352558452966239305203712 45
(.node 664614052379352558452790360394432512 33
(.node 332591026975821906013590732029053376 6
.empty
.empty)
.empty)
(.node 664614052379353443680508995249897472 45
(.node 664614052379353443680333116339126272 33
.empty
.empty)
.empty))
(.node 664614067231007137646228406515269632 45
(.node 664614067231007137646052527604498432 33
(.node 664614067231006252418685650570575872 45
.empty
.empty)
.empty)
(.node 664614067235841955696968306612240384 34
.empty
.empty)))
(.node 664614072186394072246672558473084928 46
(.node 664614072186393187018874778107772928 34
(.node 664614067235842840924761690004783104 46
(.node 664614067235842840924511062556934144 34
.empty
.empty)
.empty)
(.node 664614072186394072246417534052466688 34
(.node 664614072186393187019129802528391168 46
.empty
.empty)
.empty))
(.node 664614072186997132348264000842633090 80
(.node 664614072186997132348264000708448132 80
(.node 664614072186997132348264000708431752 80
.empty
.empty)
.empty)
(.node 664614072187602112838489412651188224 32
.empty
.empty))))
(.node 664654637006810596266554866314379264 22
(.node 664654562711665239792997715254738944 20
(.node 664654562711665239792874569945058824 10
(.node 664614072187602998066309177880346624 44
(.node 664614072187602998066032168595881984 32
.empty
.empty)
.empty)
(.node 664654562711665239792997715247367944 8
(.node 664654562711665239792874569959768064 22
.empty
.empty)
.empty))
(.node 664654637006809416179337307156905984 20
(.node 664654637006809415675211158183215104 21
(.node 664654637006809415674934148898750464 21
.empty
.empty)
.empty)
(.node 664654637006809416179614316441370624 20
.empty
.empty)))
(.node 664654637006810596771235033865390082 1
(.node 664654637006810596770958024580925442 1
(.node 664654637006810596770958024572534784 22
(.node 664654637006810596266831875598843904 22
.empty
.empty)
.empty)
(.node 664654637006810596771235033856999424 22
.empty
.empty))
(.node 664695201825413214769485686477705096 68
(.node 664654637006810596843292627902269456 4
(.node 664654637006810596843015618617804816 4
.empty
.empty)
.empty)
(.node 664695201825413214769485686477721476 68
.empty
.empty)))))
(.node 664816826946908351993112631598645248 45
(.node 664776257169287149815541398755085576 8
(.node 664735692350079846474693504259884288 8
(.node 664735692350079846474675912081149706 22
(.node 664735692350079846474675912078035456 9
(.node 664735692350079846474675912076954376 21
.empty
.empty)
.empty)
(.node 664735692350079846474693504257754888 20
(.node 664735692350079846474675912082230786 10
.empty
.empty)
.empty))
(.node 664776257169287149815523806569041416 9
(.node 664735692350079846474693504268274946 11
(.node 664735692350079846474693504266145546 23
.empty
.empty)
.empty)
(.node 664776257169287149815523806583750656 21
.empty
.empty)))
(.node 664776331464432506721444114049662976 22
(.node 664776331464431326130100405918498816 21
(.node 664776331464431326129823396634034176 21
(.node 664776257169287149815541398768746496 20
.empty
.empty)
.empty)
(.node 664776331464431326202157999955378176 20
(.node 664776331464431326201880990670913536 20
.empty
.empty)
.empty))
(.node 664776331464432506793778717371006976 22
(.node 664776331464432506793501708086542336 22
(.node 664776331464432506721721123334127616 22
.empty
.empty)
.empty)
(.node 664816826946908351993112567726604288 45
.empty
.empty))))
(.node 664816886378302564275166587496710144 66
(.node 664816886375884048553150616547626434 67
(.node 664816881424123448689771747921890754 105
(.node 664816846749113277298752911795290112 45
(.node 664816846749113277298752847923249152 45
.empty
.empty)
.empty)
(.node 664816881424123448689771806977703936 105
(.node 664816881424123448689771806963273156 105
.empty
.empty)
.empty))
(.node 664816886378302564275166528440896962 66
(.node 664816886375884048553150675603439616 67
(.node 664816886375884048553150675589008836 67
.empty
.empty)
.empty)
(.node 664816886378302564275166587482279364 66
.empty
.empty)))
(.node 664816891328853795597073057904070084 66
(.node 664816891327644500842576954552762368 67
(.node 664816891327644500842576954538331588 67
(.node 664816891327644500842576895496949186 67
.empty
.empty)
.empty)
(.node 664816891328853795597072998862687682 66
.empty
.empty))
(.node 664816896280613952846680548557458884 55
(.node 664816896280613952846680489516076482 55
(.node 664816891328853795597073057918500864 66
.empty
.empty)
.empty)
(.node 664816896280613952846680548571889664 55
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart15 : PairHints :=
(.node 664897956585322958674896317661970432 46
(.node 664857441293989553332972223750475202 66
(.node 664857386807701756497237187767570186 21
(.node 664857386807701756497114042468403976 21
(.node 664816896283031804648039334450826690 54
(.node 664816896281822878738352771784523776 55
(.node 664816896281822878738352771770092996 55
.empty
.empty)
.empty)
(.node 664816896283031804648039393506639872 54
(.node 664816896283031804648039393492209092 54
.empty
.empty)
.empty))
(.node 664857386807701756497114042473680386 10
(.node 664857386807701756497114042472599306 22
(.node 664857386807701756497114042469485056 9
.empty
.empty)
.empty)
(.node 664857386807701756497237187765472520 20
.empty
.empty)))
(.node 664857436339810437747577502272851396 93
(.node 664857386807701756497237222135713546 14
(.node 664857386807701756497237187775989506 9
(.node 664857386807701756497237187773891840 8
.empty
.empty)
.empty)
(.node 664857436339810437747577443231468994 93
(.node 664857386807701756497237222135729926 2
.empty
.empty)
.empty))
(.node 664857441291571037610956370898587076 67
(.node 664857441291571037610956311857204674 67
(.node 664857436339810437747577502287282176 93
.empty
.empty)
.empty)
(.node 664857441291571037610956370913017856 67
.empty
.empty))))
(.node 664857456145643247298691694071660544 67
(.node 664857446242122195145886487440788930 66
(.node 664857446240912900391390384075050434 81
(.node 664857441293989553332972282806288384 66
(.node 664857441293989553332972282791857604 66
.empty
.empty)
.empty)
(.node 664857446240912900391390443130863616 81
(.node 664857446240912900391390443116432836 81
.empty
.empty)
.empty))
(.node 664857456145643247298691635015847362 67
(.node 664857446242122195145886546496602112 66
(.node 664857446242122195145886546482171332 66
.empty
.empty)
.empty)
(.node 664857456145643247298691694057229764 67
.empty
.empty)))
(.node 664897951642629596958014000857350144 21
(.node 664897951635376042472671790036680704 22
(.node 664897951630540339194213316272586752 33
(.node 664897951630540339194213273333399552 21
.empty
.empty)
.empty)
(.node 664897951635376042472671851225022464 34
.empty
.empty))
(.node 664897951642629597534474814349117456 4
(.node 664897951642629597534474753160775696 4
(.node 664897951642629596958014062045691904 33
.empty
.empty)
.empty)
(.node 664897951642629597534474814357569536 16
.empty
.empty)))))
(.node 664898006111383468052484624589262276 55
(.node 664897976403243549574754258896031618 67
(.node 664897966482194106964923420885647360 33
(.node 664897956596201592843096553288142724 79
(.node 664897956596201592843096553288126344 79
(.node 664897956585322958674896381534011392 46
.empty
.empty)
.empty)
(.node 664897966482194106964923377946460160 21
(.node 664897956596201592843096553422327682 79
.empty
.empty)
.empty))
(.node 664897976403243549574754258761830280 67
(.node 664897976387527883980536661730656256 46
(.node 664897976387527883980536597858615296 46
.empty
.empty)
.empty)
(.node 664897976403243549574754258761846660 67
.empty
.empty)))
(.node 664898001159018626532140934848331776 68
(.node 664898001159018626532140875792518594 68
(.node 664897986289234735531007838598987776 34
(.node 664897986289234735531007776337166336 22
.empty
.empty)
.empty)
(.node 664898001159018626532140934833900996 68
.empty
.empty))
(.node 664898001159623310802877133950304256 66
(.node 664898001159623310802877133935873476 66
(.node 664898001159623310802877074894491074 66
.empty
.empty)
.empty)
(.node 664898006111383468052484565547879874 55
.empty
.empty))))
(.node 664898011060725773446690015738072514 67
(.node 664898006113801319853843469524012484 54
(.node 664898006113196856889992959408213444 56
(.node 664898006113196856889992900366831042 56
(.node 664898006111383468052484624603693056 55
.empty
.empty)
.empty)
(.node 664898006113801319853843410482630082 54
(.node 664898006113196856889992959422644224 56
.empty
.empty)
.empty))
(.node 664898011060121089175953875677482436 68
(.node 664898011060121089175953816636100034 68
(.node 664898006113801319853843469538443264 54
.empty
.empty)
.empty)
(.node 664898011060121089175953875691913216 68
.empty
.empty)))
(.node 664898011061934699356376696516001792 54
(.node 664898011061934699356376637460188610 54
(.node 664898011060725773446690074793885696 67
(.node 664898011060725773446690074779454916 67
.empty
.empty)
.empty)
(.node 664898011061934699356376696501571012 54
.empty
.empty))
(.node 664898015999795678524249561992005648 4
(.node 664898015999795677947788871950401536 33
(.node 664898015999795677947788809688580096 21
.empty
.empty)
.empty)
(.node 664898015999795678524249624253827088 4
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart16 : PairHints :=
(.node 996921061230307962669406869777813378 58
(.node 664898025920841948419927828195970498 31
(.node 664898020964850550855712370673585604 56
(.node 664898020958204557684936197853941634 66
(.node 664898020953367600027880668905607042 79
(.node 664898020953367600027880668771422084 79
(.node 664898020953367600027880668771405704 79
.empty
.empty)
.empty)
(.node 664898020958204557684936197719756676 66
(.node 664898020958204557684936197719740296 66
.empty
.empty)
.empty))
(.node 664898020963640960737410992391589762 67
(.node 664898020963640960737410992257404804 67
(.node 664898020963640960737410992257388424 67
.empty
.empty)
.empty)
(.node 664898020964850550855712311632203202 56
.empty
.empty)))
(.node 664898020968477918394466521205739396 66
(.node 664898020965455013819562880789384644 55
(.node 664898020965455013819562821748002242 55
(.node 664898020964850550855712370688016384 56
.empty
.empty)
.empty)
(.node 664898020968477918394466521205723016 66
(.node 664898020965455013819562880803815424 55
.empty
.empty)
.empty))
(.node 664898025917215170961083980387454404 19
(.node 664898025917215170961083927786950082 31
(.node 664898020968477918394466521339924354 66
.empty
.empty)
.empty)
(.node 664898025917215170961083980400312704 7
.empty
.empty))))
(.node 996920996838686904678048809256748808 8
(.node 664898025922050874239542462739385794 30
(.node 664898025921446411329735144930807234 32
(.node 664898025920841948419927867924432000 7
(.node 664898025920841948419927867914718660 19
.empty
.empty)
.empty)
(.node 664898025921446411329735182511785216 8
(.node 664898025921446411329735182502596036 20
.empty
.empty)
.empty))
(.node 996920996838686904677978440512572168 8
(.node 664898025922050874239542497099138496 6
(.node 664898025922050874239542497090735556 18
.empty
.empty)
.empty)
(.node 996920996838686904677978440524136448 20
.empty
.empty)))
(.node 996921061227892987857561981529116552 70
(.node 996921061213991448601329297048244100 58
(.node 996921061213991448601329297048227720 58
(.node 996920996838686904678048809264119808 20
.empty
.empty)
.empty)
(.node 996921061213991448601329297182429058 58
.empty
.empty))
(.node 996921061230307962669406869643612040 58
(.node 996921061227892987857561981663317890 70
(.node 996921061227892987857561981529132932 70
.empty
.empty)
.empty)
(.node 996921061230307962669406869643628420 58
.empty
.empty)))))
(.node 996921066178444366960560229897997952 53
(.node 996921066178441342352057689140399744 58
(.node 996921066166355183262958976126455424 54
(.node 996921066165750720299108466011147784 58
(.node 996921066165750720299108466010656384 58
(.node 996921066165750720299108463997881984 58
.empty
.empty)
.empty)
(.node 996921066166355183262958974114729858 8
(.node 996921066166355183262958974113681024 54
.empty
.empty)
.empty))
(.node 996921066166355183262958980422979080 20
(.node 996921066166355183262958980421422980 8
(.node 996921066166355183262958976126946824 54
.empty
.empty)
.empty)
(.node 996921066178441342352057687127625344 58
.empty
.empty)))
(.node 996921066178441489971046279385485188 8
(.node 996921066178441489971046273078792066 8
(.node 996921066178441489971046273077743232 53
(.node 996921066178441342352057689140891144 58
.empty
.empty)
.empty)
(.node 996921066178441489971046275091009032 53
(.node 996921066178441489971046275090517632 53
.empty
.empty)
.empty))
(.node 996921066178444219341571645960654464 54
(.node 996921066178444219341571643947880064 54
(.node 996921066178441489971046279387041288 20
.empty
.empty)
.empty)
(.node 996921066178444219341571645961145864 54
.empty
.empty))))
(.node 996921071118115561711392157418917762 58
(.node 996921071118115340404480080019476360 8
(.node 996921066178444366960560231911263752 53
(.node 996921066178444366960560231910772352 53
(.node 996921066178444366960560229899046786 8
.empty
.empty)
.empty)
(.node 996921066178444366960560236207296008 20
(.node 996921066178444366960560236205739908 8
.empty
.empty)
.empty))
(.node 996921071118115561711392157284716424 58
(.node 996921071118115340404480080153677698 32
(.node 996921071118115340404480080019492740 20
.empty
.empty)
.empty)
(.node 996921071118115561711392157284732804 58
.empty
.empty)))
(.node 996921071130204524102081335803809668 20
(.node 996921071130201647112567379117739906 32
(.node 996921071130201647112567378983554948 20
(.node 996921071130201647112567378983538568 8
.empty
.empty)
.empty)
(.node 996921071130204524102081335803793288 8
.empty
.empty))
(.node 996921071131410499100196105325416324 58
(.node 996921071131410499100196105325399944 58
(.node 996921071130204524102081335937994626 32
.empty
.empty)
.empty)
(.node 996921071131410499100196105459601282 58
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart17 : PairHints :=
(.node 996961621079625206071234148192259972 58
(.node 996961571577739006336304270904676106 55
(.node 996921071133832261728396498470833170 20
(.node 996921071133831966580214309832363026 1
(.node 996921071133831966292260942956724224 21
(.node 996921071133831966291983933672259584 21
(.node 996921071133831966004030566809206784 21
.empty
.empty)
.empty)
(.node 996921071133831966580214309828167696 4
(.node 996921071133831966580214309823972368 4
.empty
.empty)
.empty))
(.node 996921071133831966580491319116827666 1
(.node 996921071133831966580491319112632336 4
(.node 996921071133831966580491319108437008 4
.empty
.empty)
.empty)
(.node 996921071133832261728119489186368530 20
.empty
.empty)))
(.node 996961561676636617632598810470911234 19
(.node 996961561674219356298187110081891586 19
(.node 996961561674219356298187109947706628 31
(.node 996961561674219356298187109947690248 43
.empty
.empty)
.empty)
(.node 996961561676636617632598810336726276 31
(.node 996961561676636617632598810336709896 43
.empty
.empty)
.empty))
(.node 996961561676637134015332084771982594 19
(.node 996961561676637134015332084637797636 31
(.node 996961561676637134015332084637781256 43
.empty
.empty)
.empty)
(.node 996961571577739006336304270770491148 55
.empty
.empty))))
(.node 996961571580156931915641009529720708 7
(.node 996961571577739670581229309274361600 8
(.node 996961571577739670581229306993217280 8
(.node 996961571577739670581220513047662336 8
(.node 996961571577739006336304270904692486 55
.empty
.empty)
.empty)
(.node 996961571577739670581229309140701060 7
(.node 996961571577739670581229309140684680 7
.empty
.empty)
.empty))
(.node 996961571580156931915641007382236928 8
(.node 996961571580156931915632213436681984 8
(.node 996961571577739670581229309274886018 7
.empty
.empty)
.empty)
(.node 996961571580156931915641009529704328 7
.empty
.empty)))
(.node 996961571580157448298374283830775688 7
(.node 996961571580157448298365487737753344 8
(.node 996961571580156931915641009663905666 7
(.node 996961571580156931915641009663381248 8
.empty
.empty)
.empty)
(.node 996961571580157448298374281683308288 8
.empty
.empty))
(.node 996961571580157448298374283964977026 7
(.node 996961571580157448298374283964452608 8
(.node 996961571580157448298374283830792068 7
.empty
.empty)
.empty)
(.node 996961621079625206071234148192243592 58
.empty
.empty)))))
(.node 996961626046493099116226775937502988 53
(.node 996961626031385363320841638845648772 56
(.node 996961621097754666146875895520464772 58
(.node 996961621097153522786310720197267332 70
(.node 996961621097153522786310720197250952 70
(.node 996961621079625206071234148326444930 58
.empty
.empty)
.empty)
(.node 996961621097754666146875895520448392 58
(.node 996961621097153522786310720331452290 70
.empty
.empty)
.empty))
(.node 996961621097757985696118033710354182 70
(.node 996961621097757985696118033710337802 70
(.node 996961621097754666146875895654649730 58
.empty
.empty)
.empty)
(.node 996961626031385363320841638845632392 56
.empty
.empty)))
(.node 996961626033802477072284752196685578 54
(.node 996961626033198752158349973664599940 56
(.node 996961626033198752158349973664583560 56
(.node 996961626031385363320841638979833730 56
.empty
.empty)
.empty)
(.node 996961626033802477072284752062500620 54
(.node 996961626033198752158349973798784898 56
.empty
.empty)
.empty))
(.node 996961626033803215122200483780398980 54
(.node 996961626033803215122200483780382600 54
(.node 996961626033802477072284752196701958 54
.empty
.empty)
.empty)
(.node 996961626033803215122200483914583938 54
.empty
.empty))))
(.node 996961626048914122649689588957187970 68
(.node 996961626047101176642125414090166152 68
(.node 996961626046496123643664525415206668 53
(.node 996961626046493099116226776071704326 53
(.node 996961626046493099116226776071687946 53
.empty
.empty)
.empty)
(.node 996961626046496123643664525549408006 53
(.node 996961626046496123643664525549391626 53
.empty
.empty)
.empty))
(.node 996961626048914122649689588822986632 68
(.node 996961626047101176642125414224367490 68
(.node 996961626047101176642125414090182532 68
.empty
.empty)
.empty)
(.node 996961626048914122649689588823003012 68
.empty
.empty)))
(.node 996961626049515266226427546259984260 56
(.node 996961626049514823396483386308038530 56
(.node 996961626049514823396483386173853572 56
(.node 996961626049514823396483386173837192 56
.empty
.empty)
.empty)
(.node 996961626049515266226427546259967880 56
.empty
.empty))
(.node 996961626049515413845416132210102148 53
(.node 996961626049515413845416132210085768 53
(.node 996961626049515266226427546394169218 56
.empty
.empty)
.empty)
(.node 996961626049515413845416132344287106 53
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart18 : PairHints :=
(.node 996961635937323307882184211873435524 56
(.node 996961631001279407783542200085778212 46
(.node 996961630985563150632576721220030344 58
(.node 996961626049519028443484259024932740 54
(.node 996961626049518585613540098938802052 54
(.node 996961626049518585613540098938785672 54
(.node 996961626049518585559496902336089862 68
.empty
.empty)
.empty)
(.node 996961626049519028443484259024916360 54
(.node 996961626049518585613540099072987010 54
.empty
.empty)
.empty))
(.node 996961626049519176062472844975050628 53
(.node 996961626049519176062472844975034248 53
(.node 996961626049519028443484259159117698 54
.empty
.empty)
.empty)
(.node 996961626049519176062472845109235586 53
.empty
.empty)))
(.node 996961631000671034028944844127735682 58
(.node 996961630998861556288428064329830162 46
(.node 996961630985563150632576721354231682 58
(.node 996961630985563150632576721220046724 58
.empty
.empty)
.empty)
(.node 996961631000671034028944843993550724 58
(.node 996961631000671034028944843993534344 58
.empty
.empty)
.empty))
(.node 996961631001279407783331079910592290 34
(.node 996961631001275496938752157506637574 58
(.node 996961631001275496938752157506621194 58
.empty
.empty)
.empty)
(.node 996961631001279407783542134603517730 46
.empty
.empty))))
(.node 996961635936718918732331594360049544 56
(.node 996961635934905087281051881568767876 56
(.node 996961635934904792052081908923273092 58
(.node 996961635934904792052081908923256712 58
(.node 996961631001279407783542200101650432 46
.empty
.empty)
.empty)
(.node 996961635934905087281051881568751496 56
(.node 996961635934904792052081909057458050 58
.empty
.empty)
.empty))
(.node 996961635936718623503361621714571140 58
(.node 996961635936718623503361621714554760 58
(.node 996961635934905087281051881702952834 56
.empty
.empty)
.empty)
(.node 996961635936718623503361621848756098 58
.empty
.empty)))
(.node 996961635937322865268412834035273602 56
(.node 996961635937322865268412833901072264 56
(.node 996961635936718918732331594494250882 56
(.node 996961635936718918732331594360065924 56
.empty
.empty)
.empty)
(.node 996961635937322865268412833901088644 56
.empty
.empty))
(.node 996961635937322939082410726637703042 54
(.node 996961635937322939082410726503518084 54
(.node 996961635937322939082410726503501704 54
.empty
.empty)
.empty)
(.node 996961635937323307882184211873419144 56
.empty
.empty)))))
(.node 996961635950617876471214674544185224 53
(.node 996961635949411679661837444975709962 70
(.node 996961635948807216752030131462639492 70
(.node 996961635937323381696182104475864964 54
(.node 996961635937323381696182104475848584 54
(.node 996961635937323307882184212007620482 56
.empty
.empty)
.empty)
(.node 996961635948807216752030131462623112 70
(.node 996961635937323381696182104610049922 54
.empty
.empty)
.empty))
(.node 996961635949408360112595306785836932 58
(.node 996961635949408360112595306785820552 58
(.node 996961635948807216752030131596824450 70
.empty
.empty)
.empty)
(.node 996961635949408360112595306920021890 58
.empty
.empty)))
(.node 996961635950617286022281928507953028 56
(.node 996961635950016511506526234828377988 68
(.node 996961635950016511506526234828361608 68
(.node 996961635949411679661837444975726342 70
.empty
.empty)
.empty)
(.node 996961635950617286022281928507936648 56
(.node 996961635950016511506526234962562946 68
.empty
.empty)
.empty))
(.node 996961635950617802657216781941772164 56
(.node 996961635950617802657216781941755784 56
(.node 996961635950617286022281928642137986 56
.empty
.empty)
.empty)
(.node 996961635950617802657216782075957122 56
.empty
.empty))))
(.node 996961635950621049175849869253824266 3
(.node 996961635950620974470376744944177028 54
(.node 996961635950620974416333548341448458 68
(.node 996961635950617876471214674678386562 53
(.node 996961635950617876471214674544201604 53
.empty
.empty)
.empty)
(.node 996961635950620974470376744944160648 54
(.node 996961635950620974416333548341464838 68
.empty
.empty)
.empty))
(.node 996961635950621049175814684879621894 20
(.node 996961635950621049175814684878573060 22
(.node 996961635950620974470376745078361986 54
.empty
.empty)
.empty)
(.node 996961635950621049175814684881734914 8
.empty
.empty)))
(.node 996961635950621049176087305783365386 14
(.node 996961635950621049176087297191317258 20
(.node 996961635950621049176087297190268424 22
(.node 996961635950621049175849869253840646 15
.empty
.empty)
.empty)
(.node 996961635950621049176087297193446658 8
.empty
.empty))
(.node 996961635950621491105311598377996164 55
(.node 996961635950621491105311598377979784 55
(.node 996961635950621049176087305783381766 2
.empty
.empty)
.empty)
(.node 996961635950621491105311598512181122 55
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart19 : PairHints :=
(.node 996961635953038973836680979226332934 53
(.node 996961635952431265092550227383553922 53
(.node 996961635951830639105510229200080680 34
(.node 996961635951222191563875019711319938 58
(.node 996961635950621713429975552205393682 44
(.node 996961635950621564919309491114610562 53
(.node 996961635950621564919309490980425604 53
.empty
.empty)
.empty)
(.node 996961635951222191563875019577134980 58
(.node 996961635951222191563875019577118600 58
.empty
.empty)
.empty))
(.node 996961635951830639105237565361360676 22
(.node 996961635951826654473682333090221830 58
(.node 996961635951826654473682333090205450 58
.empty
.empty)
.empty)
(.node 996961635951830639105510177673056040 22
.empty
.empty)))
(.node 996961635952431191278552334646923144 56
(.node 996961635952431117473561641299234696 56
(.node 996961635951830639249396718873218834 34
(.node 996961635951830639105510229215969280 34
.empty
.empty)
.empty)
(.node 996961635952431117473561641433436034 56
(.node 996961635952431117473561641299251076 56
.empty
.empty)
.empty))
(.node 996961635952431265092550227249352584 53
(.node 996961635952431191278552334781124482 56
(.node 996961635952431191278552334646939524 56
.empty
.empty)
.empty)
(.node 996961635952431265092550227249368964 53
.empty
.empty))))
(.node 996961635953035580383368954812337926 56
(.node 996961635952434437112875773245001602 55
(.node 996961635952434363307885079897313154 54
(.node 996961635952434363307885079763128196 54
(.node 996961635952434363307885079763111816 54
.empty
.empty)
.empty)
(.node 996961635952434437112875773110816644 55
(.node 996961635952434437112875773110800264 55
.empty
.empty)
.empty))
(.node 996961635952434510926873665847431042 53
(.node 996961635952434510926873665713246084 53
(.node 996961635952434510926873665713229704 53
.empty
.empty)
.empty)
(.node 996961635953035580383368954812321546 56
.empty
.empty)))
(.node 996961635953038826217692393276198666 54
(.node 996961635953035728002357540762439434 53
(.node 996961635953035654188359648160026374 56
(.node 996961635953035654188359648160009994 56
.empty
.empty)
.empty)
(.node 996961635953035728002357540762455814 53
.empty
.empty))
(.node 996961635953038900022683086623903494 55
(.node 996961635953038900022683086623887114 55
(.node 996961635953038826217692393276215046 54
.empty
.empty)
.empty)
(.node 996961635953038973836680979226316554 53
.empty
.empty)))))
(.node 996961635953039564780737007536179712 9
(.node 996961635953039564132491328268554024 32
(.node 996961635953039564132447358675062562 44
(.node 996961635953039564132429766354816544 46
(.node 996961635953039564132429766353751844 46
(.node 996961635953039564132429762059833122 46
.empty
.empty)
.empty)
(.node 996961635953039564132447358540877604 44
(.node 996961635953039564132447358540861224 44
.empty
.empty)
.empty))
(.node 996961635953039564132491323972521768 34
(.node 996961635953039564132473745742761764 22
(.node 996961635953039564132473731787525922 34
.empty
.empty)
.empty)
(.node 996961635953039564132491323973602848 34
.empty
.empty)))
(.node 996961635953039564132491337932098824 8
(.node 996961635953039564132491333633838888 22
(.node 996961635953039564132491328402755362 32
(.node 996961635953039564132491328268570404 32
.empty
.empty)
.empty)
(.node 996961635953039564132491337929887524 20
(.node 996961635953039564132491337929871144 20
.empty
.empty)
.empty))
(.node 996961635953039564132491338064072482 20
(.node 996961635953039564132491338063023648 22
(.node 996961635953039564132491337932115204 8
.empty
.empty)
.empty)
(.node 996961635953039564132491338066300162 8
.empty
.empty))))
(.node 996961635953039564925124806849072936 20
(.node 996961635953039564924887378911596324 15
(.node 996961635953039564924852194537377572 20
(.node 996961635953039564924852185949540130 32
(.node 996961635953039564781014016820644352 9
.empty
.empty)
.empty)
(.node 996961635953039564924887378911579944 3
(.node 996961635953039564924852194539490592 8
.empty
.empty)
.empty))
(.node 996961635953039564925089687961341732 44
(.node 996961635953039564925089622479081250 44
(.node 996961635953039564924887379045781282 27
.empty
.empty)
.empty)
(.node 996961635953039564925089687977213952 44
.empty
.empty)))
(.node 996961635953039564925124863743495976 32
(.node 996961635953039564925124815441137444 2
(.node 996961635953039564925124815441121064 14
(.node 996961635953039564925124806851202336 8
.empty
.empty)
.empty)
(.node 996961635953039564925124815575322402 27
.empty
.empty))
(.node 996961635953039564925124872335560484 15
(.node 996961635953039564925124872335544104 14
(.node 996961635953039564925124863759384576 32
.empty
.empty)
.empty)
(.node 996961635953039564925124872349303304 3
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart20 : PairHints :=
(.node 997042701216151103288037314005602180 79
(.node 996961635953039565069244402096934416 22
(.node 996961635953039565069011353416634130 32
(.node 996961635953039564996909789651013122 10
(.node 996961635953039564925124872481406976 20
(.node 996961635953039564925124872469745442 1
(.node 996961635953039564925124872467647776 8
.empty
.empty)
.empty)
(.node 996961635953039564996909789646817792 9
(.node 996961635953039564925124872483504642 1
.empty
.empty)
.empty))
(.node 996961635953039565068967383687892496 10
(.node 996961635953039564997186798935477762 10
(.node 996961635953039564997186798931282432 9
.empty
.empty)
.empty)
(.node 996961635953039565068967383688941330 8
.empty
.empty)))
(.node 996961635953039565069204876576165650 1
(.node 996961635953039565069011362543373570 8
(.node 996961635953039565069011362541211410 20
(.node 996961635953039565069011362540162576 22
.empty
.empty)
.empty)
(.node 996961635953039565069204876574067984 8
(.node 996961635953039565069204820218482450 30
.empty
.empty)
.empty))
(.node 996961635953039565069244392972357136 10
(.node 996961635953039565069204876589859330 1
(.node 996961635953039565069204876587761664 20
.empty
.empty)
.empty)
(.node 996961635953039565069244392973405970 8
.empty
.empty))))
(.node 997002126477101511359744606867574538 14
(.node 996961635953039565069244449344782850 1
(.node 996961635953039565069244449328991504 8
(.node 996961635953039565069244402100145410 8
(.node 996961635953039565069244402097983250 20
.empty
.empty)
.empty)
(.node 996961635953039565069244449342685184 20
(.node 996961635953039565069244449331089170 1
.empty
.empty)
.empty))
(.node 997002126477101511359744598275526410 23
(.node 997002126477101511359744598269265152 8
(.node 997002126477101511359744598267135752 20
.empty
.empty)
.empty)
(.node 997002126477101511359744598277655810 11
.empty
.empty)))
(.node 997002126477101511359779782649744130 8
(.node 997002126477101511359779782645518090 20
(.node 997002126477101511359779782644469256 21
(.node 997002126477101511359744606867590918 2
.empty
.empty)
.empty)
(.node 997002126477101511359779782648695296 9
.empty
.empty))
(.node 997002200771642183427783015909560194 57
(.node 997002200771642183427783015775375236 57
(.node 997002200771642183427783015775358856 57
.empty
.empty)
.empty)
(.node 997042701216151103288037314005585800 79
.empty
.empty)))))
(.node 997083256115516118041370027128557318 2
(.node 997042755681888489356143251703746440 66
(.node 997042755672214647829008488645300100 79
(.node 997042740830234869177400135276597124 67
(.node 997042740830234869177400135276580744 67
(.node 997042701216151103288037314139787138 79
.empty
.empty)
.empty)
(.node 997042755672214647829008488645283720 79
(.node 997042740830234869177400135410782082 67
.empty
.empty)
.empty))
(.node 997042755675236224508282113200000900 67
(.node 997042755675236224508282113199984520 67
(.node 997042755672214647829008488779485058 79
.empty
.empty)
.empty)
(.node 997042755675236224508282113334185858 67
.empty
.empty)))
(.node 997083256115516118041370018532297480 20
(.node 997042755684910066035416876258447240 66
(.node 997042755681888489356143251837947778 66
(.node 997042755681888489356143251703762820 66
.empty
.empty)
.empty)
(.node 997042755684910066035416876392648578 66
(.node 997042755684910066035416876258463620 66
.empty
.empty)
.empty))
(.node 997083256115516118041370018538622210 10
(.node 997083256115516118041370018536492810 22
(.node 997083256115516118041370018534426880 8
.empty
.empty)
.empty)
(.node 997083256115516118041370027128540938 14
.empty
.empty))))
(.node 997123830854566890561353820422049668 79
(.node 997083256115516118041475606014627590 2
(.node 997083256115516118041475571653838336 9
(.node 997083256115516118041475571646467850 20
(.node 997083256115516118041475571645419016 21
.empty
.empty)
.empty)
(.node 997083256115516118041475606014611210 14
(.node 997083256115516118041475571654887170 8
.empty
.empty)
.empty))
(.node 997083330410056790397709181066416002 57
(.node 997083330410056790397709180932231044 57
(.node 997083330410056790397709180932214664 57
.empty
.empty)
.empty)
(.node 997123830854566890561353820422033288 79
.empty
.empty)))
(.node 997123885310630435102324995061731208 79
(.node 997123850661608847293011525895753604 67
(.node 997123850661608847293011525895737224 67
(.node 997123830854566890561353820556234626 79
.empty
.empty)
.empty)
(.node 997123850661608847293011526029938562 67
.empty
.empty))
(.node 997123885315467392759380524010065800 66
(.node 997123885310630435102324995195932546 79
(.node 997123885310630435102324995061747588 79
.empty
.empty)
.empty)
(.node 997123885315467392759380524010082180 66
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart21 : PairHints :=
(.node 997164395676189759009856961744768900 58
(.node 997164385753930724723189012975619846 34
(.node 997164385753930724723136219236536074 33
(.node 997123885323323492125491947986489218 66
(.node 997123885318486534468436419038154626 67
(.node 997123885318486534468436418903969668 67
(.node 997123885318486534468436418903953288 67
.empty
.empty)
.empty)
(.node 997123885323323492125491947852304260 66
(.node 997123885323323492125491947852287880 66
.empty
.empty)
.empty))
(.node 997164385753930724723065837608521482 32
(.node 997164385753930724723065833313570306 33
(.node 997164385753930724723065833312489226 33
.empty
.empty)
.empty)
(.node 997164385753930724723065837608537862 32
.empty
.empty)))
(.node 997164385753930724723171416494591754 34
(.node 997164385753930724723136223532584710 32
(.node 997164385753930724723136223532568330 32
(.node 997164385753930724723136219237617154 33
.empty
.empty)
.empty)
(.node 997164385753930724723171399314737922 32
(.node 997164385753930724723171399310511882 32
.empty
.empty)
.empty))
(.node 997164385753930724723188995795749634 33
(.node 997164385753930724723188995791523594 33
(.node 997164385753930724723171416494608134 34
.empty
.empty)
.empty)
(.node 997164385753930724723189012975603466 34
.empty
.empty))))
(.node 997164390724429897016241041635282818 58
(.node 997164390722014922204396153386585992 70
(.node 997164390708113382948163468905697160 58
(.node 997164390705690881864736500851183366 43
(.node 997164390705690881864736500851166986 43
.empty
.empty)
.empty)
(.node 997164390708113382948163469039898498 58
(.node 997164390708113382948163468905713540 58
.empty
.empty)
.empty))
(.node 997164390724429897016241041501081480 58
(.node 997164390722014922204396153520787330 70
(.node 997164390722014922204396153386602372 70
.empty
.empty)
.empty)
(.node 997164390724429897016241041501097860 58
.empty
.empty)))
(.node 997164395658664614270069939461689218 58
(.node 997164395658664614270069939327487880 58
(.node 997164395657451039006257596152712966 43
(.node 997164395657451039006257596152696586 43
.empty
.empty)
.empty)
(.node 997164395658664614270069939327504260 58
.empty
.empty))
(.node 997164395674984005165531882291990402 70
(.node 997164395674984005165531882157805444 70
(.node 997164395674984005165531882157789064 70
.empty
.empty)
.empty)
(.node 997164395676189759009856961744752520 58
.empty
.empty)))))
(.node 997164400624323729033371730555490060 53
(.node 997164400612233510696815272980942598 79
(.node 997164400611024584877200639511269126 79
(.node 997164400610424771519677429980893060 55
(.node 997164400610424771519677429980876680 55
(.node 997164395676189759009856961878953858 58
.empty
.empty)
.empty)
(.node 997164400611024584877200639511252746 79
(.node 997164400610424771519677430115078018 55
.empty
.empty)
.empty))
(.node 997164400611633697411349653327712130 55
(.node 997164400611633697411349653193527172 55
(.node 997164400611633697411349653193510792 55
.empty
.empty)
.empty)
(.node 997164400612233510696815272980926218 79
.empty
.empty)))
(.node 997164400612842623321036275049828226 54
(.node 997164400612841737661139156636569350 54
(.node 997164400612841737661139156636552970 54
(.node 997164400612841737661139156502368012 54
.empty
.empty)
.empty)
(.node 997164400612842623321036274915643268 54
(.node 997164400612842623321036274915626888 54
.empty
.empty)
.empty))
(.node 997164400623116278043564670582804234 66
(.node 997164400613442436516429907524357894 30
(.node 997164400613442436516429907524341514 30
.empty
.empty)
.empty)
(.node 997164400623116278043564670582820614 66
.empty
.empty))))
(.node 997164400626744605028910750917726082 67
(.node 997164400625535974357201300961644424 67
(.node 997164400624326458484961894718295820 53
(.node 997164400624323729033371730689691398 53
(.node 997164400624323729033371730689675018 53
.empty
.empty)
.empty)
(.node 997164400624326458484961894852497158 53
(.node 997164400624326458484961894852480778 53
.empty
.empty)
.empty))
(.node 997164400626744605028910750783524744 67
(.node 997164400625535974357201301095845762 67
(.node 997164400625535974357201300961660804 67
.empty
.empty)
.empty)
(.node 997164400626744605028910750783541124 67
.empty
.empty)))
(.node 997164400627950211479427225788911492 55
(.node 997164400627949916259464452532342658 55
(.node 997164400627949916259464452398157700 55
(.node 997164400627949916259464452398141320 55
.empty
.empty)
.empty)
(.node 997164400627950211479427225788895112 55
.empty
.empty))
(.node 997164400627950506708397198434406276 53
(.node 997164400627950506708397198434389896 53
(.node 997164400627950211479427225923096450 55
.empty
.empty)
.empty)
(.node 997164400627950506708397198568591234 53
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart22 : PairHints :=
(.node 997164425386751586654180751040876420 56
(.node 997164420419879930338280299619159938 80
(.node 997164405570039182380125062952406920 68
(.node 997164400627954121387530118541889416 53
(.node 997164400627953826158560145896394632 54
(.node 997164400627953530938597372639842178 54
(.node 997164400627953530938597372505657220 54
.empty
.empty)
.empty)
(.node 997164400627953826158560146030595970 54
(.node 997164400627953826158560145896411012 54
.empty
.empty)
.empty))
(.node 997164405560971353289299786755755786 43
(.node 997164400627954121387530118676090754 53
(.node 997164400627954121387530118541905796 53
.empty
.empty)
.empty)
(.node 997164405560971353289299786755772166 43
.empty
.empty)))
(.node 997164405579712138679717070066175880 56
(.node 997164405570647408641896196402073480 56
(.node 997164405570039182380125063086608258 68
(.node 997164405570039182380125062952423300 68
.empty
.empty)
.empty)
(.node 997164405570647408641896196536274818 56
(.node 997164405570647408641896196402089860 56
.empty
.empty)
.empty))
(.node 997164420419879930338280299484958600 80
(.node 997164405579712138679717070200377218 56
(.node 997164405579712138679717070066192260 56
.empty
.empty)
.empty)
(.node 997164420419879930338280299484974980 80
.empty
.empty))))
(.node 997164420431366717872979237410443138 66
(.node 997164420429553771865415062677622658 66
(.node 997164420421692876345844474351980418 68
(.node 997164420421692876345844474217795460 68
(.node 997164420421692876345844474217779080 68
.empty
.empty)
.empty)
(.node 997164420429553771865415062543437700 66
(.node 997164420429553771865415062543421320 66
.empty
.empty)
.empty))
(.node 997164420431366717872979237276241800 66
(.node 997164420430158234775222376056524550 70
(.node 997164420430158234775222376056508170 70
.empty
.empty)
.empty)
(.node 997164420431366717872979237276258180 66
.empty
.empty)))
(.node 997164425372852333929522078223437698 56
(.node 997164425372852333929522078089236360 56
(.node 997164425368011981855384167961890566 43
(.node 997164425368011981855384167961874186 43
.empty
.empty)
.empty)
(.node 997164425372852333929522078089252740 56
.empty
.empty))
(.node 997164425381915514224667978171420546 68
(.node 997164425381915514224667978037235588 68
(.node 997164425381915514224667978037219208 68
.empty
.empty)
.empty)
(.node 997164425386751586654180751040860040 56
.empty
.empty)))))
(.node 997164445179284884699491860814532358 53
(.node 997164440232363160062848257743687430 70
(.node 997164440227526202405792728795352838 67
(.node 997164440226921739495985415282265988 80
(.node 997164440226921739495985415282249608 80
(.node 997164425386751586654180751175061378 56
.empty
.empty)
.empty)
(.node 997164440227526202405792728795336458 67
(.node 997164440226921739495985415416450946 80
.empty
.empty)
.empty))
(.node 997164440231758697153040944364785538 66
(.node 997164440231758697153040944230600580 66
(.node 997164440231758697153040944230584200 66
.empty
.empty)
.empty)
(.node 997164440232363160062848257743671050 70
.empty
.empty)))
(.node 997164440238406165847442918385127298 66
(.node 997164440233569208190387389436792706 68
(.node 997164440233569208190387389302607748 68
(.node 997164440233569208190387389302591368 68
.empty
.empty)
.empty)
(.node 997164440238406165847442918250942340 66
(.node 997164440238406165847442918250925960 66
.empty
.empty)
.empty))
(.node 997164445179284884699491860680331020 53
(.node 997164440242034567214240441954242310 54
(.node 997164440242034567214240441954225930 54
.empty
.empty)
.empty)
(.node 997164445179284884699491860814515978 53
.empty
.empty))))
(.node 997164445184122948269487884357603202 67
(.node 997164445179892962819865649780100994 55
(.node 997164445179287466613158232319889158 53
(.node 997164445179287466613158232319872778 53
(.node 997164445179287466613158232185687820 53
.empty
.empty)
.empty)
(.node 997164445179892962819865649645916036 55
(.node 997164445179892962819865649645899656 55
.empty
.empty)
.empty))
(.node 997164445184122948269487884223401864 67
(.node 997164445180492776609734397634055942 79
(.node 997164445180492776609734397634039562 79
.empty
.empty)
.empty)
(.node 997164445184122948269487884223418244 67
.empty
.empty)))
(.node 997164445185328479888192931512749830 79
(.node 997164445184728666386554542630637442 55
(.node 997164445184728666386554542496452484 55
(.node 997164445184728666386554542496436104 55
.empty
.empty)
.empty)
(.node 997164445185328479888192931512733450 79
.empty
.empty))
(.node 997164445188957470956325683645124482 67
(.node 997164445188957470956325683510939524 67
(.node 997164445188957470956325683510923144 67
.empty
.empty)
.empty)
(.node 997164445189560827331695754926411532 54
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart23 : PairHints :=
(.node 997164455081598781028409527353479042 70
(.node 997164445193794577313233708978311044 53
(.node 997164445193792215544524322731724674 55
(.node 997164445190164183166651466465185542 30
(.node 997164445189564369971257833856470916 54
(.node 997164445189564369971257833856454536 54
(.node 997164445189560827331695755060612870 54
.empty
.empty)
.empty)
(.node 997164445190164183166651466465169162 30
(.node 997164445189564369971257833990655874 54
.empty
.empty)
.empty))
(.node 997164445193792215544524322597523336 55
(.node 997164445192582698888667378358456070 66
(.node 997164445192582698888667378358439690 66
.empty
.empty)
.empty)
(.node 997164445193792215544524322597539716 55
.empty
.empty)))
(.node 997164445193793396424375416294739842 55
(.node 997164445193793174541028975005142914 54
(.node 997164445193793174541028974870957956 54
(.node 997164445193793174541028974870941576 54
.empty
.empty)
.empty)
(.node 997164445193793396424375416160554884 55
(.node 997164445193793396424375416160538504 55
.empty
.empty)
.empty))
(.node 997164445193794355420880068568158082 54
(.node 997164445193794355420880068433973124 54
(.node 997164445193794355420880068433956744 54
.empty
.empty)
.empty)
(.node 997164445193794577313233708978294664 53
.empty
.empty))))
(.node 997164450141320320120223021577817992 82
(.node 997164450128629698067273798448091012 70
(.node 997164445193795536309738361251729284 53
(.node 997164445193795536309738361251712904 53
(.node 997164445193794577313233709112496002 53
.empty
.empty)
.empty)
(.node 997164450128629698067273798448074632 70
(.node 997164445193795536309738361385914242 53
.empty
.empty)
.empty))
(.node 997164450131048213789289710341361540 66
(.node 997164450131048213789289710341345160 66
(.node 997164450128629698067273798582275970 70
.empty
.empty)
.empty)
(.node 997164450131048213789289710475546498 66
.empty
.empty)))
(.node 997164450143738835842238933605289858 66
(.node 997164450143738835842238933471088520 66
(.node 997164450141320320120223021712019330 82
(.node 997164450141320320120223021577834372 82
.empty
.empty)
.empty)
(.node 997164450143738835842238933471104900 66
.empty
.empty))
(.node 997164455081598781028409527219277704 70
(.node 997164450144343298752046246984191750 68
(.node 997164450144343298752046246984175370 68
.empty
.empty)
.empty)
(.node 997164455081598781028409527219294084 70
.empty
.empty)))))
(.node 997164460033355839981617372200439682 58
(.node 997164455094290067164145404027080578 66
(.node 997164455093080772409649300661342082 82
(.node 997164455082808075782905630719217538 66
(.node 997164455082808075782905630585032580 66
(.node 997164455082808075782905630585016200 66
.empty
.empty)
.empty)
(.node 997164455093080772409649300527157124 82
(.node 997164455093080772409649300527140744 82
.empty
.empty)
.empty))
(.node 997164455094290067164145403892879240 66
(.node 997164455093685235319456614040243974 67
(.node 997164455093685235319456614040227594 67
.empty
.empty)
.empty)
(.node 997164455094290067164145403892895620 66
.empty
.empty)))
(.node 997164460032147209309907922244358024 58
(.node 997164455097312381875311562340716298 54
(.node 997164455094894530073952717405982470 68
(.node 997164455094894530073952717405966090 68
.empty
.empty)
.empty)
(.node 997164455097312381875311562340732678 54
.empty
.empty))
(.node 997164460033355839981617372066238344 58
(.node 997164460032147209309907922378559362 58
(.node 997164460032147209309907922244374404 58
.empty
.empty)
.empty)
(.node 997164460033355839981617372066254724 58
.empty
.empty))))
(.node 997164460034568233032513121238421380 55
(.node 997164460034565061111266767313309570 54
(.node 997164460034564765891303993922555778 54
(.node 997164460034564765891303993788370820 54
(.node 997164460034564765891303993788354440 54
.empty
.empty)
.empty)
(.node 997164460034565061111266767179124612 54
(.node 997164460034565061111266767179108232 54
.empty
.empty)
.empty))
(.node 997164460034565356340236739958804354 53
(.node 997164460034565356340236739824619396 53
(.node 997164460034565356340236739824603016 53
.empty
.empty)
.empty)
(.node 997164460034568233032513121238405000 55
.empty
.empty)))
(.node 997164460034568823481445867274653576 53
(.node 997164460034568528252475894629175172 55
(.node 997164460034568528252475894629158792 55
(.node 997164460034568233032513121372606338 55
.empty
.empty)
.empty)
(.node 997164460034568528252475894763360130 55
.empty
.empty))
(.node 997164460035775757007664539544080264 56
(.node 997164460034568823481445867408854914 53
(.node 997164460034568823481445867274669956 53
.empty
.empty)
.empty)
(.node 997164460035775757007664539544096644 56
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart24 : PairHints :=
(.node 997164460048470733194776700132003714 54
(.node 997164460045447975617637583370620804 55
(.node 997164460044239492519880722150887174 55
(.node 997164460040610279694502338965802882 56
(.node 997164460038799326043384515921448834 55
(.node 997164460038799326043384515787263876 55
(.node 997164460038799326043384515787247496 55
.empty
.empty)
.empty)
(.node 997164460040610279694502338831617924 56
(.node 997164460040610279694502338831601544 56
.empty
.empty)
.empty))
(.node 997164460043635029610073408771985282 55
(.node 997164460043635029610073408637800324 55
(.node 997164460043635029610073408637783944 55
.empty
.empty)
.empty)
(.node 997164460044239492519880722150870794 55
.empty
.empty)))
(.node 997164460045446794737786489941790594 55
(.node 997164460045445983279205630325821314 54
(.node 997164460045445983279205630191636356 54
(.node 997164460045445983279205630191619976 54
.empty
.empty)
.empty)
(.node 997164460045446794737786489807605636 55
(.node 997164460045446794737786489807589256 55
.empty
.empty)
.empty))
(.node 997164460045447164159056723888836482 54
(.node 997164460045447164159056723754651524 54
(.node 997164460045447164159056723754635144 54
.empty
.empty)
.empty)
(.node 997164460045447975617637583370604424 55
.empty
.empty))))
(.node 997164460047259150305425117758902152 55
(.node 997164460045449156506495876188376964 53
(.node 997164460045448345047915016572407684 53
(.node 997164460045448345047915016572391304 53
(.node 997164460045447975617637583504805762 55
.empty
.empty)
.empty)
(.node 997164460045449156506495876188360584 53
(.node 997164460045448345047915016706592642 53
.empty
.empty)
.empty))
(.node 997164460046050224413752894546284420 55
(.node 997164460046050224413752894546268040 55
(.node 997164460045449156506495876322561922 53
.empty
.empty)
.empty)
(.node 997164460046050224413752894680469378 55
.empty
.empty)))
(.node 997164460048468076215111739481018248 54
(.node 997164460047863613215232431271989002 55
(.node 997164460047259150305425117893103490 55
(.node 997164460047259150305425117758918532 55
.empty
.empty)
.empty)
(.node 997164460047863613215232431272005382 55
.empty
.empty))
(.node 997164460048470733194776699997802376 54
(.node 997164460048468076215111739615219586 54
(.node 997164460048468076215111739481034628 54
.empty
.empty)
.empty)
(.node 997164460048470733194776699997818756 54
.empty
.empty)))))
(.node 997204950576768717187387548872756744 19
(.node 997164460049075196104583960884940616 20
(.node 997164460049072539124919039032299336 22
(.node 997164460048471397439692940261199746 56
(.node 997164460048471397439692940127014788 56
(.node 997164460048471397439692940126998408 56
.empty
.empty)
.empty)
(.node 997164460049072539124857481413529412 22
(.node 997164460049072539124857466384813890 34
.empty
.empty)
.empty))
(.node 997164460049075196104364058572492610 32
(.node 997164460049072539124919052994121478 56
(.node 997164460049072539124919052994105098 56
.empty
.empty)
.empty)
(.node 997164460049075196104364112246476612 20
.empty
.empty)))
(.node 997204950576768717187387542563983104 54
(.node 997204950575559791277700920841867008 58
(.node 997164460049075196104584013510905606 58
(.node 997164460049075196104584013510889226 58
.empty
.empty)
.empty)
(.node 997204950575559791277700925002616328 58
(.node 997204950575559791277700925001600768 58
.empty
.empty)
.empty))
(.node 997204950576768717187387546724732424 54
(.node 997204950576768717187387546723716864 54
(.node 997204950576768717187387542564507522 7
.empty
.empty)
.empty)
(.node 997204950576768717187387548871200644 7
.empty
.empty))))
(.node 997204950588857605656018829862539008 54
(.node 997204950588855023895474845687779072 53
(.node 997204950588854728666504873043299848 58
(.node 997204950588854728666504873042284288 58
(.node 997204950588854728666504868882550528 58
.empty
.empty)
.empty)
(.node 997204950588855023895474841528569730 7
(.node 997204950588855023895474841528045312 53
.empty
.empty)
.empty))
(.node 997204950588855023895474847836818952 19
(.node 997204950588855023895474847835262852 7
(.node 997204950588855023895474845688794632 53
.empty
.empty)
.empty)
(.node 997204950588857605656018825702805248 54
.empty
.empty)))
(.node 997204950588857900884988802509049352 53
(.node 997204950588857900884988798348824450 7
(.node 997204950588857900884988798348300032 53
(.node 997204950588857605656018829863554568 54
.empty
.empty)
.empty)
(.node 997204950588857900884988802508033792 53
.empty
.empty))
(.node 997204950588858565472196142079150592 9
(.node 997204950588857900884988804657073672 19
(.node 997204950588857900884988804655517572 7
.empty
.empty)
.empty)
(.node 997204950588858565472196203267492352 9
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart25 : PairHints :=
(.node 997204960494188653039924290940063624 58
(.node 997204955540618723010034008884252176 55
(.node 997204955531551926900848146604099072 9
(.node 997204955528528874328908648603455362 31
(.node 997204950588858565760426579433947136 22
(.node 997204950588858565760426579419205136 10
(.node 997204950588858565760426518230863376 10
.empty
.empty)
.empty)
(.node 997204955528528874328908648469270404 19
(.node 997204955528528874328908648469254024 7
.empty
.empty)
.empty))
(.node 997204955528528948025839339173318530 58
(.node 997204955528528948025839339039133572 58
(.node 997204955528528948025839339039117192 58
.empty
.empty)
.empty)
(.node 997204955531551926900848082732058112 9
.empty
.empty)))
(.node 997204955540615181036995947433332612 19
(.node 997204955536387630179306663302924800 9
(.node 997204955536387630179306599430883840 9
(.node 997204955531551926900848146610388992 21
.empty
.empty)
.empty)
(.node 997204955540615181036995947433316232 7
(.node 997204955536387630179306663313408000 21
.empty
.empty)
.empty))
(.node 997204955540618058026509904253587332 19
(.node 997204955540618058026509904253570952 7
(.node 997204955540615181036995947567517570 31
.empty
.empty)
.empty)
(.node 997204955540618058026509904387772290 31
.empty
.empty))))
(.node 997204955541223333457765180016689152 18
(.node 997204955541219570078788562168860552 58
(.node 997204955540618870583986598561320464 19
(.node 997204955540618723010034070087335936 55
(.node 997204955540618723010034070072593936 55
.empty
.empty)
.empty)
(.node 997204955540618870583986662448103424 31
(.node 997204955540618870583986662433361424 31
.empty
.empty)
.empty))
(.node 997204955541223333457765116129709632 6
(.node 997204955541219570078788562303061890 58
(.node 997204955541219570078788562168876932 58
.empty
.empty)
.empty)
(.node 997204955541223333457765180001750592 6
.empty
.empty)))
(.node 997204955543641185133023235372486352 18
(.node 997204955541223333493793977036242944 19
(.node 997204955541223333493793977020714704 7
(.node 997204955541223333493793913148673744 7
.empty
.empty)
.empty)
(.node 997204955543641185133023181161762512 30
.empty
.empty))
(.node 997204960480289400315265617988456324 58
(.node 997204960480289400315265617988439944 58
(.node 997204955543641185133023235385655872 6
.empty
.empty)
.empty)
(.node 997204960480289400315265618122641282 58
.empty
.empty)))))
(.node 997204965432049557564873108641845124 55
(.node 997204965430840557850195793706225538 58
(.node 997204965429631484501664570994610056 55
(.node 997204965429631336882675985044492168 58
(.node 997204960494188653039924291074264962 58
(.node 997204960494188653039924290940080004 58
.empty
.empty)
.empty)
(.node 997204965429631336882675985178693506 58
(.node 997204965429631336882675985044508548 58
.empty
.empty)
.empty))
(.node 997204965430840557850195793572024200 58
(.node 997204965429631484501664571128811394 55
(.node 997204965429631484501664570994626436 55
.empty
.empty)
.empty)
(.node 997204965430840557850195793572040580 58
.empty
.empty)))
(.node 997204965432049262489025523461132162 55
(.node 997204965430840705469184379656343426 55
(.node 997204965430840705469184379522158468 55
(.node 997204965430840705469184379522142088 55
.empty
.empty)
.empty)
(.node 997204965432049262489025523326947204 55
(.node 997204965432049262489025523326930824 55
.empty
.empty)
.empty))
(.node 997204965432049336303023416063561602 54
(.node 997204965432049336303023415929376644 54
(.node 997204965432049336303023415929360264 54
.empty
.empty)
.empty)
(.node 997204965432049557564873108641828744 55
.empty
.empty))))
(.node 997204965443533835369600502556266370 67
(.node 997204965442929151098864303320092552 70
(.node 997204965432049631378871001244274564 54
(.node 997204965432049631378871001244258184 54
(.node 997204965432049557564873108776030082 55
.empty
.empty)
.empty)
(.node 997204965432049705309953677056740592 6
(.node 997204965432049631378871001378459522 54
.empty
.empty)
.empty))
(.node 997204965443533835369600502422065032 67
(.node 997204965442929151098864303454293890 70
(.node 997204965442929151098864303320108932 70
.empty
.empty)
.empty)
(.node 997204965443533835369600502422081412 67
.empty
.empty)))
(.node 997204965444739367907039893022871428 55
(.node 997204965444134904943189383041257346 58
(.node 997204965444134904943189382907072388 58
(.node 997204965444134904943189382907056008 58
.empty
.empty)
.empty)
(.node 997204965444739367907039893022855048 55
.empty
.empty))
(.node 997204965444739884541974746456690564 55
(.node 997204965444739884541974746456674184 55
(.node 997204965444739367907039893157056386 55
.empty
.empty)
.empty)
(.node 997204965444739884541974746590875522 55
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart26 : PairHints :=
(.node 997204995140797480772572761314691584 9
(.node 997204965445948884103529674195898244 53
(.node 997204965444743351728219870314631042 53
(.node 997204965444743277914221977578000264 56
(.node 997204965444742761279287124144181128 54
(.node 997204965444739958355972639193304962 53
(.node 997204965444739958355972639059120004 53
.empty
.empty)
.empty)
(.node 997204965444742761279287124278382466 54
(.node 997204965444742761279287124144197508 54
.empty
.empty)
.empty))
(.node 997204965444743351728219870180429704 53
(.node 997204965444743277914221977712201602 56
(.node 997204965444743277914221977578016644 56
.empty
.empty)
.empty)
(.node 997204965444743351728219870180446084 53
.empty
.empty)))
(.node 997204965445948588874559701684588418 55
(.node 997204965445344125910709191568789378 58
(.node 997204965445344125910709191434604420 58
(.node 997204965445344125910709191434588040 58
.empty
.empty)
.empty)
(.node 997204965445948588874559701550403460 55
(.node 997204965445948588874559701550387080 55
.empty
.empty)
.empty))
(.node 997204965445948810289531781727653762 55
(.node 997204965445948810289531781593468804 55
(.node 997204965445948810289531781593452424 55
.empty
.empty)
.empty)
(.node 997204965445948884103529674195881864 53
.empty
.empty))))
(.node 997204965446553273370467074919304432 5
(.node 997204965445951908585931427399896964 56
(.node 997204965445951687170959347356831620 54
(.node 997204965445951687170959347356815240 54
(.node 997204965445948884103529674330083202 53
.empty
.empty)
.empty)
(.node 997204965445951908585931427399880584 56
(.node 997204965445951687170959347491016578 54
.empty
.empty)
.empty))
(.node 997204965445951982399929320002326404 53
(.node 997204965445951982399929320002310024 53
(.node 997204965445951908585931427534081922 56
.empty
.empty)
.empty)
(.node 997204965445951982399929320136511362 53
.empty
.empty)))
(.node 997204975349472518233051588059500420 57
(.node 997204975333756852206488426807033856 21
(.node 997204975333756852206488426800743936 9
(.node 997204975333756852206488362928702976 9
.empty
.empty)
.empty)
(.node 997204975349472518233051588059484040 57
.empty
.empty))
(.node 997204980300023454334995285090537348 56
(.node 997204980300023454334995285090520968 56
(.node 997204975349472518233051588193685378 57
.empty
.empty)
.empty)
(.node 997204980300023454334995285224722306 56
.empty
.empty)))))
(.node 997205014946024646461971013172201984 9
(.node 997205009997890232996022537250410370 70
(.node 997205000107064083189310059628220296 56
(.node 997204995156513147087366362597183368 57
(.node 997204995140797480772572825197215744 21
(.node 997204995140797480772572825186732544 9
.empty
.empty)
.empty)
(.node 997204995156513147087366362731384706 57
(.node 997204995156513147087366362597199748 57
.empty
.empty)
.empty))
(.node 997205009997890232996022537116209032 70
(.node 997205000107064083189310059762421634 56
(.node 997205000107064083189310059628236676 56
.empty
.empty)
.empty)
(.node 997205009997890232996022537116225412 70
.empty
.empty)))
(.node 997205010008767909041407585647333250 82
(.node 997205009998494917266758736352382850 66
(.node 997205009998494917266758736218197892 66
(.node 997205009998494917266758736218181512 66
.empty
.empty)
.empty)
(.node 997205010008767909041407585513148292 82
(.node 997205010008767909041407585513131912 82
.empty
.empty)
.empty))
(.node 997205010009372593312143784749305730 66
(.node 997205010009372593312143784615120772 66
(.node 997205010009372593312143784615104392 66
.empty
.empty)
.empty)
(.node 997205014946024646461970950910380544 9
.empty
.empty))))
(.node 997205014947834345941666207230349192 58
(.node 997205014947233572659888011046030864 54
(.node 997205014946024646750201389323914768 10
(.node 997205014946024646750201327062093328 10
(.node 997205014946024646461971013182685184 21
.empty
.empty)
.empty)
(.node 997205014947233572659887948784209424 54
(.node 997205014946024646750201389338656768 22
.empty
.empty)
.empty))
(.node 997205014947233646446864307494850064 30
(.node 997205014947233646446864243622809104 18
(.node 997205014947233572659888011060772864 54
.empty
.empty)
.empty)
(.node 997205014947233646446864307509592064 30
.empty
.empty)))
(.node 997205014947838109338657223587921920 19
(.node 997205014947838109338657159700680320 7
(.node 997205014947834345941666207364550530 58
(.node 997205014947834345941666207230365572 58
.empty
.empty)
.empty)
(.node 997205014947838109338657223572721280 7
.empty
.empty))
(.node 997205014947838109356671622097731584 18
(.node 997205014947838109356671622082203344 6
(.node 997205014947838109356671558210162384 6
.empty
.empty)
.empty)
(.node 997205014949647291949230381963169672 58
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart27 : PairHints :=
(.node 997205014961738763664593526443216770 54
(.node 997205014952067356513201342232661890 55
(.node 997205014950255074516366226871570312 55
(.node 997205014950252197743025052165115780 54
(.node 997205014950251754913080892078985092 54
(.node 997205014950251754913080892078968712 54
(.node 997205014949647291949230382097371010 58
.empty
.empty)
.empty)
(.node 997205014950252197743025052165099400 54
(.node 997205014950251754913080892213170050 54
.empty
.empty)
.empty))
(.node 997205014950252345362013638115233668 53
(.node 997205014950252345362013638115217288 53
(.node 997205014950252197743025052299300738 54
.empty
.empty)
.empty)
(.node 997205014950252345362013638249418626 53
.empty
.empty)))
(.node 997205014950255664965298972907818888 53
(.node 997205014950255517346310386957701000 56
(.node 997205014950255074516366227005771650 55
(.node 997205014950255074516366226871586692 55
.empty
.empty)
.empty)
(.node 997205014950255517346310387091902338 56
(.node 997205014950255517346310386957717380 56
.empty
.empty)
.empty))
(.node 997205014952067356513201342098460552 55
(.node 997205014950255664965298973042020226 53
(.node 997205014950255664965298972907835268 53
.empty
.empty)
.empty)
(.node 997205014952067356513201342098476932 55
.empty
.empty))))
(.node 997205014961132750561751275268509572 55
(.node 997205014956901879200039141520183170 55
(.node 997205014953881999801364283339050882 56
(.node 997205014953881999801364283204865924 56
(.node 997205014953881999801364283204849544 56
.empty
.empty)
.empty)
(.node 997205014956901879200039141385998212 55
(.node 997205014956901879200039141385981832 55
.empty
.empty)
.empty))
(.node 997205014958717703368053176189587330 56
(.node 997205014958717703368053176055402372 56
(.node 997205014958717703368053176055385992 56
.empty
.empty)
.empty)
(.node 997205014961132750561751275268493192 55
.empty
.empty)))
(.node 997205014961738099167475707047071624 56
(.node 997205014961737582784742432746016644 54
(.node 997205014961737582784742432746000264 54
(.node 997205014961132750561751275402694530 55
.empty
.empty)
.empty)
(.node 997205014961737582784742432880201602 54
.empty
.empty))
(.node 997205014961738763664593526309015432 54
(.node 997205014961738099167475707181272962 56
(.node 997205014961738099167475707047088004 56
.empty
.empty)
.empty)
(.node 997205014961738763664593526309031812 54
.empty
.empty)))))
(.node 997205019900803428902801936001552264 58
(.node 997205014962946139399259610087460740 56
(.node 997205014961739944553451819260972930 53
(.node 997205014961739280047326800744288130 56
(.node 997205014961739280047326800610103172 56
(.node 997205014961739280047326800610086792 56
.empty
.empty)
.empty)
(.node 997205014961739944553451819126787972 53
(.node 997205014961739944553451819126771592 53
.empty
.empty)
.empty))
(.node 997205014961740460936185093562044290 53
(.node 997205014961740460936185093427859332 53
(.node 997205014961740460936185093427842952 53
.empty
.empty)
.empty)
(.node 997205014962946139399259610087444360 56
.empty
.empty)))
(.node 997205014963553406952756467415420804 54
(.node 997205014963550602363110120203259780 54
(.node 997205014963550602363110120203243400 54
(.node 997205014962946139399259610221645698 56
.empty
.empty)
.empty)
(.node 997205014963553406952756467415404424 54
(.node 997205014963550602363110120337444738 54
.empty
.empty)
.empty))
(.node 997205014963553775977709934153863044 55
(.node 997205014963553775977709934153846664 55
(.node 997205014963553406952756467549605762 54
.empty
.empty)
.empty)
(.node 997205014963553775977709934288048002 55
.empty
.empty))))
(.node 997205019902012354812488557857869698 54
(.node 997205019902012207202507171028291464 54
(.node 997205019901407744238656660912492424 58
(.node 997205019900803428902801936135753602 58
(.node 997205019900803428902801936001568644 58
.empty
.empty)
.empty)
(.node 997205019901407744238656661046693762 58
(.node 997205019901407744238656660912508804 58
.empty
.empty)
.empty))
(.node 997205019902012354812488557723668360 54
(.node 997205019902012207202507171162492802 54
(.node 997205019902012207202507171028307844 54
.empty
.empty)
.empty)
(.node 997205019902012354812488557723684740 54
.empty
.empty)))
(.node 997205019902015231729944920506011524 55
(.node 997205019902012502431477143807987586 53
(.node 997205019902012502431477143673802628 53
(.node 997205019902012502431477143673786248 53
.empty
.empty)
.empty)
(.node 997205019902015231729944920505995144 55
.empty
.empty))
(.node 997205019902015379339926307201388420 56
(.node 997205019902015379339926307201372040 56
(.node 997205019902015231729944920640196482 55
.empty
.empty)
.empty)
(.node 997205019902015379339926307335573378 56
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart28 : PairHints :=
(.node 997205019914709248821473236884164484 53
(.node 997205019914101833685016590625050500 54
(.node 997205019909269229909922420002131842 57
(.node 997205019905036734550184656184561544 55
(.node 997205019904433526343233527017394056 57
(.node 997205019902015526958914893285691266 53
(.node 997205019902015526958914893151506308 53
.empty
.empty)
.empty)
(.node 997205019904433526343233527151595394 57
(.node 997205019904433526343233527017410436 57
.empty
.empty)
.empty))
(.node 997205019909269229909922419867930504 57
(.node 997205019905036734550184656318762882 55
(.node 997205019905036734550184656184577924 55
.empty
.empty)
.empty)
(.node 997205019909269229909922419867946884 57
.empty
.empty)))
(.node 997205019912892907775329969037119362 55
(.node 997205019909871257237022455606284162 55
(.node 997205019909871257237022455472099204 55
(.node 997205019909871257237022455472082824 55
.empty
.empty)
.empty)
(.node 997205019912892907775329968902934404 55
(.node 997205019912892907775329968902918024 55
.empty
.empty)
.empty))
(.node 997205019913497370721166080643436418 56
(.node 997205019913497370721166080509251460 56
(.node 997205019913497370721166080509235080 56
.empty
.empty)
.empty)
(.node 997205019914101833685016590625034120 54
.empty
.empty))))
(.node 997205019914706960821725746832101256 54
(.node 997205019914104933494625711227965316 54
(.node 997205019914104712079653631184899972 55
(.node 997205019914104712079653631184883592 55
(.node 997205019914101833685016590759235458 54
.empty
.empty)
.empty)
(.node 997205019914104933494625711227948936 54
(.node 997205019914104712079653631319084930 55
.empty
.empty)
.empty))
(.node 997205019914706887052763850503393156 57
(.node 997205019914706887052763850503376776 57
(.node 997205019914104933494625711362150274 54
.empty
.empty)
.empty)
(.node 997205019914706887052763850637578114 57
.empty
.empty)))
(.node 997205019914708067932614944200593282 57
(.node 997205019914708067932614944066391944 57
(.node 997205019914706960821725746966302594 54
(.node 997205019914706960821725746832117636 54
.empty
.empty)
.empty)
(.node 997205019914708067932614944066408324 57
.empty
.empty))
(.node 997205019914708141701576840529317762 54
(.node 997205019914708141701576840395132804 54
(.node 997205019914708141701576840395116424 54
.empty
.empty)
.empty)
(.node 997205019914709248821473236884148104 53
.empty
.empty)))))
(.node 997205024868279842465740552773864900 15
(.node 997205024868279842393700546628488736 5
(.node 997205024851358423639713821277818576 19
(.node 997205019914709322590435133212888964 53
(.node 997205019914709322590435133212872584 53
(.node 997205019914709248821473237018349442 53
.empty
.empty)
.empty)
(.node 997205024851358423639713768140574416 31
(.node 997205019914709322590435133347073922 53
.empty
.empty)
.empty))
(.node 997205024868279842321642952590036128 5
(.node 997205024853168049233344719980793072 5
(.node 997205024851358423639713821290726016 7
.empty
.empty)
.empty)
(.node 997205024868279842321642952590560544 5
.empty
.empty)))
(.node 997205024868279842465599815285491136 45
(.node 997205024868279842447743742154575008 5
(.node 997205024868279842429729343646928416 5
(.node 997205024868279842429729343645092960 5
.empty
.empty)
.empty)
(.node 997205024868279842465599815277088196 45
(.node 997205024868279842465599780925738434 45
.empty
.empty)
.empty))
(.node 997205024868279842465670184029669824 45
(.node 997205024868279842465670184025460164 45
(.node 997205024868279842465670166849785282 45
.empty
.empty)
.empty)
(.node 997205024868279842465740552773848520 3
.empty
.empty))))
(.node 2722258935436848674759974352906625220608 34
(.node 2722258935431898123233576809905581457408 46
(.node 997205024868279842465758140665892528 4
(.node 997205024868279842465758140664057072 4
(.node 997205024868279842465740552908049858 27
.empty
.empty)
.empty)
(.node 2722258935431898123233576598850888531968 34
(.node 997205024868279842465758140666416944 4
.empty
.empty)
.empty))
(.node 2722258935436848674464898505321310322688 34
(.node 2722258935431898123528652657490896355328 46
(.node 2722258935431898123528652446436203429888 34
.empty
.empty)
.empty)
(.node 2722258935436848674464898716376003248128 46
.empty
.empty)))
(.node 2722258935436851092611613832802086158336 45
(.node 2722258935436851092316537985216771260416 45
(.node 2722258935436851092316537734589323411456 33
(.node 2722258935436848674759974563961318146048 46
.empty
.empty)
.empty)
(.node 2722258935436851092611613582174638309376 33
.empty
.empty))
(.node 2722258935441801643842935488646133841920 33
(.node 2722258935441801643547859896085239562240 45
(.node 2722258935441801643547859641060818944000 33
.empty
.empty)
.empty)
(.node 2722258935441801643842935743670554460160 45
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart29 : PairHints :=
(.node 2722259097701079681687042924282666549248 20
(.node 2722259016571441267670657038852365090816 21
(.node 2722259016497146122313678678388467859456 21
(.node 2722258935441802852768755380289961721856 44
(.node 2722258935441802852473679255695362359296 32
(.node 2722258935441802247493189030283553804162 80
(.node 2722258935441802247493189030283419619204 80
.empty
.empty)
.empty)
(.node 2722258935441802852768755103280677257216 32
(.node 2722258935441802852473679532704646823936 44
.empty
.empty)
.empty))
(.node 2722258976006621455681973593716114853762 68
(.node 2722258976006621455681973593715980668804 68
(.node 2722258976006621455681973593715980652424 68
.empty
.empty)
.empty)
(.node 2722259016497146122313678678388453150216 9
.empty
.empty)))
(.node 2722259016571441267080361228493657210880 20
(.node 2722259016571441267079856548326114590720 22
(.node 2722259016497146122313678801533762830336 20
(.node 2722259016497146122313678801533755459336 8
.empty
.empty)
.empty)
(.node 2722259016571441267080360951484372746240 20
(.node 2722259016571441267079856825335399055360 22
.empty
.empty)
.empty))
(.node 2722259016571441267670656761843080626176 21
(.node 2722259016571441267670152635694106935296 21
(.node 2722259016571441267670152358684822470656 21
.empty
.empty)
.empty)
(.node 2722259016571441267670656761843089016834 1
.empty
.empty))))
(.node 2722259057061965329617019649428273793794 11
(.node 2722259057061965329617019596651714580234 21
(.node 2722259016571441267670729096446410360848 4
(.node 2722259016571441267670728819437125896208 4
(.node 2722259016571441267670657038852373481474 1
.empty
.empty)
.empty)
(.node 2722259057061965329617019596651713563648 10
(.node 2722259057061965329617019596651712482568 22
.empty
.empty)
.empty))
(.node 2722259057061965329617019649428265403136 8
(.node 2722259057061965329617019649428261177096 20
(.node 2722259057061965329617019596651715661314 9
.empty
.empty)
.empty)
(.node 2722259057061965329617019649428269567754 23
.empty
.empty)))
(.node 2722259097626784536920360497322760604424 8
(.node 2722259097626784536920360444546202471944 9
(.node 2722259057061965329617019649445453664006 2
(.node 2722259057061965329617019649445453647626 14
.empty
.empty)
.empty)
(.node 2722259097626784536920360444546217181184 21
.empty
.empty))
(.node 2722259097701079681686826751500555911168 22
(.node 2722259097701079681686826474491271446528 22
(.node 2722259097626784536920360497322772168704 20
.empty
.empty)
.empty)
(.node 2722259097701079681687042647273382084608 20
.empty
.empty)))))
(.node 2722259178771280050036901549715482476544 46
(.node 2722259138191603744223701222071975546634 21
(.node 2722259097701079682277338734641378624514 1
(.node 2722259097701079682277338457632089964544 21
(.node 2722259097701079682277122561859263791104 21
(.node 2722259097701079682277122284849979326464 21
.empty
.empty)
.empty)
(.node 2722259097701079682277338734641374429184 21
(.node 2722259097701079682277338457632094159874 1
.empty
.empty)
.empty))
(.node 2722259138191603744223701222071973448968 22
(.node 2722259097701079682277410792235415503888 4
(.node 2722259097701079682277410515226131039248 4
.empty
.empty)
.empty)
(.node 2722259138191603744223701222071974530048 10
.empty
.empty)))
(.node 2722259138191603744223701345251638660874 14
(.node 2722259138191603744223701345217270517514 22
(.node 2722259138191603744223701345217266322184 20
(.node 2722259138191603744223701222071976627714 9
.empty
.empty)
.empty)
(.node 2722259138191603744223701345217278936834 10
(.node 2722259138191603744223701345217274741504 8
.empty
.empty)
.empty))
(.node 2722259178761378947574239722376129413120 46
(.node 2722259178761378947574239722312257372160 46
(.node 2722259138191603744223701345251638677254 2
.empty
.empty)
.empty)
(.node 2722259178771280050036901549651610435584 46
.empty
.empty))))
(.node 2722259219321255461515863740727701798912 33
(.node 2722259219321250625813161742963306398736 4
(.node 2722259219321250625812873512525966344192 21
(.node 2722259219321248207961234283319141597184 34
(.node 2722259219321248207961234283267614572544 22
.empty
.empty)
.empty)
(.node 2722259219321250625813161742902118056976 4
(.node 2722259219321250625812873512587154685952 33
.empty
.empty)
.empty))
(.node 2722259219321253043664224511459688710144 34
(.node 2722259219321253043664224511408161685504 22
(.node 2722259219321250625813161742963310657536 16
.empty
.empty)
.empty)
(.node 2722259219321255461515863740666513457152 21
.empty
.empty)))
(.node 2722259219326198154877580623047190118400 45
(.node 2722259219321255461516440201480013676544 16
(.node 2722259219321255461516440201480005224464 4
(.node 2722259219321255461516440201418816882704 4
.empty
.empty)
.empty)
(.node 2722259219326198154877580622983318077440 45
.empty
.empty))
(.node 2722259219326211451953683862836133498754 79
(.node 2722259219326211451953683862835999313796 79
(.node 2722259219326211451953683862835999297416 79
.empty
.empty)
.empty)
(.node 2722259219336099257340242450322671140864 45
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart30 : PairHints :=
(.node 2722591242435783417752043368099571306112 57
(.node 2722259219390571036476590662863375863684 66
(.node 2722259219365808004819926660335305490432 22
(.node 2722259219355904484505931848512266829824 21
(.node 2722259219336114973005836667983708557186 67
(.node 2722259219336114973005836667983574372228 67
(.node 2722259219336114973005836667983574355848 67
.empty
.empty)
.empty)
(.node 2722259219346000964191648806364598239232 34
(.node 2722259219346000964191648806313071214592 22
.empty
.empty)
.empty))
(.node 2722259219355904484506220078950680364048 4
(.node 2722259219355904484506220078888418542608 4
(.node 2722259219355904484505931848574528651264 33
.empty
.empty)
.empty)
(.node 2722259219355904484506220078950684622848 16
.empty
.empty)))
(.node 2722259219375711525134786163349074804736 16
(.node 2722259219375711525134209702596762927104 33
(.node 2722259219375711525134209702534501105664 21
(.node 2722259219365808004819926660386832515072 34
.empty
.empty)
.empty)
(.node 2722259219375711525134786163349066352656 4
(.node 2722259219375711525134786163286804531216 4
.empty
.empty)
.empty))
(.node 2722259219390568617960868646951616778114 79
(.node 2722259219390568617960868646951482593156 79
(.node 2722259219390568617960868646951482576776 79
.empty
.empty)
.empty)
(.node 2722259219390571036476590662863375847304 66
.empty
.empty))))
(.node 2722591242366453936675223039917641728000 20
(.node 2722259219390583727098643612086505607044 66
(.node 2722259219390581308582921596174612336516 67
(.node 2722259219390581308582921596174612320136 67
(.node 2722259219390571036476590662863510048642 66
.empty
.empty)
.empty)
(.node 2722259219390583727098643612086505590664 66
(.node 2722259219390581308582921596174746521474 67
.empty
.empty)
.empty))
(.node 2722591242366453936675222934364531752960 20
(.node 2722591242366453936675222934364518092040 8
(.node 2722259219390583727098643612086639792002 66
.empty
.empty)
.empty)
(.node 2722591242366453936675223039917634357000 8
.empty
.empty)))
(.node 2722591242420937204002184436089286594436 69
(.node 2722591242420928138756358357092268511106 57
(.node 2722591242420928138756358357092134326148 57
(.node 2722591242420928138756358357092134309768 57
.empty
.empty)
.empty)
(.node 2722591242420937204002184436089286578056 69
.empty
.empty))
(.node 2722591242420942038009083015765085949828 57
(.node 2722591242420942038009083015765085933448 57
(.node 2722591242420937204002184436089420779394 69
.empty
.empty)
.empty)
(.node 2722591242420942038009083015765220134786 57
.empty
.empty)))))
(.node 2722591242435791275695714591724925357954 8
(.node 2722591242435791273851409479525426793992 57
(.node 2722591242435784022215007218611700370952 54
(.node 2722591242435784022215007218609687105152 54
(.node 2722591242435783417752043368101584571912 57
(.node 2722591242435783417752043368101584080512 57
.empty
.empty)
.empty)
(.node 2722591242435784022215007218611699879552 54
(.node 2722591242435784022215007218609688153986 8
.empty
.empty)
.empty))
(.node 2722591242435791273851409479523413528192 57
(.node 2722591242435784022215007218615996403208 20
(.node 2722591242435784022215007218615994847108 8
.empty
.empty)
.empty)
(.node 2722591242435791273851409479525426302592 57
.empty
.empty)))
(.node 2722591242435791273999028468115672944136 20
(.node 2722591242435791273999028468111376420480 53
(.node 2722591242435791273999028468109364694914 8
(.node 2722591242435791273999028468109363646080 53
.empty
.empty)
.empty)
(.node 2722591242435791273999028468115671388036 8
(.node 2722591242435791273999028468111376911880 53
.empty
.empty)
.empty))
(.node 2722591242435791275548095603140987457032 54
(.node 2722591242435791275548095603140986965632 54
(.node 2722591242435791275548095603138974191232 54
.empty
.empty)
.empty)
(.node 2722591242435791275695714591724924309120 53
.empty
.empty))))
(.node 2722591242440743034156169989215269441416 8
(.node 2722591242440735782372148739715592916868 20
(.node 2722591242435791275695714591731232051076 8
(.node 2722591242435791275695714591726937574920 53
(.node 2722591242435791275695714591726937083520 53
.empty
.empty)
.empty)
(.node 2722591242440735782372148739715592900488 8
(.node 2722591242435791275695714591731233607176 20
.empty
.empty)
.empty))
(.node 2722591242440735782593455651792858156932 57
(.node 2722591242440735782593455651792858140552 57
(.node 2722591242440735782372148739715727101826 32
.empty
.empty)
.empty)
(.node 2722591242440735782593455651792992341890 57
.empty
.empty)))
(.node 2722591242440743035852856112830964305794 32
(.node 2722591242440743035852856112830830104456 8
(.node 2722591242440743034156169989215403642754 32
(.node 2722591242440743034156169989215269457796 20
.empty
.empty)
.empty)
(.node 2722591242440743035852856112830830120836 20
.empty
.empty))
(.node 2722591242440744243008157617941745504130 57
(.node 2722591242440744243008157617941611319172 57
(.node 2722591242440744243008157617941611302792 57
.empty
.empty)
.empty)
(.node 2722591242440749081736548709481532358656 22
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart31 : PairHints :=
(.node 2722591323515918133729788676666377670400 8
(.node 2722591283005567684650631891045278322564 57
(.node 2722591282931273143978563852627777424904 22
(.node 2722591242440749081737125447243113955856 4
(.node 2722591242440749081737125170233829491216 4
(.node 2722591242440749081736981332055038099456 21
(.node 2722591242440749081736981055045753634816 21
.empty
.empty)
.empty)
(.node 2722591242440749081737125170233837881874 1
(.node 2722591242440749081737125170233835784208 4
.empty
.empty)
.empty))
(.node 2722591242440749082032273075413191887378 20
(.node 2722591242440749081737125447243122346514 1
(.node 2722591242440749081737125447243120248848 4
.empty
.empty)
.empty)
(.node 2722591242440749082032273352422476352018 20
.empty
.empty)))
(.node 2722591282931273143978563887812148465418 23
(.node 2722591282931273143978563852627780603138 8
(.node 2722591282931273143978563852627779554304 10
(.node 2722591282931273143978563852627778473738 20
.empty
.empty)
.empty)
(.node 2722591282931273143978563887812144300800 8
(.node 2722591282931273143978563887812140074760 20
.empty
.empty)
.empty))
(.node 2722591282931273143978563887829332561670 2
(.node 2722591282931273143978563887829332545290 14
(.node 2722591282931273143978563887812152691458 11
.empty
.empty)
.empty)
(.node 2722591283005567684650631891045278306184 57
.empty
.empty))))
(.node 2722591323515913297952425995483340656396 55
(.node 2722591323496111093101222592270139165444 31
(.node 2722591323496106258578544761670106385156 31
(.node 2722591323496106258578544761670106368776 43
(.node 2722591283005567684650631891045412507522 57
.empty
.empty)
.empty)
(.node 2722591323496111093101222592270139149064 43
(.node 2722591323496106258578544761670240570114 19
.empty
.empty)
.empty))
(.node 2722591323496111094207757020715070032644 31
(.node 2722591323496111094207757020715070016264 43
(.node 2722591323496111093101222592270273350402 19
.empty
.empty)
.empty)
(.node 2722591323496111094207757020715204217602 19
.empty
.empty)))
(.node 2722591323515913299207110846068492357512 7
(.node 2722591323515913299207110837272399335168 8
(.node 2722591323515913297952425995483474857734 55
(.node 2722591323515913297952425995483474841354 55
.empty
.empty)
.empty)
(.node 2722591323515913299207110846066344890112 8
.empty
.empty))
(.node 2722591323515913299207110846068626558850 7
(.node 2722591323515913299207110846068626034432 8
(.node 2722591323515913299207110846068492373892 7
.empty
.empty)
.empty)
(.node 2722591323515918133729788667872432115456 8
.empty
.empty)))))
(.node 2722591323545628694155003069294319800070 69
(.node 2722591323545610561965529880579431485320 57
(.node 2722591323515918134836323105111308537600 8
(.node 2722591323515918133729788676668658814720 8
(.node 2722591323515918133729788676668525154180 7
(.node 2722591323515918133729788676668525137800 7
.empty
.empty)
.empty)
(.node 2722591323515918134836323096317362982656 8
(.node 2722591323515918133729788676668659339138 7
.empty
.empty)
.empty))
(.node 2722591323515918134836323105113589681920 8
(.node 2722591323515918134836323105113456021380 7
(.node 2722591323515918134836323105113456005000 7
.empty
.empty)
.empty)
(.node 2722591323515918134836323105113590206338 7
.empty
.empty)))
(.node 2722591323545628089692093261980940898178 69
(.node 2722591323545628089692093261980806696840 69
(.node 2722591323545610561965529880579565686658 57
(.node 2722591323545610561965529880579431501700 57
.empty
.empty)
.empty)
(.node 2722591323545628089692093261980806713220 69
.empty
.empty))
(.node 2722591323545628691425605522326893891458 57
(.node 2722591323545628691425605522326759706500 57
(.node 2722591323545628691425605522326759690120 57
.empty
.empty)
.empty)
(.node 2722591323545628694155003069294319783690 69
.empty
.empty))))
(.node 2722591323550567157826364191361444908932 54
(.node 2722591323550566553363400340851463294850 56
(.node 2722591323550562322122779488070219075458 56
(.node 2722591323550562322122779488070084890500 56
(.node 2722591323550562322122779488070084874120 56
.empty
.empty)
.empty)
(.node 2722591323550566553363400340851329109892 56
(.node 2722591323550566553363400340851329093512 56
.empty
.empty)
.empty))
(.node 2722591323550567156497874350083079704326 54
(.node 2722591323550567156497874350083079687946 54
(.node 2722591323550567156497874350082945502988 54
.empty
.empty)
.empty)
(.node 2722591323550567157826364191361444892552 54
.empty
.empty)))
(.node 2722591323550575014441455501715751096076 53
(.node 2722591323550575012597231454307667169034 53
(.node 2722591323550575012597231454307532984076 53
(.node 2722591323550567157826364191361579093890 54
.empty
.empty)
.empty)
(.node 2722591323550575012597231454307667185414 53
.empty
.empty))
(.node 2722591323550575620084605657775055851400 68
(.node 2722591323550575014441455501715885297414 53
(.node 2722591323550575014441455501715885281034 53
.empty
.empty)
.empty)
(.node 2722591323550575620084605657775055867780 68
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart32 : PairHints :=
(.node 2722591323570373593548884279510496202632 57
(.node 2722591323550580455935809349652366004100 53
(.node 2722591323550580452763743988110230851460 53
(.node 2722591323550580451582855129817547280258 56
(.node 2722591323550579850291956640849566633858 68
(.node 2722591323550579850291956640849432448900 68
(.node 2722591323550579850291956640849432432520 68
.empty
.empty)
.empty)
(.node 2722591323550580451582855129817413095300 56
(.node 2722591323550580451582855129817413078920 56
.empty
.empty)
.empty))
(.node 2722591323550580452616124999524414918530 56
(.node 2722591323550580452616124999524280733572 56
(.node 2722591323550580452616124999524280717192 56
.empty
.empty)
.empty)
(.node 2722591323550580452763743988110230835080 53
.empty
.empty)))
(.node 2722591323550580454754920491359682432898 54
(.node 2722591323550580454754866448162945535750 68
(.node 2722591323550580454754866448162945519370 68
(.node 2722591323550580452763743988110365036418 53
.empty
.empty)
.empty)
(.node 2722591323550580454754920491359548247940 54
(.node 2722591323550580454754920491359548231560 54
.empty
.empty)
.empty))
(.node 2722591323550580455788190361066550071170 54
(.node 2722591323550580455788190361066415886212 54
(.node 2722591323550580455788190361066415869832 54
.empty
.empty)
.empty)
(.node 2722591323550580455935809349652365987720 53
.empty
.empty))))
(.node 2722591323565435736481525019701752893218 33
(.node 2722591323565435128698066443833131421576 57
(.node 2722591323565422438076013494610001694596 57
(.node 2722591323565422438076013494610001678216 57
(.node 2722591323550580455935809349652500189058 53
.empty
.empty)
.empty)
(.node 2722591323565430900778534967440116420370 45
(.node 2722591323565422438076013494610135879554 57
.empty
.empty)
.empty))
(.node 2722591323565435733160976251146644508426 57
(.node 2722591323565435128698066443833265622914 57
(.node 2722591323565435128698066443833131437956 57
.empty
.empty)
.empty)
(.node 2722591323565435733160976251146644524806 57
.empty
.empty)))
(.node 2722591323570369361275497960180649856900 57
(.node 2722591323565435736481525195646161797120 45
(.node 2722591323565435736481525195646145924900 45
(.node 2722591323565435736481525195580663664418 45
.empty
.empty)
.empty)
(.node 2722591323570369361275497960180649840520 57
.empty
.empty))
(.node 2722591323570369361570726930153295351684 56
(.node 2722591323570369361570726930153295335304 56
(.node 2722591323570369361275497960180784041858 57
.empty
.empty)
.empty)
(.node 2722591323570369361570726930153429536642 56
.empty
.empty)))))
(.node 2722591323570381447582215054678868660100 57
(.node 2722591323570374197274311633444789555074 54
(.node 2722591323570374197200497635552052924296 56
(.node 2722591323570373593844113249483141697416 56
(.node 2722591323570373593548884279510630403970 57
(.node 2722591323570373593548884279510496219012 57
.empty
.empty)
.empty)
(.node 2722591323570373593844113249483275898754 56
(.node 2722591323570373593844113249483141713796 56
.empty
.empty)
.empty))
(.node 2722591323570374197274311633444655353736 54
(.node 2722591323570374197200497635552187125634 56
(.node 2722591323570374197200497635552052940676 56
.empty
.empty)
.empty)
(.node 2722591323570374197274311633444655370116 54
.empty
.empty)))
(.node 2722591323570374198307077099993391697794 54
(.node 2722591323570374198233263102100789268354 56
(.node 2722591323570374198233263102100655083396 56
(.node 2722591323570374198233263102100655067016 56
.empty
.empty)
.empty)
(.node 2722591323570374198307077099993257512836 54
(.node 2722591323570374198307077099993257496456 54
.empty
.empty)
.empty))
(.node 2722591323570380845848702794333049851778 69
(.node 2722591323570380845848702794332915666820 69
(.node 2722591323570380845848702794332915650440 69
.empty
.empty)
.empty)
(.node 2722591323570381447582215054678868643720 57
.empty
.empty))))
(.node 2722591323570382657615199601700806102916 56
(.node 2722591323570382055143457290436415590274 68
(.node 2722591323570381450311612601646428753670 69
(.node 2722591323570381450311612601646428737290 69
(.node 2722591323570381447582215054679002845058 57
.empty
.empty)
.empty)
(.node 2722591323570382055143457290436281405316 68
(.node 2722591323570382055143457290436281388936 68
.empty
.empty)
.empty))
(.node 2722591323570382656508124741300724961154 56
(.node 2722591323570382656508124741300590776196 56
(.node 2722591323570382656508124741300590759816 56
.empty
.empty)
.empty)
(.node 2722591323570382657615199601700806086536 56
.empty
.empty)))
(.node 2722591323570382659606367097749794475786 68
(.node 2722591323570382657689013599593408532356 53
(.node 2722591323570382657689013599593408515976 53
(.node 2722591323570382657615199601700940287874 56
.empty
.empty)
.empty)
(.node 2722591323570382657689013599593542717314 53
.empty
.empty))
(.node 2722591323570382659606421140946397204356 54
(.node 2722591323570382659606421140946397187976 54
(.node 2722591323570382659606367097749794492166 68
.empty
.empty)
.empty)
(.node 2722591323570382659606421140946531389314 54
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart33 : PairHints :=
(.node 2722591323570386890994660982313591541636 53
(.node 2722591323570386287712846926195791499044 21
(.node 2722591323570382660713496001346612531076 55
(.node 2722591323570382659680982736310566391562 20
(.node 2722591323570382659680982534067003084554 3
(.node 2722591323570382659680982463698258905858 8
(.node 2722591323570382659680982463698254696198 20
.empty
.empty)
.empty)
(.node 2722591323570382659680982736310565342728 21
(.node 2722591323570382659680982534067003100934 15
.empty
.empty)
.empty))
(.node 2722591323570382659680982736327750487814 2
(.node 2722591323570382659680982736327750471434 14
(.node 2722591323570382659680982736310570617602 8
.empty
.empty)
.empty)
(.node 2722591323570382660713496001346612514696 55
.empty
.empty)))
(.node 2722591323570385679855601374008715005832 57
(.node 2722591323570382660787309999239214960516 53
(.node 2722591323570382660787309999239214944136 53
(.node 2722591323570382660713496001346746716034 55
.empty
.empty)
.empty)
(.node 2722591323570382660935676514927991983890 44
(.node 2722591323570382660787309999239349145474 53
.empty
.empty)
.empty))
(.node 2722591323570386284318511181322228092682 57
(.node 2722591323570385679855601374008849207170 57
(.node 2722591323570385679855601374008715022212 57
.empty
.empty)
.empty)
(.node 2722591323570386284318511181322228109062 57
.empty
.empty))))
(.node 2722591323570386888929130049216387239816 53
(.node 2722591323570386888781511060630437138308 56
(.node 2722591323570386287712847198851058270208 33
(.node 2722591323570386287712847198851042381608 33
(.node 2722591323570386287712847198808103194408 21
.empty
.empty)
.empty)
(.node 2722591323570386888781511060630437121928 56
(.node 2722591323570386287713135235713163464466 33
.empty
.empty)
.empty))
(.node 2722591323570386888855316051323784826756 56
(.node 2722591323570386888855316051323784810376 56
(.node 2722591323570386888781511060630571323266 56
.empty
.empty)
.empty)
(.node 2722591323570386888855316051323919011714 56
.empty
.empty)))
(.node 2722591323570386890847041993727775608706 54
(.node 2722591323570386890847041993727641407368 54
(.node 2722591323570386888929130049216521441154 53
(.node 2722591323570386888929130049216387256196 53
.empty
.empty)
.empty)
(.node 2722591323570386890847041993727641423748 54
.empty
.empty))
(.node 2722591323570386890920846984421123297154 55
(.node 2722591323570386890920846984420989112196 55
(.node 2722591323570386890920846984420989095816 55
.empty
.empty)
.empty)
(.node 2722591323570386890994660982313591525256 53
.empty
.empty)))))
(.node 2722591323570387496638162410321966534440 33
(.node 2722591323570387495383756791734502199046 55
(.node 2722591323570387493392039856529900326666 53
(.node 2722591323570387493244420867943950225158 56
(.node 2722591323570387493244420867943950208778 56
(.node 2722591323570386890994660982313725726594 53
.empty
.empty)
.empty)
(.node 2722591323570387493318225858637297913606 56
(.node 2722591323570387493318225858637297897226 56
.empty
.empty)
.empty))
(.node 2722591323570387495309951801041154510598 54
(.node 2722591323570387495309951801041154494218 54
(.node 2722591323570387493392039856529900343046 53
.empty
.empty)
.empty)
(.node 2722591323570387495383756791734502182666 55
.empty
.empty)))
(.node 2722591323570387496638162331180752719656 44
(.node 2722591323570387496638162313584271691554 45
(.node 2722591323570387495457570789627104628486 53
(.node 2722591323570387495457570789627104612106 53
.empty
.empty)
.empty)
(.node 2722591323570387496638162313588566674976 45
(.node 2722591323570387496638162313588565610276 45
.empty
.empty)
.empty))
(.node 2722591323570387496638162392729781538594 33
(.node 2722591323570387496638162331180886920994 44
(.node 2722591323570387496638162331180752736036 44
.empty
.empty)
.empty)
(.node 2722591323570387496638162392752324611876 21
.empty
.empty))))
(.node 2722591323570387496638162410344645922594 20
(.node 2722591323570387496638162410344511721256 20
(.node 2722591323570387496638162410326262583076 32
(.node 2722591323570387496638162410326262566696 32
(.node 2722591323570387496638162410321967615520 33
.empty
.empty)
.empty)
(.node 2722591323570387496638162410340215689000 21
(.node 2722591323570387496638162410326396768034 32
.empty
.empty)
.empty))
(.node 2722591323570387496638162410344516061956 8
(.node 2722591323570387496638162410344516045576 8
(.node 2722591323570387496638162410344511737636 20
.empty
.empty)
.empty)
(.node 2722591323570387496638162410344644873760 21
.empty
.empty)))
(.node 2722591323570387496638666611193715904296 3
(.node 2722591323570387496638666540824967515940 20
(.node 2722591323570387496638666540807791841058 32
(.node 2722591323570387496638162410344650246914 8
.empty
.empty)
.empty)
(.node 2722591323570387496638666540824971725600 8
.empty
.empty))
(.node 2722591323570387496638666743068539227938 44
(.node 2722591323570387496638666611193850105634 27
(.node 2722591323570387496638666611193715920676 15
.empty
.empty)
.empty)
(.node 2722591323570387496638666743134021488420 44
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart34 : PairHints :=
(.node 2722591364080732502746180995820149051268 79
(.node 2722591323570387496638954771202195983888 9
(.node 2722591323570387496638666813502781555716 2
(.node 2722591323570387496638666813485585796904 32
(.node 2722591323570387496638666813454463291176 14
(.node 2722591323570387496638666813437283437344 8
(.node 2722591323570387496638666813437279211304 20
.empty
.empty)
.empty)
(.node 2722591323570387496638666813454597492514 27
(.node 2722591323570387496638666813454463307556 2
.empty
.empty)
.empty))
(.node 2722591323570387496638666813502769893156 15
(.node 2722591323570387496638666813502769876776 14
(.node 2722591323570387496638666813485601685504 32
.empty
.empty)
.empty)
(.node 2722591323570387496638666813502781539336 3
.empty
.empty)))
(.node 2722591323570387496638810933023404592128 10
(.node 2722591323570387496638666813502911545344 20
(.node 2722591323570387496638666813502904078114 1
(.node 2722591323570387496638666813502899882784 8
.empty
.empty)
.empty)
(.node 2722591323570387496638810656014120127488 10
(.node 2722591323570387496638666813502915740674 1
.empty
.empty)
.empty))
(.node 2722591323570387496638882990617441471488 10
(.node 2722591323570387496638882713608159104514 9
(.node 2722591323570387496638882713608157006848 10
.empty
.empty)
.empty)
(.node 2722591323570387496638882990617443569154 9
.empty
.empty))))
(.node 2722591323570387496638955048211480448528 9
(.node 2722591323570387496638954973462944419602 30
(.node 2722591323570387496638954850365418245648 21
(.node 2722591323570387496638954850347706879762 32
(.node 2722591323570387496638954771202197032722 8
.empty
.empty)
.empty)
(.node 2722591323570387496638954850365423553282 8
(.node 2722591323570387496638954850365419294482 20
.empty
.empty)
.empty))
(.node 2722591323570387496638954973510721667072 20
(.node 2722591323570387496638954973510714265362 1
(.node 2722591323570387496638954973510710070032 8
.empty
.empty)
.empty)
(.node 2722591323570387496638954973510725862402 1
.empty
.empty)))
(.node 2722591323570387496638955048259247147792 8
(.node 2722591323570387496638955048229193912082 20
(.node 2722591323570387496638955048229192863248 21
(.node 2722591323570387496638955048211481497362 8
.empty
.empty)
.empty)
(.node 2722591323570387496638955048229198170882 8
.empty
.empty))
(.node 2722591323570387496638955048259262940162 1
(.node 2722591323570387496638955048259258744832 20
(.node 2722591323570387496638955048259251343122 1
.empty
.empty)
.empty)
(.node 2722591364080732502746180995820149034888 79
.empty
.empty)))))
(.node 2722591404625730765888586325959724011270 2
(.node 2722591364115396035206961475876160032648 66
(.node 2722591364115386361365434341113101586308 79
(.node 2722591364115384548419426776938368765828 67
(.node 2722591364115384548419426776938368749448 67
(.node 2722591364080732502746180995820283236226 79
.empty
.empty)
.empty)
(.node 2722591364115386361365434341113101569928 79
(.node 2722591364115384548419426776938502950786 67
.empty
.empty)
.empty))
(.node 2722591364115394222260953911701427228548 66
(.node 2722591364115394222260953911701427212168 66
(.node 2722591364115386361365434341113235771266 79
.empty
.empty)
.empty)
(.node 2722591364115394222260953911701561413506 66
.empty
.empty)))
(.node 2722591404625730765888586325942537817352 20
(.node 2722591364120346586512070358641420029832 67
(.node 2722591364115396035206961475876294233986 66
(.node 2722591364115396035206961475876160049028 66
.empty
.empty)
.empty)
(.node 2722591364120346586512070358641554231170 67
(.node 2722591364120346586512070358641420046212 67
.empty
.empty)
.empty))
(.node 2722591404625730765888586325942544141058 9
(.node 2722591404625730765888586325942542043392 8
(.node 2722591404625730765888586325942539915018 21
.empty
.empty)
.empty)
(.node 2722591404625730765888586325959723994890 14
.empty
.empty))))
(.node 2722591445190549973191927173862816517634 33
(.node 2722591404625730765888586396345648058118 2
(.node 2722591404625730765888586396311287268864 9
(.node 2722591404625730765888586396311279898378 20
(.node 2722591404625730765888586396311278849544 21
.empty
.empty)
.empty)
(.node 2722591404625730765888586396345648041738 14
(.node 2722591404625730765888586396311288317698 8
.empty
.empty)
.empty))
(.node 2722591404700025306561086780293147791234 58
(.node 2722591404700025306561086780293013606276 58
(.node 2722591404700025306561086780293013589896 58
.empty
.empty)
.empty)
(.node 2722591445190549973191927173862815436554 33
.empty
.empty)))
(.node 2722591445190549973191927244253035515658 33
(.node 2722591445190549973191927244244443467530 32
(.node 2722591445190549973191927173867111485190 32
(.node 2722591445190549973191927173867111468810 32
.empty
.empty)
.empty)
(.node 2722591445190549973191927244244445596930 32
.empty
.empty))
(.node 2722591445190549973191927279441702587906 34
(.node 2722591445190549973191927279441701506826 34
(.node 2722591445190549973191927244253035532038 33
.empty
.empty)
.empty)
(.node 2722591445190549973191927279445997539082 32
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart35 : PairHints :=
(.node 2722591445215313614330537729140238864264 55
(.node 2722591445200463169561707077214787899268 56
(.node 2722591445195515638947473464565834485636 69
(.node 2722591445195501733349068844530354130694 43
(.node 2722591445190549973191927297042478550794 33
(.node 2722591445190549973191927297033888632066 34
(.node 2722591445190549973191927297033886502666 34
.empty
.empty)
.empty)
(.node 2722591445195501733349068844530354114314 43
(.node 2722591445190549973191927297042478567174 33
.empty
.empty)
.empty))
(.node 2722591445195506573701647385568816402306 57
(.node 2722591445195506573701647385568682217348 57
(.node 2722591445195506573701647385568682200968 57
.empty
.empty)
.empty)
(.node 2722591445195515638947473464565834469256 69
.empty
.empty)))
(.node 2722591445200453493506210365625655660294 43
(.node 2722591445195520472954372044241633841028 57
(.node 2722591445195520472954372044241633824648 57
(.node 2722591445195515638947473464565968670594 69
.empty
.empty)
.empty)
(.node 2722591445200453493506210365625655643914 43
(.node 2722591445195520472954372044241768025986 57
.empty
.empty)
.empty))
(.node 2722591445200462561925597001252102213506 68
(.node 2722591445200462561925597001251968028548 68
(.node 2722591445200462561925597001251968012168 68
.empty
.empty)
.empty)
(.node 2722591445200463169561707077214787882888 56
.empty
.empty))))
(.node 2722591445210374546196356871752148094852 69
(.node 2722591445210357013820493407816258719494 43
(.node 2722591445200472234291744898088452001668 56
(.node 2722591445200472234291744898088451985288 56
(.node 2722591445200463169561707077214922084226 56
.empty
.empty)
.empty)
(.node 2722591445210357013820493407816258703114 43
(.node 2722591445200472234291744898088586186626 56
.empty
.empty)
.empty))
(.node 2722591445210358227395613104980081774466 57
(.node 2722591445210358227395613104979947589508 57
(.node 2722591445210358227395613104979947573128 57
.empty
.empty)
.empty)
(.node 2722591445210374546196356871752148078472 69
.empty
.empty)))
(.node 2722591445215309987552862712470600961928 55
(.node 2722591445210375752540352892002364854148 57
(.node 2722591445210375752540352892002364837768 57
(.node 2722591445210374546196356871752282279810 69
.empty
.empty)
.empty)
(.node 2722591445210375752540352892002499039106 57
.empty
.empty))
(.node 2722591445215310587366364350859617259274 79
(.node 2722591445215309987552862712470735163266 55
(.node 2722591445215309987552862712470600978308 55
.empty
.empty)
.empty)
(.node 2722591445215310587366364350859617275654 79
.empty
.empty)))))
(.node 2722591445215325096911169944157628157706 66
(.node 2722591445215315423069642809394569694986 30
(.node 2722591445215314821780347593096900398858 54
(.node 2722591445215314214143823194760026279690 79
(.node 2722591445215313614330537729140373065602 55
(.node 2722591445215313614330537729140238880644 55
.empty
.empty)
.empty)
(.node 2722591445215314821780347593096766213900 54
(.node 2722591445215314214143823194760026296070 79
.empty
.empty)
.empty))
(.node 2722591445215314823256447415761960996740 54
(.node 2722591445215314823256447415761960980360 54
(.node 2722591445215314821780347593096900415238 54
.empty
.empty)
.empty)
(.node 2722591445215314823256447415762095181698 54
.empty
.empty)))
(.node 2722591445215321470798181187694569213706 53
(.node 2722591445215321469249032987871665999626 53
(.node 2722591445215321469249032987871531814668 53
(.node 2722591445215315423069642809394569711366 30
.empty
.empty)
.empty)
(.node 2722591445215321470798181187694435028748 53
(.node 2722591445215321469249032987871666016006 53
.empty
.empty)
.empty))
(.node 2722591445215322680904205122271308189572 67
(.node 2722591445215322680904205122271308173192 67
(.node 2722591445215321470798181187694569230086 53
.empty
.empty)
.empty)
(.node 2722591445215322680904205122271442374530 67
.empty
.empty))))
(.node 2722591445215327513878491357785835982728 53
(.node 2722591445215327512697602499493018242948 55
(.node 2722591445215326306796220250620773830532 67
(.node 2722591445215326306796220250620773814152 67
(.node 2722591445215325096911169944157628174086 66
.empty
.empty)
.empty)
(.node 2722591445215327512697602499493018226568 55
(.node 2722591445215326306796220250620908015490 67
.empty
.empty)
.empty))
(.node 2722591445215327513583262387813190504324 55
(.node 2722591445215327513583262387813190487944 55
(.node 2722591445215327512697602499493152427906 55
.empty
.empty)
.empty)
(.node 2722591445215327513583262387813324689282 55
.empty
.empty)))
(.node 2722591445215327515722129937242630131586 54
(.node 2722591445215327515722129937242495930248 54
(.node 2722591445215327513878491357785970184066 53
(.node 2722591445215327513878491357785835999108 53
.empty
.empty)
.empty)
(.node 2722591445215327515722129937242495946628 54
.empty
.empty))
(.node 2722591445215327516607789825562802392962 54
(.node 2722591445215327516607789825562668208004 54
(.node 2722591445215327516607789825562668191624 54
.empty
.empty)
.empty)
(.node 2722591445215327516903018795535313686408 53
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart36 : PairHints :=
(.node 2722591445240077250819451735561016446850 55
(.node 2722591445230180376423363815624595246980 68
(.node 2722591445225228013500412941991690129288 66
(.node 2722591445225218339658885807228631682948 80
(.node 2722591445225215318082206533604076982148 68
(.node 2722591445225215318082206533604076965768 68
(.node 2722591445215327516903018795535447887746 53
.empty
.empty)
.empty)
(.node 2722591445225218339658885807228631666568 80
(.node 2722591445225215318082206533604211167106 68
.empty
.empty)
.empty))
(.node 2722591445225224991923733668367135444868 66
(.node 2722591445225224991923733668367135428488 66
(.node 2722591445225218339658885807228765867906 80
.empty
.empty)
.empty)
(.node 2722591445225224991923733668367269629826 66
.empty
.empty)))
(.node 2722591445230164054449059492197464837894 43
(.node 2722591445225228617963322749305203216138 69
(.node 2722591445225228013500412941991824330626 66
(.node 2722591445225228013500412941991690145668 66
.empty
.empty)
.empty)
(.node 2722591445230164054449059492197464821514 43
(.node 2722591445225228617963322749305203232518 69
.empty
.empty)
.empty))
(.node 2722591445230166476949638516037452828546 56
(.node 2722591445230166476949638516037318643588 56
(.node 2722591445230166476949638516037318627208 56
.empty
.empty)
.empty)
(.node 2722591445230180376423363815624595230600 68
.empty
.empty))))
(.node 2722591445240074225479411482120103677706 53
(.node 2722591445240069997264101702221606457220 55
(.node 2722591445230182793463706593609914027908 56
(.node 2722591445230182793463706593609914011528 56
(.node 2722591445230180376423363815624729431938 68
.empty
.empty)
.empty)
(.node 2722591445240069997264101702221606440840 55
(.node 2722591445230182793463706593610048212866 56
.empty
.empty)
.empty))
(.node 2722591445240070597077891570969594597126 79
(.node 2722591445240070597077891570969594580746 79
(.node 2722591445240069997264101702221740642178 55
.empty
.empty)
.empty)
(.node 2722591445240074225479411482119969492748 53
.empty
.empty)))
(.node 2722591445240076645691486364073239007112 67
(.node 2722591445240074226881021758150349442826 53
(.node 2722591445240074226881021758150215257868 53
(.node 2722591445240074225479411482120103694086 53
.empty
.empty)
.empty)
(.node 2722591445240074226881021758150349459206 53
.empty
.empty))
(.node 2722591445240077250819451735560882245512 55
(.node 2722591445240076645691486364073373208450 67
(.node 2722591445240076645691486364073239023492 67
.empty
.empty)
.empty)
(.node 2722591445240077250819451735560882261892 55
.empty
.empty)))))
(.node 2722591445240086315549489556434546347912 55
(.node 2722591445240083897475516620772170289032 67
(.node 2722591445240079668671253094405816995720 54
(.node 2722591445240079665719053457873668460300 54
(.node 2722591445240077850632809258770412637958 79
(.node 2722591445240077850632809258770412621578 79
.empty
.empty)
.empty)
(.node 2722591445240079665719053457873802661638 54
(.node 2722591445240079665719053457873802645258 54
.empty
.empty)
.empty))
(.node 2722591445240080268484448488038425710346 30
(.node 2722591445240079668671253094405951197058 54
(.node 2722591445240079668671253094405817012100 54
.empty
.empty)
.empty)
(.node 2722591445240080268484448488038425726726 30
.empty
.empty)))
(.node 2722591445240086313778169779794201841540 55
(.node 2722591445240085105442105543567374044938 66
(.node 2722591445240083897475516620772304490370 67
(.node 2722591445240083897475516620772170305412 67
.empty
.empty)
.empty)
(.node 2722591445240086313778169779794201825160 55
(.node 2722591445240085105442105543567374061318 66
.empty
.empty)
.empty))
(.node 2722591445240086315327317979617105055620 54
(.node 2722591445240086315327317979617105039240 54
(.node 2722591445240086313778169779794336026498 55
.empty
.empty)
.empty)
(.node 2722591445240086315327317979617239240578 54
.empty
.empty))))
(.node 2722591445240086317689086689003620011906 53
(.node 2722591445240086317098637756257449561992 54
(.node 2722591445240086316139938489180582596488 53
(.node 2722591445240086315549489556434680549250 55
(.node 2722591445240086315549489556434546364292 55
.empty
.empty)
.empty)
(.node 2722591445240086316139938489180716797826 53
(.node 2722591445240086316139938489180582612868 53
.empty
.empty)
.empty))
(.node 2722591445240086317689086689003485810568 53
(.node 2722591445240086317098637756257583763330 54
(.node 2722591445240086317098637756257449578372 54
.empty
.empty)
.empty)
(.node 2722591445240086317689086689003485826948 53
.empty
.empty)))
(.node 2722591445245025988218349584799000727428 66
(.node 2722591445245021151260692529270186577794 69
(.node 2722591445245021151260692529270052392836 69
(.node 2722591445245021151260692529270052376456 69
.empty
.empty)
.empty)
(.node 2722591445245025988218349584799000711048 66
.empty
.empty))
(.node 2722591445245031424621402059593538375556 81
(.node 2722591445245031424621402059593538359176 81
(.node 2722591445245025988218349584799134912386 66
.empty
.empty)
.empty)
(.node 2722591445245031424621402059593672560514 81
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart37 : PairHints :=
(.node 2722591445264828190266665711122511302530 57
(.node 2722591445254941596758405580311944531718 54
(.node 2722591445254931320888344380814220889988 66
(.node 2722591445254928902372622364902327619460 80
(.node 2722591445245036866041968922435999780618 68
(.node 2722591445245036261579059115122620895106 66
(.node 2722591445245036261579059115122486710148 66
.empty
.empty)
.empty)
(.node 2722591445254928902372622364902327603080 80
(.node 2722591445245036866041968922435999796998 68
.empty
.empty)
.empty))
(.node 2722591445254929506835532172215840706310 67
(.node 2722591445254929506835532172215840689930 67
(.node 2722591445254928902372622364902461804418 80
.empty
.empty)
.empty)
(.node 2722591445254931320888344380814220873608 66
.empty
.empty)))
(.node 2722591445254933132579973347976838385538 68
(.node 2722591445254931925351254188127733976838 69
(.node 2722591445254931925351254188127733960458 69
(.node 2722591445254931320888344380814355074946 66
.empty
.empty)
.empty)
(.node 2722591445254933132579973347976704200580 68
(.node 2722591445254933132579973347976704184200 68
.empty
.empty)
.empty))
(.node 2722591445254935551095695363888731656066 66
(.node 2722591445254935551095695363888597471108 66
(.node 2722591445254935551095695363888597454728 66
.empty
.empty)
.empty)
(.node 2722591445254941596758405580311944515338 54
.empty
.empty))))
(.node 2722591445259887310441180145743899430662 67
(.node 2722591445259881267804330432559865925506 66
(.node 2722591445259880058509575936456500187010 69
(.node 2722591445259880058509575936456366002052 69
(.node 2722591445259880058509575936456365985672 69
.empty
.empty)
.empty)
(.node 2722591445259881267804330432559731740548 66
(.node 2722591445259881267804330432559731724168 66
.empty
.empty)
.empty))
(.node 2722591445259886705978270338430520528770 81
(.node 2722591445259886705978270338430386343812 81
(.node 2722591445259886705978270338430386327432 81
.empty
.empty)
.empty)
(.node 2722591445259887310441180145743899414282 67
.empty
.empty)))
(.node 2722591445259888519735934641847265169158 68
(.node 2722591445259887915273024834533886267266 66
(.node 2722591445259887915273024834533752082308 66
(.node 2722591445259887915273024834533752065928 66
.empty
.empty)
.empty)
(.node 2722591445259888519735934641847265152778 68
.empty
.empty))
(.node 2722591445264828190266665711122377101192 57
(.node 2722591445259893355439519345138625187590 54
(.node 2722591445259893355439519345138625171210 54
.empty
.empty)
.empty)
(.node 2722591445264828190266665711122377117572 57
.empty
.empty)))))
(.node 2722591445264833029142468898343202869128 53
(.node 2722591445264833025970250414413737136004 54
(.node 2722591445264831816158680839471976943490 57
(.node 2722591445264829400372716658498907672450 56
(.node 2722591445264829400372716658498773487492 56
(.node 2722591445264829400372716658498773471112 56
.empty
.empty)
.empty)
(.node 2722591445264831816158680839471842758532 57
(.node 2722591445264831816158680839471842742152 57
.empty
.empty)
.empty))
(.node 2722591445264833025084590526093699059586 54
(.node 2722591445264833025084590526093564874628 54
(.node 2722591445264833025084590526093564858248 54
.empty
.empty)
.empty)
(.node 2722591445264833025970250414413737119624 54
.empty
.empty)))
(.node 2722591445264833027961580040050385129348 55
(.node 2722591445264833026265479384386382630788 53
(.node 2722591445264833026265479384386382614408 53
(.node 2722591445264833025970250414413871320962 54
.empty
.empty)
.empty)
(.node 2722591445264833027961580040050385112968 55
(.node 2722591445264833026265479384386516815746 53
.empty
.empty)
.empty))
(.node 2722591445264833028847239928370557390724 55
(.node 2722591445264833028847239928370557374344 55
(.node 2722591445264833027961580040050519314306 55
.empty
.empty)
.empty)
(.node 2722591445264833028847239928370691575682 55
.empty
.empty))))
(.node 2722591445264839070008548274042773704578 54
(.node 2722591445264836652156746915197704753032 56
(.node 2722591445264834841202807566998508687240 55
(.node 2722591445264833029142468898343337070466 53
(.node 2722591445264833029142468898343202885508 53
.empty
.empty)
.empty)
(.node 2722591445264834841202807566998642888578 55
(.node 2722591445264834841202807566998508703620 55
.empty
.empty)
.empty))
(.node 2722591445264839070008548274042639503240 54
(.node 2722591445264836652156746915197838954370 56
(.node 2722591445264836652156746915197704769412 56
.empty
.empty)
.empty)
(.node 2722591445264839070008548274042639519620 54
.empty
.empty)))
(.node 2722591445264839071779868050682984042372 54
(.node 2722591445264839071410158550073019469698 55
(.node 2722591445264839071410158550072885284740 55
(.node 2722591445264839071410158550072885268360 55
.empty
.empty)
.empty)
(.node 2722591445264839071779868050682984025992 54
.empty
.empty))
(.node 2722591445264839072370316983429020290948 53
(.node 2722591445264839072370316983429020274568 53
(.node 2722591445264839071779868050683118227330 54
.empty
.empty)
.empty)
(.node 2722591445264839072370316983429154475906 53
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart38 : PairHints :=
(.node 2722591485785093647479243775727482965890 67
(.node 2722591445264844512609958959182719242120 54
(.node 2722591445264842094758157600337918693250 55
(.node 2722591445264839675430274442024405454728 55
(.node 2722591445264839073771927259459266039688 53
(.node 2722591445264839073181478326713363992450 55
(.node 2722591445264839073181478326713229807492 55
.empty
.empty)
.empty)
(.node 2722591445264839073771927259459400241026 53
(.node 2722591445264839073771927259459266056068 53
.empty
.empty)
.empty))
(.node 2722591445264842094758157600337784491912 55
(.node 2722591445264839675430274442024539656066 55
(.node 2722591445264839675430274442024405471108 55
.empty
.empty)
.empty)
(.node 2722591445264842094758157600337784508292 55
.empty
.empty)))
(.node 2722591445264843906670859266007556443914 55
(.node 2722591445264843302207949458694043357064 55
(.node 2722591445264842699221067407651297595142 55
(.node 2722591445264842699221067407651297578762 55
.empty
.empty)
.empty)
(.node 2722591445264843302207949458694177558402 55
(.node 2722591445264843302207949458694043373444 55
.empty
.empty)
.empty))
(.node 2722591445264844511133859145315765489540 54
(.node 2722591445264844511133859145315765473160 54
(.node 2722591445264843906670859266007556460294 55
.empty
.empty)
.empty)
(.node 2722591445264844511133859145315899674498 54
.empty
.empty))))
(.node 2722591445264845117072868581734255955778 32
(.node 2722591445264845115596768855849707245378 33
(.node 2722591445264844513864643800969629945736 56
(.node 2722591445264844512609958959182853443458 54
(.node 2722591445264844512609958959182719258500 54
.empty
.empty)
.empty)
(.node 2722591445264844513864643800969764147074 56
(.node 2722591445264844513864643800969629962116 56
.empty
.empty)
.empty))
(.node 2722591445264845115596768952629278560010 56
(.node 2722591445264845115596768952606724722504 21
(.node 2722591445264845115596768855873323798340 21
.empty
.empty)
.empty)
(.node 2722591445264845115596768952629278576390 56
.empty
.empty)))
(.node 2722591485775190126427090970579773706120 79
(.node 2722591445264845117072868766496232328970 57
(.node 2722591445264845117072868766452198412104 20
(.node 2722591445264845117072868581779342102340 20
.empty
.empty)
.empty)
(.node 2722591445264845117072868766496232345350 57
.empty
.empty))
(.node 2722591485785093647479243775727348764552 67
(.node 2722591485775190126427090970579907907458 79
(.node 2722591485775190126427090970579773722500 79
.empty
.empty)
.empty)
(.node 2722591485785093647479243775727348780932 67
.empty
.empty)))))
(.node 2722591526320201687237723926705168453376 57
(.node 2722591485809851842400089024308817989508 66
(.node 2722591485809846403562066331784753713026 66
(.node 2722591485809843985046344315872860442498 79
(.node 2722591485809843985046344315872726257540 79
(.node 2722591485809843985046344315872726241160 79
.empty
.empty)
.empty)
(.node 2722591485809846403562066331784619528068 66
(.node 2722591485809846403562066331784619511688 66
.empty
.empty)
.empty))
(.node 2722591485809849423884367008397058903938 67
(.node 2722591485809849423884367008396924718980 67
(.node 2722591485809849423884367008396924702600 67
.empty
.empty)
.empty)
(.node 2722591485809851842400089024308817973128 66
.empty
.empty)))
(.node 2722591526320194435748931647178137931650 7
(.node 2722591526320193226823021960560575024896 57
(.node 2722591526320193226823021960556415291136 57
(.node 2722591485809851842400089024308952174466 66
.empty
.empty)
.empty)
(.node 2722591526320194435748931647178137407232 54
(.node 2722591526320193226823021960560576040456 57
.empty
.empty)
.empty))
(.node 2722591526320194435748931647184444624772 7
(.node 2722591526320194435748931647182298156552 54
(.node 2722591526320194435748931647182297140992 54
.empty
.empty)
.empty)
(.node 2722591526320194435748931647184446180872 19
.empty
.empty))))
(.node 2722591526320201688934410050324889865736 54
(.node 2722591526320201687532952896681974697480 53
(.node 2722591526320201687532952896677813948160 53
(.node 2722591526320201687237723926709329202696 57
(.node 2722591526320201687237723926709328187136 57
.empty
.empty)
.empty)
(.node 2722591526320201687532952896681973681920 53
(.node 2722591526320201687532952896677814472578 7
.empty
.empty)
.empty))
(.node 2722591526320201688934410050320729116416 54
(.node 2722591526320201687532952896684122721800 19
(.node 2722591526320201687532952896684121165700 7
.empty
.empty)
.empty)
(.node 2722591526320201688934410050324888850176 54
.empty
.empty)))
(.node 2722591526320201689229639020299681828740 7
(.node 2722591526320201689229639020297534344960 53
(.node 2722591526320201689229639020293375135618 7
(.node 2722591526320201689229639020293374611200 53
.empty
.empty)
.empty)
(.node 2722591526320201689229639020297535360520 53
.empty
.empty))
(.node 2722591526320201690484522038056999455744 10
(.node 2722591526320201690484522037995811113984 10
(.node 2722591526320201689229639020299683384840 19
.empty
.empty)
.empty)
(.node 2722591526320201690484522038057012035584 22
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart39 : PairHints :=
(.node 2722591526335061201974494965312872025988 57
(.node 2722591526325153450641915760735728700944 55
(.node 2722591526325146195979770098974746742658 57
(.node 2722591526325146195906073168284042678152 7
(.node 2722591526325144383845806574748388165120 9
(.node 2722591526320201690484666153245090054144 21
(.node 2722591526320201690484666153245075312144 9
.empty
.empty)
.empty)
(.node 2722591526325144383845806574812266496000 21
(.node 2722591526325144383845806574812260206080 9
.empty
.empty)
.empty))
(.node 2722591526325146195979770098974612541320 57
(.node 2722591526325146195906073168284176879490 31
(.node 2722591526325146195906073168284042694532 19
.empty
.empty)
.empty)
(.node 2722591526325146195979770098974612557700 57
.empty
.empty)))
(.node 2722591526325153447690094417783853420418 31
(.node 2722591526325151637400724262587321024512 22
(.node 2722591526325151637400724262587308444672 10
(.node 2722591526325151637400724262523436403712 10
.empty
.empty)
.empty)
(.node 2722591526325153447690094417783719235460 19
(.node 2722591526325153447690094417783719219080 7
.empty
.empty)
.empty))
(.node 2722591526325153449386780541399414083458 31
(.node 2722591526325153449386780541399279898500 19
(.node 2722591526325153449386780541399279882120 7
.empty
.empty)
.empty)
(.node 2722591526325153450641915760674540359184 55
.empty
.empty))))
(.node 2722591526325154055252399520578804780752 7
(.node 2722591526325154052079136210398454779780 57
(.node 2722591526325153450789489713328089468432 31
(.node 2722591526325153450789489713264217427472 19
(.node 2722591526325153450641915760735743442944 55
.empty
.empty)
.empty)
(.node 2722591526325154052079136210398454763400 57
(.node 2722591526325153450789489713328104210432 31
.empty
.empty)
.empty))
(.node 2722591526325154055252363491845657857600 6
(.node 2722591526325154055252363491781785816640 6
(.node 2722591526325154052079136210398588964738 57
.empty
.empty)
.empty)
(.node 2722591526325154055252363491845672796160 18
.empty
.empty)))
(.node 2722591526325158890955677979159391175744 6
(.node 2722591526325158890955677979113757216464 30
(.node 2722591526325154055252399520642692349952 19
(.node 2722591526325154055252399520642676821712 7
.empty
.empty)
.empty)
(.node 2722591526325158890955677979159380102864 18
.empty
.empty))
(.node 2722591526335045486308468402151619559424 21
(.node 2722591526335045486308468402151613269504 9
(.node 2722591526335045486308468402087741228544 9
.empty
.empty)
.empty)
(.node 2722591526335061201974494965312872009608 57
.empty
.empty)))))
(.node 2722591526344953236608660442546303405954 55
(.node 2722591526344948400978889737147411615624 55
(.node 2722591526340012959328019617584768388996 57
(.node 2722591526340001477336638377811460525956 57
(.node 2722591526340001477336638377811460509576 57
(.node 2722591526335061201974494965313006210946 57
.empty
.empty)
.empty)
(.node 2722591526340012959328019617584768372616 57
(.node 2722591526340001477336638377811594710914 57
.empty
.empty)
.empty))
(.node 2722591526344948400831270748561461514116 57
(.node 2722591526344948400831270748561461497736 57
(.node 2722591526340012959328019617584902573954 57
.empty
.empty)
.empty)
(.node 2722591526344948400831270748561595699074 57
.empty
.empty)))
(.node 2722591526344952028641792296572994211720 55
(.node 2722591526344952028494173307987044093832 57
(.node 2722591526344948400978889737147545816962 55
(.node 2722591526344948400978889737147411632004 55
.empty
.empty)
.empty)
(.node 2722591526344952028494173307987178295170 57
(.node 2722591526344952028494173307987044110212 57
.empty
.empty)
.empty))
(.node 2722591526344953236608660442546169204616 55
(.node 2722591526344952028641792296573128413058 55
(.node 2722591526344952028641792296572994228100 55
.empty
.empty)
.empty)
(.node 2722591526344953236608660442546169220996 55
.empty
.empty))))
(.node 2722591526344959280793991822809463558020 69
(.node 2722591526344953237493887985302248099714 55
(.node 2722591526344953236682474440438905835394 54
(.node 2722591526344953236682474440438771650436 54
(.node 2722591526344953236682474440438771634056 54
.empty
.empty)
.empty)
(.node 2722591526344953237493887985302113914756 55
(.node 2722591526344953237493887985302113898376 55
.empty
.empty)
.empty))
(.node 2722591526344953237567701983194850529154 54
(.node 2722591526344953237567701983194716344196 54
(.node 2722591526344953237567701983194716327816 54
.empty
.empty)
.empty)
(.node 2722591526344959280793991822809463541640 69
.empty
.empty)))
(.node 2722591526344960487137987843059680300936 57
(.node 2722591526344959885478262559008565530500 67
(.node 2722591526344959885478262559008565514120 67
(.node 2722591526344959280793991822809597742978 69
.empty
.empty)
.empty)
(.node 2722591526344959885478262559008699715458 67
.empty
.empty))
(.node 2722591526344961091600951693569796099976 55
(.node 2722591526344960487137987843059814502274 57
(.node 2722591526344960487137987843059680317316 57
.empty
.empty)
.empty)
(.node 2722591526344961091600951693569796116356 55
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart40 : PairHints :=
(.node 2722591526364771762917776437474678558600 58
(.node 2722591526344964719485269225075421761416 55
(.node 2722591526344961095511247106030502973316 56
(.node 2722591526344961092781840551862748057474 53
(.node 2722591526344961092708026553970145628034 55
(.node 2722591526344961092708026553970011443076 55
(.node 2722591526344961092708026553970011426696 55
.empty
.empty)
.empty)
(.node 2722591526344961092781840551862613872516 53
(.node 2722591526344961092781840551862613856136 53
.empty
.empty)
.empty))
(.node 2722591526344961094404172245630421831554 54
(.node 2722591526344961094404172245630287646596 54
(.node 2722591526344961094404172245630287630216 54
.empty
.empty)
.empty)
(.node 2722591526344961095511247106030502956936 56
.empty
.empty)))
(.node 2722591526344964114800890402485262913412 57
(.node 2722591526344961095585061103923105402756 53
(.node 2722591526344961095585061103923105386376 53
(.node 2722591526344961095511247106030637158274 56
.empty
.empty)
.empty)
(.node 2722591526344964114800890402485262897032 57
(.node 2722591526344961095585061103923239587714 53
.empty
.empty)
.empty))
(.node 2722591526344964719263854252995378712452 55
(.node 2722591526344964719263854252995378696072 55
(.node 2722591526344964114800890402485397098370 57
.empty
.empty)
.empty)
(.node 2722591526344964719263854252995512897410 55
.empty
.empty))))
(.node 2722591526344964721403262234380102799234 56
(.node 2722591526344964721181847262299925532552 54
(.node 2722591526344964719559083222968024190856 53
(.node 2722591526344964719485269225075555962754 55
(.node 2722591526344964719485269225075421777796 55
.empty
.empty)
.empty)
(.node 2722591526344964719559083222968158392194 53
(.node 2722591526344964719559083222968024207236 53
.empty
.empty)
.empty))
(.node 2722591526344964721403262234379968597896 56
(.node 2722591526344964721181847262300059733890 54
(.node 2722591526344964721181847262299925548932 54
.empty
.empty)
.empty)
(.node 2722591526344964721403262234379968614276 56
.empty
.empty)))
(.node 2722591526349912854782800796403965136772 56
(.node 2722591526344964721477076232272705228674 53
(.node 2722591526344964721477076232272571043716 53
(.node 2722591526344964721477076232272571027336 53
.empty
.empty)
.empty)
(.node 2722591526349912854782800796403965120392 56
.empty
.empty))
(.node 2722591526364756047251317528749192252416 10
(.node 2722591526364756047251317528685320211456 10
(.node 2722591526349912854782800796404099321730 56
.empty
.empty)
.empty)
(.node 2722591526364756047251317528749204832256 22
.empty
.empty)))))
(.node 2722591526374658963028921801735858556432 54
(.node 2722591526369718080103959902410816098178 81
(.node 2722591526369712641634872091360674467720 66
(.node 2722591526369712036950601355161572495240 69
(.node 2722591526364771762917776437474812759938 58
(.node 2722591526364771762917776437474678574980 58
.empty
.empty)
.empty)
(.node 2722591526369712036950601355161706696578 69
(.node 2722591526369712036950601355161572511620 69
.empty
.empty)
.empty))
(.node 2722591526369718080103959902410681896840 81
(.node 2722591526369712641634872091360808669058 66
(.node 2722591526369712641634872091360674484100 66
.empty
.empty)
.empty)
(.node 2722591526369718080103959902410681913220 81
.empty
.empty)))
(.node 2722591526374657754102867999926073163776 22
(.node 2722591526369718684788230638609918070658 66
(.node 2722591526369718684788230638609783885700 66
(.node 2722591526369718684788230638609783869320 66
.empty
.empty)
.empty)
(.node 2722591526374657754102867999926060583936 10
(.node 2722591526374657754102867999863798762496 10
.empty
.empty)
.empty))
(.node 2722591526374657754103012115114151182336 21
(.node 2722591526374657754103012115114136440336 9
(.node 2722591526374657754103012115051874618896 9
.empty
.empty)
.empty)
(.node 2722591526374658963028921801673596734992 54
.empty
.empty))))
(.node 2722591526374659567565618585283022687952 6
(.node 2722591526374659564392355275102672686980 57
(.node 2722591526374658963102708778032307375632 30
(.node 2722591526374658963102708777968435334672 18
(.node 2722591526374658963028921801735873298432 54
.empty
.empty)
.empty)
(.node 2722591526374659564392355275102672670600 57
(.node 2722591526374658963102708778032322117632 30
.empty
.empty)
.empty))
(.node 2722591526374659567565600570948385246848 7
(.node 2722591526374659567565600570884513205888 7
(.node 2722591526374659564392355275102806871938 57
.empty
.empty)
.empty)
(.node 2722591526374659567565600570948400447488 19
.empty
.empty)))
(.node 2722591526374661378961280000996771630978 55
(.node 2722591526374661378961280000996637429640 55
(.node 2722591526374659567565618585346910257152 18
(.node 2722591526374659567565618585346894728912 6
.empty
.empty)
.empty)
(.node 2722591526374661378961280000996637446020 55
.empty
.empty))
(.node 2722591526374663794599706258177183453058 57
(.node 2722591526374663794599706258177049268100 57
(.node 2722591526374663794599706258177049251720 57
.empty
.empty)
.empty)
(.node 2722591526374664399062670108687165050760 54
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart41 : PairHints :=
(.node 2722591526374671052065414754371949301634 53
(.node 2722591526374668630745310257695702912898 55
(.node 2722591526374664402825391568558195494792 56
(.node 2722591526374664400243558966979982823300 53
(.node 2722591526374664400095939978394032705412 54
(.node 2722591526374664400095939978394032689032 54
(.node 2722591526374664399062670108687299252098 54
.empty
.empty)
.empty)
(.node 2722591526374664400243558966979982806920 53
(.node 2722591526374664400095939978394166890370 54
.empty
.empty)
.empty))
(.node 2722591526374664401792121698851327872900 55
(.node 2722591526374664401792121698851327856520 55
(.node 2722591526374664400243558966980117008258 53
.empty
.empty)
.empty)
(.node 2722591526374664401792121698851462057858 55
.empty
.empty)))
(.node 2722591526374665610865623352461235867528 56
(.node 2722591526374664402973010557144145612680 53
(.node 2722591526374664402825391568558329696130 56
(.node 2722591526374664402825391568558195511172 56
.empty
.empty)
.empty)
(.node 2722591526374664402973010557144279814018 53
(.node 2722591526374664402973010557144145629060 53
.empty
.empty)
.empty))
(.node 2722591526374668630745310257695568711560 55
(.node 2722591526374665610865623352461370068866 56
(.node 2722591526374665610865623352461235883908 56
.empty
.empty)
.empty)
(.node 2722591526374668630745310257695568727940 55
.empty
.empty))))
(.node 2722591526374671050368431393180848000900 54
(.node 2722591526374671048597111616540637663106 54
(.node 2722591526374670444945480246100571459458 55
(.node 2722591526374670444945480246100437274500 55
(.node 2722591526374670444945480246100437258120 55
.empty
.empty)
.empty)
(.node 2722591526374671048597111616540503478148 54
(.node 2722591526374671048597111616540503461768 54
.empty
.empty)
.empty))
(.node 2722591526374671049703646044985568530306 56
(.node 2722591526374671049703646044985434345348 56
(.node 2722591526374671049703646044985434328968 56
.empty
.empty)
.empty)
(.node 2722591526374671050368431393180847984520 54
.empty
.empty)))
(.node 2722591526374671051474965821625778851720 56
(.node 2722591526374671050958880325926884249476 53
(.node 2722591526374671050958880325926884233096 53
(.node 2722591526374671050368431393180982185858 54
.empty
.empty)
.empty)
(.node 2722591526374671050958880325927018434434 53
.empty
.empty))
(.node 2722591526374671052065414754371815100296 53
(.node 2722591526374671051474965821625913053058 56
(.node 2722591526374671051474965821625778868100 56
.empty
.empty)
.empty)
(.node 2722591526374671052065414754371815116676 53
.empty
.empty)))))
(.node 2722591526389518471641238682288986279816 57
(.node 2722591526374675282272774744645446438788 54
(.node 2722591526374674676186101098881815678850 56
(.node 2722591526374672864420973385800645873538 56
(.node 2722591526374672864420973385800511688580 56
(.node 2722591526374672864420973385800511672200 56
.empty
.empty)
.empty)
(.node 2722591526374674676186101098881681493892 56
(.node 2722591526374674676186101098881681477512 56
.empty
.empty)
.empty))
(.node 2722591526374675280649064949391931477890 54
(.node 2722591526374675280649064949391797292932 54
(.node 2722591526374675280649064949391797276552 54
.empty
.empty)
.empty)
(.node 2722591526374675282272774744645446422408 54
.empty
.empty)))
(.node 2722591526379623415726082268565771685764 56
(.node 2722591526374675283232239623658966388612 55
(.node 2722591526374675283232239623658966372232 55
(.node 2722591526374675282272774744645580623746 54
.empty
.empty)
.empty)
(.node 2722591526379623415726082268565771669384 56
(.node 2722591526374675283232239623659100573570 55
.empty
.empty)
.empty))
(.node 2722591526389517265445248960192673517444 57
(.node 2722591526389517265445248960192673501064 57
(.node 2722591526379623415726082268565905870722 56
.empty
.empty)
.empty)
(.node 2722591526389517265445248960192807702402 57
.empty
.empty))))
(.node 2722591526389519680567148368910842597250 54
(.node 2722591526389519680419538387524013019016 54
(.node 2722591526389519075956574537013897219976 57
(.node 2722591526389518471641238682289120481154 57
(.node 2722591526389518471641238682288986296196 57
.empty
.empty)
.empty)
(.node 2722591526389519075956574537014031421314 57
(.node 2722591526389519075956574537013897236356 57
.empty
.empty)
.empty))
(.node 2722591526389519680567148368910708395912 54
(.node 2722591526389519680419538387524147220354 54
(.node 2722591526389519680419538387524013035396 54
.empty
.empty)
.empty)
(.node 2722591526389519680567148368910708412292 54
.empty
.empty)))
(.node 2722591526389519682263762434932231147396 55
(.node 2722591526389519680714767357496792715138 53
(.node 2722591526389519680714767357496658530180 53
(.node 2722591526389519680714767357496658513800 53
.empty
.empty)
.empty)
(.node 2722591526389519682263762434932231131016 55
.empty
.empty))
(.node 2722591526389519682411372416318926524292 56
(.node 2722591526389519682411372416318926507912 56
(.node 2722591526389519682263762434932365332354 55
.empty
.empty)
.empty)
(.node 2722591526389519682411372416319060709250 56
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart42 : PairHints :=
(.node 2722591526389529959092991275869142552452 53
(.node 2722591526389526936852400352376884072324 54
(.node 2722591526389525725417120982181474733954 55
(.node 2722591526389524519000598993531949305736 58
(.node 2722591526389520287095390950938895732616 55
(.node 2722591526389519682558991404905010827138 53
(.node 2722591526389519682558991404904876642180 53
.empty
.empty)
.empty)
(.node 2722591526389520287095390950939029933954 55
(.node 2722591526389520287095390950938895748996 55
.empty
.empty)
.empty))
(.node 2722591526389525725417120982181340532616 55
(.node 2722591526389524519000598993532083507074 58
(.node 2722591526389524519000598993531949322116 58
.empty
.empty)
.empty)
(.node 2722591526389525725417120982181340548996 55
.empty
.empty)))
(.node 2722591526389526934343030668803196850050 54
(.node 2722591526389526329880066818293081051010 56
(.node 2722591526389526329880066818292946866052 56
(.node 2722591526389526329880066818292946849672 56
.empty
.empty)
.empty)
(.node 2722591526389526934343030668803062665092 54
(.node 2722591526389526934343030668803062648712 54
.empty
.empty)
.empty))
(.node 2722591526389526936040545454750193684354 55
(.node 2722591526389526936040545454750059499396 55
(.node 2722591526389526936040545454750059483016 55
.empty
.empty)
.empty)
(.node 2722591526389526936852400352376884055944 54
.empty
.empty))))
(.node 2722591526389529957838621686056147767176 58
(.node 2722591526389529956067301909415803260804 57
(.node 2722591526389527538879421207637827030916 55
(.node 2722591526389527538879421207637827014536 55
(.node 2722591526389526936852400352377018257282 54
.empty
.empty)
.empty)
(.node 2722591526389529956067301909415803244424 57
(.node 2722591526389527538879421207637961215874 55
.empty
.empty)
.empty))
(.node 2722591526389529956731222566482761781124 54
(.node 2722591526389529956731222566482761764744 54
(.node 2722591526389529956067301909415937445762 57
.empty
.empty)
.empty)
(.node 2722591526389529956731222566482895966082 54
.empty
.empty)))
(.node 2722591526389529958429070618802318217090 53
(.node 2722591526389529958429070618802184015752 53
(.node 2722591526389529957838621686056281968514 58
(.node 2722591526389529957838621686056147783556 58
.empty
.empty)
.empty)
(.node 2722591526389529958429070618802184032132 53
.empty
.empty))
(.node 2722591526389529958502542343123240488834 54
(.node 2722591526389529958502542343123106303876 54
(.node 2722591526389529958502542343123106287496 54
.empty
.empty)
.empty)
(.node 2722591526389529959092991275869142536072 53
.empty
.empty)))))
(.node 2722923549434732667780358694632037027714 8
(.node 2722923549400071555457974224221994749826 69
(.node 2722923549365400165643448956498346016768 20
(.node 2722591526394466608194184669745285435088 19
(.node 2722591526394466608194184669700736028368 31
(.node 2722591526389529959092991275869276737410 53
.empty
.empty)
.empty)
(.node 2722923549365400165643448956498332355848 8
(.node 2722591526394466608194184669745296245888 7
.empty
.empty)
.empty))
(.node 2722923549400071555457974224221860548488 69
(.node 2722923549365400165643448991682716008448 20
(.node 2722923549365400165643448991682704444168 8
.empty
.empty)
.empty)
(.node 2722923549400071555457974224221860564868 69
.empty
.empty)))
(.node 2722923549400081227529046273473163825026 57
(.node 2722923549400072162799008452599499722626 57
(.node 2722923549400072162799008452599365537668 57
(.node 2722923549400072162799008452599365521288 57
.empty
.empty)
.empty)
(.node 2722923549400081227529046273473029640068 57
(.node 2722923549400081227529046273473029623688 57
.empty
.empty)
.empty))
(.node 2722923549434732667632739706048099126792 54
(.node 2722923549434732667632739706048098635392 54
(.node 2722923549434732667632739706046085860992 54
.empty
.empty)
.empty)
(.node 2722923549434732667780358694632035978880 53
.empty
.empty))))
(.node 2722923549434732668444279351701007765000 53
(.node 2722923549434732668296660363115057155712 57
(.node 2722923549434732667780358694638343720836 8
(.node 2722923549434732667780358694634049244680 53
(.node 2722923549434732667780358694634048753280 53
.empty
.empty)
.empty)
(.node 2722923549434732668296660363113044381312 57
(.node 2722923549434732667780358694638345276936 20
.empty
.empty)
.empty))
(.node 2722923549434732668444279351698995548034 8
(.node 2722923549434732668444279351698994499200 53
(.node 2722923549434732668296660363115057647112 57
.empty
.empty)
.empty)
(.node 2722923549434732668444279351701007273600 53
.empty
.empty)))
(.node 2722923549434734481242667927289790467592 57
(.node 2722923549434734481242667927287777201792 57
(.node 2722923549434732668444279351705303797256 20
(.node 2722923549434732668444279351705302241156 8
.empty
.empty)
.empty)
(.node 2722923549434734481242667927289789976192 57
.empty
.empty))
(.node 2722923549434735085705631777799905775232 54
(.node 2722923549434735085705631777797894049666 8
(.node 2722923549434735085705631777797893000832 54
.empty
.empty)
.empty)
(.node 2722923549434735085705631777799906266632 54
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart43 : PairHints :=
(.node 2722923630495038580250130581918604857098 20
(.node 2722923549439695310705351121998905869328 4
(.node 2722923549439686845862773298903798796168 8
(.node 2722923549439684428601420872804900310916 20
(.node 2722923549439684427937500215737941790596 20
(.node 2722923549439684427937500215737941774216 8
(.node 2722923549434735085705631777804202298888 20
.empty
.empty)
.empty)
(.node 2722923549439684428601420872804900294536 8
(.node 2722923549439684427937500215738075975554 32
.empty
.empty)
.empty))
(.node 2722923549439685637453408501531242172292 57
(.node 2722923549439685637453408501531242155912 57
(.node 2722923549439684428601420872805034495874 32
.empty
.empty)
.empty)
(.node 2722923549439685637453408501531376357250 57
.empty
.empty)))
(.node 2722923549439695310705062891622754156544 22
(.node 2722923549439686846084080210981064036232 57
(.node 2722923549439686845862773298903932997506 32
(.node 2722923549439686845862773298903798812548 20
.empty
.empty)
.empty)
(.node 2722923549439686846084080210981198237570 57
(.node 2722923549439686846084080210981064052612 57
.empty
.empty)
.empty))
(.node 2722923549439695310705207283820112379904 21
(.node 2722923549439695310705207006810827915264 21
(.node 2722923549439695310705063168632038621184 22
.empty
.empty)
.empty)
(.node 2722923549439695310705351121998903771664 4
.empty
.empty))))
(.node 2722923589930219372946789839577210161928 20
(.node 2722923549439695311000499304187546437138 20
(.node 2722923549439695310705351399008190333968 4
(.node 2722923549439695310705351399008188236304 4
(.node 2722923549439695310705351121998907966994 1
.empty
.empty)
.empty)
(.node 2722923549439695311000499027178261972498 20
(.node 2722923549439695310705351399008192431634 1
.empty
.empty)
.empty))
(.node 2722923589930219372946789734024105462784 10
(.node 2722923589930219372946789734024104382218 20
(.node 2722923589930219372946789734024103333384 22
.empty
.empty)
.empty)
(.node 2722923589930219372946789734024106511618 8
.empty
.empty)))
(.node 2722923589930219372946789839611582516998 2
(.node 2722923589930219372946789839577222776578 10
(.node 2722923589930219372946789839577218581248 8
(.node 2722923589930219372946789839577214357258 22
.empty
.empty)
.empty)
(.node 2722923589930219372946789839611582500618 14
.empty
.empty))
(.node 2722923590004513913619146073186634305410 57
(.node 2722923590004513913619146073186500120452 57
(.node 2722923590004513913619146073186500104072 57
.empty
.empty)
.empty)
(.node 2722923630495038580250130581918603808264 21
.empty
.empty)))))
(.node 2722923671059857787553471535417766448906 34
(.node 2722923630569333120922631036269078531976 58
(.node 2722923630495038580250130652287344840458 21
(.node 2722923630495038580250130581935788936970 14
(.node 2722923630495038580250130581918609083138 8
(.node 2722923630495038580250130581918608034304 9
.empty
.empty)
.empty)
(.node 2722923630495038580250130652287342742792 20
(.node 2722923630495038580250130581935788953350 2
.empty
.empty)
.empty))
(.node 2722923630495038580250130652321712983818 14
(.node 2722923630495038580250130652287353259778 9
(.node 2722923630495038580250130652287351162112 8
.empty
.empty)
.empty)
(.node 2722923630495038580250130652321713000198 2
.empty
.empty)))
(.node 2722923671059857787553471429843176427270 33
(.node 2722923671059857787553471429834584362762 32
(.node 2722923630569333120922631036269212733314 58
(.node 2722923630569333120922631036269078548356 58
.empty
.empty)
.empty)
(.node 2722923671059857787553471429843176410890 33
(.node 2722923671059857787553471429834586492162 32
.empty
.empty)
.empty))
(.node 2722923671059857787553471500229100457738 32
(.node 2722923671059857787553471500224805506562 33
(.node 2722923671059857787553471500224804425482 33
.empty
.empty)
.empty)
(.node 2722923671059857787553471500229100474118 32
.empty
.empty))))
(.node 2722923671064818616425147641307789299588 69
(.node 2722923671059857787553471553018543492874 33
(.node 2722923671059857787553471535422062497542 32
(.node 2722923671059857787553471535422062481162 32
(.node 2722923671059857787553471535417767529986 34
.empty
.empty)
.empty)
(.node 2722923671059857787553471553009953574146 34
(.node 2722923671059857787553471553009951444746 34
.empty
.empty)
.empty))
(.node 2722923671064809547710613100506419072774 43
(.node 2722923671064809547710613100506419056394 43
(.node 2722923671059857787553471553018543509254 33
.empty
.empty)
.empty)
(.node 2722923671064818616425147641307789283208 69
.empty
.empty)))
(.node 2722923671064828288496219690558958358408 57
(.node 2722923671064819223766181869685294272388 57
(.node 2722923671064819223766181869685294256008 57
(.node 2722923671064818616425147641307923484546 69
.empty
.empty)
.empty)
(.node 2722923671064819223766181869685428457346 57
.empty
.empty))
(.node 2722923671069761307867754621601720585994 43
(.node 2722923671064828288496219690559092559746 57
(.node 2722923671064828288496219690558958374788 57
.empty
.empty)
.empty)
(.node 2722923671069761307867754621601720602374 43
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart44 : PairHints :=
(.node 2722923671089579836095971502555741064966 53
(.node 2722923671089570770997368104175571308418 55
(.node 2722923671079667250682904917991149293448 56
(.node 2722923671069780047472985763723257335688 56
(.node 2722923671069775213171011336462143082376 68
(.node 2722923671069766148220261105050439913346 56
(.node 2722923671069766148220261105050305728388 56
.empty
.empty)
.empty)
(.node 2722923671069775213171011336462277283714 68
(.node 2722923671069775213171011336462143098756 68
.empty
.empty)
.empty))
(.node 2722923671079664828182037663792323645194 43
(.node 2722923671069780047472985763723391537026 56
(.node 2722923671069780047472985763723257352068 56
.empty
.empty)
.empty)
(.node 2722923671079664828182037663792323661574 43
.empty
.empty)))
(.node 2722923671079683567196972995563744677768 56
(.node 2722923671079681151336933607919685488520 68
(.node 2722923671079667250682904917991283494786 56
(.node 2722923671079667250682904917991149309828 56
.empty
.empty)
.empty)
(.node 2722923671079681151336933607919819689858 68
(.node 2722923671079681151336933607919685504900 68
.empty
.empty)
.empty))
(.node 2722923671089570770997368104175437107080 55
(.node 2722923671079683567196972995563878879106 56
(.node 2722923671079683567196972995563744694148 56
.empty
.empty)
.empty)
(.node 2722923671089570770997368104175437123460 55
.empty
.empty))))
(.node 2722923671089575606700952807466797125512 54
(.node 2722923671089573788662508971831392751370 79
(.node 2722923671089573188849151448621862375304 55
(.node 2722923671089571370810869742564453420806 79
(.node 2722923671089571370810869742564453404426 79
.empty
.empty)
.empty)
(.node 2722923671089573188849151448621996576642 55
(.node 2722923671089573188849151448621862391684 55
.empty
.empty)
.empty))
(.node 2722923671089575604929633022028345790218 54
(.node 2722923671089575604929633022028211605260 54
(.node 2722923671089573788662508971831392767750 79
.empty
.empty)
.empty)
(.node 2722923671089575604929633022028345806598 54
.empty
.empty)))
(.node 2722923671089579835136974997903333445388 53
(.node 2722923671089576206514148201099405840138 30
(.node 2722923671089575606700952807466931326850 54
(.node 2722923671089575606700952807466797141892 54
.empty
.empty)
.empty)
(.node 2722923671089576206514148201099405856518 30
.empty
.empty))
(.node 2722923671089579836095971502555606863628 53
(.node 2722923671089579835136974997903467646726 53
(.node 2722923671089579835136974997903467630346 53
.empty
.empty)
.empty)
(.node 2722923671089579836095971502555741048586 53
.empty
.empty)))))
(.node 2722923671089587090831327697458976821124 54
(.node 2722923671089587087511436181748166692738 55
(.node 2722923671089584672389086413067394748290 67
(.node 2722923671089582255127742994167750987650 67
(.node 2722923671089582255127742994167616802692 67
(.node 2722923671089582255127742994167616786312 67
.empty
.empty)
.empty)
(.node 2722923671089584672389086413067260563332 67
(.node 2722923671089584672389086413067260546952 67
.empty
.empty)
.empty))
(.node 2722923671089587087511436181748032491400 55
(.node 2722923671089585880355675335862464319238 66
(.node 2722923671089585880355675335862464302858 66
.empty
.empty)
.empty)
(.node 2722923671089587087511436181748032507780 55
.empty
.empty)))
(.node 2722923671089587088692325040040984448898 53
(.node 2722923671089587088101876107294948200322 55
(.node 2722923671089587088101876107294814015364 55
(.node 2722923671089587088101876107294813998984 55
.empty
.empty)
.empty)
(.node 2722923671089587088692325040040850263940 53
(.node 2722923671089587088692325040040850247560 53
.empty
.empty)
.empty))
(.node 2722923671089587090240887771912329498498 54
(.node 2722923671089587090240887771912195313540 54
(.node 2722923671089587090240887771912195297160 54
.empty
.empty)
.empty)
(.node 2722923671089587090831327697458976804744 54
.empty
.empty))))
(.node 2722923671094531597654606214893378490248 66
(.node 2722923671094521923813079080130320043908 69
(.node 2722923671089587091421776630205013069700 53
(.node 2722923671089587091421776630205013053320 53
(.node 2722923671089587090831327697459111006082 54
.empty
.empty)
.empty)
(.node 2722923671094521923813079080130320027528 69
(.node 2722923671089587091421776630205147254658 53
.empty
.empty)
.empty))
(.node 2722923671094527362651101772654518505348 81
(.node 2722923671094527362651101772654518488968 81
(.node 2722923671094521923813079080130454228866 69
.empty
.empty)
.empty)
(.node 2722923671094527362651101772654652690306 81
.empty
.empty)))
(.node 2722923671094537036492628907417711153026 66
(.node 2722923671094537036492628907417576951688 66
(.node 2722923671094531597654606214893512691586 66
(.node 2722923671094531597654606214893378506628 66
.empty
.empty)
.empty)
(.node 2722923671094537036492628907417576968068 66
.empty
.empty))
(.node 2722923671099471868810603748173529763594 43
(.node 2722923671094537640955538714731090054918 68
(.node 2722923671094537640955538714731090038538 68
.empty
.empty)
.empty)
(.node 2722923671099471868810603748173529779974 43
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart45 : PairHints :=
(.node 2722923671104442367687424609491451645826 55
(.node 2722923671104432700191037004129194479490 67
(.node 2722923671104424842542684822469034381186 55
(.node 2722923671099490607530175002000664055688 57
(.node 2722923671099489400005875591409187704712 69
(.node 2722923671099473082385435214978380992386 57
(.node 2722923671099473082385435214978246807428 57
.empty
.empty)
.empty)
(.node 2722923671099489400005875591409321906050 69
(.node 2722923671099489400005875591409187721092 69
.empty
.empty)
.empty))
(.node 2722923671104424842542684822468900179848 55
(.node 2722923671099490607530175002000798257026 57
(.node 2722923671099490607530175002000664072068 57
.empty
.empty)
.empty)
(.node 2722923671104424842542684822468900196228 55
.empty
.empty)))
(.node 2722923671104431489716168260070543511308 53
(.node 2722923671104431488904709679210927542028 53
(.node 2722923671104425442356474691216888336134 79
(.node 2722923671104425442356474691216888319754 79
.empty
.empty)
.empty)
(.node 2722923671104431488904709679211061743366 53
(.node 2722923671104431488904709679211061726986 53
.empty
.empty)
.empty))
(.node 2722923671104432700191037004129060278152 67
(.node 2722923671104431489716168260070677712646 53
(.node 2722923671104431489716168260070677696266 53
.empty
.empty)
.empty)
(.node 2722923671104432700191037004129060294532 67
.empty
.empty))))
(.node 2722923671104434513949836214653244936066 54
(.node 2722923671104434511292856540894352953100 54
(.node 2722923671104433305023926528031522819970 55
(.node 2722923671104433305023926528031388635012 55
(.node 2722923671104433305023926528031388618632 55
.empty
.empty)
.empty)
(.node 2722923671104433904837211993651176050438 79
(.node 2722923671104433904837211993651176034058 79
.empty
.empty)
.empty))
(.node 2722923671104434513949836214653110734728 54
(.node 2722923671104434511292856540894487154438 54
(.node 2722923671104434511292856540894487138058 54
.empty
.empty)
.empty)
(.node 2722923671104434513949836214653110751108 54
.empty
.empty)))
(.node 2722923671104441160605738970277813440392 67
(.node 2722923671104439950720688663814667783946 66
(.node 2722923671104435113763031608285719465734 30
(.node 2722923671104435113763031608285719449354 30
.empty
.empty)
.empty)
(.node 2722923671104439950720688663814667800326 66
.empty
.empty))
(.node 2722923671104442367687424609491317444488 55
(.node 2722923671104441160605738970277947641730 67
(.node 2722923671104441160605738970277813456772 67
.empty
.empty)
.empty)
(.node 2722923671104442367687424609491317460868 55
.empty
.empty)))))
(.node 2722923671114338030352274606119781420936 80
(.node 2722923671104442371598188396313270849412 54
(.node 2722923671104442369753964348905186922370 55
(.node 2722923671104442369531648656899669757826 54
(.node 2722923671104442369531648656899535572868 54
(.node 2722923671104442369531648656899535556488 54
.empty
.empty)
.empty)
(.node 2722923671104442369753964348905052737412 55
(.node 2722923671104442369753964348905052721032 55
.empty
.empty)
.empty))
(.node 2722923671104442370049193318877832417154 53
(.node 2722923671104442370049193318877698232196 53
(.node 2722923671104442370049193318877698215816 53
.empty
.empty)
.empty)
(.node 2722923671104442371598188396313270833032 54
.empty
.empty)))
(.node 2722923671114330174252908494695939215236 68
(.node 2722923671104442371893417366285916344196 53
(.node 2722923671104442371893417366285916327816 53
(.node 2722923671104442371598188396313405034370 54
.empty
.empty)
.empty)
(.node 2722923671114330174252908494695939198856 68
(.node 2722923671104442371893417366286050529154 53
.empty
.empty)
.empty))
(.node 2722923671114335011210565550224887549828 66
(.node 2722923671114335011210565550224887533448 66
(.node 2722923671114330174252908494696073400194 68
.empty
.empty)
.empty)
(.node 2722923671114335011210565550225021734786 66
.empty
.empty))))
(.node 2722923671124238530934552782065374875528 66
(.node 2722923671114343471772841468962242842378 69
(.node 2722923671114342867309931661648729755528 66
(.node 2722923671114338030352274606119915622274 80
(.node 2722923671114338030352274606119781437316 80
.empty
.empty)
.empty)
(.node 2722923671114342867309931661648863956866 66
(.node 2722923671114342867309931661648729771908 66
.empty
.empty)
.empty))
(.node 2722923671124236112418830766153481621380 68
(.node 2722923671124236112418830766153481605000 68
(.node 2722923671114343471772841468962242858758 69
.empty
.empty)
.empty)
(.node 2722923671124236112418830766153615806338 68
.empty
.empty)))
(.node 2722923671124241551256853458677814267778 80
(.node 2722923671124241551256853458677680066440 80
(.node 2722923671124238530934552782065509076866 66
(.node 2722923671124238530934552782065374891908 66
.empty
.empty)
.empty)
(.node 2722923671124241551256853458677680082820 80
.empty
.empty))
(.node 2722923671124243969772575474589573336968 66
(.node 2722923671124242155719763265991193169670 67
(.node 2722923671124242155719763265991193153290 67
.empty
.empty)
.empty)
(.node 2722923671124243969772575474589573353348 66
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart46 : PairHints :=
(.node 2722923671134142051249015968249796890498 55
(.node 2722923671129201170981943452208253144838 54
(.node 2722923671129190895111882252710529503108 66
(.node 2722923671129189685817127756607163764612 81
(.node 2722923671124249409939069985194446442250 54
(.node 2722923671124244574235485281903086440198 69
(.node 2722923671124244574235485281903086423818 69
.empty
.empty)
.empty)
(.node 2722923671129189685817127756607163748232 81
(.node 2722923671124249409939069985194446458630 54
.empty
.empty)
.empty))
(.node 2722923671129190290280037563920676851462 67
(.node 2722923671129190290280037563920676835082 67
(.node 2722923671129189685817127756607297949570 81
.empty
.empty)
.empty)
(.node 2722923671129190895111882252710529486728 66
.empty
.empty)))
(.node 2722923671129192707393807030231852650370 69
(.node 2722923671129191499574792060024042589958 68
(.node 2722923671129191499574792060024042573578 68
(.node 2722923671129190895111882252710663688066 66
.empty
.empty)
.empty)
(.node 2722923671129192707393807030231718465412 69
(.node 2722923671129192707393807030231718449032 69
.empty
.empty)
.empty))
(.node 2722923671129193916688561526335218388866 66
(.node 2722923671129193916688561526335084203908 66
(.node 2722923671129193916688561526335084187528 66
.empty
.empty)
.empty)
(.node 2722923671129201170981943452208253128458 54
.empty
.empty))))
(.node 2722923671134142048667102301878157348740 54
(.node 2722923671134137213553957524133713022850 56
(.node 2722923671134136005808513357439835836290 57
(.node 2722923671134136005808513357439701651332 57
(.node 2722923671134136005808513357439701634952 57
.empty
.empty)
.empty)
(.node 2722923671134137213553957524133578837892 56
(.node 2722923671134137213553957524133578821512 56
.empty
.empty)
.empty))
(.node 2722923671134139630815300943033356783490 56
(.node 2722923671134139630815300943033222598532 56
(.node 2722923671134139630815300943033222582152 56
.empty
.empty)
.empty)
(.node 2722923671134142048667102301878157332360 54
.empty
.empty)))
(.node 2722923671134142049847991160170975088520 53
(.node 2722923671134142049257542227424938856324 54
(.node 2722923671134142049257542227424938839944 54
(.node 2722923671134142048667102301878291533698 54
.empty
.empty)
.empty)
(.node 2722923671134142049257542227425073041282 54
.empty
.empty))
(.node 2722923671134142051249015968249662689160 55
(.node 2722923671134142049847991160171109289858 53
(.node 2722923671134142049847991160170975104900 53
.empty
.empty)
.empty)
(.node 2722923671134142051249015968249662705540 55
.empty
.empty)))))
(.node 2722923671134145677510893719596557684616 53
(.node 2722923671134144466223215323588454813572 57
(.node 2722923671134142052429904826542614646658 53
(.node 2722923671134142051839455893796578398082 55
(.node 2722923671134142051839455893796444213124 55
(.node 2722923671134142051839455893796444196744 55
.empty
.empty)
.empty)
(.node 2722923671134142052429904826542480461700 53
(.node 2722923671134142052429904826542480445320 53
.empty
.empty)
.empty))
(.node 2722923671134142655269131860201317076866 55
(.node 2722923671134142655269131860201182891908 55
(.node 2722923671134142655269131860201182875528 55
.empty
.empty)
.empty)
(.node 2722923671134144466223215323588454797192 57
.empty
.empty)))
(.node 2722923671134145676845811133825737592708 55
(.node 2722923671134145675149125010210176929668 54
(.node 2722923671134145675149125010210176913288 54
(.node 2722923671134144466223215323588588998530 57
.empty
.empty)
.empty)
(.node 2722923671134145676845811133825737576328 55
(.node 2722923671134145675149125010210311114626 54
.empty
.empty)
.empty))
(.node 2722923671134145677215664749623912206212 54
(.node 2722923671134145677215664749623912189832 54
(.node 2722923671134145676845811133825871777666 55
.empty
.empty)
.empty)
(.node 2722923671134145677215664749624046391170 54
.empty
.empty))))
(.node 2722923671134147490087038660773995351938 55
(.node 2722923671134145679207579843212118347656 53
(.node 2722923671134145678912350873239472852872 55
(.node 2722923671134145677510893719596691885954 53
(.node 2722923671134145677510893719596557700996 53
.empty
.empty)
.empty)
(.node 2722923671134145678912350873239607054210 55
(.node 2722923671134145678912350873239472869252 55
.empty
.empty)
.empty))
(.node 2722923671134147490087038660773861150600 55
(.node 2722923671134145679207579843212252548994 53
(.node 2722923671134145679207579843212118364036 53
.empty
.empty)
.empty)
(.node 2722923671134147490087038660773861166980 55
.empty
.empty)))
(.node 2722923671134150512401731812533799522054 55
(.node 2722923671134149907938822005220420620162 55
(.node 2722923671134149907938822005220286435204 55
(.node 2722923671134149907938822005220286418824 55
.empty
.empty)
.empty)
(.node 2722923671134150512401731812533799505674 55
.empty
.empty))
(.node 2722923671134151117750373565763805515650 55
(.node 2722923671134151117750373565763671330692 55
(.node 2722923671134151117750373565763671314312 55
.empty
.empty)
.empty)
(.node 2722923671134151722213283373077184401162 55
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart47 : PairHints :=
(.node 2722923711659347780504215216013481922316 53
(.node 2722923711624686066450173950707616974594 19
(.node 2722923671134152930253533057030592401220 20
(.node 2722923671134152326676283252385527631746 54
(.node 2722923671134152325790623364065355370370 54
(.node 2722923671134152325790623364065221185412 54
(.node 2722923671134152325790623364065221169032 54
.empty
.empty)
.empty)
(.node 2722923671134152326676283252385393446788 54
(.node 2722923671134152326676283252385393430408 54
.empty
.empty)
.empty))
(.node 2722923671134152328226188056945829089154 56
(.node 2722923671134152328226188056945694904196 56
(.node 2722923671134152328226188056945694887816 56
.empty
.empty)
.empty)
(.node 2722923671134152930253533057002681929538 32
.empty
.empty)))
(.node 2722923671134152931139193059659168616264 21
(.node 2722923671134152930253533171378734272262 57
(.node 2722923671134152930253533171378734255882 57
(.node 2722923671134152930253533171351884402504 20
.empty
.empty)
.empty)
(.node 2722923671134152931139192892574203383620 21
(.node 2722923671134152931139192892533411155778 33
.empty
.empty)
.empty))
(.node 2722923711624686066450173950707482773256 43
(.node 2722923671134152931139193059698906533638 56
(.node 2722923671134152931139193059698906517258 56
.empty
.empty)
.empty)
(.node 2722923711624686066450173950707482789636 31
.empty
.empty))))
(.node 2722923711654405691457843204419084652420 69
(.node 2722923711624695737782376437893127735042 19
(.node 2722923711624695735495538619106937276162 19
(.node 2722923711624695735495538619106803091204 31
(.node 2722923711624695735495538619106803074824 43
.empty
.empty)
.empty)
(.node 2722923711624695737782376437892993550084 31
(.node 2722923711624695737782376437892993533704 43
.empty
.empty)
.empty))
(.node 2722923711654388164911583213359103217538 57
(.node 2722923711654388164911583213358969032580 57
(.node 2722923711654388164911583213358969016200 57
.empty
.empty)
.empty)
(.node 2722923711654405691457843204419084636040 69
.empty
.empty)))
(.node 2722923711654406295920753011732597722890 69
(.node 2722923711654406294371658855106297237380 57
(.node 2722923711654406294371658855106297221000 57
(.node 2722923711654405691457843204419218837378 69
.empty
.empty)
.empty)
(.node 2722923711654406294371658855106431422338 57
.empty
.empty))
(.node 2722923711659339925068832820849622421380 56
(.node 2722923711659339925068832820849622405000 56
(.node 2722923711654406295920753011732597739270 69
.empty
.empty)
.empty)
(.node 2722923711659339925068832820849756606338 56
.empty
.empty)))))
(.node 2722923711659358054528908462596950609800 56
(.node 2722923711659348992013020362523851362178 56
(.node 2722923711659348387327668762414046269320 68
(.node 2722923711659347781020597949287782993676 53
(.node 2722923711659347780504215216013616123654 53
(.node 2722923711659347780504215216013616107274 53
.empty
.empty)
.empty)
(.node 2722923711659347781020597949287917195014 53
(.node 2722923711659347781020597949287917178634 53
.empty
.empty)
.empty))
(.node 2722923711659348992013020362523717160840 56
(.node 2722923711659348387327668762414180470658 68
(.node 2722923711659348387327668762414046285700 68
.empty
.empty)
.empty)
(.node 2722923711659348992013020362523717177220 56
.empty
.empty)))
(.node 2722923711659349596475984213033832976260 54
(.node 2722923711659349593966614520661904756486 54
(.node 2722923711659349593966614520661904740106 54
(.node 2722923711659349593966614520661770555148 54
.empty
.empty)
.empty)
(.node 2722923711659349596475984213033832959880 54
.empty
.empty))
(.node 2722923711659357452057706583287710388100 68
(.node 2722923711659357452057706583287710371720 68
(.node 2722923711659349596475984213033967161218 54
.empty
.empty)
.empty)
(.node 2722923711659357452057706583287844573058 68
.empty
.empty))))
(.node 2722923711659358056890677171983331381128 53
(.node 2722923711659358056520670433797826187140 54
(.node 2722923711659358056520616390601223458570 68
(.node 2722923711659358054528908462597084811138 56
(.node 2722923711659358054528908462596950626180 56
.empty
.empty)
.empty)
(.node 2722923711659358056520670433797826170760 54
(.node 2722923711659358056520616390601223474950 68
.empty
.empty)
.empty))
(.node 2722923711659358056743058183397381279620 56
(.node 2722923711659358056743058183397381263240 56
(.node 2722923711659358056520670433797960372098 54
.empty
.empty)
.empty)
(.node 2722923711659358056743058183397515464578 56
.empty
.empty)))
(.node 2722923711659358058734820154598391025538 54
(.node 2722923711659358058734820154598256824200 54
(.node 2722923711659358056890677171983465582466 53
(.node 2722923711659358056890677171983331397508 53
.empty
.empty)
.empty)
(.node 2722923711659358058734820154598256840580 54
.empty
.empty))
(.node 2722923711659358058882439143184341143426 53
(.node 2722923711659358058882439143184206958468 53
(.node 2722923711659358058882439143184206942088 53
.empty
.empty)
.empty)
(.node 2722923711664300145271741417825540034316 55
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart48 : PairHints :=
(.node 2722923711698961255453556013340093353860 57
(.node 2722923711694011917353911370304624037764 57
(.node 2722923711664309816752670787903575068548 7
(.node 2722923711664300147707306119504388427520 8
(.node 2722923711664300147707306119502107283200 8
(.node 2722923711664300147707306110708161728256 8
(.node 2722923711664300145271741417825674235654 55
.empty
.empty)
.empty)
(.node 2722923711664300147707306119504254766980 7
(.node 2722923711664300147707306119504254750600 7
.empty
.empty)
.empty))
(.node 2722923711664309816752670787901427584768 8
(.node 2722923711664309816752670779107482029824 8
(.node 2722923711664300147707306119504388951938 7
.empty
.empty)
.empty)
(.node 2722923711664309816752670787903575052168 7
.empty
.empty)))
(.node 2722923711664309819039508606689765527428 7
(.node 2722923711664309819039508597893672488704 8
(.node 2722923711664309816752670787903709253506 7
(.node 2722923711664309816752670787903708729088 8
.empty
.empty)
.empty)
(.node 2722923711664309819039508606689765511048 7
(.node 2722923711664309819039508606687618043648 8
.empty
.empty)
.empty))
(.node 2722923711694010708650164086108748648210 45
(.node 2722923711664309819039508606689899712386 7
(.node 2722923711664309819039508606689899187968 8
.empty
.empty)
.empty)
(.node 2722923711694011917353911370304624021384 57
.empty
.empty))))
(.node 2722923711698954003669525756641162055560 57
(.node 2722923711694020377916187289041979346694 57
(.node 2722923711694019773453277481728466259844 57
(.node 2722923711694019773453277481728466243464 57
(.node 2722923711694011917353911370304758222722 57
.empty
.empty)
.empty)
(.node 2722923711694020377916187289041979330314 57
(.node 2722923711694019773453277481728600444802 57
.empty
.empty)
.empty))
(.node 2722923711694020380056144542455325265700 45
(.node 2722923711694020380056144542389843005218 45
(.node 2722923711694020380056144436862496542498 33
.empty
.empty)
.empty)
(.node 2722923711694020380056144542455341137920 45
.empty
.empty)))
(.node 2722923711698954003964754726613941751682 56
(.node 2722923711698954003964754726613807550344 56
(.node 2722923711698954003669525756641296256898 57
(.node 2722923711698954003669525756641162071940 57
.empty
.empty)
.empty)
(.node 2722923711698954003964754726613807566724 56
.empty
.empty))
(.node 2722923711698960652539740362653014953858 69
(.node 2722923711698960652539740362652880768900 69
(.node 2722923711698960652539740362652880752520 69
.empty
.empty)
.empty)
(.node 2722923711698961255453556013340093337480 57
.empty
.empty)))))
(.node 2722923711698962466371732074254384006914 8
(.node 2722923711698962466297404666069759594246 68
(.node 2722923711698961861834494858756380692354 68
(.node 2722923711698961257002650169966393855750 69
(.node 2722923711698961257002650169966393839370 69
(.node 2722923711698961255453556013340227538818 57
.empty
.empty)
.empty)
(.node 2722923711698961861834494858756246507396 68
(.node 2722923711698961861834494858756246491016 68
.empty
.empty)
.empty))
(.node 2722923711698962464379465699961949654914 56
(.node 2722923711698962464379465699961815469956 56
(.node 2722923711698962464379465699961815453576 56
.empty
.empty)
.empty)
(.node 2722923711698962466297404666069759577866 68
.empty
.empty)))
(.node 2722923711698962466371731801642072295170 8
(.node 2722923711698962466297458709266496491394 54
(.node 2722923711698962466297458709266362306436 54
(.node 2722923711698962466297458709266362290056 54
.empty
.empty)
.empty)
(.node 2722923711698962466371731801642063892230 20
(.node 2722923711698962466371731801642062843396 21
.empty
.empty)
.empty))
(.node 2722923711698962466371732074254374538760 21
(.node 2722923711698962466371731942379560668934 15
(.node 2722923711698962466371731942379560652554 3
.empty
.empty)
.empty)
(.node 2722923711698962466371732074254375587594 20
.empty
.empty))))
(.node 2722923711698962468585413420760274833282 55
(.node 2722923711698962466741234409348196224904 53
(.node 2722923711698962466667420411455593795464 56
(.node 2722923711698962466371732074288743747334 2
(.node 2722923711698962466371732074288743730954 14
.empty
.empty)
.empty)
(.node 2722923711698962466667420411455727996802 56
(.node 2722923711698962466667420411455593811844 56
.empty
.empty)
.empty))
(.node 2722923711698962468585413420760140631944 55
(.node 2722923711698962466741234409348330426242 53
(.node 2722923711698962466741234409348196241284 53
.empty
.empty)
.empty)
(.node 2722923711698962468585413420760140648324 55
.empty
.empty)))
(.node 2722923711698963072826782155205118545800 57
(.node 2722923711698962468659227418652877262722 53
(.node 2722923711698962468659227418652743077764 53
(.node 2722923711698962468659227418652743061384 53
.empty
.empty)
.empty)
(.node 2722923711698962468807305633596624211730 44
.empty
.empty))
(.node 2722923711698963073122011125177764040584 56
(.node 2722923711698963072826782155205252747138 57
(.node 2722923711698963072826782155205118562180 57
.empty
.empty)
.empty)
(.node 2722923711698963073122011125177764056964 56
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart49 : PairHints :=
(.node 2722923711698972137778361048947317821194 55
(.node 2722923711698970931288042953618803003154 33
(.node 2722923711698963677584974975687879856004 54
(.node 2722923711698963675371906118798152306562 54
(.node 2722923711698963675298092120905549877122 56
(.node 2722923711698963675298092120905415692164 56
(.node 2722923711698963675298092120905415675784 56
.empty
.empty)
.empty)
(.node 2722923711698963675371906118798018121604 54
(.node 2722923711698963675371906118798018105224 54
.empty
.empty)
.empty))
(.node 2722923711698963677511160977795411611522 56
(.node 2722923711698963677511160977795277426564 56
(.node 2722923711698963677511160977795277410184 56
.empty
.empty)
.empty)
(.node 2722923711698963677584974975687879839624 54
.empty
.empty)))
(.node 2722923711698970929073722219217562930950 57
(.node 2722923711698970324610812411904049844100 57
(.node 2722923711698970324610812411904049827720 57
(.node 2722923711698963677584974975688014040962 54
.empty
.empty)
.empty)
(.node 2722923711698970929073722219217562914570 57
(.node 2722923711698970324610812411904184029058 57
.empty
.empty)
.empty))
(.node 2722923711698970931287466616011786030888 33
(.node 2722923711698970931287466615986022518568 21
(.node 2722923711698970931287466343373710823204 21
.empty
.empty)
.empty)
(.node 2722923711698970931287466616011801919488 33
.empty
.empty))))
(.node 2722923711698971533536722098525771960196 56
(.node 2722923711698971533315451241633938935682 55
(.node 2722923711698971533241646250940591247234 54
(.node 2722923711698971533241646250940457062276 54
(.node 2722923711698971533241646250940457045896 54
.empty
.empty)
.empty)
(.node 2722923711698971533315451241633804750724 55
(.node 2722923711698971533315451241633804734344 55
.empty
.empty)
.empty))
(.node 2722923711698971533389265239526541365122 53
(.node 2722923711698971533389265239526407180164 53
(.node 2722923711698971533389265239526407163784 53
.empty
.empty)
.empty)
(.node 2722923711698971533536722098525771943816 56
.empty
.empty)))
(.node 2722923711698971533684341087111722061704 53
(.node 2722923711698971533610527089219119648644 56
(.node 2722923711698971533610527089219119632264 56
(.node 2722923711698971533536722098525906145154 56
.empty
.empty)
.empty)
(.node 2722923711698971533610527089219253833602 56
.empty
.empty))
(.node 2722923711698972137704556058253970132746 54
(.node 2722923711698971533684341087111856263042 53
(.node 2722923711698971533684341087111722078084 53
.empty
.empty)
.empty)
(.node 2722923711698972137704556058253970149126 54
.empty
.empty)))))
(.node 2722923711698972140213286230646345334784 32
(.node 2722923711698972140213285958002886840100 20
(.node 2722923711698972138073436896532632719114 56
(.node 2722923711698972137852175046839920267014 53
(.node 2722923711698972137852175046839920250634 53
(.node 2722923711698972137778361048947317837574 55
.empty
.empty)
.empty)
(.node 2722923711698972137999631905839285047046 56
(.node 2722923711698972137999631905839285030666 56
.empty
.empty)
.empty))
(.node 2722923711698972138147250894425235164934 53
(.node 2722923711698972138147250894425235148554 53
(.node 2722923711698972138073436896532632735494 56
.empty
.empty)
.empty)
(.node 2722923711698972140213285957968535490338 32
.empty
.empty)))
(.node 2722923711698972140213286098740383616804 15
(.node 2722923711698972140213286089943200829220 44
(.node 2722923711698972140213286089877718568738 44
(.node 2722923711698972140213285958002895243040 8
.empty
.empty)
.empty)
(.node 2722923711698972140213286098740383600424 3
(.node 2722923711698972140213286089943216701440 44
.empty
.empty)
.empty))
(.node 2722923711698972140213286230615206954784 8
(.node 2722923711698972140213286230615198535464 20
(.node 2722923711698972140213286098740517801762 27
.empty
.empty)
.empty)
(.node 2722923711698972140213286230646329446184 32
.empty
.empty))))
(.node 2722923711698972140213286230680839260162 1
(.node 2722923711698972140213286230680705058824 3
(.node 2722923711698972140213286230649700880162 27
(.node 2722923711698972140213286230649566695204 2
(.node 2722923711698972140213286230649566678824 14
.empty
.empty)
.empty)
(.node 2722923711698972140213286230680697605924 15
(.node 2722923711698972140213286230680697589544 14
.empty
.empty)
.empty))
(.node 2722923711698972140213286230680830869504 20
(.node 2722923711698972140213286230680823400224 8
(.node 2722923711698972140213286230680705075204 2
.empty
.empty)
.empty)
(.node 2722923711698972140213286230680831790882 1
.empty
.empty)))
(.node 2722923711698972140213358138742235500324 44
(.node 2722923711698972140213358121150049439264 45
(.node 2722923711698972140213358121150048374564 45
(.node 2722923711698972140213358121145754455842 45
.empty
.empty)
.empty)
(.node 2722923711698972140213358138742235483944 44
.empty
.empty))
(.node 2722923711698972140213358270682547359524 21
(.node 2722923711698972140213358270642828611362 33
(.node 2722923711698972140213358138742369685282 44
.empty
.empty)
.empty)
(.node 2722923711698972140213358288235013607208 33
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart50 : PairHints :=
(.node 2722923752224166989504017016340551831426 66
(.node 2722923711698972140213862550696048525312 20
(.node 2722923711698972140213358288274877187842 8
(.node 2722923711698972140213358288274734485284 20
(.node 2722923711698972140213358288239443840802 32
(.node 2722923711698972140213358288239309655844 32
(.node 2722923711698972140213358288239309639464 32
.empty
.empty)
.empty)
(.node 2722923711698972140213358288274734468904 20
(.node 2722923711698972140213358288270438436648 21
.empty
.empty)
.empty))
(.node 2722923711698972140213358288274867621408 21
(.node 2722923711698972140213358288274743002884 8
(.node 2722923711698972140213358288274742986504 8
.empty
.empty)
.empty)
(.node 2722923711698972140213358288274868670242 20
.empty
.empty)))
(.node 2722923711698972140213790638171518799362 9
(.node 2722923711698972140213790361162232237056 10
(.node 2722923711698972140213718580577479822336 10
(.node 2722923711698972140213718303568195357696 10
.empty
.empty)
.empty)
(.node 2722923711698972140213790638171516701696 10
(.node 2722923711698972140213790361162234334722 9
.empty
.empty)
.empty))
(.node 2722923711698972140213862550665455341330 30
(.node 2722923711698972140213862418756272262930 8
(.node 2722923711698972140213862418756271214096 9
.empty
.empty)
.empty)
(.node 2722923711698972140213862550696041121552 8
.empty
.empty))))
(.node 2722923711698972140213862695796150898450 1
(.node 2722923711698972140213862568288242960130 8
(.node 2722923711698972140213862568253346418450 32
(.node 2722923711698972140213862550696056915970 1
(.node 2722923711698972140213862550696049512210 1
.empty
.empty)
.empty)
(.node 2722923711698972140213862568288234508050 20
(.node 2722923711698972140213862568288233459216 21
.empty
.empty)
.empty))
(.node 2722923711698972140213862695796142507792 8
(.node 2722923711698972140213862695765556727570 8
(.node 2722923711698972140213862695765555678736 9
.empty
.empty)
.empty)
(.node 2722923711698972140213862695796149911552 20
.empty
.empty)))
(.node 2722923752224162152546359960811469295496 67
(.node 2722923711698972140213862695800444817170 20
(.node 2722923711698972140213862695800443768336 21
(.node 2722923711698972140213862695796158302210 1
.empty
.empty)
.empty)
(.node 2722923711698972140213862695800453269250 8
.empty
.empty))
(.node 2722923752224166989504017016340417630088 66
(.node 2722923752224162152546359960811603496834 67
(.node 2722923752224162152546359960811469311876 67
.empty
.empty)
.empty)
(.node 2722923752224166989504017016340417646468 66
.empty
.empty)))))
(.node 2722923792788990426424413036950591131528 66
(.node 2722923752248926393203107926961385148292 67
(.node 2722923752224173636972711418314572173186 66
(.node 2722923752224168800015054362785623838594 79
(.node 2722923752224168800015054362785489653636 79
(.node 2722923752224168800015054362785489637256 79
.empty
.empty)
.empty)
(.node 2722923752224173636972711418314437988228 66
(.node 2722923752224173636972711418314437971848 66
.empty
.empty)
.empty))
(.node 2722923752229119351246376269256045629314 79
(.node 2722923752229119351246376269255911444356 79
(.node 2722923752229119351246376269255911427976 79
.empty
.empty)
.empty)
(.node 2722923752248926393203107926961385131912 67
.empty
.empty)))
(.node 2722923792788986196217062053876214566788 66
(.node 2722923792788983777701340037964321296260 67
(.node 2722923792788983777701340037964321279880 67
(.node 2722923752248926393203107926961519333250 67
.empty
.empty)
.empty)
(.node 2722923792788986196217062053876214550408 66
(.node 2722923792788983777701340037964455481218 67
.empty
.empty)
.empty))
(.node 2722923792788988007908691021038697877380 79
(.node 2722923792788988007908691021038697861000 79
(.node 2722923792788986196217062053876348751746 66
.empty
.empty)
.empty)
(.node 2722923792788988007908691021038832062338 79
.empty
.empty))))
(.node 2722923833319143081019054153232001535496 54
(.node 2722923792803842080192165732656694710152 67
(.node 2722923792793938559140012927509119651720 79
(.node 2722923792788990426424413036950725332866 66
(.node 2722923792788990426424413036950591147908 66
.empty
.empty)
.empty)
(.node 2722923792793938559140012927509253853058 79
(.node 2722923792793938559140012927509119668100 79
.empty
.empty)
.empty))
(.node 2722923833319143081019054153227840786176 54
(.node 2722923792803842080192165732656828911490 67
(.node 2722923792803842080192165732656694726532 67
.empty
.empty)
.empty)
(.node 2722923833319143081019054153232000519936 54
.empty
.empty)))
(.node 2722923833319143081314283123206793498500 7
(.node 2722923833319143081314283123204646014720 53
(.node 2722923833319143081314283123200486805378 7
(.node 2722923833319143081314283123200486280960 53
.empty
.empty)
.empty)
(.node 2722923833319143081314283123204647030280 53
.empty
.empty))
(.node 2722923833319143081682974810298959040256 57
(.node 2722923833319143081682974810294799306496 57
(.node 2722923833319143081314283123206795054600 19
.empty
.empty)
.empty)
(.node 2722923833319143081682974810298960055816 57
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart51 : PairHints :=
(.node 2722923833324095448517310985094029119040 6
(.node 2722923833324090612814032526577330293248 9
(.node 2722923833319143083749613646493461315584 21
(.node 2722923833319143083749469531244182375424 10
(.node 2722923833319143081978203780271605550600 53
(.node 2722923833319143081978203780271604535040 53
(.node 2722923833319143081978203780267445325698 7
.empty
.empty)
.empty)
(.node 2722923833319143081978203780273753574920 19
(.node 2722923833319143081978203780273752018820 7
.empty
.empty)
.empty))
(.node 2722923833319143083749613646432258231824 9
(.node 2722923833319143083749469531305383297024 22
(.node 2722923833319143083749469531305370717184 10
.empty
.empty)
.empty)
(.node 2722923833319143083749613646493446573584 9
.empty
.empty)))
(.node 2722923833319145499239556206370503036672 54
(.node 2722923833319144290313646519748781936136 57
(.node 2722923833319144290313646519748780920576 57
(.node 2722923833319144290313646519744621186816 57
.empty
.empty)
.empty)
(.node 2722923833319145499239556206366343827330 7
(.node 2722923833319145499239556206366343302912 54
.empty
.empty)
.empty))
(.node 2722923833319145499239556206372652076552 19
(.node 2722923833319145499239556206372650520452 7
(.node 2722923833319145499239556206370504052232 54
.empty
.empty)
.empty)
(.node 2722923833324090612814032526513458252288 9
.empty
.empty))))
(.node 2722923833324094843906863253922911620624 55
(.node 2722923833324094841471424644306391568260 19
(.node 2722923833324093030665671755835679706112 10
(.node 2722923833324093030665671755771807665152 10
(.node 2722923833324090612814032526577340776448 21
.empty
.empty)
.empty)
(.node 2722923833324094841471424644306391551880 7
(.node 2722923833324093030665671755835692285952 22
.empty
.empty)
.empty))
(.node 2722923833324094842135345301373350088580 19
(.node 2722923833324094842135345301373350072200 7
(.node 2722923833324094841471424644306525753218 31
.empty
.empty)
.empty)
(.node 2722923833324094842135345301373484273538 31
.empty
.empty)))
(.node 2722923833324094844054437206576475471872 31
(.node 2722923833324094844054437206512588688912 19
(.node 2722923833324094843906863253984114704384 55
(.node 2722923833324094843906863253984099962384 55
.empty
.empty)
.empty)
(.node 2722923833324094844054437206576460729872 31
.empty
.empty))
(.node 2722923833324095446524387093988219817858 57
(.node 2722923833324095446524387093988085632900 57
(.node 2722923833324095446524387093988085616520 57
.empty
.empty)
.empty)
(.node 2722923833324095448517310985030157078080 6
.empty
.empty)))))
(.node 2722923833343895235590977396115888930816 22
(.node 2722923833324105119923903930896007171792 30
(.node 2722923833324097259396697727472248590212 19
(.node 2722923833324095448517347013891048083152 7
(.node 2722923833324095448517347013827176042192 7
(.node 2722923833324095448517310985094044057600 18
.empty
.empty)
.empty)
(.node 2722923833324097259396697727472248573832 7
(.node 2722923833324095448517347013891063611392 19
.empty
.empty)
.empty))
(.node 2722923833324097259470394658162818453380 57
(.node 2722923833324097259470394658162818437000 57
(.node 2722923833324097259396697727472382775170 31
.empty
.empty)
.empty)
(.node 2722923833324097259470394658162952638338 57
.empty
.empty)))
(.node 2722923833334007430943009147454093807496 57
(.node 2722923833333991715276694353852811315712 9
(.node 2722923833324105119923903930924461262912 6
(.node 2722923833324105119923903930924454383312 18
.empty
.empty)
.empty)
(.node 2722923833333991715276694353916693839872 21
(.node 2722923833333991715276694353916683356672 9
.empty
.empty)
.empty))
(.node 2722923833343895235590977396052004310016 10
(.node 2722923833334007430943009147454228008834 57
(.node 2722923833334007430943009147454093823876 57
.empty
.empty)
.empty)
(.node 2722923833343895235590977396115876350976 10
.empty
.empty))))
(.node 2722923833348856059812948060327544131460 69
(.node 2722923833348852433920932931978212675458 81
(.node 2722923833343910951257436304841496858498 58
(.node 2722923833343910951257436304841362673540 58
(.node 2722923833343910951257436304841362657160 58
.empty
.empty)
.empty)
(.node 2722923833348852433920932931978078490500 81
(.node 2722923833348852433920932931978078474120 81
.empty
.empty)
.empty))
(.node 2722923833348853038605203668177314647938 66
(.node 2722923833348853038605203668177180462980 66
(.node 2722923833348853038605203668177180446600 66
.empty
.empty)
.empty)
(.node 2722923833348856059812948060327544115080 69
.empty
.empty)))
(.node 2722923833353796942442527867230482861056 10
(.node 2722923833348856664497218796526646103940 66
(.node 2722923833348856664497218796526646087560 66
(.node 2722923833348856059812948060327678316418 69
.empty
.empty)
.empty)
(.node 2722923833348856664497218796526780288898 66
.empty
.empty))
(.node 2722923833353796942442671982418558717456 9
(.node 2722923833353796942442527867292757262336 22
(.node 2722923833353796942442527867292744682496 10
.empty
.empty)
.empty)
(.node 2722923833353796942442671982480820538896 9
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart52 : PairHints :=
(.node 2722923833353807818642356353684280463240 57
(.node 2722923833353804798762453275667833835400 55
(.node 2722923833353798755905260438315069345408 7
(.node 2722923833353798151442368645399006216192 30
(.node 2722923833353798151368581669102557396992 54
(.node 2722923833353798151368581669102542654992 54
(.node 2722923833353798151368581669040280833552 54
.empty
.empty)
.empty)
(.node 2722923833353798151442368645398991474192 30
(.node 2722923833353798151442368645335119433232 18
.empty
.empty)
.empty))
(.node 2722923833353798753912318532810750562178 57
(.node 2722923833353798753912318532810616377220 57
(.node 2722923833353798753912318532810616360840 57
.empty
.empty)
.empty)
(.node 2722923833353798755905260438251197304448 7
.empty
.empty)))
(.node 2722923833353800566120636478022061952900 55
(.node 2722923833353798755905278452713578827472 6
(.node 2722923833353798755905278452649706786512 6
(.node 2722923833353798755905260438315084546048 19
.empty
.empty)
.empty)
(.node 2722923833353800566120636478022061936520 55
(.node 2722923833353798755905278452713594355712 18
.empty
.empty)
.empty))
(.node 2722923833353802983381979896921705713540 55
(.node 2722923833353802983381979896921705697160 55
(.node 2722923833353800566120636478022196137858 55
.empty
.empty)
.empty)
(.node 2722923833353802983381979896921839898498 55
.empty
.empty))))
(.node 2722923833353805402414670114059592404866 53
(.node 2722923833353805401824221181313421954952 54
(.node 2722923833353805401233781255766640447368 54
(.node 2722923833353804798762453275667968036738 55
(.node 2722923833353804798762453275667833851780 55
.empty
.empty)
.empty)
(.node 2722923833353805401233781255766774648706 54
(.node 2722923833353805401233781255766640463748 54
.empty
.empty)
.empty))
(.node 2722923833353805402414670114059458203528 53
(.node 2722923833353805401824221181313556156290 54
(.node 2722923833353805401824221181313421971332 54
.empty
.empty)
.empty)
(.node 2722923833353805402414670114059458219908 53
.empty
.empty)))
(.node 2722923833353805404111059000099612430212 56
(.node 2722923833353805403520619074552965107586 56
(.node 2722923833353805403520619074552830922628 56
(.node 2722923833353805403520619074552830906248 56
.empty
.empty)
.empty)
(.node 2722923833353805404111059000099612413832 56
.empty
.empty))
(.node 2722923833353805404701507932845648678788 53
(.node 2722923833353805404701507932845648662408 53
(.node 2722923833353805404111059000099746615170 56
.empty
.empty)
.empty)
(.node 2722923833353805404701507932845782863746 53
.empty
.empty)))))
(.node 2722923833353809633727970057627207503748 56
(.node 2722923833353808425319469924994961117058 54
(.node 2722923833353808424654468404017299476360 55
(.node 2722923833353808423105320204194396262280 54
(.node 2722923833353807818642356353684414664578 57
(.node 2722923833353807818642356353684280479620 57
.empty
.empty)
.empty)
(.node 2722923833353808423105320204194530463618 54
(.node 2722923833353808423105320204194396278660 54
.empty
.empty)
.empty))
(.node 2722923833353808425319469924994826915720 54
(.node 2722923833353808424654468404017433677698 55
(.node 2722923833353808424654468404017299492740 55
.empty
.empty)
.empty)
(.node 2722923833353808425319469924994826932100 54
.empty
.empty)))
(.node 2722923833353808426868618124817864331138 56
(.node 2722923833353808425467088913580911234946 53
(.node 2722923833353808425467088913580777049988 53
(.node 2722923833353808425467088913580777033608 53
.empty
.empty)
.empty)
(.node 2722923833353808426868618124817730146180 56
(.node 2722923833353808426868618124817730129800 56
.empty
.empty)
.empty))
(.node 2722923833353808427016237113403814449026 53
(.node 2722923833353808427016237113403680264068 53
(.node 2722923833353808427016237113403680247688 53
.empty
.empty)
.empty)
(.node 2722923833353809633727970057627207487368 56
.empty
.empty))))
(.node 2722923833353814470169604667852044390280 54
(.node 2722923833353813865706640817341928607620 56
(.node 2722923833353812051579753402073632771972 56
(.node 2722923833353812051579753402073632755592 56
(.node 2722923833353809633727970057627341688706 56
.empty
.empty)
.empty)
(.node 2722923833353813865706640817341928591240 56
(.node 2722923833353812051579753402073766956930 56
.empty
.empty)
.empty))
(.node 2722923833353814469431554760918567522180 54
(.node 2722923833353814469431554760918567505800 54
(.node 2722923833353813865706640817342062792578 56
.empty
.empty)
.empty)
(.node 2722923833353814469431554760918701707138 54
.empty
.empty)))
(.node 2722923833353814471571899491025784672130 55
(.node 2722923833353814471571899491025650470792 55
(.node 2722923833353814470169604667852178591618 54
(.node 2722923833353814470169604667852044406660 54
.empty
.empty)
.empty)
(.node 2722923833353814471571899491025650487172 55
.empty
.empty))
(.node 2722923833358759582636420642115597897602 57
(.node 2722923833358759582636420642115463712644 57
(.node 2722923833358759582636420642115463696264 57
.empty
.empty)
.empty)
(.node 2722923833358766230105115044089484038024 57
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart53 : PairHints :=
(.node 2722923833363711340728139316509047000962 55
(.node 2722923833363709527117094202559767777154 54
(.node 2722923833363708318191184515937911459720 67
(.node 2722923833363701669394801922217304690564 55
(.node 2722923833363701669247182933631354572676 57
(.node 2722923833363701669247182933631354556296 57
(.node 2722923833358766230105115044089618239362 57
.empty
.empty)
.empty)
(.node 2722923833363701669394801922217304674184 55
(.node 2722923833363701669247182933631488757634 57
.empty
.empty)
.empty))
(.node 2722923833363707713506913779738809503620 69
(.node 2722923833363707713506913779738809487240 69
(.node 2722923833363701669394801922217438875522 55
.empty
.empty)
.empty)
(.node 2722923833363707713506913779738943688578 69
.empty
.empty)))
(.node 2722923833363709525494177040840401637256 55
(.node 2722923833363708921031213190330285838216 57
(.node 2722923833363708318191184515938045661058 67
(.node 2722923833363708318191184515937911476100 67
.empty
.empty)
.empty)
(.node 2722923833363708921031213190330420039554 57
(.node 2722923833363708921031213190330285854596 57
.empty
.empty)
.empty))
(.node 2722923833363709527117094202559633575816 54
(.node 2722923833363709525494177040840535838594 55
(.node 2722923833363709525494177040840401653636 55
.empty
.empty)
.empty)
(.node 2722923833363709527117094202559633592196 54
.empty
.empty))))
(.node 2722923833363709529478862911946014363524 53
(.node 2722923833363709527855945750226916609922 53
(.node 2722923833363709527782131752334314180482 55
(.node 2722923833363709527782131752334179995524 55
(.node 2722923833363709527782131752334179979144 55
.empty
.empty)
.empty)
(.node 2722923833363709527855945750226782424964 53
(.node 2722923833363709527855945750226782408584 53
.empty
.empty)
.empty))
(.node 2722923833363709529405048914053546119042 56
(.node 2722923833363709529405048914053411934084 56
(.node 2722923833363709529405048914053411917704 56
.empty
.empty)
.empty)
(.node 2722923833363709529478862911946014347144 53
.empty
.empty)))
(.node 2722923833363710133941574560876997398408 55
(.node 2722923833363710133793955572291047296900 57
(.node 2722923833363710133793955572291047280520 57
(.node 2722923833363709529478862911946148548482 53
.empty
.empty)
.empty)
(.node 2722923833363710133793955572291181481858 57
.empty
.empty))
(.node 2722923833363711340728139316508912799624 55
(.node 2722923833363710133941574560877131599746 55
(.node 2722923833363710133941574560876997414788 55
.empty
.empty)
.empty)
(.node 2722923833363711340728139316508912816004 55
.empty
.empty)))))
(.node 2722923833363717990040949679500094361480 55
(.node 2722923833363717385577985828989978578820 57
(.node 2722923833363711342793670249606251286402 55
(.node 2722923833363711340801953314401649430402 54
(.node 2722923833363711340801953314401515245444 54
(.node 2722923833363711340801953314401515229064 54
.empty
.empty)
.empty)
(.node 2722923833363711342793670249606117101444 55
(.node 2722923833363711342793670249606117085064 55
.empty
.empty)
.empty))
(.node 2722923833363711342867484247498853715842 54
(.node 2722923833363711342867484247498719530884 54
(.node 2722923833363711342867484247498719514504 54
.empty
.empty)
.empty)
(.node 2722923833363717385577985828989978562440 57
.empty
.empty)))
(.node 2722923833363717989819750880202165096324 56
(.node 2722923833363717989598335908122122030980 54
(.node 2722923833363717989598335908122122014600 54
(.node 2722923833363717385577985828990112763778 57
.empty
.empty)
.empty)
(.node 2722923833363717989819750880202165079944 56
(.node 2722923833363717989598335908122256215938 54
.empty
.empty)
.empty))
(.node 2722923833363717989893564878094767525764 53
(.node 2722923833363717989893564878094767509384 53
(.node 2722923833363717989819750880202299281282 56
.empty
.empty)
.empty)
(.node 2722923833363717989893564878094901710722 53
.empty
.empty))))
(.node 2722923833368661287495722753333445267330 56
(.node 2722923833363717990336178649472739856264 53
(.node 2722923833363717990262364651580137426824 55
(.node 2722923833363717990040949679500228562818 55
(.node 2722923833363717990040949679500094377860 55
.empty
.empty)
.empty)
(.node 2722923833363717990262364651580271628162 55
(.node 2722923833363717990262364651580137443204 55
.empty
.empty)
.empty))
(.node 2722923833368661287495722753333311065992 56
(.node 2722923833363717990336178649472874057602 53
(.node 2722923833363717990336178649472739872644 53
.empty
.empty)
.empty)
(.node 2722923833368661287495722753333311082372 56
.empty
.empty)))
(.node 2722923833388463494413763142333895315332 57
(.node 2722923833378564807810149910720714116994 56
(.node 2722923833378564807810149910720579932036 56
(.node 2722923833378564807810149910720579915656 56
.empty
.empty)
.empty)
(.node 2722923833388463494413763142333895298952 57
.empty
.empty))
(.node 2722923833388465912265546486780320583556 58
(.node 2722923833388465912265546486780320567176 58
(.node 2722923833388463494413763142334029500290 57
.empty
.empty)
.empty)
(.node 2722923833388465912265546486780454768514 58
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart54 : PairHints :=
(.node 2722923833388473769028238780120308420484 55
(.node 2722923833388470745754963454872740466564 55
(.node 2722923833388468328788858013145131126658 54
(.node 2722923833388468328124613096904867729288 55
(.node 2722923833388467724325894162634881126280 56
(.node 2722923833388467119862948326523409010562 55
(.node 2722923833388467119862948326523274825604 55
.empty
.empty)
.empty)
(.node 2722923833388467724325894162635015327618 56
(.node 2722923833388467724325894162634881142660 56
.empty
.empty)
.empty))
(.node 2722923833388468328788858013144996925320 54
(.node 2722923833388468328124613096905001930626 55
(.node 2722923833388468328124613096904867745668 55
.empty
.empty)
.empty)
(.node 2722923833388468328788858013144996941700 54
.empty
.empty)))
(.node 2722923833388469537493046482912148983682 57
(.node 2722923833388468330117347845625389518722 54
(.node 2722923833388468330117347845625255333764 54
(.node 2722923833388468330117347845625255317384 54
.empty
.empty)
.empty)
(.node 2722923833388469537493046482912014798724 57
(.node 2722923833388469537493046482912014782344 57
.empty
.empty)
.empty))
(.node 2722923833388470141808382337637059923842 57
(.node 2722923833388470141808382337636925738884 57
(.node 2722923833388470141808382337636925722504 57
.empty
.empty)
.empty)
(.node 2722923833388470745754963454872740450184 55
.empty
.empty))))
(.node 2722923833388470746418956169533736898440 54
(.node 2722923833388470746050192424845385961348 53
(.node 2722923833388470745902573436259435843460 56
(.node 2722923833388470745902573436259435827080 56
(.node 2722923833388470745754963454872874651522 55
.empty
.empty)
.empty)
(.node 2722923833388470746050192424845385944968 53
(.node 2722923833388470745902573436259570028418 56
.empty
.empty)
.empty))
(.node 2722923833388470746271346188147041537924 54
(.node 2722923833388470746271346188147041521544 54
(.node 2722923833388470746050192424845520146306 53
.empty
.empty)
.empty)
(.node 2722923833388470746271346188147175722882 54
.empty
.empty)))
(.node 2722923833388470746566575158119821217666 53
(.node 2722923833388470746566575158119687016328 53
(.node 2722923833388470746418956169533871099778 54
(.node 2722923833388470746418956169533736914820 54
.empty
.empty)
.empty)
(.node 2722923833388470746566575158119687032708 53
.empty
.empty))
(.node 2722923833388471351766895361220798844802 55
(.node 2722923833388471351766895361220664659844 55
(.node 2722923833388471351766895361220664643464 55
.empty
.empty)
.empty)
(.node 2722923833388473769028238780120308404104 55
.empty
.empty)))))
(.node 2722923833393412837162410621510366333056 7
(.node 2722923833388476186880040138965243154312 54
(.node 2722923833388476185626256017103806566276 58
(.node 2722923833388476185035816091557025058692 57
(.node 2722923833388476185035816091557025042312 57
(.node 2722923833388473769028238780120442605442 55
.empty
.empty)
.empty)
(.node 2722923833388476185626256017103806549896 58
(.node 2722923833388476185035816091557159243650 57
.empty
.empty)
.empty))
(.node 2722923833388476186216704949849842814852 53
(.node 2722923833388476186216704949849842798472 53
(.node 2722923833388476185626256017103940751234 58
.empty
.empty)
.empty)
(.node 2722923833388476186216704949849976999810 53
.empty
.empty)))
(.node 2722923833388476188060928997258060910472 53
(.node 2722923833388476187470480064512024661896 54
(.node 2722923833388476186880040138965377355650 54
(.node 2722923833388476186880040138965243170692 54
.empty
.empty)
.empty)
(.node 2722923833388476187470480064512158863234 54
(.node 2722923833388476187470480064512024678276 54
.empty
.empty)
.empty))
(.node 2722923833393412837162410621482985983696 31
(.node 2722923833388476188060928997258195111810 53
(.node 2722923833388476188060928997258060926852 53
.empty
.empty)
.empty)
(.node 2722923833393412837162410621510359715536 19
.empty
.empty))))
(.node 2723255896993542719108934004512621367172 66
(.node 2723255896944037206869501916103375851394 67
(.node 2723255896939085446269638537234750115714 79
(.node 2723255896939085446269638537234615930756 79
(.node 2723255896939085446269638537234615914376 79
.empty
.empty)
.empty)
(.node 2723255896944037206869501916103241666436 67
(.node 2723255896944037206869501916103241650056 67
.empty
.empty)
.empty))
(.node 2723255896993541509814179508409389813634 79
(.node 2723255896993541509814179508409255628676 79
(.node 2723255896993541509814179508409255612296 79
.empty
.empty)
.empty)
(.node 2723255896993542719108934004512621350792 66
.empty
.empty)))
(.node 2723255896993554201100315244285929213832 66
(.node 2723255896993552991805560748182563491716 67
(.node 2723255896993552991805560748182563475336 67
(.node 2723255896993542719108934004512755552130 66
.empty
.empty)
.empty)
(.node 2723255896993552991805560748182697676674 67
.empty
.empty))
(.node 2723255937513805755445327387711256416136 79
(.node 2723255896993554201100315244286063415170 66
(.node 2723255896993554201100315244285929230212 66
.empty
.empty)
.empty)
(.node 2723255937513805755445327387711256432516 79
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart55 : PairHints :=
(.node 2723255978088519417226802366851329838984 55
(.node 2723255978073675621476543899862436433800 56
(.node 2723255937548466261533275134978229309316 67
(.node 2723255937548459614064580733004343152514 79
(.node 2723255937518757516045190766580016353154 67
(.node 2723255937518757516045190766579882168196 67
(.node 2723255937518757516045190766579882151816 67
.empty
.empty)
.empty)
(.node 2723255937548459614064580733004208967556 79
(.node 2723255937548459614064580733004208951176 79
.empty
.empty)
.empty))
(.node 2723255937548460823359335229107708891010 66
(.node 2723255937548460823359335229107574706052 66
(.node 2723255937548460823359335229107574689672 66
.empty
.empty)
.empty)
(.node 2723255937548466261533275134978229292936 67
.empty
.empty)))
(.node 2723255978068714793785747689061475716996 56
(.node 2723255937548467470828029631081595047812 66
(.node 2723255937548467470828029631081595031432 66
(.node 2723255937548466261533275134978363494274 67
.empty
.empty)
.empty)
(.node 2723255978068714793785747689061475700616 56
(.node 2723255937548467470828029631081729232770 66
.empty
.empty)
.empty))
(.node 2723255978068721441254442091035496058756 56
(.node 2723255978068721441254442091035496042376 56
(.node 2723255978068714793785747689061609901954 56
.empty
.empty)
.empty)
(.node 2723255978068721441254442091035630243714 56
.empty
.empty))))
(.node 2723255978083576723348747787256632708994 56
(.node 2723255978078627379420364362493038448520 56
(.node 2723255978078618314690326541619374346120 56
(.node 2723255978073675621476543899862570635138 56
(.node 2723255978073675621476543899862436450180 56
.empty
.empty)
.empty)
(.node 2723255978078618314690326541619508547458 56
(.node 2723255978078618314690326541619374362500 56
.empty
.empty)
.empty))
(.node 2723255978083576723348747787256498507656 56
(.node 2723255978078627379420364362493172649858 56
(.node 2723255978078627379420364362493038464900 56
.empty
.empty)
.empty)
(.node 2723255978083576723348747787256498524036 56
.empty
.empty)))
(.node 2723255978088516998784867327234274791300 55
(.node 2723255978088516998637248338648458858370 56
(.node 2723255978088516998637248338648324673412 56
(.node 2723255978088516998637248338648324657032 56
.empty
.empty)
.empty)
(.node 2723255978088516998784867327234274774920 55
.empty
.empty))
(.node 2723255978088519417079183378265379737476 56
(.node 2723255978088519417079183378265379721096 56
(.node 2723255978088516998784867327234408976258 55
.empty
.empty)
.empty)
(.node 2723255978088519417079183378265513922434 56
.empty
.empty)))))
(.node 2723255978088527876313293723696721579912 56
(.node 2723255978088521835004789727803796361090 55
(.node 2723255978088521834488452030525634793352 54
(.node 2723255978088521834414638032633032363912 55
(.node 2723255978088519417226802366851464040322 55
(.node 2723255978088519417226802366851329855364 55
.empty
.empty)
.empty)
(.node 2723255978088521834414638032633166565250 55
(.node 2723255978088521834414638032633032380292 55
.empty
.empty)
.empty))
(.node 2723255978088521835004789727803662159752 55
(.node 2723255978088521834488452030525768994690 54
(.node 2723255978088521834488452030525634809732 54
.empty
.empty)
.empty)
(.node 2723255978088521835004789727803662176132 55
.empty
.empty)))
(.node 2723255978088525460453254336052662407044 68
(.node 2723255978088521835078603725696398790530 54
(.node 2723255978088521835078603725696264605572 54
(.node 2723255978088521835078603725696264589192 54
.empty
.empty)
.empty)
(.node 2723255978088525460453254336052662390664 68
.empty
.empty))
(.node 2723255978088526065137525072251764379524 67
(.node 2723255978088526065137525072251764363144 67
(.node 2723255978088525460453254336052796592002 68
.empty
.empty)
.empty)
(.node 2723255978088526065137525072251898564482 67
.empty
.empty))))
(.node 2723255978088528481957146432499789336450 53
(.node 2723255978088528481883332434607052705672 55
(.node 2723255978088528480776257574206837378952 55
(.node 2723255978088527876313293723696855781250 56
(.node 2723255978088527876313293723696721596292 56
.empty
.empty)
.empty)
(.node 2723255978088528480776257574206971580290 55
(.node 2723255978088528480776257574206837395332 55
.empty
.empty)
.empty))
(.node 2723255978088528481957146432499655135112 53
(.node 2723255978088528481883332434607186907010 55
(.node 2723255978088528481883332434607052722052 55
.empty
.empty)
.empty)
(.node 2723255978088528481957146432499655151492 53
.empty
.empty)))
(.node 2723255978088528484096401291496914456452 57
(.node 2723255978088528482989326431096833314690 54
(.node 2723255978088528482989326431096699129732 54
(.node 2723255978088528482989326431096699113352 54
.empty
.empty)
.empty)
(.node 2723255978088528484096401291496914440072 57
.empty
.empty))
(.node 2723255978088528484170215289389516885892 53
(.node 2723255978088528484170215289389516869512 53
(.node 2723255978088528484096401291497048641410 57
.empty
.empty)
.empty)
(.node 2723255978088528484170215289389651070850 53
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart56 : PairHints :=
(.node 2723255978113280030662892249784191061892 56
(.node 2723255978103377114147220055463927779204 68
(.node 2723255978088530899808641546570062892930 53
(.node 2723255978088530899734827548677326262152 55
(.node 2723255978088530899218192613823892443016 55
(.node 2723255978088530294755228763313910845314 56
(.node 2723255978088530294755228763313776660356 56
.empty
.empty)
.empty)
(.node 2723255978088530899218192613824026644354 55
(.node 2723255978088530899218192613823892459396 55
.empty
.empty)
.empty))
(.node 2723255978088530899808641546569928691592 53
(.node 2723255978088530899734827548677460463490 55
(.node 2723255978088530899734827548677326278532 55
.empty
.empty)
.empty)
(.node 2723255978088530899808641546569928707972 53
.empty
.empty)))
(.node 2723255978088530901357744710396692402050 57
(.node 2723255978088530900841109775543258582914 54
(.node 2723255978088530900841109775543124397956 54
(.node 2723255978088530900841109775543124381576 54
.empty
.empty)
.empty)
(.node 2723255978088530901357744710396558217092 57
(.node 2723255978088530901357744710396558200712 57
.empty
.empty)
.empty))
(.node 2723255978088530901431558708289294831490 53
(.node 2723255978088530901431558708289160646532 53
(.node 2723255978088530901431558708289160630152 53
.empty
.empty)
.empty)
(.node 2723255978103377114147220055463927762824 68
.empty
.empty))))
(.node 2723255978108337942577038950717877407624 58
(.node 2723255978103380740039235183813393420164 80
(.node 2723255978103377718831490791663029751684 66
(.node 2723255978103377718831490791663029735304 66
(.node 2723255978103377114147220055464061964162 68
.empty
.empty)
.empty)
(.node 2723255978103380740039235183813393403784 80
(.node 2723255978103377718831490791663163936642 66
.empty
.empty)
.empty))
(.node 2723255978103381344723505920012495392644 66
(.node 2723255978103381344723505920012495376264 66
(.node 2723255978103380740039235183813527605122 80
.empty
.empty)
.empty)
(.node 2723255978103381344723505920012629577602 66
.empty
.empty)))
(.node 2723255978113276402336339249269426360194 56
(.node 2723255978113276402336339249269292158856 56
(.node 2723255978108337942577038950718011608962 58
(.node 2723255978108337942577038950717877424004 58
.empty
.empty)
.empty)
(.node 2723255978113276402336339249269292175236 56
.empty
.empty))
(.node 2723255978113277007979516418128254340994 55
(.node 2723255978113277007979516418128120156036 55
(.node 2723255978113277007979516418128120139656 55
.empty
.empty)
.empty)
(.node 2723255978113280030662892249784191045512 56
.empty
.empty)))))
(.node 2723255978113281240326842836140269506434 53
(.node 2723255978113281238187542941146602295176 53
(.node 2723255978113281237006654082853784555396 54
(.node 2723255978113280632543690232343668756356 56
(.node 2723255978113280632543690232343668739976 56
(.node 2723255978113280030662892249784325246850 56
.empty
.empty)
.empty)
(.node 2723255978113281237006654082853784539016 54
(.node 2723255978113280632543690232343802941314 56
.empty
.empty)
.empty))
(.node 2723255978113281238039923952560652193668 54
(.node 2723255978113281238039923952560652177288 54
(.node 2723255978113281237006654082853918740354 54
.empty
.empty)
.empty)
(.node 2723255978113281238039923952560786378626 54
.empty
.empty)))
(.node 2723255978113281240179223847554185187208 57
(.node 2723255978113281239145953977847317548936 55
(.node 2723255978113281238187542941146736496514 53
(.node 2723255978113281238187542941146602311556 53
.empty
.empty)
.empty)
(.node 2723255978113281239145953977847451750274 55
(.node 2723255978113281239145953977847317565316 55
.empty
.empty)
.empty))
(.node 2723255978113281240326842836140135305096 53
(.node 2723255978113281240179223847554319388546 57
(.node 2723255978113281240179223847554185203588 57
.empty
.empty)
.empty)
(.node 2723255978113281240326842836140135321476 53
.empty
.empty))))
(.node 2723255978113286678131586651758211403652 56
(.node 2723255978113285468394218384277007503234 55
(.node 2723255978113284865037969106196917391234 55
(.node 2723255978113284865037969106196783206276 55
(.node 2723255978113284865037969106196783189896 55
.empty
.empty)
.empty)
(.node 2723255978113285468394218384276873318276 55
(.node 2723255978113285468394218384276873301896 55
.empty
.empty)
.empty))
(.node 2723255978113286677320128070898729619330 54
(.node 2723255978113286677320128070898595434372 54
(.node 2723255978113286677320128070898595417992 54
.empty
.empty)
.empty)
(.node 2723255978113286678131586651758211387272 56
.empty
.empty)))
(.node 2723255978113286679681896780284976189320 53
(.node 2723255978113286679386667810312330710916 54
(.node 2723255978113286679386667810312330694536 54
(.node 2723255978113286678131586651758345588610 56
.empty
.empty)
.empty)
(.node 2723255978113286679386667810312464895874 54
.empty
.empty))
(.node 2723255978113286680198126391171946663816 57
(.node 2723255978113286679681896780285110390658 53
(.node 2723255978113286679681896780284976205700 53
.empty
.empty)
.empty)
(.node 2723255978113286680198126391171946680196 57
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart57 : PairHints :=
(.node 2723255978123184759460381135234586398600 55
(.node 2723255978123181133715975988271816134536 56
(.node 2723255978113289700741553809488143224708 54
(.node 2723255978113288493144133955346813685634 57
(.node 2723255978113286680493355361144726359938 53
(.node 2723255978113286680493355361144592174980 53
(.node 2723255978113286680493355361144592158600 53
.empty
.empty)
.empty)
(.node 2723255978113288493144133955346679500676 57
(.node 2723255978113288493144133955346679484296 57
.empty
.empty)
.empty))
(.node 2723255978113289096278589958978161610626 57
(.node 2723255978113289096278589958978027425668 57
(.node 2723255978113289096278589958978027409288 57
.empty
.empty)
.empty)
(.node 2723255978113289700741553809488143208328 54
.empty
.empty)))
(.node 2723255978113289702734288558208530812804 55
(.node 2723255978113289702070043641968401616772 54
(.node 2723255978113289702070043641968401600392 54
(.node 2723255978113289700741553809488277409666 54
.empty
.empty)
.empty)
(.node 2723255978113289702734288558208530796424 55
(.node 2723255978113289702070043641968535801730 54
.empty
.empty)
.empty))
(.node 2723255978118239044449242838111939497860 57
(.node 2723255978118239044449242838111939481480 57
(.node 2723255978113289702734288558208664997762 55
.empty
.empty)
.empty)
(.node 2723255978118239044449242838112073682818 57
.empty
.empty))))
(.node 2723255978123184153448269084901701586818 56
(.node 2723255978123182946735590384756292341640 55
(.node 2723255978123182340502261520726834565000 56
(.node 2723255978123181133715975988271950335874 56
(.node 2723255978123181133715975988271816150916 56
.empty
.empty)
.empty)
(.node 2723255978123182340502261520726968766338 56
(.node 2723255978123182340502261520726834581380 56
.empty
.empty)
.empty))
(.node 2723255978123184153448269084901567385480 56
(.node 2723255978123182946735590384756426542978 55
(.node 2723255978123182946735590384756292358020 55
.empty
.empty)
.empty)
(.node 2723255978123184153448269084901567401860 56
.empty
.empty)))
(.node 2723255978123184758354062879571769331588 54
(.node 2723255978123184757911232935411817385858 54
(.node 2723255978123184757911232935411683200900 54
(.node 2723255978123184757911232935411683184520 54
.empty
.empty)
.empty)
(.node 2723255978123184758354062879571769315208 54
.empty
.empty))
(.node 2723255978123184758501681868157719449476 53
(.node 2723255978123184758501681868157719433096 53
(.node 2723255978123184758354062879571903516546 54
.empty
.empty)
.empty)
(.node 2723255978123184758501681868157853634434 53
.empty
.empty)))))
(.node 2723255978123190804606492445602592886660 55
(.node 2723255978123188385352396263584186240898 55
(.node 2723255978123184760050830067980622647176 53
(.node 2723255978123184759903211079394672529288 57
(.node 2723255978123184759460381135234720599938 55
(.node 2723255978123184759460381135234586414980 55
.empty
.empty)
.empty)
(.node 2723255978123184759903211079394806730626 57
(.node 2723255978123184759903211079394672545668 57
.empty
.empty)
.empty))
(.node 2723255978123188385352396263584052039560 55
(.node 2723255978123184760050830067980756848514 53
(.node 2723255978123184760050830067980622663556 53
.empty
.empty)
.empty)
(.node 2723255978123188385352396263584052055940 55
.empty
.empty)))
(.node 2723255978123190198741233771919005192066 57
(.node 2723255978123189596197217693834438774658 58
(.node 2723255978123189596197217693834304589700 58
(.node 2723255978123189596197217693834304573320 58
.empty
.empty)
.empty)
(.node 2723255978123190198741233771918871007108 57
(.node 2723255978123190198741233771918870990728 57
.empty
.empty)
.empty))
(.node 2723255978123190803204197622429120991106 54
(.node 2723255978123190803204197622428986806148 54
(.node 2723255978123190803204197622428986789768 54
.empty
.empty)
.empty)
(.node 2723255978123190804606492445602592870280 55
.empty
.empty))))
(.node 2723255978123192616076202037526767619976 54
(.node 2723255978123191407150292350905045520260 55
(.node 2723255978123190805123127380456026705796 54
(.node 2723255978123190805123127380456026689416 54
(.node 2723255978123190804606492445602727071618 55
.empty
.empty)
.empty)
(.node 2723255978123191407150292350905045503880 55
(.node 2723255978123190805123127380456160890754 54
.empty
.empty)
.empty))
(.node 2723255978123192615707357228045124013956 56
(.node 2723255978123192615707357228045123997576 56
(.node 2723255978123191407150292350905179705218 55
.empty
.empty)
.empty)
(.node 2723255978123192615707357228045258198914 56
.empty
.empty)))
(.node 2723255978123192617773896967458993475458 58
(.node 2723255978123192617773896967458859274120 58
(.node 2723255978123192616076202037526901821314 54
(.node 2723255978123192616076202037526767636356 54
.empty
.empty)
.empty)
(.node 2723255978123192617773896967458859290500 58
.empty
.empty))
(.node 2723255978123192618069125937431638970242 53
(.node 2723255978123192618069125937431504785284 53
(.node 2723255978123192618069125937431504768904 53
.empty
.empty)
.empty)
(.node 2723255978123192618142741776940502896520 54
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart58 : PairHints :=
(.node 2723256059213213927332293240853070614402 66
(.node 2723256018668198134396568467533297356674 67
(.node 2723256018658295822565383182194115628936 79
(.node 2723256018658292800988703908569560944516 67
(.node 2723255978123192618437970746913148407684 53
(.node 2723255978123192618437970746913148391304 53
(.node 2723255978123192618142741776940637097858 54
.empty
.empty)
.empty)
(.node 2723256018658292800988703908569560928136 67
(.node 2723255978123192618437970746913282592642 53
.empty
.empty)
.empty))
(.node 2723256018658294010283458404672926683012 66
(.node 2723256018658294010283458404672926666632 66
(.node 2723256018658292800988703908569695129474 67
.empty
.empty)
.empty)
(.node 2723256018658294010283458404673060867970 66
.empty
.empty)))
(.node 2723256018663246373796705088664537419656 79
(.node 2723256018658297031860137678297481367432 66
(.node 2723256018658295822565383182194249830274 79
(.node 2723256018658295822565383182194115645316 79
.empty
.empty)
.empty)
(.node 2723256018658297031860137678297615568770 66
(.node 2723256018658297031860137678297481383812 66
.empty
.empty)
.empty))
(.node 2723256018668198134396568467533163155336 67
(.node 2723256018663246373796705088664671620994 79
(.node 2723256018663246373796705088664537436036 79
.empty
.empty)
.empty)
(.node 2723256018668198134396568467533163171716 67
.empty
.empty))))
(.node 2723256059213207279494663957404725055364 80
(.node 2723256059198358042914827992273750855554 56
(.node 2723256059198355021338148718649196154754 56
(.node 2723256059198355021338148718649061969796 56
(.node 2723256059198355021338148718649061953416 56
.empty
.empty)
.empty)
(.node 2723256059198358042914827992273616670596 56
(.node 2723256059198358042914827992273616654216 56
.empty
.empty)
.empty))
(.node 2723256059203314036083513826027727490946 56
(.node 2723256059203314036083513826027593305988 56
(.node 2723256059203314036083513826027593289608 56
.empty
.empty)
.empty)
(.node 2723256059213207279494663957404725038984 80
.empty
.empty)))
(.node 2723256059213213322648022504653834440584 68
(.node 2723256059213207884178934693603827027844 66
(.node 2723256059213207884178934693603827011464 66
(.node 2723256059213207279494663957404859240322 80
.empty
.empty)
.empty)
(.node 2723256059213207884178934693603961212802 66
.empty
.empty))
(.node 2723256059213213927332293240852936413064 66
(.node 2723256059213213322648022504653968641922 68
(.node 2723256059213213322648022504653834456964 68
.empty
.empty)
.empty)
(.node 2723256059213213927332293240852936429444 66
.empty
.empty)))))
(.node 2723256059223113216776142312441485217672 53
(.node 2723256059223111404493397879788114841476 55
(.node 2723256059223107777494758251001305108354 56
(.node 2723256059218169316555154562108630765442 58
(.node 2723256059218169316555154562108496580484 58
(.node 2723256059218169316555154562108496564104 58
.empty
.empty)
.empty)
(.node 2723256059223107777494758251001170923396 56
(.node 2723256059223107777494758251001170907016 56
.empty
.empty)
.empty))
(.node 2723256059223108380777328639177613905794 55
(.node 2723256059223108380777328639177479720836 55
(.node 2723256059223108380777328639177479704456 55
.empty
.empty)
.empty)
(.node 2723256059223111404493397879788114825096 55
.empty
.empty)))
(.node 2723256059223113215595253454148667477892 54
(.node 2723256059223112006669343767526945361796 55
(.node 2723256059223112006669343767526945345416 55
(.node 2723256059223111404493397879788249026434 55
.empty
.empty)
.empty)
(.node 2723256059223113215595253454148667461512 54
(.node 2723256059223112006669343767527079546754 55
.empty
.empty)
.empty))
(.node 2723256059223113216480913342468839739268 54
(.node 2723256059223113216480913342468839722888 54
(.node 2723256059223113215595253454148801662850 54
.empty
.empty)
.empty)
(.node 2723256059223113216480913342468973924226 54
.empty
.empty))))
(.node 2723256059223113218767904283642494979970 53
(.node 2723256059223113218472675313669715283848 57
(.node 2723256059223113217587015425349543022472 56
(.node 2723256059223113216776142312441619419010 53
(.node 2723256059223113216776142312441485234052 53
.empty
.empty)
.empty)
(.node 2723256059223113217587015425349677223810 56
(.node 2723256059223113217587015425349543038852 56
.empty
.empty)
.empty))
(.node 2723256059223113218767904283642360778632 53
(.node 2723256059223113218472675313669849485186 57
(.node 2723256059223113218472675313669715300228 57
.empty
.empty)
.empty)
(.node 2723256059223113218767904283642360795012 53
.empty
.empty)))
(.node 2723256059223116842224796071874835025796 56
(.node 2723256059223116239163694698974231924610 56
(.node 2723256059223116239163694698974097739652 56
(.node 2723256059223116239163694698974097723272 56
.empty
.empty)
.empty)
(.node 2723256059223116842224796071874835009416 56
.empty
.empty))
(.node 2723256059223117446687759922384950824836 54
(.node 2723256059223117446687759922384950808456 54
(.node 2723256059223116842224796071874969210754 56
.empty
.empty)
.empty)
(.node 2723256059223117446687759922385085009794 54
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart59 : PairHints :=
(.node 2723256059237962452839235256328102907780 55
(.node 2723256059223121074867279402265457758084 54
(.node 2723256059223117449860906147837789081474 57
(.node 2723256059223117449049528631771331579784 53
(.node 2723256059223117448901909643185381461896 54
(.node 2723256059223117447646756427037358428034 55
(.node 2723256059223117447646756427037224243076 55
.empty
.empty)
.empty)
(.node 2723256059223117448901909643185515663234 54
(.node 2723256059223117448901909643185381478276 54
.empty
.empty)
.empty))
(.node 2723256059223117449860906147837654880136 57
(.node 2723256059223117449049528631771465781122 53
(.node 2723256059223117449049528631771331596164 53
.empty
.empty)
.empty)
(.node 2723256059223117449860906147837654896516 57
.empty
.empty)))
(.node 2723256059223119865941369715643869826946 57
(.node 2723256059223117450008525136423739199362 53
(.node 2723256059223117450008525136423605014404 53
(.node 2723256059223117450008525136423604998024 53
.empty
.empty)
.empty)
(.node 2723256059223119865941369715643735641988 57
(.node 2723256059223119865941369715643735625608 57
.empty
.empty)
.empty))
(.node 2723256059223120471437585421462343782274 57
(.node 2723256059223120471437585421462209597316 57
(.node 2723256059223120471437585421462209580936 57
.empty
.empty)
.empty)
(.node 2723256059223121074867279402265457741704 54
.empty
.empty))))
(.node 2723256059228072835835915533021689171848 56
(.node 2723256059223121076712404169599149969284 55
(.node 2723256059223121075900549271972325396356 54
(.node 2723256059223121075900549271972325379976 54
(.node 2723256059223121074867279402265591943042 54
.empty
.empty)
.empty)
(.node 2723256059223121076712404169599149952904 55
(.node 2723256059223121075900549271972459581314 54
.empty
.empty)
.empty))
(.node 2723256059228068605628564549947312607108 56
(.node 2723256059228068605628564549947312590728 56
(.node 2723256059223121076712404169599284154242 55
.empty
.empty)
.empty)
(.node 2723256059228068605628564549947446792066 56
.empty
.empty)))
(.node 2723256059233017341700125488209913712514 56
(.node 2723256059233017341700125488209779511176 56
(.node 2723256059228072835835915533021823373186 56
(.node 2723256059228072835835915533021689188228 56
.empty
.empty)
.empty)
(.node 2723256059233017341700125488209779527556 56
.empty
.empty))
(.node 2723256059237962452691616267742286974850 56
(.node 2723256059237962452691616267742152789892 56
(.node 2723256059237962452691616267742152773512 56
.empty
.empty)
.empty)
(.node 2723256059237962452839235256328102891400 55
.empty
.empty)))))
(.node 2723256059237969102669707374887892946818 53
(.node 2723256059237969100307938665501377974152 55
(.node 2723256059237966683488902773205045383044 67
(.node 2723256059237966078804632037005943410564 68
(.node 2723256059237966078804632037005943394184 68
(.node 2723256059237962452839235256328237092738 55
.empty
.empty)
.empty)
(.node 2723256059237966683488902773205045366664 67
(.node 2723256059237966078804632037006077595522 68
.empty
.empty)
.empty))
(.node 2723256059237968495844974814991262191492 56
(.node 2723256059237968495844974814991262175112 56
(.node 2723256059237966683488902773205179568002 67
.empty
.empty)
.empty)
(.node 2723256059237968495844974814991396376450 56
.empty
.empty)))
(.node 2723256059237969102595893376995156316040 55
(.node 2723256059237969101340704132049980116872 54
(.node 2723256059237969100307938665501512175490 55
(.node 2723256059237969100307938665501377990532 55
.empty
.empty)
.empty)
(.node 2723256059237969101340704132050114318210 54
(.node 2723256059237969101340704132049980133252 54
.empty
.empty)
.empty))
(.node 2723256059237969102669707374887758745480 53
(.node 2723256059237969102595893376995290517378 55
(.node 2723256059237969102595893376995156332420 55
.empty
.empty)
.empty)
(.node 2723256059237969102669707374887758761860 53
.empty
.empty))))
(.node 2723256059237969708165040375179268099972 55
(.node 2723256059237969103702472841436495089538 53
(.node 2723256059237969103628658843543892660098 57
(.node 2723256059237969103628658843543758475140 57
(.node 2723256059237969103628658843543758458760 57
.empty
.empty)
.empty)
(.node 2723256059237969103702472841436360904580 53
(.node 2723256059237969103702472841436360888200 53
.empty
.empty)
.empty))
(.node 2723256059237969708017421386593452167042 56
(.node 2723256059237969708017421386593317982084 56
(.node 2723256059237969708017421386593317965704 56
.empty
.empty)
.empty)
(.node 2723256059237969708165040375179268083592 55
.empty
.empty)))
(.node 2723256059237972124246386648512313446280 54
(.node 2723256059237972124172572650619711033220 55
(.node 2723256059237972124172572650619711016840 55
(.node 2723256059237969708165040375179402284930 55
.empty
.empty)
.empty)
(.node 2723256059237972124172572650619845218178 55
.empty
.empty))
(.node 2723256059237972125943027736131600404360 55
(.node 2723256059237972124246386648512447647618 54
(.node 2723256059237972124246386648512313462660 54
.empty
.empty)
.empty)
(.node 2723256059237972125943027736131600420740 55
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart60 : PairHints :=
(.node 2723256059252824383288480710794856124296 54
(.node 2723256059237976356224192717098579414920 53
(.node 2723256059237976355412689100242689757060 57
(.node 2723256059237975751170779933842561568642 56
(.node 2723256059237972126016841734024337035138 54
(.node 2723256059237972126016841734024202850180 54
(.node 2723256059237972126016841734024202833800 54
.empty
.empty)
.empty)
(.node 2723256059237975751170779933842427383684 56
(.node 2723256059237975751170779933842427367304 56
.empty
.empty)
.empty))
(.node 2723256059237976354896054165389390122882 54
(.node 2723256059237976354896054165389255937924 54
(.node 2723256059237976354896054165389255921544 54
.empty
.empty)
.empty)
(.node 2723256059237976355412689100242689740680 57
.empty
.empty)))
(.node 2723256059237976355633743784352543182724 55
(.node 2723256059237976355486503098135292186500 53
(.node 2723256059237976355486503098135292170120 53
(.node 2723256059237976355412689100242823942018 57
.empty
.empty)
.empty)
(.node 2723256059237976355633743784352543166344 55
(.node 2723256059237976355486503098135426371458 53
.empty
.empty)
.empty))
(.node 2723256059237976356150378719205977001860 55
(.node 2723256059237976356150378719205976985480 55
(.node 2723256059237976355633743784352677367682 55
.empty
.empty)
.empty)
(.node 2723256059237976356150378719206111186818 55
.empty
.empty))))
(.node 2723256059252821965436679351950055575426 55
(.node 2723256059252819548322945914436972990344 56
(.node 2723256059247872622171766224290682785672 57
(.node 2723256059237976356224192717098713616258 53
(.node 2723256059237976356224192717098579431300 53
.empty
.empty)
.empty)
(.node 2723256059247872622171766224290816987010 57
(.node 2723256059247872622171766224290682802052 57
.empty
.empty)
.empty))
(.node 2723256059252821965436679351949921374088 55
(.node 2723256059252819548322945914437107191682 56
(.node 2723256059252819548322945914436973006724 56
.empty
.empty)
.empty)
(.node 2723256059252821965436679351949921390468 55
.empty
.empty)))
(.node 2723256059252823778825516860284740341636 57
(.node 2723256059252823175100620931106745094018 58
(.node 2723256059252823175100620931106610909060 58
(.node 2723256059252823175100620931106610892680 58
.empty
.empty)
.empty)
(.node 2723256059252823778825516860284740325256 57
.empty
.empty))
(.node 2723256059252824382329015831781336190852 55
(.node 2723256059252824382329015831781336174472 55
(.node 2723256059252823778825516860284874526594 57
.empty
.empty)
.empty)
(.node 2723256059252824382329015831781470375810 55
.empty
.empty)))))
(.node 2723256059252828009180486831945067040644 53
(.node 2723256059252826197045550539062130511746 55
(.node 2723256059252825591992525065373798125448 56
(.node 2723256059252824384026530617728333008776 54
(.node 2723256059252824383288480710794990325634 54
(.node 2723256059252824383288480710794856140676 54
.empty
.empty)
.empty)
(.node 2723256059252824384026530617728467210114 54
(.node 2723256059252824384026530617728333025156 54
.empty
.empty)
.empty))
(.node 2723256059252826197045550539061996310408 55
(.node 2723256059252825591992525065373932326786 56
(.node 2723256059252825591992525065373798141828 56
.empty
.empty)
.empty)
(.node 2723256059252826197045550539061996326788 55
.empty
.empty)))
(.node 2723256059252828008590037899199164977026 55
(.node 2723256059252827404938532629548665147266 56
(.node 2723256059252827404938532629548530962308 56
(.node 2723256059252827404938532629548530945928 56
.empty
.empty)
.empty)
(.node 2723256059252828008590037899199030792068 55
(.node 2723256059252828008590037899199030775688 55
.empty
.empty)
.empty))
(.node 2723256059252828009032867843359251107714 57
(.node 2723256059252828009032867843359116922756 57
(.node 2723256059252828009032867843359116906376 57
.empty
.empty)
.empty)
(.node 2723256059252828009180486831945067024264 53
.empty
.empty))))
(.node 2723256059252829822937565667411461951368 55
(.node 2723256059252828009844326424218732892036 54
(.node 2723256059252828009401496480058646761348 54
(.node 2723256059252828009401496480058646744968 54
(.node 2723256059252828009180486831945201225602 53
.empty
.empty)
.empty)
(.node 2723256059252828009844326424218732875656 54
(.node 2723256059252828009401496480058780946306 54
.empty
.empty)
.empty))
(.node 2723256059252828009991945412804683009924 53
(.node 2723256059252828009991945412804682993544 53
(.node 2723256059252828009844326424218867076994 54
.empty
.empty)
.empty)
(.node 2723256059252828009991945412804817194882 53
.empty
.empty)))
(.node 2723256059252831030314327154210415054722 56
(.node 2723256059252831030314327154210280853384 56
(.node 2723256059252829822937565667411596152706 55
(.node 2723256059252829822937565667411461967748 55
.empty
.empty)
.empty)
(.node 2723256059252831030314327154210280869764 56
.empty
.empty))
(.node 2723256059252831031199987042530587316098 58
(.node 2723256059252831031199987042530453131140 58
(.node 2723256059252831031199987042530453114760 58
.empty
.empty)
.empty)
(.node 2723256059252831031495216012503098609544 53
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart61 : PairHints :=
(.node 2723256099787930005932308716330465890178 55
(.node 2723256099768132031582694465448023953282 66
(.node 2723256099768120549222378344200390856584 80
(.node 2723256059252831032749135242353356345220 54
(.node 2723256059252831031863475354033184083844 54
(.node 2723256059252831031863475354033184067464 54
(.node 2723256059252831031495216012503232810882 53
.empty
.empty)
.empty)
(.node 2723256059252831032749135242353356328840 54
(.node 2723256059252831031863475354033318268802 54
.empty
.empty)
.empty))
(.node 2723256059252831033044364212326001840004 53
(.node 2723256059252831033044364212326001823624 53
(.node 2723256059252831032749135242353490530178 54
.empty
.empty)
.empty)
(.node 2723256059252831033044364212326136024962 53
.empty
.empty)))
(.node 2723256099768131426898423729248787779464 68
(.node 2723256099768121153906649080399492829064 66
(.node 2723256099768120549222378344200525057922 80
(.node 2723256099768120549222378344200390872964 80
.empty
.empty)
.empty)
(.node 2723256099768121153906649080399627030402 66
(.node 2723256099768121153906649080399492845444 66
.empty
.empty)
.empty))
(.node 2723256099768132031582694465447889751944 66
(.node 2723256099768131426898423729248921980802 68
(.node 2723256099768131426898423729248787795844 68
.empty
.empty)
.empty)
(.node 2723256099768132031582694465447889768324 66
.empty
.empty))))
(.node 2723256099782986105416416255197868232580 57
(.node 2723256099773083188383946996437719977858 56
(.node 2723256099773077749545924303913521516418 56
(.node 2723256099773077749545924303913387331460 56
(.node 2723256099773077749545924303913387315080 56
.empty
.empty)
.empty)
(.node 2723256099773083188383946996437585792900 56
(.node 2723256099773083188383946996437585776520 56
.empty
.empty)
.empty))
(.node 2723256099778034345259202676504367992706 56
(.node 2723256099778034345259202676504233807748 56
(.node 2723256099778034345259202676504233791368 56
.empty
.empty)
.empty)
(.node 2723256099782986105416416255197868216200 57
.empty
.empty)))
(.node 2723256099787929403239890023324652687240 56
(.node 2723256099787928194535539423971049508740 55
(.node 2723256099787928194535539423971049492360 55
(.node 2723256099782986105416416255198002417538 57
.empty
.empty)
.empty)
(.node 2723256099787928194535539423971183693698 55
.empty
.empty))
(.node 2723256099787930005932308716330331688840 55
(.node 2723256099787929403239890023324786888578 56
(.node 2723256099787929403239890023324652703620 56
.empty
.empty)
.empty)
(.node 2723256099787930005932308716330331705220 55
.empty
.empty)))))
(.node 2723256099787935446467179662056676151176 56
(.node 2723256099787932424079339045147911950212 53
(.node 2723256099787932423488890112402009886594 54
(.node 2723256099787931214562980425780287770498 55
(.node 2723256099787931214562980425780153585540 55
(.node 2723256099787931214562980425780153569160 55
.empty
.empty)
.empty)
(.node 2723256099787932423488890112401875701636 54
(.node 2723256099787932423488890112401875685256 54
.empty
.empty)
.empty))
(.node 2723256099787932423784110075175400640386 54
(.node 2723256099787932423784110075175266455428 54
(.node 2723256099787932423784110075175266439048 54
.empty
.empty)
.empty)
(.node 2723256099787932424079339045147911933832 53
.empty
.empty)))
(.node 2723256099787932425185720351205512220548 57
(.node 2723256099787932424890500388432121466756 56
(.node 2723256099787932424890500388432121450376 56
(.node 2723256099787932424079339045148046135170 53
.empty
.empty)
.empty)
(.node 2723256099787932425185720351205512204168 57
(.node 2723256099787932424890500388432255651714 56
.empty
.empty)
.empty))
(.node 2723256099787932425480949321178157715332 53
(.node 2723256099787932425480949321178157698952 53
(.node 2723256099787932425185720351205646405506 57
.empty
.empty)
.empty)
(.node 2723256099787932425480949321178291900290 53
.empty
.empty))))
(.node 2723256099787937864318981020901745102722 54
(.node 2723256099787937261479726965645144248200 58
(.node 2723256099787936655393071334279888785288 57
(.node 2723256099787935446467179662056810352514 56
(.node 2723256099787935446467179662056676167556 56
.empty
.empty)
.empty)
(.node 2723256099787936655393071334280022986626 57
(.node 2723256099787936655393071334279888801668 57
.empty
.empty)
.empty))
(.node 2723256099787937864318981020901610901384 54
(.node 2723256099787937261479726965645278449538 58
(.node 2723256099787937261479726965645144264580 58
.empty
.empty)
.empty)
(.node 2723256099787937864318981020901610917764 54
.empty
.empty)))
(.node 2723256099787937865942690816155260063620 54
(.node 2723256099787937865573665862688655806338 55
(.node 2723256099787937865573665862688521621380 55
(.node 2723256099787937865573665862688521605000 55
.empty
.empty)
.empty)
(.node 2723256099787937865942690816155260047240 54
.empty
.empty))
(.node 2723256099787938467969927844198316806020 56
(.node 2723256099787938467969927844198316789640 56
(.node 2723256099787937865942690816155394248578 54
.empty
.empty)
.empty)
(.node 2723256099787938467969927844198450990978 56
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart62 : PairHints :=
(.node 2723256099807740069318073637476645769092 55
(.node 2723256099792890230193104701553383083908 56
(.node 2723256099787939074573353518405961387906 53
(.node 2723256099787939074425734529819877068680 58
(.node 2723256099787939072432891694708432588680 54
(.node 2723256099787939072211584809019580616578 55
(.node 2723256099787939072211584809019446431620 55
.empty
.empty)
.empty)
(.node 2723256099787939072432891694708566790018 54
(.node 2723256099787939072432891694708432605060 54
.empty
.empty)
.empty))
(.node 2723256099787939074573353518405827186568 53
(.node 2723256099787939074425734529820011270018 58
(.node 2723256099787939074425734529819877085060 58
.empty
.empty)
.empty)
(.node 2723256099787939074573353518405827202948 53
.empty
.empty)))
(.node 2723256099787939074794660404094947561346 53
(.node 2723256099787939074647041415508997443458 54
(.node 2723256099787939074647041415508863258500 54
(.node 2723256099787939074647041415508863242120 54
.empty
.empty)
.empty)
(.node 2723256099787939074794660404094813376388 53
(.node 2723256099787939074794660404094813360008 53
.empty
.empty)
.empty))
(.node 2723256099792889625877768846828606328706 56
(.node 2723256099792889625877768846828472143748 56
(.node 2723256099792889625877768846828472127368 56
.empty
.empty)
.empty)
(.node 2723256099792890230193104701553383067528 56
.empty
.empty))))
(.node 2723256099807737652573347139031926329224 56
(.node 2723256099802788309160824029985992380292 57
(.node 2723256099797836549003610451292357955460 56
(.node 2723256099797836549003610451292357939080 56
(.node 2723256099792890230193104701553517268866 56
.empty
.empty)
.empty)
(.node 2723256099802788309160824029985992363912 57
(.node 2723256099797836549003610451292492140418 56
.empty
.empty)
.empty))
(.node 2723256099807735235164393738745587208068 55
(.node 2723256099807735235164393738745587191688 55
(.node 2723256099802788309160824029986126565250 57
.empty
.empty)
.empty)
(.node 2723256099807735235164393738745721393026 55
.empty
.empty)))
(.node 2723256099807738861499238811255273164674 57
(.node 2723256099807738861499238811255138963336 57
(.node 2723256099807737652573347139032060530562 56
(.node 2723256099807737652573347139031926345604 56
.empty
.empty)
.empty)
(.node 2723256099807738861499238811255138979716 57
.empty
.empty))
(.node 2723256099807739466405014591526965612418 58
(.node 2723256099807739466405014591526831427460 58
(.node 2723256099807739466405014591526831411080 58
.empty
.empty)
.empty)
(.node 2723256099807740069318073637476645752712 55
.empty
.empty)))))
(.node 2723256099807744300337261503779471626114 57
(.node 2723256099807741883444456649586676092808 55
(.node 2723256099807740070867978442036947226500 54
(.node 2723256099807740070425148497876861095812 54
(.node 2723256099807740070425148497876861079432 54
(.node 2723256099807740069318073637476779954050 55
.empty
.empty)
.empty)
(.node 2723256099807740070867978442036947210120 54
(.node 2723256099807740070425148497876995280770 54
.empty
.empty)
.empty))
(.node 2723256099807741279571734566239737515908 56
(.node 2723256099807741279571734566239737499528 56
(.node 2723256099807740070867978442037081411458 54
.empty
.empty)
.empty)
(.node 2723256099807741279571734566239871700866 56
.empty
.empty)))
(.node 2723256099807744300042041541005946670984 56
(.node 2723256099807743092075128359036497973128 55
(.node 2723256099807741883444456649586810294146 55
(.node 2723256099807741883444456649586676109188 55
.empty
.empty)
.empty)
(.node 2723256099807743092075128359036632174466 55
(.node 2723256099807743092075128359036497989508 55
.empty
.empty)
.empty))
(.node 2723256099807744300337261503779337424776 57
(.node 2723256099807744300042041541006080872322 56
(.node 2723256099807744300042041541005946687364 56
.empty
.empty)
.empty)
(.node 2723256099807744300337261503779337441156 57
.empty
.empty))))
(.node 2723256099807744301591486978404256354180 53
(.node 2723256099807744301001038045658354290562 54
(.node 2723256099807744300632490473752117120898 53
(.node 2723256099807744300632490473751982935940 53
(.node 2723256099807744300632490473751982919560 53
.empty
.empty)
.empty)
(.node 2723256099807744301001038045658220105604 54
(.node 2723256099807744301001038045658220089224 54
.empty
.empty)
.empty))
(.node 2723256099807744301296258008431745044354 54
(.node 2723256099807744301296258008431610859396 54
(.node 2723256099807744301296258008431610843016 54
.empty
.empty)
.empty)
(.node 2723256099807744301591486978404256337800 53
.empty
.empty)))
(.node 2723256099807746112840439123793984114568 55
(.node 2723256099807745509779085549314114097028 56
(.node 2723256099807745509779085549314114080648 56
(.node 2723256099807744301591486978404390539138 53
.empty
.empty)
.empty)
(.node 2723256099807745509779085549314248281986 56
.empty
.empty))
(.node 2723256099807746113873708993500851752840 58
(.node 2723256099807746112840439123794118315906 55
(.node 2723256099807746112840439123793984130948 55
.empty
.empty)
.empty)
(.node 2723256099807746113873708993500851769220 58
.empty
.empty))))))

set_option maxRecDepth 6000 in
private def pairHintsPart63 : PairHints :=
(.node 2723256099812691830877482960152084107144 53
(.node 2723256099812687598308354260492072013704 55
(.node 2723256099807746115422938258117047652228 53
(.node 2723256099807746114242049399824364081026 54
(.node 2723256099807746114021327982086936072066 53
(.node 2723256099807746114021327982086801887108 53
(.node 2723256099807746114021327982086801870728 53
.empty
.empty)
.empty)
(.node 2723256099807746114242049399824229896068 54
(.node 2723256099807746114242049399824229879688 54
.empty
.empty)
.empty))
(.node 2723256099807746115275319269531231719298 54
(.node 2723256099807746115275319269531097534340 54
(.node 2723256099807746115275319269531097517960 54
.empty
.empty)
.empty)
(.node 2723256099807746115422938258117047635848 53
.empty
.empty)))
(.node 2723256099812686992664591623681685884804 67
(.node 2723256099812686387980320887482583912324 68
(.node 2723256099812686387980320887482583895944 68
(.node 2723256099807746115422938258117181837186 53
.empty
.empty)
.empty)
(.node 2723256099812686992664591623681685868424 67
(.node 2723256099812686387980320887482718097282 68
.empty
.empty)
.empty))
(.node 2723256099812687598160735271906121912196 56
(.node 2723256099812687598160735271906121895816 56
(.node 2723256099812686992664591623681820069762 67
.empty
.empty)
.empty)
(.node 2723256099812687598160735271906256097154 56
.empty
.empty))))
(.node 2723256099812691828515714250765837537154 55
(.node 2723256099812691828368176326973045886856 54
(.node 2723256099812691224052750400255587536776 56
(.node 2723256099812687598308354260492206215042 55
(.node 2723256099812687598308354260492072030084 55
.empty
.empty)
.empty)
(.node 2723256099812691224052750400255721738114 56
(.node 2723256099812691224052750400255587553156 56
.empty
.empty)
.empty))
(.node 2723256099812691828515714250765703335816 55
(.node 2723256099812691828368176326973180088194 54
(.node 2723256099812691828368176326973045903236 54
.empty
.empty)
.empty)
(.node 2723256099812691828515714250765703352196 55
.empty
.empty)))
(.node 2723256099812691830729945036359426674564 53
(.node 2723256099812691830656131038466958430082 58
(.node 2723256099812691830656131038466824245124 58
(.node 2723256099812691830656131038466824228744 58
.empty
.empty)
.empty)
(.node 2723256099812691830729945036359426658184 53
.empty
.empty))
(.node 2723256099812691830803668962259481694084 55
(.node 2723256099812691830803668962259481677704 55
(.node 2723256099812691830729945036359560859522 53
.empty
.empty)
.empty)
(.node 2723256099812691830803668962259615879042 55
.empty
.empty)))))
(.node 2723256099812696665399584329999813463944 55
(.node 2723256099812696060936620479489831866242 56
(.node 2723256099812692435192224339726182141832 55
(.node 2723256099812692435044605351140232023944 56
(.node 2723256099812691830877482960152218308482 53
(.node 2723256099812691830877482960152084123524 53
.empty
.empty)
.empty)
(.node 2723256099812692435044605351140366225282 56
(.node 2723256099812692435044605351140232040324 56
.empty
.empty)
.empty))
(.node 2723256099812696060936620479489697664904 56
(.node 2723256099812692435192224339726316343170 55
(.node 2723256099812692435192224339726182158212 55
.empty
.empty)
.empty)
(.node 2723256099812696060936620479489697681284 56
.empty
.empty)))
(.node 2723256099812696665178817876266111766404 58
(.node 2723256099812696664071743015866030624642 54
(.node 2723256099812696664071743015865896439684 54
(.node 2723256099812696664071743015865896423304 54
.empty
.empty)
.empty)
(.node 2723256099812696665178817876266111750024 58
.empty
.empty))
(.node 2723256099812696665252631874158714195844 53
(.node 2723256099812696665252631874158714179464 53
(.node 2723256099812696665178817876266245951362 58
.empty
.empty)
.empty)
(.node 2723256099812696665252631874158848380802 53
.empty
.empty))))
(.node 2723256099812697269641691654783814340482 55
(.node 2723256099812696666580473188292631220104 53
(.node 2723256099812696666506659190400028790664 55
(.node 2723256099812696665399584329999947665282 55
(.node 2723256099812696665399584329999813480324 55
.empty
.empty)
.empty)
(.node 2723256099812696666506659190400162992002 55
(.node 2723256099812696666506659190400028807044 55
.empty
.empty)
.empty))
(.node 2723256099812697269641691654783680139144 55
(.node 2723256099812696666580473188292765421442 53
(.node 2723256099812696666580473188292631236484 53
.empty
.empty)
.empty)
(.node 2723256099812697269641691654783680155524 55
.empty
.empty)))
(.node 2723256099812697270821995045124939747204 55
(.node 2723256099812697269715505652676416769922 54
(.node 2723256099812697269715505652676282584964 54
(.node 2723256099812697269715505652676282568584 54
.empty
.empty)
.empty)
(.node 2723256099812697270821995045124939730824 55
.empty
.empty))
(.node 2723256099812697270895809043017542176644 54
(.node 2723256099812697270895809043017542160264 54
(.node 2723256099812697270821995045125073932162 55
.empty
.empty)
.empty)
(.node 2723256099812697270895809043017676361602 54
.empty
.empty))))))

private def pairHints : PairHints :=
(.node 2722591323550575620084605657775190052738 68
(.node 664898015999795678524249624262279168 16
(.node 284028012671371315857141144260484 54
(.node 243388929750929880462976167710148 7
(.node 40639114351479223030618748092416 34
(.node 64390415526579739345203232768 57
pairHintsPart0
pairHintsPart1)
(.node 162313762514909472764471776641024 44
pairHintsPart2
pairHintsPart3))
(.node 283998300297112929800881147215872 45
(.node 243463205552882512355466231676928 43
pairHintsPart4
pairHintsPart5)
(.node 284023075416110183977218912288768 93
pairHintsPart6
pairHintsPart7)))
(.node 332307068289613872410328921335136256 35
(.node 284028029595889131705894418284544 15
(.node 284028028387185582624159249206532 22
pairHintsPart8
pairHintsPart9)
(.node 284028029596479427665807106117416 22
pairHintsPart10
pairHintsPart11))
(.node 332591026975821906013590732024843716 18
(.node 332550417586540840955541338831208448 93
pairHintsPart12
pairHintsPart13)
(.node 664816896281822878738352712728710594 55
pairHintsPart14
pairHintsPart15))))
(.node 997164460035775757007664539678281602 56
(.node 996961635953039564925124872349319684 2
(.node 996961626049518585559496902336073482 68
(.node 996921071133831966003753557524742144 21
pairHintsPart16
pairHintsPart17)
(.node 996961635950621564919309490980409224 53
pairHintsPart18
pairHintsPart19))
(.node 997164400627953530938597372505640840 54
(.node 997123885315467392759380524144267138 66
pairHintsPart20
pairHintsPart21)
(.node 997164445189560827331695755060596490 54
pairHintsPart22
pairHintsPart23)))
(.node 997205019902015526958914893151489928 53
(.node 997204965444739958355972639059103624 53
(.node 997204950588858565472196203277975552 21
pairHintsPart24
pairHintsPart25)
(.node 997205014949647291949230381963186052 58
pairHintsPart26
pairHintsPart27))
(.node 2722259219336099257340242450386543181824 45
(.node 2722258935441802247493189030283419602824 80
pairHintsPart28
pairHintsPart29)
(.node 2722591242440749081736548986490816823296 22
pairHintsPart30
pairHintsPart31)))))
(.node 2722923711664300145271741417825674219274 55
(.node 2722591526344961091600951693569930301314 55
(.node 2722591445215327516903018795535313702788 53
(.node 2722591323570387496638666743134037360640 44
(.node 2722591323570382659680982463698253647364 21
pairHintsPart32
pairHintsPart33)
(.node 2722591445190549973191927279445997555462 32
pairHintsPart34
pairHintsPart35))
(.node 2722591445264839073181478326713229791112 55
(.node 2722591445245036261579059115122486693768 66
pairHintsPart36
pairHintsPart37)
(.node 2722591526320201690484666153183886970384 9
pairHintsPart38
pairHintsPart39)))
(.node 2722923671069766148220261105050305712008 56
(.node 2722591526389519682558991404904876625800 53
(.node 2722591526374664399062670108687165067140 54
pairHintsPart40
pairHintsPart41)
(.node 2722923549434735085705631777804200742788 8
pairHintsPart42
pairHintsPart43))
(.node 2722923671124243969772575474589707538306 66
(.node 2722923671099473082385435214978246791048 57
pairHintsPart44
pairHintsPart45)
(.node 2722923671134151722213283373077184417542 55
pairHintsPart46
pairHintsPart47))))
(.node 2723255978088530294755228763313776643976 56
(.node 2722923833353796942442671982480835280896 21
(.node 2722923711698972140213358288235014688288 33
(.node 2722923711698963073122011125177898241922 56
pairHintsPart48
pairHintsPart49)
(.node 2722923833319143081978203780267444801280 53
pairHintsPart50
pairHintsPart51))
(.node 2722923833388467119862948326523274809224 55
(.node 2722923833358766230105115044089484054404 57
pairHintsPart52
pairHintsPart53)
(.node 2723255937513805755445327387711390617474 79
pairHintsPart54
pairHintsPart55)))
(.node 2723256059237972125943027736131734605698 55
(.node 2723255978123192618142741776940502912900 54
(.node 2723255978113286680198126391172080865154 57
pairHintsPart56
pairHintsPart57)
(.node 2723256059223117447646756427037224226696 55
pairHintsPart58
pairHintsPart59))
(.node 2723256099787939072211584809019446415240 55
(.node 2723256059252831031495216012503098625924 53
pairHintsPart60
pairHintsPart61)
(.node 2723256099807746113873708993500985954178 58
pairHintsPart62
pairHintsPart63))))))

private def hintPair (ps : Nat) : Option (P × P) :=
  match PairHints.get? ps pairHints with
  | none => none
  | some code =>
    let i : P := Fin.ofNat 12 (code / 12)
    let j : P := Fin.ofNat 12 (code % 12)
    if decide (i < j) && active ps i j then some (i,j) else none

private def firstPair (ps : Nat) : Option (P × P) :=
  match hintPair ps with
  | none => firstPairAuto ps
  | some p => some p
/- Cover an uncovered pair by each eligible triple. At a complete frame, check
   a greedy coloring by testing that each color class has disjoint blocks. -/
private def triSearch : Nat → Nat → List Block → Bool
  | 0, _, _ => false
  | fuel+1, ps, done =>
    match firstPair ps with
    | none => greedy done
    | some (i,j) =>
      (candidates ps i j).all fun k =>
        triSearch fuel (removePairs ps i j k) ({i,j,k}::done)

private lemma active_comm (ps : Nat) (i j : P) : active ps i j = active ps j i := by
  rw [active,active,pairId_comm]

private lemma bestPair_mem {ps : Nat} {es : List (P × P)} {p : P × P}
    (hp : bestPair ps es = some p) : p ∈ es := by
  induction es with
  | nil => simp [bestPair] at hp
  | cons a es ih =>
    cases he : bestPair ps es with
    | none =>
      simp [bestPair,he] at hp
      exact hp ▸ (List.mem_cons_self : a ∈ a::es)
    | some q =>
      by_cases hle : (candidates ps a.1 a.2).length ≤ (candidates ps q.1 q.2).length
      · simp [bestPair,he,hle] at hp
        exact hp ▸ (List.mem_cons_self : a ∈ a::es)
      · simp [bestPair,he,hle] at hp
        subst p
        exact List.mem_cons_of_mem _ (ih (by simp [he]))

private lemma bestPair_none {ps : Nat} {es : List (P × P)} (h : bestPair ps es = none) :
    es = [] := by
  cases es with
  | nil => rfl
  | cons a es =>
    cases he : bestPair ps es <;> simp [bestPair,he] at h <;>
      split at h <;> contradiction

private lemma firstPairAuto_some {ps : Nat} {i j : P} (h : firstPairAuto ps = some (i,j)) :
    i < j ∧ active ps i j = true := by
  have hp : (i,j) ∈ openPairs ps := by
    cases hf : (openPairs ps).find? (forced ps) with
    | none => exact bestPair_mem (by simpa [firstPairAuto,hf] using h)
    | some p =>
      have he : p = (i,j) := by simpa [firstPairAuto,hf] using h
      exact he ▸ List.mem_of_find?_eq_some hf
  obtain ⟨h1,h2⟩ := List.mem_filter.mp hp
  exact ⟨edge_mem.mp h1,h2⟩

private lemma firstPairAuto_none {ps : Nat} (h : firstPairAuto ps = none) {i j : P} (hij : i ≠ j) :
    active ps i j = false := by
  have hbest : bestPair ps (openPairs ps) = none := by
    cases he : (openPairs ps).find? (forced ps)
    · simpa [firstPairAuto,he] using h
    · simp [firstPairAuto,he] at h
  have hz : (edges.filter fun (i,j) => active ps i j) = [] := bestPair_none hbest
  have hn {i j : P} (hl : i < j) : active ps i j = false := by
    by_contra ha
    have ha' : active ps i j = true := Bool.eq_true_of_not_eq_false ha
    have hm : (i,j) ∈ edges.filter (fun (i,j) => active ps i j) :=
      List.mem_filter.mpr ⟨edge_mem.mpr hl,ha'⟩
    rw [hz] at hm
    exact List.not_mem_nil hm
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hn hlt
  · rw [active_comm]
    exact hn hgt

private lemma hintPair_some {ps : Nat} {p : P × P} (hp : hintPair ps = some p) :
    p.1 < p.2 ∧ active ps p.1 p.2 = true := by
  unfold hintPair at hp
  cases hk : PairHints.get? ps pairHints with
  | none => simp [hk] at hp
  | some code =>
    simp only [hk] at hp
    split at hp
    · rename_i hguard
      have he := Option.some.inj hp
      rw [← he]
      simpa only [Bool.and_eq_true,decide_eq_true_eq] using hguard
    · contradiction

private lemma firstPair_some {ps : Nat} {i j : P} (h : firstPair ps = some (i,j)) :
    i < j ∧ active ps i j = true := by
  cases hh : hintPair ps with
  | none => exact firstPairAuto_some (by simpa only [firstPair,hh] using h)
  | some p =>
    have he := hintPair_some hh
    have hp : p = (i,j) := by simpa only [firstPair,hh,Option.some.injEq] using h
    rw [hp] at he
    exact he

private lemma firstPair_none {ps : Nat} (h : firstPair ps = none) {i j : P} (hij : i ≠ j) :
    active ps i j = false := by
  cases hh : hintPair ps with
  | none => exact firstPairAuto_none (by simpa only [firstPair,hh] using h) hij
  | some p => simp [firstPair,hh] at h

private lemma triSearch_sound {L : Space} (h : Geometry L) {fuel ps : Nat} {done : List Block}
    (hv : triSearch fuel ps done = true) (hi : Invariant L ps done) : Colorable L := by
  induction fuel generalizing ps done with
  | zero => simp [triSearch] at hv
  | succ fuel ih =>
    cases hp : firstPair ps with
    | none =>
      have hg : greedy done = true := by simpa [triSearch,hp] using hv
      refine greedy_sound hg (fun b hb => ?_)
      rcases hi.2 b hb with hd | ⟨h3,hf⟩
      · exact hd
      · obtain ⟨i,hii,j,hjj,hij⟩ := one_lt_card.mp (show 1 < b.card by omega)
        have he := hf i hii j hjj hij
        rw [firstPair_none hp hij] at he
        contradiction
    | some p =>
      obtain ⟨i,j⟩ := p
      have hs := firstPair_some hp
      have hij := ne_of_lt hs.1
      obtain ⟨b,hb,hii,hjj⟩ := h.cover i j hij
      have hd : b ∉ done := fun hbd => hi.1 i j hij hs.2 b hbd ⟨hii,hjj⟩
      obtain ⟨hb3,hfit⟩ := (hi.2 b hb).resolve_left hd
      obtain ⟨k,hki,hkj,hbEq⟩ := triple_of_pair hb3 hii hjj hij
      have hkB : k ∈ b := by rw [hbEq]; simp
      have hk : k ∈ candidates ps i j := by
        simp [candidates,points,hki,hkj,hfit i hii k hkB hki.symm,hfit j hjj k hkB hkj.symm]
      simp only [triSearch,hp,List.all_eq_true] at hv
      exact ih (hv _ hk) (step_inv h hi (hbEq ▸ hb))

private def eN (es : List (P × P)) (i : P) : Nat :=
  (es.filter fun (a,b) => a == i || b == i).length

private def quadN (qs : List Nat) (i : P) : Nat :=
  (qs.filter fun m => m.testBit i.val).length

private def compat (used : Nat) (m : Nat) : Bool :=
  used &&& blockBits m == 0

private def quadsFit : Nat → List Nat → Bool
  | _, [] => true
  | used, m::qs => compat used m && quadsFit (used ||| blockBits m) qs

/- Skip incompatible choices before extending a partial quad family. -/
private def fitRows : Nat → Nat → List (Nat × Nat) → List (List Nat)
  | 0, _, _ => [[]]
  | _+1, _, [] => []
  | n+1, used, (m,b)::ms =>
    (if used &&& b == 0 then (fitRows n (used ||| b) ms).map (m::·) else []) ++
      fitRows (n+1) used ms

private lemma mem_fitRows {n used : Nat} {ids qs : List Nat}
    (hm : qs ∈ chooseRows n ids) (hf : quadsFit used qs = true) :
    qs ∈ fitRows n used (ids.map fun m => (m,blockBits m)) := by
  induction ids generalizing n used qs with
  | nil => cases n <;> simpa [chooseRows,fitRows] using hm
  | cons m ms ih =>
    cases n with
    | zero => simpa [chooseRows,fitRows] using hm
    | succ n =>
      rw [chooseRows,List.mem_append] at hm
      rw [List.map_cons,fitRows]
      rcases hm with hm | hm
      · obtain ⟨ts,ht,rfl⟩ := List.mem_map.mp hm
        obtain ⟨hfit,hrest⟩ := Bool.and_eq_true_iff.mp hf
        apply List.mem_append_left
        simp only [compat] at hfit
        rw [if_pos hfit]
        exact List.mem_map.mpr ⟨ts,ih ht hrest,rfl⟩
      · exact List.mem_append_right _ (ih hm hf)

private def quadIds : List Nat := [
  15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 71,
  75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113,
  114, 116, 120, 135, 139, 141, 142, 147, 149, 150, 153, 154, 156, 163, 165, 166,
  169, 170, 172, 177, 178, 180, 184, 195, 197, 198, 201, 202, 204, 209, 210, 212,
  216, 225, 226, 228, 232, 240, 263, 267, 269, 270, 275, 277, 278, 281, 282, 284,
  291, 293, 294, 297, 298, 300, 305, 306, 308, 312, 323, 325, 326, 329, 330, 332,
  337, 338, 340, 344, 353, 354, 356, 360, 368, 387, 389, 390, 393, 394, 396, 401,
  402, 404, 408, 417, 418, 420, 424, 432, 449, 450, 452, 456, 464, 480, 519, 523,
  525, 526, 531, 533, 534, 537, 538, 540, 547, 549, 550, 553, 554, 556, 561, 562,
  564, 568, 579, 581, 582, 585, 586, 588, 593, 594, 596, 600, 609, 610, 612, 616,
  624, 643, 645, 646, 649, 650, 652, 657, 658, 660, 664, 673, 674, 676, 680, 688,
  705, 706, 708, 712, 720, 736, 771, 773, 774, 777, 778, 780, 785, 786, 788, 792,
  801, 802, 804, 808, 816, 833, 834, 836, 840, 848, 864, 897, 898, 900, 904, 912,
  928, 960, 1031, 1035, 1037, 1038, 1043, 1045, 1046, 1049, 1050, 1052, 1059, 1061, 1062, 1065,
  1066, 1068, 1073, 1074, 1076, 1080, 1091, 1093, 1094, 1097, 1098, 1100, 1105, 1106, 1108, 1112,
  1121, 1122, 1124, 1128, 1136, 1155, 1157, 1158, 1161, 1162, 1164, 1169, 1170, 1172, 1176, 1185,
  1186, 1188, 1192, 1200, 1217, 1218, 1220, 1224, 1232, 1248, 1283, 1285, 1286, 1289, 1290, 1292,
  1297, 1298, 1300, 1304, 1313, 1314, 1316, 1320, 1328, 1345, 1346, 1348, 1352, 1360, 1376, 1409,
  1410, 1412, 1416, 1424, 1440, 1472, 1539, 1541, 1542, 1545, 1546, 1548, 1553, 1554, 1556, 1560,
  1569, 1570, 1572, 1576, 1584, 1601, 1602, 1604, 1608, 1616, 1632, 1665, 1666, 1668, 1672, 1680,
  1696, 1728, 1793, 1794, 1796, 1800, 1808, 1824, 1856, 1920, 2055, 2059, 2061, 2062, 2067, 2069,
  2070, 2073, 2074, 2076, 2083, 2085, 2086, 2089, 2090, 2092, 2097, 2098, 2100, 2104, 2115, 2117,
  2118, 2121, 2122, 2124, 2129, 2130, 2132, 2136, 2145, 2146, 2148, 2152, 2160, 2179, 2181, 2182,
  2185, 2186, 2188, 2193, 2194, 2196, 2200, 2209, 2210, 2212, 2216, 2224, 2241, 2242, 2244, 2248,
  2256, 2272, 2307, 2309, 2310, 2313, 2314, 2316, 2321, 2322, 2324, 2328, 2337, 2338, 2340, 2344,
  2352, 2369, 2370, 2372, 2376, 2384, 2400, 2433, 2434, 2436, 2440, 2448, 2464, 2496, 2563, 2565,
  2566, 2569, 2570, 2572, 2577, 2578, 2580, 2584, 2593, 2594, 2596, 2600, 2608, 2625, 2626, 2628,
  2632, 2640, 2656, 2689, 2690, 2692, 2696, 2704, 2720, 2752, 2817, 2818, 2820, 2824, 2832, 2848,
  2880, 2944, 3075, 3077, 3078, 3081, 3082, 3084, 3089, 3090, 3092, 3096, 3105, 3106, 3108, 3112,
  3120, 3137, 3138, 3140, 3144, 3152, 3168, 3201, 3202, 3204, 3208, 3216, 3232, 3264, 3329, 3330,
  3332, 3336, 3344, 3360, 3392, 3456, 3585, 3586, 3588, 3592, 3600, 3616, 3648, 3712, 3840]

private def boundAt (k : Nat) (xs : List Nat) (es ms : List (P × P)) (i : P) : Nat :=
  11 + eN es i - (2 * degAt k xs i + eN ms i)

private def oddQuad (cap : P → Nat) : Block :=
  univ.filter fun i => cap i % 2 = 1

private def quadPool (cap : P → Nat) (q : Nat) : List Nat :=
  if q = 1 then [encode (oddQuad cap)] else quadIds

private def admissible (used : Nat) (cap : P → Nat) (m : Nat) : Bool :=
  ((decode m).card == 4 && points.all (fun i => !m.testBit i.val || 0 < cap i)) && compat used m

private def quadFootprints : List (Nat × Nat) := [
  (15,134266894), (23,268517398), (27,1099511726106), (29,1099914280988),
  (30,1099914395648), (39,537018406), (43,2199023419434), (45,2199694344236),
  (46,2199694524416), (51,9007199254937650), (53,9007200060047412), (54,9007200060260352),
  (57,9010497789624376), (58,9010497789853696), (60,9010498729148416), (71,1074020422),
  (75,4398046806090), (77,4399254470732), (78,4399254781952), (83,18014398509809746),
  (85,18014399851659348), (86,18014399852003328), (89,18019896067620952), (90,18019896067981312),
  (92,18019897544015872), (99,73786976294838599778), (101,73786976296448819300), (102,73786976296449228800),
  (105,73786982891907973224), (106,73786982891908399104), (108,73786982893652803584), (113,73813997892602429552),
  (114,73813997892602888192), (116,73813997894481477632), (120,73814005589183823872), (135,2148024454),
  (139,8796093579402), (141,8798374723724), (142,8798375297024), (147,36028797019553938),
  (149,36028799434883220), (150,36028799435489280), (153,36038692623614104), (154,36038692624236544),
  (156,36038695173750784), (163,147573952589677068450), (165,147573952592360767652), (166,147573952592361439232),
  (169,147573963584792690856), (170,147573963584793378816), (172,147573963587611262976), (177,147618988585950118064),
  (178,147618988585950838784), (180,147618988588902907904), (184,147619000680578023424), (195,604462909807314588139714),
  (197,604462909807317808578756), (198,604462909807317809381376), (201,604462909820508726886600), (202,604462909820508727705600),
  (204,604462909820512082329600), (209,604462963850510115799248), (210,604462963850510116651008), (212,604462963850513605459968),
  (216,604462963864803766960128), (225,604684270736199101972704), (226,604684270736199102889984), (228,604684270736202860068864),
  (232,604684270751592264761344), (240,604684333786593885159424), (263,4296032518), (267,17592187126026),
  (269,17596615229708), (270,17596616327168), (275,72057594039042322), (277,72057598601330964),
  (278,72057598602461184), (281,72076285735600408), (282,72076285736747008), (284,72076290433220608),
  (291,295147905179354005794), (293,295147905184184664356), (294,295147905184185860096), (297,295147924970562126120),
  (298,295147924970563338240), (300,295147924975528181760), (305,295228969972645495088), (306,295228969972646739968),
  (308,295228969977745768448), (312,295228990863366422528), (323,1208925819614629176017218), (325,1208925819614634543415620),
  (326,1208925819614634544742400), (329,1208925819636619407262024), (330,1208925819636619408605184), (332,1208925819636624910188544),
  (337,1208925909686621722116432), (338,1208925909686621723492352), (340,1208925909686627359260672), (344,1208925909709711466299392),
  (353,1209294754496103365738848), (354,1209294754496103367180288), (356,1209294754496109271318528), (360,1209294754520292621549568),
  (368,1209294853575295167889408), (387,4951760157141521099598070146), (389,4951760157141521106038948228), (390,4951760157141521106040537088),
  (393,4951760157141547487875563912), (394,4951760157141547487877169152), (396,4951760157141547494452232192), (401,4951760157249607490653389200),
  (402,4951760157249607490655027200), (404,4951760157249607497364275200), (408,4951760157249634978444083200), (417,4951760599863378868625736096),
  (418,4951760599863378868627439616), (420,4951760599863378875605057536), (424,4951760599863407455928057856), (432,4951760599980472458937368576),
  (449,4953573545870943043358556608), (450,4953573545870943043360391168), (452,4953573545870943050874748928), (456,4953573545870973829684133888),
  (464,4953573545997043832924930048), (480,4953574062379777107226001408), (519,8592048646), (523,35184374219274),
  (525,35193096241676), (526,35193098387456), (531,144115188078019090), (533,144115196934226452),
  (534,144115196936404992), (537,144151471959573016), (538,144151471961767936), (540,144151480952160256),
  (547,590295810358707880482), (549,590295810367832457764), (550,590295810367834701824), (553,590295847742100996648),
  (554,590295847742103257088), (556,590295847751362019328), (561,590448932746036249136), (562,590448932746038542336),
  (564,590448932755431489536), (568,590448971228943220736), (579,2417851639229258351772226), (581,2417851639229268013089348),
  (582,2417851639229268015464448), (585,2417851639268840768012872), (586,2417851639268840770404352), (588,2417851639268850565906432),
  (593,2417851801358844934750800), (594,2417851801358844937175040), (596,2417851801358854866862080), (600,2417851801399526864977920),
  (609,2418515722015911893271136), (610,2418515722015911895760896), (612,2418515722015922093817856), (616,2418515722057693335126016),
  (624,2418515893152697733349376), (643,9903520314283042199195615874), (645,9903520314283042209930412676), (646,9903520314283042209933049856),
  (649,9903520314283086179658105480), (650,9903520314283086179660759040), (652,9903520314283086190529740800), (657,9903520314463186184287814288),
  (658,9903520314463186184290500608), (660,9903520314463186195293667328), (664,9903520314463231264264552448), (673,9903521052152805147575059104),
  (674,9903521052152805147577810944), (676,9903521052152805158849347584), (680,9903521052152851327063425024), (688,9903521052341956331924619264),
  (705,9906542628832078772129759936), (706,9906542628832078772132642816), (708,9906542628832078783940919296), (712,9906542628832127150641381376),
  (720,9906542629030237155734061056), (736,9906543440488818015350030336), (771,40564819207303340847894505718530), (773,40564819207303340847907387474692),
  (774,40564819207303340847907390636032), (777,40564819207303340900671060706056), (778,40564819207303340900671063883776), (780,40564819207303340900684079824896),
  (785,40564819207303557020676616356624), (786,40564819207303557020676619567104), (788,40564819207303557020689769693184), (792,40564819207303557074552686116864),
  (801,40564819208188784563432561050400), (802,40564819208188784563432564326400), (804,40564819208188784563445982822400), (808,40564819208188784618408142438400),
  (816,40564819208189009743413929574400), (833,40564822834080799691782026691392), (834,40564822834080799691782030098432), (836,40564822834080799691795985334272),
  (840,40564822834080799748956631334912), (848,40564822834081033878962649956352), (864,40564822835040030383614923374592), (897,40579674487774765411193292063616),
  (898,40579674487774765411193295732736), (900,40579674487774765411208324448256), (904,40579674487774765472765943218176), (912,40579674487775017612772424810496),
  (928,40579674488807783079321026953216), (960,40579678719015134062395403534336), (1031,17184080902), (1035,70368748405770),
  (1037,70386058265612), (1038,70386062508032), (1043,288230376155972626), (1045,288230393600017428),
  (1046,288230393604292608), (1049,288301844407518232), (1050,288301844411809792), (1052,288301861990039552),
  (1059,1180591620717415629858), (1061,1180591620735128044580), (1062,1180591620735132385280), (1065,1180591693285178737704),
  (1066,1180591693285183094784), (1068,1180591693303029694464), (1073,1180888858292817757232), (1074,1180888858292822147072),
  (1076,1180888858310802931712), (1080,1180888931960096817152), (1091,4835703278458516703282242), (1093,4835703278458534952436804),
  (1094,4835703278458534956908544), (1097,4835703278533283489514568), (1098,4835703278533283494002688), (1100,4835703278533301877342208),
  (1105,4835703584703291360019536), (1106,4835703584703291364540416), (1108,4835703584703309882064896), (1112,4835703584779157662334976),
  (1121,4836957657055528948335712), (1122,4836957657055528952922112), (1124,4836957657055547738816512), (1128,4836957657132494762278912),
  (1136,4836957972307502864269312), (1155,19807040628566084398390707330), (1157,19807040628566084417713341572), (1158,19807040628566084417718075392),
  (1161,19807040628566163563223188616), (1162,19807040628566163563227938816), (1164,19807040628566163582684758016), (1169,19807040628890343571556664464),
  (1170,19807040628890343571561447424), (1172,19807040628890343591152451584), (1176,19807040628890423835905490944), (1185,19807041956731657705473705120),
  (1186,19807041956731657705478553600), (1188,19807041956731657725337927680), (1192,19807041956731739069334159360), (1200,19807041957064924077899120640),
  (1217,19812480794754350229672166592), (1218,19812480794754350229677146112), (1220,19812480794754350250073260032), (1224,19812480794754433792555876352),
  (1232,19812480795096623801352323072), (1248,19812482196706899831598088192), (1283,81129638414606681695789010388226), (1285,81129638414606681695810479981828),
  (1286,81129638414606681695810485239808), (1289,81129638414606681783749935367432), (1290,81129638414606681783749940641792), (1292,81129638414606681783771544420352),
  (1297,81129638414607041983759194785040), (1298,81129638414607041983759200092160), (1300,81129638414607041983780938055680), (1304,81129638414607042072819636633600),
  (1313,81129638416082421221685769274656), (1314,81129638416082421221685774647296), (1316,81129638416082421221707780980736), (1320,81129638416082421311845722750976),
  (1328,81129638416082790516855213654016), (1345,81129644459235779768934878676288), (1346,81129644459235779768934884179968), (1348,81129644459235779768957427253248),
  (1352,81129644459235779861293855408128), (1360,81129644459236158071303577796608), (1376,81129644460785306271126481010688), (1409,81154397215392389301286987629952),
  (1410,81154397215392389301286993395712), (1412,81154397215392389301310609948672), (1416,81154397215392389398044010872832), (1424,81154397215392785618054196232192),
  (1440,81154397217015702779773428170752), (1472,81154403864484397181747448512512), (1539,332306998946228968225951765076379138), (1541,332306998946228968225951790839891460),
  (1542,332306998946228968225951790846197760), (1545,332306998946228968226057318186354184), (1546,332306998946228968226057318192676864), (1548,332306998946228968226057344090374144),
  (1553,332306998946228968658297329297655312), (1554,332306998946228968658297329304010752), (1556,332306998946228968658297355335892992), (1560,332306998946228968658403981925548032),
  (1569,332306998946230739113382841187042848), (1570,332306998946230739113382841193463808), (1572,332306998946230739113382867493715968), (1576,332306998946230739113490593326563328),
  (1584,332306998946230739554735604669349888), (1601,332306998953482523143639540118324800), (1602,332306998953482523143639540124876800), (1604,332306998953482523143639566961868800),
  (1608,332306998953482523143749491281100800), (1616,332306998953482523593999502855372800), (1632,332306998953484367818046911073484800), (1665,332307028656789911075078362649069184),
  (1666,332307028656789911075078362655883264), (1668,332307028656789911075078390566354944), (1672,332307028656789911075192711858356224), (1680,332307028656789911543452723895599104),
  (1696,332307028656791829536462028442435584), (1728,332307028664647928902573452284657664), (1793,332428693403850878248495448577804032), (1794,332428693403850878248495448585142272),
  (1796,332428693403850878248495478642573312), (1800,332428693403850878248618593880113152), (1808,332428693403850878752898606843297792), (1824,332428693403852944283831704047583232),
  (1856,332428693412313358985797852800745472), (1920,332428728066171978239143145753280512), (2055,34368145414), (2059,140737496778762),
  (2061,140771982313484), (2062,140771990749184), (2067,576460752311879698), (2069,576460786931599380),
  (2070,576460786940067840), (2073,576602589303408664), (2074,576602589311893504), (2076,576602624065798144),
  (2083,2361183241434831128610), (2085,2361183241469719218212), (2086,2361183241469727752192), (2089,2361183384371334219816),
  (2090,2361183384371342770176), (2092,2361183384406365044736), (2097,2361768709386380773424), (2098,2361768709386389356544),
  (2100,2361768709421545816064), (2104,2361768853422404009984), (2115,9671406556917033406302274), (2117,9671406556917068831131716),
  (2118,9671406556917068839796736), (2121,9671406557062168932517960), (2122,9671406557062168941199360), (2124,9671406557062204500213760),
  (2129,9671407151392184210557008), (2130,9671407151392184219271168), (2132,9671407151392219912470528), (2136,9671407151538419257049088),
  (2145,9673841527134763058464864), (2146,9673841527134763067244544), (2148,9673841527134799028813824), (2152,9673841527282097616584704),
  (2160,9673842130617113126109184), (2179,39614081257132168796780890242), (2181,39614081257132168833279199364), (2182,39614081257132168833288126464),
  (2185,39614081257132318330353354888), (2186,39614081257132318330362298368), (2188,39614081257132318366994792448), (2193,39614081257744658346094364816),
  (2194,39614081257744658346103341056), (2196,39614081257744658382870020096), (2200,39614081257744808979187367936), (2209,39614083765889362821270997152),
  (2210,39614083765889362821280038912), (2212,39614083765889362858315087872), (2216,39614083765889514553875628032), (2224,39614083766510859569848123392),
  (2241,39624357126598893144756979904), (2242,39624357126598893144766152704), (2244,39624357126598893182337941504), (2248,39624357126599047076384866304),
  (2256,39624357127229397092588847104), (2272,39624359709143063464094203904), (2307,162259276829213363391578019727618), (2309,162259276829213363391616664996100),
  (2310,162259276829213363391616674447360), (2313,162259276829213363549907684690184), (2314,162259276829213363549907694157824), (2316,162259276829213363549946473611264),
  (2321,162259276829214011909924351641872), (2322,162259276829214011909924361142272), (2324,162259276829214011909963274780672), (2328,162259276829214012069353537667072),
  (2337,162259276831869694538192185723168), (2338,162259276831869694538192195289088), (2340,162259276831869694538231377297408), (2344,162259276831869694698720883376128),
  (2352,162259276831870352063737781813248), (2369,162259287709545739923240582646080), (2370,162259287709545739923240592343040), (2372,162259287709545739923280311091200),
  (2376,162259287709545740085968303554560), (2384,162259287709546406455985433477120), (2400,162259287712275858046149596282880), (2433,162303842670627637081474378762624),
  (2434,162303842670627637081474388721664), (2436,162303842670627637081515180949504), (2440,162303842670627637248600146182144), (2448,162303842670628321628617739075584),
  (2464,162303842673431542180678230605824), (2496,162303854155422923420451538468864), (2563,664613997892457936451903530150660610), (2565,664613997892457936451903573089847812),
  (2566,664613997892457936451903573100347392), (2569,664613997892457936452079452000619016), (2570,664613997892457936452079452011134976), (2572,664613997892457936452079495084507136),
  (2577,664613997892457937172479470519454224), (2578,664613997892457937172479470530002944), (2580,664613997892457937172479513737560064), (2584,664613997892457937172656491891523584),
  (2593,664613997892460887930955323668433440), (2594,664613997892460887930955323679047680), (2596,664613997892460887930955367154974720), (2600,664613997892460887931133444552130560),
  (2608,664613997892460888660538463302451200), (2625,664613997904547194648049821887236672), (2626,664613997904547194648049821897981952), (2628,664613997904547194648049865910648832),
  (2632,664613997904547194648230141794189312), (2640,664613997904547195386640160775995392), (2656,664613997904550219914077910253699072), (2689,664614047410059507867114526105143936),
  (2690,664614047410059507867114526116151296), (2692,664614047410059507867114571202297856), (2696,664614047410059507867299244058607616), (2704,664614047410059508623719263503384576),
  (2720,664614047410062606920118909309812736), (2752,664614047422753228973068132439556096), (2817,664816821988494453156143002653035264), (2818,664816821988494453156143002664566784),
  (2820,664816821988494453156143049897672704), (2824,664816821988494453156336516699521024), (2832,664816821988494453948776537070239744), (2848,664816821988497699783099975534116864),
  (2880,664816822001792637171903923574800384), (2944,664816876457856181712875098214498304), (3075,2722258935367507707706996859454158277634), (3077,2722258935367507707706996859505685302276),
  (3078,2722258935367507707706996859505697898496), (3081,2722258935367507707706997070560378227720), (3082,2722258935367507707706997070560390840320), (3084,2722258935367507707706997070612052049920),
  (3089,2722258935367507707707861550582600829968), (3090,2722258935367507707707861550582613475328), (3092,2722258935367507707707861550634408869888), (3096,2722258935367507707707861762788344987648),
  (3105,2722258935367507711248771721606379605024), (3106,2722258935367507711248771721606392315904), (3108,2722258935367507711248771721658456080384), (3112,2722258935367507711248771934911635390464),
  (3120,2722258935367507711249645419934089478144), (3137,2722258935367522214816832235004242168896), (3138,2722258935367522214816832235004255010816), (3140,2722258935367522214816832235056855515136),
  (3144,2722258935367522214816832450508521209856), (3152,2722258935367522214817714940531206782976), (3168,2722258935367522218432394073451314282496), (3201,2722258935426928829592695112649303657600),
  (3202,2722258935426928829592695112649316761600), (3204,2722258935426928829592695112702990745600), (3208,2722258935426928829592695332551629209600), (3216,2722258935426928829593595832574777753600),
  (3232,2722258935426928833282043927391213977600), (3264,2722258935426943941165440295513987481600), (3329,2722259178756422951527041946821161127168), (3330,2722259178756422951527041946821174755328),
  (3332,2722259178756422951527041946876995698688), (3336,2722259178756422951527042175519579701248), (3344,2722259178756422951527978695543654187008), (3360,2722259178756422955363964714152747859968),
  (3392,2722259178756438667562696937000432304128), (3456,2722259178820795833569881721115915583488), (3585,2723255856364346394611674714749355953664), (3586,2723255856364346394611674714749370630144),
  (3588,2723255856364346394611674714809485492224), (3592,2723255856364346394611674961039960571904), (3600,2723255856364346394612683521065886941184), (3616,2723255856364346398743745387260295512064),
  (3648,2723255856364363319573149319557801836544), (3712,2723255856433671036811656010143706906624), (3840,2723256140318080845735060650010873954304)]


private def quadChoices (used : Nat) (cap : P → Nat) (q : Nat) : List (Nat × Nat) :=
  if q = 1 then ((quadPool cap q).filter (admissible used cap)).map fun m => (m,blockBits m)
  else quadFootprints.filter fun (m,p) => used &&& p == 0 &&
    points.all (fun i => !m.testBit i.val || 0 < cap i)
private def capVector (k : Nat) (xs : List Nat) (es ms : List (P × P)) : Vector Nat 12 :=
  Vector.ofFn (boundAt k xs es ms)

private lemma capVector_get (k : Nat) (xs : List Nat) (es ms : List (P × P)) (i : P) :
    (capVector k xs es ms)[i] = boundAt k xs es ms i := by
  simp [capVector]


private def quadDegreeOK (cap : P → Nat) (qs : List Nat) : Bool :=
  points.all fun i =>
    let a := quadN qs i
    let b := cap i
    decide (a ≤ b ∧ b ≤ a+2 ∧ (b-a)%2 = 0)

private def searchQuads (k : Nat) (xs : List Nat) (es ms : List (P × P)) (q slack : Nat) : Bool :=
  let used := pairBits (es ++ ms)
  let vals := capVector k xs es ms
  let cap := fun i : P => vals[i]
  let odd := (points.filter fun i => cap i % 2 == 1).length
  if (points.any (fun i => decide (2 * degAt k xs i + eN ms i > 11 + eN es i) ||
      decide (q + slack < cap i))) || decide (odd + q*(q-1) < 4*q) then true
  else
    (fitRows q used (quadChoices used cap q)).all fun qs =>
      if quadDegreeOK cap qs then
        let covered := qs.foldr (fun m p => blockBits m ||| p) used
        triSearch 17 (clearPairs fullPairs covered) ((qs.map decode) ++ (es++ms).map pairBlock)
      else true

private def volumeOK (v missing q : Nat) : Bool :=
  let base := v + 2*missing + 2*q
  decide (77 ≤ v) && decide (base ≤ 84) && (base == 84 || decide (base ≤ 81))

private def missingRoom (v missing q : Nat) : Nat :=
  if v + 2*missing + 2*q = 84 then 0 else 2

private def basicCap (k : Nat) (xs : List Nat) (es : List (P × P)) (i : P) : Nat :=
  11 + eN es i - 2*degAt k xs i

private def basicCapVector (k : Nat) (xs : List Nat) (es : List (P × P)) : Vector Nat 12 :=
  Vector.ofFn (basicCap k xs es)

private lemma basicCapVector_get (k : Nat) (xs : List Nat) (es : List (P × P)) (i : P) :
    (basicCapVector k xs es)[i] = basicCap k xs es i := by
  simp [basicCapVector]


private def touches (p : P × P) (i : P) : Bool :=
  match p with
  | (a,b) => a == i || b == i

private def missingAllowed (cap need : P → Nat) (missing : Nat) (p : P × P) : Bool :=
  decide (0 < cap p.1) && decide (0 < cap p.2) &&
    points.all (fun i => missing == 0 || !(missing == need i) || touches p i)

private def searchFrame (k r : Nat) (xs : List Nat) : Bool :=
  let es := ePairs r xs
  let missing := 18-es.length
  let v := (points.map (degAt k xs)).sum
  [1,2,3].all fun q =>
    if volumeOK v missing q then
      let slack := missingRoom v missing q
      let vals := basicCapVector k xs es
      let cap := fun i : P => vals[i]
      let need := fun i : P => cap i - (q+slack)
      if points.any (fun i => decide (missing < need i) ||
          decide (11+eN es i < 2*degAt k xs i)) then true
      else
        let poss := edges.filter fun p =>
          !(adjAt r xs p.1 p.2) && missingAllowed cap need missing p
        (chooseRows missing poss).all fun ms =>
          searchQuads k xs es ms q slack
    else true

private def checkSlice (k r : Nat) : Bool :=
  (profiles k r).all (searchFrame k r)

private lemma edges_nodup : (edges.map pairBlock).Nodup := by decide

private lemma pair_mem_edges {b : Block} (h : b.card = 2) : b ∈ edges.map pairBlock := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact List.mem_map.mpr ⟨(x,y),edge_mem.mpr hlt,rfl⟩
  · exact List.mem_map.mpr ⟨(y,x),edge_mem.mpr hgt,pair_comm _ _⟩

private def edgeSet (es : List (P × P)) : Space := (es.map pairBlock).toFinset

private lemma eN_eq (es : List (P × P)) (hnd : (es.map pairBlock).Nodup) (i : P) :
    eN es i = deg (edgeSet es) i := by
  have hh : ((es.map pairBlock).filter fun b => decide (i ∈ b)) =
      (es.filter fun (a,b) => a == i || b == i).map pairBlock := by
    rw [List.filter_map]
    congr
    funext p
    obtain ⟨a,b⟩ := p
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,pairBlock,mem_insert,mem_singleton,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact or_congr eq_comm eq_comm
  unfold deg inc edgeSet eN
  have hfilter : (es.map pairBlock).toFinset.filter (fun b => i ∈ b) =
      (es.map pairBlock).toFinset.filter (fun b => decide (i ∈ b) = true) := by
    ext b; simp
  rw [hfilter,← List.toFinset_filter, List.toFinset_card_of_nodup (hnd.filter _),hh,List.length_map]

private lemma searchEdges {C : Space} (hc : ∀ b ∈ C, b.card = 2) :
    edgeSet (edges.filter fun p => decide (pairBlock p ∈ C)) = C := by
  ext b
  simp only [edgeSet,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨p,⟨_,hp⟩,he⟩ => he ▸ hp,fun hb => by
    obtain ⟨p,hp,he⟩ := List.mem_map.mp (pair_mem_edges (hc b hb))
    exact ⟨p,⟨hp,he.symm ▸ hb⟩,he⟩⟩

private lemma active_pairBits (ps : List (P × P)) (i j : P) :
    active (pairBits ps) i j = true ↔ ∃ p ∈ ps, pairBlock p = ({i,j} : Block) := by
  rw [active,pairBits,fold_pairs_bit]
  constructor
  · rintro ⟨⟨x,y⟩,hp,he⟩
    rcases pairId_eq he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,hp,rfl⟩
    · exact ⟨_,hp,pair_comm _ _⟩
  · rintro ⟨⟨x,y⟩,hp,he⟩
    change ({x,y} : Block) = {i,j} at he
    have hx : x ∈ ({i,j} : Block) := by rw [← he]; exact mem_insert_self x {y}
    have hy : y ∈ ({i,j} : Block) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self y)
    have hi : i ∈ ({x,y} : Block) := by rw [he]; exact mem_insert_self i {j}
    have hj : j ∈ ({x,y} : Block) := by rw [he]; exact mem_insert_of_mem (mem_singleton_self j)
    refine ⟨_,hp,?_⟩
    simp only [mem_insert,mem_singleton] at hx hy hi hj
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | rfl | exact pairId_comm _ _ | aesop

private lemma block_active (m : Nat) {i j : P} (hij : i ≠ j) :
    active (blockBits m) i j = true ↔ i ∈ decode m ∧ j ∈ decode m := by
  rw [blockBits,active_pairBits]
  constructor
  · rintro ⟨⟨a,b⟩,hp,he⟩
    change ({a,b} : Block) = {i,j} at he
    have hh := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true] at hh
    have hs : ∀ w ∈ ({a,b} : Block), w ∈ decode m := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · simp [decode,hh.1]
      · have := mem_singleton.mp hw
        subst w
        simp [decode,hh.2]
    exact ⟨hs i (by rw [he]; simp),hs j (by rw [he]; simp)⟩
  · rintro ⟨hi,hj⟩
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨(i,j),List.mem_filter.mpr ⟨edge_mem.mpr hlt,by simp [hi',hj']⟩,rfl⟩
    · exact ⟨(j,i),List.mem_filter.mpr ⟨edge_mem.mpr hgt,by simp [hi',hj']⟩,pair_comm _ _⟩

private lemma full_active {i j : P} (hij : i ≠ j) : active fullPairs i j = true := by
  apply (active_pairBits edges i j).mpr
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨(i,j),edge_mem.mpr h,rfl⟩
  · exact ⟨(j,i),edge_mem.mpr h,pair_comm _ _⟩

private lemma active_covered (qs : List Nat) (es : List (P × P)) {i j : P} (hij : i ≠ j) :
    active (qs.foldr (fun m p => blockBits m ||| p) (pairBits es)) i j = true ↔
      ∃ b ∈ qs.map decode ++ es.map pairBlock, i ∈ b ∧ j ∈ b := by
  induction qs with
  | nil =>
    simp only [List.foldr_nil,List.map_nil,List.nil_append]
    rw [active_pairBits]
    constructor
    · rintro ⟨p,hp,he⟩
      exact ⟨pairBlock p,List.mem_map.mpr ⟨_,hp,rfl⟩,
        by rw [he]; simp,by rw [he]; simp⟩
    · rintro ⟨b,hb,hi,hj⟩
      obtain ⟨⟨a,c⟩,hp,rfl⟩ := List.mem_map.mp hb
      have he : ({i,j} : Block) = {a,c} := eq_of_subset_of_card_le
        (insert_subset hi (singleton_subset_iff.mpr hj)) (by rw [card_pair hij]; exact card_insert_le _ _ |>.trans (by simp))
      exact ⟨(a,c),hp,he.symm⟩
  | cons m ms ih =>
    simp only [List.foldr_cons,show ∀ s t : Nat, active (s ||| t) i j =
        (active s i j || active t i j) by simp [active,Nat.testBit_or],
      Bool.or_eq_true,block_active _ hij,ih,List.map_cons,List.cons_append,List.mem_cons]
    aesop

private lemma clear_spec (qs : List Nat) (es : List (P × P)) {i j : P} (hij : i ≠ j) :
    active (clearPairs fullPairs (qs.foldr (fun m p => blockBits m ||| p) (pairBits es)))
      i j = true ↔ ∀ b ∈ qs.map decode ++ es.map pairBlock, ¬ (i ∈ b ∧ j ∈ b) := by
  let used := qs.foldr (fun m p => blockBits m ||| p) (pairBits es)
  have ht : fullPairs.testBit (pairId i j) = true := full_active hij
  have hc : active (clearPairs fullPairs used) i j = !active used i j := by
    simp [active,clearPairs,Nat.testBit_xor,ht]
  rw [hc]
  change (!active used i j) = true ↔ _
  have hb : (!active used i j) = true ↔ ¬ active used i j = true := by
    cases active used i j <;> decide
  have hu : active used i j = true ↔ ∃ b ∈ qs.map decode ++ es.map pairBlock,
      i ∈ b ∧ j ∈ b := active_covered qs es hij
  rw [hb,hu]
  aesop

private lemma initial (qs : List Nat) (es : List (P × P)) {L : Space} (h : Geometry L)
    (hsize : ∀ b ∈ L, 2 ≤ b.card ∧ b.card ≤ 4)
    (hfix : ∀ b ∈ qs.map decode ++ es.map pairBlock, b ∈ L)
    (hbfix : ∀ b ∈ L, b.card ≠ 3 → b ∈ qs.map decode ++ es.map pairBlock) :
    Invariant L (clearPairs fullPairs (qs.foldr (fun m p => blockBits m ||| p) (pairBits es)))
      (qs.map decode ++ es.map pairBlock) := by
  refine ⟨fun i j hn ha => (clear_spec qs es hn).mp ha,?_⟩
  intro b hb
  by_cases hm : b ∈ qs.map decode ++ es.map pairBlock
  · exact Or.inl hm
  refine Or.inr ⟨by_contra fun he => hm (hbfix b hb he),?_⟩
  intro i hi j hj hij
  apply (clear_spec qs es hij).mpr
  intro a ha hia
  have he := two_force h hb (hfix _ ha) (card_pair hij)
    (insert_subset hi (singleton_subset_iff.mpr hj))
    (insert_subset hia.1 (singleton_subset_iff.mpr hia.2))
  exact hm (he ▸ ha)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private lemma quadIds_eq :
    quadIds = (List.range 4096).filter (fun m => (decode m).card == 4) := by
  decide +kernel

private lemma quadIds_nodup : quadIds.Nodup := by
  rw [quadIds_eq]
  exact (List.nodup_range).filter _

private lemma quadId_iff {m : Nat} (hm : m < 4096) :
    m ∈ quadIds ↔ (decode m).card = 4 := by
  rw [quadIds_eq]
  simp [hm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma quadFootprints_exact :
    quadFootprints = quadIds.map (fun m => (m,blockBits m)) := by
  decide +kernel

private lemma quadChoices_eq (used : Nat) (cap : P → Nat) (q : Nat) :
    quadChoices used cap q = ((quadPool cap q).filter (admissible used cap)).map
      (fun m => (m,blockBits m)) := by
  by_cases hq : q = 1
  · simp [quadChoices,hq]
  simp only [quadChoices,quadPool,hq,if_false,quadFootprints_exact,List.filter_map]
  congr 1
  apply List.filter_congr
  intro m hm
  rw [quadIds_eq] at hm
  have h4 := (List.mem_filter.mp hm).2
  simp [Function.comp_def,admissible,compat,h4,Bool.and_comm]

private lemma blockBit_witness (m a : Nat) (ha : (blockBits m).testBit a = true) :
    ∃ i j : P, i < j ∧ i ∈ decode m ∧ j ∈ decode m ∧ pairId i j = a := by
  obtain ⟨⟨i,j⟩,hm,he⟩ := (fold_pairs_bit _ _).mp ha
  obtain ⟨hij,hh⟩ := List.mem_filter.mp hm
  simp only [Bool.and_eq_true] at hh
  exact ⟨i,j,edge_mem.mp hij,by simp [decode,hh.1],by simp [decode,hh.2],he⟩

private lemma compat_of_unused {m ps : Nat}
    (h : ∀ i j, i < j → i ∈ decode m → j ∈ decode m → active ps i j = false) :
    compat ps m = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro a
  simp only [Nat.testBit_and,Nat.zero_testBit]
  cases ha : (blockBits m).testBit a
  · simp
  · obtain ⟨i,j,hij,hi,hj,he⟩ := blockBit_witness m a ha
    have ht : ps.testBit (pairId i j) = false := h i j hij hi hj
    simp [← he,ht]

private lemma quadsFit_of_blocks {L : Space} (h : Geometry L)
    (es : List (P × P)) (qs : List Nat)
    (he : ∀ p ∈ es, pairBlock p ∈ L ∧ (pairBlock p).card = 2)
    (hq : ∀ m ∈ qs, decode m ∈ L ∧ (decode m).card = 4)
    (hn : (qs.map decode).Nodup) :
    quadsFit (pairBits es) qs = true := by
  have go (ps : Nat) (old : List Block) (ts : List Nat)
      (hOld : ∀ b ∈ old, b ∈ L)
      (hR : ∀ m ∈ ts, decode m ∈ L)
      (hNe : ∀ m ∈ ts, decode m ∉ old)
      (hNodup : (ts.map decode).Nodup)
      (hBits : ∀ i j, i ≠ j → (active ps i j = true ↔ ∃ a ∈ old, i ∈ a ∧ j ∈ a)) :
      quadsFit ps ts = true := by
    induction ts generalizing ps old with
    | nil => rfl
    | cons m ms ih =>
      have hm := hR m (by simp)
      have hmn := hNe m (by simp)
      have hc := List.nodup_cons.mp (show (decode m::ms.map decode).Nodup from hNodup)
      have hfit : compat ps m = true := compat_of_unused (fun i j hij hi hj => by
        apply Bool.eq_false_iff.mpr
        intro ha
        obtain ⟨a,ha,hai,haj⟩ := (hBits i j (ne_of_lt hij)).mp ha
        have hb := two_force h (hOld a ha) hm (card_pair (ne_of_lt hij))
          (insert_subset hai (singleton_subset_iff.mpr haj))
          (insert_subset hi (singleton_subset_iff.mpr hj))
        exact hmn (hb ▸ ha))
      rw [quadsFit,hfit,Bool.true_and]
      exact ih (ps ||| blockBits m) (decode m :: old)
        (fun b hb => by rcases List.mem_cons.mp hb with rfl | hh; exact hm; exact hOld _ hh)
        (fun u hu => hR _ (by simp [hu]))
        (fun u hu => by
          intro hmu
          rcases List.mem_cons.mp hmu with hh | hh
          · exact hc.1 (List.mem_map.mpr ⟨_,hu,hh⟩)
          · exact hNe _ (by simp [hu]) hh)
        hc.2 (fun i j hij => by
          simp only [show active (ps ||| blockBits m) i j =
            (active ps i j || active (blockBits m) i j) by simp [active,Nat.testBit_or],
            Bool.or_eq_true,hBits i j hij,block_active _ hij,List.mem_cons]
          aesop)
  apply go (pairBits es) (es.map pairBlock) qs
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact (he _ hp).1
  · exact fun m hm => (hq _ hm).1
  · intro m hm hmem
    obtain ⟨p,hp,heq⟩ := List.mem_map.mp hmem
    have hh := (hq _ hm).2
    rw [← heq,(he _ hp).2] at hh
    contradiction
  · exact hn
  · intro i j hij
    simpa using active_covered [] es hij

private lemma card_list_select {α : Type} [DecidableEq α] (xs : List α) (C : Finset α)
    (hn : xs.Nodup) (hs : ∀ x ∈ C, x ∈ xs) :
    (xs.filter fun x => decide (x ∈ C)).toFinset = C := by
  ext x
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun hx => ⟨hs x hx,hx⟩⟩

private lemma encode_inj : Function.Injective encode := by
  intro a b h
  simpa only [decode_encode] using congrArg decode h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma searchQuads_sound {L : Space} (h : Geometry L)
    (hsize : ∀ b ∈ L, 2 ≤ b.card ∧ b.card ≤ 4)
    {k : Nat} {xs : List Nat} {es ms : List (P × P)} {q slack : Nat}
    (hq : (quads L).card = q) (he : edgeSet (es++ms) = E2 L)
    (hc : ∀ i : P, ∃ t ≤ 1, 11 + eN es i =
       2 * degAt k xs i + eN ms i + deg (quads L) i + 2*t ∧ 2*t ≤ slack)
    (hv : searchQuads k xs es ms q slack = true) : Colorable L := by
  let used := pairBits (es ++ ms)
  let vals := capVector k xs es ms
  let cap := fun i : P => vals[i]
  let C := (quads L).image encode
  have hcap (i : P) : ∃ t ≤ 1, cap i = deg (quads L) i + 2*t := by
    obtain ⟨t,ht,he,hslack⟩ := hc i
    exact ⟨t,ht,by simp only [cap,vals,capVector_get,boundAt]; omega⟩
  have heL (p : P × P) (hp : p ∈ es ++ ms) : pairBlock p ∈ L ∧ (pairBlock p).card = 2 := by
    have hh : pairBlock p ∈ E2 L := he ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hp,rfl⟩)
    exact mem_filter.mp hh
  have hqL (b : Block) (hb : b ∈ quads L) : b ∈ L ∧ b.card = 4 := mem_filter.mp hb
  have ha (b : Block) (hb : b ∈ quads L) : admissible used cap (encode b) = true := by
    simp only [admissible,Bool.and_eq_true,beq_iff_eq]
    refine ⟨⟨by rw [decode_encode]; exact (hqL b hb).2,?_⟩,
      compat_of_unused (fun i j hij hi hj => ?_)⟩
    · apply List.all_eq_true.mpr
      intro i _
      cases ht : (encode b).testBit i.val
      · simp
      · obtain ⟨j,hjb,heij⟩ := (encode_bit _ _).mp ht
        have hi : i ∈ b := (Fin.ext heij : j = i) ▸ hjb
        have hpos : 0 < deg (quads L) i :=
          card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hi⟩⟩
        obtain ⟨t,_,hit⟩ := hcap i
        simp [ht,show 0 < cap i by omega]
    · rw [decode_encode] at hi hj
      apply Bool.eq_false_iff.mpr
      intro hact
      obtain ⟨p,hp,hpEq⟩ := (active_pairBits (es++ms) i j).mp hact
      have hl := heL p hp
      have hsub : pairBlock p ⊆ b := hpEq.symm ▸ insert_subset hi (singleton_subset_iff.mpr hj)
      have heq := two_force h hl.1 (hqL b hb).1 hl.2 (subset_refl _) hsub
      have hx := (hqL b hb).2
      rw [← heq,hl.2] at hx
      contradiction
  let pool := quadPool cap q
  have poolNodup : pool.Nodup := by
    by_cases hq1 : q = 1 <;> simp [pool,quadPool,hq1,quadIds_nodup]
  have hp (b : Block) (hb : b ∈ quads L) : encode b ∈ pool := by
    by_cases hq1 : q = 1
    · have hqc : (quads L).card = 1 := hq.trans hq1
      have hqb : quads L = {b} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr hb) (by simp [hqc])).symm
      have hB : b = oddQuad cap := by
        ext i
        obtain ⟨t,_,hit⟩ := hcap i
        simp only [oddQuad,mem_filter,mem_univ,true_and]
        by_cases hi : i ∈ b
        · have hdeg : deg (quads L) i = 1 := by simp [hqb,deg,inc,Finset.filter_singleton,hi]
          have hmod : cap i % 2 = 1 := by omega
          simp [hi,hmod]
        · have hdeg : deg (quads L) i = 0 := by simp [hqb,deg,inc,Finset.filter_singleton,hi]
          have hmod : cap i % 2 ≠ 1 := by omega
          simp [hi,hmod]
      simp [pool,quadPool,hq1,hB]
    · simp only [pool,quadPool,hq1,if_false]
      exact (quadId_iff (encode_lt b)).mpr (by rw [decode_encode]; exact (hqL b hb).2)
  let ids := pool.filter (admissible used cap)
  let qs := ids.filter fun m => decide (m ∈ C)
  have hs (m : Nat) (hm : m ∈ C) : m ∈ ids := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
    exact List.mem_filter.mpr ⟨hp b hb,ha b hb⟩
  have hnd := (poolNodup.filter (admissible used cap)).filter (fun m => decide (m ∈ C))
  have hset : qs.toFinset = C := card_list_select ids C (poolNodup.filter _) hs
  have hlen : qs.length = q := by
    rw [← List.toFinset_card_of_nodup hnd,hset,card_image_of_injective _ encode_inj,hq]
  have hmem : qs ∈ chooseRows q ids := by
    rw [← hlen]
    exact chooseRows_filter _ _
  have hex (m : Nat) : m ∈ qs ↔ m ∈ C := by rw [← hset,List.mem_toFinset]
  have hqs (m : Nat) (hm : m ∈ qs) : decode m ∈ L ∧ (decode m).card = 4 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (hex m |>.mp hm)
    rw [decode_encode]
    exact hqL b hb
  have hdecode : (qs.map decode).Nodup := by
    apply hnd.map_on
    intro a ha b hb heq
    obtain ⟨u,_,rfl⟩ := mem_image.mp (hex a |>.mp ha)
    obtain ⟨v,_,rfl⟩ := mem_image.mp (hex b |>.mp hb)
    simpa only [decode_encode] using congrArg encode heq
  have hQn (i : P) : quadN qs i = deg (quads L) i := by
    unfold quadN deg inc
    rw [← List.toFinset_card_of_nodup (hnd.filter _),List.toFinset_filter,hset]
    apply card_bij (fun m _ => decode m)
    · intro m hm
      obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_filter.mp hm).1
      simp only [decode_encode,mem_filter,hb,true_and]
      have hi : i ∈ decode (encode b) := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2⟩
      rwa [decode_encode] at hi
    · intro a ha b hb heq
      obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
      obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
      simpa only [decode_encode] using congrArg encode heq
    · intro b hb
      obtain ⟨hb,hi⟩ := mem_filter.mp hb
      exact ⟨encode b,mem_filter.mpr ⟨mem_image.mpr ⟨_,hb,rfl⟩,(encode_bit _ _).mpr ⟨i,hi,rfl⟩⟩,
        decode_encode _⟩
  have hgood : quadDegreeOK cap qs = true := by
    apply List.all_eq_true.mpr
    intro i _
    simp only [decide_eq_true_eq,hQn]
    obtain ⟨t,ht,he⟩ := hcap i
    omega
  have hno : (points.any fun i => decide (2 * degAt k xs i + eN ms i > 11 + eN es i) ||
      decide (q + slack < cap i)) = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp he
    obtain ⟨t,ht,hit,hslack⟩ := hc i
    have hcapE : cap i = deg (quads L) i + 2*t := by
      simp only [cap,vals,capVector_get,boundAt]
      omega
    have hNd : deg (quads L) i ≤ q := (card_le_card (filter_subset _ _)).trans_eq hq
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hi
    rcases hi with hi | hi <;> omega
  have hQuadDeg : (∑ i : P, deg (quads L) i) = 4*q := by
    rw [E19FourHighPairs.incident_sum]
    simp only [inter_univ]
    rw [sum_congr rfl (fun b hb => (hqL b hb).2),sum_const,smul_eq_mul,hq,Nat.mul_comm]
  have hOdd : (points.filter fun i => cap i % 2 == 1).length =
      ∑ i : P, deg (quads L) i % 2 := by
    rw [← List.toFinset_card_of_nodup ((by decide : points.Nodup).filter _),
      List.toFinset_filter,show points.toFinset = (univ : Block) by decide,card_filter]
    apply sum_congr rfl
    intro i _
    obtain ⟨t,ht,he⟩ := hcap i
    have hh : cap i % 2 = deg (quads L) i % 2 := by omega
    have hh2 : deg (quads L) i % 2 < 2 := Nat.mod_lt _ (by decide)
    simp only [hh,beq_iff_eq]
    split <;> omega
  have hDual : (∑ i : P, deg (quads L) i * (deg (quads L) i - 1)) ≤ q*(q-1) := by
    rw [← hq]
    apply E19FourHighQuad.dual_count
    exact fun a ha b hb hn => h.linear a (hqL a ha).1 b (hqL b hb).1 hn
  have hdNat (d : Nat) : d ≤ d % 2 + d*(d-1) := by
    by_cases hd : 2 ≤ d
    · have hh := Nat.le_mul_of_pos_right d (show 0 < d-1 by omega)
      omega
    · interval_cases d <;> decide
  have hIneq := sum_le_sum (s := (univ : Block)) (fun i _ => hdNat (deg (quads L) i))
  rw [sum_add_distrib,hQuadDeg,← hOdd] at hIneq
  have hpar : ¬ (points.filter fun i => cap i % 2 == 1).length + q*(q-1) < 4*q :=
    Nat.not_lt_of_ge (hIneq.trans (Nat.add_le_add_left hDual _))
  have hsGuard : ((points.any fun i => decide (2*degAt k xs i + eN ms i > 11 + eN es i) ||
      decide (q+slack < cap i)) || (decide ((points.filter fun i => cap i % 2 == 1).length +
        q*(q-1) < 4*q))) = false := by simp [hno,hpar]
  change (if ((points.any fun i => decide (2*degAt k xs i + eN ms i > 11 + eN es i) ||
      decide (q+slack < cap i)) || (decide ((points.filter fun i => cap i % 2 == 1).length +
        q*(q-1) < 4*q))) = true then true else (fitRows q used (quadChoices used cap q)).all _) = true at hv
  rw [if_neg (by simp [hsGuard]),quadChoices_eq] at hv
  change (fitRows q used (ids.map fun m => (m,blockBits m))).all _ = true at hv
  have hfit := quadsFit_of_blocks h (es++ms) qs heL hqs hdecode
  have hh := List.all_eq_true.mp hv qs (mem_fitRows hmem hfit)
  change (if quadDegreeOK cap qs then _ else true) = true at hh
  simp only [hgood,if_true] at hh
  apply triSearch_sound h hh
  apply initial qs (es++ms) h hsize
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hb
      exact (hqs m hm).1
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
      exact (heL p hp).1
  · intro b hb hnot
    obtain ⟨hlo,hhi⟩ := hsize b hb
    rcases (show b.card = 2 ∨ b.card = 4 by omega) with h2 | h4
    · have hbE : b ∈ edgeSet (es++ms) := by rw [he]; exact mem_filter.mpr ⟨hb,h2⟩
      exact List.mem_append_right _ (List.mem_toFinset.mp hbE)
    · have hbq : b ∈ quads L := mem_filter.mpr ⟨hb,h4⟩
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨encode b,(hex _).mpr (mem_image.mpr ⟨_,hbq,rfl⟩),decode_encode _⟩)

private lemma sortedKey (f : P → Nat) (xs : List P) :
    ((xs.mergeSort fun a b => decide (f a ≤ f b)).map f).Pairwise (· ≤ ·) := by
  apply List.pairwise_map.mpr
  have h := List.pairwise_mergeSort
    (le := fun a b : P => decide (f a ≤ f b))
    (by intro a b c hab hbc; simp_all; omega)
    (by intro a b; simp; omega) xs
  exact h.imp (fun hh => of_decide_eq_true hh)

private lemma pointCount (f : P → Bool) :
    (points.filter f).length = (univ.filter fun i => f i = true).card := by
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter f (by decide : points.Nodup)),
    List.toFinset_filter]
  congr 1

private lemma transportCount (e : P ≃ P) (f : P → Bool) :
    (points.filter fun i => f (e i)).length = (univ.filter fun i => f i = true).card := by
  rw [pointCount]
  refine card_bij (fun i _ => e i) ?_ (fun i _ j _ he => e.injective he) ?_
  · simp
  · intro j hj
    refine ⟨e.symm j, ?_, by simp⟩
    simpa using hj

private def renamed (e : P ≃ P) (L : Space) : Space :=
  L.map (Finset.mapEmbedding e.symm.toEmbedding).toEmbedding

private lemma rename_mem (e : P ≃ P) (L : Space) (b : Block) :
    b ∈ renamed e L ↔ b.map e.toEmbedding ∈ L := by
  unfold renamed
  rw [mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    change a.map e.symm.toEmbedding = b at he
    rw [← he, map_map]
    simpa using ha
  · intro h
    refine ⟨b.map e.toEmbedding,h,?_⟩
    change (b.map e.toEmbedding).map e.symm.toEmbedding = b
    simp [map_map]

private lemma rename_geometry (e : P ≃ P) {L : Space} (h : Frame L) :
    Geometry (renamed e L) := by
  refine ⟨?_,?_⟩
  · intro a ha b hb hne
    have hl := Frame.linear h _ ((rename_mem e L a).mp ha) _
      ((rename_mem e L b).mp hb) (fun he => hne (map_injective _ he))
    rwa [← map_inter,card_map] at hl
  · intro i j hij
    obtain ⟨b,hb,hi,hj⟩ := Frame.cover h (e i) (e j) (fun he => hij (e.injective he))
    refine ⟨b.map e.symm.toEmbedding, (rename_mem e L _).mpr ?_,?_,?_⟩
    · simpa [map_map] using hb
    · simpa [mem_map_equiv] using hi
    · simpa [mem_map_equiv] using hj

private lemma rename_color (e : P ≃ P) {L : Space} (hc : Colorable (renamed e L)) :
    Colorable L := by
  obtain ⟨c,hc⟩ := hc
  refine ⟨fun b => c (b.map e.symm.toEmbedding),?_⟩
  intro a ha b hb hn hi
  obtain ⟨z,hz⟩ := hi
  apply hc
  · exact (rename_mem e L _).mpr (by simpa [map_map] using ha)
  · exact (rename_mem e L _).mpr (by simpa [map_map] using hb)
  · exact fun he => hn (map_injective _ he)
  · exact ⟨e.symm z,mem_inter.mpr ⟨by simpa [mem_map_equiv] using (mem_inter.mp hz).1,
      by simpa [mem_map_equiv] using (mem_inter.mp hz).2⟩⟩



private def natCode {n : Nat} (f : Fin n → Bool) : Nat :=
  (univ.filter fun i => f i = true).fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private lemma natCode_bit {n : Nat} (f : Fin n → Bool) (j : Fin n) :
    (natCode f).testBit j.val = f j := by
  have hb (A : Finset (Fin n)) (k : Nat) :
      (A.fold (fun a b : Nat => a ||| b) 0 (fun i : Fin n => 2^i.val)).testBit k = true ↔
        ∃ i ∈ A, i.val = k := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
      simp
  apply Bool.eq_iff_iff.mpr
  rw [natCode,hb]
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨i,hi,he⟩ => Fin.ext he ▸ hi,fun hj => ⟨j,hj,rfl⟩⟩

private lemma natCode_lt {n : Nat} (f : Fin n → Bool) : natCode f < 2^n := by
  have h (A : Finset (Fin n)) :
      A.fold (fun a b : Nat => a ||| b) 0 (fun i : Fin n => 2^i.val) < 2^n := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha]
      exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) ih
  exact h _

private def hiCast (i : Fin 4) : P := i.castLE (by decide)

private def loCast (i : Fin 8) : P := i.natAdd 4

private def lows : List (Fin 8) := List.finRange 8

private lemma split_points : points = highs.map hiCast ++ lows.map loCast := by decide

private lemma hcode_symm (i j : Fin 4) : hcode i j = hcode j i := by
  simp [hcode,min_comm,max_comm]

private lemma hcode_lt (i j : Fin 4) : hcode i j < 6 := by decide +revert

private lemma hcode_inj (i j a b : Fin 4) (hi : i < j) (ha : a < b)
    (he : hcode i j = hcode a b) : i = a ∧ j = b := by decide +revert

private def lowEdges : List (Fin 8 × Fin 8) :=
  lows.flatMap fun i => (lows.filter fun j => i < j).map fun j => (i,j)

private lemma edges_split : edges.Perm
    ((highEdges.map fun (i,j) => (hiCast i,hiCast j)) ++
      (lows.flatMap fun j => highs.map fun i => (hiCast i,loCast j)) ++
      (lowEdges.map fun (i,j) => (loCast i,loCast j))) := by decide

private lemma map_fin_range {n : Nat} {α : Type} (f : Fin n → α) :
    (List.finRange n).map f = List.ofFn f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_finRange,List.getElem_ofFn]

private lemma list_lowRows (xs : List Nat) (hl : xs.length = 8) :
    lows.map (fun j => lowRow xs (loCast j)) = xs := by
  unfold lows
  rw [map_fin_range]
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    simp only [lowRow,loCast,Fin.val_natAdd,Fin.val_mk,Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem h2,Option.getD_some]

private lemma rowN_count (r : Nat) (xs : List Nat) (hl : xs.length = 8) :
    (ePairs r xs).length = innerN r + (xs.map rowN).sum := by
  have hh : (highEdges.map (fun (i,j) => (hiCast i,hiCast j))).filter
      (fun p => adjAt r xs p.1 p.2) =
      (highEdges.filter fun (i,j) => innerAt r i j).map
        (fun (i,j) => (hiCast i,hiCast j)) := by
    rw [List.filter_map]
    congr 1
  have hlw : (lowEdges.map (fun (i,j) => (loCast i,loCast j))).filter
      (fun p => adjAt r xs p.1 p.2) = [] := by
    rw [List.filter_map]
    simp [Function.comp_def,adjAt,loCast,Nat.not_lt.mpr (Nat.le_add_right 4 _)]
  have hmid (j : Fin 8) :
      ((highs.map fun i => (hiCast i,loCast j)).filter (fun p => adjAt r xs p.1 p.2)).length =
        rowN (lowRow xs (loCast j)) := by
    rw [List.filter_map,List.length_map]
    unfold rowN
    apply congrArg List.length
    apply List.filter_congr
    intro i _
    simp [Function.comp_def,adjAt,hiCast,i.isLt,loCast,Nat.not_lt.mpr (Nat.le_add_right 4 _)]
  unfold ePairs
  rw [(edges_split.filter (fun p => adjAt r xs p.1 p.2)).length_eq]
  simp only [List.filter_append,List.filter_flatMap,List.length_append,List.length_flatMap,
    hh,hlw,List.length_map,hmid,innerN,List.length_nil,Nat.add_zero,Nat.add_right_inj]
  simpa only [List.map_map,Function.comp_def] using
    congrArg (fun ys => (ys.map rowN).sum) (list_lowRows xs hl)

private lemma edgeProfile {S : Space} (e : P ≃ P) (r : Nat) (xs : List Nat)
    (ha : ∀ i j, adjAt r xs i j = decide (e j ∈ neighbors S (e i))) :
    ePairs r xs = edges.filter (fun p => decide (pairBlock p ∈ E2 (renamed e S))) := by
  unfold ePairs
  apply List.filter_congr
  intro p hp
  obtain ⟨i,j⟩ := p
  have hij := ne_of_lt (edge_mem.mp hp)
  have heij : e i ≠ e j := fun he => hij (e.injective he)
  rw [ha]
  simp [neighbors,E2,pairBlock,card_pair hij,rename_mem,map_insert,map_singleton,heij.symm,card_pair heij]

private lemma eq_renamed_filter (e : P ≃ P) (S : Space) (p : Nat → Prop)
    [DecidablePred p] :
    (renamed e S).filter (fun b => p b.card) = renamed e (S.filter fun b => p b.card) := by
  ext b
  simp [rename_mem,card_map]

private lemma deg_renamed (e : P ≃ P) (S : Space) (i : P) :
    deg (renamed e S) i = deg S (e i) := by
  unfold deg inc
  have h : (renamed e S).filter (fun b => i ∈ b) =
      renamed e (S.filter fun b => e i ∈ b) := by
    ext b
    simp [rename_mem,mem_map_equiv]
  rw [h]
  exact card_map _

private lemma neighbor_card {S : Space} (i : P) :
    (univ.filter fun w => decide (w ∈ neighbors S i) = true).card = deg (E2 S) i := by
  have he : (univ.filter fun w => decide (w ∈ neighbors S i) = true) =
      univ.filter (fun w => w ≠ i ∧ ({i,w} : Block) ∈ E2 S) := by
    ext w
    simp [neighbors]
  rw [he,g2_nbr_card_eq_deg]

private lemma degFromAdj {S : Space} (e : P ≃ P) (r : Nat) (xs : List Nat)
    (ha : ∀ i j, adjAt r xs i j = decide (e j ∈ neighbors S (e i))) (i : P) :
    (points.filter fun j => adjAt r xs i j).length = deg (E2 S) (e i) := by
  rw [show (fun j => adjAt r xs i j) = (fun j => decide (e j ∈ neighbors S (e i))) from
    funext (ha i),transportCount e (fun w => decide (w ∈ neighbors S (e i)))]
  exact neighbor_card (e i)

private lemma high_deg_formula (r : Nat) (xs : List Nat) (hl : xs.length = 8) (i : Fin 4) :
    (points.filter fun j => adjAt r xs (hiCast i) j).length =
      (highs.filter (innerAt r i)).length + (xs.filter fun x => rowAt x i).length := by
  have h := list_lowRows xs hl
  calc
    _ = (highs.filter (innerAt r i)).length +
        (lows.filter fun j => rowAt (lowRow xs (loCast j)) i).length := by
      rw [split_points]
      simp [List.filter_map,adjAt,Function.comp_def,hiCast,loCast,i.isLt,
        Nat.not_lt.mpr (Nat.le_add_right 4 _)]
    _ = _ := by
      conv_rhs => rw [← h,List.filter_map,List.length_map]
      rfl

private lemma common_filter (S : Space) (i j : P) :
    (univ.filter fun w => w ∈ neighbors S i ∧ w ∈ neighbors S j ∧
        deg S w < 26-(deg S i+deg S j)) =
      (neighbors S i ∩ neighbors S j).filter (fun w => deg S w < 26-(deg S i+deg S j)) := by
  ext w
  simp [and_assoc]

private lemma commonOK_of_view {L S : Space} (hc : CriticalCore L S)
    (e : P ≃ P) (k r : Nat) (xs : List Nat)
    (ha : ∀ i j, adjAt r xs i j = decide (e j ∈ neighbors S (e i)))
    (hd : ∀ i, degAt k xs i = deg S (e i)) : commonOK k r xs = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i,j⟩ hp
  have hh := List.mem_filter.mp hp
  have hij : i ≠ j := ne_of_lt (edge_mem.mp hh.1)
  have hmem := of_decide_eq_true ((ha i j).symm.trans hh.2)
  have hEdge := (mem_filter.mp (mem_filter.mp hmem).2.2).1
  have h := E19H4CommonKempe.common_bound hc (fun he => hij (e.injective he)) hEdge
  show decide (_ ≤ _) = true
  apply decide_eq_true
  simp only [ha,hd,← Bool.decide_and]
  rw [transportCount e (fun w => decide ((w ∈ neighbors S (e i) ∧
    w ∈ neighbors S (e j)) ∧ deg S w < 26-(deg S (e i)+deg S (e j))))]
  simp only [decide_eq_true_eq,and_assoc,common_filter]
  exact h

private lemma fullSum (f : P → Nat) :
    (points.map f).sum = ∑ i : P, f i := by
  rw [show points.map f = List.ofFn f by apply map_fin_range,List.sum_ofFn]

private lemma highSum (f : Fin 4 → Nat) :
    (highs.map f).sum = ∑ i : Fin 4, f i := by
  rw [show highs.map f = List.ofFn f by apply map_fin_range,List.sum_ofFn]

private lemma renamed_volume (e : P ≃ P) (S : Space) : volume (renamed e S) = volume S := by
  unfold volume renamed
  rw [sum_map]
  simp [card_map]

private lemma sum_equiv (e : P ≃ P) (f : P → Nat) :
    (∑ i : P, f (e i)) = ∑ i : P, f i := by
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma low_cover {L S : Space} (hc : CriticalCore L S) {v : P}
    (hv : v ∉ highPoints S) : neighbors S v ⊆ highPoints S := by
  intro w hw
  obtain ⟨a,ha,ham⟩ := CriticalCore.vertex_cover hc _ (mem_filter.mp hw).2.2
  rcases mem_insert.mp ham with rfl | he
  · exact (hv ha).elim
  · exact mem_singleton.mp he ▸ ha

private def UniformEight (S : Space) (H : Block) (n : Nat) : Prop :=
  ∀ v ∈ H, deg S v = 8 ∧ (neighbors S v ∩ H).card = n

private lemma preferredPair (S : Space) (H : Block) (hH : H.card = 4) :
    ∃ T ⊆ H, ((UniformEight S H 1 ∨ UniformEight S H 2) → T.card = 2) ∧
      (¬ (UniformEight S H 1 ∨ UniformEight S H 2) → T = ∅) ∧
      (UniformEight S H 2 → ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∉ neighbors S x) ∧
      (UniformEight S H 1 → ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∈ neighbors S x) := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < H.card)
  by_cases hu : UniformEight S H 2
  · have hc : (H.erase x).card = 3 := by rw [card_erase_of_mem hx,hH]
    have ht := (hu x hx).2
    have hn : ¬ H.erase x ⊆ neighbors S x ∩ H := by
      intro hs
      have := card_le_card hs
      omega
    obtain ⟨y,hy,hyn⟩ := not_subset.mp hn
    have hyH := mem_of_mem_erase hy
    have hyx := (mem_erase.mp hy).1
    have hyN : y ∉ neighbors S x := fun hn => hyn (mem_inter.mpr ⟨hn,hyH⟩)
    refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hyH),fun _ => card_pair hyx.symm,fun hn => (hn (Or.inr hu)).elim,?_,?_⟩
    · intro _ a ha b hb hab
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · contradiction
      · exact hyN
      · exact fun hn => hyN (E19FourHighPairs.neigh_sym hn)
      · contradiction
    · intro h
      have h1 := (h x hx).2
      omega
  · by_cases h1 : UniformEight S H 1
    · have ht := (h1 x hx).2
      obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (neighbors S x ∩ H).card)
      obtain ⟨hyN,hyH⟩ := mem_inter.mp hy
      have hyx := (mem_filter.mp hyN).2.1
      refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hyH),fun _ => card_pair hyx.symm,fun hn => (hn (Or.inl h1)).elim,?_,?_⟩
      · exact fun h => (hu h).elim
      · intro _ a ha b hb hab
        simp only [mem_insert,mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · contradiction
        · exact hyN
        · exact E19FourHighPairs.neigh_sym hyN
        · contradiction
    · exact ⟨∅,empty_subset _,fun h => (h.elim h1 hu).elim,fun _ => rfl,by simp,by simp⟩

private def NineCycle (S : Space) (H : Block) : Prop :=
  ∃ z ∈ H, deg S z = 9 ∧ ∀ v ∈ H, (neighbors S v ∩ H).card = 2 ∧
    (v ≠ z → deg S v = 8)

private lemma oppositeNine (S : Space) (H : Block) (hH : H.card = 4) :
    ∃ F : Block, (¬ NineCycle S H → F = ∅) ∧
      (NineCycle S H → ∀ z ∈ H, deg S z = 9 →
        ∃ x ∈ H, F = {x} ∧ deg S x = 8 ∧ x ∉ neighbors S z) := by
  by_cases h : NineCycle S H
  · obtain ⟨z,hz,hzd,hrest⟩ := h
    have h2 := (hrest z hz).1
    have h3 : (H.erase z).card = 3 := by rw [card_erase_of_mem hz,hH]
    have hn : ¬ H.erase z ⊆ neighbors S z ∩ H := by
      intro hh
      have := card_le_card hh
      omega
    obtain ⟨x,hx,hn⟩ := not_subset.mp hn
    obtain ⟨hxz,hxH⟩ := mem_erase.mp hx
    refine ⟨{x},fun hn => (hn ⟨z,hz,hzd,hrest⟩).elim,?_⟩
    intro _ w hw hwd
    have hwz : w = z := by
      by_contra hne
      have := (hrest w hw).2 hne
      omega
    rw [hwz]
    exact ⟨x,hxH,rfl,(hrest x hxH).2 hxz,fun h => hn (mem_inter.mpr ⟨h,hxH⟩)⟩
  · exact ⟨∅,fun _ => rfl,fun hp => (h hp).elim⟩

private lemma onlyCycle (r : Fin 64) :
    (∀ i : Fin 4, (highs.filter (innerAt r.val i)).length = 2) →
    r.val = 30 ∨ r.val = 45 ∨ r.val = 51 := by decide +revert

private lemma onlyMatching (r : Fin 64) :
    (∀ i : Fin 4, (highs.filter (innerAt r.val i)).length = 1) →
    r.val = 12 ∨ r.val = 18 ∨ r.val = 33 := by decide +revert

set_option maxHeartbeats 4000000 in
private lemma profile_of_core {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hfour : (highPoints S).card = 4) (hSum : (∑ v ∈ highPoints S, deg S v) ≤ 34)
    (hvLo : 77 ≤ volume S) (hvHi : volume S ≤ 82)
    (he : (E2 S).card ≤ 18) (heLo : 16 ≤ (E2 S).card) :
    ∃ (e : P ≃ P) (k r : Nat) (xs : List Nat), k < 4 ∧ r < 64 ∧
      xs ∈ profiles k r ∧
      (∀ i, degAt k xs i = deg S (e i)) ∧
      ePairs r xs = edges.filter (fun p => decide (pairBlock p ∈ E2 (renamed e S))) := by
  let H := highPoints S
  let W : Block := univ \ H
  obtain ⟨T,hTH,hTC,hTE,hTN,hTY⟩ := preferredPair S H hfour
  obtain ⟨F,hFE,hFO⟩ := oppositeNine S H hfour
  let rawKey (v : P) := 16*deg S v + (neighbors S v ∩ H).card
  let key (v : P) := 32*rawKey v + (if v ∈ T ∪ F then 0 else 16) + (neighbors S v).card
  have hNeighbor12 (v : P) : (neighbors S v).card ≤ 12 :=
    (card_le_univ _).trans_eq (Fintype.card_fin 12)
  let score (v : P) : Nat := ∑ w : P, if w ∈ neighbors S v then weight (deg S w) else 0
  let sortKey (v : P) := 4096*key v + score v
  have hScoreMax (v : P) : score v ≤ 3072 := by
    calc
      _ ≤ ∑ _ : P, (256 : Nat) := by
        apply sum_le_sum
        intro w _
        unfold weight
        split <;> repeat first | split | omega
      _ = _ := by simp
  let hs := H.toList.mergeSort fun a b => decide (sortKey a ≤ sortKey b)
  have hp : hs.Perm H.toList := List.mergeSort_perm _ _
  have hhs : hs.length = 4 := by rw [hp.length_eq,length_toList,hfour]
  have hH (x : P) : x ∈ hs ↔ x ∈ H := hp.mem_iff.trans mem_toList
  let high (i : Fin 4) := hs[i.val]'(by rw [hhs]; exact i.isLt)
  have hhigh (i : Fin 4) : high i ∈ H := (hH _).mp (List.getElem_mem _)
  have hhigh_inj : Function.Injective high := by
    intro i j heq
    have hn := hp.nodup_iff.mpr (nodup_toList H)
    exact Fin.ext (hn.getElem_inj_iff.mp heq)
  have hHsurj (x : P) (hx : x ∈ H) : ∃ i, high i = x := by
    obtain ⟨j,hj,hx⟩ := List.mem_iff_getElem.mp ((hH x).mpr hx)
    exact ⟨⟨j,hhs ▸ hj⟩,hx⟩
  have hSortFull : Monotone (fun i => sortKey (high i)) := by
    have hm := List.pairwise_mergeSort
      (le := fun a b : P => decide (sortKey a ≤ sortKey b))
      (by intro a b c; simp; omega) (by intro a b; simp; omega) H.toList
    have hm' : hs.Pairwise (fun a b => sortKey a ≤ sortKey b) :=
      hm.imp fun hh => of_decide_eq_true hh
    intro i j hij
    rcases lt_or_eq_of_le hij with hh | rfl
    · exact List.pairwise_iff_getElem.mp hm' _ _ _ _ hh
    · rfl
  have hSortMono : Monotone (fun i => key (high i)) := by
    intro i j hij
    have hh := hSortFull hij
    have hm := hScoreMax (high j)
    change 4096*key (high i) + score (high i) ≤ 4096*key (high j) + score (high j) at hh
    change key (high i) ≤ key (high j)
    omega
  have hKeyMono : Monotone (fun i => rawKey (high i)) := by
    intro i j hij
    have hh : key (high i) ≤ key (high j) := hSortMono hij
    have hn := hNeighbor12 (high j)
    dsimp only [key] at hh
    change rawKey (high i) ≤ rawKey (high j)
    split at hh <;> split at hh <;> omega
  have hMono : Monotone (fun i => deg S (high i)) := by
    intro i j hij
    have hh : rawKey (high i) ≤ rawKey (high j) := hKeyMono hij
    have hcap : (neighbors S (high j) ∩ H).card ≤ 12 :=
      (card_le_univ _).trans_eq (Fintype.card_fin 12)
    dsimp only [rawKey] at hh
    change deg S (high i) ≤ deg S (high j)
    omega
  have hDhi (i : Fin 4) : 8 ≤ deg S (high i) ∧ deg S (high i) ≤ 10 :=
    ⟨(mem_filter.mp (hhigh i)).2,CriticalCore.degree_le hc _⟩
  have hDsum : (∑ i : Fin 4, deg S (high i)) ≤ 34 := by
    have hEq : univ.image high = H := by
      ext v
      exact ⟨fun hv => by obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact hhigh i,
        fun hv => by obtain ⟨i,rfl⟩ := hHsurj _ hv; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    rw [← sum_image (fun i _ j _ he => hhigh_inj he),hEq]
    exact hSum
  have h0 := (hDhi 0).1
  have h1 : deg S (high 0) ≤ deg S (high 1) := hMono (by decide)
  have h2 : deg S (high 1) ≤ deg S (high 2) := hMono (by decide)
  have h3 : deg S (high 2) ≤ deg S (high 3) := hMono (by decide)
  have htop := (hDhi 3).2
  rw [Fin.sum_univ_four] at hDsum
  obtain ⟨k,hk,hkD⟩ : ∃ k < 4, ∀ i : Fin 4, highD k i = deg S (high i) := by
    have hh : deg S (high 0) = 8 ∧ deg S (high 1) = 8 := by omega
    have hpatt : (deg S (high 2) = 8 ∧ deg S (high 3) = 8) ∨
        (deg S (high 2) = 8 ∧ deg S (high 3) = 9) ∨
        (deg S (high 2) = 8 ∧ deg S (high 3) = 10) ∨
        (deg S (high 2) = 9 ∧ deg S (high 3) = 9) := by omega
    rcases hpatt with h | h | h | h
    · refine ⟨0,by decide,?_⟩; intro i; fin_cases i <;> first | exact hh.1.symm | exact hh.2.symm | exact h.1.symm | exact h.2.symm
    · refine ⟨1,by decide,?_⟩; intro i; fin_cases i <;> first | exact hh.1.symm | exact hh.2.symm | exact h.1.symm | exact h.2.symm
    · refine ⟨2,by decide,?_⟩; intro i; fin_cases i <;> first | exact hh.1.symm | exact hh.2.symm | exact h.1.symm | exact h.2.symm
    · refine ⟨3,by decide,?_⟩; intro i; fin_cases i <;> first | exact hh.1.symm | exact hh.2.symm | exact h.1.symm | exact h.2.symm
  let code (w : P) :=
    8 * natCode (fun i : Fin 4 => decide (w ∈ neighbors S (high i))) + deg S w
  let ws := W.toList.mergeSort fun a b => decide (code b ≤ code a)
  have wp : ws.Perm W.toList := List.mergeSort_perm _ _
  have hws : ws.length = 8 := by
    rw [wp.length_eq,length_toList,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,hfour]
  have hW (x : P) : x ∈ ws ↔ x ∉ H := by
    rw [wp.mem_iff,mem_toList,mem_sdiff]
    simp
  let low (i : Fin 8) := ws[i.val]'(by rw [hws]; exact i.isLt)
  have hlow (i : Fin 8) : low i ∉ H := (hW _).mp (List.getElem_mem _)
  have hlow_deg (i : Fin 8) : deg S (low i) < 8 := by
    by_contra! hh
    exact hlow i (mem_filter.mpr ⟨mem_univ _,hh⟩)
  let xs := ws.map code
  have hxs : xs.length = 8 := by simp [xs,hws]
  have hrow (j : Fin 8) : lowRow xs (loCast j) = code (low j) := by
    simp [lowRow,loCast,xs,low,List.getElem?_eq_getElem (show j.val < ws.length by omega)]
  have hrowD (i : Fin 8) : rowD (code (low i)) = deg S (low i) := by
    simp [rowD,code,Nat.add_mod,Nat.mod_eq_of_lt (hlow_deg i)]
  have hrowA (j : Fin 8) (i : Fin 4) :
      rowAt (code (low j)) i = decide (low j ∈ neighbors S (high i)) := by
    have hh : code (low j) / 8 =
        natCode (fun i : Fin 4 => decide (low j ∈ neighbors S (high i))) := by
      unfold code
      have := hlow_deg j
      omega
    rw [rowAt,hh,natCode_bit]
  let rs (a : Fin 6) := decide (∃ i j : Fin 4, i < j ∧ hcode i j = a.val ∧
    high j ∈ neighbors S (high i))
  let r := natCode rs
  have hr : r < 64 := natCode_lt rs
  have hinner (i j : Fin 4) : innerAt r i j = decide (high j ∈ neighbors S (high i)) := by
    by_cases he : i = j
    · subst j
      simp [innerAt,neighbors]
    have hb := natCode_bit rs (⟨hcode i j,hcode_lt i j⟩ : Fin 6)
    change r.testBit (hcode i j) = _ at hb
    rw [innerAt,hb]
    rw [show (i != j) = true from bne_iff_ne.mpr he,Bool.true_and,decide_eq_decide]
    dsimp only [rs]
    constructor
    · rintro ⟨a,b,hab,ha,hN⟩
      rcases lt_or_gt_of_ne he with hij | hji
      · obtain ⟨rfl,rfl⟩ := hcode_inj _ _ _ _ hab hij ha
        exact hN
      · rw [hcode_symm i j] at ha
        obtain ⟨rfl,rfl⟩ := hcode_inj _ _ _ _ hab hji ha
        exact E19FourHighPairs.neigh_sym hN
    · intro hN
      rcases lt_or_gt_of_ne he with hij | hji
      · exact ⟨i,j,hij,rfl,hN⟩
      · exact ⟨j,i,hji,hcode_symm _ _,E19FourHighPairs.neigh_sym hN⟩
  let order := hs ++ ws
  have hLen : order.length = 12 := by simp [order,hhs,hws]
  have hnd : order.Nodup := by
    apply List.nodup_append.mpr
    exact ⟨hp.nodup_iff.mpr (nodup_toList _),wp.nodup_iff.mpr (nodup_toList _),
      fun i hi j hj he => (hW j).mp hj (he ▸ (hH i).mp hi)⟩
  let label (i : P) := order[i.val]'(by rw [hLen]; exact i.isLt)
  have hli : Function.Injective label := fun _ _ he => Fin.ext (hnd.getElem_inj_iff.mp he)
  let e : P ≃ P := Equiv.ofBijective label ⟨hli,Finite.surjective_of_injective hli⟩
  have ehi (i : Fin 4) : e (hiCast i) = high i := by
    change (hs ++ ws)[i.val]'(by simp [hhs,hws]; exact lt_trans i.isLt (by decide)) = _
    rw [List.getElem_append_left (by omega)]
  have elo (i : Fin 8) : e (loCast i) = low i := by
    change (hs ++ ws)[4+i.val]'(by simp [hhs,hws]; have := i.isLt; omega) = _
    rw [List.getElem_append_right (by omega)]
    simp [hhs,low]
  have hsplit (i : P) : (∃ j, i = hiCast j) ∨ ∃ j, i = loCast j := by
    by_cases hi : i.val < 4
    · exact Or.inl ⟨⟨i.val,hi⟩,rfl⟩
    · exact Or.inr ⟨⟨i.val-4,by have := i.isLt; omega⟩,Fin.ext (by
        simp [loCast]; omega)⟩
  have hi_lt (i : Fin 4) : (hiCast i).val < 4 := i.isLt
  have lo_ge (i : Fin 8) : ¬ (loCast i).val < 4 := Nat.not_lt.mpr (Nat.le_add_right 4 _)
  have hd (i : P) : degAt k xs i = deg S (e i) := by
    rcases hsplit i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [ehi]; simpa [degAt,hiCast,j.isLt] using hkD j
    · rw [elo,degAt,dif_neg (lo_ge j),hrow]; exact hrowD j
  have ha (i j : P) : adjAt r xs i j = decide (e j ∈ neighbors S (e i)) := by
    rcases hsplit i with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
      rcases hsplit j with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · rw [ehi,ehi]; simpa [adjAt,hiCast,a.isLt,b.isLt] using hinner a b
    · rw [ehi,elo,adjAt,dif_pos (hi_lt a),dif_neg (lo_ge b),hrow]
      exact hrowA b a
    · rw [ehi,elo,adjAt,dif_neg (lo_ge a),dif_pos (hi_lt b),hrow]
      change rowAt (code (low a)) b = decide (high b ∈ neighbors S (low a))
      exact (hrowA a b).trans (decide_eq_decide.mpr ⟨E19FourHighPairs.neigh_sym,E19FourHighPairs.neigh_sym⟩)
    · have hn : low b ∉ neighbors S (low a) := fun hh =>
        hlow b (low_cover hc (hlow a) hh)
      rw [elo,elo]
      simp [adjAt,loCast,Nat.not_lt.mpr (Nat.le_add_right 4 _),hn]
  have hEp := edgeProfile e r xs ha
  have hEset : edgeSet (ePairs r xs) = E2 (renamed e S) := by
    rw [hEp]
    exact searchEdges (fun _ h => (mem_filter.mp h).2)
  have hElen : (ePairs r xs).length = (E2 S).card := by
    have hnd : ((ePairs r xs).map pairBlock).Nodup := by
      rw [hEp]
      exact edges_nodup.sublist (List.filter_sublist.map pairBlock)
    rw [← List.length_map (f := pairBlock),← List.toFinset_card_of_nodup hnd,
      show (List.map pairBlock (ePairs r xs)).toFinset = _ from hEset]
    rw [show E2 (renamed e S) = renamed e (E2 S) from eq_renamed_filter e S (· = 2)]
    exact card_map _
  have hWcount (f : P → Bool) (hf : ∀ w, f w = true → w ∈ H) :
      (highs.filter fun i => f (high i)).length = (univ.filter fun w => f w = true).card := by
    rw [show highs = List.finRange 4 from rfl,← List.toFinset_card_of_nodup
      ((by decide : (List.finRange 4).Nodup).filter _),List.toFinset_filter]
    apply card_bij (fun i _ => high i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro i _ j _ he
      exact hhigh_inj he
    · intro w hw
      have hw' := (mem_filter.mp hw).2
      obtain ⟨i,rfl⟩ := hHsurj w (hf w hw')
      exact ⟨i,by simp [hw'],rfl⟩
  have hInside (i : Fin 4) :
      (highs.filter (innerAt r i)).length = (neighbors S (high i) ∩ H).card := by
    have he : (highs.filter (innerAt r i)).length =
        (highs.filter fun j => decide (high j ∈ neighbors S (high i) ∩ H)).length := by
      apply congrArg List.length
      apply List.filter_congr
      intro j _
      simp [hinner,hhigh]
    rw [he,hWcount (fun w => decide (w ∈ neighbors S (high i) ∩ H))
      (fun w hw => (mem_inter.mp (of_decide_eq_true hw)).2)]
    have heq : (univ.filter fun w => decide (w ∈ neighbors S (high i) ∩ H) = true) =
      neighbors S (high i) ∩ H := by ext w; simp
    rw [heq]
  have hRank (i : Fin 4) : highKey k r i = rawKey (high i) := by
    simp only [highKey,rawKey,hkD,hInside]
  have hOrder : highOrderOK k r = true := by
    unfold highOrderOK
    apply List.all_eq_true.mpr
    rintro ⟨i,j⟩ hij
    have hh : i < j := by
      obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hij
      obtain ⟨b,hb,he⟩ := List.mem_map.mp ha
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact of_decide_eq_true (List.mem_filter.mp hb).2
    change decide (highKey k r i ≤ highKey k r j) = true
    exact decide_eq_true (by rw [hRank,hRank]; exact hKeyMono hh.le)
  have favor {i j : Fin 4} (hl : i ≤ j)
      (heq : rawKey (high i) = rawKey (high j)) (hj : high j ∈ T ∪ F) :
      high i ∈ T ∪ F := by
    have hs : key (high i) ≤ key (high j) := hSortMono hl
    have hc := hNeighbor12 (high j)
    by_contra hn
    simp only [key,heq,hn,hj,if_false,if_true,add_zero] at hs
    omega
  have preferFirst {n : Nat} (hU : UniformEight S H n) (hcard : T.card = 2) :
    high 0 ∈ T ∧ high 1 ∈ T := by
    have hFE0 : F = ∅ := hFE fun ⟨z,hz,hd,_⟩ => by have := (hU z hz).1; omega
    have hPrefer {i j : Fin 4} (hl : i ≤ j) (hj : high j ∈ T) : high i ∈ T := by
      have heq : rawKey (high i) = rawKey (high j) := by
        simp only [rawKey,(hU _ (hhigh i)).1,(hU _ (hhigh j)).1,
          (hU _ (hhigh i)).2,(hU _ (hhigh j)).2]
      simpa [hFE0] using favor hl heq (mem_union_left _ hj)
    obtain ⟨a,b,hab,hpair⟩ := card_eq_two.mp hcard
    have ha : a ∈ T := hpair.symm ▸ mem_insert_self a {b}
    have hb : b ∈ T := hpair.symm ▸ mem_insert_of_mem (mem_singleton_self b)
    obtain ⟨i,hi⟩ := hHsurj a (hTH ha)
    obtain ⟨j,hj⟩ := hHsurj b (hTH hb)
    have hhi : high i ∈ T := by rw [hi]; exact ha
    have hhj : high j ∈ T := by rw [hj]; exact hb
    have hi0 : high 0 ∈ T := hPrefer (by omega) hhi
    have hij : i.val ≠ j.val := fun hh =>
      hab (hi.symm.trans ((congrArg high (Fin.ext hh)).trans hj))
    have hl : (1 : Fin 4) ≤ i ∨ (1 : Fin 4) ≤ j := by omega
    exact ⟨hi0,hl.elim (fun h => hPrefer h hhi) (fun h => hPrefer h hhj)⟩
  have allEight {n : Nat} (hk0 : k = 0)
      (hal : ∀ i : Fin 4, (highs.filter (innerAt r i)).length = n) :
      UniformEight S H n := by
    intro v hv
    obtain ⟨i,rfl⟩ := hHsurj v hv
    constructor
    · rw [← hkD,hk0]
      simp [highD]
    · rw [← hInside,hal]
  have hCan : canonicalHigh k r = true := by
    by_cases hk0 : k = 0
    · have hn01 : high 0 ≠ high 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (hhigh_inj h)
      have hbad1 : ¬ (r = 12 ∨ r = 18) := by
        intro hbad
        have hU : UniformEight S H 1 := allEight hk0 (fun i => by
          rcases hbad with hc | hc <;> rw [hc] <;> fin_cases i <;> decide)
        obtain ⟨ha,hb⟩ := preferFirst hU (hTC (Or.inl hU))
        have hfalse : innerAt r 0 1 = false := by
          rcases hbad with hc | hc <;> rw [hc] <;> decide
        have hn := (hinner 0 1).symm.trans hfalse
        exact Bool.eq_false_iff.mp hn (decide_eq_true (hTY hU _ ha _ hb hn01))
      have hbad2 : ¬ (r = 45 ∨ r = 51) := by
        intro hbad
        have hU : UniformEight S H 2 := allEight hk0 (fun i => by
          rcases hbad with hc | hc <;> rw [hc] <;> fin_cases i <;> decide)
        obtain ⟨ha,hb⟩ := preferFirst hU (hTC (Or.inr hU))
        have htrue : innerAt r 0 1 = true := by
          rcases hbad with hc | hc <;> rw [hc] <;> decide
        have hn := of_decide_eq_true ((hinner 0 1).symm.trans htrue)
        exact hTN hU _ ha _ hb hn01 hn
      have hr12 : r ≠ 12 := fun h => hbad1 (Or.inl h)
      have hr18 : r ≠ 18 := fun h => hbad1 (Or.inr h)
      have hr45 : r ≠ 45 := fun h => hbad2 (Or.inl h)
      have hr51 : r ≠ 51 := fun h => hbad2 (Or.inr h)
      simp [canonicalHigh,hk0,hr12,hr18,hr45,hr51]
    · by_cases hk1 : k = 1
      · have hbad : ¬ (r = 30 ∨ r = 45) := by
          intro hbad
          have hAll : ∀ i : Fin 4, (neighbors S (high i) ∩ H).card = 2 := by
            intro i
            rw [← hInside]
            rcases hbad with hh | hh <;> rw [hh] <;> fin_cases i <;> decide
          have highD9 : deg S (high 3) = 9 := by rw [← hkD,hk1]; rfl
          have highD8 {i : Fin 4} (hi : i ≠ 3) : deg S (high i) = 8 := by
            rw [← hkD,hk1]
            fin_cases i <;> first | rfl | contradiction
          have hn : NineCycle S H := by
            refine ⟨high 3,hhigh 3,highD9,?_⟩
            intro v hv
            obtain ⟨i,rfl⟩ := hHsurj v hv
            exact ⟨hAll i,fun hw => highD8 (fun he => hw (congrArg high he))⟩
          have hTE0 : T = ∅ := hTE fun he =>
            (by decide : (9 : Nat) ≠ 8) (highD9.symm.trans
              (he.elim (fun h => (h _ (hhigh 3)).1) (fun h => (h _ (hhigh 3)).1)))
          obtain ⟨x,hxH,hFx,hx8,hxN⟩ := hFO hn (high 3) (hhigh 3) highD9
          obtain ⟨i,hi⟩ := hHsurj x hxH
          have hi8 : deg S (high i) = 8 := by rw [hi]; exact hx8
          have hkEq : rawKey (high 0) = rawKey (high i) := by
            simp [rawKey,highD8 (by decide : (0 : Fin 4) ≠ 3),hi8,hAll]
          have hh : high i ∈ T ∪ F := by simp [hFx,hi]
          have h0 := favor (i := 0) (by omega) hkEq hh
          have hx0 : high 0 = x := by simpa [hTE0,hFx] using h0
          have ha : innerAt r 0 3 = true := by rcases hbad with hh | hh <;> rw [hh] <;> decide
          have hb := E19FourHighPairs.neigh_sym (of_decide_eq_true ((hinner 0 3).symm.trans ha))
          exact hxN (hx0 ▸ hb)
        have h30 : r ≠ 30 := fun h => hbad (Or.inl h)
        have h45 : r ≠ 45 := fun h => hbad (Or.inr h)
        simp [canonicalHigh,hk1,h30,h45]
      · simp [canonicalHigh,hk0,hk1]
  have hrowOK (j : Fin 8) : rowOK k r (code (low j)) = true := by
    have hNdeg : rowN (code (low j)) = deg (E2 S) (low j) := by
      have hrowEq : rowAt (code (low j)) = fun i => decide (low j ∈ neighbors S (high i)) :=
        funext (hrowA j)
      rw [rowN,hrowEq]
      have ht (i : Fin 4) :
          decide (low j ∈ neighbors S (high i)) = decide (high i ∈ neighbors S (low j)) := by
        rw [decide_eq_decide]
        exact ⟨E19FourHighPairs.neigh_sym,E19FourHighPairs.neigh_sym⟩
      simp only [ht]
      rw [hWcount (fun w => decide (w ∈ neighbors S (low j))) (fun w hw =>
        low_cover hc (hlow j) (of_decide_eq_true hw))]
      exact neighbor_card (low j)
    simp only [rowOK,hrowD,hNdeg,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨CriticalCore.two_degree_lower hc _,List.all_eq_true.mpr ?_⟩
    intro i _
    by_cases hN : low j ∈ neighbors S (high i)
    · simp only [hrowA,hN,decide_true,if_true,hkD]
      have hne := (mem_filter.mp hN).2.1.symm
      have hEdge := (mem_filter.mp (mem_filter.mp hN).2.2).1
      have hK := E19H4H1Kempe.kempe_rule1_fin12 L S (Frame.size h) (Frame.linear h) (Frame.cover h)
        (CriticalCore.sub hc) (CriticalCore.uncolorable hc) (CriticalCore.erase_colorable hc) hne hEdge
      change 14 ≤ deg S (high i) + deg S (low j) ∧ _ ∧ _ ∧
        (13-deg S (high i))*(13-deg S (low j)+1) +
        (13-deg S (low j))*(13-deg S (high i)+1) +
        4*(deg S (high i)+deg S (low j)-14) ≤ volume S - 2 ∧ _ at hK
      have hdi := (hDhi i).2
      have hdj := hlow_deg j
      have hKV := hK.2.2.2.1
      have hV : volMin (deg S (high i)) (deg S (low j)) ≤ 82 := by
        unfold volMin
        simpa only [show 13 - deg S (low j) + 1 = 14 - deg S (low j) by omega,
          show 13 - deg S (high i) + 1 = 14 - deg S (high i) by omega] using
          (show 2 + (13-deg S (high i))*(13-deg S (low j)+1) +
            (13-deg S (low j))*(13-deg S (high i)+1) +
            4*(deg S (high i)+deg S (low j)-14) ≤ 82 by omega)
      have hC := E19H4CommonKempe.common_bound hc hne hEdge
      simp only [Bool.and_eq_true,decide_eq_true_eq,hinner,hrowA,hkD,← Bool.decide_and]
      refine ⟨⟨hK.1,hV⟩,?_⟩
      have hF (w : P) (hw : decide (w ∈ neighbors S (high i) ∧
          low j ∈ neighbors S w ∧ deg S w < 26-(deg S (high i)+deg S (low j))) = true) :
          w ∈ H := low_cover hc (hlow j)
            (E19FourHighPairs.neigh_sym (of_decide_eq_true hw).2.1)
      rw [show (fun a : Fin 4 => decide ((high a ∈ neighbors S (high i) ∧
          low j ∈ neighbors S (high a)) ∧
          deg S (high a) < 26-(deg S (high i)+deg S (low j)))) =
          (fun a : Fin 4 => decide (high a ∈ neighbors S (high i) ∧
          low j ∈ neighbors S (high a) ∧
          deg S (high a) < 26-(deg S (high i)+deg S (low j)))) from by
        funext a; simp [and_assoc],hWcount _ hF]
      have hsym (w : P) : low j ∈ neighbors S w ↔ w ∈ neighbors S (low j) :=
        ⟨E19FourHighPairs.neigh_sym,E19FourHighPairs.neigh_sym⟩
      simp only [decide_eq_true_eq,hsym,common_filter]
      exact hC
    · simp [hrowA,hN]
  have hSorted : xs.Pairwise (· ≥ ·) := by
    apply List.pairwise_map.mpr
    have ht := List.pairwise_mergeSort
      (le := fun a b : P => decide (code b ≤ code a))
      (by intro a b c; simp; omega) (by intro a b; simp; omega) W.toList
    exact ht.imp (fun hh => of_decide_eq_true hh)
  have hallow (x : Nat) (hx : x ∈ xs) : x ∈ (List.range 128).filter (rowOK k r) := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hw
    let jj : Fin 8 := ⟨j,by omega⟩
    change low jj = w at he
    rw [← he]
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr ?_,hrowOK jj⟩
    have hM : natCode (fun i : Fin 4 => decide (low jj ∈ neighbors S (high i))) < 16 :=
      natCode_lt _
    have := hlow_deg jj
    unfold code
    omega
  have hTotal : (points.map (degAt k xs)).sum = volume S := by
    rw [fullSum,sum_congr rfl (fun i _ => hd i),sum_equiv,E19FourHighPairs.volume_sum]
  have hTotal' : (points.map (degAt k xs)).sum =
      (highs.map (highD k)).sum + (xs.map rowD).sum := by
    rw [split_points,List.map_append,List.sum_append,List.map_map,List.map_map]
    have hh : (fun i : Fin 4 => degAt k xs (hiCast i)) = highD k := by
      funext i; simp [degAt,hiCast,i.isLt]
    change (highs.map (fun i => degAt k xs (hiCast i))).sum +
      (lows.map (fun j => degAt k xs (loCast j))).sum = _
    rw [hh]
    have hl : lows.map (fun j => degAt k xs (loCast j)) = xs.map rowD := by
      have hh : (fun j => degAt k xs (loCast j)) = fun j => rowD (lowRow xs (loCast j)) := by
        funext j; rw [degAt,dif_neg (lo_ge j)]
      rw [hh]
      simpa only [List.map_map,Function.comp_def] using
        congrArg (List.map rowD) (list_lowRows xs hxs)
    rw [hl]
  have hneed (i : Fin 4) : need k r [] i ≤ (xs.filter fun x => rowAt x i).length := by
    have hn := degFromAdj e r xs ha (hiCast i)
    rw [high_deg_formula r xs hxs i,ehi] at hn
    have ht := CriticalCore.two_degree_lower hc (high i)
    simp [need,hkD]
    omega
  have hPairOrder : highPairsOrdered k r xs = true ∧ weightsOK k r xs = true := by
    by_cases hskip : (k = 0 ∧ (r = 30 ∨ r = 33)) ∨ (k = 1 ∧ r = 51)
    · have hn : k ≠ 3 := by rcases hskip with ⟨hh,_⟩ | ⟨hh,_⟩ <;> omega
      exact ⟨by simp [highPairsOrdered,hskip],by simp [weightsOK,hn]⟩
    · have hEmpty : T = ∅ := hTE fun hUniform => by
        have h8 : deg S (high 3) = 8 :=
          hUniform.elim (fun h => (h _ (hhigh 3)).1) (fun h => (h _ (hhigh 3)).1)
        have hk0 : k = 0 := by
          by_contra hn
          rw [← hkD] at h8
          by_cases ht : k = 2 <;> simp [highD,hn,ht] at h8
        have hnot : r ≠ 12 ∧ r ≠ 18 ∧ r ≠ 45 ∧ r ≠ 51 := by
          simpa [canonicalHigh,hk0,not_or,and_assoc] using hCan
        rcases hUniform with hm | hc
        · have hold : r = 12 ∨ r = 18 ∨ r = 33 :=
            onlyMatching ⟨r,hr⟩ (fun i => (hInside i).trans (hm _ (hhigh i)).2)
          rcases hold with ha | hb | hd
          · exact hnot.1 ha
          · exact hnot.2.1 hb
          · exact hskip (Or.inl ⟨hk0,Or.inr hd⟩)
        · have hold : r = 30 ∨ r = 45 ∨ r = 51 :=
            onlyCycle ⟨r,hr⟩ (fun i => (hInside i).trans (hc _ (hhigh i)).2)
          rcases hold with ha | hb | hd
          · exact hskip (Or.inl ⟨hk0,Or.inl ha⟩)
          · exact hnot.2.2.1 hb
          · exact hnot.2.2.2 hd
      have hFEmpty : F = ∅ := hFE fun ⟨z,hz,hz9,hrest⟩ => by
        have hk0 : k ≠ 0 := by
          intro hk0
          obtain ⟨i,hi⟩ := hHsurj z hz
          have hz8 := hkD i
          simp [highD,hk0,hi] at hz8
          omega
        have hk1 : k = 1 := by
          by_contra hn
          rcases (show k = 2 ∨ k = 3 by omega) with hh | hh
          · have he : deg S (high 3) = 10 := by rw [← hkD,hh]; rfl
            by_cases hne : high 3 = z
            · rw [hne] at he
              omega
            · have := (hrest _ (hhigh 3)).2 hne
              omega
          · have h2 : deg S (high 2) = 9 := by rw [← hkD,hh]; rfl
            have h3 : deg S (high 3) = 9 := by rw [← hkD,hh]; rfl
            have he2 : high 2 = z := by by_contra hn; have := (hrest _ (hhigh 2)).2 hn; omega
            have he3 : high 3 = z := by by_contra hn; have := (hrest _ (hhigh 3)).2 hn; omega
            exact (by decide : (2 : Fin 4) ≠ 3) (hhigh_inj (he2.trans he3.symm))
        have hh := onlyCycle ⟨r,hr⟩ (fun i => (hInside i).trans (hrest _ (hhigh i)).1)
        rcases hh with hr30 | hr45 | hh
        · change r = 30 at hr30
          simp [canonicalHigh,hk1,hr30] at hCan
        · change r = 45 at hr45
          simp [canonicalHigh,hk1,hr45] at hCan
        · exact hskip (Or.inr ⟨hk1,hh⟩)
      have hDegree (i : Fin 4) : highPairDegree r xs i = (neighbors S (high i)).card := by
        have hE := degFromAdj e r xs ha (hiCast i)
        rw [high_deg_formula r xs hxs i,ehi] at hE
        exact hE.trans (show (neighbors S (high i)).card = deg (E2 S) (high i)
          from g2_nbr_card_eq_deg _).symm
      constructor
      swap
      · unfold weightsOK
        split
        · obtain ⟨hk3,hr63,hPair⟩ := ‹k = 3 ∧ r = 63 ∧ _›
          have heRaw : rawKey (high 2) = rawKey (high 3) := by
            rw [← hRank,← hRank,hk3,hr63]
            decide
          have heKey : key (high 2) = key (high 3) := by
            have he : (neighbors S (high 2)).card = (neighbors S (high 3)).card := by
              rw [← hDegree,← hDegree]
              exact hPair
            simp only [key,heRaw,he,hEmpty,hFEmpty,empty_union,notMem_empty,if_false]
          have hscore (i : Fin 4) : profileWeight k r xs i = score (high i) := by
            change (points.map fun j => if adjAt r xs (hiCast i) j then weight (degAt k xs j)
              else 0).sum = score (high i)
            rw [fullSum]
            have he (j : P) : (if adjAt r xs (hiCast i) j then weight (degAt k xs j) else 0) =
                (if e j ∈ neighbors S (high i) then weight (deg S (e j)) else 0) := by
              simp [ha,hd,ehi]
            rw [sum_congr rfl (fun j _ => he j)]
            exact sum_equiv e (fun w => if w ∈ neighbors S (high i) then weight (deg S w) else 0)
          have hh := hSortFull (show (2 : Fin 4) ≤ 3 by decide)
          change 4096*key (high 2) + score (high 2) ≤ 4096*key (high 3) + score (high 3) at hh
          rw [heKey] at hh
          exact decide_eq_true (by rw [hscore,hscore]; omega)
        · rfl
      rw [highPairsOrdered,if_neg hskip]
      apply List.all_eq_true.mpr
      rintro ⟨i,j⟩ hij
      have hh : i < j := by
        obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hij
        obtain ⟨b,hb,he⟩ := List.mem_map.mp ha
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact of_decide_eq_true (List.mem_filter.mp hb).2
      change (if highKey k r i = highKey k r j then _ else true) = true
      split
      · rename_i he
        have hs : key (high i) ≤ key (high j) := hSortMono hh.le
        rw [hRank,hRank] at he
        simp only [key,hEmpty,hFEmpty,empty_union,notMem_empty,if_false,he] at hs
        apply decide_eq_true
        rw [hDegree,hDegree]
        omega
      · rfl
  refine ⟨e,k,r,xs,hk,hr,?_,hd,hEp⟩
  apply List.mem_filter.mpr
  refine ⟨?_,by simp [hElen,heLo,hPairOrder.1,hPairOrder.2,commonOK_of_view hc e k r xs ha hd]⟩
  have hbudget : (xs.map rowN).sum ≤ 18 - innerN r := by
    rw [← hElen,rowN_count r xs hxs] at he
    omega
  have hh := in_buildRows (k := k) (r := r) 127 (18-innerN r)
    (77-(highs.map (highD k)).sum) [] hSorted hallow
    (fun x hx => by have := List.mem_range.mp (List.mem_filter.mp (hallow _ hx)).1; omega)
    hbudget (by omega) hneed
  simpa [profileRows,hOrder,hCan,hxs] using hh

private lemma split_space {L R : Space} (hsub : R ⊆ L) :
    Disjoint R (L \ R) ∧ R ∪ (L \ R) = L :=
  ⟨disjoint_sdiff,union_sdiff_of_subset hsub⟩

private lemma split_volume {L R : Space} (hsub : R ⊆ L) :
    volume L = volume R + volume (L \ R) := by
  have hh := split_space hsub
  unfold volume
  conv_lhs => rw [← hh.2]
  rw [sum_union hh.1]

private lemma split_degree {L R : Space} (hsub : R ⊆ L) (i : P) :
    deg L i = deg R i + deg (L \ R) i := by
  unfold deg inc
  conv_lhs => rw [← (split_space hsub).2]
  rw [filter_union]
  exact card_union_of_disjoint ((split_space hsub).1.mono (filter_subset _ _) (filter_subset _ _))

private lemma split_pairs {L R : Space} (hsub : R ⊆ L) :
    (E2 L).card = (E2 R).card + (E2 (L \ R)).card := by
  unfold E2
  conv_lhs => rw [← (split_space hsub).2]
  rw [filter_union]
  exact card_union_of_disjoint ((split_space hsub).1.mono (filter_subset _ _) (filter_subset _ _))

private lemma part_volume {D : Space} (hsize : ∀ b ∈ D, 2 ≤ b.card) :
    2 * (E2 D).card + 3 * (L3 D).card ≤ volume D := by
  have heq : E2 D ∪ L3 D = D := by
    ext b
    simp only [E2,L3,mem_union,mem_filter]
    refine ⟨fun h => h.elim And.left And.left,fun hb => ?_⟩
    by_cases h2 : b.card = 2
    · exact Or.inl ⟨hb,h2⟩
    · exact Or.inr ⟨hb,by have := hsize b hb; omega⟩
  have hdj : Disjoint (E2 D) (L3 D) := by
    rw [disjoint_left]
    intro b hb hB
    have := (mem_filter.mp hb).2
    have := (mem_filter.mp hB).2
    omega
  have hv : volume D = (∑ b ∈ E2 D, b.card) + ∑ b ∈ L3 D, b.card := by
    unfold volume
    conv_lhs => rw [← heq]
    rw [sum_union hdj]
  have hpair : (∑ b ∈ E2 D, b.card) = 2 * (E2 D).card := by
    have hn (b : Block) (hb : b ∈ E2 D) : b.card = 2 := (mem_filter.mp hb).2
    rw [sum_congr rfl hn,sum_const,smul_eq_mul,Nat.mul_comm]
  have hbig : 3 * (L3 D).card ≤ ∑ b ∈ L3 D, b.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := L3 D)
      (fun b hb => (mem_filter.mp hb).2)
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private lemma searchFrame_sound {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (e : P ≃ P) (k r : Nat) (xs : List Nat)
    (hd : ∀ i, degAt k xs i = deg S (e i))
    (hEp : ePairs r xs = edges.filter (fun p => decide (pairBlock p ∈ E2 (renamed e S))))
    (heL : (E2 L).card = 18) (hqLo : 1 ≤ (quads L).card) (hqHi : (quads L).card ≤ 3)
    (hvolL : volume L + 2*(quads L).card = 84) (hvolS : 77 ≤ volume S)
    (hcheck : searchFrame k r xs = true) : False := by
  let S' := renamed e S
  let L' := renamed e L
  let D := L \ S
  let q := (quads L).card
  let es := ePairs r xs
  let missing := 18-es.length
  let v := (points.map (degAt k xs)).sum
  let slack := missingRoom v missing q
  change volume L + 2*q = 84 at hvolL
  let poss := edges.filter fun p => !(adjAt r xs p.1 p.2)
  let C := E2 (renamed e D)
  let ms := poss.filter fun p => decide (pairBlock p ∈ C)
  have hMC (p : P × P) (hp : p ∈ edges) (hm : pairBlock p ∈ C) : p ∈ poss := by
    have hpa : p ∉ es := by
      intro hh
      rw [show es = ePairs r xs from rfl,hEp] at hh
      have hse := of_decide_eq_true (List.mem_filter.mp hh).2
      have hs := (rename_mem e S _).mp (mem_filter.mp hse).1
      have hD := (rename_mem e D _).mp (mem_filter.mp hm).1
      exact (mem_sdiff.mp hD).2 hs
    apply List.mem_filter.mpr
    exact ⟨hp,by simpa [es,ePairs,hp] using hpa⟩
  have hms : ms = edges.filter fun p => decide (pairBlock p ∈ C) := by
    simp only [ms,poss,List.filter_filter]
    apply List.filter_congr
    intro p hp
    by_cases hh : pairBlock p ∈ C
    · have hA := (List.mem_filter.mp (hMC p hp hh)).2
      simp [hh,show (!adjAt r xs p.1 p.2) = true from hA]
    · simp [hh]
  have hEset : edgeSet es = E2 S' := by
    rw [show es = _ from hEp]
    exact searchEdges (fun _ h => (mem_filter.mp h).2)
  have hMset : edgeSet ms = C := by
    rw [hms]
    exact searchEdges (fun _ h => (mem_filter.mp h).2)
  have hEn : (es.map pairBlock).Nodup := by
    rw [show es = _ from hEp]
    exact edges_nodup.sublist ((List.filter_sublist).map _)
  have hMn : (ms.map pairBlock).Nodup := by
    rw [hms]
    exact edges_nodup.sublist ((List.filter_sublist).map _)
  have hcard (A : Space) : (E2 (renamed e A)).card = (E2 A).card := by
    rw [show E2 (renamed e A) = renamed e (E2 A) from eq_renamed_filter e A (· = 2)]
    exact card_map _
  have hElen : es.length = (E2 S).card := by
    rw [← hcard S,← hEset,edgeSet,List.toFinset_card_of_nodup hEn,List.length_map]
  have hMlen : ms.length = (E2 D).card := by
    rw [← hcard D,← show C = E2 (renamed e D) from rfl,← hMset,edgeSet,
      List.toFinset_card_of_nodup hMn,List.length_map]
  have hParts := split_pairs (CriticalCore.sub hc)
  change (E2 L).card = (E2 S).card + (E2 D).card at hParts
  rw [heL] at hParts
  have hML : ms.length = 18 - es.length := by omega
  have hTot : (points.map (degAt k xs)).sum = volume S := by
    rw [fullSum,sum_congr rfl (fun i _ => hd i),sum_equiv,E19FourHighPairs.volume_sum]
  have hvol : volume L = volume S + volume D := split_volume (CriticalCore.sub hc)
  have hDb := part_volume (fun b hb => Frame.size h b (mem_sdiff.mp hb).1 :
    ∀ b ∈ D, 2 ≤ b.card)
  have hLarge : (L3 D).card ≤ 1 := by omega
  have hqM : q ∈ [1,2,3] := by
    change 1 ≤ q at hqLo
    change q ≤ 3 at hqHi
    interval_cases q <;> simp
  have hguard : volumeOK (points.map (degAt k xs)).sum (18-es.length) q = true := by
    rw [hTot]
    unfold volumeOK
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.or_eq_true]
    refine ⟨⟨hvolS,by omega⟩,?_⟩
    by_cases hb : (L3 D).card = 0
    · left
      have heq : D = E2 D := by
        apply Subset.antisymm
        · intro b hbD
          refine mem_filter.mpr ⟨hbD,?_⟩
          have h2 := Frame.size h b (mem_sdiff.mp hbD).1
          by_contra hn
          have hp : 0 < (L3 D).card := card_pos.mpr ⟨b,mem_filter.mpr ⟨hbD,by omega⟩⟩
          omega
        · exact filter_subset _ _
      have hDvol : volume D = 2*(E2 D).card := by
        have hs : ∑ b ∈ E2 D, b.card = ∑ _ ∈ E2 D, (2 : Nat) :=
          sum_congr rfl (fun b hb => (mem_filter.mp hb).2)
        conv_lhs => rw [volume,heq]
        rw [hs,sum_const,smul_eq_mul,Nat.mul_comm]
      omega
    · right
      omega
  have heDone : edgeSet (es++ms) = E2 L' := by
    change ((es++ms).map pairBlock).toFinset = _
    rw [List.map_append,List.toFinset_append,show (es.map pairBlock).toFinset = _ from hEset,
      show (ms.map pairBlock).toFinset = _ from hMset]
    ext b
    simp only [S',C,L',E2,mem_union,mem_filter,rename_mem,D,mem_sdiff]
    constructor
    · rintro (⟨hb,hcB⟩ | ⟨⟨hb,_⟩,hcB⟩)
      · exact ⟨CriticalCore.sub hc hb,hcB⟩
      · exact ⟨hb,hcB⟩
    · rintro ⟨hb,hcB⟩
      by_cases hs : b.map e.toEmbedding ∈ S
      · exact Or.inl ⟨hs,hcB⟩
      · exact Or.inr ⟨⟨hb,hs⟩,hcB⟩
  have hSize' (b : Block) (hb : b ∈ L') : 2 ≤ b.card ∧ b.card ≤ 4 := by
    have hbl := (rename_mem e L b).mp hb
    simpa using And.intro (Frame.size h _ hbl) (Frame.size_le h _ hbl)
  have hqR : quads L' = renamed e (quads L) := eq_renamed_filter e L (· = 4)
  -- The frame degree identity determines quad incidence up to one absent large block.
  have hArith (i : P) : ∃ t ≤ 1, 11 + eN es i =
      2*degAt k xs i + eN ms i + deg (quads L') i + 2*t ∧ 2*t ≤ slack := by
    have hE : eN es i = deg (E2 S) (e i) := by
      rw [eN_eq es hEn,hEset,show E2 S' = renamed e (E2 S) from eq_renamed_filter e S (· = 2),
        deg_renamed]
    have hM : eN ms i = deg (E2 D) (e i) := by
      rw [eN_eq ms hMn,hMset,show C = renamed e (E2 D) from eq_renamed_filter e D (· = 2),
        deg_renamed]
    have heq := E19FourHighPairs.frame_degree h (e i)
    change 2 * deg L (e i) + deg (quads L) (e i) = 11 + deg (E2 L) (e i) at heq
    have hDdeg := deg_eq_E2_add_L3 (fun b hb => Frame.size h b (mem_sdiff.mp hb).1 :
      ∀ b ∈ D, 2 ≤ b.card) (e i)
    have hDS : deg L (e i) = deg S (e i) + deg D (e i) :=
      split_degree (CriticalCore.sub hc) (e i)
    have hDSL := split_degree (show E2 S ⊆ E2 L from filter_subset_filter _ (CriticalCore.sub hc)) (e i)
    have hdiff : E2 L \ E2 S = E2 D := by
      ext b
      simp only [E2,D,mem_sdiff,mem_filter]
      constructor
      · rintro ⟨⟨hL,h2⟩,hn⟩
        exact ⟨⟨hL,fun hS => hn ⟨hS,h2⟩⟩,h2⟩
      · rintro ⟨⟨hL,hn⟩,h2⟩
        exact ⟨⟨hL,h2⟩,fun hs => hn hs.1⟩
    rw [hdiff] at hDSL
    have hle : deg (L3 D) (e i) ≤ (L3 D).card := card_le_card (filter_subset _ _)
    refine ⟨deg (L3 D) (e i),hle.trans hLarge,?_,?_⟩
    · rw [hE,hM,hd,hqR,deg_renamed]
      omega
    · change 2*deg (L3 D) (e i) ≤ missingRoom (points.map (degAt k xs)).sum (18-es.length) q
      rw [hTot]
      unfold missingRoom
      split <;> omega
  let vals := basicCapVector k xs es
  let cap := fun i : P => vals[i]
  let need := fun i : P => cap i - (q+slack)
  have capDef (i : P) : cap i = 11+eN es i - 2*degAt k xs i := by
    simp only [cap,vals,basicCapVector_get,basicCap]
  have hQcard : (quads L').card = q := by rw [hqR]; exact card_map _
  have hneed (i : P) : need i ≤ eN ms i := by
    have hQD : deg (quads L') i ≤ q := (card_le_card (filter_subset _ _)).trans_eq hQcard
    obtain ⟨t,_,he,hs⟩ := hArith i
    dsimp only [need]
    rw [capDef]
    omega
  have hem (i : P) : eN ms i ≤ missing := by
    change _ ≤ 18-es.length
    rw [← hML]
    exact List.length_filter_le _ _
  have hpossible : (points.any fun i => decide (missing < need i) ||
      decide (11+eN es i < 2*degAt k xs i)) = false := by
    apply Bool.eq_false_iff.mpr
    rintro he
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp he
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hi
    rcases hi with hi | hi
    · exact (not_lt_of_ge ((hneed i).trans (hem i))) hi
    · obtain ⟨t,_,hh,hs⟩ := hArith i
      omega
  have hTouch (p : P × P) (hp : p ∈ ms) (i : P) (hi : touches p i = true) :
      0 < cap i := by
    have hm : p ∈ ms.filter (fun b => touches b i) := List.mem_filter.mpr ⟨hp,hi⟩
    have hPos : 0 < eN ms i := List.length_pos_of_mem hm
    obtain ⟨t,_,hh,hs⟩ := hArith i
    rw [capDef]
    omega
  have hAllow (p : P × P) (hp : p ∈ ms) : missingAllowed cap need missing p = true := by
    simp only [missingAllowed,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨hTouch p hp p.1 ?_, hTouch p hp p.2 ?_⟩,?_⟩
    · rcases p with ⟨a,b⟩; simp [touches]
    · rcases p with ⟨a,b⟩; simp [touches]
    · apply List.all_eq_true.mpr
      intro i _
      by_cases hh : missing = need i
      · have hE : eN ms i = ms.length := by
          rw [hML]
          have hl : missing ≤ eN ms i := by rw [hh]; exact hneed i
          exact le_antisymm (hem i) hl
        have hT : touches p i = true :=
          (List.length_filter_eq_length_iff (p := fun b => touches b i)).mp hE p hp
        simp [hT]
      · simp [hh]
  let better := edges.filter fun p => !(adjAt r xs p.1 p.2) &&
    missingAllowed cap need missing p
  have hmEq : ms = better.filter fun p => decide (pairBlock p ∈ C) := by
    simp only [ms,better,poss,List.filter_filter]
    apply List.filter_congr
    intro p hp
    by_cases hm : pairBlock p ∈ C
    · have hm' : p ∈ ms := List.mem_filter.mpr ⟨hMC p hp hm,decide_eq_true hm⟩
      simp [hm,hAllow p hm']
    · simp [hm]
  have hMm : ms ∈ chooseRows missing better := by
    change ms ∈ chooseRows (18-es.length) better
    rw [← hML,hmEq]
    exact chooseRows_filter _ _
  have hqs : searchQuads k xs es ms q slack = true := by
    change volumeOK v missing q = true at hguard
    have ht := List.all_eq_true.mp hcheck q hqM
    change (if volumeOK v missing q = true then
      if (points.any fun i => decide (missing < need i) ||
          decide (11+eN es i < 2*degAt k xs i)) = true then true
      else (chooseRows missing better).all (fun ms => searchQuads k xs es ms q slack)
      else true) = true at ht
    rw [if_pos hguard,if_neg (by simp [hpossible])] at ht
    exact List.all_eq_true.mp ht _ hMm
  have hCL' := searchQuads_sound (L := L') (rename_geometry e h) hSize'
    hQcard heDone hArith hqs
  obtain ⟨c,hcL⟩ := rename_color e hCL'
  exact CriticalCore.uncolorable hc ⟨c,fun a ha b hb =>
    hcL a (CriticalCore.sub hc ha) b (CriticalCore.sub hc hb)⟩


set_option maxHeartbeats 3000000 in
private theorem close {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hfour : (highPoints S).card = 4)
    (heL : (E2 L).card = 18) (hqLo : 1 ≤ (quads L).card) (hqHi : (quads L).card ≤ 3)
    (hcount : (L3 L).card + (quads L).card = 16)
    (hvL : 77 ≤ volume S) (hvH : volume S ≤ 82)
    (hSum : (∑ v ∈ highPoints S, deg S v) ≤ 34)
    (hcert : ∀ k r, k < 4 → r < 64 → checkSlice k r = true) : False := by
  obtain ⟨hsplit,_,hv⟩ := counts h
  change 2 * volume L + (quads L).card = 3 * L.card + 66 at hv
  have hvolL : volume L + 2*(quads L).card = 84 := by omega
  have hvol := split_volume (CriticalCore.sub hc)
  have hdiff := part_volume (D := L \ S) (fun b hb => Frame.size h b (mem_sdiff.mp hb).1)
  have hparts := split_pairs (CriticalCore.sub hc)
  have heMin : 16 ≤ (E2 S).card := by omega
  have heMax : (E2 S).card ≤ 18 := by omega
  obtain ⟨e,k,r,xs,hk,hr,hxs,hd,he⟩ :=
    profile_of_core h hc hfour hSum hvL hvH heMax heMin
  exact searchFrame_sound h hc e k r xs hd he heL hqLo hqHi hvolL hvL
    (List.all_eq_true.mp (hcert k r hk hr) xs hxs)


private def unpackProfile (n : Nat) : List Nat :=
  (List.range 8).map fun i => (n >>> (7*i)) &&& 127

private def tile0_30_0 : List (List Nat) := [2269530914551799,1706615320868855,2269565274290167,1148063413958647,1711013367379959,2273963320801271,2836913274222583,2269530914551807,1706615320868863,2269565274290175,1148063413958655,1711013367379967,2273963320801279,2836913274222591,2269530914552831,1706615320869887].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile0_30_0OK : tile0_30_0.all (searchFrame 0 30) = true := by decide +kernel
private def tile0_30_1 : List (List Nat) := [2269565274291199,1148063413959679,1711013367380991,2273963320802303,2836913274223615,2269530914814975,1706615321132031,2269565274553343,1148063414221823,1711013367643135,2273963321064447,2836913274485759,2269530981923839,1706615388240895,2269565341662207,1148063481330687].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile0_30_1OK : tile0_30_1.all (searchFrame 0 30) = true := by decide +kernel
private def tile0_30_2 : List (List Nat) := [1711013434751999,2273963388173311,2836913341594623,2269530914553855,1706615320870911,2269565274292223,1148063413960703,1711013367382015,2273963320803327,2836913274224639,2269530914815999,1706615321133055,2269565274554367,1148063414222847,1711013367644159,2273963321065471].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile0_30_2OK : tile0_30_2.all (searchFrame 0 30) = true := by decide +kernel
private def tile0_30_3 : List (List Nat) := [2836913274486783,2269530981924863,1706615388241919,2269565341663231,1148063481331711,1711013434753023,2273963388174335,2836913341595647,2269530914947071,1706615321264127,2269565274685439,1148063414353919,1711013367775231,2273963321196543,2836913274617855,2269530982055935].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile0_30_3OK : tile0_30_3.all (searchFrame 0 30) = true := by decide +kernel
private def tile0_30_4 : List (List Nat) := [1706615388372991,2269565341794303,1148063481462783,1711013434884095,2273963388305407,2836913341726719,2269531015610367,1706615421927423,2269565375348735,1148063515017215,1711013468438527,2273963421859839,2836913375281151,2273963199692799,2836913153114111].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile0_30_4OK : tile0_30_4.all (searchFrame 0 30) = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem partition0_30 : profiles 0 30 = [tile0_30_0,tile0_30_1,tile0_30_2,tile0_30_3,tile0_30_4].flatten :=
  by decide +kernel
private theorem cert0_30 : checkSlice 0 30 = true := by
  rw [checkSlice,partition0_30]
  simp only [List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    tile0_30_0OK, tile0_30_1OK, tile0_30_2OK, tile0_30_3OK, tile0_30_4OK,Bool.true_and]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem cert0_33 : checkSlice 0 33 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem cert0_44 : checkSlice 0 44 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem cert0_48 : checkSlice 0 48 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem cert0_50 : checkSlice 0 50 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem cert0_52 : checkSlice 0 52 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem cert0_56 : checkSlice 0 56 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem cert0_60 : checkSlice 0 60 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem cert0_62 : checkSlice 0 62 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem cert0_63 : checkSlice 0 63 = true := by decide +kernel

private def hard0 : List Nat := [30, 33, 44, 48, 50, 52, 56, 60, 62, 63]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem easy0 : ((List.range 64).filter fun r => !((hard0).contains r)).all
    (checkSlice 0) = true := by decide +kernel

private theorem slice0 (r : Nat) (hr : r < 64) : checkSlice 0 r = true := by
  by_cases hm : r ∈ hard0
  · simp only [hard0,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert0_30
    · exact cert0_33
    · exact cert0_44
    · exact cert0_48
    · exact cert0_50
    · exact cert0_52
    · exact cert0_56
    · exact cert0_60
    · exact cert0_62
    · exact cert0_63
  · exact List.all_eq_true.mp easy0 r (by simp [hr,hm])

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem cert1_43 : checkSlice 1 43 = true := by decide +kernel

private def tile1_51_0 : List (List Nat) := [35745107327148741,35745107327148742,35745107327148870,35745107327165254,35745107329262406,35745107597697862,1704227331635191,1145675424724983,1708625378146295,2271575331567607,587123517814775,1150073471236087,1713023424657399,2275973378078711,2838923331500023,1141277380311031].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_51_0OK : tile1_51_0.all (searchFrame 1 51) = true := by decide +kernel
private def tile1_51_1 : List (List Nat) := [1704227333732343,582725473400823,1145675426822135,1708625380243447,2271575333664759,24173566490615,587123519911927,1150073473333239,1713023426754551,2275973380175863,2838923333597175,1136879602235383,578327695325175,1141277648746487,1704227602167799,19775788414967].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_51_1OK : tile1_51_1.all (searchFrame 1 51) = true := by decide +kernel
private def tile1_51_2 : List (List Nat) := [582725741836279,1145675695257591,1708625648678903,2271575602100215,24173834926071,587123788347383,1150073741768695,1713023695190007,2275973648611319,2838923602032631,1968110121870079,2531060075291391,3094010028712703,1405160168448895,1968110121870207,2531060075291519].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_51_2OK : tile1_51_2.all (searchFrame 1 51) = true := by decide +kernel
private def tile1_51_3 : List (List Nat) := [3094010028712831,842210215043967,1405160168465279,1968110121886591,2531060075307903,3094010028729215,279260263719807,842210217141119,1405160170562431,1968110123983743,2531060077405055,3094010030826367,279260532155263,842210485576575,1405160438997887,1968110392419199].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_51_3OK : tile1_51_3.all (searchFrame 1 51) = true := by decide +kernel
private def tile1_51_4 : List (List Nat) := [2531060345840511,3094010299261823,1706598208371711,2269548161793023,1702234521598975,1143682614688767,1706632568110079,2269582521531391,585130707778559,1148080661199871,1711030614621183,2273980568042495,2836930521463807,1702200430296063,1143648523385855,1706598476807167].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_51_4OK : tile1_51_4.all (searchFrame 1 51) = true := by decide +kernel
private def tile1_51_5 : List (List Nat) := [2269548430228479,1139284836613119,1702234790034431,580732929702911,1143682883124223,1706632836545535,2269582789966847,22181022792703,585130976214015,1148080929635327,1711030883056639,2273980836477951,2836930789899263,2271575331143679,1713023424233471,2275973377654783].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_51_5OK : tile1_51_5.all (searchFrame 1 51) = true := by decide +kernel
private def tile1_51_6 : List (List Nat) := [2838923331076095,1708625377738751,2271575331160063,1150073470828543,1713023424249855,2275973377671167,2838923331092479,1704227333324799,1145675426414591,1708625379835903,2271575333257215,587123519504383,1150073472925695,1713023426347007,2275973379768319,2838923333189631].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_51_6OK : tile1_51_6.all (searchFrame 1 51) = true := by decide +kernel
private def tile1_51_7 : List (List Nat) := [1141277648338943,1704227601760255,582725741428735,1145675694850047,1708625648271359,2271575601692671,24173834518527,587123787939839,1150073741361151,1713023694782463,2275973648203775,2838923601625087,2269582467268607,1711030560358399,2273980513779711,2836930467201023].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_51_7OK : tile1_51_7.all (searchFrame 1 51) = true := by decide +kernel
private def tile1_51_8 : List (List Nat) := [2269548109627391,1706632515944447,2269582469365759,1148080609034239,1711030562455551,2273980515876863,2836930469298175,1706598424641535,2269548378062847,1702234737868799,1143682830958591,1706632784379903,2269582737801215,585130924048383,1148080877469695,1711030830891007].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_51_8OK : tile1_51_8.all (searchFrame 1 51) = true := by decide +kernel
private def tile1_51_9 : List (List Nat) := [2273980784312319,2836930737733631].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_51_9OK : tile1_51_9.all (searchFrame 1 51) = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem partition1_51 : profiles 1 51 = [tile1_51_0,tile1_51_1,tile1_51_2,tile1_51_3,tile1_51_4,tile1_51_5,tile1_51_6,tile1_51_7,tile1_51_8,tile1_51_9].flatten :=
  by decide +kernel
private theorem cert1_51 : checkSlice 1 51 = true := by
  rw [checkSlice,partition1_51]
  simp only [List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    tile1_51_0OK, tile1_51_1OK, tile1_51_2OK, tile1_51_3OK, tile1_51_4OK, tile1_51_5OK, tile1_51_6OK, tile1_51_7OK, tile1_51_8OK, tile1_51_9OK,Bool.true_and]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem cert1_58 : checkSlice 1 58 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem cert1_59 : checkSlice 1 59 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem cert1_60 : checkSlice 1 60 = true := by decide +kernel

private def tile1_62_0 : List (List Nat) := [1968108511257285,2531058464678597,3094008418099909,1405158557835974,1968108511257286,2531058464678598,3094008418099910,842208604414790,1405158557836102,1968108511257414,2531058464678726,3094008418100038,279258651009862,842208604431174,1405158557852486,1968108511273798].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_62_0OK : tile1_62_0.all (searchFrame 1 62) = true := by decide +kernel
private def tile1_62_1 : List (List Nat) := [2531058464695110,3094008418116422,279258653107014,842208606528326,1405158559949638,1968108513370950,2531058466792262,3094008420213574,2271573720523487,1713021813613279,2275971767034591,2838921720455903,1968110121870047,2531060075291359,3094010028712671,1708623767102303].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_62_1OK : tile1_62_1.all (searchFrame 1 62) = true := by decide +kernel
private def tile1_62_2 : List (List Nat) := [2271573720523615,1150071860192095,1713021813613407,2275971767034719,2838921720456031,1405160168448863,1968110121870175,2531060075291487,3094010028712799,1704225720607583,1145673813697375,1708623767118687,2271573720539999,587121906787167,1150071860208479,1713021813629791].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_62_2OK : tile1_62_2.all (searchFrame 1 62) = true := by decide +kernel
private def tile1_62_3 : List (List Nat) := [2275971767051103,2838921720472415,842210215043935,1405160168465247,1968110121886559,2531060075307871,3094010028729183,1141275769283423,1704225722704735,582723862373215,1145673815794527,1708623769215839,2271573722637151,24171955463007,587121908884319,1150071862305631].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_62_3OK : tile1_62_3.all (searchFrame 1 62) = true := by decide +kernel
private def tile1_62_4 : List (List Nat) := [1713021815726943,2275971769148255,2838921722569567,279260263719775,842210217141087,1405160170562399,1968110123983711,2531060077405023,3094010030826335,279260532155231,842210485576543,1405160438997855,1968110392419167,2531060345840479,3094010299261791,1706596542967799].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_62_4OK : tile1_62_4.all (searchFrame 1 62) = true := by decide +kernel
private def tile1_62_5 : List (List Nat) := [2269546496389111,1702232856195063,1143680949284855,1706630902706167,2269580856127479,585129042374647,1148078995795959,1711028949217271,2273978902638583,2836928856059895,1702198498553847,1143646591643639,1706596545064951,2269546498486263,1139282904870903,1702232858292215].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_62_5OK : tile1_62_5.all (searchFrame 1 62) = true := by decide +kernel
private def tile1_62_6 : List (List Nat) := [580730997960695,1143680951382007,1706630904803319,2269580858224631,22179091050487,585129044471799,1148078997893111,1711028951314423,2273978904735735,2836928858157047,1706596542969847,2269546496391159,1702232856197111,1143680949286903,1706630902708215,2269580856129527].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_62_6OK : tile1_62_6.all (searchFrame 1 62) = true := by decide +kernel
private def tile1_62_7 : List (List Nat) := [585129042376695,1148078995798007,1711028949219319,2273978902640631,2836928856061943,1702198498555895,1143646591645687,1706596545066999,2269546498488311,1139282904872951,1702232858294263,580730997962743,1143680951384055,1706630904805367,2269580858226679,22179091052535].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_62_7OK : tile1_62_7.all (searchFrame 1 62) = true := by decide +kernel
private def tile1_62_8 : List (List Nat) := [585129044473847,1148078997895159,1711028951316471,2273978904737783,2836928858159095,2269530713225207,1706581028239351,2269530981660663,1702217341466615,1143665434556407,1706615387977719,2269565341399031,585113527646199,1148063481067511,1711013434488823,2273963387910135].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_62_8OK : tile1_62_8.all (searchFrame 1 62) = true := by decide +kernel
private def tile1_62_9 : List (List Nat) := [2836913341331447,1706598208108535,2269548161529847,1702234521335799,1143682614425591,1706632567846903,2269582521268215,585130707515383,1148080660936695,1711030614358007,2273980567779319,2836930521200631,1702200430032887,1143648523122679,1706598476543991,2269548429965303].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_62_9OK : tile1_62_9.all (searchFrame 1 62) = true := by decide +kernel
private def tile1_62_10 : List (List Nat) := [1139284836349943,1702234789771255,580732929439735,1143682882861047,1706632836282359,2269582789703671,22181022529527,585130975950839,1148080929372151,1711030882793463,2273980836214775,2836930789636087].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_62_10OK : tile1_62_10.all (searchFrame 1 62) = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem partition1_62 : profiles 1 62 = [tile1_62_0,tile1_62_1,tile1_62_2,tile1_62_3,tile1_62_4,tile1_62_5,tile1_62_6,tile1_62_7,tile1_62_8,tile1_62_9,tile1_62_10].flatten :=
  by decide +kernel
private theorem cert1_62 : checkSlice 1 62 = true := by
  rw [checkSlice,partition1_62]
  simp only [List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    tile1_62_0OK, tile1_62_1OK, tile1_62_2OK, tile1_62_3OK, tile1_62_4OK, tile1_62_5OK, tile1_62_6OK, tile1_62_7OK, tile1_62_8OK, tile1_62_9OK, tile1_62_10OK,Bool.true_and]

private def tile1_63_0 : List (List Nat) := [2838921720455877,3094010028712645,35745313485578949,2275971767034566,2838921720455878,2531060075291334,3094010028712646,35745313485578950,2271573720523590,1713021813613382,2275971767034694,2838921720456006,1968110121870150,2531060075291462,3094010028712774,35745313485579078].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_63_0OK : tile1_63_0.all (searchFrame 1 63) = true := by decide +kernel
private def tile1_63_1 : List (List Nat) := [1708623767118662,2271573720539974,1150071860208454,1713021813629766,2275971767051078,2838921720472390,1405160168465222,1968110121886534,2531060075307846,3094010028729158,35745313485595462,1704225722704710,1145673815794502,1708623769215814,2271573722637126,587121908884294].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_63_1OK : tile1_63_1.all (searchFrame 1 63) = true := by decide +kernel
private def tile1_63_2 : List (List Nat) := [1150071862305606,1713021815726918,2275971769148230,2838921722569542,842210217141062,1405160170562374,1968110123983686,2531060077404998,3094010030826310,35745313487692614,279260532155206,842210485576518,1405160438997830,1968110392419142,2531060345840454,3094010299261766].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_63_2OK : tile1_63_2.all (searchFrame 1 63) = true := by decide +kernel
private def tile1_63_3 : List (List Nat) := [35745313756128070,35745348115866438,2269580855703543,1711028948793335,2273978902214647,2836928855635959,2271575331141623,1713023424231415,2275973377652727,2838923331074039,2269546495981559,1706630902298615,2269580855719927,1148078995388407,1711028948809719,2273978902231031].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_63_3OK : tile1_63_3.all (searchFrame 1 63) = true := by decide +kernel
private def tile1_63_4 : List (List Nat) := [2836928855652343,1708625377736695,2271575331158007,1150073470826487,1713023424247799,2275973377669111,2838923331090423,1706596544657399,2269546498078711,1702232857884663,1143680950974455,1706630904395767,2269580857817079,585129044064247,1148078997485559,1711028950906871].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_63_4OK : tile1_63_4.all (searchFrame 1 63) = true := by decide +kernel
private def tile1_63_5 : List (List Nat) := [2273978904328183,2836928857749495,1704227333322743,1145675426412535,1708625379833847,2271575333255159,587123519502327,1150073472923639,1713023426344951,2275973379766263,2838923333187575,1141277648336887,1704227601758199,582725741426679,1145675694847991,1708625648269303].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_63_5OK : tile1_63_5.all (searchFrame 1 63) = true := by decide +kernel
private def tile1_63_6 : List (List Nat) := [2271575601690615,24173834516471,587123787937783,1150073741359095,1713023694780407,2275973648201719,2838923601623031,2269565286873079,1711013379962871,2273963333384183,2836913286805495,2269582466742263,1711030559832055,2273980513253367,2836930466674679,2271781489997815].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_63_6OK : tile1_63_6.all (searchFrame 1 63) = true := by decide +kernel
private def tile1_63_7 : List (List Nat) := [1713229583087607,2276179536508919,2839129489930231,2269530929231863,1706615335548919,2269565288970231,1148063428638711,1711013382060023,2273963335481335,2836913288902647,2269548109101047,1706632515418103,2269582468839415,1148080608507895,1711030561929207,2273980515350519].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_63_7OK : tile1_63_7.all (searchFrame 1 63) = true := by decide +kernel
private def tile1_63_8 : List (List Nat) := [2836930468771831,1708831538673655,2271781492094967,1150279631763447,1713229585184759,2276179538606071,2839129492027383,1706598424115191,2269548377536503,1702234737342455,1143682830432247,1706632783853559,2269582737274871,585130923522039,1148080876943351,1711030830364663].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_63_8OK : tile1_63_8.all (searchFrame 1 63) = true := by decide +kernel
private def tile1_63_9 : List (List Nat) := [2273980783785975,2836930737207287,1704433760598007,1145881853687799,1708831807109111,2271781760530423,587329946777591,1150279900198903,1713229853620215,2276179807041527,2839129760462839,1141518166915063,1704468120336375,582966260004855,1145916213426167,1708866166847479].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_63_9OK : tile1_63_9.all (searchFrame 1 63) = true := by decide +kernel
private def tile1_63_10 : List (List Nat) := [2271816120268791,24414353094647,587364306515959,1150314259937271,1713264213358583,2276214166779895,2839164120201207,2269530713488375,1706581028502519,2269530981923831,1702217341729783,1143665434819575,1706615388240887,2269565341662199,585113527909367,1148063481330679].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_63_10OK : tile1_63_10.all (searchFrame 1 63) = true := by decide +kernel
private def tile1_63_11 : List (List Nat) := [1711013434751991,2273963388173303,2836913341594615,2269530747042807,1706581062056951,2269531015478263,1702217375284215,1143665468374007,1706615421795319,2269565375216631,585113561463799,1148063514885111,1711013468306423,2273963421727735,2836913375149047].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile1_63_11OK : tile1_63_11.all (searchFrame 1 63) = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem partition1_63 : profiles 1 63 = [tile1_63_0,tile1_63_1,tile1_63_2,tile1_63_3,tile1_63_4,tile1_63_5,tile1_63_6,tile1_63_7,tile1_63_8,tile1_63_9,tile1_63_10,tile1_63_11].flatten :=
  by decide +kernel
private theorem cert1_63 : checkSlice 1 63 = true := by
  rw [checkSlice,partition1_63]
  simp only [List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    tile1_63_0OK, tile1_63_1OK, tile1_63_2OK, tile1_63_3OK, tile1_63_4OK, tile1_63_5OK, tile1_63_6OK, tile1_63_7OK, tile1_63_8OK, tile1_63_9OK, tile1_63_10OK, tile1_63_11OK,Bool.true_and]

private def hard1 : List Nat := [43, 51, 58, 59, 60, 62, 63]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem easy1 : ((List.range 64).filter fun r => !((hard1).contains r)).all
    (checkSlice 1) = true := by decide +kernel

private theorem slice1 (r : Nat) (hr : r < 64) : checkSlice 1 r = true := by
  by_cases hm : r ∈ hard1
  · simp only [hard1,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert1_43
    · exact cert1_51
    · exact cert1_58
    · exact cert1_59
    · exact cert1_60
    · exact cert1_62
    · exact cert1_63
  · exact List.all_eq_true.mp easy1 r (by simp [hr,hm])

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem cert2_63 : checkSlice 2 63 = true := by decide +kernel

private def hard2 : List Nat := [63]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem easy2 : ((List.range 64).filter fun r => !((hard2).contains r)).all
    (checkSlice 2) = true := by decide +kernel

private theorem slice2 (r : Nat) (hr : r < 64) : checkSlice 2 r = true := by
  by_cases hm : r ∈ hard2
  · simp only [hard2,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl
    · exact cert2_63
  · exact List.all_eq_true.mp easy2 r (by simp [hr,hm])

private def tile3_63_0 : List (List Nat) := [20993164365095647,20993164365095775,20993198724834143,20993164365112159,20993198724850527,20997596771361631,20993164367209311,20993198726947679,20997596773458783,21560546726880095,20993157385777119,20993157654212575,20993192013950943,20997590060462047,21560540013883359,20993157385793503].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_0OK : tile3_63_0.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_1 : List (List Nat) := [20993157654228959,20993192013967327,20997590060478431,21560540013899743,20993157387890655,20993157656326111,20993192016064479,20997590062575583,21560540015996895,1852865948774374,2415815902195686,2978765855616998,1289915995369446,1852865948790758,2415815902212070,2978765855633382].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_1OK : tile3_63_1.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_2 : List (List Nat) := [727000401686502,1289950355107814,1852900308529126,2415850261950438,2978800215371750,726966044045286,1289915997466598,1852865950887910,2415815904309222,2978765857730534,164050450362342,727000403783654,1289950357204966,1852900310626278,2415850264047590,2978800217468902].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_2OK : tile3_63_2.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_3 : List (List Nat) := [168448496873446,731398450294758,1294348403716070,1857298357137382,2420248310558694,2983198263980006,1852858969878502,2415808923299814,2978758876721126,1289909284892646,1852859238313958,2415809191735270,2978759145156582,726993691209702,1289943644631014,1852893598052326].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_3OK : tile3_63_3.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_4 : List (List Nat) := [2415843551473638,2978793504894950,168441784299494,731391737720806,1294341691142118,1857291644563430,2420241597984742,2983191551406054,1289909018554342,1852858971975654,2415808925396966,2978758878818278,726959333568486,1289909286989798,1852859240411110,2415809193832422].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_4OK : tile3_63_4.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_5 : List (List Nat) := [2978759147253734,164043739885542,726993693306854,1289943646728166,1852893600149478,2415843553570790,2978793506992102,168441786396646,731391739817958,1294341693239270,1857291646660582,2420241600081894,2983191553503206,1707730414334822,2270680367756134,1149178507424614].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_5OK : tile3_63_5.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_6 : List (List Nat) := [1712128460845926,2275078414267238,2838028367688550,1703332369920870,1144780463010662,1707730416431974,2270680369853286,586228556100454,1149178509521766,1712128462943078,2275078416364390,2838028369785702,1140416776237926,1703366729659238,581864869327718,1144814822749030].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_6OK : tile3_63_6.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_7 : List (List Nat) := [1707764776170342,2270714729591654,23312962417510,586262915838822,1149212869260134,1712162822681446,2275112776102758,2838062729524070,1707723489538918,2270673442960230,1149171582628710,1712121536050022,2275071489471334,2838021442892646,1703325711463270,1144773804553062].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_7OK : tile3_63_7.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_8 : List (List Nat) := [1707723757974374,2270673711395686,586221897642854,1149171851064166,1712121804485478,2275071757906790,2838021711328102,1140410117780326,1703360071201638,581858210870118,1144808164291430,1707758117712742,2270708071134054,23306303959910,586256257381222,1149206210802534].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_8OK : tile3_63_8.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_9 : List (List Nat) := [1712156164223846,2275106117645158,2838056071066470,1706596597609318,2269546551030630,1702232910836582,1143681003926374,1706630957347686,2269580910768998,585129097016166,1148079050437478,1711029003858790,2273978957280102,2836928910701414,1707723435014135,2270673388435447].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_9OK : tile3_63_9.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_10 : List (List Nat) := [1149171528103927,1712121481525239,2275071434946551,2838021388367863,1703325656938487,1144773750028279,1707723703449591,2270673656870903,586221843118071,1149171796539383,1712121749960695,2275071703382007,2838021656803319,1140410063255543,1703360016676855,581858156345335].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_10OK : tile3_63_10.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_11 : List (List Nat) := [1144808109766647,1707758063187959,2270708016609271,23306249435127,586256202856439,1149206156277751,1712156109699063,2275106063120375,2838056016541687,1703325390600183,1144773483689975,1707723437111287,2270673390532599,586221576779767,1149171530201079,1712121483622391].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_11OK : tile3_63_11.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_12 : List (List Nat) := [2275071437043703,2838021390465015,1140375705614327,1703325659035639,581823798704119,1144773752125431,1707723705546743,2270673658968055,23271891793911,586221845215223,1149171798636535,1712121752057847,2275071705479159,2838021658900471,1136012018841591,577460111931383].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_12OK : tile3_63_12.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_13 : List (List Nat) := [1140410065352695,1703360018774007,18908205021175,581858158442487,1144808111863799,1707758065285111,2270708018706423,23306251532279,586256204953591,1149206158374903,1712156111796215,2275106065217527,2838056018638839,1706589618288631,2269539571709943,1702225931515895].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_13OK : tile3_63_13.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_14 : List (List Nat) := [1143674024605687,1706623978026999,2269573931448311,585122117695479,1148072071116791,1711022024538103,2273971977959415,2836921931380727,1702191840212983,1143639933302775,1706589886724087,2269539840145399,1139276246530039,1702226199951351,580724339619831,1143674293041143].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_14OK : tile3_63_14.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_15 : List (List Nat) := [1706624246462455,2269574199883767,22172432709623,585122386130935,1148072339552247,1711022292973559,2273972246394871,2836922199816183,1706580793621495,2269530747042807,1702183015545847,1143631108635639,1706581062056951,2269531015478263,1139267421862903,1702217375284215].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_15OK : tile3_63_15.all (searchFrame 3 63) = true := by decide +kernel
private def tile3_63_16 : List (List Nat) := [580715514952695,1143665468374007,1706615421795319,2269565375216631,22163608042487,585113561463799,1148063514885111,1711013468306423,2273963421727735,2836913375149047].map unpackProfile
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem tile3_63_16OK : tile3_63_16.all (searchFrame 3 63) = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem partition3_63 : profiles 3 63 = [tile3_63_0,tile3_63_1,tile3_63_2,tile3_63_3,tile3_63_4,tile3_63_5,tile3_63_6,tile3_63_7,tile3_63_8,tile3_63_9,tile3_63_10,tile3_63_11,tile3_63_12,tile3_63_13,tile3_63_14,tile3_63_15,tile3_63_16].flatten :=
  by decide +kernel
private theorem cert3_63 : checkSlice 3 63 = true := by
  rw [checkSlice,partition3_63]
  simp only [List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    tile3_63_0OK, tile3_63_1OK, tile3_63_2OK, tile3_63_3OK, tile3_63_4OK, tile3_63_5OK, tile3_63_6OK, tile3_63_7OK, tile3_63_8OK, tile3_63_9OK, tile3_63_10OK, tile3_63_11OK, tile3_63_12OK, tile3_63_13OK, tile3_63_14OK, tile3_63_15OK, tile3_63_16OK,Bool.true_and]

private def hard3 : List Nat := [63]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem easy3 : ((List.range 64).filter fun r => !((hard3).contains r)).all
    (checkSlice 3) = true := by decide +kernel

private theorem slice3 (r : Nat) (hr : r < 64) : checkSlice 3 r = true := by
  by_cases hm : r ∈ hard3
  · simp only [hard3,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl
    · exact cert3_63
  · exact List.all_eq_true.mp easy3 r (by simp [hr,hm])

private theorem checked (k r : Nat) (hk : k < 4) (hr : r < 64) :
    checkSlice k r = true := by
  interval_cases k
  · exact slice0 r hr
  · exact slice1 r hr
  · exact slice2 r hr
  · exact slice3 r hr
end E19Eighteen

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro L S h he hqlo hqhi hlarge hvlo hvhi hsum
  exact E19Eighteen.close (Obstruction.frame h) (Obstruction.core h) (Obstruction.four h)
    he hqlo hqhi hlarge hvlo hvhi hsum E19Eighteen.checked
