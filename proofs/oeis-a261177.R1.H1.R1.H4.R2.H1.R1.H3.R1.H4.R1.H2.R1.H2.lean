import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1
/- Credit: @damred with OpenAI. Original 9 × 9 Delacorte board and unrestricted unmarked labels; one registered far corner geometry obligation. -/
section
namespace ElevenPhysicalPinsNearBoard
section
section
namespace RealNineGridDual
open Finset
abbrev Cell := Fin 81
abbrev Board := Equiv.Perm Cell
def x (s : Cell) : ℤ := 2 * ((s.val / 9 : ℕ) : ℤ) - 8
def y (s : Cell) : ℤ := 2 * ((s.val % 9 : ℕ) : ℤ) - 8
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def mass (i : Cell) : ℤ := ∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0
def moment (i s : Cell) : ℤ := mass i * (x s ^ 2 + y s ^ 2)
def scatter (d : ℕ) (q : Board) : ℤ := (d.totient : ℤ) *
  ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)
def original (q : Board) : ℤ := (∑ i, moment i (q i)) - ∑ d ∈ Icc 1 40, scatter d q
abbrev Wage := ℕ → Cell → Cell → ℤ
def prize (scale : ℤ) (w : Wage) (i s : Cell) : ℤ :=
  scale * moment i s + ∑ d ∈ Icc 1 40, w d i s
def bank (scale : ℤ) (w : Wage) (q : Board) (d : ℕ) : ℤ :=
  scale * scatter d q + ∑ i, w d i (q i)

theorem exactPayroll (q : Board) (scale : ℤ) (w : Wage) :
    scale * original q = (∑ i, prize scale w i (q i)) - ∑ d ∈ Icc 1 40, bank scale w q d := by
  simp only [original, prize, bank, mul_sub, Finset.mul_sum, Finset.sum_add_distrib]
  have swap : (∑ i : Cell, ∑ d ∈ Icc 1 40, w d i (q i)) =
    ∑ d ∈ Icc 1 40, ∑ i : Cell, w d i (q i) := Finset.sum_comm
  rw [swap]
  abel

/-- All 81 row and seat prices enter exactly once. An arbitrary proposed nonoptimal dual
or a nonsharp physical invoice is sound as long as its actual inequalities are checked. -/
theorem wholeOriginalBoardCeiling (q : Board) (scale : ℤ) (w : Wage)
    (allowed : Cell → Cell → Prop) (held : ∀ i, allowed i (q i))
    (rows cols : Cell → ℤ) (lo : ℕ → ℤ)
    (priceCheck : ∀ i s, allowed i s → prize scale w i s ≤ rows i + cols s)
    (billCheck : ∀ d ∈ Icc 1 40, lo d ≤ bank scale w q d) :
    scale * original q ≤ ((∑ i, rows i) + ∑ s, cols s) - ∑ d ∈ Icc 1 40, lo d := by
  rw [exactPayroll]
  have rp := Finset.sum_le_sum (s := (univ : Finset Cell)) (fun i _ => priceCheck i (q i) (held i))
  rw [Finset.sum_add_distrib, Equiv.sum_comp q cols] at rp
  exact sub_le_sub rp (Finset.sum_le_sum billCheck)

/-- The scaled bound is enough even if it is not precisely a multiple of the scale.
This is used on the centered objective, whose integral quarter is the pairwise score. -/
theorem upperFromScaledPhysicalGrid (q : Board) (scale cap score : ℤ)
    (positive : 0 < scale) (four : original q = 4 * score)
    (paid : scale * original q ≤ cap) (bound : cap < scale * 1195460) :
    original q ≤ 1195456 := by
  have sm : original q < 1195460 := by
    by_contra hn
    have v : 0 ≤ original q - 1195460 := by omega
    nlinarith only [mul_nonneg (le_of_lt positive) v, paid, bound]
  omega

end RealNineGridDual
end

section
namespace RealPhysicalNineAxis
open Finset
abbrev Table := Array (Array ℤ)
def get (a : Table) (j c : ℕ) : ℤ := ((a[j]?.getD #[])[c]?).getD 0
def arcCheck (n : ℕ) (rows pot : Table) : Bool :=
 (List.range n).all fun j => (List.range (8*j+1)).all fun z =>
   (List.range 9).all fun c => decide (get pot (j+1) (z+c) ≤ get pot j z + get rows j c)
def tax (rate shift : ℤ) (z : ℕ) : ℤ := rate*(shift+2*(z:ℤ))^2
def endCheck (n : ℕ) (rate shift floor : ℤ) (pot : Table) : Bool :=
 (List.range (8*n+1)).all fun z => decide (floor ≤ tax rate shift z + get pot n z - get pot 0 0)
def paid (n : ℕ) (rate shift floor : ℤ) (rows pot : Table) : Bool :=
 arcCheck n rows pot && endCheck n rate shift floor pot

/-- Only reachable coordinate totals have to be checked. For any actual eight-grid positions,
all individual powers and all terms in its physical one-coordinate bill are paid. -/
theorem valid (n : ℕ) (rate shift floor : ℤ) (rows pot : Table)
    (cert : paid n rate shift floor rows pot = true) (cs : ℕ → Fin 9) :
    floor ≤ tax rate shift (∑ j ∈ range n, (cs j).val) + ∑ j ∈ range n, get rows j (cs j).val := by
  have pair : arcCheck n rows pot = true ∧ endCheck n rate shift floor pot = true := by simpa [paid] using cert
  obtain ⟨stepOK, endOK⟩ := pair
  let z (j : ℕ) : ℕ := ∑ k ∈ range j, (cs k).val
  have zs (j : ℕ) : z (j+1) = z j + (cs j).val := Finset.sum_range_succ _ _
  have small (j : ℕ) : z j ≤ 8*j := by
    induction j with
    | zero => simp [z]
    | succ j ih =>
      rw [zs]
      have h := (cs j).isLt
      omega
  have inv : ∀ j ≤ n, get pot j (z j) ≤ get pot 0 0 + ∑ k ∈ range j, get rows k (cs k).val := by
    intro j
    induction j with
    | zero => intro _; simp [z]
    | succ j ih =>
      intro h
      have old := ih (by omega)
      have entry := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp stepOK j
        (List.mem_range.mpr (by omega))) (z j) (List.mem_range.mpr (by have := small j; omega)))
        (cs j).val (List.mem_range.mpr (cs j).isLt)
      have hnext : get pot (j+1) (z j+(cs j).val) ≤ get pot j (z j) + get rows j (cs j).val :=
        of_decide_eq_true entry
      rw [zs, Finset.sum_range_succ]
      linarith only [old, hnext]
  have term := List.all_eq_true.mp endOK (z n) (List.mem_range.mpr (by have := small n; omega))
  have floor' : floor ≤ tax rate shift (z n) + get pot n (z n) - get pot 0 0 := of_decide_eq_true term
  change floor ≤ tax rate shift (z n) + _
  linarith only [floor', inv n le_rfl]
end RealPhysicalNineAxis
end

section
namespace RealNineGridDual.SharedBank
open Finset
def signed (a : Bool) (s : Cell) : ℤ := if a then y s else x s
def coordinate (a : Bool) (s : Cell) : Fin 9 :=
 if a then ⟨s.val % 9, Nat.mod_lt _ (by decide)⟩
 else ⟨s.val / 9, by have := s.isLt; omega⟩
theorem signedIsCoordinate (a : Bool) (s : Cell) :
 signed a s=2*((coordinate a s).val:ℤ)-8 := by cases a <;> rfl
def supported (n : ℕ) (which : ℕ → Cell) : Finset Cell := (range n).image which
def separate (n : ℕ) (which : ℕ → Cell) : Prop :=
 ∀i∈range n, ∀j∈range n, which i=which j → i=j
theorem listedSum (d n m : ℕ) (free fixed : ℕ → Cell)
    (cover : labels d = supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (different : separate n free) (differentFixed : separate m fixed)
    (v : Cell → ℤ) :
    (∑i∈labels d,v i)=(∑j∈range n,v (free j))+(∑k∈range m,v (fixed k)) := by
 rw [cover,Finset.sum_union apart]
 unfold supported
 rw [Finset.sum_image different,Finset.sum_image differentFixed]
def rowWage (n : ℕ) (free : ℕ→Cell) (rows : RealPhysicalNineAxis.Table)
    (a : Bool) (i s : Cell) : ℤ :=
 ∑j∈range n, if i=free j then RealPhysicalNineAxis.get rows j (coordinate a s).val else 0
theorem actualFees (q : Board) (n : ℕ) (free : ℕ→Cell)
    (rows : RealPhysicalNineAxis.Table) (a : Bool) :
    (∑i,rowWage n free rows a i (q i)) =
    ∑j∈range n,RealPhysicalNineAxis.get rows j (coordinate a (q (free j))).val := by
 unfold rowWage
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j hj
 simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem freeAxis (q : Board) (n : ℕ) (free : ℕ→Cell) (a : Bool) :
    (∑j∈range n,signed a (q (free j))) =
    2*((∑j∈range n,(coordinate a (q (free j))).val : ℕ):ℤ)-8*(n:ℤ) := by
 simp_rw [signedIsCoordinate]
 rw [Finset.sum_sub_distrib,←Finset.mul_sum]
 push_cast
 simp
 ring
/-- Same exact proof for every physical dividend, any number of actual pinned
tiles and any incoming coordinate charge. Only the finite data, not the proof
text or reconstruction of individual insertions, vary between charts. -/
theorem oneAxis (q : Board) (d n m : ℕ) (free fixed chairs : ℕ → Cell)
    (a : Bool) (rows pot : RealPhysicalNineAxis.Table) (rate shift floor : ℤ)
    (cover : labels d=supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (distinct : separate n free) (distinctFixed : separate m fixed)
    (pinned : ∀k∈range m, q (fixed k)=chairs k)
    (offset : (∑k∈range m,signed a (chairs k))-8*(n:ℤ)=shift)
    (check : RealPhysicalNineAxis.paid n rate shift floor rows pot=true) :
    floor ≤ rate*(∑i∈labels d,signed a (q i))^2 + ∑i,rowWage n free rows a i (q i) := by
 let cs : ℕ→Fin 9 := fun j=>coordinate a (q (free j))
 have changeFixed : (∑k∈range m,signed a (q (fixed k)))=∑k∈range m,signed a (chairs k) := by
   apply Finset.sum_congr rfl
   intro k hk
   rw [pinned k hk]
 have sum : (∑i∈labels d,signed a (q i))=shift+2*((∑j∈range n,(cs j).val : ℕ):ℤ) := by
   rw [listedSum d n m free fixed cover apart distinct distinctFixed (fun i=>signed a (q i))]
   rw [freeAxis q n free a,changeFixed]
   dsimp only [cs]
   linarith only [offset]
 have valid := RealPhysicalNineAxis.valid n rate shift floor rows pot check cs
 rw [sum,actualFees]
 exact valid
end RealNineGridDual.SharedBank
end

section
namespace RealPhysicalNineAxis.SelfPaid
open Finset
def look (v : Array ℤ) (z : ℕ) : ℤ := v[z]?.getD 0
theorem foldMinStart (l : List ℤ) (v : ℤ) : l.foldl min v ≤ v := by
 induction l generalizing v with
 | nil => rfl
 | cons a t ih => exact (ih (min v a)).trans (min_le_left _ _)
theorem foldMinMember (l : List ℤ) (v x : ℤ) (hx : x∈l) : l.foldl min v ≤ x := by
 induction l generalizing v with
 | nil => simp at hx
 | cons a t ih =>
   rcases List.mem_cons.mp hx with same|after
   · subst x
     exact (foldMinStart t _).trans (min_le_right _ _)
   · exact ih _ after
def proposed (rows : Table) (large : ℤ) (j : ℕ) (old : Array ℤ) (z : ℕ) (c : Fin 9) : ℤ :=
 if c.val≤z ∧ z-c.val≤8*j then look old (z-c.val)+get rows j c.val else large
def next (rows : Table) (large : ℤ) (j : ℕ) (old : Array ℤ) : Array ℤ :=
 Array.ofFn fun z : Fin (8*(j+1)+1) =>
   ((List.finRange 9).map (proposed rows large j old z.val)).foldl min large
def compute (rows : Table) (large : ℤ) : ℕ→ Array ℤ
 | 0 => #[0]
 | j+1 => next rows large j (compute rows large j)
theorem oneLegalStep (rows : Table) (large : ℤ) (j z : ℕ) (hz : z≤8*j) (c : Fin 9) :
 look (compute rows large (j+1)) (z+c.val) ≤ look (compute rows large j) z + get rows j c.val := by
 have hc:=c.isLt
 have hi : z+c.val<8*(j+1)+1 := by omega
 let old:=compute rows large j
 let vals := (List.finRange 9).map (proposed rows large j old (z+c.val))
 have good : proposed rows large j old (z+c.val) c ∈ vals :=
   List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩
 have cmp:=foldMinMember vals large _ good
 have price : proposed rows large j old (z+c.val) c = look old z + get rows j c.val := by
   simp [proposed,hz]
 rw [price] at cmp
 simpa [look,compute,next,hi,vals,old] using cmp
def finalCheck (n : ℕ) (rate shift floor large : ℤ) (rows : Table) : Bool :=
 let v:=compute rows large n
 (List.range (8*n+1)).all fun z=>decide (floor≤tax rate shift z+look v z)
theorem valid (n : ℕ) (rate shift floor large : ℤ) (rows : Table) (cs : ℕ→Fin 9)
    (cert : finalCheck n rate shift floor large rows=true) :
    floor ≤ tax rate shift (∑j∈range n,(cs j).val) + ∑j∈range n,get rows j (cs j).val := by
 let z (j : ℕ):=∑k∈range j,(cs k).val
 have step (j : ℕ): z (j+1)=z j+(cs j).val := Finset.sum_range_succ _ _
 have maxZ (j : ℕ) : z j≤8*j := by
   induction j with
   | zero => simp [z]
   | succ j ih => rw [step]; have := (cs j).isLt; omega
 have paid (j : ℕ) : look (compute rows large j) (z j) ≤ ∑k∈range j,get rows k (cs k).val := by
   induction j with
   | zero => simp [compute,z,look]
   | succ j ih =>
     rw [step,Finset.sum_range_succ]
     have arc := oneLegalStep rows large j (z j) (maxZ j) (cs j)
     linarith only [arc,ih]
 have ht:=List.all_eq_true.mp cert (z n) (List.mem_range.mpr (by have := maxZ n; omega))
 have endPrice : floor≤tax rate shift (z n)+look (compute rows large n) (z n) := of_decide_eq_true ht
 change floor ≤ tax rate shift (z n) + _
 linarith only [endPrice,paid n]
end RealPhysicalNineAxis.SelfPaid
end
end

section
section
namespace RealNineGridDual.SharedBank
open Finset
theorem oneAxisWithoutPotentials (q : Board) (d n m : ℕ) (free fixed chairs : ℕ → Cell)
    (a : Bool) (rows : RealPhysicalNineAxis.Table) (rate shift floor large : ℤ)
    (cover : labels d=supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (distinct : separate n free) (distinctFixed : separate m fixed)
    (pinned : ∀k∈range m, q (fixed k)=chairs k)
    (offset : (∑k∈range m,signed a (chairs k))-8*(n:ℤ)=shift)
    (check : RealPhysicalNineAxis.SelfPaid.finalCheck n rate shift floor large rows=true) :
    floor ≤ rate*(∑i∈labels d,signed a (q i))^2 + ∑i,rowWage n free rows a i (q i) := by
 let cs : ℕ→Fin 9 := fun j=>coordinate a (q (free j))
 have changeFixed : (∑k∈range m,signed a (q (fixed k)))=∑k∈range m,signed a (chairs k) := by
   apply Finset.sum_congr rfl
   intro k hk
   rw [pinned k hk]
 have sum : (∑i∈labels d,signed a (q i))=shift+2*((∑j∈range n,(cs j).val : ℕ):ℤ) := by
   rw [listedSum d n m free fixed cover apart distinct distinctFixed (fun i=>signed a (q i))]
   rw [freeAxis q n free a,changeFixed]
   dsimp only [cs]
   linarith only [offset]
 have valid := RealPhysicalNineAxis.SelfPaid.valid n rate shift floor large rows cs check
 rw [sum,actualFees]
 exact valid
end RealNineGridDual.SharedBank
end

section
namespace RealNineGridDual.SharedBank
open Finset
def singleAxisDue (n : ℕ) (which : Cell→ℕ) (rows : RealPhysicalNineAxis.Table)
 (axis : Bool) (i s : Cell) : ℤ :=
 if which i < n then RealPhysicalNineAxis.get rows (which i) (coordinate axis s).val else 0
theorem recoverPhysicalCoordinateTax (n : ℕ) (free : ℕ→Cell) (which : Cell→ℕ)
    (rows : RealPhysicalNineAxis.Table) (axis : Bool)
    (listIsTrue : ∀ i:Cell,∀ k:Fin n, (i=free k.val ↔ k.val=which i)) (i s:Cell) :
    rowWage n free rows axis i s = singleAxisDue n which rows axis i s := by
   unfold rowWage singleAxisDue
   have e : (∑j∈range n,if i=free j then RealPhysicalNineAxis.get rows j (coordinate axis s).val else 0)=
       ∑j∈range n,if j=which i then RealPhysicalNineAxis.get rows j (coordinate axis s).val else 0 := by
     apply Finset.sum_congr rfl
     intro j hj
     have pred : i=free j ↔ j=which i := listIsTrue i ⟨j,Finset.mem_range.mp hj⟩
     by_cases hi:i=free j
     · rw [if_pos hi,if_pos (pred.mp hi)]
     · rw [if_neg hi,if_neg (mt pred.mpr hi)]
   rw [e]
   simp
end RealNineGridDual.SharedBank
end

section
namespace RealNineGridDual.StaticAssignments
open Finset
def freeTiles (p : Finset Cell) : Finset Cell := univ \ p
def available (p : Finset Cell) (seat : Cell→Cell) : Finset Cell := univ \ p.image seat
theorem unusedExactly (q : Board) (p : Finset Cell) (seat : Cell→Cell)
 (fixed : ∀i∈p,q i=seat i) : (freeTiles p).image q = available p seat := by
 classical
 ext t
 constructor
 · intro h
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
   apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
   intro bad
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp bad
   have e : j=i := q.injective ((fixed j hj).trans he)
   exact (Finset.mem_sdiff.mp hi).2 (e ▸ hj)
 · intro h
   let i:=q.symm t
   have e : q i=t := q.apply_symm_apply t
   apply Finset.mem_image.mpr ⟨i,?_,e⟩
   apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
   intro hi
   have ht : t∈p.image seat := Finset.mem_image.mpr ⟨i,hi,(fixed i hi).symm.trans e⟩
   exact (Finset.mem_sdiff.mp h).2 ht
theorem actualMatchingBound (q : Board) (p : Finset Cell) (seat : Cell→Cell)
 (income : Cell→Cell→ℤ) (rows cols : Cell→ℤ) (permit : Cell→Cell→Bool)
 (fixed : ∀i∈p,q i=seat i) (legal : ∀i∈freeTiles p,permit i (q i)=true)
 (priced : ∀i∈freeTiles p,∀s∈available p seat, permit i s=true → income i s ≤ rows i+cols s) :
 (∑i,income i (q i)) ≤
 (∑i∈p,income i (seat i))+(∑i∈freeTiles p,rows i)+(∑s∈available p seat,cols s) := by
 classical
 have used:=unusedExactly q p seat fixed
 have ar (i:Cell) (h:i∈freeTiles p) : q i∈available p seat := by
   rw [←used]
   exact Finset.mem_image.mpr ⟨_,h,rfl⟩
 have lo := Finset.sum_le_sum (s:=freeTiles p) (fun i hi=>priced i hi (q i) (ar i hi) (legal i hi))
 rw [Finset.sum_add_distrib] at lo
 have same : (∑s∈available p seat,cols s)=∑i∈freeTiles p,cols (q i) := by
   rw [←used,Finset.sum_image]
   exact fun a _ b _ eq=>q.injective eq
 have frozen : (∑i∈p,income i (q i))=∑i∈p,income i (seat i) := by
   apply Finset.sum_congr rfl
   intro i hi
   rw [fixed i hi]
 have all : (∑i∈p,income i (q i))+(∑i∈freeTiles p,income i (q i))=∑i,income i (q i) :=
   Finset.sum_add_sum_compl p _
 rw [←all,frozen,same]
 linarith only [lo]
end RealNineGridDual.StaticAssignments
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
structure Frame where
 pinned : Finset Cell
 atSeat : Array Cell
def Frame.pos (f : Frame) (i : Cell) : Cell := f.atSeat[i.val]?.getD 0
def Frame.holds (f : Frame) (q : Board) := ∀i∈f.pinned,q i=f.pos i
def Frame.open (f : Frame) (s : Cell) : Bool := decide (s∈StaticAssignments.available f.pinned f.pos)
theorem Frame.trueFreeSeat (f:Frame) (q:Board) (h:f.holds q)
 (i:Cell) (outside:i∉f.pinned) : f.open (q i)=true := by
 unfold Frame.open
 apply decide_eq_true
 rw [←StaticAssignments.unusedExactly q f.pinned f.pos h]
 exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩,rfl⟩
structure Donors where
 unpinned : Array Cell
 pinned : Array Cell
 inv : Array ℕ
def Donors.free (p:Donors) (j:ℕ) : Cell := p.unpinned[j]?.getD 0
def Donors.frozen (p:Donors) (j:ℕ) : Cell := p.pinned[j]?.getD 0
def Donors.slot (p:Donors) (i:Cell) := p.inv[i.val]?.getD p.unpinned.size
def Donors.truth (p:Donors) (f:Frame) (d:ℕ) : Prop :=
 labels d = supported p.unpinned.size p.free ∪ supported p.pinned.size p.frozen ∧
 Disjoint (supported p.unpinned.size p.free) (supported p.pinned.size p.frozen) ∧
 separate p.unpinned.size p.free ∧ separate p.pinned.size p.frozen ∧
 (∀j∈range p.pinned.size,p.frozen j∈f.pinned) ∧
 (∀i:Cell,∀k:Fin p.unpinned.size,i=p.free k.val ↔ k.val=p.slot i)
instance Donors.decision (p:Donors) (f:Frame) (d:ℕ) : Decidable (p.truth f d) := by
 unfold Donors.truth separate
 infer_instance
structure AxisPrices where
 p : Donors
 a : Bool
 rows : RealPhysicalNineAxis.Table
 shift : ℤ
 floor : ℤ
 large : ℤ
def AxisPrices.fee (v:AxisPrices) (i s:Cell) :=
 singleAxisDue v.p.unpinned.size v.p.slot v.rows v.a i s
def AxisPrices.numerics (v:AxisPrices) (f:Frame) (rate:ℤ) : Prop :=
 (∑j∈range v.p.pinned.size,signed v.a (f.pos (v.p.frozen j)))-8*(v.p.unpinned.size:ℤ)=v.shift ∧
 RealPhysicalNineAxis.SelfPaid.finalCheck v.p.unpinned.size rate v.shift v.floor v.large v.rows=true
instance AxisPrices.numericDecision (v:AxisPrices) (f:Frame) (rate:ℤ) : Decidable (v.numerics f rate) := by
 unfold AxisPrices.numerics
 infer_instance
theorem AxisPrices.truePayout (v:AxisPrices) (f:Frame) (d:ℕ) (rate:ℤ) (q:Board)
 (held:f.holds q) (correct : decide (v.p.truth f d)=true) (checked : decide (v.numerics f rate)=true) :
 v.floor≤rate*(∑i∈labels d,signed v.a (q i))^2+∑i,v.fee i (q i) := by
 have hp:=of_decide_eq_true correct
 obtain ⟨cover,apart,df,dx,pinned,index⟩:=hp
 obtain ⟨shift,paid⟩:=of_decide_eq_true checked
 have z:=oneAxisWithoutPotentials q d v.p.unpinned.size v.p.pinned.size v.p.free v.p.frozen (fun j=>f.pos (v.p.frozen j)) v.a v.rows rate v.shift v.floor v.large cover apart df dx
      (fun j hj=>held _ (pinned j hj)) shift paid
 simp_rw [recoverPhysicalCoordinateTax v.p.unpinned.size v.p.free v.p.slot v.rows v.a index] at z
 exact z
end RealNineGridDual.ReifiedOriginal
end
end

section
section
namespace RealNineGridDual
open Finset
def valueAt (w : Array ℤ) (s : Cell) : ℤ := w[s.val]?.getD 0
def physicalPairBill (rate fixedX fixedY : ℤ) (w v : Array ℤ) (s t : Cell) : ℤ :=
  rate * ((fixedX+x s+x t)^2 + (fixedY+y s+y t)^2) + valueAt w s + valueAt v t
def twoRowFee (a b : Cell) (w v : Array ℤ) (i s : Cell) : ℤ :=
  (if i = a then valueAt w s else 0) + (if i = b then valueAt v s else 0)
theorem exactTwoRowPayroll (q : Board) (a b : Cell) (w v : Array ℤ) :
    (∑ i, twoRowFee a b w v i (q i)) = valueAt w (q a) + valueAt v (q b) := by
  simp [twoRowFee, Finset.sum_add_distrib]
end RealNineGridDual
end

section
namespace RealNineGridDual.SharedBank
open Finset
def pairLabels (a b : Cell) (k : ℕ) := if k=0 then a else b
def pairSeatRows (acceptA acceptB : Cell → Bool) (rate u v floor : ℤ)
    (w z : Array ℤ) (s : Cell) : Bool :=
    if acceptA s then (List.finRange 81).all fun t =>
      if acceptB t && s != t then decide (floor ≤ physicalPairBill rate u v w z s t) else true
    else true
theorem pairPhysicalSum (q : Board) (d m : ℕ) (a b : Cell) (fixed chairs : ℕ → Cell)
    (axis : Cell → ℤ)
    (cover : labels d = supported 2 (pairLabels a b) ∪ supported m fixed)
    (apart : Disjoint (supported 2 (pairLabels a b)) (supported m fixed))
    (different : separate 2 (pairLabels a b)) (differentFixed : separate m fixed)
    (pin : ∀j∈range m, q (fixed j)=chairs j) :
    (∑i∈labels d,axis (q i))=(∑j∈range m,axis (chairs j))+axis (q a)+axis (q b) := by
  rw [listedSum _ _ _ _ _ cover apart different differentFixed]
  have h : (∑j∈range m,axis (q (fixed j)))=∑j∈range m,axis (chairs j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [pin j hj]
  rw [h]
  simp [Finset.sum_range_succ,pairLabels] <;> ring
/-- The caller supplies only the ordinary per-seat pair inequality; both donors are
real distinct numbered tiles, with true pin offsets and actual possible chairs. -/
theorem onePair (q : Board) (d m : ℕ) (a b : Cell) (fixed chairs : ℕ → Cell)
    (acceptA acceptB : Cell→Bool) (w z : Array ℤ) (rate u v floor : ℤ)
    (cover : labels d = supported 2 (pairLabels a b) ∪ supported m fixed)
    (apart : Disjoint (supported 2 (pairLabels a b)) (supported m fixed))
    (different : separate 2 (pairLabels a b)) (differentFixed : separate m fixed)
    (pin : ∀j∈range m, q (fixed j)=chairs j)
    (offX : (∑j∈range m,x (chairs j))=u) (offY : (∑j∈range m,y (chairs j))=v)
    (ne : a≠b) (okA : acceptA (q a)=true) (okB : acceptB (q b)=true)
    (check : ∀s:Cell, pairSeatRows acceptA acceptB rate u v floor w z s=true) :
    floor ≤ rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,twoRowFee a b w z i (q i) := by
  have sx:=pairPhysicalSum q d m a b fixed chairs x cover apart different differentFixed pin
  have sy:=pairPhysicalSum q d m a b fixed chairs y cover apart different differentFixed pin
  rw [offX] at sx
  rw [offY] at sy
  rw [sx,sy,exactTwoRowPayroll]
  have nr : q a ≠ q b := fun bad => ne (q.injective bad)
  have visible:=check (q a)
  simp only [pairSeatRows,okA,if_true] at visible
  have entry:=List.all_eq_true.mp visible (q b) (List.mem_finRange _)
  simpa [okB,nr,physicalPairBill,add_assoc] using entry
end RealNineGridDual.SharedBank
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
structure PairPrices where
 a : Cell
 b : Cell
 fixed : Array Cell
 wageA : Array ℤ
 wageB : Array ℤ
 offX : ℤ
 offY : ℤ
 floor : ℤ
def PairPrices.frozen (p:PairPrices) (j:ℕ) : Cell := p.fixed[j]?.getD 0
def PairPrices.fee (p:PairPrices) : Cell→Cell→ℤ := twoRowFee p.a p.b p.wageA p.wageB
def PairPrices.truth (p:PairPrices) (f:Frame) (d:ℕ) : Prop :=
 labels d = supported 2 (pairLabels p.a p.b) ∪ supported p.fixed.size p.frozen ∧
 Disjoint (supported 2 (pairLabels p.a p.b)) (supported p.fixed.size p.frozen) ∧
 separate 2 (pairLabels p.a p.b) ∧ separate p.fixed.size p.frozen ∧
 (∀j∈range p.fixed.size,p.frozen j∈f.pinned) ∧ p.a≠p.b ∧ p.a∉f.pinned ∧ p.b∉f.pinned
instance PairPrices.truthDecision (p:PairPrices) (f:Frame) (d:ℕ) : Decidable (p.truth f d) := by
 unfold PairPrices.truth separate
 infer_instance
def PairPrices.numerics (p:PairPrices) (f:Frame) (rate:ℤ) : Prop :=
 (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
 (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY ∧
 ∀s:Cell, pairSeatRows f.open f.open rate p.offX p.offY p.floor p.wageA p.wageB s=true
instance PairPrices.numericDecision (p:PairPrices) (f:Frame) (rate:ℤ) : Decidable (p.numerics f rate) := by
 unfold PairPrices.numerics
 infer_instance
theorem PairPrices.truePayout (p:PairPrices) (f:Frame) (d:ℕ) (rate:ℤ) (q:Board)
 (held:f.holds q) (correct : decide (p.truth f d)=true) (checked : decide (p.numerics f rate)=true) :
 p.floor≤rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,p.fee i (q i) := by
 obtain ⟨cover,apart,df,dx,pinned,distinct,freeA,freeB⟩:=of_decide_eq_true correct
 obtain ⟨sx,sy,rows⟩:=of_decide_eq_true checked
 exact onePair q d p.fixed.size p.a p.b p.frozen (fun j=>f.pos (p.frozen j)) f.open f.open p.wageA p.wageB rate p.offX p.offY p.floor
   cover apart df dx (fun j hj=>held _ (pinned j hj)) sx sy distinct (f.trueFreeSeat q held p.a freeA) (f.trueFreeSeat q held p.b freeB) rows
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.SharedBank
open Finset
def singleFee (a : Cell) (rate u v : ℤ) (i s : Cell) : ℤ :=
 if i=a then -(rate*((u+x s)^2+(v+y s)^2)) else 0
theorem physicalFixedTotal (q : Board) (m:ℕ) (fixed chairs : ℕ→Cell)
    (pin : ∀j∈range m,q (fixed j)=chairs j) (coord : Cell→ℤ) :
    (∑j∈range m,coord (q (fixed j)))=∑j∈range m,coord (chairs j) := by
 apply sum_congr rfl
 intro j hj
 rw [pin j hj]
theorem singlePhysicalCoordinate (q : Board) (d m : ℕ) (a : Cell)
 (fixed chairs : ℕ→Cell) (coord : Cell→ℤ)
 (cover : labels d = supported 1 (fun _=>a) ∪ supported m fixed)
 (apart : Disjoint (supported 1 (fun _=>a)) (supported m fixed))
 (differentFixed : separate m fixed) (pin : ∀j∈range m,q (fixed j)=chairs j) :
 (∑i∈labels d,coord (q i))=(∑j∈range m,coord (chairs j))+coord (q a) := by
 have one : separate 1 (fun _=>a) := by
   intro i hi j hj _
   simp at hi hj
   omega
 rw [listedSum _ _ _ _ _ cover apart one differentFixed,physicalFixedTotal q m fixed chairs pin coord]
 simp [add_comm]
theorem everySingleDonorIsExact (q : Board) (d m : ℕ) (a : Cell) (fixed chairs : ℕ→Cell)
 (rate u v : ℤ) (cover : labels d = supported 1 (fun _=>a) ∪ supported m fixed)
 (apart : Disjoint (supported 1 (fun _=>a)) (supported m fixed))
 (differentFixed : separate m fixed) (pin : ∀j∈range m,q (fixed j)=chairs j)
 (offX : (∑j∈range m,x (chairs j))=u) (offY : (∑j∈range m,y (chairs j))=v) :
 rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,singleFee a rate u v i (q i) = 0 := by
 have sx:=singlePhysicalCoordinate q d m a fixed chairs x cover apart differentFixed pin
 have sy:=singlePhysicalCoordinate q d m a fixed chairs y cover apart differentFixed pin
 rw [offX] at sx
 rw [offY] at sy
 rw [sx,sy]
 simp [singleFee]
theorem allFrozenPhysicalCoordinate (q : Board) (d m : ℕ) (fixed chairs : ℕ→Cell)
 (coord : Cell→ℤ) (cover:labels d=supported m fixed) (different : separate m fixed)
 (pin : ∀j∈range m,q (fixed j)=chairs j) :
 (∑i∈labels d,coord (q i))=∑j∈range m,coord (chairs j) := by
 rw [cover]
 unfold supported
 rw [Finset.sum_image different,physicalFixedTotal q m fixed chairs pin coord]
end RealNineGridDual.SharedBank
end
end
end ElevenPhysicalPinsNearBoard

end
section
namespace ElevenPhysicalPinsNearBoard
section
section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
structure FrozenPrices where
 fixed : Array Cell
 offX : ℤ
 offY : ℤ
def FrozenPrices.frozen (p:FrozenPrices) (j:ℕ) : Cell := p.fixed[j]?.getD 0
def FrozenPrices.anchors (p:FrozenPrices) (f:Frame) : Prop :=
 separate p.fixed.size p.frozen ∧ (∀j∈range p.fixed.size,p.frozen j∈f.pinned) ∧
 (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
 (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY
instance FrozenPrices.anchorDecision (p:FrozenPrices) (f:Frame) : Decidable (p.anchors f) := by
 unfold FrozenPrices.anchors separate; infer_instance
def FrozenPrices.frozenOK (p:FrozenPrices) (f:Frame) (d:ℕ) : Bool :=
 decide (p.anchors f ∧ labels d=supported p.fixed.size p.frozen)
def FrozenPrices.onlyOne (p:FrozenPrices) (f:Frame) (d:ℕ) (a:Cell) : Bool :=
 decide (p.anchors f ∧ labels d=supported 1 (fun _=>a)∪supported p.fixed.size p.frozen ∧
  Disjoint (supported 1 (fun _=>a)) (supported p.fixed.size p.frozen))
def physicalSquare (d:ℕ) (q:Board) :=
 (∑i∈labels d,x (q i))^2 + (∑i∈labels d,y (q i))^2
theorem FrozenPrices.allFixed (p:FrozenPrices) (f:Frame) (q:Board) (d:ℕ)
  (held:f.holds q) (ok:p.frozenOK f d=true) :
  physicalSquare d q=p.offX^2+p.offY^2 := by
 obtain ⟨⟨df,pinned,sx,sy⟩,cover⟩:=of_decide_eq_true ok
 unfold physicalSquare
 rw [allFrozenPhysicalCoordinate q d p.fixed.size p.frozen (fun j=>f.pos (p.frozen j)) x cover df (fun j hj=>held _ (pinned j hj)),sx,
     allFrozenPhysicalCoordinate q d p.fixed.size p.frozen (fun j=>f.pos (p.frozen j)) y cover df (fun j hj=>held _ (pinned j hj)),sy]
theorem FrozenPrices.oneFree (p:FrozenPrices) (f:Frame) (q:Board) (d:ℕ) (a:Cell) (rate:ℤ)
 (held:f.holds q) (ok:p.onlyOne f d a=true) :
 rate*physicalSquare d q+∑i,singleFee a rate p.offX p.offY i (q i)=0 := by
 obtain ⟨⟨df,pinned,sx,sy⟩,cover,apart⟩:=of_decide_eq_true ok
 exact everySingleDonorIsExact q d p.fixed.size a p.frozen (fun j=>f.pos (p.frozen j))
    rate p.offX p.offY cover apart df (fun j hj=>held _ (pinned j hj)) sx sy
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual
open Finset
end RealNineGridDual
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
inductive Tariff where
 | parity
 | frozen (p:FrozenPrices)
 | one (p:FrozenPrices) (a:Cell)
 | two (p:PairPrices)
 | axes (ax ay:AxisPrices)
def Tariff.wage (t:Tariff) (rate:ℤ) (i s:Cell) : ℤ :=
 match t with
 | .parity | .frozen _ => 0
 | .one p a => singleFee a rate p.offX p.offY i s
 | .two p => p.fee i s
 | .axes ax ay => ax.fee i s+ay.fee i s
def Tariff.floor (t:Tariff) (d:ℕ) (rate:ℤ) : ℤ := match t with
 | .parity => 0
 | .frozen p => rate*(p.offX^2+p.offY^2)
 | .one _ _ => 0
 | .two p => p.floor
 | .axes ax ay => ax.floor+ay.floor
def Tariff.accept (t:Tariff) (f:Frame) (d:ℕ) (rate:ℤ) : Bool := match t with
 | .parity => true
 | .frozen p => p.frozenOK f d
 | .one p a => p.onlyOne f d a
 | .two p => decide (p.truth f d ∧ p.numerics f rate)
 | .axes ax ay => decide (ax.a=false ∧ ay.a=true ∧ ax.p.truth f d ∧ ax.numerics f rate ∧ ay.p.truth f d ∧ ay.numerics f rate)
theorem Tariff.everyFeeIsGenuine (t:Tariff) (f:Frame) (q:Board) (d:ℕ) (rate:ℤ)
 (nonneg:0≤rate) (held:f.holds q) (ok:t.accept f d rate=true) :
 t.floor d rate≤rate*physicalSquare d q+∑i,t.wage rate i (q i) := by
 cases t with
 | parity =>
    have h:0≤rate*physicalSquare d q:=mul_nonneg nonneg (by unfold physicalSquare; positivity)
    simpa [Tariff.floor,Tariff.wage] using h
 | frozen p =>
    have e:=p.allFixed f q d held ok
    simp [Tariff.floor,Tariff.wage,e]
 | one p a =>
    exact le_of_eq (p.oneFree f q d a rate held ok).symm
 | two p =>
    have checks:p.truth f d ∧ p.numerics f rate:=of_decide_eq_true ok
    exact p.truePayout f d rate q held (decide_eq_true checks.1) (decide_eq_true checks.2)
 | axes ax ay =>
    have checks : ax.a=false ∧ ay.a=true ∧ ax.p.truth f d ∧ ax.numerics f rate ∧ ay.p.truth f d ∧ ay.numerics f rate :=
      of_decide_eq_true ok
    obtain ⟨axisX,axisY,axp,axc,ayp,ayc⟩:=checks
    have px:=ax.truePayout f d rate q held (decide_eq_true axp) (decide_eq_true axc)
    have py:=ay.truePayout f d rate q held (decide_eq_true ayp) (decide_eq_true ayc)
    simp only [signed,axisX,Bool.false_eq_true,if_false] at px
    simp only [signed,axisY,if_true] at py
    simp only [Tariff.floor,Tariff.wage,physicalSquare,Finset.sum_add_distrib]
    linarith only [px,py]
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
def Tariff.pays (p:Tariff) (i:Cell) : Bool := match p with
 | .parity | .frozen _ => false
 | .one _ a => i==a
 | .two p => i==p.a || i==p.b
 | .axes ax ay => decide (ax.p.slot i<ax.p.unpinned.size ∨ ay.p.slot i<ay.p.unpinned.size)
theorem Tariff.nothingFromOtherTiles (p:Tariff) (r:ℤ) (i s:Cell) (h:p.pays i=false) :
 p.wage r i s=0 := by
 cases p with
 | parity => rfl
 | frozen f => rfl
 | one f a =>
    have no:i≠a:=by simpa [Tariff.pays] using h
    simp [Tariff.wage,singleFee,no]
 | two p =>
    have no:i≠p.a ∧ i≠p.b := by simpa [Tariff.pays] using h
    simp [Tariff.wage,PairPrices.fee,twoRowFee,no.1,no.2]
 | axes ax ay =>
    have z:¬(ax.p.slot i<ax.p.unpinned.size ∨ ay.p.slot i<ay.p.unpinned.size) := by simpa [Tariff.pays] using h
    have x:¬ax.p.slot i<ax.p.unpinned.size:=fun bad=>z (Or.inl bad)
    have y:¬ay.p.slot i<ay.p.unpinned.size:=fun bad=>z (Or.inr bad)
    simp [Tariff.wage,AxisPrices.fee,singleAxisDue,x,y]
structure Sheet where
 frame : Frame
 scale : ℤ
 rows : Array ℤ
 cols : Array ℤ
 banks : Array Tariff
 menu : Array (Array ℕ)
 allowedSeats : Array ℕ
def Sheet.row (c:Sheet) (i:Cell) := c.rows[i.val]?.getD 0
def Sheet.col (c:Sheet) (s:Cell) := c.cols[s.val]?.getD 0
def Sheet.purse (c:Sheet) (d:ℕ) := c.banks[d]?.getD .parity
def Sheet.contributors (c:Sheet) (i:Cell) : Finset ℕ := (c.menu[i.val]?.getD #[]).toList.toFinset
def smallTotients : Array ℤ := #[0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8,20,12,18,12,28,8,30,16,20,16,24,12,36,18,24,16]
def fastPhi (d:ℕ) : ℤ := smallTotients[d]?.getD 0
theorem trueTotients : ∀j:Fin 41,(j.val.totient:ℤ)=fastPhi j.val := by decide +kernel
def Sheet.rate (c:Sheet) (d:ℕ) := c.scale*fastPhi d
def Sheet.pay (c:Sheet) (d:ℕ) (i s:Cell) := (c.purse d).wage (c.rate d) i s
def smallMasses : Array ℤ := #[81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
def fastMass (i:Cell) := smallMasses[i.val]?.getD 0
theorem trueMass : ∀i:Cell,mass i=fastMass i := by decide +kernel
def Sheet.exactMenu (c:Sheet) : Prop := ∀i:Cell,c.contributors i=(Icc 1 40).filter (fun d=>(c.purse d).pays i=true)
instance Sheet.menuDecidable (c:Sheet) : Decidable c.exactMenu := by unfold Sheet.exactMenu; infer_instance
def Sheet.salary (c:Sheet) (i s:Cell) :=
 c.scale*fastMass i*(x s^2+y s^2)+∑d∈c.contributors i,c.pay d i s
theorem Sheet.trueSalary (c:Sheet) (i s:Cell) (ok:decide c.exactMenu=true) :
 prize c.scale c.pay i s=c.salary i s := by
 have menu:=of_decide_eq_true ok i
 unfold prize Sheet.salary moment
 rw [trueMass,menu]
 rw [←mul_assoc]
 congr 1
 symm
 apply Finset.sum_subset (Finset.filter_subset _ _)
 intro d hd hn
 by_cases h:(c.purse d).pays i=true
 · exact (hn (Finset.mem_filter.mpr ⟨hd,h⟩)).elim
 · exact (c.purse d).nothingFromOtherTiles (c.rate d) i s (by cases hh:(c.purse d).pays i <;> simp_all)
end RealNineGridDual.ReifiedOriginal
end
end

section
section
open scoped BigOperators
open Finset
namespace OriginalNineGridArithmetic
abbrev Cell := Fin 81
abbrev Board := Equiv.Perm Cell
def column (s : Cell) : ℤ := (s.val % 9 : ℕ)
def row (s : Cell) : ℤ := (s.val / 9 : ℕ)
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def registered (q : Board) : ℤ :=
  let x (s : Fin 81) : ℤ := 2 * ((s.val / 9 : ℕ) : ℤ) - 8
  let y (s : Fin 81) : ℤ := 2 * ((s.val % 9 : ℕ) : ℤ) - 8
  let labels (d : ℕ) : Finset (Fin 81) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 81, (∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 40, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
def dispersion (s : Finset Cell) (f : Cell → ℤ) : ℤ :=
  (s.card : ℤ) * (∑ i ∈ s, (f i)^2) - (∑ i ∈ s, f i)^2
theorem translateThenDouble (s : Finset Cell) (f : Cell → ℤ) :
    dispersion s (fun i => 2 * f i - 8) = 4 * dispersion s f := by
  have ha : (∑ i ∈ s, (2 * f i - 8)) = 2 * (∑ i ∈ s, f i) - (s.card : ℤ)*8 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    simp
  have hb : (∑ i ∈ s, (2 * f i - 8)^2) =
      4 * (∑ i ∈ s,(f i)^2) - 32 * (∑ i ∈ s,f i) + (s.card : ℤ)*64 := by
    calc
      _ = ∑ i ∈ s, (4*(f i)^2 - 32*f i + 64) := by apply Finset.sum_congr rfl;intro i hi;ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum];simp
  unfold dispersion
  change (s.card:ℤ)*(∑ i ∈ s,(2*f i-8)^2)-(∑i ∈ s,(2*f i-8))^2 = _
  rw [ha,hb]
  ring
theorem interchange (f : Cell → ℤ) :
    (∑ i : Cell, (∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) * f i)
      = ∑ d ∈ Icc 1 40, (d.totient : ℤ) * ((labels d).card : ℤ) * (∑ i ∈ labels d, f i) := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  simp only [ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp
def original (q : Board) : ℤ :=
  ∑ d ∈ Icc 1 40, (d.totient : ℤ) * (dispersion (labels d) (fun i => row (q i)) + dispersion (labels d) (fun i => column (q i)))
theorem genuineCenteredValueIsFourTimesAnInteger (q : Board) : registered q = 4 * original q := by
  unfold registered
  change (∑ i : Cell, (∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((2*row (q i)-8)^2+(2*column (q i)-8)^2)) -
       (∑ d ∈ Icc 1 40, (d.totient : ℤ) * ((∑ i ∈ labels d, (2*row (q i)-8))^2+(∑ i ∈ labels d,(2*column (q i)-8))^2)) = _
  rw [interchange,←Finset.sum_sub_distrib]
  unfold original
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have a:=translateThenDouble (labels d) (fun i => row (q i))
  have b:=translateThenDouble (labels d) (fun i => column (q i))
  simp only [dispersion] at a b ⊢
  rw [Finset.sum_add_distrib]
  linear_combination (d.totient : ℤ)*a + (d.totient : ℤ)*b
theorem strictHighReallyPaysNextWholeScore (q : Board) (h : 1195456 < registered q) :
    1195460 ≤ registered q := by rw [genuineCenteredValueIsFourTimesAnInteger] at h ⊢; omega
end OriginalNineGridArithmetic
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset
def Sheet.extra (c:Sheet) (i s:Cell) : Bool :=
 (c.allowedSeats[i.val]?.getD (2^81-1)).testBit s.val
def Sheet.allows (c:Sheet) (i s:Cell) : Bool :=
 if i∈c.frame.pinned then decide (s=c.frame.pos i) else c.frame.open s && c.extra i s
theorem Sheet.permitted (c:Sheet) (q:Board) (hf:c.frame.holds q)
 (hr:∀i,c.extra i (q i)=true) (i:Cell) : c.allows i (q i)=true := by
 by_cases h:i∈c.frame.pinned
 · simp [Sheet.allows,h,hf i h]
 · simp [Sheet.allows,h,c.frame.trueFreeSeat q hf i h,hr]
def Sheet.rowOK (c:Sheet) (i:Cell) : Bool :=
 decide (∀s:Cell,c.allows i s=true → c.salary i s≤c.row i+c.col s)
def Sheet.low (c:Sheet) (d:ℕ) := (c.purse d).floor d (c.rate d)
def Sheet.total (c:Sheet) := ((∑i,c.row i)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
theorem Sheet.genuineCap (c:Sheet) (q:Board) (pos:0<c.scale) (held:c.frame.holds q)
 (perm:∀i,c.extra i (q i)=true) (menu:decide c.exactMenu=true)
 (rows:∀i,c.rowOK i=true) (bills:∀d∈Icc 1 40, (c.purse d).accept c.frame d (c.rate d)=true) :
 c.scale*original q≤c.total := by
 apply wholeOriginalBoardCeiling q c.scale c.pay (fun i s=>c.allows i s=true) (c.permitted q held perm) c.row c.col c.low
 · intro i s h
   rw [c.trueSalary i s menu]
   exact of_decide_eq_true (rows i) s h
 · intro d hd
   have interval:=Finset.mem_Icc.mp hd
   have phi : (d.totient:ℤ)=fastPhi d:=trueTotients ⟨d,by omega⟩
   have rate : c.rate d=c.scale*(d.totient:ℤ):=by simp [Sheet.rate,phi]
   have nonneg : 0≤c.rate d:=by rw [rate]; positivity
   have p:=(c.purse d).everyFeeIsGenuine c.frame q d (c.rate d) nonneg held (bills d hd)
   change c.low d≤c.scale*((d.totient:ℤ)*physicalSquare d q)+∑i,c.pay d i (q i)
   rw [←mul_assoc,←rate]
   exact p
theorem Sheet.originalBound (c:Sheet) (q:Board) (goal:ℤ) (pos:0<c.scale) (held:c.frame.holds q)
 (perm:∀i,c.extra i (q i)=true) (menu:decide c.exactMenu=true)
 (rows:∀i,c.rowOK i=true) (bills:∀d∈Icc 1 40, (c.purse d).accept c.frame d (c.rate d)=true)
 (h:c.total<c.scale*(4*(goal+1))) : original q≤4*goal := by
 have b:=c.genuineCap q pos held perm menu rows bills
 have cut:original q<4*(goal+1):=by
   by_contra! deny
   exact (not_lt_of_ge (mul_le_mul_of_nonneg_left deny (le_of_lt pos))) (lt_of_le_of_lt b h)
 have four : original q=4*OriginalNineGridArithmetic.original q := OriginalNineGridArithmetic.genuineCenteredValueIsFourTimesAnInteger q
 omega
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
def mb (m:ℕ) (s:Cell) := m.testBit s.val
def Frame.matches (f:Frame) (m:ℕ) : Prop := ∀s:Cell,f.open s=mb m s
instance Frame.matchDecision (f:Frame) (m:ℕ) : Decidable (f.matches m) := by unfold Frame.matches;infer_instance
def Sheet.quickAllow (c:Sheet) (m:ℕ) (i s:Cell) : Bool :=
 if i∈c.frame.pinned then decide (s=c.frame.pos i) else mb m s && c.extra i s
theorem Sheet.allowCorrect (c:Sheet) (m:ℕ) (ok:c.frame.matches m) (i s:Cell) :
 c.allows i s=c.quickAllow m i s := by simp [Sheet.allows,Sheet.quickAllow,ok s]
def Sheet.simpleRow (c:Sheet) (m:ℕ) (i:Cell) : Bool :=
 (List.finRange 81).all fun s=> if c.quickAllow m i s then decide (c.salary i s≤c.row i+c.col s) else true
theorem Sheet.trueRow (c:Sheet) (m:ℕ) (ok:c.frame.matches m) (i:Cell) (h:c.simpleRow m i=true) : c.rowOK i=true := by
 apply decide_eq_true;intro s hs
 have allowed:c.quickAllow m i s=true:=(c.allowCorrect m ok i s).symm.trans hs
 have cell:=List.all_eq_true.mp h s (List.mem_finRange s)
 simpa [allowed] using cell
def Tariff.quickAccept (p:Tariff) (f:Frame) (m d:ℕ) (rate:ℤ) : Bool :=
 match p with
 | .two v => decide (v.truth f d ∧
   (∑j∈range v.fixed.size,x (f.pos (v.frozen j)))=v.offX ∧
   (∑j∈range v.fixed.size,y (f.pos (v.frozen j)))=v.offY ∧
   ∀s:Cell,pairSeatRows (mb m) (mb m) rate v.offX v.offY v.floor v.wageA v.wageB s=true)
 | _ => p.accept f d rate
theorem Tariff.quickCorrect (p:Tariff) (f:Frame) (m d:ℕ) (rate:ℤ) (ok:f.matches m) :
 p.accept f d rate=p.quickAccept f m d rate := by
 have ident:f.open=mb m:=funext ok
 cases p <;> try rfl
 simp only [Tariff.accept,Tariff.quickAccept,PairPrices.numerics,ident]
end RealNineGridDual.ReifiedOriginal
end
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def tile (j k:Fin 9):Cell:=⟨9*j.val+k.val,by omega⟩
def divisor (j:Fin 10)(k:Fin 4):Nat:=4*j.val+k.val+1
def paidOwnerPage (c:Sheet)(m:Nat)(j:Fin 9):Bool:=
 (List.finRange 9).all fun k=>c.simpleRow m (tile j k)
def paidDivisorPage (c:Sheet)(m:Nat)(j:Fin 10):Bool:=
 (List.finRange 4).all fun k=>let d:=divisor j k;(c.purse d).quickAccept c.frame m d (c.rate d)
def allPayments (c:Sheet)(m:Nat):Prop:=
 (∀j:Fin 9,paidOwnerPage c m j=true) ∧ (∀j:Fin 10,paidDivisorPage c m j=true)
theorem everyRelevantBill (c:Sheet)(m:Nat)(seats:c.frame.matches m)
 (all:allPayments c m) (d:Nat)(hd:d∈Icc 1 40):
 (c.purse d).accept c.frame d (c.rate d)=true:=by
 obtain ⟨lo,hi⟩:=mem_Icc.mp hd
 let j:Fin 10:=⟨(d-1)/4,by omega⟩
 let k:Fin 4:=⟨(d-1)%4,Nat.mod_lt _ (by decide)⟩
 have bills:=all.2 j
 have fine:=List.all_eq_true.mp bills k (List.mem_finRange k)
 have eq:divisor j k=d:=by dsimp [divisor,j,k];omega
 dsimp only at fine
 rw [eq] at fine
 rw [Tariff.quickCorrect _ c.frame m _ _ seats];exact fine
theorem everyRelevantRow (c:Sheet)(m:Nat)(seats:c.frame.matches m)
 (all:allPayments c m) (i:Cell):c.rowOK i=true:=by
 let j:Fin 9:=⟨i.val/9,by omega⟩
 let k:Fin 9:=⟨i.val%9,Nat.mod_lt _ (by decide)⟩
 have rows:=all.1 j
 have fine:=List.all_eq_true.mp rows k (List.mem_finRange k)
 have eq:tile j k=i:=Fin.ext (by dsimp [tile,j,k];omega)
 exact c.trueRow _ seats _ (eq ▸ fine)
theorem genuineBillForOneDivisor (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q) (seats:c.frame.matches m)(all:allPayments c m)
 (d:Nat)(hd:d∈Icc 1 40):c.low d≤bank c.scale c.pay q d:=by
 have interval:=Finset.mem_Icc.mp hd
 have phi : (d.totient:ℤ)=fastPhi d:=trueTotients ⟨d,by omega⟩
 have rate : c.rate d=c.scale*(d.totient:ℤ):=by simp [Sheet.rate,phi]
 have nonneg : 0≤c.rate d:=by rw [rate];positivity
 have p:=(c.purse d).everyFeeIsGenuine c.frame q d (c.rate d) nonneg held
   (everyRelevantBill c m seats all d hd)
 change c.low d≤c.scale*((d.totient:ℤ)*physicalSquare d q)+∑i,c.pay d i (q i)
 rw [←mul_assoc,←rate]
 exact p
theorem singleChairToll (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:decide c.exactMenu=true)(all:allPayments c m)(i:Cell):
 c.scale*original q + (c.row i+c.col (q i)-c.salary i (q i))≤c.total:=by
 have positive (j:Cell):0≤c.row j+c.col (q j)-c.salary j (q j):=by
  apply sub_nonneg.mpr
  exact of_decide_eq_true (everyRelevantRow c m seats all j) (q j) (c.permitted q held per j)
 have one:=Finset.single_le_sum (s:=(Finset.univ:Finset Cell))
  (f:=fun j:Cell=>c.row j+c.col (q j)-c.salary j (q j))
  (fun j _=>positive j) (Finset.mem_univ i)
 rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp q c.col] at one
 have actual:(∑j,prize c.scale c.pay j (q j))=∑j,c.salary j (q j):=
  Finset.sum_congr rfl fun j _=>c.trueSalary j (q j) menu
 have floor:=Finset.sum_le_sum (s:=Icc 1 40) (genuineBillForOneDivisor c q m pos held seats all)
 rw [exactPayroll,actual]
 change _ ≤ ((∑j,c.row j)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
 omega
theorem originalBound (c:Sheet)(m:Nat)(goal:ℤ)(all:allPayments c m)
 (seats:c.frame.matches m)(men:decide c.exactMenu=true)(pos:0<c.scale)(low:c.total<c.scale*(4*(goal+1)))
 (q:Board)(p:c.frame.holds q)(h:∀i,c.extra i (q i)=true):original q≤4*goal:=by
 exact c.originalBound q goal pos p h men (everyRelevantRow c m seats all) (everyRelevantBill c m seats all) low
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank
theorem trueUnpaidLabel (p:Donors)(f:Frame)(d:ℕ)(i:Cell)(good:p.truth f d)(listed:p.slot i<p.unpinned.size):i∈labels d:=by
 obtain ⟨cover,_,_,_,_,idx⟩:=good
 rw [cover]
 apply Finset.mem_union_left
 exact Finset.mem_image.mpr ⟨p.slot i,Finset.mem_range.mpr listed,((idx i ⟨_,listed⟩).2 rfl).symm⟩
theorem payerMustBeDivisorMultiple (t:Tariff)(f:Frame)(d:ℕ)(r:ℤ)(i:Cell)
 (valid:t.accept f d r=true)(paid:t.pays i=true):d∣i.val+1:=by
 suffices i∈labels d by exact (Finset.mem_filter.mp this).2
 cases t with
 | parity=>simp [Tariff.pays] at paid
 | frozen z=>simp [Tariff.pays] at paid
 | one p a=>
   obtain ⟨_,cover,_⟩:=of_decide_eq_true valid
   have e:i=a:=by simpa [Tariff.pays] using paid
   subst i
   rw [cover]
   exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,by decide,rfl⟩)
 | two p=>
   have h:p.truth f d ∧ p.numerics f r:=of_decide_eq_true valid
   rw [h.1.1]
   have e:i=p.a ∨ i=p.b:=by simpa [Tariff.pays] using paid
   rcases e with e|e
   · subst i;exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,by decide,rfl⟩)
   · subst i;exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1,by decide,rfl⟩)
 | axes x y=>
   obtain ⟨_,_,xt,_,yt,_⟩:=of_decide_eq_true valid
   have e:x.p.slot i<x.p.unpinned.size ∨ y.p.slot i<y.p.unpinned.size:=of_decide_eq_true paid
   rcases e with e|e
   · exact trueUnpaidLabel x.p f d i xt e
   · exact trueUnpaidLabel y.p f d i yt e
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank
def naturalDivisors: Array (Array ℕ):=((List.finRange 81).map fun i=>
 (((List.range 40).map (fun n=>n+1)).filter (fun d=>decide (d∣i.val+1))).toArray).toArray
theorem trueUniversalMenu:∀i:Cell, (naturalDivisors[i.val]?.getD #[]).toList.toFinset =
 (Icc 1 40).filter (fun d:ℕ=>d∣i.val+1):=by decide +kernel
theorem salaryFromUniversalMenu (c:Sheet)(i s:Cell)(menu:c.menu=naturalDivisors)
 (valid:∀d∈Icc 1 40,(c.purse d).accept c.frame d (c.rate d)=true):prize c.scale c.pay i s=c.salary i s:=by
 have M:c.contributors i=(Icc 1 40).filter (fun d:ℕ=>d∣i.val+1):=by unfold Sheet.contributors;rw [menu];exact trueUniversalMenu i
 unfold prize Sheet.salary moment
 rw [trueMass,M,←mul_assoc]
 congr 1
 symm
 apply Finset.sum_subset (Finset.filter_subset _ _)
 intro d hd unpaid
 apply (c.purse d).nothingFromOtherTiles
 by_cases pays:(c.purse d).pays i=true
 · exact (unpaid (Finset.mem_filter.mpr ⟨hd,payerMustBeDivisorMultiple _ _ _ _ _ (valid d hd) pays⟩)).elim
 · cases h:(c.purse d).pays i <;> simp_all
theorem physicalBoundFromOneTrueMenu (c:Sheet)(m:ℕ)(goal:ℤ)(all:allPayments c m)
 (seats:c.frame.matches m)(men:c.menu=naturalDivisors)(pos:0<c.scale)(low:c.total<c.scale*(4*(goal+1)))
 (q:Board)(p:c.frame.holds q)(h:∀i,c.extra i (q i)=true):original q≤4*goal:=by
 have b:c.scale*original q≤c.total:=by
  apply wholeOriginalBoardCeiling q c.scale c.pay (fun i s=>c.allows i s=true) (c.permitted q p h) c.row c.col c.low
  · intro i s ha
    rw [salaryFromUniversalMenu c i s men (everyRelevantBill c m seats all)]
    exact of_decide_eq_true (everyRelevantRow c m seats all i) s ha
  · exact genuineBillForOneDivisor c q m pos p seats all
 have cut:original q<4*(goal+1):=by
   by_contra! deny
   exact (not_lt_of_ge (mul_le_mul_of_nonneg_left deny (le_of_lt pos))) (lt_of_le_of_lt b low)
 have four:original q=4*OriginalNineGridArithmetic.original q:=OriginalNineGridArithmetic.genuineCenteredValueIsFourTimesAnInteger q
 omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end
end ElevenPhysicalPinsNearBoard

end
section
namespace ElevenPhysicalPinsNearBoard
section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset
def gap (c:Sheet)(i s:Cell):ℤ:=c.row i+c.col s-c.salary i s
/-- Each reference placement is a true bijection. A potential may be chosen anew for
the seat being tested; its global charges then cancel between two permutations. -/
theorem oneExactAlternativeAssignment (c:Sheet)(p q:Board)(v:Cell→ℤ)(i:Cell)
    (eligible:∀j,0≤gap c j (q j)+v (p j)-v (q j)) :
    gap c i (q i)+v (p i)-v (q i) ≤ (∑j,c.row j)+(∑s,c.col s)-∑j,c.salary j (q j) := by
  have one:=Finset.single_le_sum (s:=(Finset.univ:Finset Cell))
    (f:=fun j=>gap c j (q j)+v (p j)-v (q j))
    (fun j _=>eligible j) (Finset.mem_univ i)
  simpa only [gap, Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp,add_sub_cancel_right] using one
/-- Any individually derived excess in the physical divisor bills can be combined with
the alternate assignment price. No interpolated layouts, optimizer or integrality relaxation. -/
theorem actualAssignmentAndAllPhysicalDonorCharges (c:Sheet)(m:ℕ)(p q:Board)(v:Cell→ℤ)(i:Cell)
    (menu:decide c.exactMenu=true)
    (legal:∀j,0≤gap c j (q j)+v (p j)-v (q j))
    (surcharge:ℕ→ℤ)
    (paid:∀d∈Icc 1 40,c.low d+surcharge d≤bank c.scale c.pay q d) :
    c.scale*original q + (gap c i (q i)+v (p i)-v (q i)) + ∑d∈Icc 1 40,surcharge d ≤ c.total := by
  have cell:=oneExactAlternativeAssignment c p q v i legal
  have join : (∑ j,prize c.scale c.pay j (q j))=∑j,c.salary j (q j):=
    Finset.sum_congr rfl fun j _=>c.trueSalary j (q j) menu
  have bills:=Finset.sum_le_sum (s:=Icc 1 40) paid
  rw [Finset.sum_add_distrib] at bills
  rw [exactPayroll,join]
  change _ ≤ ((∑j,c.row j)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
  omega
theorem physicalSingleSeatWithPotential (c:Sheet)(m:ℕ)(p q:Board)(v:Cell→ℤ)(i:Cell)
    (pos:0<c.scale)(frame:c.frame.holds q)(seats:c.frame.matches m)
    (all:allPayments c m)(menu:decide c.exactMenu=true)
    (legal:∀j,0≤gap c j (q j)+v (p j)-v (q j)) :
    c.scale*original q + (gap c i (q i)+v (p i)-v (q i)) ≤ c.total := by
  have h:=actualAssignmentAndAllPhysicalDonorCharges c m p q v i menu legal (fun _=>0)
     (fun d hd=>by simpa using genuineBillForOneDivisor c q m pos frame seats all d hd)
  simpa using h
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset
theorem sumOfPaidRowGapsAndActualDivisor (c:Sheet)(q:Board)(m:ℕ)
    (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
    (menu:decide c.exactMenu=true)(all:allPayments c m)(pos:0<c.scale)
    (T:Finset Cell)(d:ℕ)(hd:d∈Icc 1 40) :
    c.scale*original q + (∑i∈T,gap c i (q i)) + (bank c.scale c.pay q d-c.low d) ≤ c.total := by
  have hg (i:Cell):0≤gap c i (q i) := sub_nonneg.mpr (of_decide_eq_true
    (everyRelevantRow c m seats all i) (q i) (c.permitted q held per i))
  have sub : (∑i∈T,gap c i (q i)) ≤ ∑i,gap c i (q i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _=>hg i)
  have ex:=Finset.single_le_sum (s:=Icc 1 40) (f:=fun a=>bank c.scale c.pay q a-c.low a)
    (fun a ha=>sub_nonneg.mpr (genuineBillForOneDivisor c q m pos held seats all a ha)) hd
  have wage:(∑i,prize c.scale c.pay i (q i))=∑i,c.salary i (q i):=
    Finset.sum_congr rfl fun i _=>c.trueSalary i _ menu
  rw [Finset.sum_sub_distrib] at ex
  simp only [gap, Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp] at sub
  rw [exactPayroll,wage]
  change _ ≤ ((∑i,c.row i)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
  simp only [gap,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
theorem oneRepricedPhysicalBank (c:Sheet)(q:Board)(m d:ℕ)(dGood:d∈Icc 1 40)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:decide c.exactMenu=true)(all:allPayments c m)(pos:0<c.scale)
 (w:Cell→Cell→ℤ)(floor:ℤ)(income:floor ≤ bank c.scale (fun _=>w) q d)
 (enough:∀i,w i (q i)≤c.pay d i (q i)+gap c i (q i)):
 c.scale*original q + (floor-c.low d) ≤ c.total:=by
 have old:=sumOfPaidRowGapsAndActualDivisor c q m held per seats menu all pos Finset.univ d dGood
 have transfer : (∑i:Cell,w i (q i))≤ ∑i:Cell,(c.pay d i (q i)+gap c i (q i)):=
  Finset.sum_le_sum (fun i _=>enough i)
 rw [Finset.sum_add_distrib] at transfer
 unfold bank at old
 change floor ≤ c.scale * scatter d q + ∑i, w i (q i) at income
 omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset
theorem simultaneousPhysicalSeatTollsWithNaturalDivisors (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:c.menu=naturalDivisors)(all:allPayments c m)(owners:Finset Cell):
 c.scale*original q + (∑i∈owners,(c.row i+c.col (q i)-c.salary i (q i)))≤c.total:=by
 have positive (j:Cell):0≤c.row j+c.col (q j)-c.salary j (q j):=by
  apply sub_nonneg.mpr
  exact of_decide_eq_true (everyRelevantRow c m seats all j) (q j) (c.permitted q held per j)
 have one:(∑i∈owners,(c.row i+c.col (q i)-c.salary i (q i)))≤(∑i,c.row i)+(∑s,c.col s)-∑i,c.salary i (q i):=calc
  _≤ ∑i:Cell,(c.row i+c.col (q i)-c.salary i (q i)):=by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ owners) (fun j _ _=>positive j)
  _= _:=by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp q c.col]
 have actual:(∑j,prize c.scale c.pay j (q j))=∑j,c.salary j (q j):=
  Finset.sum_congr rfl fun j _=>salaryFromUniversalMenu c j (q j) menu (everyRelevantBill c m seats all)
 have floor:=Finset.sum_le_sum (s:=Icc 1 40) (genuineBillForOneDivisor c q m pos held seats all)
 rw [exactPayroll,actual]
 change _ ≤ ((∑j,c.row j)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
 omega

theorem oneOriginalPaidOwnerAllowsOnlyARegionWithNaturalDivisors (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:c.menu=naturalDivisors)(all:allPayments c m)(i:Cell)(P:Cell→Prop)(target:ℤ)
 (enough:target≤c.scale*original q)
 (outside:∀s,c.extra i s=true → ¬P s → c.total < target+(c.row i+c.col s-c.salary i s)):
 P (q i):=by
 by_contra neg
 have inv:=simultaneousPhysicalSeatTollsWithNaturalDivisors c q m pos held per seats menu all ({i}:Finset Cell)
 simp only [Finset.sum_singleton] at inv
 have bad:=outside (q i) (per i) neg
 omega

theorem sumOfPaidRowGapsAndActualDivisorWithNaturalDivisors (c:Sheet)(q:Board)(m:ℕ)
    (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
    (menu:c.menu=naturalDivisors)(all:allPayments c m)(pos:0<c.scale)
    (T:Finset Cell)(d:ℕ)(hd:d∈Icc 1 40) :
    c.scale*original q + (∑i∈T,gap c i (q i)) + (bank c.scale c.pay q d-c.low d) ≤ c.total := by
  have hg (i:Cell):0≤gap c i (q i) := sub_nonneg.mpr (of_decide_eq_true
    (everyRelevantRow c m seats all i) (q i) (c.permitted q held per i))
  have sub : (∑i∈T,gap c i (q i)) ≤ ∑i,gap c i (q i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _=>hg i)
  have ex:=Finset.single_le_sum (s:=Icc 1 40) (f:=fun a=>bank c.scale c.pay q a-c.low a)
    (fun a ha=>sub_nonneg.mpr (genuineBillForOneDivisor c q m pos held seats all a ha)) hd
  have wage:(∑i,prize c.scale c.pay i (q i))=∑i,c.salary i (q i):=
    Finset.sum_congr rfl fun i _=>salaryFromUniversalMenu c i _ menu (everyRelevantBill c m seats all)
  rw [Finset.sum_sub_distrib] at ex
  simp only [gap, Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp] at sub
  rw [exactPayroll,wage]
  change _ ≤ ((∑i,c.row i)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
  simp only [gap,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  omega

theorem oneRepricedPhysicalBankWithNaturalDivisors (c:Sheet)(q:Board)(m d:ℕ)(dGood:d∈Icc 1 40)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:c.menu=naturalDivisors)(all:allPayments c m)(pos:0<c.scale)
 (w:Cell→Cell→ℤ)(floor:ℤ)(income:floor ≤ bank c.scale (fun _=>w) q d)
 (enough:∀i,w i (q i)≤c.pay d i (q i)+gap c i (q i)):
 c.scale*original q + (floor-c.low d) ≤ c.total:=by
 have old:=sumOfPaidRowGapsAndActualDivisorWithNaturalDivisors c q m held per seats menu all pos Finset.univ d dGood
 have transfer : (∑i:Cell,w i (q i))≤ ∑i:Cell,(c.pay d i (q i)+gap c i (q i)):=
  Finset.sum_le_sum (fun i _=>enough i)
 rw [Finset.sum_add_distrib] at transfer
 unfold bank at old
 change floor ≤ c.scale * scatter d q + ∑i, w i (q i) at income
 omega

end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
open Finset SharedBank
inductive Piece where
 | axis (which:Bool)(row:Array ℤ)
 | cell (w:Array ℤ)
 | one (r u v:ℤ)
def axisParts(v:AxisPrices)(i:Cell):List Piece:=
 let j:=v.p.slot i
 if j<v.p.unpinned.size then [.axis v.a (v.rows[j]?.getD #[])] else []
def pieces(t:Tariff)(r:ℤ)(i:Cell):List Piece:= match t with
 | .parity|.frozen _=>[]
 | .one z a=>if i=a then [.one r z.offX z.offY] else []
 | .two p=>(if i=p.a then [.cell p.wageA]else[])++(if i=p.b then [.cell p.wageB]else[])
 | .axes v w=>axisParts v i++axisParts w i
def price(s:Cell):Piece→ℤ
 | .axis a v=>v[(coordinate a s).val]?.getD 0
 | .cell w=>valueAt w s
 | .one r u v=> -(r*((u+x s)^2+(v+y s)^2))
theorem trueAxisParts (v:AxisPrices)(i s:Cell):((axisParts v i).map (price s)).sum=v.fee i s:=by
 by_cases h:v.p.slot i<v.p.unpinned.size <;> simp [axisParts,AxisPrices.fee,singleAxisDue,h,price,RealPhysicalNineAxis.get]
theorem truePieces (t:Tariff)(r:ℤ)(i s:Cell):((pieces t r i).map (price s)).sum=t.wage r i s:=by
 cases t with
 | parity=>rfl
 | frozen z=>rfl
 | one z a=>by_cases h:i=a <;> simp [pieces,Tariff.wage,singleFee,price,h]
 | two p=>
   by_cases ha:i=p.a <;> by_cases hb:i=p.b <;> simp [pieces,Tariff.wage,PairPrices.fee,twoRowFee,ha,hb,price]
   all_goals split <;> simp [price]
 | axes v w=>simp [pieces,Tariff.wage,List.map_append,List.sum_append,trueAxisParts]
def charges(c:Sheet)(i:Cell)(ds:List ℕ):List Piece:=ds.flatMap fun d=>pieces (c.purse d) (c.rate d) i
theorem trueCharges(c:Sheet)(i s:Cell)(ds:List ℕ)(h:ds.Nodup):((charges c i ds).map (price s)).sum=∑d∈ds.toFinset,c.pay d i s:=by
 induction ds with
 | nil=>simp [charges]
 | cons d t ih=>
  have ht:=List.nodup_cons.mp h
  have rest:=ih ht.2
  simpa [charges,List.map_append,List.sum_append,truePieces,ht.1,Sheet.pay] using congrArg (fun z:ℤ=>(c.purse d).wage (c.rate d) i s+z) rest
def divisorsAt(i:Cell):List ℕ:=((List.range 40).map (fun n=>n+1)).filter (fun d=>decide (d∣i.val+1))
theorem uniqueDivisors:∀i:Cell,(divisorsAt i).Nodup:=by decide +kernel
theorem actualDivisors:∀i:Cell,(divisorsAt i).toFinset=(Icc 1 40).filter (fun d:ℕ=>d∣i.val+1):=by decide +kernel
theorem physicallyListed (c:Sheet)(i s:Cell)(menu:c.menu=naturalDivisors):
 c.salary i s=c.scale*fastMass i*(x s^2+y s^2)+((charges c i (divisorsAt i)).map (price s)).sum:=by
 rw [trueCharges _ _ _ _ (uniqueDivisors i),Sheet.salary]
 have ee:c.contributors i=(divisorsAt i).toFinset:=by
  unfold Sheet.contributors;rw [menu,trueUniversalMenu,actualDivisors]
 rw [ee]
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
open SharedBank
def signedIndex(k:Fin 9):ℤ:=2*(k.val:ℤ)-8
def axisValue (t:Bool)(k:Fin 9):Piece→ℤ
 | .axis a row=>if a=t then row[k.val]?.getD 0 else 0
 | .cell _=>0
 | .one r u v=> -(r*((if t then v else u)+signedIndex k)^2)
def wholeCell(s:Cell):Piece→ℤ
 | .cell w=>valueAt w s
 | _=>0
theorem separateOne(k:Piece)(s:Cell):price s k=axisValue false (coordinate false s) k+
 axisValue true (coordinate true s) k+wholeCell s k:=by
 cases k with
 | axis a r=>cases a <;> simp [price,axisValue,wholeCell]
 | cell w=>simp [price,axisValue,wholeCell]
 | one r u v=>
   have ex:signedIndex (coordinate false s)=x s:=(signedIsCoordinate false s).symm
   have ey:signedIndex (coordinate true s)=y s:=(signedIsCoordinate true s).symm
   simp only [price,axisValue,wholeCell,Bool.false_eq_true,if_false,if_true,ex,ey]
   ring
def cashOnly : Piece→Option (Array ℤ)
 | .cell w=>some w
 | _=>none
def totalAt(s:Cell)(ls:List (Array ℤ)):ℤ:=(ls.map (fun x=>valueAt x s)).sum
theorem splitAll(ls:List Piece)(s:Cell):(ls.map (price s)).sum=
 (ls.map (axisValue false (coordinate false s))).sum+
 (ls.map (axisValue true (coordinate true s))).sum+totalAt s (ls.filterMap cashOnly):=by
 induction ls with
 | nil=>simp [totalAt]
 | cons x xs ih=>
  have hx:=separateOne x s
  cases x <;> simp [List.filterMap_cons,cashOnly,totalAt,List.map_cons,List.sum_cons,wholeCell] at hx ih ⊢ <;> linarith
def nine (f:Fin 9→ℤ):Array ℤ:=((List.finRange 9).map f).toArray
theorem atNine (f:Fin 9→ℤ)(k:Fin 9):(nine f)[k.val]?.getD 0=f k:=by simp [nine,List.getElem?_eq_getElem,k.isLt]
structure PhysicalRows where
 rowTariff : Array ℤ
 colTariff : Array ℤ
 exceptionallyCoupled : List (Array ℤ)
def compileOwner(c:Sheet)(i:Cell):PhysicalRows:=
 let ls:=charges c i (divisorsAt i)
 let mass:=c.scale*fastMass i
 ⟨nine (fun k=>mass*signedIndex k^2+(ls.map (axisValue false k)).sum),
  nine (fun k=>mass*signedIndex k^2+(ls.map (axisValue true k)).sum),ls.filterMap cashOnly⟩
def atSeat(p:PhysicalRows)(s:Cell):ℤ:=
 (p.rowTariff[(coordinate false s).val]?.getD 0)+(p.colTariff[(coordinate true s).val]?.getD 0)+totalAt s p.exceptionallyCoupled
theorem correctTable(c:Sheet)(i s:Cell)(menu:c.menu=naturalDivisors):c.salary i s=atSeat (compileOwner c i) s:=by
 have ex:signedIndex (coordinate false s)=x s:=(signedIsCoordinate false s).symm
 have ey:signedIndex (coordinate true s)=y s:=(signedIsCoordinate true s).symm
 rw [physicallyListed c i s menu,splitAll]
 simp only [atSeat,compileOwner,atNine,ex,ey]
 ring
def ownerPaid(c:Sheet)(m:ℕ)(i:Cell):Bool:=
 let rates:=compileOwner c i
 (List.finRange 81).all fun s=>if c.quickAllow m i s then decide (atSeat rates s≤c.row i+c.col s) else true
theorem ownerPaidIsTruePhysicalRow(c:Sheet)(m:ℕ)(i:Cell)(menu:c.menu=naturalDivisors)(paid:ownerPaid c m i=true):c.simpleRow m i=true:=by
 apply List.all_eq_true.mpr
 intro s hs
 have real:=List.all_eq_true.mp paid s hs
 simpa only [correctTable c i s menu] using real
def originalOwnerPage(c:Sheet)(m:ℕ)(j:Fin 9):Bool:=(List.finRange 9).all fun k=>ownerPaid c m (tile j k)
theorem genuineWages(c:Sheet)(m:ℕ)(j:Fin 9)(menu:c.menu=naturalDivisors)(h:originalOwnerPage c m j=true):paidOwnerPage c m j=true:=by
 apply List.all_eq_true.mpr
 intro k hk
 exact ownerPaidIsTruePhysicalRow _ _ _ menu (List.all_eq_true.mp h k hk)
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
open SharedBank FactoredOwners
abbrev Id := Fin 9
def mr (s:Cell):Id:=coordinate false s
def mc (s:Cell):Id:=coordinate true s
theorem rebuilt (s:Cell):tile (mr s) (mc s)=s:=by revert s;decide +kernel
theorem px (s:Cell):signedIndex (mr s)=x s:=(signedIsCoordinate false s).symm
theorem py (s:Cell):signedIndex (mc s)=y s:=(signedIsCoordinate true s).symm

def top:ℤ:=2^60
def columnCost (rate v:ℤ)(w:Array ℤ)(b p k:Id):ℤ:=
 rate*(v+signedIndex b+signedIndex k)^2+valueAt w (tile p k)
def entry (ok:Cell→Bool)(rate v:ℤ)(w:Array ℤ)(skip:Bool)(b p k:Id):ℤ:=
 if ok (tile p k) && !(skip && b==k) then columnCost rate v w b p k else top
def floorAt (ok:Cell→Bool)(r v:ℤ)(w:Array ℤ)(skip:Bool)(b p:Id):ℤ:=
 ((List.finRange 9).map (entry ok r v w skip b p)).foldl min top
theorem isFloor (ok:Cell→Bool)(r v:ℤ)(w:Array ℤ)(skip:Bool)(b p k:Id)
 (h:ok (tile p k)=true)(apart:skip=true→b≠k):
 floorAt ok r v w skip b p ≤ columnCost r v w b p k:=by
 apply RealPhysicalNineAxis.SelfPaid.foldMinMember
 apply List.mem_map.mpr
 refine ⟨k,List.mem_finRange _,?_⟩
 cases skip with
 | false=>simp [entry,h]
 | true=>simp [entry,h,apart rfl]

def matrix (f:Id→Id→ℤ):Array (Array ℤ):=Array.ofFn fun b=>nine (f b)
def cell (a:Array (Array ℤ))(b p:Id):ℤ:=((a[b.val]?.getD #[])[p.val]?).getD 0
theorem lookup (f:Id→Id→ℤ)(b p:Id):cell (matrix f) b p=f b p:=by
 simp [matrix,cell,Array.getElem?_eq_getElem,b.isLt,atNine]

def trueBill (okA okB:Cell→Bool)(r u v lim:ℤ)(w z:Array ℤ):Bool:=
 let full:=matrix (floorAt okB r v z false)
 let apart:=matrix (floorAt okB r v z true)
 (List.finRange 81).all fun s=>if okA s then (List.finRange 9).all fun p=>
    decide (lim≤r*(u+x s+signedIndex p)^2 + valueAt w s +
     cell (if mr s=p then apart else full) (mc s) p) else true

theorem paysRows (okA okB:Cell→Bool)(r u v lim:ℤ)(w z:Array ℤ)
 (paid:trueBill okA okB r u v lim w z=true)(s:Cell):
 pairSeatRows okA okB r u v lim w z s=true:=by
 unfold pairSeatRows
 split
 next ha=>
  apply List.all_eq_true.mpr
  intro t _
  split
  next ht=>
   apply decide_eq_true
   obtain ⟨hb,hne⟩:=Bool.and_eq_true_iff.mp ht
   have ne:s≠t:=by simpa using hne
   have hg:=List.all_eq_true.mp paid s (List.mem_finRange _)
   simp only [ha,if_true] at hg
   have hp:=of_decide_eq_true (List.all_eq_true.mp hg (mr t) (List.mem_finRange _))
   have ht':okB (tile (mr t) (mc t))=true:=by simpa only [rebuilt] using hb
   by_cases same:mr s=mr t
   · have ac:mc s≠mc t:=by
       intro h
       exact ne (calc s=tile (mr s) (mc s):=(rebuilt s).symm
                      _=tile (mr t) (mc t):=by rw [same,h]
                      _=t:=rebuilt t)
     have low:=isFloor okB r v z true (mc s) (mr t) (mc t) ht' (fun _=>ac)
     simp only [same,if_pos,lookup,px] at hp
     simp only [columnCost,py,rebuilt] at low
     unfold physicalPairBill
     nlinarith only [hp,low]
   · have low:=isFloor okB r v z false (mc s) (mr t) (mc t) ht' (by simp)
     simp only [if_neg same,lookup,px] at hp
     simp only [columnCost,py,rebuilt] at low
     unfold physicalPairBill
     nlinarith only [hp,low]
  next=>rfl
 next=>rfl
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
end
end ElevenPhysicalPinsNearBoard

end
section
namespace ElevenPhysicalPinsNearBoard
section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant
open Finset
theorem foldBound (b d:ℤ)(l:List ℤ)(v:ℤ)(start:b≤d*v)(other:∀x∈l,b≤d*x):
 b≤d*l.foldl min v:=by
 induction l generalizing v with
 | nil => exact start
 | cons a t ih =>
   change b≤d*t.foldl min (min v a)
   apply ih
   · rcases le_total v a with h|h
     · simpa [min_eq_left h] using start
     · simpa [min_eq_right h] using other a (by simp)
   · exact fun x hx=>other x (List.mem_cons_of_mem _ hx)
theorem computeDominates (rows:Table)(large d:ℤ)(n:ℕ)(p:ℕ→ℕ→ℤ)(pos:0<d)
 (origin:p 0 0≤0)(infinity:∀j≤n,∀z≤8*j,p j z≤d*large)
 (arc:∀j<n,∀z≤8*j,∀c:Fin 9,p (j+1) (z+c.val)≤p j z+d*get rows j c.val):
 ∀j≤n,∀z≤8*j,p j z≤d*look (compute rows large j) z:=by
 intro j
 induction j with
 | zero =>
   intro _ z hz
   have e:z=0:=by omega
   subst z
   simpa [look,compute] using origin
 | succ j ih =>
   intro hj z hz
   have h: z<8*(j+1)+1:=by omega
   let old:=compute rows large j
   let vals:List ℤ:=(List.finRange 9).map (proposed rows large j old z)
   have lower:p (j+1) z≤d*vals.foldl min large:=by
     apply foldBound _ _ _ _ (infinity _ hj _ hz)
     intro t ht
     obtain ⟨c,_,rfl⟩:=List.mem_map.mp ht
     dsimp only [proposed]
     split
     next cond =>
       obtain ⟨left,small⟩:=cond
       have rest:=ih (by omega) (z-c.val) small
       have one:=arc j (by omega) (z-c.val) small c
       rw [Nat.sub_add_cancel left] at one
       dsimp only [old]
       rw [mul_add]
       linarith
     next no => exact infinity _ hj _ hz
   simpa [vals,old,look,compute,next,h] using lower
theorem ordinaryFinalCheckOfPotentials (rows:Table)(large d:ℤ)(n:ℕ)(p:ℕ→ℕ→ℤ)(rate shift floor:ℤ)(pos:0<d)
 (origin:p 0 0≤0)(infinity:∀j≤n,∀z≤8*j,p j z≤d*large)
 (arc:∀j<n,∀z≤8*j,∀c:Fin 9,p (j+1) (z+c.val)≤p j z+d*get rows j c.val)
 (last:∀z≤8*n,d*floor≤d*tax rate shift z+p n z):
 finalCheck n rate shift floor large rows=true:=by
 unfold finalCheck
 apply List.all_eq_true.mpr
 intro z hz
 have bound:z≤8*n:=by have:=List.mem_range.mp hz;omega
 have h:=computeDominates rows large d n p pos origin infinity arc n (by omega) z bound
 have t:=last z bound
 apply decide_eq_true
 by_contra! deny
 have neg:=mul_lt_mul_of_pos_left deny pos
 rw [mul_add] at neg
 linarith
/-- Each row gives eight one-dimensional inequalities. There is no arc-by-arc recomputation
when a single slope lies below all actual numbered salaries. -/
def affine (a:ℤ)(g:Array ℤ)(j z:ℕ):ℤ:=a*(z:ℤ)+∑i∈range j,look g i
theorem affineArc (a d:ℤ)(g:Array ℤ)(n:ℕ)(rows:Table)
 (per:∀j<n,∀c:Fin 9,look g j+a*(c.val:ℤ)≤d*get rows j c.val):
 ∀j<n,∀z≤8*j,∀c:Fin 9,affine a g (j+1) (z+c.val)≤affine a g j z+d*get rows j c.val:=by
 intro j hj z _ c
 have h:=per j hj c
 simp only [affine,Finset.sum_range_succ,Nat.cast_add,mul_add]
 linarith
end RealPhysicalNineAxis.SelfPaid.RationalMinorant
end

section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
def bill (A s a u : ℤ) := A*(s+2*u)^2+a*u
theorem lowerAtCheckedSeat (A s a limit k z:ℤ) (hA:0≤A)(lim0:0≤z)(lim1:z≤limit)
 (left:k=0 ∨ 4*A*(s+2*k-1)+a≤0)
 (right:k=limit ∨ 0≤4*A*(s+2*k+1)+a) : bill A s a k≤bill A s a z := by
 have ident:bill A s a z-bill A s a k=(z-k)*(4*A*(s+z+k)+a):=by unfold bill;ring
 rw [←sub_nonneg,ident]
 rcases lt_trichotomy k z with lk|eq|rk
 · have one:0≤z-k-1:=by omega
   have rs:=right.resolve_left (by omega)
   have extra:=mul_nonneg (show 0≤4*A by positivity) one
   have q:0≤4*A*(s+z+k)+a:=by nlinarith only [rs,extra]
   exact mul_nonneg (by omega) q
 · simp [eq]
 · have one:0≤k-z-1:=by omega
   have ls:=left.resolve_left (by omega)
   have extra:=mul_nonneg (show 0≤4*A by positivity) one
   have q:4*A*(s+z+k)+a≤0:=by nlinarith only [ls,extra]
   exact mul_nonneg_of_nonpos_of_nonpos (by omega) q
end RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
end

section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
def least (W:Table)(j:ℕ)(a:ℤ):ℤ :=
 ((List.range 9).map fun c=>840*get W j c-a*(c:ℤ)).foldl min (840*get W j 0)
theorem least_le (W:Table)(j:ℕ)(a:ℤ)(c:Fin 9):least W j a≤840*get W j c.val-a*(c.val:ℤ):=by
 apply foldMinMember
 exact List.mem_map.mpr ⟨c.val,List.mem_range.mpr c.isLt,rfl⟩
def balance (W:Table)(a:ℤ):ℕ→ℤ
 | 0 => 0
 | j+1 => balance W a j+least W j a
def allowance (W:Table):ℕ→ℤ
 | 0 => 0
 | j+1 => allowance W j+max 0 (840*get W j 0)
theorem allowance_mono(W:Table):Monotone (allowance W):=by
 apply monotone_nat_of_le_succ
 intro j
 have h:=le_max_left (0:ℤ) (840*get W j 0)
 simp only [allowance]
 omega
theorem balance_le(W:Table)(a:ℤ)(j:ℕ):balance W a j≤allowance W j:=by
 induction j with
 | zero=>rfl
 | succ j ih=>
  have h:=foldMinStart ((List.range 9).map fun c=>840*get W j c-a*(c:ℤ)) (840*get W j 0)
  have h':least W j a ≤ max 0 (840*get W j 0):=le_trans h (le_max_right _ _)
  exact add_le_add ih h'
def roof (W:Table)(a:ℤ)(j z:ℕ):ℤ:=balance W a j+a*(z:ℤ)
def onePoint (W:Table)(n:ℕ)(a r s f large:ℤ)(k:ℕ):Prop :=
 0≤r ∧ k≤8*n ∧ allowance W n + max 0 a * ((8*n:ℕ):ℤ)≤840*large ∧
 (k=0 ∨ 4*(840*r)*(s+2*(k:ℤ)-1)+a≤0) ∧
 (k=8*n ∨ 0≤4*(840*r)*(s+2*(k:ℤ)+1)+a) ∧
 840*f≤bill (840*r) s a (k:ℤ)+balance W a n
instance (W:Table)(n:ℕ)(a r s f large:ℤ)(k:ℕ):Decidable (onePoint W n a r s f large k):=by unfold onePoint;infer_instance
theorem certifiesAll (W:Table)(n:ℕ)(a r s f large:ℤ)(k:ℕ)
 (h:onePoint W n a r s f large k):finalCheck n r s f large W=true:=by
 obtain ⟨hr,_,hroof,left,right,paid⟩:=h
 apply ordinaryFinalCheckOfPotentials W large 840 n (roof W a) r s f (by decide)
 · simp [roof,balance]
 · intro j hj z hz
   have b:=le_trans (balance_le W a j) (allowance_mono W hj)
   have az: a*(z:ℤ) ≤ max 0 a*((8*n:ℕ):ℤ):=by
    calc a*(z:ℤ) ≤ max 0 a*(z:ℤ):=mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
         _ ≤ max 0 a*((8*n:ℕ):ℤ):=mul_le_mul_of_nonneg_left (by exact_mod_cast (show z≤8*n by omega)) (le_max_left _ _)
   exact le_trans (add_le_add b az) hroof
 · intro j _ z _ c
   have step:=least_le W j a c
   simp only [roof,balance,Nat.cast_add,mul_add]
   linarith only [step]
 · intro z hz
   have zl:(0:ℤ)≤(z:ℤ):=by positivity
   have zu:(z:ℤ)≤((8*n:ℕ):ℤ):=by exact_mod_cast hz
   have h:=lowerAtCheckedSeat (840*r) s a ((8*n:ℕ):ℤ) (k:ℤ) (z:ℤ) (by positivity) zl zu
     (left.imp (fun e=>by exact_mod_cast e) id)
     (right.imp (fun e=>by exact_mod_cast e) id)
   unfold bill at paid h
   unfold tax roof
   nlinarith only [paid,h]
end RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
end

section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant.ExplicitOriginalPrefix
/-- Each prefix is provided explicitly, but both adjacent entries are checked against
each actual original eight-coordinate row; no cumulative prices are trusted. -/
def pot (offset:Array ℤ)(a:ℤ)(j z:ℕ):ℤ:=look offset j+a*(z:ℤ)
def test(rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ):Prop:=
  0<d ∧ look v 0≤0 ∧
  (∀j:Fin (n+1),look v j.val+max 0 (a*((8*j.val:ℕ):ℤ))≤d*large) ∧
  (∀j:Fin n,∀c:Fin 9,look v (j.val+1)+a*(c.val:ℤ)≤look v j.val+d*get rows j.val c.val) ∧
  (∀z:Fin (8*n+1),d*floor≤d*tax rate shift z.val+pot v a n z.val)
instance(rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ):Decidable (test rows n d a rate shift floor large v):=by unfold test;infer_instance
theorem sound (rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ)
 (ok:test rows n d a rate shift floor large v):finalCheck n rate shift floor large rows=true:=by
 obtain ⟨hd,h0,hmax,hstep,hend⟩:=ok
 apply ordinaryFinalCheckOfPotentials rows large d n (pot v a) rate shift floor hd
 · simpa only [pot,Nat.cast_zero,mul_zero,add_zero] using h0
 · intro j hj z hz
   have base:=hmax ⟨j,by omega⟩
   have bound:a*(z:ℤ) ≤ max 0 (a*((8*j:ℕ):ℤ)):=by
    rcases le_total 0 a with ha|ha
    · exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hz) ha) (le_max_right _ _)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg ha (by positivity)) (le_max_left _ _)
   dsimp only at base
   unfold pot
   linarith only [base,bound]
 · intro j hj z _ c
   have step:=hstep ⟨j,hj⟩ c
   dsimp only at step
   simp only [pot,Nat.cast_add,mul_add]
   linarith
 · intro z hz
   exact hend ⟨z,by omega⟩
end RealPhysicalNineAxis.SelfPaid.RationalMinorant.ExplicitOriginalPrefix

namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank RealPhysicalNineAxis.SelfPaid.RationalMinorant
theorem physicalAxisFromPrefix(v:AxisPrices)(f:Frame)(r a:ℤ)(w:Array ℤ)
 (shift:(∑j∈range v.p.pinned.size,signed v.a (f.pos (v.p.frozen j)))-8*(v.p.unpinned.size:ℤ)=v.shift)
 (cert:ExplicitOriginalPrefix.test v.rows v.p.unpinned.size 840 a r v.shift v.floor v.large w):v.numerics f r:=
 ⟨shift,ExplicitOriginalPrefix.sound _ _ _ _ _ _ _ _ _ cert⟩
theorem axesPaidFromTwoOriginalPrefixes(t:Tariff)(x y:AxisPrices)(f:Frame)(m d:ℕ)(r:ℤ)(same:t=.axes x y)
 (hx:x.a=false)(hy:y.a=true)(xt:x.p.truth f d)(yt:y.p.truth f d)(xn:x.numerics f r)(yn:y.numerics f r):t.quickAccept f m d r=true:=by
 rw [same];exact decide_eq_true ⟨hx,hy,xt,xn,yt,yn⟩
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank RealPhysicalNineAxis.SelfPaid.RationalMinorant
def minimumBill(v:AxisPrices)(f:Frame)(r a:ℤ)(k:ℕ):Prop :=
 (∑j∈range v.p.pinned.size,signed v.a (f.pos (v.p.frozen j)))-8*(v.p.unpinned.size:ℤ)=v.shift ∧
 PhysicalOneCoordinate.onePoint v.rows v.p.unpinned.size a r v.shift v.floor v.large k
instance(v:AxisPrices)(f:Frame)(r a:ℤ)(k:ℕ):Decidable (minimumBill v f r a k):=by unfold minimumBill;infer_instance
theorem enoughAtOneSeat(v:AxisPrices)(f:Frame)(r a:ℤ)(k:ℕ)(h:minimumBill v f r a k):v.numerics f r:=
 ⟨h.1,PhysicalOneCoordinate.certifiesAll _ _ _ _ _ _ _ _ h.2⟩
def exactPairAtMinimum(t:Tariff)(f:Frame)(m d:ℕ)(r a b:ℤ)(k l:ℕ):Bool:=
 match t with | .axes x y=>decide (x.a=false ∧ y.a=true ∧ x.p.truth f d ∧ y.p.truth f d ∧ minimumBill x f r a k ∧ minimumBill y f r b l) | _=>false
theorem acceptsTheOriginalBank (t:Tariff)(f:Frame)(m d:ℕ)(r a b:ℤ)(k l:ℕ)
 (h:exactPairAtMinimum t f m d r a b k l=true):t.quickAccept f m d r=true:=by
 cases t with
 | parity=>simp [exactPairAtMinimum] at h
 | frozen z=>simp [exactPairAtMinimum] at h
 | one z w=>simp [exactPairAtMinimum] at h
 | two z=>simp [exactPairAtMinimum] at h
 | axes x y=>
   obtain ⟨xa,ya,xt,yt,xr,yr⟩:=of_decide_eq_true h
   exact axesPaidFromTwoOriginalPrefixes _ x y f m d r rfl xa ya xt yt (enoughAtOneSeat x f r a k xr) (enoughAtOneSeat y f r b l yr)
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def actualDonorsAtNineFrame(f:Frame)(d:ℕ):Donors:=
 let ary:List Cell:=(List.finRange 81).filter fun j=>decide (d ∣ j.val+1)
 let available:=ary.filter fun i=>decide (i ∉ f.pinned)
 let frozen:=ary.filter fun i=>decide (i ∈ f.pinned)
 ⟨available.toArray,frozen.toArray,((List.finRange 81).map fun i=>available.idxOf i).toArray⟩
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def actualMinimumCostAtSlope(rows:RealPhysicalNineAxis.Table)(j:ℕ)(a:ℤ):ℤ:=
 (List.range 9).foldl (fun best c=>min best (840*RealPhysicalNineAxis.get rows j c-a*(c:ℤ))) (840*RealPhysicalNineAxis.get rows j 0)
def actualCumulativePrefixes(rows:RealPhysicalNineAxis.Table)(n:ℕ)(a:ℤ):Array ℤ:=
 (List.range n).foldl (fun (v:Array ℤ) j=>v.push (v.back!+actualMinimumCostAtSlope rows j a)) #[0]
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank
def seatEntry(l:List Cell)(i:ℕ):Cell:=l[i]?.getD 0
theorem seatEntry_eq(l:List Cell)(i:ℕ)(hi:i<l.length):seatEntry l i=l[i]:=by
 simp [seatEntry,List.getElem?_eq_getElem hi]
theorem supportOfPhysicalList(l:List Cell):supported l.length (seatEntry l)=l.toFinset:=by
 ext i
 simp only [supported,Finset.mem_image,Finset.mem_range,List.mem_toFinset]
 constructor
 · rintro ⟨j,hj,rfl⟩
   rw [seatEntry_eq _ _ hj]
   exact List.getElem_mem hj
 · intro h
   obtain ⟨j,hj,e⟩:=List.mem_iff_getElem.mp h
   exact ⟨j,hj,(seatEntry_eq _ _ hj).trans e⟩
theorem separatePhysicalList(l:List Cell)(h:l.Nodup):separate l.length (seatEntry l):=by
 intro j hj k hk eq
 have hj':j<l.length:=Finset.mem_range.mp hj
 have hk':k<l.length:=Finset.mem_range.mp hk
 exact h.getElem_inj_iff.mp (by simpa only [seatEntry_eq _ _ hj',seatEntry_eq _ _ hk'] using eq)
def physicalDonorsFromLists (u v:List Cell):Donors :=
 ⟨u.toArray,v.toArray,((List.finRange 81).map fun i=>u.idxOf i).toArray⟩
theorem trueUnpaid (u v:List Cell)(i:ℕ):(physicalDonorsFromLists u v).free i=seatEntry u i:=by simp [physicalDonorsFromLists,Donors.free,seatEntry]
theorem trueHeld (u v:List Cell)(i:ℕ):(physicalDonorsFromLists u v).frozen i=seatEntry v i:=by simp [physicalDonorsFromLists,Donors.frozen,seatEntry]
theorem trueSlot (u v:List Cell)(i:Cell):(physicalDonorsFromLists u v).slot i=u.idxOf i:=by
 simp [physicalDonorsFromLists,Donors.slot,List.getElem?_eq_getElem,i.isLt]
theorem genuinePrintedOwnerLists (f:Frame)(d:ℕ):(actualDonorsAtNineFrame f d).truth f d:=by
 let xs:List Cell:=(List.finRange 81).filter fun i=>decide (d∣i.val+1)
 let u:=xs.filter fun i=>decide (i ∉ f.pinned)
 let v:=xs.filter fun i=>decide (i ∈ f.pinned)
 change (physicalDonorsFromLists u v).truth f d
 have hu:u.Nodup:=((List.nodup_finRange 81).filter _).filter _
 have hv:v.Nodup:=((List.nodup_finRange 81).filter _).filter _
 have su:(physicalDonorsFromLists u v).unpinned.size=u.length:=by simp [physicalDonorsFromLists]
 have sv:(physicalDonorsFromLists u v).pinned.size=v.length:=by simp [physicalDonorsFromLists]
 unfold Donors.truth
 simp only [su,sv,funext (trueUnpaid u v),funext (trueHeld u v),supportOfPhysicalList,trueSlot]
 refine ⟨?_,?_,separatePhysicalList u hu,separatePhysicalList v hv,?_,?_⟩
 · ext i
   simp [labels,u,v,xs]
   tauto
 · rw [Finset.disjoint_left]
   intro i h1 h2
   simp [u,v] at h1 h2
   tauto
 · intro j hj
   have p:seatEntry v j∈v:=by rw [seatEntry_eq _ _ (Finset.mem_range.mp hj)];exact List.getElem_mem _
   simpa [v] using (List.mem_filter.mp p).2
 · intro i j
   have hj : j.val<u.length:=by simpa [physicalDonorsFromLists] using j.isLt
   rw [seatEntry_eq u j.val hj]
   constructor
   · intro eq
     subst i
     exact (List.get_idxOf hu ⟨j.val,hj⟩).symm
   · intro eq
     have hi:u.idxOf i<u.length:=by omega
     have e:u[u.idxOf i]=i:=List.idxOf_get hi
     simpa only [←eq] using e.symm
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def trueAxis (f:Frame)(d:ℕ)(v:AxisPrices):AxisPrices := {v with p:=actualDonorsAtNineFrame f d}
def canonicalPurse (t:Tariff)(f:Frame)(d:ℕ):Tariff:= match t with
 | .axes x y=>.axes (trueAxis f d x) (trueAxis f d y)
 | t=>t
abbrev Contact := (ℤ×ℕ)×(ℤ×ℕ)
def numericalPayment(x y:AxisPrices)(f:Frame)(r:ℤ)(w:Option Contact):Prop :=
 match w with
 | some ((a,k),(b,l))=>minimumBill x f r a k ∧ minimumBill y f r b l
 | none=>x.numerics f r ∧ y.numerics f r
instance (x y:AxisPrices)(f:Frame)(r:ℤ)(w:Option Contact):Decidable (numericalPayment x y f r w):=by
 cases w with | none=>unfold numericalPayment;infer_instance | some p=>rcases p with ⟨⟨a,k⟩,⟨b,l⟩⟩;unfold numericalPayment;infer_instance
def originalBill (t:Tariff)(f:Frame)(m d:ℕ)(r:ℤ)(w:Option Contact):Bool:= match t with
 | .axes x y=>decide (x.a=false ∧ y.a=true ∧ numericalPayment (trueAxis f d x) (trueAxis f d y) f r w)
 | t=>t.quickAccept f m d r
theorem originalBillPays (t:Tariff)(f:Frame)(m d:ℕ)(r:ℤ)(w:Option Contact)
 (h:originalBill t f m d r w=true):(canonicalPurse t f d).quickAccept f m d r=true:=by
 cases t with
 | parity=>exact h
 | frozen z=>exact h
 | one z w=>exact h
 | two z=>exact h
 | axes x y=>
   obtain ⟨xa,ya,Z⟩:=of_decide_eq_true h
   apply axesPaidFromTwoOriginalPrefixes _ (trueAxis f d x) (trueAxis f d y) f m d r rfl xa ya (genuinePrintedOwnerLists f d) (genuinePrintedOwnerLists f d)
   · cases w with
     | none=>exact Z.1
     | some p=>rcases p with ⟨⟨a,k⟩,⟨b,l⟩⟩;exact enoughAtOneSeat _ f r a k Z.1
   · cases w with
     | none=>exact Z.2
     | some p=>rcases p with ⟨⟨a,k⟩,⟨b,l⟩⟩;exact enoughAtOneSeat _ f r b l Z.2
def physicalContactsPage(c:Sheet)(m:ℕ)(w:ℕ→Option Contact)(j:Fin 10):Bool:=
 (List.finRange 4).all fun k=>let d:=divisor j k;originalBill (c.purse d) c.frame m d (c.rate d) (w d)
theorem allBillsFromPhysicalContacts(c:Sheet)(m:ℕ)(w:ℕ→Option Contact)
 (same:∀(j:Fin 10)(k:Fin 4),let d:=divisor j k;canonicalPurse (c.purse d) c.frame d=c.purse d)
 (owners:∀j:Fin 9,paidOwnerPage c m j=true)
 (bills:∀j:Fin 10,physicalContactsPage c m w j=true):allPayments c m:=by
 refine ⟨owners,?_⟩
 intro j
 apply List.all_eq_true.mpr
 intro k hk
 have g:=List.all_eq_true.mp (bills j) k hk
 have got:=originalBillPays _ _ _ _ _ _ g
 simpa only [same j k] using got
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
open Finset SharedBank
def payInvoice (t:Tariff)(f:Frame)(m d:ℕ)(r:ℤ)(w:Option Contact):Bool:=
 match t with
 | .two p=>decide (p.truth f d ∧
  (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
  (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY ∧
  trueBill (mb m) (mb m) r p.offX p.offY p.floor p.wageA p.wageB=true)
 | _=>originalBill t f m d r w
theorem restoreInvoice (t:Tariff)(f:Frame)(m d:ℕ)(r:ℤ)(w:Option Contact)
 (h:payInvoice t f m d r w=true):originalBill t f m d r w=true:=by
 cases t with
 | parity=>exact h
 | frozen z=>exact h
 | one z w=>exact h
 | axes x y=>exact h
 | two p=>
    obtain ⟨hp,hx,hy,hz⟩:=of_decide_eq_true h
    apply decide_eq_true
    exact ⟨hp,hx,hy,paysRows _ _ _ _ _ _ _ _ hz⟩

def certificatePage(c:Sheet)(m:ℕ)(w:ℕ→Option Contact)(j:Fin 10):Bool:=
 (List.finRange 4).all fun k=>let d:=divisor j k;payInvoice (c.purse d) c.frame m d (c.rate d) (w d)
theorem restorePage (c:Sheet)(m:ℕ)(w:ℕ→Option Contact)(j:Fin 10)(h:certificatePage c m w j=true):
 physicalContactsPage c m w j=true:=by
 apply List.all_eq_true.mpr
 intro k hk
 exact restoreInvoice _ _ _ _ _ _ (List.all_eq_true.mp h k hk)
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
end
end ElevenPhysicalPinsNearBoard

end
section
namespace ElevenPhysicalPinsNearBoard
section
/- The centered coordinates are those of the reduction. Split the ordered
sum before taking its natural-number half, then expand the common divisor
and evaluate each resulting second moment. -/

namespace DelacorteNinePhysicalMomentProof
open Finset

private theorem double {N : ℕ} (f : Fin N → Fin N → ℕ)
    (hf : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    2 * ((∑ i, ∑ j, f i j) / 2) = ∑ i, ∑ j, f i j := by
  let g (i j : Fin N) := if i < j then f i j else 0
  have he : ∀ i j, f i j = g i j + g j i := by
    intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · simp [g, h, h.not_gt]
    · simp [g, hz]
    · simp [g, h, h.not_gt, hf j i]
  have h : (∑ i, ∑ j, f i j) = 2 * ∑ i, ∑ j, g i j := by
    simp only [he, sum_add_distrib, two_mul]
    rw [sum_comm (f := fun i j => g j i)]
  rw [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem divisors {N : ℕ} (i j : Fin N) (hne : i ≠ j) :
    (Nat.gcd (i.val+1) (j.val+1)).divisors =
      (Icc 1 (N/2)).filter (fun d => d ∣ i.val+1 ∧ d ∣ j.val+1) := by
  have hp := Nat.gcd_pos_of_pos_left (j.val+1) (Nat.succ_pos i.val)
  ext d
  rw [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hi,hj⟩,_⟩
    have hd := Nat.pos_of_dvd_of_pos hi (Nat.succ_pos _)
    have hlim (x : Fin N) (hx : d ∣ x.val+1) (h : N/2 < d) : x.val+1 = d := by
      obtain ⟨k,hk⟩ := hx
      rcases k with _|(_|k)
      · simp at hk
      · simpa using hk
      · have := Nat.mul_le_mul_left d (show 2 ≤ k+1+1 by omega)
        omega
    refine ⟨⟨hd, ?_⟩, hi,hj⟩
    by_contra! h
    exact hne (Fin.ext (by have hi₁ := hlim i hi h; have hj₁ := hlim j hj h; omega))
  · exact fun h => ⟨h.2, hp.ne'⟩

private theorem moment {N : ℕ} (s : Finset (Fin N)) (x : Fin N → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j)^2) =
      2 * ((s.card : ℤ) * (∑ i ∈ s, x i ^ 2) - (∑ i ∈ s, x i)^2) := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  ring

end DelacorteNinePhysicalMomentProof

open Finset DelacorteNinePhysicalMomentProof OMA.S_oeis_a261177

/- Adapted from the accepted general normalization, upstream proof adeb4a8e. -/
theorem DelacorteNinePhysicalMomentProof.normalized :
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n × Fin n)),
    let g : Fin (n*n) → Fin n × Fin n := fun i => σ.symm (finProdFinEquiv.symm i)
    let x := fun i => 2 * ((g i).1.val : ℤ) - (n-1 : ℤ)
    let y := fun i => 2 * ((g i).2.val : ℤ) - (n-1 : ℤ)
    4 * (val n (fun p => (finProdFinEquiv (σ p)).val + 1) : ℤ) =
      ∑ d ∈ Icc 1 (n*n/2),
        let s := univ.filter (fun i : Fin (n*n) => d ∣ i.val + 1)
        (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, (x i ^ 2 + y i ^ 2)) -
          (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2) := by
  intro n σ
  let e : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm.trans σ.symm
  let X (i : Fin (n*n)) := ((e i).1.val : ℤ)
  let Y (i : Fin (n*n)) := ((e i).2.val : ℤ)
  let x i := 2 * X i - ((n:ℤ)-1)
  let y i := 2 * Y i - ((n:ℤ)-1)
  let F (i j : Fin (n*n)) := Nat.gcd (i.val+1) (j.val+1) *
    ((X i-X j)^2 + (Y i-Y j)^2).toNat
  let s (d : ℕ) := univ.filter (fun i : Fin (n*n) => d ∣ i.val + 1)
  let D := Icc 1 (n*n/2)
  let A (i j : Fin (n*n)) := (x i - x j)^2 + (y i - y j)^2
  have hz (i) : F i i = 0 := by simp [F]
  have hs (i j) : F i j = F j i := by
    unfold F
    rw [Nat.gcd_comm, show (X i-X j)^2 = (X j-X i)^2 by ring, show (Y i-Y j)^2 = (Y j-Y i)^2 by ring]
  have hv : OMA.S_oeis_a261177.val n (fun p => (finProdFinEquiv (σ p)).val + 1) = (∑ i, ∑ j, F i j) / 2 := by
    unfold OMA.S_oeis_a261177.val
    congr 1
    rw [← Equiv.sum_comp e]
    apply sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp e]
    simp [F, X, Y, e, Nat.mod_add_div]
  have hpair (i j) : 4 * (F i j : ℤ) =
      ∑ d ∈ D, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0 := by
    by_cases h : i = j
    · subst j; simp [hz, A]
    rw [← sum_filter, ← divisors i j h, ← sum_mul, ← Nat.cast_sum, Nat.sum_totient]
    unfold F A x y
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by positivity)]
    ring
  dsimp only
  rw [hv]
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  have he : 2 * (↑((∑ i, ∑ j, F i j) / 2) : ℤ) = ↑(∑ i, ∑ j, F i j) := by
    exact_mod_cast DelacorteNinePhysicalMomentProof.double F hs hz
  rw [mul_left_comm, he]
  conv_lhs => simp only [Nat.cast_sum, mul_sum, hpair]
  conv_rhs => rw [mul_sum]
  rw [show (∑ i, ∑ j, ∑ d ∈ D, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0) =
      ∑ d ∈ D, ∑ i, ∑ j, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0 from by
    rw [sum_comm (s := D)]
    exact sum_congr rfl (fun _ _ => sum_comm)]
  apply sum_congr rfl
  intro d _
  have hsum : (∑ i, ∑ j, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0) =
      (d.totient : ℤ) * ∑ i ∈ s d, ∑ j ∈ s d, A i j := by
    simp only [s, sum_filter, mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : d ∣ i.val+1 <;> simp [hi, mul_sum]
  rw [hsum]
  simp only [A, sum_add_distrib, moment]
  change _ = 2 * ((d.totient : ℤ) * ((↑(s d).card : ℤ) * ((∑ i ∈ s d, x i ^ 2) +
    ∑ i ∈ s d, y i ^ 2) - (∑ i ∈ s d, x i)^2 - (∑ i ∈ s d, y i)^2))
  ring
namespace DelacorteNinePhysical
open Finset OMA.S_oeis_a261177
abbrev Cell := Fin 81
abbrev Square := Fin 9 × Fin 9
abbrev Board := Equiv.Perm Cell
def grid (q : Board) : Cell ≃ Square := q.trans (finProdFinEquiv (m:=9) (n:=9)).symm
def X (i : Cell) : ℤ := 2 * (((((finProdFinEquiv (m:=9) (n:=9)).symm i : Square).1.val) : ℤ)) - 8
def Y (i : Cell) : ℤ := 2 * (((((finProdFinEquiv (m:=9) (n:=9)).symm i : Square).2.val) : ℤ)) - 8
def donors (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def charge (q : Board) (d : ℕ) : ℤ :=
 let s := donors d
 (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((X (q i)) ^ 2 + (Y (q i)) ^ 2)) -
  (∑ i ∈ s, X (q i)) ^ 2 - (∑ i ∈ s, Y (q i)) ^ 2)
def physical (q : Board) := val 9 (fun p => ((grid q).symm p).val + 1)
theorem fortyRealDivisors (q : Board) :
    4 * (physical q : ℤ) = ∑ d ∈ Icc 1 40, charge q d := by
  let σ : Equiv.Perm Square := (grid q).symm.trans (finProdFinEquiv (m:=9) (n:=9)).symm
  have v := DelacorteNinePhysicalMomentProof.normalized 9 σ
  simpa [physical,charge,donors,X,Y,σ,grid] using v
end DelacorteNinePhysical
end

section
open Finset
namespace DelacorteNinePhysical
theorem scorePaysTheRealSalary (q : Board) :
    4 * (physical q : ℤ) = RealNineGridDual.original q := by
  rw [fortyRealDivisors]
  have hx (s : Cell) : X s = RealNineGridDual.x s := by rfl
  have hy (s : Cell) : Y s = RealNineGridDual.y s := by rfl
  have hl (d : ℕ) : donors d = RealNineGridDual.labels d := by rfl
  unfold RealNineGridDual.original RealNineGridDual.moment RealNineGridDual.mass
  change _ = (∑ i : Cell, (∑ d ∈ Icc 1 40, if i ∈ OriginalNineGridArithmetic.labels d then
    (d.totient : ℤ) * ((OriginalNineGridArithmetic.labels d).card : ℤ) else 0) *
    ((RealNineGridDual.x (q i))^2 + (RealNineGridDual.y (q i))^2)) - _
  rw [OriginalNineGridArithmetic.interchange,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have sameLabels : OriginalNineGridArithmetic.labels d=RealNineGridDual.labels d := rfl
  simp only [charge,RealNineGridDual.scatter,hx,hy,hl,sameLabels]
  change (d.totient:ℤ) * (((RealNineGridDual.labels d).card:ℤ) * _ - _ - _) =
    (d.totient:ℤ) * ((RealNineGridDual.labels d).card:ℤ) * _ - (d.totient:ℤ) * (_ + _)
  ring
theorem unflatten (q : Cell ≃ Square) : physical (q.trans finProdFinEquiv) =
   OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val+1) := by
  simp [physical, grid]
end DelacorteNinePhysical
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
theorem simultaneousPhysicalSeatTolls (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:decide c.exactMenu=true)(all:allPayments c m)(owners:Finset Cell):
 c.scale*original q + (∑i∈owners,(c.row i+c.col (q i)-c.salary i (q i)))≤c.total:=by
 have positive (j:Cell):0≤c.row j+c.col (q j)-c.salary j (q j):=by
  apply sub_nonneg.mpr
  exact of_decide_eq_true (everyRelevantRow c m seats all j) (q j) (c.permitted q held per j)
 have one:(∑i∈owners,(c.row i+c.col (q i)-c.salary i (q i)))≤(∑i,c.row i)+(∑s,c.col s)-∑i,c.salary i (q i):=calc
  _≤ ∑i:Cell,(c.row i+c.col (q i)-c.salary i (q i)):=by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ owners) (fun j _ _=>positive j)
  _= _:=by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp q c.col]
 have actual:(∑j,prize c.scale c.pay j (q j))=∑j,c.salary j (q j):=
  Finset.sum_congr rfl fun j _=>c.trueSalary j (q j) menu
 have floor:=Finset.sum_le_sum (s:=Icc 1 40) (genuineBillForOneDivisor c q m pos held seats all)
 rw [exactPayroll,actual]
 change _ ≤ ((∑j,c.row j)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
 omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
theorem oneOriginalPaidOwnerAllowsOnlyARegion (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:decide c.exactMenu=true)(all:allPayments c m)(i:Cell)(P:Cell→Prop)(target:ℤ)
 (enough:target≤c.scale*original q)
 (outside:∀s,c.extra i s=true → ¬P s → c.total < target+(c.row i+c.col s-c.salary i s)):
 P (q i):=by
 by_contra neg
 have inv:=simultaneousPhysicalSeatTolls c q m pos held per seats menu all ({i}:Finset Cell)
 simp only [Finset.sum_singleton] at inv
 have bad:=outside (q i) (per i) neg
 omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end
end ElevenPhysicalPinsNearBoard

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
open Finset SharedBank
def genuineRoster(c:Sheet)(i:Cell):List ℕ := (c.menu[i.val]?.getD #[]).toList
def actualTable(c:Sheet)(i:Cell):PhysicalRows :=
 let ls:=charges c i (genuineRoster c i)
 let mass:=c.scale*fastMass i
 ⟨nine (fun k=>mass*signedIndex k^2 + (ls.map (axisValue false k)).sum),
  nine (fun k=>mass*signedIndex k^2 + (ls.map (axisValue true k)).sum),ls.filterMap cashOnly⟩
theorem actualSalary(c:Sheet)(i s:Cell)(h:(genuineRoster c i).Nodup) :
 c.salary i s = atSeat (actualTable c i) s := by
 have ex:signedIndex (coordinate false s)=x s:=(signedIsCoordinate false s).symm
 have ey:signedIndex (coordinate true s)=y s:=(signedIsCoordinate true s).symm
 unfold Sheet.salary
 change _ + ∑ d ∈ (genuineRoster c i).toFinset, c.pay d i s = _
 rw [←trueCharges c i s _ h,splitAll]
 simp only [atSeat,actualTable,atNine,ex,ey]
 ring
def tablePays(c:Sheet)(m:ℕ)(i:Cell)(table:PhysicalRows):Bool:=
 (List.finRange 81).all fun s=>if c.quickAllow m i s then decide (atSeat table s≤c.row i+c.col s) else true
theorem actualTablePays(c:Sheet)(m:ℕ)(i:Cell)(t:PhysicalRows)
 (h:(genuineRoster c i).Nodup)(same:actualTable c i=t)(ok:tablePays c m i t=true):
 c.simpleRow m i=true:=by
 apply List.all_eq_true.mpr
 intro s hs
 have v:=List.all_eq_true.mp ok s hs
 simpa only [actualSalary c i s h,same] using v
def paidSmallPage(c:Sheet)(m:ℕ)(j:Fin 9):Bool:=
 (List.finRange 9).all fun k=>tablePays c m (tile j k) (actualTable c (tile j k))
theorem smallPageCorrect(c:Sheet)(m:ℕ)(j:Fin 9)(nr:∀k:Fin 9,(genuineRoster c (tile j k)).Nodup)
 (paid:paidSmallPage c m j=true):paidOwnerPage c m j=true:=by
 apply List.all_eq_true.mpr
 intro k hk
 exact actualTablePays _ _ _ _ (nr k) rfl (List.all_eq_true.mp paid k hk)
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu
open Finset PublicNineGrid
def frame : Frame := ⟨{59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 2413129272746388704198398
def dn2 : Donors := ⟨#[1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,61,63,65,67,69,73,75,77],#[59,71,79],#[37,0,37,1,37,2,37,3,37,4,37,5,37,6,37,7,37,8,37,9,37,10,37,11,37,12,37,13,37,14,37,15,37,16,37,17,37,18,37,19,37,20,37,21,37,22,37,23,37,24,37,25,37,26,37,27,37,28,37,37,37,29,37,30,37,31,37,32,37,33,37,37,37,34,37,35,37,36,37,37,37]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-304),0,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-304),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,11,14,17,20,23,26,29,32,35,38,41,44,47,50,53,56,62,65,68,74,77,80],#[59,71],#[25,25,0,25,25,1,25,25,2,25,25,3,25,25,4,25,25,5,25,25,6,25,25,7,25,25,8,25,25,9,25,25,10,25,25,11,25,25,12,25,25,13,25,25,14,25,25,15,25,25,16,25,25,17,25,25,18,25,25,25,25,25,19,25,25,20,25,25,21,25,25,25,25,25,22,25,25,23,25,25,24]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-216),0,2^60⟩ ⟨dn3,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-200),0,2^60⟩
def dn4 : Donors := ⟨#[3,7,11,15,19,23,27,31,35,39,43,47,51,55,63,67,75],#[59,71,79],#[17,17,17,0,17,17,17,1,17,17,17,2,17,17,17,3,17,17,17,4,17,17,17,5,17,17,17,6,17,17,17,7,17,17,17,8,17,17,17,9,17,17,17,10,17,17,17,11,17,17,17,12,17,17,17,13,17,17,17,17,17,17,17,14,17,17,17,15,17,17,17,17,17,17,17,16,17,17,17,17,17]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-144),0,2^60⟩ ⟨dn4,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-144),0,2^60⟩
def dn5 : Donors := ⟨#[4,9,14,19,24,29,34,39,44,49,54,64,69,74],#[59,79],#[14,14,14,14,0,14,14,14,14,1,14,14,14,14,2,14,14,14,14,3,14,14,14,14,4,14,14,14,14,5,14,14,14,14,6,14,14,14,14,7,14,14,14,14,8,14,14,14,14,9,14,14,14,14,10,14,14,14,14,14,14,14,14,14,11,14,14,14,14,12,14,14,14,14,13,14,14,14,14,14,14]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-112),0,2^60⟩ ⟨dn5,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-128),0,2^60⟩
def dn6 : Donors := ⟨#[5,11,17,23,29,35,41,47,53,65,77],#[59,71],#[11,11,11,11,11,0,11,11,11,11,11,1,11,11,11,11,11,2,11,11,11,11,11,3,11,11,11,11,11,4,11,11,11,11,11,5,11,11,11,11,11,6,11,11,11,11,11,7,11,11,11,11,11,8,11,11,11,11,11,11,11,11,11,11,11,9,11,11,11,11,11,11,11,11,11,11,11,10,11,11,11]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-104),0,2^60⟩ ⟨dn6,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-88),0,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-88),0,2^60⟩ ⟨dn7,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,39,47,55,63],#[71,79],#[8,8,8,8,8,8,8,0,8,8,8,8,8,8,8,1,8,8,8,8,8,8,8,2,8,8,8,8,8,8,8,3,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-64),0,2^60⟩ ⟨dn8,true,#[#[544,408,272,136,0,(-136),(-272),(-408),(-544)],#[544,408,272,136,0,(-136),(-272),(-408),(-544)],#[544,408,272,136,0,(-136),(-272),(-408),(-544)],#[544,408,272,136,0,(-136),(-272),(-408),(-544)],#[544,408,272,136,0,(-136),(-272),(-408),(-544)],#[544,408,272,136,0,(-136),(-272),(-408),(-544)],#[544,408,272,136,0,(-136),(-272),(-408),(-544)],#[544,408,272,136,0,(-136),(-272),(-408),(-544)]],(-64),0,2^60⟩
def dn9 : Donors := ⟨#[8,17,26,35,44,53,62,80],#[71],#[8,8,8,8,8,8,8,8,0,8,8,8,8,8,8,8,8,1,8,8,8,8,8,8,8,8,2,8,8,8,8,8,8,8,8,3,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,7]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-72),0,2^60⟩ ⟨dn9,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-56),0,2^60⟩
def dn10 : Donors := ⟨#[9,19,29,39,49,69],#[59,79],#[6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-48),0,2^60⟩ ⟨dn10,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-64),0,2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-56),0,2^60⟩ ⟨dn11,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-56),0,2^60⟩
def dn12 : Donors := ⟨#[11,23,35,47],#[59,71],#[4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,22642,23951,(-734),13921,(-734),23951,22696,14450],#[0,19056,13983,159580,13983,15183,13983,15650,14450],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,15650,14450],#[0,(-1201),1024000000,1024000000,1024000000,1024000000,1024000000,15650,14450]],(-48),43349,2^60⟩ ⟨dn12,true,#[#[0,200704,210225,184320,199612,184320,211975,200704,201253],#[0,115427,194315,184320,183771,184320,196608,200704,214870],#[0,549,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,200704,201253]],(-32),402506,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-48),0,2^60⟩ ⟨dn13,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-48),0,2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,61,122,14404,244,14404,122,61,49308],#[0,61,122,183,18934,183,122,61,0],#[0,1106,122,148446,244,148446,122,61,0],#[0,17483,122,183,252663,183,122,16438,0],#[0,1160,168906,18554,535484,18554,122,61,0]],(-40),244,2^60⟩ ⟨dn14,true,#[#[0,1689,1750,16086,2293,16086,1750,1743,52469],#[0,8009,1153,2842,79499,35535,1750,1743,1207],#[0,(-7),1682,1743,220445,147809,2279,1743,1736],#[0,549,610,134585,2293,134856,1750,18134,2293],#[0,(-536),169530,1214,1764,413960,1750,1214,1207]],(-40),4706,2^60⟩
def dn15 : Donors := ⟨#[14,29,44,74],#[59],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,17794,11352,13082,1112,13082,11352,17794,0],#[0,432819,437187,592726,623765,461654,175043,(-7609),0],#[0,8138,583,60165,103492,60165,583,8192,54],#[0,7609,583,58117,118017,58117,583,8192,54]],(-40),1166,2^60⟩ ⟨dn15,true,#[#[0,8192,1750,13082,1750,13082,1750,8246,1750],#[0,383274,436658,590976,622653,459904,176264,(-8192),0],#[0,47931,0,60111,104075,60111,1750,47931,0],#[0,8192,0,58063,1750,9942,1750,8192,0]],(-40),1750,2^60⟩
def dn16 : Donors := ⟨#[15,31,47,63],#[79],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,(-16493),(-33760),(-70748),(-80669),(-70748),(-33760),(-16493),0],#[0,(-24576),(-54255),(-70748),(-95324),(-125003),(-149579),(-190539),(-233249)],#[0,(-24576),1024000000,1024000000,1024000000,1024000000,1024000000,(-190539),(-233249)],#[0,(-21433),(-54255),(-70748),(-85772),(-125003),(-149579),(-190539),(-233249)]],(-24),(-350060),2^60⟩ ⟨dn16,true,#[#[0,138388,121256,90245,81097,90516,121799,139256,163421],#[0,24164,48740,72905,97069,126265,145809,155229,163421],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,172033,163421],#[0,24164,51847,72905,112909,126265,145809,155229,163421]],(-40),407938,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,49471,0,0,0,0,0,49471,572348],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,10240,0,0,0,146046],#[0,0,36091,0,0,0,0,0,0]],(-32),0,2^60⟩ ⟨dn17,true,#[#[0,49471,0,0,0,0,0,49471,573461],#[0,583,0,0,2686,0,0,0,26645],#[0,0,36864,0,0,0,36864,0,136918],#[0,6857,36091,0,23484,0,16384,0,0]],(-32),0,2^60⟩
def dn18 : Donors := ⟨#[17,35,53],#[71],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,20724,(-1167),15407,44398,15407,(-1167),20778,54],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,(-4923),54],#[0,6144,1221,6198,54,149510,6578,6198,54]],(-32),108,2^60⟩ ⟨dn18,true,#[#[0,4923,(-1750),15353,44981,15353,0,4923,0],#[0,(-4923),1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000],#[0,4923,0,148819,215311,6673,1750,4923,0]],(-16),0,2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,20480,0,3777,0,3777,0,20480,486014],#[0,3777,0,3777,0,3777,0,3777,0],#[0,(-3777),12607,(-3777),0,(-3777),12607,(-3777),74684],#[0,3777,0,3777,0,3777,0,3777,0]],(-32),0,2^60⟩ ⟨dn19,true,#[#[0,20480,0,3777,0,3777,0,20480,487126],#[0,3777,0,3140,0,3140,0,3140,475],#[0,(-3140),13244,(-3140),15292,(-3140),13244,(-3140),91089],#[0,3140,0,3140,0,3140,0,3140,0]],(-32),0,2^60⟩
def dn20 : Donors := ⟨#[19,39],#[59,79],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank20 : Tariff := .axes ⟨dn20,false,#[#[0,416625,392104,627569,729969,627569,393216,416625,654764],#[0,23409,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000]],(-16),424817,2^60⟩ ⟨dn20,true,#[#[0,514929,491520,696883,736751,696883,491520,516096,655360],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,630784,655360]],(-32),1179648,2^60⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,54624,94804,153436,139419,153436,95916,54624,0],#[0,35697,91312,127185,359674,127185,91312,35697,54],#[0,87087,91488,144926,186204,144926,91488,87141,54]],(-24),139473,2^60⟩ ⟨dn21,true,#[#[0,55791,97083,153436,140057,153436,97083,56957,1750],#[0,35114,90905,273834,140057,127769,92058,35114,0],#[0,55791,90905,144871,186788,144871,92655,55791,0]],(-24),140057,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,10240,39861,66431,88064,66431,40960,10240,12031],#[0,35501,103403,66431,76990,66431,103403,35555,0],#[0,26570,77634,265928,352581,66431,77634,25471,0]],(-24),76671,2^60⟩ ⟨dn22,true,#[#[0,10240,40960,67584,76671,67584,40960,11393,1750],#[0,59602,104570,66431,77627,66431,106320,59602,1750],#[0,24874,78203,65834,76074,265290,56191,26624,1153]],(-24),77824,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,32404,0,(-3413),5461,(-3413),0,32404,540946],#[0,(-8875),0,(-3413),(-5461),(-3413),0,(-8875),212947],#[0,(-8875),28672,(-3413),8875,(-3413),28672,(-8875),112595]],(-24),(-12289),2^60⟩ ⟨dn23,true,#[#[0,32404,0,(-3413),5461,(-3413),0,32404,542058],#[0,(-8875),0,(-3413),(-5461),(-3413),0,(-8875),214059],#[0,(-8875),0,(-3413),8875,(-3413),0,(-8875),113707]],(-24),(-12289),2^60⟩
def dn24 : Donors := ⟨#[23,47],#[71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank24 : Tariff := .axes ⟨dn24,false,#[#[0,57344,98304,122880,348668,267277,98304,59705,18745],#[0,57344,1024000000,1024000000,1024000000,1024000000,1024000000,57344,18745]],(-24),149817,2^60⟩ ⟨dn24,true,#[#[0,(-73728),(-115481),65353,146866,65624,(-115481),(-156441),(-213785)],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,(-140057),(-213785)]],(-8),(-82713),2^60⟩
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,(-10429),16195,(-6333),10051,(-6333),16195,(-10429),82368],#[0,16384,10051,20480,47423,20480,10051,16438,0],#[0,16913,0,20480,10051,20480,0,16384,0]],(-24),10051,2^60⟩ ⟨dn25,true,#[#[0,(-9263),17361,(-5167),11217,(-5167),17361,(-9263),84647],#[0,16384,9467,20480,48060,20480,11217,16384,0],#[0,35643,0,20480,126901,68601,0,35643,0]],(-24),11217,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,12288,48040,96521,74311,96521,49152,12288,0],#[0,68465,74420,62023,80774,62023,74420,68520,0],#[0,13984,49735,389974,74311,389974,156611,12871,0]],(-24),74311,2^60⟩ ⟨dn26,true,#[#[0,12871,49735,96521,74949,96521,49735,14038,1750],#[0,14038,75587,62023,81412,62023,77336,14038,1750],#[0,12288,157777,86599,504473,389920,49735,14038,1750]],(-24),76061,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,41279,95462,115007,107134,115007,96575,41279,0],#[0,(-6761),52780,232014,322444,88702,47423,(-7873),0],#[0,41279,95462,115007,107134,115007,96575,41279,0]],(-24),107133,2^60⟩ ⟨dn27,true,#[#[0,41279,96575,115007,107771,115007,96575,42445,1750],#[0,(-7236),55167,89339,107771,231485,55167,(-5486),1750],#[0,41279,96575,115007,107771,115007,96575,42445,1750]],(-24),109521,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-12288),(-47538),(-24881),(-12593),(-24881),(-47538),(-12234),54],#[0,35304,47592,193128,12647,193128,47592,35304,54]],(-16),54,2^60⟩ ⟨dn28,true,#[#[0,(-12288),(-49152),(-27594),(-72575),(-60287),(-47999),(-6022),(-1207)],#[0,50677,46792,59080,264144,59080,47945,35657,(-1207)]],(-16),(-1207),2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,78143,0,(-28672),(-24576),(-28672),0,78143,658364],#[0,78143,106815,143679,131391,143679,106815,78143,371644]],(-16),106815,2^60⟩ ⟨dn29,true,#[#[0,78143,0,(-28672),(-24576),(-28672),0,78143,659477],#[0,78143,106815,143679,131391,143679,106815,78143,372757]],(-16),106815,2^60⟩
def bank30 : Tariff := .one ⟨#[59],(-8),(-8)⟩ 29
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,57663,0,(-30720),(-22528),(-30720),0,57663,609212],#[0,57663,88383,119103,110911,119103,88383,57663,322492]],(-16),88383,2^60⟩ ⟨dn31,true,#[#[0,57663,0,(-30720),(-22528),(-30720),0,57663,610325],#[0,57663,88383,119103,110911,119103,88383,57663,323605]],(-16),88383,2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,50848,73837,90221,137643,144476,169160,216865,233249],#[0,47705,72390,88774,126645,143029,167713,216865,233249]],(-16),233249,2^60⟩ ⟨dn32,true,#[#[0,(-14444),(-27721),(-53025),(-53569),(-106114),(-122498),(-144695),(-160585)],#[0,(-15891),(-32275),(-54472),(-70856),(-107560),(-123944),(-146141),(-160585)]],(-16),(-160586),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20480),(-34497),(-85433),(-91258),(-85433),(-34497),(-20426),54],#[0,20480,65007,85487,91312,284984,65007,20534,54]],(-16),54,2^60⟩ ⟨dn33,true,#[#[0,(-19897),(-33968),(-85487),(-90675),(-85487),(-33968),(-19897),1750],#[0,20480,65590,285526,368403,86070,89353,20480,583]],(-16),583,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-40403),(-26122),(-32584),(-26122),(-39291),(-16384),0],#[0,27959,39291,26122,32584,26122,75382,28014,0]],(-16),0,2^60⟩ ⟨dn34,true,#[#[0,(-16384),(-38708),(-24372),(-7988),(-24372),(-38708),(-14634),1750],#[0,24074,40458,26122,9738,26122,61915,30930,1750]],(-16),1750,2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-35005),(-79872),(-71361),(-79872),(-35005),(-24522),54],#[0,24576,55350,475387,71415,475387,224134,24630,54]],(-16),54,2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-35589),(-79926),(-70778),(-79926),(-33839),(-24576),0],#[0,24576,55350,492672,605719,79926,224880,24576,0]],(-16),0,2^60⟩
def bank36 : Tariff := .one ⟨#[71],(-8),8⟩ 35
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,0,3777,(-16384),3777,0,36864,502398],#[0,36864,73728,86016,90112,86016,73728,36864,215678]],(-16),73728,2^60⟩ ⟨dn37,true,#[#[0,36864,0,3777,(-16384),3777,0,36864,503510],#[0,36864,73728,86016,90112,86016,73728,36864,216790]],(-16),73728,2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-18432),(-36918),(-20270),(-38702),(-20270),(-36864),(-18432),0],#[0,18432,36918,20270,42798,20270,36918,18486,0]],(-16),0,2^60⟩ ⟨dn38,true,#[#[0,(-17903),(-36335),(-19632),(-38064),(-19632),(-36335),(-17157),1275],#[0,19178,37610,20907,43435,20907,39360,19178,1275]],(-16),1275,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-26813),(-83968),(-79553),(-83968),(-26813),(-24522),54],#[0,24576,166322,84022,508548,84022,59446,24630,54]],(-16),54,2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-27397),(-84022),(-78970),(-84022),(-25647),(-24576),0],#[0,24576,59446,387343,78970,84022,169238,24576,0]],(-16),0,2^60⟩
def bank40 : Tariff := .one ⟨#[79],8,(-8)⟩ 39
def chart : Sheet := ⟨frame,256,#[(-732865),(-569025),(-509633),(-348160),(-458433),20480,(-448193),20887,(-102400),198656,(-427713),1149360,(-413696),200467,511064,623179,(-458433),1209710,(-413696),2065265,616603,303104,(-451607),2347706,45844,420423,682622,1204421,(-528065),2868671,(-509633),1109870,516998,143564,766271,3243047,(-413696),307410,692543,3703902,(-732865),2409967,(-732865),947390,1498180,(-135168),(-732865),3326874,(-448193),1179967,0,1082246,(-732865),2372547,172032,2119293,75003,(-3458),(-732865),14712832,(-732865),(-7554),1548124,1108423,198656,2625013,(-732865),837448,8192,3115699,(-732865),14123008,(-732865),61440,1621060,1044270,198656,3026123,(-732865),13139968,682622],#[0,6149941,4502461,3662530,3406462,3662530,4504211,6151691,0,6151638,3958466,2690048,2037760,1844224,2037760,2690048,3958466,6199540,4503045,2690049,1667072,1200834,1064641,1200834,1667072,2690103,4503044,3662531,2037761,1200834,898753,815809,898753,1200834,2037760,3664280,3405826,1844224,1064641,815809,732865,815809,1064641,1844224,3407575,3662531,2037761,1200834,898753,815809,898753,1200834,2037760,3664280,4503045,2690049,1667072,1200834,1064641,1200834,1667072,2691215,4503044,6150593,3958521,2690048,2037760,1844224,2037760,2690049,3958520,6152328,0,6149996,4502515,3662530,3406462,3662530,4504265,6151745,8714811],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[2,3,4,6,12],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[2,3,5,6,10,15,30],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[2,3,4,6,9,12,18,36],#[37],#[2,19,38],#[3,13,39],#[2,4,5,8,10,20,40],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[2,3,4,6,8,12,16,24],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,1214805710263298226453503,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,9453956337776145203200,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,131200,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,1815749912663378584666624,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=305991857 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu
open Finset PublicNineGrid
theorem settledOriginalDivisors0 : paidDivisorPage chart freeChairs 0=true := by
 have pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
 have pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 152 152 (by decide +kernel)
 have pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 108 100 (by decide +kernel)
 have pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 72 72 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

theorem settledOriginalDivisors1 : paidDivisorPage chart freeChairs 1=true := by
 have pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 56 64 (by decide +kernel)
 have pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 52 44 (by decide +kernel)
 have pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 44 44 (by decide +kernel)
 have pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := acceptsTheOriginalBank _ _ _ _ _ 0 (-114240) 32 32 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

theorem settledOriginalDivisors2 : paidDivisorPage chart freeChairs 2=true := by
 have pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 36 28 (by decide +kernel)
 have pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 24 32 (by decide +kernel)
 have pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 28 28 (by decide +kernel)
 have pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay9
 · exact pay10
 · exact pay11
 · exact pay12

theorem settledOriginalDivisors3 : paidDivisorPage chart freeChairs 3=true := by
 have pay13 : (chart.purse 13).quickAccept chart.frame freeChairs 13 (chart.rate 13)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 24 24 (by decide +kernel)
 have pay14 : (chart.purse 14).quickAccept chart.frame freeChairs 14 (chart.rate 14)=true := by decide +kernel
 have pay15 : (chart.purse 15).quickAccept chart.frame freeChairs 15 (chart.rate 15)=true := by decide +kernel
 have pay16 : (chart.purse 16).quickAccept chart.frame freeChairs 16 (chart.rate 16)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay13
 · exact pay14
 · exact pay15
 · exact pay16

theorem settledOriginalDivisors4 : paidDivisorPage chart freeChairs 4=true := by
 have pay17 : (chart.purse 17).quickAccept chart.frame freeChairs 17 (chart.rate 17)=true := by decide +kernel
 have pay18 : (chart.purse 18).quickAccept chart.frame freeChairs 18 (chart.rate 18)=true := by decide +kernel
 have pay19 : (chart.purse 19).quickAccept chart.frame freeChairs 19 (chart.rate 19)=true := by decide +kernel
 have pay20 : (chart.purse 20).quickAccept chart.frame freeChairs 20 (chart.rate 20)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay17
 · exact pay18
 · exact pay19
 · exact pay20

theorem settledOriginalDivisors5 : paidDivisorPage chart freeChairs 5=true := by
 have pay21 : (chart.purse 21).quickAccept chart.frame freeChairs 21 (chart.rate 21)=true := by decide +kernel
 have pay22 : (chart.purse 22).quickAccept chart.frame freeChairs 22 (chart.rate 22)=true := by decide +kernel
 have pay23 : (chart.purse 23).quickAccept chart.frame freeChairs 23 (chart.rate 23)=true := by decide +kernel
 have pay24 : (chart.purse 24).quickAccept chart.frame freeChairs 24 (chart.rate 24)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay21
 · exact pay22
 · exact pay23
 · exact pay24

theorem settledOriginalDivisors6 : paidDivisorPage chart freeChairs 6=true := by
 have pay25 : (chart.purse 25).quickAccept chart.frame freeChairs 25 (chart.rate 25)=true := by decide +kernel
 have pay26 : (chart.purse 26).quickAccept chart.frame freeChairs 26 (chart.rate 26)=true := by decide +kernel
 have pay27 : (chart.purse 27).quickAccept chart.frame freeChairs 27 (chart.rate 27)=true := by decide +kernel
 have pay28 : (chart.purse 28).quickAccept chart.frame freeChairs 28 (chart.rate 28)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay25
 · exact pay26
 · exact pay27
 · exact pay28

theorem settledOriginalDivisors7 : paidDivisorPage chart freeChairs 7=true := by
 have pay29 : (chart.purse 29).quickAccept chart.frame freeChairs 29 (chart.rate 29)=true := by decide +kernel
 have pay30 : (chart.purse 30).quickAccept chart.frame freeChairs 30 (chart.rate 30)=true := by decide +kernel
 have pay31 : (chart.purse 31).quickAccept chart.frame freeChairs 31 (chart.rate 31)=true := by decide +kernel
 have pay32 : (chart.purse 32).quickAccept chart.frame freeChairs 32 (chart.rate 32)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay29
 · exact pay30
 · exact pay31
 · exact pay32

theorem settledOriginalDivisors8 : paidDivisorPage chart freeChairs 8=true := by
 have pay33 : (chart.purse 33).quickAccept chart.frame freeChairs 33 (chart.rate 33)=true := by decide +kernel
 have pay34 : (chart.purse 34).quickAccept chart.frame freeChairs 34 (chart.rate 34)=true := by decide +kernel
 have pay35 : (chart.purse 35).quickAccept chart.frame freeChairs 35 (chart.rate 35)=true := by decide +kernel
 have pay36 : (chart.purse 36).quickAccept chart.frame freeChairs 36 (chart.rate 36)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay33
 · exact pay34
 · exact pay35
 · exact pay36

theorem settledOriginalDivisors9 : paidDivisorPage chart freeChairs 9=true := by
 have pay37 : (chart.purse 37).quickAccept chart.frame freeChairs 37 (chart.rate 37)=true := by decide +kernel
 have pay38 : (chart.purse 38).quickAccept chart.frame freeChairs 38 (chart.rate 38)=true := by decide +kernel
 have pay39 : (chart.purse 39).quickAccept chart.frame freeChairs 39 (chart.rate 39)=true := by decide +kernel
 have pay40 : (chart.purse 40).quickAccept chart.frame freeChairs 40 (chart.rate 40)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay37
 · exact pay38
 · exact pay39
 · exact pay40

theorem accountedOriginalOwners0 : paidOwnerPage chart freeChairs 0=true ∧ (∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 0 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners1 : paidOwnerPage chart freeChairs 1=true ∧ (∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 1 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners2 : paidOwnerPage chart freeChairs 2=true ∧ (∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 2 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners3 : paidOwnerPage chart freeChairs 3=true ∧ (∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 3 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners4 : paidOwnerPage chart freeChairs 4=true ∧ (∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 4 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners5 : paidOwnerPage chart freeChairs 5=true ∧ (∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 5 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners6 : paidOwnerPage chart freeChairs 6=true ∧ (∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 6 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners7 : paidOwnerPage chart freeChairs 7=true ∧ (∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 7 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners8 : paidOwnerPage chart freeChairs 8=true ∧ (∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 8 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem oneSparsePhysicalKernel : allPayments chart freeChairs ∧ decide chart.exactMenu=true := by
 constructor
 · constructor
   · intro j
     fin_cases j
     · exact accountedOriginalOwners0.1
     · exact accountedOriginalOwners1.1
     · exact accountedOriginalOwners2.1
     · exact accountedOriginalOwners3.1
     · exact accountedOriginalOwners4.1
     · exact accountedOriginalOwners5.1
     · exact accountedOriginalOwners6.1
     · exact accountedOriginalOwners7.1
     · exact accountedOriginalOwners8.1
   · intro j
     fin_cases j
     · exact settledOriginalDivisors0
     · exact settledOriginalDivisors1
     · exact settledOriginalDivisors2
     · exact settledOriginalDivisors3
     · exact settledOriginalDivisors4
     · exact settledOriginalDivisors5
     · exact settledOriginalDivisors6
     · exact settledOriginalDivisors7
     · exact settledOriginalDivisors8
     · exact settledOriginalDivisors9
 · apply decide_eq_true
   have test(j k:Fin 9):chart.contributors (tile j k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile j k)=true):=by
    fin_cases j
    · exact accountedOriginalOwners0.2 k
    · exact accountedOriginalOwners1.2 k
    · exact accountedOriginalOwners2.2 k
    · exact accountedOriginalOwners3.2 k
    · exact accountedOriginalOwners4.2 k
    · exact accountedOriginalOwners5.2 k
    · exact accountedOriginalOwners6.2 k
    · exact accountedOriginalOwners7.2 k
    · exact accountedOriginalOwners8.2 k
   intro i
   let j:Fin 9 := ⟨i.val/9,by omega⟩
   let k:Fin 9 := ⟨i.val%9,Nat.mod_lt _ (by decide)⟩
   have e:tile j k=i:=Fin.ext (by dsimp [tile,j,k]; omega)
   exact e ▸ test j k
theorem genuinePhysicalCeiling(q:Board)(h60:q 59=0)(h72:q 71=8)(h80:q 79=72)(h36:q 35 ∈ ({63,73}:Finset Cell))(h40:q 39 ∈ ({7,17}:Finset Cell))(h48:q 47 ∈ ({9,71,79,80}:Finset Cell))(h20:q 19 ∉ ({10,16,17,26,35,44,53,62,64,70,71,73,74,75,76,77,78,79}:Finset Cell)): DelacorteNinePhysical.physical q≤298820:=by
 have he : chart.frame.holds q := by
  intro i hi
  change i ∈ ({59,71,79}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact h60
  · exact h72
  · exact h80
 have cap:=PublicNineGrid.originalBound chart freeChairs 298820 oneSparsePhysicalKernel.1 chairs oneSparsePhysicalKernel.2 (by decide) (by rw [total]; decide) q he (fun i=>by
   by_cases e36:i=35
   · subst i
     have ok:∀s:Cell,s ∈ ({63,73}:Finset Cell) → chart.extra 35 s=true:=by decide +kernel
     exact ok _ h36
   by_cases e40:i=39
   · subst i
     have ok:∀s:Cell,s ∈ ({7,17}:Finset Cell) → chart.extra 39 s=true:=by decide +kernel
     exact ok _ h40
   by_cases e48:i=47
   · subst i
     have ok:∀s:Cell,s ∈ ({9,71,79,80}:Finset Cell) → chart.extra 47 s=true:=by decide +kernel
     exact ok _ h48
   by_cases e20:i=19
   · subst i
     have ok:∀s:Cell,s ∉ ({10,16,17,26,35,44,53,62,64,70,71,73,74,75,76,77,78,79}:Finset Cell) → chart.extra 19 s=true:=by decide +kernel
     exact ok _ h20
   have rest:∀u v:Cell,u≠35 → u≠39 → u≠47 → u≠19 → chart.extra u v=true:=by decide +kernel
   exact rest i (q i) e36 e40 e48 e20)
 have same:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalSixteenFarModesRequireThirtyOnTheOppositeOuterRim
open Finset PublicNineGrid
def frame : Frame := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.frame
def freeChairs : ℕ := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.freeChairs
def dn2 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn2
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-304),0,2^60⟩ ⟨dn2,true,#[#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76],#[(-76),(-57),(-38),(-19),0,19,38,57,76]],(-304),76,2^60⟩
def dn3 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn3
def bank3 : Tariff := .axes ⟨dn3,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-216),0,2^60⟩ ⟨dn3,true,#[#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100],#[(-100),(-75),(-50),(-25),0,25,50,75,100]],(-200),0,2^60⟩
def dn4 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn4
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872],#[(-4872),(-3654),(-2436),(-1218),0,1218,2436,3654,4872]],(-144),4872,2^60⟩ ⟨dn4,true,#[#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132],#[(-6132),(-4599),(-3066),(-1533),0,1533,3066,4599,6132]],(-144),6132,2^60⟩
def dn5 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn5
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436]],(-112),0,2^60⟩ ⟨dn5,true,#[#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536]],(-128),7072,2^60⟩
def dn6 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn6
def bank6 : Tariff := .axes ⟨dn6,false,#[#[(-4928),(-3696),(-2464),(-1232),0,1232,2464,3696,4928],#[(-4928),(-3696),(-2464),(-1232),0,1232,2464,3696,4928],#[(-4928),(-3696),(-2464),(-1232),0,1232,2464,3696,4928],#[(-4928),(-3696),(-2464),(-1232),0,1232,2464,3696,4928],#[(-4928),(-3696),(-2464),(-1232),0,1232,2464,3696,4928],#[(-4928),(-3696),(-2464),(-1232),0,1232,2464,3696,4928],#[(-4928),(-3696),(-2464),(-1232),0,1232,2464,3696,4928],#[(-4928),(-3696),(-2464),(-1232),0,1232,2464,3696,4928],#[(-4928),(-3696),(-2464),(-1232),0,1232,2464,3696,4928],#[(-4928),(-3696),(-2464),(-1232),0,1232,2464,3696,4928],#[(-4928),(-3696),(-2464),(-1232),0,1232,2464,3696,4928]],(-104),9856,2^60⟩ ⟨dn6,true,#[#[(-5940),(-4455),(-2970),(-1485),0,1485,2970,4455,5940],#[(-5940),(-4455),(-2970),(-1485),0,1485,2970,4455,5940],#[(-5940),(-4455),(-2970),(-1485),0,1485,2970,4455,5940],#[(-5940),(-4455),(-2970),(-1485),0,1485,2970,4455,5940],#[(-5940),(-4455),(-2970),(-1485),0,1485,2970,4455,5940],#[(-5940),(-4455),(-2970),(-1485),0,1485,2970,4455,5940],#[(-5940),(-4455),(-2970),(-1485),0,1485,2970,4455,5940],#[(-5940),(-4455),(-2970),(-1485),0,1485,2970,4455,5940],#[(-5940),(-4455),(-2970),(-1485),0,1485,2970,4455,5940],#[(-5940),(-4455),(-2970),(-1485),0,1485,2970,4455,5940],#[(-5940),(-4455),(-2970),(-1485),0,1485,2970,4455,5940]],(-88),0,2^60⟩
def dn7 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn7
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436],#[(-3436),(-2577),(-1718),(-859),0,859,1718,2577,3436]],(-88),0,2^60⟩ ⟨dn7,true,#[#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536],#[(-3536),(-2652),(-1768),(-884),0,884,1768,2652,3536]],(-88),0,2^60⟩
def dn8 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn8
def bank8 : Tariff := .axes ⟨dn8,false,#[#[(-284),(-213),(-142),(-71),0,71,142,213,284],#[(-284),(-213),(-142),(-71),0,71,142,213,284],#[(-284),(-213),(-142),(-71),0,71,142,213,284],#[(-284),(-213),(-142),(-71),0,71,142,213,284],#[(-284),(-213),(-142),(-71),0,71,142,213,284],#[(-284),(-213),(-142),(-71),0,71,142,213,284],#[(-284),(-213),(-142),(-71),0,71,142,213,284],#[(-284),(-213),(-142),(-71),0,71,142,213,284]],(-64),0,2^60⟩ ⟨dn8,true,#[#[264,198,132,66,0,(-66),(-132),(-198),(-264)],#[264,198,132,66,0,(-66),(-132),(-198),(-264)],#[264,198,132,66,0,(-66),(-132),(-198),(-264)],#[264,198,132,66,0,(-66),(-132),(-198),(-264)],#[264,198,132,66,0,(-66),(-132),(-198),(-264)],#[264,198,132,66,0,(-66),(-132),(-198),(-264)],#[264,198,132,66,0,(-66),(-132),(-198),(-264)],#[264,198,132,66,0,(-66),(-132),(-198),(-264)]],(-64),0,2^60⟩
def dn9 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn9
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-5448),(-4086),(-2724),(-1362),0,1362,2724,4086,5448],#[(-5448),(-4086),(-2724),(-1362),0,1362,2724,4086,5448],#[(-5448),(-4086),(-2724),(-1362),0,1362,2724,4086,5448],#[(-5448),(-4086),(-2724),(-1362),0,1362,2724,4086,5448],#[(-5448),(-4086),(-2724),(-1362),0,1362,2724,4086,5448],#[(-5448),(-4086),(-2724),(-1362),0,1362,2724,4086,5448],#[(-5448),(-4086),(-2724),(-1362),0,1362,2724,4086,5448],#[(-5448),(-4086),(-2724),(-1362),0,1362,2724,4086,5448]],(-72),5448,2^60⟩ ⟨dn9,true,#[#[(-5552),(-4164),(-2776),(-1388),0,1388,2776,4164,5552],#[(-5552),(-4164),(-2776),(-1388),0,1388,2776,4164,5552],#[(-5552),(-4164),(-2776),(-1388),0,1388,2776,4164,5552],#[(-5552),(-4164),(-2776),(-1388),0,1388,2776,4164,5552],#[(-5552),(-4164),(-2776),(-1388),0,1388,2776,4164,5552],#[(-5552),(-4164),(-2776),(-1388),0,1388,2776,4164,5552],#[(-5552),(-4164),(-2776),(-1388),0,1388,2776,4164,5552],#[(-5552),(-4164),(-2776),(-1388),0,1388,2776,4164,5552]],(-56),(-5552),2^60⟩
def dn10 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn10
def bank10 : Tariff := .axes ⟨dn10,false,#[#[(-5316),(-3987),(-2658),(-1329),0,1329,2658,3987,5316],#[(-5316),(-3987),(-2658),(-1329),0,1329,2658,3987,5316],#[(-5316),(-3987),(-2658),(-1329),0,1329,2658,3987,5316],#[(-5316),(-3987),(-2658),(-1329),0,1329,2658,3987,5316],#[(-5316),(-3987),(-2658),(-1329),0,1329,2658,3987,5316],#[(-5316),(-3987),(-2658),(-1329),0,1329,2658,3987,5316]],(-48),0,2^60⟩ ⟨dn10,true,#[#[(-6560),(-4920),(-3280),(-1640),0,1640,3280,4920,6560],#[(-6560),(-4920),(-3280),(-1640),0,1640,3280,4920,6560],#[(-6560),(-4920),(-3280),(-1640),0,1640,3280,4920,6560],#[(-6560),(-4920),(-3280),(-1640),0,1640,3280,4920,6560],#[(-6560),(-4920),(-3280),(-1640),0,1640,3280,4920,6560],#[(-6560),(-4920),(-3280),(-1640),0,1640,3280,4920,6560]],(-64),13120,2^60⟩
def dn11 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn11
def bank11 : Tariff := .axes ⟨dn11,false,#[#[(-5044),(-3783),(-2522),(-1261),0,1261,2522,3783,5044],#[(-5044),(-3783),(-2522),(-1261),0,1261,2522,3783,5044],#[(-5044),(-3783),(-2522),(-1261),0,1261,2522,3783,5044],#[(-5044),(-3783),(-2522),(-1261),0,1261,2522,3783,5044],#[(-5044),(-3783),(-2522),(-1261),0,1261,2522,3783,5044],#[(-5044),(-3783),(-2522),(-1261),0,1261,2522,3783,5044],#[(-5044),(-3783),(-2522),(-1261),0,1261,2522,3783,5044]],(-56),0,2^60⟩ ⟨dn11,true,#[#[(-6636),(-4977),(-3318),(-1659),0,1659,3318,4977,6636],#[(-6636),(-4977),(-3318),(-1659),0,1659,3318,4977,6636],#[(-6636),(-4977),(-3318),(-1659),0,1659,3318,4977,6636],#[(-6636),(-4977),(-3318),(-1659),0,1659,3318,4977,6636],#[(-6636),(-4977),(-3318),(-1659),0,1659,3318,4977,6636],#[(-6636),(-4977),(-3318),(-1659),0,1659,3318,4977,6636],#[(-6636),(-4977),(-3318),(-1659),0,1659,3318,4977,6636]],(-56),0,2^60⟩
def dn12 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn12
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,2775,40986,(-2467),12593,(-2243),53444,6326,5571],#[0,(-686),3719,134954,207287,8038,7284,6326,5571],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,6326,5571],#[0,(-755),1024000000,1024000000,1024000000,1024000000,1024000000,6529,5571]],(-48),16713,2^60⟩ ⟨dn12,true,#[#[0,199167,206589,175658,189367,184320,222078,200704,200520],#[0,117705,180855,175658,376170,184320,196608,200704,209581],#[0,(-184),1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,200704,200520]],(-32),401040,2^60⟩
def dn13 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn13
def bank13 : Tariff := .axes ⟨dn13,false,#[#[(-5044),(-3783),(-2522),(-1261),0,1261,2522,3783,5044],#[(-5044),(-3783),(-2522),(-1261),0,1261,2522,3783,5044],#[(-5044),(-3783),(-2522),(-1261),0,1261,2522,3783,5044],#[(-5044),(-3783),(-2522),(-1261),0,1261,2522,3783,5044],#[(-5044),(-3783),(-2522),(-1261),0,1261,2522,3783,5044],#[(-5044),(-3783),(-2522),(-1261),0,1261,2522,3783,5044]],(-48),0,2^60⟩ ⟨dn13,true,#[#[(-6636),(-4977),(-3318),(-1659),0,1659,3318,4977,6636],#[(-6636),(-4977),(-3318),(-1659),0,1659,3318,4977,6636],#[(-6636),(-4977),(-3318),(-1659),0,1659,3318,4977,6636],#[(-6636),(-4977),(-3318),(-1659),0,1659,3318,4977,6636],#[(-6636),(-4977),(-3318),(-1659),0,1659,3318,4977,6636],#[(-6636),(-4977),(-3318),(-1659),0,1659,3318,4977,6636]],(-48),0,2^60⟩
def dn14 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn14
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,(-5354),(-353),8931,37209,9677,4690,411,16874],#[0,17068,11146,16148,14323,11146,5766,411,(-847)],#[0,2547,8691,143121,11869,144156,28169,411,(-3867)],#[0,17168,11146,127739,14323,10045,4690,411,(-1413)],#[0,5578,11146,17290,14323,399152,180627,411,(-1413)]],(-40),5512,2^60⟩ ⟨dn14,true,#[#[0,(-241),5139,17191,46373,18357,11698,9597,46486],#[0,11214,4342,9722,9481,17784,11698,14422,14180],#[0,(-241),5139,4898,227532,8975,21552,9597,14978],#[0,4740,4077,116612,198792,13800,11698,28708,13916],#[0,(-2101),3280,3038,517231,404656,177452,9597,13118]],(-40),30892,2^60⟩
def dn15 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn15
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,24309,24293,38617,28643,42022,29336,31874,24374],#[0,415696,476545,615072,645545,482282,214366,24092,1024000000],#[0,26949,15963,58755,102715,59436,29336,31874,24374],#[0,8192,12681,28361,36553,58282,31592,31874,32284]],(-40),85301,2^60⟩ ⟨dn15,true,#[#[0,22391,22748,29311,18550,42281,29285,32196,34707],#[0,407764,461596,615413,652460,491022,210979,31796,1024000000],#[0,35947,10735,49615,92761,59807,29285,42076,34739],#[0,37967,7847,16039,23831,56371,29285,32196,39988]],(-40),93277,2^60⟩
def dn16 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn16
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,(-17669),(-40357),(-50037),(-58392),(-47491),(-37032),(-12681),1403],#[0,(-24576),(-42245),(-66821),(-84489),(-109065),(-109952),(-174601),(-204411)],#[0,(-35726),1024000000,1024000000,1024000000,1024000000,1024000000,(-174262),(-215561)],#[0,(-24576),(-42245),(-66821),(-84489),(-109065),(-128847),(-174601),(-204411)]],(-24),(-316435),2^60⟩ ⟨dn16,true,#[#[0,130633,108170,76006,74660,87820,112396,136972,154287],#[0,24576,41892,66468,91044,108359,133986,146095,154287],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,163382,154287],#[0,24576,41892,66468,91044,108359,132935,146095,154287]],(-40),383234,2^60⟩
def dn17 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn17
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,52054,2547,3597,5069,6119,7392,59145,592563],#[0,1274,5490,3795,5069,6119,13828,8666,21614],#[0,1050,38940,3597,14359,6119,43983,8442,164745],#[0,1471,45706,3795,20179,6342,7590,8864,9914]],(-32),19629,2^60⟩ ⟨dn17,true,#[#[0,53464,4126,4595,6576,7772,9444,60807,614695],#[0,1672,3344,4849,6520,7717,9697,10640,12565],#[0,1672,3414,4849,6520,7772,9697,10640,177431],#[0,1980,42048,4849,28193,8025,54118,10949,12620]],(-32),24932,2^60⟩
def dn18 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn18
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,6838,2522,4660,33911,4595,5793,9525,15669],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,9525,15669],#[0,6144,15207,155682,39783,33639,17153,19291,15669]],(-32),31338,2^60⟩ ⟨dn18,true,#[#[0,5088,(-11811),(-10838),17352,(-1886),4258,7494,18439],#[0,(-5667),1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000],#[0,3236,9380,12188,18332,152944,13638,7494,1828]],(-16),1827,2^60⟩
def dn19 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn19
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,21718,2464,5889,4928,8410,7392,28809,504883],#[0,1649,2464,14516,4928,16087,7392,10817,9856],#[0,815,17772,3279,22175,5743,26252,8207,97209],#[0,3425,4240,9216,16286,8353,9168,10817,11632]],(-32),21488,2^60⟩ ⟨dn19,true,#[#[0,22876,2923,6634,6183,9811,9191,30218,526762],#[0,1790,3008,6469,5932,14415,9025,12736,23364],#[0,1219,18575,4312,24133,7236,28647,10244,119691],#[0,3711,4679,6804,7687,9813,22129,12736,13955]],(-32),25903,2^60⟩
def dn20 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn20
def bank20 : Tariff := .axes ⟨dn20,false,#[#[0,405872,384584,413903,452582,412213,393216,403684,411876],#[0,10468,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000]],(-16),411876,2^60⟩ ⟨dn20,true,#[#[0,520642,484966,509779,547050,516413,496399,516096,524288],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,516096,524288]],(-32),1048576,2^60⟩
def dn21 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn21
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,35838,75597,109465,97444,112870,80640,43402,4838],#[0,29189,73414,104786,321088,104692,67828,29264,24374],#[0,72508,75503,112151,154064,112832,80266,77432,24374]],(-24),121818,2^60⟩ ⟨dn21,true,#[#[0,33546,73678,111554,106689,124523,80216,43352,34510],#[0,24356,78542,245332,106689,251216,80216,40315,26130],#[0,37223,61665,94401,135499,104594,80216,43352,26130]],(-24),132819,2^60⟩
def dn22 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn22
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,10240,40954,62125,72308,62068,44391,15394,31159],#[0,47314,109618,56575,67510,56741,113351,50693,(-172)],#[0,21113,51828,62068,72308,62068,80286,17505,5320]],(-24),72135,2^60⟩ ⟨dn22,true,#[#[0,9464,40184,61949,66076,61566,43642,14651,43882],#[0,34434,94466,56613,66076,64976,98043,35075,16086],#[0,13118,73683,54078,63541,64976,54736,25745,13551]],(-24),79627,2^60⟩
def dn23 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn23
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,34286,2499,40,10338,2562,7091,41377,560459],#[0,(-7476),2521,341,(-425),2863,7392,(-384),231977],#[0,(-7777),2521,62,12850,2562,7392,(-384),131625]],(-24),2177,2^60⟩ ⟨dn23,true,#[#[0,35243,2923,137,11392,3060,8241,42585,582137],#[0,(-7583),2923,875,522,3809,9057,658,253471],#[0,(-8332),30562,137,13813,3060,36673,658,153114]],(-24),3718,2^60⟩
def dn24 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn24
def bank24 : Tariff := .axes ⟨dn24,false,#[#[0,57344,98304,122880,131072,249878,98304,57344,16405],#[0,57344,1024000000,1024000000,1024000000,1024000000,1024000000,57365,16405]],(-24),147477,2^60⟩ ⟨dn24,true,#[#[0,(-73728),(-93469),60500,(-60701),60633,(-93469),(-134429),(-191773)],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,(-118045),(-191773)]],(-8),(-60701),2^60⟩
def dn25 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn25
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,7748,36063,14567,30556,15313,37498,9986,113680],#[0,15153,25573,21972,49581,22718,30466,20272,2147],#[0,27977,2328,49233,92508,22718,2238,17391,2984]],(-24),32703,2^60⟩ ⟨dn25,true,#[#[0,4394,32442,11843,27540,13048,35117,8265,131190],#[0,15697,11179,23146,49662,32847,28745,20351,21435],#[0,121,1987,52495,95383,25133,4653,20351,5859]],(-24),33398,2^60⟩
def dn26 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn26
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,4081,40939,86686,66071,86628,44375,9235,6645],#[0,56645,84964,56497,75625,56663,88697,60023,(-172)],#[0,12843,49702,373297,66071,370833,46099,9235,5320]],(-24),65898,2^60⟩ ⟨dn26,true,#[#[0,12288,49152,87670,68823,95110,52610,17475,28352],#[0,16834,69813,56535,74191,64898,84704,17475,16086],#[0,4848,41712,78576,475007,370779,161140,17475,13551]],(-24),82373,2^60⟩
def dn27 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn27
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,24823,81635,100700,94320,103099,84667,29371,817],#[0,5491,51065,75888,276335,197867,61000,(-7963),817],#[0,24823,81635,100700,94320,103099,84667,29371,817]],(-24),95136,2^60⟩ ⟨dn27,true,#[#[0,43316,100500,102783,103558,114743,105019,50095,30473],#[0,775,53694,216930,294272,85126,65504,19288,30473],#[0,43316,100500,102783,103558,114743,105019,50095,30473]],(-24),134031,2^60⟩
def dn28 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn28
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-8360),(-8227),(-7157),26484,(-1185),11103,14085,26373],#[0,12288,15271,27559,213680,146081,34600,34733,26373]],(-16),26373,2^60⟩ ⟨dn28,true,#[#[0,5071,(-7217),(-10722),20239,(-8869),3419,7156,19444],#[0,12288,16025,28313,17878,141171,26661,14373,19444]],(-16),19444,2^60⟩
def dn29 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn29
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,81166,2246,(-24102),(-19781),(-21581),7091,88257,679019],#[0,81166,109838,146702,136710,149223,114708,88257,392299]],(-16),116929,2^60⟩ ⟨dn29,true,#[#[0,81166,1908,(-25021),(-19685),(-21844),7226,88508,699740],#[0,81281,110352,147458,136865,150392,116485,88508,413000]],(-16),117179,2^60⟩
def bank30 : Tariff := .one ⟨#[59],(-8),(-8)⟩ 29
def dn31 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn31
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,60686,2246,(-26150),(-17733),(-23629),7091,67777,629867],#[0,60686,91406,122126,116230,124647,96276,67777,343147]],(-16),98497,2^60⟩ ⟨dn31,true,#[#[0,60686,1908,(-27069),(-17637),(-23892),7226,68028,650588],#[0,60801,91920,122882,116385,125816,98053,68028,363848]],(-16),98747,2^60⟩
def dn32 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn32
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,36831,84344,93931,136013,138722,160544,197375,213759],#[0,36831,65449,75037,117118,119827,160544,197375,213759]],(-16),213758,2^60⟩ ⟨dn32,true,#[#[0,2511,(-13873),(-37714),(-38813),(-67792),(-84176),(-108016),(-124400)],#[0,(-16384),(-32768),(-56609),(-57708),(-86687),(-102019),(-126911),(-124400)]],(-16),(-124401),2^60⟩
def dn33 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn33
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20480),(-33711),(-81610),(-85841),(-79009),(-30275),(-9795),10685],#[0,20480,92240,271976,354577,272114,71815,31165,10685]],(-16),10685,2^60⟩ ⟨dn33,true,#[#[0,(-20480),(-34589),(-81758),(-87150),(-70339),(-31152),(-10672),28308],#[0,20480,59667,270910,352853,268422,93599,30288,9808]],(-16),9808,2^60⟩
def dn34 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn34
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-20542),(-4158),23705,(-4018),(-20402),(-16384),0],#[0,16384,20402,4018,(-4266),4158,62125,16384,0]],(-16),0,2^60⟩ ⟨dn34,true,#[#[0,(-1274),(-2484),12475,28859,12541,1258,354,36201],#[0,16384,15480,4197,(-12121),12701,19221,18011,16738]],(-16),16737,2^60⟩
def dn35 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn35
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-17871),(-76297),(-66649),(-74610),(-11096),(-16635),7941],#[0,24576,222355,467072,582804,84238,59662,32517,7941]],(-16),7941,2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-31655),(-76239),(-67379),(-64988),(-10987),(-15271),27637],#[0,24576,221109,479228,76684,85543,60967,33881,9305]],(-16),9304,2^60⟩
def bank36 : Tariff := .one ⟨#[71],(-8),8⟩ 35
def dn37 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn37
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,2048,5473,(-11440),7995,7091,43955,520029],#[0,36864,73728,85867,92260,88388,78771,43955,233309]],(-16),80819,2^60⟩ ⟨dn37,true,#[#[0,36864,844,4555,(-11344),7731,7226,44206,540750],#[0,36980,73921,86623,92414,89558,80226,44206,254011]],(-16),81070,2^60⟩
def dn38 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn38
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-18432),(-36864),(-18432),(-28199),(-14881),(-33313),(-14881),1854],#[0,16735,51645,16735,30053,20286,55624,20286,1854]],(-16),1854,2^60⟩ ⟨dn38,true,#[#[0,(-4367),(-22799),(-8206),(-19836),(-1404),(-18721),(-171),18261],#[0,21057,36982,19665,38097,28338,41059,22627,18261]],(-16),18260,2^60⟩
def dn39 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn39
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-9305),(-79562),(-73553),(-76961),(-701),(-13891),10685],#[0,24576,172112,87645,504096,90247,183748,35261,10685]],(-16),10684,2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-23836),(-79710),(-74862),(-68291),(-2834),(-14768),28308],#[0,24576,169384,373310,84670,89517,64941,34384,9808]],(-16),9807,2^60⟩
def bank40 : Tariff := .one ⟨#[79],8,(-8)⟩ 39
def chart : Sheet := ⟨frame,256,#[2919856,3083696,3147739,3305064,3196361,3673843,3206601,3673970,3551383,3848067,3227251,4779194,3239655,3854707,4194832,4262457,3207515,4847228,3250514,5940223,4230668,3955838,3212995,5970560,3736073,4065144,4323829,4900153,3136638,6239565,3155070,4772260,4175354,3845017,4423586,6881308,3248133,3982438,4351482,7216220,2919856,6051660,2919856,4584738,5159226,3529003,2919856,6958765,3206601,4831628,3664377,4723924,2919856,6028033,3821237,5742181,3745525,3661828,2919856,14712832,2919856,3657732,5169197,4753365,3847861,6262011,2919856,4474241,3671319,6759953,2919856,14123008,2919856,3720531,5289430,4704133,3847861,6667437,2919856,13139968,4323829],#[0,2481653,838674,2239,(-244406),17026,866412,2523218,0,2488952,290693,(-970601),(-1620742),(-1812565),(-1617769),(-960429),310605,2549363,852358,(-971024),(-1991692),(-2456563),(-2588080),(-2454795),(-1985482),(-955766),896865,2,(-1621421),(-2456588),(-2753968),(-2836912),(-2753968),(-2452074),(-1612247),41781,(-253847),(-1812660),(-2588080),(-2836912),(-2919856),(-2836912),(-2588041),(-1805319),(-212070),5126,(-1618899),(-2454870),(-2753968),(-2836912),(-2753968),(-2449552),(-1609783),46904,866007,(-962543),(-1986820),(-2453127),(-2588080),(-2449950),(-1980439),(-947287),919121,2511091,308946,(-957881),(-1613349),(-1805473),(-1610377),(-947710),328854,2559849,0,2518891,880814,21896,(-232693),36681,908551,2559163,5124144],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[2,3,4,6,12],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[2,3,5,6,10,15,30],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[2,3,4,6,9,12,18,36],#[37],#[2,19,38],#[3,13,39],#[2,4,5,8,10,20,40],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[2,3,4,6,8,12,16,24],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,7078929013460172668927,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,9453956337776145203200,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,131200,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,1815749912663378584666624,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalSixteenFarModesRequireThirtyOnTheOppositeOuterRim

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalSixteenFarModesRequireThirtyOnTheOppositeOuterRim
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=305943659 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalSixteenFarModesRequireThirtyOnTheOppositeOuterRim

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalSixteenFarModesRequireThirtyOnTheOppositeOuterRim
open Finset PublicNineGrid
theorem settledOriginalDivisors0 : paidDivisorPage chart freeChairs 0=true := by
 have pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
 have pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 15960 152 152 (by decide +kernel)
 have pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ 0 21000 108 100 (by decide +kernel)
 have pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 1023120 1287720 72 72 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

theorem settledOriginalDivisors1 : paidDivisorPage chart freeChairs 1=true := by
 have pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 721560 742560 56 64 (by decide +kernel)
 have pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ 1034880 1247400 52 44 (by decide +kernel)
 have pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 721560 742560 44 44 (by decide +kernel)
 have pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := acceptsTheOriginalBank _ _ _ _ _ 59640 (-55440) 32 32 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

theorem settledOriginalDivisors2 : paidDivisorPage chart freeChairs 2=true := by
 have pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 1144080 1165920 36 28 (by decide +kernel)
 have pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := acceptsTheOriginalBank _ _ _ _ _ 1116360 1377600 24 32 (by decide +kernel)
 have pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := acceptsTheOriginalBank _ _ _ _ _ 1059240 1393560 28 28 (by decide +kernel)
 have pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay9
 · exact pay10
 · exact pay11
 · exact pay12

theorem settledOriginalDivisors3 : paidDivisorPage chart freeChairs 3=true := by
 have pay13 : (chart.purse 13).quickAccept chart.frame freeChairs 13 (chart.rate 13)=true := acceptsTheOriginalBank _ _ _ _ _ 1059240 1393560 24 24 (by decide +kernel)
 have pay14 : (chart.purse 14).quickAccept chart.frame freeChairs 14 (chart.rate 14)=true := by decide +kernel
 have pay15 : (chart.purse 15).quickAccept chart.frame freeChairs 15 (chart.rate 15)=true := by decide +kernel
 have pay16 : (chart.purse 16).quickAccept chart.frame freeChairs 16 (chart.rate 16)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay13
 · exact pay14
 · exact pay15
 · exact pay16

theorem settledOriginalDivisors4 : paidDivisorPage chart freeChairs 4=true := by
 have pay17 : (chart.purse 17).quickAccept chart.frame freeChairs 17 (chart.rate 17)=true := by decide +kernel
 have pay18 : (chart.purse 18).quickAccept chart.frame freeChairs 18 (chart.rate 18)=true := by decide +kernel
 have pay19 : (chart.purse 19).quickAccept chart.frame freeChairs 19 (chart.rate 19)=true := by decide +kernel
 have pay20 : (chart.purse 20).quickAccept chart.frame freeChairs 20 (chart.rate 20)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay17
 · exact pay18
 · exact pay19
 · exact pay20

theorem settledOriginalDivisors5 : paidDivisorPage chart freeChairs 5=true := by
 have pay21 : (chart.purse 21).quickAccept chart.frame freeChairs 21 (chart.rate 21)=true := by decide +kernel
 have pay22 : (chart.purse 22).quickAccept chart.frame freeChairs 22 (chart.rate 22)=true := by decide +kernel
 have pay23 : (chart.purse 23).quickAccept chart.frame freeChairs 23 (chart.rate 23)=true := by decide +kernel
 have pay24 : (chart.purse 24).quickAccept chart.frame freeChairs 24 (chart.rate 24)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay21
 · exact pay22
 · exact pay23
 · exact pay24

theorem settledOriginalDivisors6 : paidDivisorPage chart freeChairs 6=true := by
 have pay25 : (chart.purse 25).quickAccept chart.frame freeChairs 25 (chart.rate 25)=true := by decide +kernel
 have pay26 : (chart.purse 26).quickAccept chart.frame freeChairs 26 (chart.rate 26)=true := by decide +kernel
 have pay27 : (chart.purse 27).quickAccept chart.frame freeChairs 27 (chart.rate 27)=true := by decide +kernel
 have pay28 : (chart.purse 28).quickAccept chart.frame freeChairs 28 (chart.rate 28)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay25
 · exact pay26
 · exact pay27
 · exact pay28

theorem settledOriginalDivisors7 : paidDivisorPage chart freeChairs 7=true := by
 have pay29 : (chart.purse 29).quickAccept chart.frame freeChairs 29 (chart.rate 29)=true := by decide +kernel
 have pay30 : (chart.purse 30).quickAccept chart.frame freeChairs 30 (chart.rate 30)=true := by decide +kernel
 have pay31 : (chart.purse 31).quickAccept chart.frame freeChairs 31 (chart.rate 31)=true := by decide +kernel
 have pay32 : (chart.purse 32).quickAccept chart.frame freeChairs 32 (chart.rate 32)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay29
 · exact pay30
 · exact pay31
 · exact pay32

theorem settledOriginalDivisors8 : paidDivisorPage chart freeChairs 8=true := by
 have pay33 : (chart.purse 33).quickAccept chart.frame freeChairs 33 (chart.rate 33)=true := by decide +kernel
 have pay34 : (chart.purse 34).quickAccept chart.frame freeChairs 34 (chart.rate 34)=true := by decide +kernel
 have pay35 : (chart.purse 35).quickAccept chart.frame freeChairs 35 (chart.rate 35)=true := by decide +kernel
 have pay36 : (chart.purse 36).quickAccept chart.frame freeChairs 36 (chart.rate 36)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay33
 · exact pay34
 · exact pay35
 · exact pay36

theorem settledOriginalDivisors9 : paidDivisorPage chart freeChairs 9=true := by
 have pay37 : (chart.purse 37).quickAccept chart.frame freeChairs 37 (chart.rate 37)=true := by decide +kernel
 have pay38 : (chart.purse 38).quickAccept chart.frame freeChairs 38 (chart.rate 38)=true := by decide +kernel
 have pay39 : (chart.purse 39).quickAccept chart.frame freeChairs 39 (chart.rate 39)=true := by decide +kernel
 have pay40 : (chart.purse 40).quickAccept chart.frame freeChairs 40 (chart.rate 40)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay37
 · exact pay38
 · exact pay39
 · exact pay40

theorem accountedOriginalOwners0 : paidOwnerPage chart freeChairs 0=true ∧ (∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 0 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners1 : paidOwnerPage chart freeChairs 1=true ∧ (∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 1 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners2 : paidOwnerPage chart freeChairs 2=true ∧ (∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 2 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners3 : paidOwnerPage chart freeChairs 3=true ∧ (∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 3 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners4 : paidOwnerPage chart freeChairs 4=true ∧ (∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 4 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners5 : paidOwnerPage chart freeChairs 5=true ∧ (∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 5 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners6 : paidOwnerPage chart freeChairs 6=true ∧ (∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 6 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners7 : paidOwnerPage chart freeChairs 7=true ∧ (∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 7 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners8 : paidOwnerPage chart freeChairs 8=true ∧ (∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 8 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem oneSparsePhysicalKernel : allPayments chart freeChairs ∧ decide chart.exactMenu=true := by
 constructor
 · constructor
   · intro j
     fin_cases j
     · exact accountedOriginalOwners0.1
     · exact accountedOriginalOwners1.1
     · exact accountedOriginalOwners2.1
     · exact accountedOriginalOwners3.1
     · exact accountedOriginalOwners4.1
     · exact accountedOriginalOwners5.1
     · exact accountedOriginalOwners6.1
     · exact accountedOriginalOwners7.1
     · exact accountedOriginalOwners8.1
   · intro j
     fin_cases j
     · exact settledOriginalDivisors0
     · exact settledOriginalDivisors1
     · exact settledOriginalDivisors2
     · exact settledOriginalDivisors3
     · exact settledOriginalDivisors4
     · exact settledOriginalDivisors5
     · exact settledOriginalDivisors6
     · exact settledOriginalDivisors7
     · exact settledOriginalDivisors8
     · exact settledOriginalDivisors9
 · apply decide_eq_true
   have test(j k:Fin 9):chart.contributors (tile j k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile j k)=true):=by
    fin_cases j
    · exact accountedOriginalOwners0.2 k
    · exact accountedOriginalOwners1.2 k
    · exact accountedOriginalOwners2.2 k
    · exact accountedOriginalOwners3.2 k
    · exact accountedOriginalOwners4.2 k
    · exact accountedOriginalOwners5.2 k
    · exact accountedOriginalOwners6.2 k
    · exact accountedOriginalOwners7.2 k
    · exact accountedOriginalOwners8.2 k
   intro i
   let j:Fin 9 := ⟨i.val/9,by omega⟩
   let k:Fin 9 := ⟨i.val%9,Nat.mod_lt _ (by decide)⟩
   have e:tile j k=i:=Fin.ext (by dsimp [tile,j,k]; omega)
   exact e ▸ test j k
theorem genuinePhysicalCeiling(q:Board)(h60:q 59=0)(h72:q 71=8)(h80:q 79=72)(h36:q 35 ∈ ({63,73}:Finset Cell))(h40:q 39 ∈ ({7,17}:Finset Cell))(h48:q 47 ∈ ({9,71,79,80}:Finset Cell))(h30:q 29 ∉ ({17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}:Finset Cell)): DelacorteNinePhysical.physical q≤298773:=by
 have he : chart.frame.holds q := by
  intro i hi
  change i ∈ ({59,71,79}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact h60
  · exact h72
  · exact h80
 have cap:=PublicNineGrid.originalBound chart freeChairs 298773 oneSparsePhysicalKernel.1 chairs oneSparsePhysicalKernel.2 (by decide) (by rw [total]; decide) q he (fun i=>by
   by_cases e36:i=35
   · subst i
     have ok:∀s:Cell,s ∈ ({63,73}:Finset Cell) → chart.extra 35 s=true:=by decide +kernel
     exact ok _ h36
   by_cases e40:i=39
   · subst i
     have ok:∀s:Cell,s ∈ ({7,17}:Finset Cell) → chart.extra 39 s=true:=by decide +kernel
     exact ok _ h40
   by_cases e48:i=47
   · subst i
     have ok:∀s:Cell,s ∈ ({9,71,79,80}:Finset Cell) → chart.extra 47 s=true:=by decide +kernel
     exact ok _ h48
   by_cases e30:i=29
   · subst i
     have ok:∀s:Cell,s ∉ ({17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}:Finset Cell) → chart.extra 29 s=true:=by decide +kernel
     exact ok _ h30
   have rest:∀u v:Cell,u≠35 → u≠39 → u≠47 → u≠29 → chart.extra u v=true:=by decide +kernel
   exact rest i (q i) e36 e40 e48 e30)
 have same:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalSixteenFarModesRequireThirtyOnTheOppositeOuterRim

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarNineGridAllNeutralLabelsInTheActualCentralTwentyOne
open Finset PublicNineGrid
def frame : Frame := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.frame
def freeChairs : ℕ := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.freeChairs
def dn2 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn2
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-304),0,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-304),0,2^60⟩
def dn3 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn3
def bank3 : Tariff := .axes ⟨dn3,false,#[#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156],#[(-156),(-117),(-78),(-39),0,39,78,117,156]],(-216),312,2^60⟩ ⟨dn3,true,#[#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212],#[(-212),(-159),(-106),(-53),0,53,106,159,212]],(-200),0,2^60⟩
def dn4 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn4
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124]],(-144),1124,2^60⟩ ⟨dn4,true,#[#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316],#[(-1316),(-987),(-658),(-329),0,329,658,987,1316]],(-144),1316,2^60⟩
def dn5 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn5
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124]],(-112),0,2^60⟩ ⟨dn5,true,#[#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176]],(-128),2352,2^60⟩
def dn6 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn6
def bank6 : Tariff := .axes ⟨dn6,false,#[#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124]],(-104),2248,2^60⟩ ⟨dn6,true,#[#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212]],(-88),0,2^60⟩
def dn7 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn7
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124]],(-88),0,2^60⟩ ⟨dn7,true,#[#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176]],(-88),0,2^60⟩
def dn8 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn8
def bank8 : Tariff := .axes ⟨dn8,false,#[#[(-316),(-237),(-158),(-79),0,79,158,237,316],#[(-316),(-237),(-158),(-79),0,79,158,237,316],#[(-316),(-237),(-158),(-79),0,79,158,237,316],#[(-316),(-237),(-158),(-79),0,79,158,237,316],#[(-316),(-237),(-158),(-79),0,79,158,237,316],#[(-316),(-237),(-158),(-79),0,79,158,237,316],#[(-316),(-237),(-158),(-79),0,79,158,237,316],#[(-316),(-237),(-158),(-79),0,79,158,237,316]],(-64),0,2^60⟩ ⟨dn8,true,#[#[(-108),(-81),(-54),(-27),0,27,54,81,108],#[(-108),(-81),(-54),(-27),0,27,54,81,108],#[(-108),(-81),(-54),(-27),0,27,54,81,108],#[(-108),(-81),(-54),(-27),0,27,54,81,108],#[(-108),(-81),(-54),(-27),0,27,54,81,108],#[(-108),(-81),(-54),(-27),0,27,54,81,108],#[(-108),(-81),(-54),(-27),0,27,54,81,108],#[(-108),(-81),(-54),(-27),0,27,54,81,108]],(-64),0,2^60⟩
def dn9 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn9
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-1668),(-1251),(-834),(-417),0,417,834,1251,1668],#[(-1668),(-1251),(-834),(-417),0,417,834,1251,1668],#[(-1668),(-1251),(-834),(-417),0,417,834,1251,1668],#[(-1668),(-1251),(-834),(-417),0,417,834,1251,1668],#[(-1668),(-1251),(-834),(-417),0,417,834,1251,1668],#[(-1668),(-1251),(-834),(-417),0,417,834,1251,1668],#[(-1668),(-1251),(-834),(-417),0,417,834,1251,1668],#[(-1668),(-1251),(-834),(-417),0,417,834,1251,1668]],(-72),1668,2^60⟩ ⟨dn9,true,#[#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212],#[(-1212),(-909),(-606),(-303),0,303,606,909,1212]],(-56),(-1212),2^60⟩
def dn10 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn10
def bank10 : Tariff := .axes ⟨dn10,false,#[#[(-868),(-651),(-434),(-217),0,217,434,651,868],#[(-868),(-651),(-434),(-217),0,217,434,651,868],#[(-868),(-651),(-434),(-217),0,217,434,651,868],#[(-868),(-651),(-434),(-217),0,217,434,651,868],#[(-868),(-651),(-434),(-217),0,217,434,651,868],#[(-868),(-651),(-434),(-217),0,217,434,651,868]],(-48),0,2^60⟩ ⟨dn10,true,#[#[(-920),(-690),(-460),(-230),0,230,460,690,920],#[(-920),(-690),(-460),(-230),0,230,460,690,920],#[(-920),(-690),(-460),(-230),0,230,460,690,920],#[(-920),(-690),(-460),(-230),0,230,460,690,920],#[(-920),(-690),(-460),(-230),0,230,460,690,920],#[(-920),(-690),(-460),(-230),0,230,460,690,920]],(-64),1840,2^60⟩
def dn11 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn11
def bank11 : Tariff := .axes ⟨dn11,false,#[#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124]],(-56),0,2^60⟩ ⟨dn11,true,#[#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176]],(-56),0,2^60⟩
def dn12 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn12
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,1245,31461,(-12288),4379,(-4112),45213,4982,(-74)],#[0,4078,(-58),129138,8118,137157,8118,4022,(-74)],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,4022,(-74)],#[0,(-4096),1024000000,1024000000,1024000000,1024000000,1024000000,4022,(-74)]],(-48),(-222),2^60⟩ ⟨dn12,true,#[#[0,199363,215756,181677,194832,184320,218022,200704,196608],#[0,122480,185773,181677,388707,320718,196608,200704,211143],#[0,(-4096),1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,214190,196608]],(-32),393216,2^60⟩
def dn13 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn13
def bank13 : Tariff := .axes ⟨dn13,false,#[#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124],#[(-1124),(-843),(-562),(-281),0,281,562,843,1124]],(-48),0,2^60⟩ ⟨dn13,true,#[#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176],#[(-1176),(-882),(-588),(-294),0,294,588,882,1176]],(-48),0,2^60⟩
def dn14 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn14
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,6144,8815,20653,16373,20750,9939,7830,55119],#[0,4886,7558,25288,16967,23550,10533,8424,4728],#[0,(-1034),5110,140259,214271,14264,10533,8424,2280],#[0,28576,6929,13073,15745,16083,10533,8424,4100],#[0,6144,183570,409980,16373,409546,185436,4389,5986]],(-40),22752,2^60⟩ ⟨dn14,true,#[#[0,(-1478),1206,13119,9011,13242,2384,288,54160],#[0,4230,843,14125,79618,15813,2384,288,2610],#[0,(-2096),1206,3528,2158,4480,2384,288,2973],#[0,2322,952,87934,146179,90540,2384,22010,3335],#[0,(-2096),1206,395147,2158,394687,2384,288,2973]],(-40),2959,2^60⟩
def dn15 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn15
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,23774,16065,26002,16327,34740,17031,25223,12382],#[0,396128,443936,580194,613029,456865,194677,4895,13087],#[0,32978,9084,51215,96419,59120,17031,35900,13087],#[0,8192,7947,16139,17031,25223,17031,20574,13087]],(-40),42500,2^60⟩ ⟨dn15,true,#[#[0,10431,2722,16059,2928,19272,3688,11880,5332],#[0,384992,436481,568289,597633,439364,175821,(-4293),3899],#[0,9783,735,38565,80426,41171,3138,11330,3899],#[0,12305,760,36845,87729,11120,3688,11880,3899]],(-40),10725,2^60⟩
def dn16 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn16
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,(-19710),(-44512),(-68853),(-76519),(-60193),(-43702),(-18495),602],#[0,(-20171),(-44512),(-69314),(-81228),(-114053),(-127190),(-179589),(-212509)],#[0,(-32616),1024000000,1024000000,1024000000,1024000000,1024000000,(-179589),(-220549)],#[0,(-20624),(-34991),(-69314),(-89477),(-114053),(-125694),(-179589),(-212509)]],(-24),(-326410),2^60⟩ ⟨dn16,true,#[#[0,141568,116796,88588,77496,93151,117727,142965,162455],#[0,24576,51757,69304,93880,114032,138608,154263,162455],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,154263,162455],#[0,24576,44728,69304,89456,114032,138608,154263,162455]],(-40),402406,2^60⟩
def dn17 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn17
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,54407,658,895,1194,1475,1782,54407,585233],#[0,307,615,895,1194,1475,1782,2090,4610],#[0,281,1940,895,11428,1475,1782,2063,145777],#[0,13717,44708,887,1194,9626,44751,14323,2362]],(-32),4732,2^60⟩ ⟨dn17,true,#[#[0,54473,676,927,1282,1516,1837,54518,591776],#[0,356,624,979,30673,1533,1889,2139,2460],#[0,321,38545,979,11522,1585,38387,2139,152272],#[0,356,16740,979,1300,4071,32641,2192,2495]],(-32),4954,2^60⟩
def dn18 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn18
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,7360,3345,2468,33335,10372,11291,10279,13084],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,6940,13084],#[0,6144,10876,141428,8856,157376,16760,15883,13084]],(-32),26168,2^60⟩ ⟨dn18,true,#[#[0,982,(-5021),(-10207),17309,(-7619),(-2652),2477,3829],#[0,5129,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000],#[0,1352,10346,11448,8908,146244,8850,2847,3829]],(-16),3829,2^60⟩
def dn19 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn19
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,20581,658,939,144,1519,1782,20581,494062],#[0,1453,2906,7164,4544,3749,4030,3235,4689],#[0,1453,20413,3170,21895,3749,22503,3235,109166],#[0,(-795),14047,2111,5097,9805,2954,3277,2441]],(-32),7128,2^60⟩ ⟨dn19,true,#[#[0,22780,658,953,2366,1541,1818,22826,502740],#[0,(-825),658,935,110,1541,1818,993,2477],#[0,(-825),18148,935,110,1541,20292,993,93783],#[0,(-825),3938,935,110,2990,6433,993,2477]],(-32),2644,2^60⟩
def dn20 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn20
def bank20 : Tariff := .axes ⟨dn20,false,#[#[0,411741,380172,409974,451040,417796,393216,414416,404828],#[0,3420,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000]],(-16),404828,2^60⟩ ⟨dn20,true,#[#[0,515767,501442,526781,564343,528981,503033,516096,524288],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,516096,524288]],(-32),1048576,2^60⟩
def dn21 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn21
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,47897,85244,126946,115223,135685,86210,49346,2283],#[0,35987,83741,113739,126027,247910,90292,29811,13087],#[0,46424,77752,113739,156894,121643,86210,49346,13087]],(-24),128309,2^60⟩ ⟨dn21,true,#[#[0,34004,71351,127103,111924,130316,72318,35454,5332],#[0,28801,81314,239703,323895,241358,82541,31729,4410],#[0,61420,69914,101600,141414,104206,72318,62967,4410]],(-24),116334,2^60⟩
def dn22 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn22
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,10240,40947,65073,75313,65169,42071,11926,28614],#[0,41545,109119,54113,66724,62368,109119,44178,(-1018)],#[0,24126,54833,250588,75313,65073,86359,21984,9942]],(-24),74294,2^60⟩ ⟨dn22,true,#[#[0,9121,39841,64041,65959,64164,41018,10887,25662],#[0,35565,100472,54166,63287,58195,100334,35359,3124],#[0,15878,70341,56838,67078,58195,47955,17824,5795]],(-24),69082,2^60⟩
def dn23 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn23
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,36630,579,(-3062),6770,(-2482),1703,36630,553119],#[0,(-9174),658,(-3062),(-4408),(-2404),1782,(-7470),222299],#[0,(-9253),1861,(-3062),9519,(-2482),1703,(-7470),121908]],(-24),(-9954),2^60⟩ ⟨dn23,true,#[#[0,36677,606,(-3022),6840,(-2433),1766,36723,559645],#[0,(-9221),641,(-3039),(-4416),(-2327),1818,(-7455),228747],#[0,(-9273),29169,(-3039),9552,(-2433),29011,(-7455),128342]],(-24),(-9888),2^60⟩
def dn24 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn24
def bank24 : Tariff := .axes ⟨dn24,false,#[#[0,57344,98304,122880,326025,122880,98304,60212,19252],#[0,57344,1024000000,1024000000,1024000000,1024000000,1024000000,57344,19252]],(-24),150324,2^60⟩ ⟨dn24,true,#[#[0,(-73728),(-101747),50710,(-77656),(-85848),(-110424),(-147010),(-208728)],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,(-135000),(-208728)]],(-8),(-77656),2^60⟩
def dn25 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn25
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,14894,41685,21943,38379,22040,41685,15227,115692],#[0,13962,26801,21011,50071,29395,35707,18323,864],#[0,24161,3005,55793,106666,55448,3536,17203,3337]],(-24),39242,2^60⟩ ⟨dn25,true,#[#[0,281,30972,7373,23819,7496,30972,650,107533],#[0,13633,18223,21168,46771,24026,21130,15935,3913],#[0,12145,1613,22093,19518,51031,2302,15935,2425]],(-24),23431,2^60⟩
def dn26 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn26
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,12288,49139,97841,79650,97937,50263,13974,9942],#[0,12105,86831,56402,77205,64657,95481,16081,(-1018)],#[0,18223,55074,67362,490746,67362,52369,16081,9942]],(-24),78631,2^60⟩ ⟨dn26,true,#[#[0,10155,47019,92600,69281,95918,48196,11921,5975],#[0,59103,78185,56455,73768,60484,80697,60812,3124],#[0,9975,156597,59127,473897,60484,48196,11921,5795]],(-24),72405,2^60⟩
def dn27 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn27
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,34459,81711,92098,86383,100565,82133,35092,1193],#[0,(-5715),41536,75996,294731,67951,48861,(-12988),1193],#[0,26414,81711,92098,86383,100565,82133,27047,1193]],(-24),87575,2^60⟩ ⟨dn27,true,#[#[0,27392,74772,92637,83593,95833,75703,28790,5262],#[0,(-9044),37769,197369,282722,65161,41634,(-5279),5262],#[0,27392,82816,92637,83593,95833,83748,28790,5262]],(-24),88855,2^60⟩
def dn28 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn28
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-2962),(-26790),(-39078),2335,(-29084),(-16796),(-2525),9763],#[0,14272,26560,148660,219962,153749,36553,37474,9763]],(-16),9763,2^60⟩ ⟨dn28,true,#[#[0,(-12114),(-24402),(-36690),(-72583),(-35719),(-23431),(-6463),5825],#[0,32317,29256,66120,78408,66120,30228,17940,5825]],(-16),5825,2^60⟩
def dn29 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn29
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,84610,0,(-31067),(-28814),(-30488),0,84610,672779],#[0,84610,115142,151962,142096,152620,115677,84610,386059]],(-16),113282,2^60⟩ ⟨dn29,true,#[#[0,84610,0,(-31054),(-28792),(-30465),46,84655,679257],#[0,84610,115121,152032,142119,152744,115709,84655,392537]],(-16),113327,2^60⟩
def bank30 : Tariff := .one ⟨#[59],(-8),(-8)⟩ 29
def dn31 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn31
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,64130,0,(-33115),(-26766),(-32536),0,64130,623627],#[0,64130,96710,127386,121616,128044,97245,64130,336907]],(-16),94850,2^60⟩ ⟨dn31,true,#[#[0,64130,0,(-33102),(-26744),(-32513),46,64175,630105],#[0,64130,96689,127456,121639,128168,97277,64175,343385]],(-16),94895,2^60⟩
def dn32 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn32
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,32118,72018,78881,115896,132280,164156,196727,213111],#[0,32571,64446,80830,126094,134229,164608,196727,213111]],(-16),213110,2^60⟩ ⟨dn32,true,#[#[0,(-16384),(-32768),(-59489),(-62389),(-99653),(-116037),(-142758),(-157193)],#[0,(-14435),(-23790),(-57540),(-56016),(-97704),(-114088),(-140809),(-157193)]],(-16),(-157193),2^60⟩
def dn33 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn33
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20480),(-36501),(-80135),(-83666),(-71396),(-35535),(-15055),5425],#[0,20480,82853,76821,346588,270513,65080,25905,5425]],(-16),5425,2^60⟩ ⟨dn33,true,#[#[0,(-20480),(-38561),(-83120),(-90108),(-79908),(-37594),(-17114),5332],#[0,20480,62793,261582,342356,262831,87582,23846,3366]],(-16),3365,2^60⟩
def dn34 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn34
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-33612),(-21773),(-30183),(-21695),(-32531),(-16147),237],#[0,16384,32768,21931,30420,22010,33849,17465,237]],(-16),236,2^60⟩ ⟨dn34,true,#[#[0,(-15149),(-32311),(-19106),(-23947),(-18949),(-31221),(-13400),44557],#[0,19188,50157,21933,26931,22090,35295,18911,2984]],(-16),2984,2^60⟩
def dn35 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn35
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-13083),(-74232),(-63669),(-65977),(-4433),(-20601),3975],#[0,24576,45376,69952,578354,78208,53632,28551,3975]],(-16),3975,2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-21661),(-77701),(-70594),(-74972),(-19011),(-22660),3399],#[0,24576,221475,76888,581202,79617,222026,26492,1916]],(-16),1916,2^60⟩
def bank36 : Tariff := .one ⟨#[71],(-8),8⟩ 35
def dn37 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn37
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,0,(-843),(-16380),(-264),0,36864,510345],#[0,36864,73728,83590,90108,84248,73728,36864,223625]],(-16),73728,2^60⟩ ⟨dn37,true,#[#[0,36864,0,(-830),(-16357),(-241),54,36910,516823],#[0,36864,73720,83660,90131,84372,73774,36910,230103]],(-16),73774,2^60⟩
def dn38 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn38
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-18432),(-36398),(-17966),(-34941),(-5172),(-35274),(-16842),158],#[0,17000,35432,17000,35099,18124,56298,18590,158]],(-16),158,2^60⟩ ⟨dn38,true,#[#[0,(-16925),(-34895),(-11500),(-33700),(-8200),(-33700),(-15211),5633],#[0,18489,36921,18489,36921,19684,38116,20146,3221]],(-16),3221,2^60⟩
def dn39 : Donors := _root_.ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.dn39
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-4891),(-78087),(-71378),(-69348),4725,(-19151),5425],#[0,24576,162725,389312,76803,397489,179182,30001,5425]],(-16),5425,2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-13469),(-81072),(-77820),(-77860),(-9852),(-21210),5332],#[0,24576,56649,388558,81185,389807,167454,27942,3366]],(-16),3365,2^60⟩
def bank40 : Tariff := .one ⟨#[79],8,(-8)⟩ 39
def chart : Sheet := ⟨frame,256,#[(-870775),(-429840),(-372413),(-215373),(-321938),154255,(-311698),154277,31688,330430,(-291218),1257340,(-280978),338891,650676,747757,(-319496),1322790,(-278511),2425571,716805,434870,(-313284),2441595,217663,550592,786234,1345987,(-393096),2984782,(-374664),1226040,648988,285209,897394,3348747,(-280951),441502,825116,3702171,(-593680),2518007,(-593680),1060418,1615284,0,(-593680),3424804,(-311698),1306303,136181,1201971,(-593680),2483039,303485,2218586,219230,146455,(-593680),14712832,(-593680),142359,1643503,1227989,330109,2732460,(-593680),960950,143110,3229368,(-593680),14123008,(-593680),194177,1742078,1166358,330109,3140253,(-593680),13139968,786234],#[0,6029144,4381843,3534368,3276848,3539640,4386848,6038358,0,6037343,3823892,2555734,1902669,1711506,1903381,2558088,3829341,6051706,4390367,2555707,1534328,1063482,925456,1064071,1534382,2559239,4399467,3534132,1902598,1063469,759568,676624,759568,1064645,1904733,3542239,3280041,1711484,925456,676624,593680,676624,925480,1711529,3288148,3543511,1903257,1064048,759568,676624,759568,1065208,1905391,3551618,4401266,2557955,1534328,1064606,925456,1065194,1535505,2561486,4415623,6044237,3831239,2559105,1904687,1711506,1905399,2561459,3836687,6058596,0,6049321,4400829,3539214,3281693,3543121,4405833,6058534,8621120],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[2,3,4,6,12],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[2,3,5,6,10,15,30],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[2,3,4,6,9,12,18,36],#[37],#[2,19,38],#[3,13,39],#[2,4,5,8,10,20,40],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[2,3,4,6,8,12,16,24],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417850626051541806612479,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,1203045928965960122958848,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2410772710215798176743424,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,9453956337776145203200,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,131200,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,1815749912663378584666624,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarNineGridAllNeutralLabelsInTheActualCentralTwentyOne

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarNineGridAllNeutralLabelsInTheActualCentralTwentyOne
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=305973059 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarNineGridAllNeutralLabelsInTheActualCentralTwentyOne

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarNineGridAllNeutralLabelsInTheActualCentralTwentyOne
open Finset PublicNineGrid
theorem settledOriginalDivisors0 : paidDivisorPage chart freeChairs 0=true := by
 have pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
 have pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 152 152 (by decide +kernel)
 have pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ 32760 44520 108 100 (by decide +kernel)
 have pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 236040 276360 72 72 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

theorem settledOriginalDivisors1 : paidDivisorPage chart freeChairs 1=true := by
 have pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 236040 246960 56 64 (by decide +kernel)
 have pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ 236040 254520 52 44 (by decide +kernel)
 have pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 236040 246960 44 44 (by decide +kernel)
 have pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := acceptsTheOriginalBank _ _ _ _ _ 66360 22680 32 32 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

theorem settledOriginalDivisors2 : paidDivisorPage chart freeChairs 2=true := by
 have pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 350280 254520 36 28 (by decide +kernel)
 have pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := acceptsTheOriginalBank _ _ _ _ _ 182280 193200 24 32 (by decide +kernel)
 have pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := acceptsTheOriginalBank _ _ _ _ _ 236040 246960 28 28 (by decide +kernel)
 have pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay9
 · exact pay10
 · exact pay11
 · exact pay12

theorem settledOriginalDivisors3 : paidDivisorPage chart freeChairs 3=true := by
 have pay13 : (chart.purse 13).quickAccept chart.frame freeChairs 13 (chart.rate 13)=true := acceptsTheOriginalBank _ _ _ _ _ 236040 246960 24 24 (by decide +kernel)
 have pay14 : (chart.purse 14).quickAccept chart.frame freeChairs 14 (chart.rate 14)=true := by decide +kernel
 have pay15 : (chart.purse 15).quickAccept chart.frame freeChairs 15 (chart.rate 15)=true := by decide +kernel
 have pay16 : (chart.purse 16).quickAccept chart.frame freeChairs 16 (chart.rate 16)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay13
 · exact pay14
 · exact pay15
 · exact pay16

theorem settledOriginalDivisors4 : paidDivisorPage chart freeChairs 4=true := by
 have pay17 : (chart.purse 17).quickAccept chart.frame freeChairs 17 (chart.rate 17)=true := by decide +kernel
 have pay18 : (chart.purse 18).quickAccept chart.frame freeChairs 18 (chart.rate 18)=true := by decide +kernel
 have pay19 : (chart.purse 19).quickAccept chart.frame freeChairs 19 (chart.rate 19)=true := by decide +kernel
 have pay20 : (chart.purse 20).quickAccept chart.frame freeChairs 20 (chart.rate 20)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay17
 · exact pay18
 · exact pay19
 · exact pay20

theorem settledOriginalDivisors5 : paidDivisorPage chart freeChairs 5=true := by
 have pay21 : (chart.purse 21).quickAccept chart.frame freeChairs 21 (chart.rate 21)=true := by decide +kernel
 have pay22 : (chart.purse 22).quickAccept chart.frame freeChairs 22 (chart.rate 22)=true := by decide +kernel
 have pay23 : (chart.purse 23).quickAccept chart.frame freeChairs 23 (chart.rate 23)=true := by decide +kernel
 have pay24 : (chart.purse 24).quickAccept chart.frame freeChairs 24 (chart.rate 24)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay21
 · exact pay22
 · exact pay23
 · exact pay24

theorem settledOriginalDivisors6 : paidDivisorPage chart freeChairs 6=true := by
 have pay25 : (chart.purse 25).quickAccept chart.frame freeChairs 25 (chart.rate 25)=true := by decide +kernel
 have pay26 : (chart.purse 26).quickAccept chart.frame freeChairs 26 (chart.rate 26)=true := by decide +kernel
 have pay27 : (chart.purse 27).quickAccept chart.frame freeChairs 27 (chart.rate 27)=true := by decide +kernel
 have pay28 : (chart.purse 28).quickAccept chart.frame freeChairs 28 (chart.rate 28)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay25
 · exact pay26
 · exact pay27
 · exact pay28

theorem settledOriginalDivisors7 : paidDivisorPage chart freeChairs 7=true := by
 have pay29 : (chart.purse 29).quickAccept chart.frame freeChairs 29 (chart.rate 29)=true := by decide +kernel
 have pay30 : (chart.purse 30).quickAccept chart.frame freeChairs 30 (chart.rate 30)=true := by decide +kernel
 have pay31 : (chart.purse 31).quickAccept chart.frame freeChairs 31 (chart.rate 31)=true := by decide +kernel
 have pay32 : (chart.purse 32).quickAccept chart.frame freeChairs 32 (chart.rate 32)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay29
 · exact pay30
 · exact pay31
 · exact pay32

theorem settledOriginalDivisors8 : paidDivisorPage chart freeChairs 8=true := by
 have pay33 : (chart.purse 33).quickAccept chart.frame freeChairs 33 (chart.rate 33)=true := by decide +kernel
 have pay34 : (chart.purse 34).quickAccept chart.frame freeChairs 34 (chart.rate 34)=true := by decide +kernel
 have pay35 : (chart.purse 35).quickAccept chart.frame freeChairs 35 (chart.rate 35)=true := by decide +kernel
 have pay36 : (chart.purse 36).quickAccept chart.frame freeChairs 36 (chart.rate 36)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay33
 · exact pay34
 · exact pay35
 · exact pay36

theorem settledOriginalDivisors9 : paidDivisorPage chart freeChairs 9=true := by
 have pay37 : (chart.purse 37).quickAccept chart.frame freeChairs 37 (chart.rate 37)=true := by decide +kernel
 have pay38 : (chart.purse 38).quickAccept chart.frame freeChairs 38 (chart.rate 38)=true := by decide +kernel
 have pay39 : (chart.purse 39).quickAccept chart.frame freeChairs 39 (chart.rate 39)=true := by decide +kernel
 have pay40 : (chart.purse 40).quickAccept chart.frame freeChairs 40 (chart.rate 40)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay37
 · exact pay38
 · exact pay39
 · exact pay40

theorem accountedOriginalOwners0 : paidOwnerPage chart freeChairs 0=true ∧ (∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 0 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners1 : paidOwnerPage chart freeChairs 1=true ∧ (∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 1 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners2 : paidOwnerPage chart freeChairs 2=true ∧ (∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 2 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners3 : paidOwnerPage chart freeChairs 3=true ∧ (∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 3 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners4 : paidOwnerPage chart freeChairs 4=true ∧ (∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 4 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners5 : paidOwnerPage chart freeChairs 5=true ∧ (∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 5 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners6 : paidOwnerPage chart freeChairs 6=true ∧ (∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 6 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners7 : paidOwnerPage chart freeChairs 7=true ∧ (∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 7 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners8 : paidOwnerPage chart freeChairs 8=true ∧ (∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 8 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem oneSparsePhysicalKernel : allPayments chart freeChairs ∧ decide chart.exactMenu=true := by
 constructor
 · constructor
   · intro j
     fin_cases j
     · exact accountedOriginalOwners0.1
     · exact accountedOriginalOwners1.1
     · exact accountedOriginalOwners2.1
     · exact accountedOriginalOwners3.1
     · exact accountedOriginalOwners4.1
     · exact accountedOriginalOwners5.1
     · exact accountedOriginalOwners6.1
     · exact accountedOriginalOwners7.1
     · exact accountedOriginalOwners8.1
   · intro j
     fin_cases j
     · exact settledOriginalDivisors0
     · exact settledOriginalDivisors1
     · exact settledOriginalDivisors2
     · exact settledOriginalDivisors3
     · exact settledOriginalDivisors4
     · exact settledOriginalDivisors5
     · exact settledOriginalDivisors6
     · exact settledOriginalDivisors7
     · exact settledOriginalDivisors8
     · exact settledOriginalDivisors9
 · apply decide_eq_true
   have test(j k:Fin 9):chart.contributors (tile j k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile j k)=true):=by
    fin_cases j
    · exact accountedOriginalOwners0.2 k
    · exact accountedOriginalOwners1.2 k
    · exact accountedOriginalOwners2.2 k
    · exact accountedOriginalOwners3.2 k
    · exact accountedOriginalOwners4.2 k
    · exact accountedOriginalOwners5.2 k
    · exact accountedOriginalOwners6.2 k
    · exact accountedOriginalOwners7.2 k
    · exact accountedOriginalOwners8.2 k
   intro i
   let j:Fin 9 := ⟨i.val/9,by omega⟩
   let k:Fin 9 := ⟨i.val%9,Nat.mod_lt _ (by decide)⟩
   have e:tile j k=i:=Fin.ext (by dsimp [tile,j,k]; omega)
   exact e ▸ test j k
theorem genuinePhysicalCeiling(q:Board)(h60:q 59=0)(h72:q 71=8)(h80:q 79=72)(h36:q 35 ∈ ({63,73}:Finset Cell))(h40:q 39 ∈ ({7,17}:Finset Cell))(h48:q 47 ∈ ({9,71,79,80}:Finset Cell))(h20:q 19 ∈ ({10,16,17,26,35,44,53,62,64,70,71,73,74,75,76,77,78,79}:Finset Cell))(h30:q 29 ∈ ({17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}:Finset Cell))(h1:q 0 ∉ ({21,22,23,29,30,31,32,33,38,39,40,41,42,47,48,49,50,51,57,58,59}:Finset Cell)): DelacorteNinePhysical.physical q≤298801:=by
 have he : chart.frame.holds q := by
  intro i hi
  change i ∈ ({59,71,79}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact h60
  · exact h72
  · exact h80
 have cap:=PublicNineGrid.originalBound chart freeChairs 298801 oneSparsePhysicalKernel.1 chairs oneSparsePhysicalKernel.2 (by decide) (by rw [total]; decide) q he (fun i=>by
   by_cases e36:i=35
   · subst i
     have ok:∀s:Cell,s ∈ ({63,73}:Finset Cell) → chart.extra 35 s=true:=by decide +kernel
     exact ok _ h36
   by_cases e40:i=39
   · subst i
     have ok:∀s:Cell,s ∈ ({7,17}:Finset Cell) → chart.extra 39 s=true:=by decide +kernel
     exact ok _ h40
   by_cases e48:i=47
   · subst i
     have ok:∀s:Cell,s ∈ ({9,71,79,80}:Finset Cell) → chart.extra 47 s=true:=by decide +kernel
     exact ok _ h48
   by_cases e20:i=19
   · subst i
     have ok:∀s:Cell,s ∈ ({10,16,17,26,35,44,53,62,64,70,71,73,74,75,76,77,78,79}:Finset Cell) → chart.extra 19 s=true:=by decide +kernel
     exact ok _ h20
   by_cases e30:i=29
   · subst i
     have ok:∀s:Cell,s ∈ ({17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}:Finset Cell) → chart.extra 29 s=true:=by decide +kernel
     exact ok _ h30
   by_cases e1:i=0
   · subst i
     have ok:∀s:Cell,s ∉ ({21,22,23,29,30,31,32,33,38,39,40,41,42,47,48,49,50,51,57,58,59}:Finset Cell) → chart.extra 0 s=true:=by decide +kernel
     exact ok _ h1
   have rest:∀u v:Cell,u≠35 → u≠39 → u≠47 → u≠19 → u≠29 → u≠0 → chart.extra u v=true:=by decide +kernel
   exact rest i (q i) e36 e40 e48 e20 e30 e1)
 have same:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarNineGridAllNeutralLabelsInTheActualCentralTwentyOne

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSeventyAtNineHasOnlyTwelveRealDonorTriples
open Finset PublicNineGrid
def neutralOriginalLabels:Finset Cell:=({0,40,42,46,52,58,60,66,70,72,78}:Finset Cell)
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSeventyAtNineHasOnlyTwelveRealDonorTriples

end
section
namespace OriginalNeutralPermutations
open Finset ElevenPhysicalPinsNearBoard.DelacorteNinePhysical
open ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSeventyAtNineHasOnlyTwelveRealDonorTriples
theorem neutralCoprimeToEveryOtherPrintedLabel : ∀ i:Cell, i∈neutralOriginalLabels → ∀ j:Cell, i≠j → Nat.gcd (i.val+1) (j.val+1)=1:=by decide +kernel
theorem staysInside(e:Equiv.Perm Cell)(fixed:∀i,i∉neutralOriginalLabels → e i=i)(i:Cell)(hi:i∈neutralOriginalLabels): e i∈neutralOriginalLabels :=by
 by_contra outside
 have h:e (e i)=e i:=fixed (e i) outside
 exact outside (by rwa [e.injective h])
theorem sameEdge(e:Equiv.Perm Cell)(fixed:∀i,i∉neutralOriginalLabels → e i=i)(i j:Cell)(ne:i≠j):
 Nat.gcd ((e i).val+1) ((e j).val+1)=Nat.gcd (i.val+1) (j.val+1):=by
 have ne':e i≠e j:=fun h=>ne (e.injective h)
 by_cases hi:i∈neutralOriginalLabels
 · rw [neutralCoprimeToEveryOtherPrintedLabel _ (staysInside e fixed i hi) _ ne',neutralCoprimeToEveryOtherPrintedLabel _ hi _ ne]
 by_cases hj:j∈neutralOriginalLabels
 · rw [Nat.gcd_comm ((e i).val+1),Nat.gcd_comm (i.val+1),neutralCoprimeToEveryOtherPrintedLabel _ (staysInside e fixed j hj) _ ne'.symm,neutralCoprimeToEveryOtherPrintedLabel _ hj _ ne.symm]
 rw [fixed i hi,fixed j hj]
theorem unchangedOriginalScore(q:Board)(e:Equiv.Perm Cell)(fixed:∀i,i∉neutralOriginalLabels → e i=i):
 physical (e.symm.trans q)=physical q:=by
 unfold physical OMA.S_oeis_a261177.val
 apply congrArg (fun n:ℕ=>n/2)
 apply Finset.sum_congr rfl
 intro u _
 apply Finset.sum_congr rfl
 intro v _
 by_cases uv:u=v
 · subst v; simp
 · have ne:(grid q).symm u≠(grid q).symm v:=fun h=>uv ((grid q).symm.injective h)
   have H:=sameEdge e fixed _ _ ne
   exact congrArg (fun x:ℕ=>x*_) H
end OriginalNeutralPermutations

end
section
namespace GenuineSixteenOriginalRooms.NeutralConfinement
open Finset ElevenPhysicalPinsNearBoard.DelacorteNinePhysical
open ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal
open FarSeventyAtNineHasOnlyTwelveRealDonorTriples (neutralOriginalLabels)
def twenty : Finset Cell:={10,16,17,26,35,44,53,62,64,70,71,73,74,75,76,77,78,79}
def thirty : Finset Cell:={17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}
def central : Finset Cell:={21,22,23,29,30,31,32,33,38,39,40,41,42,47,48,49,50,51,57,58,59}
def eight : Finset Cell:={19,29,35,39,47,59,71,79}
theorem eightNonneutral : Disjoint eight neutralOriginalLabels:=by decide +kernel
theorem physicalConclusion(q:Board)(a:q 59=0)(b:q 71=8)(c:q 79=72)
 (x:q 35∈({63,73}:Finset Cell))(y:q 39∈({7,17}:Finset Cell))(z:q 47∈({9,71,79,80}:Finset Cell))
 (high:298864 < physical q):q 19∈twenty ∧ q 29∈thirty ∧ ∀i∈neutralOriginalLabels,q i∈central:=by
 have u:q 19∈twenty:=by
  by_contra ng
  have cap:=OriginalFarSixteenPhysicalModesRequirePrintedTwentyOnItsMenu.genuinePhysicalCeiling q a b c x y z ng
  omega
 have v:q 29∈thirty:=by
  by_contra ng
  have cap:=OriginalSixteenFarModesRequireThirtyOnTheOppositeOuterRim.genuinePhysicalCeiling q a b c x y z ng
  omega
 refine ⟨u,v,?_⟩
 intro i hi
 let perm:=Equiv.swap (0:Cell) i
 have fixed(j:Cell)(out:j∉neutralOriginalLabels):perm j=j:=by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro eq; apply out; rw [eq]; decide +kernel
  · intro eq; exact out (eq.symm ▸ hi)
 let r:=perm.trans q
 have same:physical r=physical q:=by
  simpa only [perm,Equiv.symm_swap,r] using OriginalNeutralPermutations.unchangedOriginalScore q perm fixed
 have pin(j:Cell)(hj:j∈eight):r j=q j:=by
  change q (perm j)=q j
  rw [fixed j (Finset.disjoint_left.mp eightNonneutral hj)]
 have neutral:r 0=q i:=by simp [r,perm]
 by_contra ng
 have missing:r 0∉central:=neutral.symm ▸ ng
 have low:=FarNineGridAllNeutralLabelsInTheActualCentralTwentyOne.genuinePhysicalCeiling r
  ((pin 59 (by decide)).trans a) ((pin 71 (by decide)).trans b) ((pin 79 (by decide)).trans c)
  ((pin 35 (by decide)).symm ▸ x) ((pin 39 (by decide)).symm ▸ y) ((pin 47 (by decide)).symm ▸ z)
  ((pin 19 (by decide)).symm ▸ u) ((pin 29 (by decide)).symm ▸ v) missing
 rw [same] at low
 omega
theorem literalPhysicalConclusion :
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) →
 q 35∈({(7,0),(8,1)}:Finset (Fin 9 × Fin 9)) →
 let w:=q.trans finProdFinEquiv
 (w 39∈({7,17}:Finset Cell) ∧ w 47∈({9,71,79,80}:Finset Cell)) →
 298864 < OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) →
 w 19∈twenty ∧ w 29∈thirty ∧ ∀i∈neutralOriginalLabels,w i∈central:=by
 intro q a b c d
 change ((q.trans finProdFinEquiv) 39∈({7,17}:Finset Cell) ∧ (q.trans finProdFinEquiv) 47∈({9,71,79,80}:Finset Cell)) → _
 intro yz high
 let w:=q.trans finProdFinEquiv
 have ra:w 59=0:=by change finProdFinEquiv (q 59)=0;rw [a];decide
 have rb:w 71=8:=by change finProdFinEquiv (q 71)=8;rw [b];decide
 have rc:w 79=72:=by change finProdFinEquiv (q 79)=72;rw [c];decide
 have rd:w 35∈({63,73}:Finset Cell):=by
  simp only [Finset.mem_insert,Finset.mem_singleton] at d
  change finProdFinEquiv (q 35)∈({63,73}:Finset Cell)
  rcases d with d|d <;> rw [d] <;> decide
 have real:physical w=OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1):=unflatten q
 exact physicalConclusion w ra rb rc rd yz.1 yz.2 (real.symm ▸ high)
end GenuineSixteenOriginalRooms.NeutralConfinement

end
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1.H2 := GenuineSixteenOriginalRooms.NeutralConfinement.literalPhysicalConclusion
