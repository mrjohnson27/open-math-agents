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
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.ThreeInterchangeableNeutralOwnersOnTheEightOuterSpokes
open Finset PublicNineGrid
def frame : Frame := ⟨{59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 2413129272746388704198398
def dn2 : Donors := ⟨#[1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,61,63,65,67,69,73,75,77],#[59,71,79],#[37,0,37,1,37,2,37,3,37,4,37,5,37,6,37,7,37,8,37,9,37,10,37,11,37,12,37,13,37,14,37,15,37,16,37,17,37,18,37,19,37,20,37,21,37,22,37,23,37,24,37,25,37,26,37,27,37,28,37,37,37,29,37,30,37,31,37,32,37,33,37,37,37,34,37,35,37,36,37,37,37]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-304),0,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-304),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,11,14,17,20,23,26,29,32,35,38,41,44,47,50,53,56,62,65,68,74,77,80],#[59,71],#[25,25,0,25,25,1,25,25,2,25,25,3,25,25,4,25,25,5,25,25,6,25,25,7,25,25,8,25,25,9,25,25,10,25,25,11,25,25,12,25,25,13,25,25,14,25,25,15,25,25,16,25,25,17,25,25,18,25,25,25,25,25,19,25,25,20,25,25,21,25,25,25,25,25,22,25,25,23,25,25,24]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)]],(-216),(-192),2^60⟩ ⟨dn3,true,#[#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)],#[96,72,48,24,0,(-24),(-48),(-72),(-96)]],(-200),0,2^60⟩
def dn4 : Donors := ⟨#[3,7,11,15,19,23,27,31,35,39,43,47,51,55,63,67,75],#[59,71,79],#[17,17,17,0,17,17,17,1,17,17,17,2,17,17,17,3,17,17,17,4,17,17,17,5,17,17,17,6,17,17,17,7,17,17,17,8,17,17,17,9,17,17,17,10,17,17,17,11,17,17,17,12,17,17,17,13,17,17,17,17,17,17,17,14,17,17,17,15,17,17,17,17,17,17,17,16,17,17,17,17,17]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108],#[(-3108),(-2331),(-1554),(-777),0,777,1554,2331,3108]],(-144),3108,2^60⟩ ⟨dn4,true,#[#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776]],(-144),2776,2^60⟩
def dn5 : Donors := ⟨#[4,9,14,19,24,29,34,39,44,49,54,64,69,74],#[59,79],#[14,14,14,14,0,14,14,14,14,1,14,14,14,14,2,14,14,14,14,3,14,14,14,14,4,14,14,14,14,5,14,14,14,14,6,14,14,14,14,7,14,14,14,14,8,14,14,14,14,9,14,14,14,14,10,14,14,14,14,14,14,14,14,14,11,14,14,14,14,12,14,14,14,14,13,14,14,14,14,14,14]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096]],(-112),0,2^60⟩ ⟨dn5,true,#[#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096]],(-128),2192,2^60⟩
def dn6 : Donors := ⟨#[5,11,17,23,29,35,41,47,53,65,77],#[59,71],#[11,11,11,11,11,0,11,11,11,11,11,1,11,11,11,11,11,2,11,11,11,11,11,3,11,11,11,11,11,4,11,11,11,11,11,5,11,11,11,11,11,6,11,11,11,11,11,7,11,11,11,11,11,8,11,11,11,11,11,11,11,11,11,11,11,9,11,11,11,11,11,11,11,11,11,11,11,10,11,11,11]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[(-2584),(-1938),(-1292),(-646),0,646,1292,1938,2584],#[(-2584),(-1938),(-1292),(-646),0,646,1292,1938,2584],#[(-2584),(-1938),(-1292),(-646),0,646,1292,1938,2584],#[(-2584),(-1938),(-1292),(-646),0,646,1292,1938,2584],#[(-2584),(-1938),(-1292),(-646),0,646,1292,1938,2584],#[(-2584),(-1938),(-1292),(-646),0,646,1292,1938,2584],#[(-2584),(-1938),(-1292),(-646),0,646,1292,1938,2584],#[(-2584),(-1938),(-1292),(-646),0,646,1292,1938,2584],#[(-2584),(-1938),(-1292),(-646),0,646,1292,1938,2584],#[(-2584),(-1938),(-1292),(-646),0,646,1292,1938,2584],#[(-2584),(-1938),(-1292),(-646),0,646,1292,1938,2584]],(-104),5168,2^60⟩ ⟨dn6,true,#[#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632]],(-88),0,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096]],(-88),0,2^60⟩ ⟨dn7,true,#[#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096],#[(-1096),(-822),(-548),(-274),0,274,548,822,1096]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,39,47,55,63],#[71,79],#[8,8,8,8,8,8,8,0,8,8,8,8,8,8,8,1,8,8,8,8,8,8,8,2,8,8,8,8,8,8,8,3,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-64),0,2^60⟩ ⟨dn8,true,#[#[240,180,120,60,0,(-60),(-120),(-180),(-240)],#[240,180,120,60,0,(-60),(-120),(-180),(-240)],#[240,180,120,60,0,(-60),(-120),(-180),(-240)],#[240,180,120,60,0,(-60),(-120),(-180),(-240)],#[240,180,120,60,0,(-60),(-120),(-180),(-240)],#[240,180,120,60,0,(-60),(-120),(-180),(-240)],#[240,180,120,60,0,(-60),(-120),(-180),(-240)],#[240,180,120,60,0,(-60),(-120),(-180),(-240)]],(-64),0,2^60⟩
def dn9 : Donors := ⟨#[8,17,26,35,44,53,62,80],#[71],#[8,8,8,8,8,8,8,8,0,8,8,8,8,8,8,8,8,1,8,8,8,8,8,8,8,8,2,8,8,8,8,8,8,8,8,3,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,7]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-3608),(-2706),(-1804),(-902),0,902,1804,2706,3608],#[(-3608),(-2706),(-1804),(-902),0,902,1804,2706,3608],#[(-3608),(-2706),(-1804),(-902),0,902,1804,2706,3608],#[(-3608),(-2706),(-1804),(-902),0,902,1804,2706,3608],#[(-3608),(-2706),(-1804),(-902),0,902,1804,2706,3608],#[(-3608),(-2706),(-1804),(-902),0,902,1804,2706,3608],#[(-3608),(-2706),(-1804),(-902),0,902,1804,2706,3608],#[(-3608),(-2706),(-1804),(-902),0,902,1804,2706,3608]],(-72),3608,2^60⟩ ⟨dn9,true,#[#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632],#[(-2632),(-1974),(-1316),(-658),0,658,1316,1974,2632]],(-56),(-2632),2^60⟩
def dn10 : Donors := ⟨#[9,19,29,39,49,69],#[59,79],#[6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[(-2316),(-1737),(-1158),(-579),0,579,1158,1737,2316],#[(-2316),(-1737),(-1158),(-579),0,579,1158,1737,2316],#[(-2316),(-1737),(-1158),(-579),0,579,1158,1737,2316],#[(-2316),(-1737),(-1158),(-579),0,579,1158,1737,2316],#[(-2316),(-1737),(-1158),(-579),0,579,1158,1737,2316],#[(-2316),(-1737),(-1158),(-579),0,579,1158,1737,2316]],(-48),0,2^60⟩ ⟨dn10,true,#[#[(-2408),(-1806),(-1204),(-602),0,602,1204,1806,2408],#[(-2408),(-1806),(-1204),(-602),0,602,1204,1806,2408],#[(-2408),(-1806),(-1204),(-602),0,602,1204,1806,2408],#[(-2408),(-1806),(-1204),(-602),0,602,1204,1806,2408],#[(-2408),(-1806),(-1204),(-602),0,602,1204,1806,2408],#[(-2408),(-1806),(-1204),(-602),0,602,1204,1806,2408]],(-64),4816,2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[(-2684),(-2013),(-1342),(-671),0,671,1342,2013,2684],#[(-2684),(-2013),(-1342),(-671),0,671,1342,2013,2684],#[(-2684),(-2013),(-1342),(-671),0,671,1342,2013,2684],#[(-2684),(-2013),(-1342),(-671),0,671,1342,2013,2684],#[(-2684),(-2013),(-1342),(-671),0,671,1342,2013,2684],#[(-2684),(-2013),(-1342),(-671),0,671,1342,2013,2684],#[(-2684),(-2013),(-1342),(-671),0,671,1342,2013,2684]],(-56),0,2^60⟩ ⟨dn11,true,#[#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776]],(-56),0,2^60⟩
def dn12 : Donors := ⟨#[11,23,35,47],#[59,71],#[4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,(-3119),30535,(-12288),6583,(-4605),48183,5034,938],#[0,(-3759),1446,130908,207123,138591,9130,5034,938],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,5034,938],#[0,(-4096),1024000000,1024000000,1024000000,1024000000,1024000000,5034,938]],(-48),2813,2^60⟩ ⟨dn12,true,#[#[0,199462,211254,178380,195215,184320,216950,200704,197073],#[0,120303,182011,314329,388568,320389,196608,201370,197073],#[0,(-3631),1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,215252,197073]],(-32),394146,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[(-2684),(-2013),(-1342),(-671),0,671,1342,2013,2684],#[(-2684),(-2013),(-1342),(-671),0,671,1342,2013,2684],#[(-2684),(-2013),(-1342),(-671),0,671,1342,2013,2684],#[(-2684),(-2013),(-1342),(-671),0,671,1342,2013,2684],#[(-2684),(-2013),(-1342),(-671),0,671,1342,2013,2684],#[(-2684),(-2013),(-1342),(-671),0,671,1342,2013,2684]],(-48),0,2^60⟩ ⟨dn13,true,#[#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776],#[(-2776),(-2082),(-1388),(-694),0,694,1388,2082,2776]],(-48),0,2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,6144,7430,14580,14860,15586,10113,10168,65627],#[0,6144,7430,26395,74287,15294,11724,11780,6977],#[0,907,7051,8337,219201,151172,11724,11780,6598],#[0,18380,7430,13574,14860,118332,11724,11780,6977],#[0,6144,7430,13574,535770,11669,190124,6543,6977]],(-40),28435,2^60⟩ ⟨dn14,true,#[#[0,800,2109,9948,3737,10668,4885,4963,61722],#[0,14755,1869,15234,81558,4806,4885,4963,6032],#[0,79,2109,3178,3737,149783,4885,4963,6272],#[0,11194,1628,3659,4727,4806,4885,5953,6513],#[0,79,178462,3178,3737,399336,177367,4963,6272]],(-40),14811,2^60⟩
def dn15 : Donors := ⟨#[14,29,44,74],#[59],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,21094,15536,23516,16913,33499,18316,25264,17072],#[0,398032,448825,586150,621330,462609,204025,10124,18316],#[0,30454,9645,53085,100876,61263,18316,40089,18475],#[0,8192,8672,16864,25056,58312,18316,25264,18475]],(-40),53704,2^60⟩ ⟨dn15,true,#[#[0,15142,9608,16087,7375,24182,12480,19451,14751],#[0,386118,441030,572638,605674,447140,183852,1547,9739],#[0,11824,17,38019,83945,44798,7392,15584,9739],#[0,18626,2347,10539,7375,44422,9722,17914,9739]],(-40),26853,2^60⟩
def dn16 : Donors := ⟨#[15,31,47,63],#[79],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,(-15398),(-37904),(-68303),(-73385),(-59375),(-37233),(-14392),5359],#[0,(-14248),(-43727),(-68303),(-83701),(-112030),(-136606),(-177566),(-212281)],#[0,(-30821),1024000000,1024000000,1024000000,1024000000,1024000000,(-177566),(-218526)],#[0,(-7974),(-43727),(-68303),(-76888),(-112030),(-136606),(-177566),(-212281)]],(-24),(-322364),2^60⟩ ⟨dn16,true,#[#[0,140306,117966,87399,80352,94727,119303,142311,166887],#[0,24576,51363,72160,96736,119744,144320,158695,166887],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,158695,166887],#[0,24576,47584,72160,96736,119744,144320,158695,166887]],(-40),414126,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,50362,2035,2881,3638,4222,3902,52228,588814],#[0,(-320),525,1282,2560,1546,7200,3581,42641],#[0,(-320),2035,1715,13186,3318,5183,3581,163746],#[0,757,1603,1282,27677,8920,43645,4659,5504]],(-32),8765,2^60⟩ ⟨dn17,true,#[#[0,50549,1913,2781,3825,4099,3802,52415,596218],#[0,3181,717,5023,1890,1738,6892,3651,27191],#[0,(-297),37410,1761,2630,3674,40282,3651,160406],#[0,1044,2058,1761,3971,3820,20204,4992,5861]],(-32),9214,2^60⟩
def dn18 : Donors := ⟨#[17,35,53],#[71],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,6144,6306,6366,39448,13799,13488,13545,15496],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,9352,15496],#[0,6144,8095,8151,217434,21418,15274,15334,15496]],(-32),30991,2^60⟩ ⟨dn18,true,#[#[0,4112,(-3345),(-8735),22472,(-2724),2495,5569,6668],#[0,3074,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000],#[0,1099,6318,140581,208652,146593,10012,3868,6668]],(-16),6667,2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,17119,(-3727),1221,(-2124),2563,(-676),18985,498227],#[0,4687,8106,9579,3938,12581,5540,4010,6988],#[0,(-2197),20517,(-749),18914,854,24393,2301,94496],#[0,(-1530),1448,960,6117,2408,17471,4010,771]],(-32),2584,2^60⟩ ⟨dn19,true,#[#[0,22030,1173,5845,2787,7164,3948,23896,510355],#[0,(-2270),1173,(-334),2477,11341,3948,2441,5120],#[0,(-1507),21231,(-36),19054,1280,25199,2441,101852],#[0,(-1507),1936,(-36),3097,1269,4711,2441,5884]],(-32),6054,2^60⟩
def dn20 : Donors := ⟨#[19,39],#[59,79],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank20 : Tariff := .axes ⟨dn20,false,#[#[0,404288,376492,407166,450383,414387,393216,411053,408191],#[0,6783,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000]],(-16),408191,2^60⟩ ⟨dn20,true,#[#[0,516311,492803,517854,559022,523308,497528,516096,524288],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,516096,524288]],(-32),1048576,2^60⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,51743,89997,131731,123080,141714,92777,55913,10219],#[0,36864,87903,253193,131336,119048,102890,36489,18475],#[0,71414,82184,119480,165223,127658,92777,81049,18475]],(-24),141554,2^60⟩ ⟨dn21,true,#[#[0,40704,78981,131154,120395,139249,81853,45012,14751],#[0,30539,88119,247933,334260,108107,92720,37914,13432],#[0,41229,74478,106336,150214,113115,81853,44989,11661]],(-24),132055,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,10240,40960,60001,70241,60214,42056,11884,33342],#[0,39658,105671,50764,65491,58350,113160,47519,(-7)],#[0,19041,49761,249956,70241,60001,85119,17938,9231]],(-24),70234,2^60⟩ ⟨dn22,true,#[#[0,10240,40960,60667,63065,60547,42056,11884,33290],#[0,32926,95675,51009,63688,56829,95965,30407,5648],#[0,11865,42585,235051,319467,56829,46589,16417,7464]],(-24),68713,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,39689,1603,1517,4609,2858,3469,41556,563806],#[0,(-1318),12241,1736,896,3290,15292,2151,237681],#[0,(-1751),1341,1255,14775,2858,4489,2151,137353]],(-24),5008,2^60⟩ ⟨dn23,true,#[#[0,40022,1913,1850,4942,3168,3802,41889,571356],#[0,(-1628),1318,1450,919,3314,4094,2174,244921],#[0,(-1774),40263,1255,14798,3168,43136,2174,144593]],(-24),5342,2^60⟩
def dn24 : Donors := ⟨#[23,47],#[71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank24 : Tariff := .axes ⟨dn24,false,#[#[0,57344,98304,122880,131072,122880,98304,59479,18519],#[0,57344,1024000000,1024000000,1024000000,1024000000,1024000000,57344,18519]],(-24),149591,2^60⟩ ⟨dn24,true,#[#[0,(-73728),(-95072),(-79156),(-70964),(-79156),(-103732),(-144692),(-190463)],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,(-128308),(-202036)]],(-8),(-70964),2^60⟩
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,15552,38136,23823,41140,24829,40090,17664,128208],#[0,14846,28277,23117,54822,31892,38144,26274,4748],#[0,23082,5107,59690,106335,28224,7744,21059,7219]],(-24),45887,2^60⟩ ⟨dn25,true,#[#[0,2977,38979,11270,24299,12586,40658,5135,118584],#[0,13028,18115,23112,52686,29954,25615,16976,9737],#[0,8556,1316,50216,106107,24428,3948,16976,5264]],(-24),29562,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,12288,49152,92769,78242,92982,50248,13932,9231],#[0,57048,87048,56717,79636,64303,94537,64909,(-7)],#[0,16802,169356,65954,78242,65954,174794,15699,9231]],(-24),78235,2^60⟩ ⟨dn26,true,#[#[0,12533,49397,92481,73085,93560,50493,14178,11198],#[0,13296,77052,56962,77833,62781,82507,14178,5648],#[0,9626,46490,370028,71311,62781,158855,14178,7709]],(-24),76959,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,38536,87904,97877,94741,106602,88170,38936,4551],#[0,(-3135),49754,215646,94741,209812,59723,(-7310),4551],#[0,38536,87904,97877,94741,106602,88170,38936,4551]],(-24),99292,2^60⟩ ⟨dn27,true,#[#[0,33763,83398,98675,93676,106002,84735,35769,11679],#[0,(-4999),49009,75244,93676,75244,51154,2188,11679],#[0,33763,83398,98675,93676,106002,84735,35769,11679]],(-24),105355,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-4587),(-21267),(-33555),(-45843),(-14075),(-6521),17,12305],#[0,12288,18826,142240,217517,45861,33573,28457,12305]],(-16),12305,2^60⟩ ⟨dn28,true,#[#[0,(-12288),(-15691),(-27979),(-60724),(-10892),(-11572),904,13192],#[0,12476,24764,146751,220281,152383,28883,29977,13192]],(-16),13192,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,89287,0,(-38706),(-45854),(-37388),1866,91153,685083],#[0,86016,125270,171553,162408,173108,128321,87882,395092]],(-16),116554,2^60⟩ ⟨dn29,true,#[#[0,89287,0,(-38706),(-45854),(-37388),1866,91153,692300],#[0,86016,125270,171577,162408,173441,128046,87882,402309]],(-16),116554,2^60⟩
def bank30 : Tariff := .one ⟨#[59],(-8),(-8)⟩ 29
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,68807,0,(-31007),(-34059),(-29689),1866,70673,635931],#[0,68807,100362,140501,135452,142055,103412,70673,349211]],(-16),101393,2^60⟩ ⟨dn31,true,#[#[0,68807,0,(-31007),(-34059),(-29689),1866,70673,643148],#[0,68807,110109,140524,135452,142388,112884,70673,356428]],(-16),101393,2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,26053,78426,85630,128713,138285,181477,201256,217640],#[0,19779,72152,79355,115626,132010,175203,201256,217640]],(-16),217640,2^60⟩ ⟨dn32,true,#[#[0,(-10109),(-26493),(-54338),(-53193),(-94595),(-110979),(-138823),(-155207)],#[0,(-16384),(-28989),(-60613),(-59468),(-100869),(-117253),(-145098),(-155207)]],(-16),(-155208),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20480),(-29484),(-78034),(-78890),(-68845),(-28291),(-7811),12669],#[0,20480,90953,81514,358031,279365,70223,33149,12669]],(-16),12669,2^60⟩ ⟨dn33,true,#[#[0,(-20235),(-36718),(-84304),(-87291),(-77048),(-35525),(-15045),11393],#[0,20480,89911,82483,92726,266646,91604,25670,5435]],(-16),5435,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-42356),(-35689),(-19305),(-34398),(-45251),(-16530),(-146)],#[0,28722,83581,34253,19159,35543,42210,25826,(-146)]],(-16),(-146),2^60⟩ ⟨dn34,true,#[#[0,(-16384),(-39023),(-33900),(-35818),(-28751),(-41326),(-11046),5338],#[0,30280,85077,34089,41155,39237,68029,27977,5338]],(-16),5337,2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-11909),(-72060),(-58482),(-62674),(-821),(-11317),13259],#[0,25675,230272,476489,71741,486621,60743,37835,13259]],(-16),13259,2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-22025),(-78064),(-66594),(-70565),(-13211),(-18658),12364],#[0,24576,51908,473847,588603,83982,59406,30494,5918]],(-16),5918,2^60⟩
def bank36 : Tariff := .one ⟨#[71],(-8),8⟩ 35
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,0,4948,(-14404),6289,3051,38730,517972],#[0,36864,72544,82760,89999,84314,75594,38730,231252]],(-16),75594,2^60⟩ ⟨dn37,true,#[#[0,36864,0,4673,(-14404),5991,2775,38730,525189],#[0,36864,72819,82783,89999,84647,75594,38730,238469]],(-16),75594,2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-18432),(-36864),(-19567),(-30519),(-12087),(-30519),(-12087),4587],#[0,16674,46099,16674,35106,24154,41451,23019,4587]],(-16),4587,2^60⟩ ⟨dn38,true,#[#[0,(-12758),(-31190),(-9589),(-31102),(-12670),(-30094),(-11662),11629],#[0,18432,36864,19440,37872,25342,42320,19528,6770]],(-16),6770,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-3693),(-76231),(-66847),(-67042),7001,(-11907),12669],#[0,24576,55135,398445,499343,406341,64324,37245,12669]],(-16),12669,2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-13856),(-82501),(-75248),(-75245),(-5528),(-19386),11393],#[0,24576,169783,80435,490195,393622,63115,29766,5190]],(-16),5190,2^60⟩
def bank40 : Tariff := .one ⟨#[79],8,(-8)⟩ 39
def chart : Sheet := ⟨frame,256,#[(-667903),(-409581),(-380860),(-229435),(-340497),140729,(-330257),140574,17997,312185,(-309334),1241102,(-294816),323381,638815,734956,(-334088),1312794,(-294642),2406304,712214,417546,(-325212),2430586,209915,534527,780643,1345818,(-418571),2979965,(-390391),1222434,639636,261488,889906,3340805,(-292087),432479,815519,3692624,(-667903),2520119,(-667903),1043289,1605133,0,(-491501),3423428,(-330257),1296808,124287,1188505,(-491501),2481936,285104,2205352,202533,155061,(-491501),14712832,(-491501),147759,1638634,1216160,311728,2723801,(-491501),961874,142830,3229303,(-491501),14123008,(-491501),180956,1736584,1154324,311728,3135258,(-491501),13139968,780643],#[0,6028994,4389103,3544032,3290834,3552626,4400109,6046700,0,6036135,3831543,2572208,1915012,1724596,1916876,2576079,3840751,6064816,4399219,2572185,1545464,1082623,933869,1082623,1548239,2577992,4416220,3543968,1914989,1082623,657389,574445,657389,1083171,1918791,3560717,3292878,1724596,933869,574445,491501,574445,935735,1726463,3309627,3554449,1916543,1082623,657389,574445,657389,1084513,1920346,3571199,4412498,2575962,1548515,1083171,935735,1084490,1551291,2581772,4439464,6055456,3848089,2577876,1919364,1726463,1920633,2581749,3857299,6078977,0,6061232,4416793,3555607,3302410,3564203,4427800,6078942,8641487],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[2,3,4,6,12],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[2,3,5,6,10,15,30],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[2,3,4,6,9,12,18,36],#[37],#[2,19,38],#[3,13,39],#[2,4,5,8,10,20,40],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[2,3,4,6,8,12,16,24],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[722968486818611200,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,1203045928965960122958848,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2410772710215798176743424,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,9453956337776145203200,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,131200,722968486818611200,2417851639229258349412351,722968486818611200,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,1013177716542799872,1815749912663378584666624,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,1013177716542799872,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,1013177716542799872,2417851639229258349412351,1013177716542799872,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,1013177716542799872,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,1013177716542799872,2417851639229258349412351,1013177716542799872,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,1013177716542799872,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.ThreeInterchangeableNeutralOwnersOnTheEightOuterSpokes

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.ThreeInterchangeableNeutralOwnersOnTheEightOuterSpokes
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=305994273 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.ThreeInterchangeableNeutralOwnersOnTheEightOuterSpokes

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.ThreeInterchangeableNeutralOwnersOnTheEightOuterSpokes
open Finset PublicNineGrid
theorem settledOriginalDivisors0 : paidDivisorPage chart freeChairs 0=true := by
 have pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
 have pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 152 152 (by decide +kernel)
 have pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ (-20160) (-20160) 108 100 (by decide +kernel)
 have pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 652680 582960 72 72 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

theorem settledOriginalDivisors1 : paidDivisorPage chart freeChairs 1=true := by
 have pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 230160 230160 56 64 (by decide +kernel)
 have pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ 542640 552720 52 44 (by decide +kernel)
 have pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 230160 230160 44 44 (by decide +kernel)
 have pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := acceptsTheOriginalBank _ _ _ _ _ 0 (-50400) 32 32 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

theorem settledOriginalDivisors2 : paidDivisorPage chart freeChairs 2=true := by
 have pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 757680 552720 36 28 (by decide +kernel)
 have pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := acceptsTheOriginalBank _ _ _ _ _ 486360 505680 24 32 (by decide +kernel)
 have pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := acceptsTheOriginalBank _ _ _ _ _ 563640 582960 28 28 (by decide +kernel)
 have pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay9
 · exact pay10
 · exact pay11
 · exact pay12

theorem settledOriginalDivisors3 : paidDivisorPage chart freeChairs 3=true := by
 have pay13 : (chart.purse 13).quickAccept chart.frame freeChairs 13 (chart.rate 13)=true := acceptsTheOriginalBank _ _ _ _ _ 563640 582960 24 24 (by decide +kernel)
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
theorem genuinePhysicalCeiling(q:Board)(h60:q 59=0)(h72:q 71=8)(h80:q 79=72)(h36:q 35 ∈ ({63,73}:Finset Cell))(h40:q 39 ∈ ({7,17}:Finset Cell))(h48:q 47 ∈ ({9,71,79,80}:Finset Cell))(h20:q 19 ∈ ({10,16,17,26,35,44,53,62,64,70,71,73,74,75,76,77,78,79}:Finset Cell))(h30:q 29 ∈ ({17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}:Finset Cell))(central:∀i∈({0,40,42,46,52,58,60,66,70,72,78}:Finset Cell),q i∈({21,22,23,29,30,31,32,33,38,39,40,41,42,47,48,49,50,51,57,58,59}:Finset Cell))(outside:∀i∈({0,40,42}:Finset Cell),q i∉({22,30,31,32,38,39,40,41,42,48,49,50,58}:Finset Cell)): DelacorteNinePhysical.physical q≤298822:=by
 have he : chart.frame.holds q := by
  intro i hi
  change i ∈ ({59,71,79}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact h60
  · exact h72
  · exact h80
 have cap:=PublicNineGrid.originalBound chart freeChairs 298822 oneSparsePhysicalKernel.1 chairs oneSparsePhysicalKernel.2 (by decide) (by rw [total]; decide) q he (fun i=>by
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
   by_cases nv:i∈({0,40,42,46,52,58,60,66,70,72,78}:Finset Cell)
   · by_cases kv:i∈({0,40,42}:Finset Cell)
     · have yes:∀j s:Cell,j∈({0,40,42}:Finset Cell) → s∈({21,22,23,29,30,31,32,33,38,39,40,41,42,47,48,49,50,51,57,58,59}:Finset Cell) → s∉({22,30,31,32,38,39,40,41,42,48,49,50,58}:Finset Cell) → chart.extra j s=true:=by decide +kernel
       exact yes _ _ kv (central i nv) (outside i kv)
     · have keep:∀j s:Cell,j∈({0,40,42,46,52,58,60,66,70,72,78}:Finset Cell) → j∉({0,40,42}:Finset Cell) → s∈({21,22,23,29,30,31,32,33,38,39,40,41,42,47,48,49,50,51,57,58,59}:Finset Cell) → chart.extra j s=true:=by decide +kernel
       exact keep _ _ nv kv (central i nv)
   have rest:∀u v:Cell,u≠35 → u≠39 → u≠47 → u≠19 → u≠29 → u∉({0,40,42,46,52,58,60,66,70,72,78}:Finset Cell) → chart.extra u v=true:=by decide +kernel
   exact rest i (q i) e36 e40 e48 e20 e30 nv)
 have same:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.ThreeInterchangeableNeutralOwnersOnTheEightOuterSpokes

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FourGenuineNeutralOwnersOutsideNineWhenThirtySixIsAtSixtyThree
open Finset PublicNineGrid
def frame : Frame := ⟨{35,59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 2413120049374351849422590
def dn2 : Donors := ⟨#[1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,37,39,41,43,45,47,49,51,53,55,57,61,63,65,67,69,73,75,77],#[35,59,71,79],#[36,0,36,1,36,2,36,3,36,4,36,5,36,6,36,7,36,8,36,9,36,10,36,11,36,12,36,13,36,14,36,15,36,16,36,36,36,17,36,18,36,19,36,20,36,21,36,22,36,23,36,24,36,25,36,26,36,27,36,36,36,28,36,29,36,30,36,31,36,32,36,36,36,33,36,34,36,35,36,36,36]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236],#[(-236),(-177),(-118),(-59),0,59,118,177,236]],(-290),59,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-304),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,11,14,17,20,23,26,29,32,38,41,44,47,50,53,56,62,65,68,74,77,80],#[35,59,71],#[24,24,0,24,24,1,24,24,2,24,24,3,24,24,4,24,24,5,24,24,6,24,24,7,24,24,8,24,24,9,24,24,10,24,24,24,24,24,11,24,24,12,24,24,13,24,24,14,24,24,15,24,24,16,24,24,17,24,24,24,24,24,18,24,24,19,24,24,20,24,24,24,24,24,21,24,24,22,24,24,23]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)],#[468,351,234,117,0,(-117),(-234),(-351),(-468)]],(-202),(-585),2^60⟩ ⟨dn3,true,#[#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)],#[236,177,118,59,0,(-59),(-118),(-177),(-236)]],(-200),(-236),2^60⟩
def dn4 : Donors := ⟨#[3,7,11,15,19,23,27,31,39,43,47,51,55,63,67,75],#[35,59,71,79],#[16,16,16,0,16,16,16,1,16,16,16,2,16,16,16,3,16,16,16,4,16,16,16,5,16,16,16,6,16,16,16,7,16,16,16,16,16,16,16,8,16,16,16,9,16,16,16,10,16,16,16,11,16,16,16,12,16,16,16,16,16,16,16,13,16,16,16,14,16,16,16,16,16,16,16,15,16,16,16,16,16]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776],#[(-5776),(-4332),(-2888),(-1444),0,1444,2888,4332,5776]],(-130),1444,2^60⟩ ⟨dn4,true,#[#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256]],(-144),8512,2^60⟩
def dn5 : Donors := ⟨#[4,9,14,19,24,29,34,39,44,49,54,64,69,74],#[59,79],#[14,14,14,14,0,14,14,14,14,1,14,14,14,14,2,14,14,14,14,3,14,14,14,14,4,14,14,14,14,5,14,14,14,14,6,14,14,14,14,7,14,14,14,14,8,14,14,14,14,9,14,14,14,14,10,14,14,14,14,14,14,14,14,14,11,14,14,14,14,12,14,14,14,14,13,14,14,14,14,14,14]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256]],(-112),0,2^60⟩ ⟨dn5,true,#[#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256]],(-128),8512,2^60⟩
def dn6 : Donors := ⟨#[5,11,17,23,29,41,47,53,65,77],#[35,59,71],#[10,10,10,10,10,0,10,10,10,10,10,1,10,10,10,10,10,2,10,10,10,10,10,3,10,10,10,10,10,4,10,10,10,10,10,10,10,10,10,10,10,5,10,10,10,10,10,6,10,10,10,10,10,7,10,10,10,10,10,10,10,10,10,10,10,8,10,10,10,10,10,10,10,10,10,10,10,9,10,10,10]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256]],(-90),5320,2^60⟩ ⟨dn6,true,#[#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256]],(-88),4256,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256]],(-88),0,2^60⟩ ⟨dn7,true,#[#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,39,47,55,63],#[71,79],#[8,8,8,8,8,8,8,0,8,8,8,8,8,8,8,1,8,8,8,8,8,8,8,2,8,8,8,8,8,8,8,3,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[(-628),(-471),(-314),(-157),0,157,314,471,628],#[(-628),(-471),(-314),(-157),0,157,314,471,628],#[(-628),(-471),(-314),(-157),0,157,314,471,628],#[(-628),(-471),(-314),(-157),0,157,314,471,628],#[(-628),(-471),(-314),(-157),0,157,314,471,628],#[(-628),(-471),(-314),(-157),0,157,314,471,628],#[(-628),(-471),(-314),(-157),0,157,314,471,628],#[(-628),(-471),(-314),(-157),0,157,314,471,628]],(-64),0,2^60⟩ ⟨dn8,true,#[#[3320,2490,1660,830,0,(-830),(-1660),(-2490),(-3320)],#[3320,2490,1660,830,0,(-830),(-1660),(-2490),(-3320)],#[3320,2490,1660,830,0,(-830),(-1660),(-2490),(-3320)],#[3320,2490,1660,830,0,(-830),(-1660),(-2490),(-3320)],#[3320,2490,1660,830,0,(-830),(-1660),(-2490),(-3320)],#[3320,2490,1660,830,0,(-830),(-1660),(-2490),(-3320)],#[3320,2490,1660,830,0,(-830),(-1660),(-2490),(-3320)],#[3320,2490,1660,830,0,(-830),(-1660),(-2490),(-3320)]],(-64),0,2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-13660),(-10245),(-6830),(-3415),0,3415,6830,10245,13660],#[(-13660),(-10245),(-6830),(-3415),0,3415,6830,10245,13660],#[(-13660),(-10245),(-6830),(-3415),0,3415,6830,10245,13660],#[(-13660),(-10245),(-6830),(-3415),0,3415,6830,10245,13660],#[(-13660),(-10245),(-6830),(-3415),0,3415,6830,10245,13660],#[(-13660),(-10245),(-6830),(-3415),0,3415,6830,10245,13660],#[(-13660),(-10245),(-6830),(-3415),0,3415,6830,10245,13660]],(-58),3415,2^60⟩ ⟨dn9,true,#[#[(-6652),(-4989),(-3326),(-1663),0,1663,3326,4989,6652],#[(-6652),(-4989),(-3326),(-1663),0,1663,3326,4989,6652],#[(-6652),(-4989),(-3326),(-1663),0,1663,3326,4989,6652],#[(-6652),(-4989),(-3326),(-1663),0,1663,3326,4989,6652],#[(-6652),(-4989),(-3326),(-1663),0,1663,3326,4989,6652],#[(-6652),(-4989),(-3326),(-1663),0,1663,3326,4989,6652],#[(-6652),(-4989),(-3326),(-1663),0,1663,3326,4989,6652]],(-56),0,2^60⟩
def dn10 : Donors := ⟨#[9,19,29,39,49,69],#[59,79],#[6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[3936,2952,1968,984,0,(-984),(-1968),(-2952),(-3936)],#[3936,2952,1968,984,0,(-984),(-1968),(-2952),(-3936)],#[3936,2952,1968,984,0,(-984),(-1968),(-2952),(-3936)],#[3936,2952,1968,984,0,(-984),(-1968),(-2952),(-3936)],#[3936,2952,1968,984,0,(-984),(-1968),(-2952),(-3936)],#[3936,2952,1968,984,0,(-984),(-1968),(-2952),(-3936)]],(-48),0,2^60⟩ ⟨dn10,true,#[#[(-68),(-51),(-34),(-17),0,17,34,51,68],#[(-68),(-51),(-34),(-17),0,17,34,51,68],#[(-68),(-51),(-34),(-17),0,17,34,51,68],#[(-68),(-51),(-34),(-17),0,17,34,51,68],#[(-68),(-51),(-34),(-17),0,17,34,51,68],#[(-68),(-51),(-34),(-17),0,17,34,51,68]],(-64),136,2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256]],(-56),0,2^60⟩ ⟨dn11,true,#[#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256]],(-56),0,2^60⟩
def dn12 : Donors := ⟨#[11,23,47],#[35,59,71],#[3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,30259,62102,23609,45436,26956,89356,47984,55209],#[0,8741,15966,154283,234751,157315,35696,64180,55209],#[0,7225,1024000000,1024000000,1024000000,1024000000,1024000000,51113,55209]],(-34),114514,2^60⟩ ⟨dn12,true,#[#[0,251316,274058,221247,240604,225280,284894,258048,262144],#[0,103935,231602,351653,240604,225280,245760,258048,262144],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,262463,262144]],(-32),524288,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256]],(-48),0,2^60⟩ ⟨dn13,true,#[#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256],#[(-4256),(-3192),(-2128),(-1064),0,1064,2128,3192,4256]],(-48),0,2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,6821,9017,18293,18033,18293,13036,12851,67627],#[0,6821,9017,18384,24528,27400,27754,25770,22218],#[0,2873,12240,18384,232020,156575,47324,25770,22218],#[0,17055,14253,20397,26327,26142,25956,25770,20959],#[0,9367,15511,418265,553112,420115,210827,22403,22218]],(-40),61209,2^60⟩ ⟨dn14,true,#[#[0,5814,8068,17403,11117,17403,12322,12195,71190],#[0,1333,7147,9401,56504,12450,12322,12195,13528],#[0,1477,7291,9545,223222,150554,25314,12195,13672],#[0,1571,3825,113287,11117,12450,12322,32962,13766],#[0,(-127),170213,387662,17134,10990,176830,12195,12068]],(-40),36712,2^60⟩
def dn15 : Donors := ⟨#[14,29,44,74],#[59],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,13831,13705,18123,16283,24475,18427,20914,12722],#[0,375829,419572,562668,602243,437671,190139,4530,12722],#[0,14661,7138,52749,101337,52272,20312,20914,12722],#[0,11101,9145,17337,16283,24475,16283,18770,12722]],(-40),41727,2^60⟩ ⟨dn15,true,#[#[0,11887,11702,16631,10427,22791,16191,18619,16878],#[0,376396,430587,557982,593706,430909,179211,2235,10427],#[0,23684,1988,34594,82023,37428,10427,26821,10427],#[0,23233,1988,10180,10427,18619,10427,18619,10427]],(-40),31281,2^60⟩
def dn16 : Donors := ⟨#[15,31,47,63],#[79],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,(-11381),(-24714),(-52865),(-54824),(-47940),(-22845),(-8578),7016],#[0,(-24576),(-44154),(-68730),(-82176),(-112883),(-131114),(-178419),(-213248)],#[0,(-30708),1024000000,1024000000,1024000000,1024000000,1024000000,(-178419),(-219379)],#[0,(-24576),(-44154),(-68730),(-88307),(-112883),(-124352),(-178419),(-213248)]],(-24),(-324071),2^60⟩ ⟨dn16,true,#[#[0,117177,105270,78280,74896,85984,112846,128540,152689],#[0,24576,48297,66704,90853,108833,134775,144497,152689],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,144497,152689],#[0,24576,42556,66704,90853,108833,134775,144497,152689]],(-40),380273,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,34925,2478,3542,4957,5669,6732,50947,588524],#[0,1064,2127,3542,4605,5318,9893,7796,22709],#[0,1064,2653,3542,4605,6020,7609,7796,168409],#[0,1415,51961,3542,34156,8430,53951,19922,9211]],(-32),18070,2^60⟩ ⟨dn17,true,#[#[0,36008,2361,3425,4722,5552,6615,49221,598535],#[0,1064,1893,6638,4254,5083,6615,7445,8508],#[0,1064,42474,3425,4254,5552,46962,7445,178070],#[0,2561,40093,3191,19575,5552,6615,7913,8742]],(-32),17250,2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,6144,4697,7242,41434,6647,17174,12046,22218],#[0,10172,16316,154662,225719,15571,21120,23665,22218]],(-18),28362,2^60⟩ ⟨dn18,true,#[#[0,684,(-10762),(-21164),11929,(-18330),(-2323),3821,9965],#[0,6144,22151,28295,213232,146109,24986,14583,9965]],(-16),9965,2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,5912,744,7062,3779,9189,5232,21934,502166],#[0,5645,10346,8445,12356,13244,14834,10877,17078],#[0,4701,20418,6945,12356,9424,29394,11433,114703],#[0,(-3957),2244,6945,15383,8399,6732,12268,7476]],(-32),23054,2^60⟩ ⟨dn19,true,#[#[0,7704,2127,8211,4254,10338,6381,20917,512888],#[0,(-3899),3178,1261,4254,356,6381,2483,12593],#[0,(-3899),12702,(-1772),7250,356,20502,2483,119608],#[0,(-3899),2127,(-1772),4254,4271,6381,2483,8508]],(-32),7091,2^60⟩
def dn20 : Donors := ⟨#[19,39],#[59,79],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank20 : Tariff := .axes ⟨dn20,false,#[#[0,383109,362495,398597,445867,403677,393216,406035,414227],#[0,12819,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000]],(-16),414227,2^60⟩ ⟨dn20,true,#[#[0,509817,483232,504073,547930,507955,493766,516096,524288],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,516096,524288]],(-32),1048576,2^60⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,43702,82927,117819,113931,124171,87649,50785,12722],#[0,33599,71088,235727,113931,101643,64779,26716,12722],#[0,63823,68044,107511,154050,107033,87649,70075,12722]],(-24),126653,2^60⟩ ⟨dn21,true,#[#[0,34169,73335,116327,108075,122487,77823,40901,16878],#[0,26443,78932,232763,108075,95787,71746,34882,16860],#[0,37764,69326,95787,141169,98622,77765,40901,16860]],(-24),124935,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,10240,39959,61523,71763,61523,43979,15328,37553],#[0,30416,99760,53797,71411,56910,110440,47439,474],#[0,21564,51283,61523,344850,61523,46670,18018,8200]],(-24),72237,2^60⟩ ⟨dn22,true,#[#[0,10240,40960,62583,64271,62583,44272,16621,40541],#[0,33298,91639,53089,68291,57005,102241,39679,9355],#[0,13071,65687,54031,316828,57005,46765,19114,10297]],(-24),73626,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,12222,2478,1874,17917,4001,6732,28244,551484],#[0,(-13916),2478,1874,(-8221),4001,6732,(-7184),238216],#[0,(-13916),2127,1523,(-8221),4001,7084,(-7184),139094]],(-24),(-3183),2^60⟩ ⟨dn23,true,#[#[0,12953,2127,1523,17332,3650,6381,26166,561144],#[0,(-13495),2127,1523,(-8941),3650,6381,(-7301),247976],#[0,(-13682),30331,1640,4517,3767,34819,(-7301),161843]],(-24),(-3651),2^60⟩
def dn24 : Donors := ⟨#[23,47],#[71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank24 : Tariff := .axes ⟨dn24,false,#[#[0,63919,98304,122880,131072,122880,98304,57344,10698],#[0,57344,1024000000,1024000000,1024000000,1024000000,1024000000,57344,10698]],(-24),141770,2^60⟩ ⟨dn24,true,#[#[0,(-73728),(-162742),(-138166),58607,(-6099),(-162742),(-203702),(-261046)],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,(-172032),(-261046)]],(-8),(-129974),2^60⟩
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,25029,66655,39126,53477,39243,66890,33422,141102],#[0,6223,25658,31275,67701,39243,55260,37812,19188],#[0,14351,7968,67234,126433,66447,27199,33422,27316]],(-24),72665,2^60⟩ ⟨dn25,true,#[#[0,2251,34772,14786,29382,14786,34772,9082,127253],#[0,14776,14774,27131,59764,33140,29562,27436,17727],#[0,9709,6009,50517,105506,48238,12660,27436,12840]],(-24),42222,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,12288,48151,94291,82266,94291,52171,17376,11317],#[0,50273,82930,61544,87350,64656,102822,67295,(-234)],#[0,21886,163702,69978,508245,381393,186126,17573,8200]],(-24),82032,2^60⟩ ⟨dn26,true,#[#[0,12996,49860,93381,76879,96059,53172,19377,16410],#[0,12996,74810,61544,84938,65460,85412,19377,9355],#[0,13334,50198,63194,480931,361219,162786,19377,11005]],(-24),84837,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,39096,78627,90728,90633,92378,73946,32073,(-6086)],#[0,65,42114,72201,90633,210697,56682,(-7831),(-6086)],#[0,39096,78627,90728,90633,92378,73946,32073,(-6086)]],(-24),84547,2^60⟩ ⟨dn27,true,#[#[0,37705,78929,94491,91784,99453,81021,40842,12084],#[0,(-2707),38990,188331,91784,73352,44595,4415,12084],#[0,37705,78929,94491,91784,99453,81021,40842,12084]],(-24),103868,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-5497),(-18318),(-17143),14807,(-23047),(-10759),(-7424),4864],#[0,12288,15624,142744,215711,139797,23183,31431,4864]],(-16),4864,2^60⟩ ⟨dn28,true,#[#[0,(-639),(-18164),(-24137),(-35557),(-23269),(-12738),(-5120),7168],#[0,20647,19906,30437,210079,136851,25332,13044,7168]],(-16),7168,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,53122,5959,(-20586),(-2377),(-18459),10213,69144,664065],#[0,58931,87603,116275,100194,118402,91857,69144,382743]],(-16),97816,2^60⟩ ⟨dn29,true,#[#[0,55815,6193,(-20351),(-1002),(-18224),10448,69027,675686],#[0,58580,87252,115924,98701,118051,91506,69027,391731]],(-16),97699,2^60⟩
def bank30 : Tariff := .one ⟨#[59],(-8),(-8)⟩ 29
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,31999,1307,(-29238),(-10708),(-27111),5796,48021,614269],#[0,42225,75132,105852,89449,107979,79386,48021,337366]],(-16),78741,2^60⟩ ⟨dn31,true,#[#[0,34691,1776,(-29004),(-9333),(-26877),6030,47904,625891],#[0,41874,76368,105501,87957,107628,80623,47904,346353]],(-16),78624,2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,27576,65828,82212,126466,131290,176304,203880,220264],#[0,27576,72590,88974,139360,138052,176304,203880,220264]],(-16),220264,2^60⟩ ⟨dn32,true,#[#[0,(-16384),(-32768),(-50260),(-45024),(-84684),(-101068),(-118560),(-128182)],#[0,(-9622),(-20266),(-43498),(-38262),(-77922),(-94306),(-111798),(-128182)]],(-16),(-128182),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20480),(-19001),(-65144),(-60840),(-58792),(-14278),6260,26740],#[0,20539,85756,270876,87580,274983,119146,47220,26740]],(-16),26740,2^60⟩ ⟨dn33,true,#[#[0,(-20480),(-32335),(-80654),(-80714),(-74494),(-27846),(-7366),16878],#[0,20480,67128,259444,93827,260503,96885,33594,13114]],(-16),13113,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-34213),(-25288),(-8904),(-24937),(-33705),(-17321),(-937)],#[0,16384,32768,24000,7967,24351,33276,16892,(-937)]],(-16),(-937),2^60⟩ ⟨dn34,true,#[#[0,(-13644),(-30238),(-18912),2792,(-15230),(-27394),(-7263),35089],#[0,20131,36515,24351,20137,28033,74247,22975,9121]],(-16),9121,2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-8572),(-60239),(-42780),(-56249),13076,(-4920),19656],#[0,24576,220992,75905,62436,79895,55319,44232,19656]],(-16),19656,2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-17570),(-77935),(-64781),(-74019),(-6968),(-18195),7902],#[0,24576,55824,80400,568513,460954,59740,30957,6381]],(-16),6381,2^60⟩
def bank36 : Tariff := .frozen ⟨#[35,71],(-2),0⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,11182,17501,(-8111),19628,15671,52886,533118],#[0,37215,74313,94793,97861,96920,78567,52886,246340]],(-16),89749,2^60⟩ ⟨dn37,true,#[#[0,36864,8959,15043,(-9428),17170,13213,50077,542047],#[0,36864,92877,91750,96369,93877,97131,50077,255327]],(-16),86941,2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-18432),(-33471),(-14582),(-29685),(-11253),(-29685),(-11253),5621],#[0,16874,44868,16874,35306,20660,64525,24053,5621]],(-16),5621,2^60⟩ ⟨dn38,true,#[#[0,(-12488),(-29844),(-11412),(-29844),(-2337),(-24539),(-6107),12325],#[0,18432,36864,23737,42169,23737,47466,24813,12325]],(-16),12325,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-321),(-63096),(-48552),(-56744),26049,2164,26740],#[0,24576,58908,397144,75292,89836,65260,51316,26740]],(-16),26740,2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-9437),(-78606),(-68426),(-72446),5654,(-11462),16878],#[0,24576,168895,385712,81539,91720,67144,37690,13114]],(-16),13113,2^60⟩
def bank40 : Tariff := .one ⟨#[79],8,(-8)⟩ 39
def chart : Sheet := ⟨frame,256,#[331776,605045,633717,768660,656265,1140606,666505,1143342,1025086,1322078,686985,2343802,702480,1334993,1639144,1733528,665359,2319394,709605,3399894,1704024,1423609,673697,3462312,1229891,1541053,1776633,2358630,604104,3959680,611514,2228749,1660325,1280813,1903273,9395200,726875,1445712,1836453,4695303,331776,3526816,331776,2051686,2609134,989751,331776,4447514,666505,2314306,1129044,2198697,523066,3491131,1288337,3213610,1209406,1078080,523066,14712832,523066,1087494,2635512,2235511,1314961,3737247,523066,1961117,1132759,4243385,523066,14123008,523066,1201488,2755007,2169260,1314961,4151206,523066,13139968,1776633],#[0,5011418,3370712,2533206,2283272,2541378,3389826,5042994,0,5019971,2808699,1564051,913615,710609,915624,1571617,2827846,5067060,3379712,1563108,546643,82944,0,85071,550896,1575872,3411025,2534525,913616,82945,(-357061),(-440122),(-357178),87199,919645,2560901,2288896,711926,0,(-440122),(-523066),(-440122),0,725140,2313818,2542771,915860,85072,(-357178),(-440122),(-357177),89327,921890,2569147,3409870,1571618,551132,87199,0,89327,555387,1584383,3448076,0,2841123,1575872,919647,726632,921775,1584383,2860269,5095489,0,5062918,3418330,2553508,2303573,2561678,3437442,5094488,7659578],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[2,3,4,6,12],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[2,3,5,6,10,15,30],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[2,4,5,8,10,20,40],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[2,3,4,6,8,12,16,24],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851637255077705547775,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,131200,2417851637255077705547775,2417851639229258349412351,2417851637255077705547775,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851637255077705547775,1815749912663378584666624,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FourGenuineNeutralOwnersOutsideNineWhenThirtySixIsAtSixtyThree

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FourGenuineNeutralOwnersOutsideNineWhenThirtySixIsAtSixtyThree
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=306026876 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FourGenuineNeutralOwnersOutsideNineWhenThirtySixIsAtSixtyThree

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FourGenuineNeutralOwnersOutsideNineWhenThirtySixIsAtSixtyThree
open Finset PublicNineGrid
theorem settledOriginalDivisors0 : paidDivisorPage chart freeChairs 0=true := by
 have pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
 have pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 49560 0 145 152 (by decide +kernel)
 have pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ (-98280) (-49560) 101 100 (by decide +kernel)
 have pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 1212960 893760 65 72 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

theorem settledOriginalDivisors1 : paidDivisorPage chart freeChairs 1=true := by
 have pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 893760 893760 56 64 (by decide +kernel)
 have pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ 893760 893760 45 44 (by decide +kernel)
 have pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 893760 893760 44 44 (by decide +kernel)
 have pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := acceptsTheOriginalBank _ _ _ _ _ 131880 (-697200) 32 32 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

theorem settledOriginalDivisors2 : paidDivisorPage chart freeChairs 2=true := by
 have pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 2868600 1396920 29 28 (by decide +kernel)
 have pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := acceptsTheOriginalBank _ _ _ _ _ (-826560) 14280 24 32 (by decide +kernel)
 have pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := acceptsTheOriginalBank _ _ _ _ _ 893760 893760 28 28 (by decide +kernel)
 have pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay9
 · exact pay10
 · exact pay11
 · exact pay12

theorem settledOriginalDivisors3 : paidDivisorPage chart freeChairs 3=true := by
 have pay13 : (chart.purse 13).quickAccept chart.frame freeChairs 13 (chart.rate 13)=true := acceptsTheOriginalBank _ _ _ _ _ 893760 893760 24 24 (by decide +kernel)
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
theorem genuinePhysicalCeiling(q:Board)(h36:q 35=63)(h60:q 59=0)(h72:q 71=8)(h80:q 79=72)(h40:q 39 ∈ ({7,17}:Finset Cell))(h48:q 47 ∈ ({9,71,79,80}:Finset Cell))(h1:q 0 ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell))(h41:q 40 ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell))(h43:q 42 ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell))(h47:q 46 ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell)): DelacorteNinePhysical.physical q≤298854:=by
 have he : chart.frame.holds q := by
  intro i hi
  change i ∈ ({35,59,71,79}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact h36
  · exact h60
  · exact h72
  · exact h80
 have cap:=PublicNineGrid.originalBound chart freeChairs 298854 oneSparsePhysicalKernel.1 chairs oneSparsePhysicalKernel.2 (by decide) (by rw [total]; decide) q he (fun i=>by
   by_cases e40:i=39
   · subst i
     have ok:∀s:Cell,s ∈ ({7,17}:Finset Cell) → chart.extra 39 s=true:=by decide +kernel
     exact ok _ h40
   by_cases e48:i=47
   · subst i
     have ok:∀s:Cell,s ∈ ({9,71,79,80}:Finset Cell) → chart.extra 47 s=true:=by decide +kernel
     exact ok _ h48
   by_cases e1:i=0
   · subst i
     have ok:∀s:Cell,s ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell) → chart.extra 0 s=true:=by decide +kernel
     exact ok _ h1
   by_cases e41:i=40
   · subst i
     have ok:∀s:Cell,s ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell) → chart.extra 40 s=true:=by decide +kernel
     exact ok _ h41
   by_cases e43:i=42
   · subst i
     have ok:∀s:Cell,s ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell) → chart.extra 42 s=true:=by decide +kernel
     exact ok _ h43
   by_cases e47:i=46
   · subst i
     have ok:∀s:Cell,s ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell) → chart.extra 46 s=true:=by decide +kernel
     exact ok _ h47
   have rest:∀u v:Cell,u≠39 → u≠47 → u≠0 → u≠40 → u≠42 → u≠46 → chart.extra u v=true:=by decide +kernel
   exact rest i (q i) e40 e48 e1 e41 e43 e47)
 have same:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FourGenuineNeutralOwnersOutsideNineWhenThirtySixIsAtSixtyThree

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FourGenuineNeutralOwnersOutsideNineWhenThirtySixIsAtSeventyThree
open Finset PublicNineGrid
def frame : Frame := ⟨{35,59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,73,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 2403684539780649413771006
def dn2 : Donors := ⟨#[1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,37,39,41,43,45,47,49,51,53,55,57,61,63,65,67,69,73,75,77],#[35,59,71,79],#[36,0,36,1,36,2,36,3,36,4,36,5,36,6,36,7,36,8,36,9,36,10,36,11,36,12,36,13,36,14,36,15,36,16,36,36,36,17,36,18,36,19,36,20,36,21,36,22,36,23,36,24,36,25,36,26,36,27,36,36,36,28,36,29,36,30,36,31,36,32,36,36,36,33,36,34,36,35,36,36,36]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-288),0,2^60⟩ ⟨dn2,true,#[#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684],#[(-1684),(-1263),(-842),(-421),0,421,842,1263,1684]],(-302),2947,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,11,14,17,20,23,26,29,32,38,41,44,47,50,53,56,62,65,68,74,77,80],#[35,59,71],#[24,24,0,24,24,1,24,24,2,24,24,3,24,24,4,24,24,5,24,24,6,24,24,7,24,24,8,24,24,9,24,24,10,24,24,24,24,24,11,24,24,12,24,24,13,24,24,14,24,24,15,24,24,16,24,24,17,24,24,24,24,24,18,24,24,19,24,24,20,24,24,24,24,24,21,24,24,22,24,24,23]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)],#[332,249,166,83,0,(-83),(-166),(-249),(-332)]],(-200),(-332),2^60⟩ ⟨dn3,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-198),0,2^60⟩
def dn4 : Donors := ⟨#[3,7,11,15,19,23,27,31,39,43,47,51,55,63,67,75],#[35,59,71,79],#[16,16,16,0,16,16,16,1,16,16,16,2,16,16,16,3,16,16,16,4,16,16,16,5,16,16,16,6,16,16,16,7,16,16,16,16,16,16,16,8,16,16,16,9,16,16,16,10,16,16,16,11,16,16,16,12,16,16,16,16,16,16,16,13,16,16,16,14,16,16,16,16,16,16,16,15,16,16,16,16,16]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136]],(-128),0,2^60⟩ ⟨dn4,true,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-142),14336,2^60⟩
def dn5 : Donors := ⟨#[4,9,14,19,24,29,34,39,44,49,54,64,69,74],#[59,79],#[14,14,14,14,0,14,14,14,14,1,14,14,14,14,2,14,14,14,14,3,14,14,14,14,4,14,14,14,14,5,14,14,14,14,6,14,14,14,14,7,14,14,14,14,8,14,14,14,14,9,14,14,14,14,10,14,14,14,14,14,14,14,14,14,11,14,14,14,14,12,14,14,14,14,13,14,14,14,14,14,14]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136]],(-112),0,2^60⟩ ⟨dn5,true,#[#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876]],(-128),19752,2^60⟩
def dn6 : Donors := ⟨#[5,11,17,23,29,41,47,53,65,77],#[35,59,71],#[10,10,10,10,10,0,10,10,10,10,10,1,10,10,10,10,10,2,10,10,10,10,10,3,10,10,10,10,10,4,10,10,10,10,10,10,10,10,10,10,10,5,10,10,10,10,10,6,10,10,10,10,10,7,10,10,10,10,10,10,10,10,10,10,10,8,10,10,10,10,10,10,10,10,10,10,10,9,10,10,10]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[(-3260),(-2445),(-1630),(-815),0,815,1630,2445,3260],#[(-3260),(-2445),(-1630),(-815),0,815,1630,2445,3260],#[(-3260),(-2445),(-1630),(-815),0,815,1630,2445,3260],#[(-3260),(-2445),(-1630),(-815),0,815,1630,2445,3260],#[(-3260),(-2445),(-1630),(-815),0,815,1630,2445,3260],#[(-3260),(-2445),(-1630),(-815),0,815,1630,2445,3260],#[(-3260),(-2445),(-1630),(-815),0,815,1630,2445,3260],#[(-3260),(-2445),(-1630),(-815),0,815,1630,2445,3260],#[(-3260),(-2445),(-1630),(-815),0,815,1630,2445,3260],#[(-3260),(-2445),(-1630),(-815),0,815,1630,2445,3260]],(-88),3260,2^60⟩ ⟨dn6,true,#[#[(-7944),(-5958),(-3972),(-1986),0,1986,3972,5958,7944],#[(-7944),(-5958),(-3972),(-1986),0,1986,3972,5958,7944],#[(-7944),(-5958),(-3972),(-1986),0,1986,3972,5958,7944],#[(-7944),(-5958),(-3972),(-1986),0,1986,3972,5958,7944],#[(-7944),(-5958),(-3972),(-1986),0,1986,3972,5958,7944],#[(-7944),(-5958),(-3972),(-1986),0,1986,3972,5958,7944],#[(-7944),(-5958),(-3972),(-1986),0,1986,3972,5958,7944],#[(-7944),(-5958),(-3972),(-1986),0,1986,3972,5958,7944],#[(-7944),(-5958),(-3972),(-1986),0,1986,3972,5958,7944],#[(-7944),(-5958),(-3972),(-1986),0,1986,3972,5958,7944]],(-86),5958,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136]],(-88),0,2^60⟩ ⟨dn7,true,#[#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,39,47,55,63],#[71,79],#[8,8,8,8,8,8,8,0,8,8,8,8,8,8,8,1,8,8,8,8,8,8,8,2,8,8,8,8,8,8,8,3,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[(-1824),(-1368),(-912),(-456),0,456,912,1368,1824],#[(-1824),(-1368),(-912),(-456),0,456,912,1368,1824],#[(-1824),(-1368),(-912),(-456),0,456,912,1368,1824],#[(-1824),(-1368),(-912),(-456),0,456,912,1368,1824],#[(-1824),(-1368),(-912),(-456),0,456,912,1368,1824],#[(-1824),(-1368),(-912),(-456),0,456,912,1368,1824],#[(-1824),(-1368),(-912),(-456),0,456,912,1368,1824],#[(-1824),(-1368),(-912),(-456),0,456,912,1368,1824]],(-64),0,2^60⟩ ⟨dn8,true,#[#[2452,1839,1226,613,0,(-613),(-1226),(-1839),(-2452)],#[2452,1839,1226,613,0,(-613),(-1226),(-1839),(-2452)],#[2452,1839,1226,613,0,(-613),(-1226),(-1839),(-2452)],#[2452,1839,1226,613,0,(-613),(-1226),(-1839),(-2452)],#[2452,1839,1226,613,0,(-613),(-1226),(-1839),(-2452)],#[2452,1839,1226,613,0,(-613),(-1226),(-1839),(-2452)],#[2452,1839,1226,613,0,(-613),(-1226),(-1839),(-2452)],#[2452,1839,1226,613,0,(-613),(-1226),(-1839),(-2452)]],(-64),0,2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-3472),(-2604),(-1736),(-868),0,868,1736,2604,3472],#[(-3472),(-2604),(-1736),(-868),0,868,1736,2604,3472],#[(-3472),(-2604),(-1736),(-868),0,868,1736,2604,3472],#[(-3472),(-2604),(-1736),(-868),0,868,1736,2604,3472],#[(-3472),(-2604),(-1736),(-868),0,868,1736,2604,3472],#[(-3472),(-2604),(-1736),(-868),0,868,1736,2604,3472],#[(-3472),(-2604),(-1736),(-868),0,868,1736,2604,3472]],(-56),0,2^60⟩ ⟨dn9,true,#[#[(-9448),(-7086),(-4724),(-2362),0,2362,4724,7086,9448],#[(-9448),(-7086),(-4724),(-2362),0,2362,4724,7086,9448],#[(-9448),(-7086),(-4724),(-2362),0,2362,4724,7086,9448],#[(-9448),(-7086),(-4724),(-2362),0,2362,4724,7086,9448],#[(-9448),(-7086),(-4724),(-2362),0,2362,4724,7086,9448],#[(-9448),(-7086),(-4724),(-2362),0,2362,4724,7086,9448],#[(-9448),(-7086),(-4724),(-2362),0,2362,4724,7086,9448]],(-54),(-2362),2^60⟩
def dn10 : Donors := ⟨#[9,19,29,39,49,69],#[59,79],#[6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[704,528,352,176,0,(-176),(-352),(-528),(-704)],#[704,528,352,176,0,(-176),(-352),(-528),(-704)],#[704,528,352,176,0,(-176),(-352),(-528),(-704)],#[704,528,352,176,0,(-176),(-352),(-528),(-704)],#[704,528,352,176,0,(-176),(-352),(-528),(-704)],#[704,528,352,176,0,(-176),(-352),(-528),(-704)]],(-48),0,2^60⟩ ⟨dn10,true,#[#[(-4352),(-3264),(-2176),(-1088),0,1088,2176,3264,4352],#[(-4352),(-3264),(-2176),(-1088),0,1088,2176,3264,4352],#[(-4352),(-3264),(-2176),(-1088),0,1088,2176,3264,4352],#[(-4352),(-3264),(-2176),(-1088),0,1088,2176,3264,4352],#[(-4352),(-3264),(-2176),(-1088),0,1088,2176,3264,4352],#[(-4352),(-3264),(-2176),(-1088),0,1088,2176,3264,4352]],(-64),8704,2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136]],(-56),0,2^60⟩ ⟨dn11,true,#[#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876]],(-56),0,2^60⟩
def dn12 : Donors := ⟨#[11,23,47],#[35,59,71],#[3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,(-4015),36129,(-8315),13709,(-4961),56095,3411,(-605)],#[0,(-1003),260,138793,217703,141234,3695,3411,(-605)],#[0,(-4015),1024000000,1024000000,1024000000,1024000000,1024000000,3411,(-605)]],(-32),(-1210),2^60⟩ ⟨dn12,true,#[#[0,187208,198490,172655,195769,184320,217895,200704,196608],#[0,53248,98304,306579,188416,319186,196608,200704,204457],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,200704,196608]],(-30),397312,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136],#[(-3136),(-2352),(-1568),(-784),0,784,1568,2352,3136]],(-48),0,2^60⟩ ⟨dn13,true,#[#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876],#[(-9876),(-7407),(-4938),(-2469),0,2469,4938,7407,9876]],(-48),0,2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,464,1248,9764,34540,9744,4385,5169,27329],#[0,6324,5196,5980,82243,10273,9837,5169,5976],#[0,784,5196,5980,6764,136138,8012,5169,5953],#[0,16647,1568,2352,3137,3921,4385,5169,2326],#[0,4389,169766,5980,528811,396134,8012,5169,5953]],(-40),14722,2^60⟩ ⟨dn14,true,#[#[0,5526,7574,22615,47505,21773,15766,17814,58493],#[0,35531,4810,8597,94314,14432,15766,17814,18837],#[0,3787,15314,146631,13409,14742,16790,17814,21601],#[0,16145,3382,7169,10956,14742,16790,17814,19862],#[0,3787,7574,410472,13409,407453,16790,17814,21601]],(-40),51393,2^60⟩
def dn15 : Donors := ⟨#[14,29,44,74],#[59],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,17228,12423,19679,15894,24663,15894,22434,14242],#[0,393682,430963,566919,605502,439553,189489,6050,14242],#[0,15323,7367,48887,99530,52136,15894,22434,14242],#[0,8192,8527,16719,15894,51633,15894,22434,14242]],(-40),44378,2^60⟩ ⟨dn15,true,#[#[0,19602,16399,21549,20024,36901,26276,34418,37923],#[0,1024000000,439773,577672,615660,454962,190997,24385,32528],#[0,35425,8377,53201,104610,63828,26276,46663,32893],#[0,34856,6252,14394,112702,59418,26276,34418,32528]],(-40),85079,2^60⟩
def dn16 : Donors := ⟨#[15,31,47,63],#[79],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,(-19038),(-43614),(-65548),(-67825),(-61643),(-42302),(-17070),593],#[0,(-21680),(-43614),(-68190),(-87228),(-111804),(-136116),(-177340),(-209164)],#[0,(-33711),1024000000,1024000000,1024000000,1024000000,1024000000,(-177340),(-218300)],#[0,(-21680),(-43614),(-68190),(-87228),(-111804),(-136380),(-177340),(-209164)]],(-24),(-321912),2^60⟩ ⟨dn16,true,#[#[0,133422,114309,84194,85330,102063,126639,154626,179202],#[0,27986,52562,77138,127427,129701,154277,171010,179202],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,171010,179202],#[0,27986,52562,77138,127427,129701,154277,171010,179202]],(-40),443733,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,38448,3047,2299,6055,4014,6184,43153,582193],#[0,2170,3047,3885,6055,4014,7770,7061,9231],#[0,(-749),10782,2299,9510,4014,14253,4143,156509],#[0,3756,48695,3885,20269,7283,50281,8648,7899]],(-32),14211,2^60⟩ ⟨dn17,true,#[#[0,40454,7857,8793,12795,13732,17587,55892,615558],#[0,3855,7367,10086,13941,14877,18879,19816,46580],#[0,3855,42430,10086,19120,15024,52308,19816,192409],#[0,11124,47816,10086,13941,22705,36689,20305,23818]],(-32),47488,2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,924,(-5395),4486,40761,7672,538,7849,13993],#[0,7311,13455,7311,3364,147608,32259,13245,13993]],(-16),13993,2^60⟩ ⟨dn18,true,#[#[0,6014,(-6667),(-4790),32346,5962,11480,17624,19522],#[0,6144,23321,16270,22414,158168,18147,17624,11480]],(-14),17624,2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,7050,(-357),3669,1398,5237,2779,11755,493451],#[0,378,2049,1759,3471,3514,5186,3157,6941],#[0,(-1735),7686,20,15423,1736,14293,3157,98178],#[0,(-2029),5553,20,8439,1442,11611,3157,4534]],(-32),5956,2^60⟩ ⟨dn19,true,#[#[0,10796,4939,10650,9877,15589,14816,26233,528555],#[0,(-773),4939,5859,9877,20610,14816,15736,33890],#[0,920,13627,5859,23085,10797,33382,16881,132131],#[0,920,5486,5859,16622,15651,24642,15736,21447]],(-32),36410,2^60⟩
def dn20 : Donors := ⟨#[19,39],#[59,79],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank20 : Tariff := .axes ⟨dn20,false,#[#[0,393241,372756,402164,448886,405764,393216,401408,409227],#[0,7819,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000]],(-16),409227,2^60⟩ ⟨dn20,true,#[#[0,514287,478401,509742,555860,517979,491520,518354,524288],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,516096,524288]],(-32),1048576,2^60⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,40549,76240,115009,109176,119993,79711,45755,6202],#[0,31275,68064,231733,322604,104928,85214,31419,14242],#[0,36864,73653,109030,157625,112279,79711,43976,14242]],(-24),123418,2^60⟩ ⟨dn21,true,#[#[0,42923,80216,124919,121347,140271,90093,57739,37923],#[0,29365,72717,109059,334606,251485,88960,49390,30424],#[0,73605,72195,110874,160235,121501,90093,84842,30424]],(-24),151771,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,10240,39696,60500,89355,60481,42833,14945,8433],#[0,32563,95881,50497,68372,53746,101938,39675,(-2030)],#[0,20784,60463,60481,70721,60481,75445,15618,7954]],(-24),68690,2^60⟩ ⟨dn22,true,#[#[0,10240,40960,68290,97276,67447,49152,22528,34552],#[0,38587,94208,55602,74136,67306,111679,49182,18168],#[0,20466,73605,61426,71666,240546,75973,30442,23992]],(-24),89834,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,14851,1715,(-2796),13780,(-1081),4852,19556,544260],#[0,(-14501),1755,(-2013),(-7173),(-464),4892,(-9969),228188],#[0,(-14861),23301,(-2796),6463,(-1081),26772,(-9969),128060]],(-24),(-11050),2^60⟩ ⟨dn23,true,#[#[0,16524,4939,2112,20187,7051,14669,31961,577291],#[0,(-10609),7769,4247,712,8343,15961,2824,261013],#[0,(-13136),11921,2112,13195,7051,21798,2824,161082]],(-24),9875,2^60⟩
def dn24 : Donors := ⟨#[23,47],#[71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank24 : Tariff := .axes ⟨dn24,false,#[#[0,57344,98304,122880,131072,122880,99312,57344,15969],#[0,57344,1024000000,1024000000,1024000000,1024000000,1024000000,57344,15969]],(-24),147041,2^60⟩ ⟨dn24,true,#[#[0,5677,(-2764),(-54634),152792,(-54634),(-79210),(-101520),(-177514)],#[0,1024000000,1024000000,1024000000,1024000000,1024000000,1024000000,(-89772),(-177514)]],(-8),(-46442),2^60⟩
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,5616,33985,15827,28314,15807,37122,7388,115564],#[0,12487,17970,22698,57917,27867,27868,25359,6941],#[0,21373,5169,57797,116277,27867,7387,19448,6941]],(-24),35255,2^60⟩ ⟨dn25,true,#[#[0,12502,42557,24088,37112,24088,52434,17128,144245],#[0,13520,16298,27803,63681,40137,37608,29875,25849],#[0,4027,9032,66507,28115,36835,16355,29875,16852]],(-24),53963,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,5047,41911,83150,69041,87271,45048,9752,5534],#[0,52567,74895,54087,80154,57336,80952,59678,(-2030)],#[0,14842,51706,360286,69041,57260,44972,9676,7878]],(-24),67011,2^60⟩ ⟨dn26,true,#[#[0,12288,50416,92047,79861,101479,58608,24576,34552],#[0,13981,73222,59192,85918,70896,90693,24576,18168],#[0,15936,159899,376710,493118,371896,162267,24576,23992]],(-24),95472,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,33403,72679,89430,89657,94247,75815,38108,5534],#[0,227,37822,208335,303855,71225,38651,944,5534],#[0,33403,74681,89430,89657,94247,77817,38108,5534]],(-24),95191,2^60⟩ ⟨dn27,true,#[#[0,45672,86740,99911,102590,115477,97045,61130,38779],#[0,2678,40487,215304,301591,84158,63808,25891,38779],#[0,43670,86740,99911,102590,115477,97045,59128,38779]],(-24),141368,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-12288),(-21727),(-17855),(-55764),(-18900),(-6612),(-4022),8266],#[0,12288,14878,141174,219248,141942,29994,27866,8266]],(-16),8266,2^60⟩ ⟨dn28,true,#[#[0,(-12288),(-5434),(-1368),(-48071),3210,1081,16024,28312],#[0,14943,27231,154790,231590,158856,33746,50632,28312]],(-16),28312,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,55415,1254,(-25849),(-9423),(-24281),4391,60119,656503],#[0,55729,84401,113092,98215,114641,87537,60119,370097]],(-16),88791,2^60⟩ ⟨dn29,true,#[#[0,55729,3033,(-22386),(-4375),(-17447),12910,71166,688176],#[0,58256,88613,118128,104213,122224,96805,71166,401035]],(-16),99838,2^60⟩
def bank30 : Tariff := .one ⟨#[59],(-8),(-8)⟩ 29
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,43127,1254,(-31583),(-19253),(-30015),4391,47831,615543],#[0,43441,77847,108586,97805,110135,80983,47831,329137]],(-16),78551,2^60⟩ ⟨dn31,true,#[#[0,43441,3033,(-28120),(-14205),(-23181),12910,58878,647216],#[0,45968,86565,113622,103803,117718,94757,58878,360075]],(-16),89598,2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,28635,64867,81251,130780,128770,164739,193374,209758],#[0,28635,64604,80988,130516,128506,164739,193374,209758]],(-16),209757,2^60⟩ ⟨dn32,true,#[#[0,(-11088),(-27472),(-50708),(-67092),(-85401),(-99386),(-125021),(-136373)],#[0,(-11352),(-27736),(-50971),(-67355),(-85665),(-99650),(-125284),(-136373)]],(-16),(-136373),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20480),(-31924),(-78731),(-76372),(-73747),(-28453),(-8163),12317],#[0,20480,65584,254595,344202,257949,70568,32797,12317]],(-16),12317,2^60⟩ ⟨dn33,true,#[#[0,(-20480),(-26839),(-74936),(-70317),(-59585),(-16961),4931,37923],#[0,21892,64515,268930,359206,100347,79867,45891,25411]],(-16),25410,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-33082),(-24620),(-1230),(-23200),(-31532),(-16885),41142],#[0,16384,31031,22699,20878,24119,32581,16197,(-501)]],(-16),(-501),2^60⟩ ⟨dn34,true,#[#[0,(-13422),(-29806),(-9994),(-23742),(-10690),(-23249),(-2279),14105],#[0,20970,37354,24795,37847,27527,67475,27527,14105]],(-16),14105,2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-20325),(-71853),(-56026),(-68604),(-14267),(-17464),7112],#[0,24576,51140,465518,63138,78965,233354,31688,7112]],(-16),7112,2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-21998),(-74599),(-58113),(-64185),(-4527),(-13981),18168],#[0,24576,222991,74780,591268,85194,225208,35171,10595]],(-16),10595,2^60⟩
def bank36 : Tariff := .frozen ⟨#[35,71],0,2⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,1568,5595,(-24651),7163,4705,41569,523265],#[0,36864,97461,101577,103084,103126,100598,41569,236545]],(-16),78433,2^60⟩ ⟨dn37,true,#[#[0,36864,3033,8744,(-19916),13683,12910,52302,554623],#[0,39392,77941,106299,109082,110395,86133,52302,267482]],(-16),89166,2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-18432),(-33370),(-15197),(-30233),(-10567),(-30233),(-11801),4867],#[0,16668,35100,16668,35100,20064,38236,23299,4867]],(-16),4866,2^60⟩ ⟨dn38,true,#[#[0,(-8611),(-24640),(-5345),(-19080),(-648),(-16448),1984,20416],#[0,18432,36864,21064,39496,26624,45056,29027,20416]],(-16),20416,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-13735),(-76683),(-64084),(-71699),(-4206),(-12259),12317],#[0,24576,154415,84016,491492,390396,181116,36893,12317]],(-16),12317,2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-12204),(-72888),(-58029),(-57537),15144,835,37923],#[0,24576,58371,82947,83440,98299,73723,49987,25411]],(-16),25410,2^60⟩
def bank40 : Tariff := .one ⟨#[79],8,(-8)⟩ 39
def chart : Sheet := ⟨frame,256,#[424597,694570,722904,856293,746554,1233765,756794,1235842,1114341,1415377,777274,2335037,790757,1425063,1744609,1832484,762433,2415637,801845,3497397,1805124,1521473,764659,3546561,1306296,1632232,1884337,2462427,688501,4079507,703247,2331777,1750647,1387663,1990493,9395200,801865,1546305,1926775,4771498,424597,3621910,424597,2147658,2717402,1084473,424597,4533838,756794,2403188,1227475,2290512,612229,3597567,1383953,3312264,1304182,1166043,612229,14712832,612229,1190209,2740259,2331514,1410577,3835915,612229,2064775,1225869,4329700,612229,14123008,612229,1299503,2855383,2267716,1410577,4243669,612229,13139968,1884337],#[0,4915354,3275683,2440222,2196430,2461803,3312906,4978661,0,4910901,2714726,1463547,819874,625131,824811,1483301,2754951,5001933,3270615,1460177,456113,(-8191),(-92821),(-3253),465990,1489808,3339688,2425007,816523,(-9876),(-446341),(-529285),(-446341),0,832483,2482683,2177186,620398,(-92821),(-529285),(-612229),(-529285),(-92821),635835,2234861,2431392,818072,(-8161),(-446341),(-529285),(-446341),1569,834032,2489068,3282946,1466450,459250,(-5055),(-92821),(-116),469128,1496080,3365718,4927146,2731248,1472958,824265,629838,829204,1492711,2771471,5015557,0,0,3302472,2452030,2208239,2472320,3339694,5010982,7576170],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[2,3,4,6,12],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[2,3,5,6,10,15,30],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[2,4,5,8,10,20,40],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[2,3,4,6,8,12,16,24],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851637255077705547775,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2410772710215798176743424,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,131200,2417851637255077705547775,2417851639229258349412351,2417851637255077705547775,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851637255077705547775,1815749912663378584666624,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FourGenuineNeutralOwnersOutsideNineWhenThirtySixIsAtSeventyThree

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FourGenuineNeutralOwnersOutsideNineWhenThirtySixIsAtSeventyThree
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=306030252 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FourGenuineNeutralOwnersOutsideNineWhenThirtySixIsAtSeventyThree

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FourGenuineNeutralOwnersOutsideNineWhenThirtySixIsAtSeventyThree
open Finset PublicNineGrid
theorem settledOriginalDivisors0 : paidDivisorPage chart freeChairs 0=true := by
 have pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
 have pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 353640 144 151 (by decide +kernel)
 have pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ (-69720) 0 100 99 (by decide +kernel)
 have pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 658560 1720320 64 70 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

theorem settledOriginalDivisors1 : paidDivisorPage chart freeChairs 1=true := by
 have pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 658560 2073960 56 64 (by decide +kernel)
 have pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ 684600 1668240 44 43 (by decide +kernel)
 have pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 658560 2073960 44 44 (by decide +kernel)
 have pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := acceptsTheOriginalBank _ _ _ _ _ 383040 (-514920) 32 32 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

theorem settledOriginalDivisors2 : paidDivisorPage chart freeChairs 2=true := by
 have pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 729120 1984080 28 27 (by decide +kernel)
 have pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := acceptsTheOriginalBank _ _ _ _ _ (-147840) 913920 24 32 (by decide +kernel)
 have pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := acceptsTheOriginalBank _ _ _ _ _ 658560 2073960 28 28 (by decide +kernel)
 have pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay9
 · exact pay10
 · exact pay11
 · exact pay12

theorem settledOriginalDivisors3 : paidDivisorPage chart freeChairs 3=true := by
 have pay13 : (chart.purse 13).quickAccept chart.frame freeChairs 13 (chart.rate 13)=true := acceptsTheOriginalBank _ _ _ _ _ 658560 2073960 24 24 (by decide +kernel)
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
theorem genuinePhysicalCeiling(q:Board)(h36:q 35=73)(h60:q 59=0)(h72:q 71=8)(h80:q 79=72)(h40:q 39 ∈ ({7,17}:Finset Cell))(h48:q 47 ∈ ({9,71,79,80}:Finset Cell))(h30:q 29 ∈ ({17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}:Finset Cell))(h1:q 0 ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell))(h41:q 40 ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell))(h43:q 42 ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell))(h47:q 46 ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell)): DelacorteNinePhysical.physical q≤298857:=by
 have he : chart.frame.holds q := by
  intro i hi
  change i ∈ ({35,59,71,79}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact h36
  · exact h60
  · exact h72
  · exact h80
 have cap:=PublicNineGrid.originalBound chart freeChairs 298857 oneSparsePhysicalKernel.1 chairs oneSparsePhysicalKernel.2 (by decide) (by rw [total]; decide) q he (fun i=>by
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
     have ok:∀s:Cell,s ∈ ({17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}:Finset Cell) → chart.extra 29 s=true:=by decide +kernel
     exact ok _ h30
   by_cases e1:i=0
   · subst i
     have ok:∀s:Cell,s ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell) → chart.extra 0 s=true:=by decide +kernel
     exact ok _ h1
   by_cases e41:i=40
   · subst i
     have ok:∀s:Cell,s ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell) → chart.extra 40 s=true:=by decide +kernel
     exact ok _ h41
   by_cases e43:i=42
   · subst i
     have ok:∀s:Cell,s ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell) → chart.extra 42 s=true:=by decide +kernel
     exact ok _ h43
   by_cases e47:i=46
   · subst i
     have ok:∀s:Cell,s ∉ ({30,31,32,39,40,41,48,49,50}:Finset Cell) → chart.extra 46 s=true:=by decide +kernel
     exact ok _ h47
   have rest:∀u v:Cell,u≠39 → u≠47 → u≠29 → u≠0 → u≠40 → u≠42 → u≠46 → chart.extra u v=true:=by decide +kernel
   exact rest i (q i) e40 e48 e30 e1 e41 e43 e47)
 have same:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FourGenuineNeutralOwnersOutsideNineWhenThirtySixIsAtSeventyThree

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSeventyAtNineHasOnlyTwelveRealDonorTriples
open Finset PublicNineGrid
def neutralOriginalLabels:Finset Cell:=({0,40,42,46,52,58,60,66,70,72,78}:Finset Cell)
theorem exactlyElevenNeutral : neutralOriginalLabels.card=11:=by decide +kernel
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
namespace OriginalNeutralPermutations
open Finset ElevenPhysicalPinsNearBoard.DelacorteNinePhysical
open ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSeventyAtNineHasOnlyTwelveRealDonorTriples
/-- The neutral labels cost exactly the same in the physical objective. The k
exceptional chairs keep their order and the actual non-neutral tiles never move. -/
theorem prescribeSeveralNeutralChairs {k:ℕ}(named actual:Fin k ↪ ↥neutralOriginalLabels)(q:Board):
 ∃r:Board,physical r=physical q ∧ (∀i,i∉neutralOriginalLabels → r i=q i) ∧
 (∀j,r (named j).val=q (actual j).val):=by
 obtain ⟨perm,ident⟩:=Equiv.Perm.exists_extending_pair named actual named.injective actual.injective
 let e:Equiv.Perm Cell:=Equiv.Perm.ofSubtype perm
 have fx(i:Cell)(h:i∉neutralOriginalLabels):e i=i:=Equiv.Perm.ofSubtype_apply_of_not_mem perm h
 have inv(i:Cell)(h:i∉neutralOriginalLabels):e.symm i=i:=e.symm_apply_eq.mpr (fx i h).symm
 refine ⟨e.trans q,unchangedOriginalScore q e.symm inv,?_,?_⟩
 · intro i hi;change q (e i)=q i;rw [fx i hi]
 · intro j;change q (Equiv.Perm.ofSubtype perm (named j).val)=q (actual j).val
   rw [Equiv.Perm.ofSubtype_apply_coe,ident]
/-- If every possible realization of a fixed group of k neutral tiles is
excluded, at most k-1 neutral tiles can be on the indicated original cells.
This counts labels/actual injective seats, not independent ticket choices. -/
theorem tooManyNeutralLabelsGiveARealOrderedWitness {k:ℕ}(q:Board)(region:Finset Cell)
 (h:k≤(neutralOriginalLabels.filter (fun i=>q i∈region)).card)(named: Fin k ↪ ↥neutralOriginalLabels):
 ∃r:Board,physical r=physical q ∧ (∀i,i∉neutralOriginalLabels → r i=q i) ∧
 (∀j,r (named j).val∈region):=by
 classical
 let T:=neutralOriginalLabels.filter (fun i=>q i∈region)
 have hk:k≤Fintype.card ↥T:=by simpa only [Fintype.card_coe] using h
 let tgt:Fin k ↪ ↥T:=(Fin.castLEEmb hk).trans (Fintype.equivFin ↥T).symm.toEmbedding
 let v:↥T ↪ ↥neutralOriginalLabels:=⟨fun i=>⟨i.val,(Finset.mem_filter.mp i.property).1⟩,
  fun i j he=>Subtype.ext (congrArg (fun z:↥neutralOriginalLabels=>z.val) he)⟩
 obtain ⟨r,same,fx,whereAt⟩:=prescribeSeveralNeutralChairs named (tgt.trans v) q
 refine ⟨r,same,fx,?_⟩
 intro j;rw [whereAt];exact (Finset.mem_filter.mp (tgt j).property).2
end OriginalNeutralPermutations

end
section
namespace RegisteredFarRoomHasTheGivenNeutralFootprint
open Finset ElevenPhysicalPinsNearBoard.DelacorteNinePhysical
open ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal
open FarSeventyAtNineHasOnlyTwelveRealDonorTriples (neutralOriginalLabels)
def twenty : Finset Cell:={10,16,17,26,35,44,53,62,64,70,71,73,74,75,76,77,78,79}
def thirty : Finset Cell:={17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}
def central : Finset Cell:={21,22,23,29,30,31,32,33,38,39,40,41,42,47,48,49,50,51,57,58,59}
def eight : Finset Cell:={19,29,35,39,47,59,71,79}
theorem eightNonneutral : Disjoint eight neutralOriginalLabels:=by decide +kernel
theorem moveFootprint(q r:Board)(fx:∀i,i∉neutralOriginalLabels → r i=q i)(covered:∀i∈neutralOriginalLabels,q i∈central):∀i∈neutralOriginalLabels,r i∈central:=by
 intro i hi
 let j:=q.symm (r i)
 have seat:q j=r i:=q.apply_symm_apply _
 have hj:j∈neutralOriginalLabels:=by
  by_contra ng
  have he:j=i:=r.injective ((fx j ng).trans seat)
  exact ng (he.symm ▸ hi)
 exact seat ▸ covered j hj
def inner : Finset Cell:={22,30,31,32,38,39,40,41,42,48,49,50,58}
def marked (j:Fin 3):Cell:=![0,40,42] j
theorem marksNeutral:∀j,marked j∈neutralOriginalLabels:=by decide +kernel
theorem marksDistinct:∀i j,marked i=marked j → i=j:=by decide +kernel
def names: Fin 3 ↪ ↥neutralOriginalLabels :=
 ⟨fun j=>⟨marked j,marksNeutral j⟩,fun i j e=>marksDistinct i j (congrArg (fun z:↥neutralOriginalLabels=>z.val) e)⟩
theorem atMostTwoOuterNeutralOwners (q:Board)(a:q 59=0)(b:q 71=8)(c:q 79=72)
 (x:q 35∈({63,73}:Finset Cell))(y:q 39∈({7,17}:Finset Cell))(z:q 47∈({9,71,79,80}:Finset Cell))
 (h20:q 19∈twenty)(h30:q 29∈thirty)(covered:∀i∈neutralOriginalLabels,q i∈central)
 (high:298864 < physical q):(neutralOriginalLabels.filter (fun i=>q i∉inner)).card≤2:=by
 classical
 by_contra ng
 have large:3≤(neutralOriginalLabels.filter (fun i=>q i∈univ \ inner)).card:=by
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
  omega
 obtain ⟨r,same,fx,escaped⟩:=OriginalNeutralPermutations.tooManyNeutralLabelsGiveARealOrderedWitness q (univ \ inner) large names
 have eq(j:Cell)(hj:j∈eight):r j=q j:=fx j (Finset.disjoint_left.mp eightNonneutral hj)
 have ra:r 59=0:=(eq _ (by decide)).trans a
 have rb:r 71=8:=(eq _ (by decide)).trans b
 have rc:r 79=72:=(eq _ (by decide)).trans c
 have rx:r 35∈({63,73}:Finset Cell):=(eq 35 (by decide)).symm ▸ x
 have ry:r 39∈({7,17}:Finset Cell):=(eq 39 (by decide)).symm ▸ y
 have rz:r 47∈({9,71,79,80}:Finset Cell):=(eq 47 (by decide)).symm ▸ z
 have rh:298864 < physical r:=same.symm ▸ high
 have u:r 19∈twenty:=(fx 19 (by decide)).symm ▸ h20
 have v:r 29∈thirty:=(fx 29 (by decide)).symm ▸ h30
 have cent:=moveFootprint q r fx covered
 have chosen:∀j:Fin 3,r (marked j)∉inner:=fun j=>(Finset.mem_sdiff.mp (escaped j)).2
 have ex:∀i∈({0,40,42}:Finset Cell),r i∉inner:=by
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact chosen 0
  · exact chosen 1
  · exact chosen 2
 have cap:=ThreeInterchangeableNeutralOwnersOnTheEightOuterSpokes.genuinePhysicalCeiling r ra rb rc rx ry rz u v cent ex
 omega
end RegisteredFarRoomHasTheGivenNeutralFootprint

end
section
namespace TrueRegisteredFarInnerSquareFromSuppliedThirtyChair
open Finset ElevenPhysicalPinsNearBoard.DelacorteNinePhysical
open ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal
open FarSeventyAtNineHasOnlyTwelveRealDonorTriples (neutralOriginalLabels exactlyElevenNeutral)
def square : Finset Cell:={30,31,32,39,40,41,48,49,50}
def named(j:Fin 4):Cell:=![0,40,42,46] j
theorem marksNeutral:∀j,named j∈neutralOriginalLabels:=by decide +kernel
theorem distinct:∀i j,named i=named j → i=j:=by decide +kernel
def names: Fin 4 ↪ ↥neutralOriginalLabels :=
 ⟨fun j=>⟨named j,marksNeutral j⟩,fun i j e=>distinct i j (congrArg (fun z:↥neutralOriginalLabels=>z.val) e)⟩
theorem atMostThreeOutside (q:Board)(a:q 59=0)(b:q 71=8)(c:q 79=72)
 (x:q 35∈({63,73}:Finset Cell))(y:q 39∈({7,17}:Finset Cell))(z:q 47∈({9,71,79,80}:Finset Cell))
 (recordedThirty:q 29∈({17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}:Finset Cell))
 (high:298864 < physical q):(neutralOriginalLabels.filter (fun i=>q i∉square)).card≤3:=by
 classical
 by_contra ng
 have large:4≤(neutralOriginalLabels.filter (fun i=>q i∈univ \ square)).card:=by
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
  omega
 obtain ⟨r,same,fx,escaped⟩:=OriginalNeutralPermutations.tooManyNeutralLabelsGiveARealOrderedWitness q (univ \ square) large names
 have ra:r 59=0:=(fx 59 (by decide)).trans a
 have rb:r 71=8:=(fx 71 (by decide)).trans b
 have rc:r 79=72:=(fx 79 (by decide)).trans c
 have rx:r 35∈({63,73}:Finset Cell):=(fx 35 (by decide)).symm ▸ x
 have ry:r 39∈({7,17}:Finset Cell):=(fx 39 (by decide)).symm ▸ y
 have rz:r 47∈({9,71,79,80}:Finset Cell):=(fx 47 (by decide)).symm ▸ z
 have rh:298864 < physical r:=same.symm ▸ high
 have chosen:∀j:Fin 4,r (named j)∉square:=fun j=>(Finset.mem_sdiff.mp (escaped j)).2
 have thirty:r 29∈({17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}:Finset Cell):=(fx 29 (by decide)).symm ▸ recordedThirty
 simp only [Finset.mem_insert,Finset.mem_singleton] at rx
 rcases rx with left|right
 · have cap:=FourGenuineNeutralOwnersOutsideNineWhenThirtySixIsAtSixtyThree.genuinePhysicalCeiling r left ra rb rc ry rz
    (chosen 0) (chosen 1) (chosen 2) (chosen 3)
   omega
 · have cap:=FourGenuineNeutralOwnersOutsideNineWhenThirtySixIsAtSeventyThree.genuinePhysicalCeiling r right ra rb rc ry rz thirty
    (chosen 0) (chosen 1) (chosen 2) (chosen 3)
   omega
theorem eightOfTheCentralNine(q:Board)(a:q 59=0)(b:q 71=8)(c:q 79=72)
 (x:q 35∈({63,73}:Finset Cell))(y:q 39∈({7,17}:Finset Cell))(z:q 47∈({9,71,79,80}:Finset Cell))
 (recordedThirty:q 29∈({17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}:Finset Cell))
 (high:298864 < physical q):8≤(neutralOriginalLabels.filter (fun i=>q i∈square)).card:=by
 have outside:=atMostThreeOutside q a b c x y z recordedThirty high
 have partition:=Finset.card_filter_add_card_filter_not (s:=neutralOriginalLabels) (p:=fun i=>q i∈square)
 rw [exactlyElevenNeutral] at partition
 have arith(k t:ℕ)(eq:k+t=11)(few:t≤3):8≤k:=by omega
 apply arith _ _ partition
 exact outside
end TrueRegisteredFarInnerSquareFromSuppliedThirtyChair

end
section
namespace RegisteredFarRoomHasTheGivenNeutralFootprint
open Finset ElevenPhysicalPinsNearBoard.DelacorteNinePhysical
theorem literalThreeSubregions : 
 ∀ q:Fin 81 ≃ Fin 9 × Fin 9, q 59=(0,0) → q 71=(0,8) → q 79=(8,0) →
   q 35∈({(7,0),(8,1)}:Finset (Fin 9 × Fin 9)) →
   let w:=q.trans finProdFinEquiv
   (w 39∈({7,17}:Finset (Fin 81)) ∧ w 47∈({9,71,79,80}:Finset (Fin 81))) →
   (w 19∈({10,16,17,26,35,44,53,62,64,70,71,73,74,75,76,77,78,79}:Finset (Fin 81)) ∧
   w 29∈({17,26,35,44,53,62,71,73,74,75,76,77,78,79,80}:Finset (Fin 81)) ∧
   ∀i∈({0,40,42,46,52,58,60,66,70,72,78}:Finset (Fin 81)), w i∈({21,22,23,29,30,31,32,33,38,39,40,41,42,47,48,49,50,51,57,58,59}:Finset (Fin 81))) →
   298864 < OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) →
   (({0,40,42,46,52,58,60,66,70,72,78}:Finset (Fin 81)).filter (fun i=>w i∉({22,30,31,32,38,39,40,41,42,48,49,50,58}:Finset (Fin 81)))).card≤2 ∧
   8≤(({0,40,42,46,52,58,60,66,70,72,78}:Finset (Fin 81)).filter (fun i=>w i∈({30,31,32,39,40,41,48,49,50}:Finset (Fin 81)))).card
 :=by
 intro q a b c d
 change ((q.trans finProdFinEquiv) 39∈({7,17}:Finset Cell) ∧ (q.trans finProdFinEquiv) 47∈({9,71,79,80}:Finset Cell)) → _
 intro yz footprint high
 let w:=q.trans finProdFinEquiv
 have ra:w 59=0:=by change finProdFinEquiv (q 59)=0;rw [a];decide
 have rb:w 71=8:=by change finProdFinEquiv (q 71)=8;rw [b];decide
 have rc:w 79=72:=by change finProdFinEquiv (q 79)=72;rw [c];decide
 have rd:w 35∈({63,73}:Finset Cell):=by
  simp only [Finset.mem_insert,Finset.mem_singleton] at d
  change finProdFinEquiv (q 35)∈({63,73}:Finset Cell)
  rcases d with d|d <;> rw [d] <;> decide
 have real:physical w=OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1):=unflatten q
 exact ⟨atMostTwoOuterNeutralOwners w ra rb rc rd yz.1 yz.2 footprint.1 footprint.2.1 footprint.2.2 (real.symm ▸ high),
   TrueRegisteredFarInnerSquareFromSuppliedThirtyChair.eightOfTheCentralNine w ra rb rc rd yz.1 yz.2 footprint.2.1 (real.symm ▸ high)⟩
end RegisteredFarRoomHasTheGivenNeutralFootprint

end
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1.H3 := RegisteredFarRoomHasTheGivenNeutralFootprint.literalThreeSubregions
