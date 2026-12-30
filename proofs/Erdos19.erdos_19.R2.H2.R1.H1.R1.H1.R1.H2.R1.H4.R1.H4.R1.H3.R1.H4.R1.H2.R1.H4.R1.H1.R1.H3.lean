import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1

/-! Proof of H3 (`no_C6`) for `H4.R1.H3.R1.H4.R1.H2.R1.H4.R1.H1.R1`. -/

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
  min_M1 min_M2 min_M4 min_M3_B6 min_M3_B6_2
  mem_tCols_iff mem_nCols_iff from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1

namespace E19NoC6

/- Fast 6-Bool bitmask structure M6 and zero-Fin6 C6 verifier -/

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
private def M6.set (m : M6) : Fin 6 → M6
  | 0 => { m with b0 := true } | 1 => { m with b1 := true } | 2 => { m with b2 := true }
  | 3 => { m with b3 := true } | 4 => { m with b4 := true } | 5 => { m with b5 := true }
private def M6.or (a b : M6) : M6 :=
  ⟨a.b0 || b.b0, a.b1 || b.b1, a.b2 || b.b2, a.b3 || b.b3, a.b4 || b.b4, a.b5 || b.b5⟩
private def M6.and (a b : M6) : M6 :=
  ⟨a.b0 && b.b0, a.b1 && b.b1, a.b2 && b.b2, a.b3 && b.b3, a.b4 && b.b4, a.b5 && b.b5⟩
private def M6.diff (a b : M6) : M6 :=
  ⟨a.b0 && !b.b0, a.b1 && !b.b1, a.b2 && !b.b2, a.b3 && !b.b3, a.b4 && !b.b4, a.b5 && !b.b5⟩
private def M6.compl (m : M6) : M6 := ⟨!m.b0, !m.b1, !m.b2, !m.b3, !m.b4, !m.b5⟩
private def M6.disj (a b : M6) : Bool :=
  !(a.b0 && b.b0) && !(a.b1 && b.b1) && !(a.b2 && b.b2) &&
  !(a.b3 && b.b3) && !(a.b4 && b.b4) && !(a.b5 && b.b5)
private def M6.nonempty (m : M6) : Bool := m.b0 || m.b1 || m.b2 || m.b3 || m.b4 || m.b5
private def bNat (b : Bool) : Nat := if b then 1 else 0
private def M6.pop (m : M6) : Nat :=
  bNat m.b0 + bNat m.b1 + bNat m.b2 + bNat m.b3 + bNat m.b4 + bNat m.b5
private def M6.popDiff (a b : M6) : Nat :=
  bNat (a.b0 && !b.b0) + bNat (a.b1 && !b.b1) + bNat (a.b2 && !b.b2) +
  bNat (a.b3 && !b.b3) + bNat (a.b4 && !b.b4) + bNat (a.b5 && !b.b5)

private abbrev F6 := M6 × M6 × M6 × M6 × M6 × M6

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

private def prev6 : Fin 6 → Fin 6 | 0 => 5 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4
private def next6 : Fin 6 → Fin 6 | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 0
private def allCols : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private def vmDist2 (fa fb fl fm fr : M6) : M6 :=
  let bad0 := fa.or fb
  let badM2 := if fa.disj fb then M6.zero else (fl.or fm).or fr
  let badM4 := (fl.and (fm.or fr)).or (fm.and fr)
  ((bad0.or badM2).or badM4).compl

private def vmOpp (fa fb fa1 fa2 fb1 fb2 : M6) : M6 :=
  let bad0 := fa.or fb
  let faN := fa1.or fa2; let fbN := fb1.or fb2
  let badM2 := if fa.disj fb then M6.zero else faN.or fbN
  let badM4 := faN.and fbN
  ((bad0.or badM2).or badM4).compl

private def degN_m (m : M6) : Nat := 7 - 2 * m.pop

private def vterm (fv fl fr ma mb mc : M6) : Nat :=
  let cap := degN_m fv
  let u := (fv.or (fl.or fr)).compl
  let vc := (ma.or mb).or mc
  let vn := bNat ma.nonempty + bNat mb.nonempty + bNat mc.nonempty
  let din := Nat.min cap (Nat.min vn vc.pop)
  Nat.min cap (Nat.min (vc.or u).pop (din + u.pop))

private def o1MaxIn6 (fs : F6) : Nat :=
  let (f0, f1, f2, f3, f4, f5) := fs
  let m02 := vmDist2 f0 f2 f5 f1 f3
  let m13 := vmDist2 f1 f3 f0 f2 f4
  let m24 := vmDist2 f2 f4 f1 f3 f5
  let m35 := vmDist2 f3 f5 f2 f4 f0
  let m40 := vmDist2 f4 f0 f3 f5 f1
  let m51 := vmDist2 f5 f1 f4 f0 f2
  let m03 := vmOpp f0 f3 f5 f1 f2 f4
  let m14 := vmOpp f1 f4 f0 f2 f3 f5
  let m25 := vmOpp f2 f5 f1 f3 f4 f0
  3 * (vterm f0 f5 f1 m02 m03 m40 + vterm f1 f0 f2 m13 m14 m51 +
       vterm f2 f1 f3 m02 m24 m25 + vterm f3 f2 f4 m03 m13 m35 +
       vterm f4 f3 f5 m40 m14 m24 + vterm f5 f4 f0 m51 m25 m35)

private def uCR6 (caps : Nat × Nat × Nat × Nat × Nat × Nat) (uns : F6)
    (deg : Nat × Nat × Nat × Nat × Nat × Nat) (ua : F6) : Nat :=
  Nat.min (caps.1 - deg.1) (uns.1.popDiff ua.1) +
  Nat.min (caps.2.1 - deg.2.1) (uns.2.1.popDiff ua.2.1) +
  Nat.min (caps.2.2.1 - deg.2.2.1) (uns.2.2.1.popDiff ua.2.2.1) +
  Nat.min (caps.2.2.2.1 - deg.2.2.2.1) (uns.2.2.2.1.popDiff ua.2.2.2.1) +
  Nat.min (caps.2.2.2.2.1 - deg.2.2.2.2.1) (uns.2.2.2.2.1.popDiff ua.2.2.2.2.1) +
  Nat.min (caps.2.2.2.2.2 - deg.2.2.2.2.2) (uns.2.2.2.2.2.popDiff ua.2.2.2.2.2)

private def maxInRec6 (caps : Nat × Nat × Nat × Nat × Nat × Nat) (uns : F6) :
    List (Fin 6 × Fin 6 × M6) → Nat → F6 → F6 → (Nat × Nat × Nat × Nat × Nat × Nat) → Nat
  | [], cnt, _, ua, deg => 6 * cnt + 3 * uCR6 caps uns deg ua
  | (a, b, vm) :: rest, cnt, uc, ua, deg =>
    let base := maxInRec6 caps uns rest cnt uc ua deg
    if Nat.blt (get6 deg a) (get6 caps a) && Nat.blt (get6 deg b) (get6 caps b) then
      allCols.foldl (fun acc i =>
        if vm.get i && !(get6 uc i).get a && !(get6 uc i).get b then
          Nat.max acc (maxInRec6 caps uns rest (cnt + 1)
            (upd6 uc i fun m => (m.set a).set b)
            (upd6 (upd6 ua a fun m => m.set i) b fun m => m.set i)
            (upd6 (upd6 deg a (· + 1)) b (· + 1)))
        else acc) base
    else base

private def edgesWithMasks (fs : F6) : List (Fin 6 × Fin 6 × M6) :=
  let (f0, f1, f2, f3, f4, f5) := fs
  [(0, 2, vmDist2 f0 f2 f5 f1 f3), (0, 3, vmOpp f0 f3 f5 f1 f2 f4), (0, 4, vmDist2 f4 f0 f3 f5 f1),
   (1, 3, vmDist2 f1 f3 f0 f2 f4), (1, 4, vmOpp f1 f4 f0 f2 f3 f5), (1, 5, vmDist2 f5 f1 f4 f0 f2),
   (2, 4, vmDist2 f2 f4 f1 f3 f5), (2, 5, vmOpp f2 f5 f1 f3 f4 f0), (3, 5, vmDist2 f3 f5 f2 f4 f0)]

private def caps6 (fs : F6) : Nat × Nat × Nat × Nat × Nat × Nat :=
  let (f0, f1, f2, f3, f4, f5) := fs
  (degN_m f0, degN_m f1, degN_m f2, degN_m f3, degN_m f4, degN_m f5)

private def uns6 (fs : F6) : F6 :=
  let (f0, f1, f2, f3, f4, f5) := fs
  ((f0.or (f5.or f1)).compl, (f1.or (f0.or f2)).compl, (f2.or (f1.or f3)).compl,
   (f3.or (f2.or f4)).compl, (f4.or (f3.or f5)).compl, (f5.or (f4.or f0)).compl)

private def maxIn6 (fs : F6) : Nat :=
  maxInRec6 (caps6 fs) (uns6 fs) ((edgesWithMasks fs).filter fun x => x.2.2.nonempty) 0
    (M6.zero, M6.zero, M6.zero, M6.zero, M6.zero, M6.zero)
    (M6.zero, M6.zero, M6.zero, M6.zero, M6.zero, M6.zero) (0, 0, 0, 0, 0, 0)

private def fastMq1 (fs : F6) : Nat :=
  let (f0, f1, f2, f3, f4, f5) := fs
  let u01 := f0.or f1; let u23 := f2.or f3; let u45 := f4.or f5
  let uAll := ((u01.or u23).or u45).pop
  let u0 := ((f1.or u23).or u45).pop
  let u1 := ((f0.or u23).or u45).pop
  let u2 := ((u01.or f3).or u45).pop
  let u3 := ((u01.or f2).or u45).pop
  let u4 := ((u01.or u23).or f5).pop
  let u5 := ((u01.or u23).or f4).pop
  let u5Min := Nat.min (Nat.min (Nat.min u0 u1) (Nat.min u2 u3)) (Nat.min u4 u5)
  let st2 := if Nat.ble uAll 4 then 6 else if Nat.ble u5Min 4 then 5 else 4
  let b2 := 2 * st2 + 6
  let st1 := if Nat.ble uAll 5 then 6 else if Nat.ble u5Min 5 then 5 else 4
  let vt1 (fv fl fr : M6) : M6 :=
    let b := (if Nat.ble 3 fl.pop then fl else M6.zero).or (if Nat.ble 3 fr.pop then fr else M6.zero)
    ((fl.or fr).diff fv).diff b
  let c0 := vt1 f0 f5 f1; let c1 := vt1 f1 f0 f2; let c2 := vt1 f2 f1 f3
  let c3 := vt1 f3 f2 f4; let c4 := vt1 f4 f3 f5; let c5 := vt1 f5 f4 f0
  let t1v := bNat c0.nonempty + bNat c1.nonempty + bNat c2.nonempty +
             bNat c3.nonempty + bNat c4.nonempty + bNat c5.nonempty
  let t1c := (((c0.or c1).or (c2.or c3)).or (c4.or c5)).pop
  let t1m := Nat.min 4 (Nat.min t1v t1c)
  let b1 := if Nat.ble 1 t1m then 2 * st1 + 2 + t1m else 13
  Nat.max 14 (Nat.max b2 b1)

private def scoreE6 (f0 f1 f2 f3 f4 f5 b1_0 b1_1 b1_2 b1_3 b1_4 b1_5 : M6) (uAllPop : Nat)
    (e0 e1 e2 e3 e4 e5 : Bool) : Nat :=
  let s := bNat e0 + bNat e1 + bNat e2 + bNat e3 + bNat e4 + bNat e5
  if Nat.ble 6 s then 13
  else
    let m0 := if e0 then f0 else M6.zero
    let m1 := if e1 then f1 else M6.zero
    let m2 := if e2 then f2 else M6.zero
    let m3 := if e3 then f3 else M6.zero
    let m4 := if e4 then f4 else M6.zero
    let m5 := if e5 then f5 else M6.zero
    let u01 := m0.or m1; let u23 := m2.or m3; let u45 := m4.or m5
    let uE := (u01.or u23).or u45
    let b0 := if Nat.ble 3 s && Nat.ble uE.pop 4 then 14 else 13
    let uX0 := (m1.or u23).or u45
    let uX1 := (m0.or u23).or u45
    let uX2 := (u01.or m3).or u45
    let uX3 := (u01.or m2).or u45
    let uX4 := (u01.or u23).or m5
    let uX5 := (u01.or u23).or m4
    let step (ev : Bool) (fv fl fr ul ur b1v : M6) (acc : Nat × M6 × Nat × M6) :=
      if ev then acc
      else
        let vt2 := ((fl.or fr).diff fv).diff ((fl.and ul).or (fr.and ur))
        let vt1 := vt2.diff b1v
        let uvPop := (uE.or fv).pop
        let (t2k, t2c, t1k, t1c) := acc
        let (t2k', t2c') := if vt2.nonempty && Nat.ble uvPop 4 then (t2k + 1, t2c.or vt2) else (t2k, t2c)
        let (t1k', t1c') := if vt1.nonempty && Nat.ble uvPop 5 then (t1k + 1, t1c.or vt1) else (t1k, t1c)
        (t2k', t2c', t1k', t1c')
    let r := step e5 f5 f4 f0 uX4 uX0 b1_5 (step e4 f4 f3 f5 uX3 uX5 b1_4
      (step e3 f3 f2 f4 uX2 uX4 b1_3 (step e2 f2 f1 f3 uX1 uX3 b1_2
      (step e1 f1 f0 f2 uX0 uX2 b1_1 (step e0 f0 f5 f1 uX5 uX1 b1_0 (0, M6.zero, 0, M6.zero))))))
    let t2 := Nat.min 2 (Nat.min r.1 r.2.1.pop)
    let b2 := if Nat.ble 1 t2 then Nat.max b0 (2 * s + 4 + 3 * t2) else b0
    let t1_raw := Nat.min 4 (Nat.min r.2.2.1 r.2.2.2.pop)
    let t1 := if s + t1_raw == 6 && Nat.ble 6 uAllPop then t1_raw - 1 else t1_raw
    if Nat.ble 1 t1 then Nat.max b2 (2 * s + 2 + 3 * t1) else b2

private def maxQ6 (fs : F6) : Nat :=
  let (f0, f1, f2, f3, f4, f5) := fs
  let uAllPop := (((f0.or f1).or (f2.or f3)).or (f4.or f5)).pop
  let p3 (m : M6) : M6 := if Nat.ble 3 m.pop then m else M6.zero
  let q0 := p3 f0; let q1 := p3 f1; let q2 := p3 f2
  let q3 := p3 f3; let q4 := p3 f4; let q5 := p3 f5
  let b1_0 := q5.or q1; let b1_1 := q0.or q2; let b1_2 := q1.or q3
  let b1_3 := q2.or q4; let b1_4 := q3.or q5; let b1_5 := q4.or q0
  let go e0 e1 e2 e3 e4 e5 acc :=
    Nat.max acc (scoreE6 f0 f1 f2 f3 f4 f5 b1_0 b1_1 b1_2 b1_3 b1_4 b1_5 uAllPop e0 e1 e2 e3 e4 e5)
  let go5 e0 e1 e2 e3 e4 a := go e0 e1 e2 e3 e4 true (go e0 e1 e2 e3 e4 false a)
  let go4 e0 e1 e2 e3 a := go5 e0 e1 e2 e3 true (go5 e0 e1 e2 e3 false a)
  let go3 e0 e1 e2 a := go4 e0 e1 e2 true (go4 e0 e1 e2 false a)
  let go2 e0 e1 a := go3 e0 e1 true (go3 e0 e1 false a)
  let go1 e0 a := go2 e0 true (go2 e0 false a)
  go1 true (go1 false 13)

private def checkOne6 (fs : F6) : Bool :=
  let (f0, f1, f2, f3, f4, f5) := fs
  let sumDT := (f0.pop - 1) + (f1.pop - 1) + (f2.pop - 1) + (f3.pop - 1) + (f4.pop - 1) + (f5.pop - 1)
  let sumDegN := degN_m f0 + degN_m f1 + degN_m f2 + degN_m f3 + degN_m f4 + degN_m f5
  let lhs := 48 + 2 * (24 - sumDT) + 3 * sumDegN
  let mi1 := o1MaxIn6 fs
  if Nat.blt (6 * fastMq1 fs + mi1) lhs then true
  else
    let mq := maxQ6 fs
    if Nat.blt (6 * mq + mi1) lhs then true
    else Nat.blt (6 * mq + maxIn6 fs) lhs

private def allM6_23 : List M6 := [
  ⟨true, true, false, false, false, false⟩, ⟨true, false, true, false, false, false⟩,
  ⟨true, false, false, true, false, false⟩, ⟨true, false, false, false, true, false⟩,
  ⟨true, false, false, false, false, true⟩, ⟨false, true, true, false, false, false⟩,
  ⟨false, true, false, true, false, false⟩, ⟨false, true, false, false, true, false⟩,
  ⟨false, true, false, false, false, true⟩, ⟨false, false, true, true, false, false⟩,
  ⟨false, false, true, false, true, false⟩, ⟨false, false, true, false, false, true⟩,
  ⟨false, false, false, true, true, false⟩, ⟨false, false, false, true, false, true⟩,
  ⟨false, false, false, false, true, true⟩, ⟨true, true, true, false, false, false⟩,
  ⟨true, true, false, true, false, false⟩, ⟨true, true, false, false, true, false⟩,
  ⟨true, true, false, false, false, true⟩, ⟨true, false, true, true, false, false⟩,
  ⟨true, false, true, false, true, false⟩, ⟨true, false, true, false, false, true⟩,
  ⟨true, false, false, true, true, false⟩, ⟨true, false, false, true, false, true⟩,
  ⟨true, false, false, false, true, true⟩, ⟨false, true, true, true, false, false⟩,
  ⟨false, true, true, false, true, false⟩, ⟨false, true, true, false, false, true⟩,
  ⟨false, true, false, true, true, false⟩, ⟨false, true, false, true, false, true⟩,
  ⟨false, true, false, false, true, true⟩, ⟨false, false, true, true, true, false⟩,
  ⟨false, false, true, true, false, true⟩, ⟨false, false, true, false, true, true⟩,
  ⟨false, false, false, true, true, true⟩]

private def allF6_p (p0 p1 p2 : M6) : List F6 :=
  (allM6_23.filter fun m3 => p2.disj m3).flatMap fun m3 =>
  (allM6_23.filter fun m4 => m3.disj m4).flatMap fun m4 =>
  (allM6_23.filter fun m5 => m4.disj m5 && m5.disj p0).map fun m5 => (p0, p1, p2, m3, m4, m5)

private def m01 : M6 := ⟨true, true, false, false, false, false⟩
private def m23 : M6 := ⟨false, false, true, true, false, false⟩
private def m45 : M6 := ⟨false, false, false, false, true, true⟩
private def m04 : M6 := ⟨true, false, false, false, true, false⟩
private def m045 : M6 := ⟨true, false, false, false, true, true⟩
private def m014 : M6 := ⟨true, true, false, false, true, false⟩
private def m234 : M6 := ⟨false, false, true, true, true, false⟩
private def m05 : M6 := ⟨true, false, false, false, false, true⟩
private def m015 : M6 := ⟨true, true, false, false, false, true⟩
private def m012 : M6 := ⟨true, true, true, false, false, false⟩
private def m34 : M6 := ⟨false, false, false, true, true, false⟩
private def m345 : M6 := ⟨false, false, false, true, true, true⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem c_0 : (allF6_p m01 m23 m45).all checkOne6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem c_1 : (allF6_p m01 m23 m04).all checkOne6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem c_2 : (allF6_p m01 m23 m01).all checkOne6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem c_3 : (allF6_p m01 m23 m045).all checkOne6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem c_4 : (allF6_p m01 m23 m014).all checkOne6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem c_5 : (allF6_p m01 m234 m05).all checkOne6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem c_6 : (allF6_p m01 m234 m01).all checkOne6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem c_7 : (allF6_p m01 m234 m015).all checkOne6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem c_8 : (allF6_p m012 m34 m05).all checkOne6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem c_9 : (allF6_p m012 m34 m01).all checkOne6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem c_10 : (allF6_p m012 m34 m015).all checkOne6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem c_11 : (allF6_p m012 m34 m012).all checkOne6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem c_12 : (allF6_p m012 m345 m01).all checkOne6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem c_13 : (allF6_p m012 m345 m012).all checkOne6 = true := by decide

/- M6 ↔ Finset (Fin 6) bridge lemmas -/

private def m6Of (S : Finset (Fin 6)) : M6 :=
  ⟨decide ((0 : Fin 6) ∈ S), decide ((1 : Fin 6) ∈ S), decide ((2 : Fin 6) ∈ S),
   decide ((3 : Fin 6) ∈ S), decide ((4 : Fin 6) ∈ S), decide ((5 : Fin 6) ∈ S)⟩

private lemma m6Of_get (S : Finset (Fin 6)) (i : Fin 6) : (m6Of S).get i = decide (i ∈ S) := by
  fin_cases i <;> rfl

private lemma m6Of_get_true (S : Finset (Fin 6)) (i : Fin 6) : (m6Of S).get i = true ↔ i ∈ S := by
  rw [m6Of_get, decide_eq_true_eq]

private lemma m6Of_or (S T : Finset (Fin 6)) : (m6Of S).or (m6Of T) = m6Of (S ∪ T) := by
  have hb : ∀ i : Fin 6, (decide (i ∈ S) || decide (i ∈ T)) = decide (i ∈ S ∪ T) := fun i => by
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp [h1, h2]
  unfold M6.or m6Of; congr 1 <;> exact hb _

private lemma m6Of_and (S T : Finset (Fin 6)) : (m6Of S).and (m6Of T) = m6Of (S ∩ T) := by
  have hb : ∀ i : Fin 6, (decide (i ∈ S) && decide (i ∈ T)) = decide (i ∈ S ∩ T) := fun i => by
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp [h1, h2]
  unfold M6.and m6Of; congr 1 <;> exact hb _

private lemma m6Of_diff (S T : Finset (Fin 6)) : (m6Of S).diff (m6Of T) = m6Of (S \ T) := by
  have hb : ∀ i : Fin 6, (decide (i ∈ S) && !decide (i ∈ T)) = decide (i ∈ S \ T) := fun i => by
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp [h1, h2]
  unfold M6.diff m6Of; congr 1 <;> exact hb _

private lemma m6Of_compl (S : Finset (Fin 6)) : (m6Of S).compl = m6Of (univ \ S) := by
  have hb : ∀ i : Fin 6, (!decide (i ∈ S)) = decide (i ∈ univ \ S) := fun i => by
    by_cases h1 : i ∈ S <;> simp [h1]
  unfold M6.compl m6Of; congr 1 <;> exact hb _

private lemma m6Of_disj (S T : Finset (Fin 6)) : (m6Of S).disj (m6Of T) = true ↔ Disjoint S T := by
  unfold M6.disj m6Of
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    disjoint_left]
  constructor
  · intro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ i hiS hiT
    fin_cases i
    · rcases h0 with h | h; exact h hiS; exact h hiT
    · rcases h1 with h | h; exact h hiS; exact h hiT
    · rcases h2 with h | h; exact h hiS; exact h hiT
    · rcases h3 with h | h; exact h hiS; exact h hiT
    · rcases h4 with h | h; exact h hiS; exact h hiT
    · rcases h5 with h | h; exact h hiS; exact h hiT
  · intro h
    have hf : ∀ i : Fin 6, i ∉ S ∨ i ∉ T := fun i =>
      if hx : i ∈ S then Or.inr (h hx) else Or.inl hx
    exact ⟨⟨⟨⟨⟨hf 0, hf 1⟩, hf 2⟩, hf 3⟩, hf 4⟩, hf 5⟩

private lemma m6Of_pop (S : Finset (Fin 6)) : (m6Of S).pop = S.card := by
  have h1 : S.card = ∑ i : Fin 6, if i ∈ S then 1 else 0 := by
    rw [← card_filter]; congr 1; ext i; simp
  rw [h1, Fin.sum_univ_six]; unfold M6.pop m6Of bNat; simp

private lemma m6_get_or (a b : M6) (i : Fin 6) : (a.or b).get i = (a.get i || b.get i) := by
  fin_cases i <;> rfl

private lemma m6_get_and (a b : M6) (i : Fin 6) : (a.and b).get i = (a.get i && b.get i) := by
  fin_cases i <;> rfl

private lemma m6_get_diff (a b : M6) (i : Fin 6) : (a.diff b).get i = (a.get i && !b.get i) := by
  fin_cases i <;> rfl

private lemma m6_get_compl (a : M6) (i : Fin 6) : a.compl.get i = !a.get i := by
  fin_cases i <;> rfl

private lemma m6_set_get (m : M6) (i j : Fin 6) : (m.set i).get j = (m.get j || decide (j = i)) := by
  fin_cases i <;> fin_cases j <;> simp [M6.set, M6.get]

private lemma m6_nonempty_iff (m : M6) : m.nonempty = true ↔ ∃ i : Fin 6, m.get i = true := by
  cases m with | mk b0 b1 b2 b3 b4 b5 =>
    unfold M6.nonempty
    constructor
    · intro h; simp only [Bool.or_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
      · exact ⟨5, h⟩
    · rintro ⟨i, hi⟩; fin_cases i <;> simp [M6.get] at hi <;> simp [hi]

private lemma m6_pop_ge {m : M6} {S : Finset (Fin 6)} (h : ∀ i ∈ S, m.get i = true) :
    S.card ≤ m.pop := by
  have h1 : S.card = ∑ i : Fin 6, if i ∈ S then 1 else 0 := by
    rw [← card_filter]; congr 1; ext i; simp
  rw [h1, Fin.sum_univ_six]; unfold M6.pop
  have hb : ∀ i : Fin 6, (if i ∈ S then 1 else 0) ≤ bNat (m.get i) := fun i => by
    by_cases hi : i ∈ S
    · simp [hi, h i hi, bNat]
    · simp [hi]
  have h0 := hb 0; have h1' := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4; have h5 := hb 5
  simp only [M6.get] at h0 h1' h2 h3 h4 h5; omega

private lemma m6_popDiff_ge {a b : M6} {S : Finset (Fin 6)}
    (ha : ∀ i ∈ S, a.get i = true) (hb : ∀ i ∈ S, b.get i = false) :
    S.card ≤ a.popDiff b := by
  have h1 : S.card = ∑ i : Fin 6, if i ∈ S then 1 else 0 := by
    rw [← card_filter]; congr 1; ext i; simp
  rw [h1, Fin.sum_univ_six]; unfold M6.popDiff
  have hle : ∀ i : Fin 6, (if i ∈ S then 1 else 0) ≤ bNat (a.get i && !b.get i) := fun i => by
    by_cases hi : i ∈ S
    · simp [hi, ha i hi, hb i hi, bNat]
    · simp [hi]
  have h0 := hle 0; have h1' := hle 1; have h2 := hle 2; have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
  simp only [M6.get] at h0 h1' h2 h3 h4 h5; omega

private lemma m6_mem_allM6_23 : ∀ m : M6, (m.pop = 2 ∨ m.pop = 3) → m ∈ allM6_23 := by
  rintro ⟨b0, b1, b2, b3, b4, b5⟩ h
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    (try exact absurd h (by decide)) <;> decide

private lemma m6Of_mem_allM6_23 (S : Finset (Fin 6)) (h : S.card = 2 ∨ S.card = 3) :
    m6Of S ∈ allM6_23 := m6_mem_allM6_23 (m6Of S) (by rw [m6Of_pop]; exact h)

private lemma hm_eq_m6Of (S : Finset (Fin 6)) (m : M6)
    (h : ∀ i : Fin 6, i ∈ S ↔ m.get i = true) : m6Of S = m := by
  cases m with | mk b0 b1 b2 b3 b4 b5 =>
    unfold m6Of; congr 1
    · cases b0 <;> simp [M6.get, h 0]
    · cases b1 <;> simp [M6.get, h 1]
    · cases b2 <;> simp [M6.get, h 2]
    · cases b3 <;> simp [M6.get, h 3]
    · cases b4 <;> simp [M6.get, h 4]
    · cases b5 <;> simp [M6.get, h 5]

/- 5-block color permutation normalizing (F 0, F 1, F 2) simultaneously -/

private lemma exists_perm_of_5_blocks (S : Fin 5 → Finset (Fin 6))
    (hdisj : ∀ a b : Fin 5, a ≠ b → Disjoint (S a) (S b))
    (hcov : ∀ i : Fin 6, ∃ k : Fin 5, i ∈ S k) :
    ∃ σ : Equiv.Perm (Fin 6),
      let off : Fin 5 → Nat := fun k => ∑ j ∈ univ.filter (· < k), (S j).card
      ∀ (k : Fin 5) (i : Fin 6), i ∈ S k ↔ off k ≤ (σ i).val ∧ (σ i).val < off k + (S k).card := by
  let off : Fin 5 → Nat := fun k => ∑ j ∈ univ.filter (· < k), (S j).card
  have hsum : ∑ k : Fin 5, (S k).card = 6 := by
    have hun : (univ : Finset (Fin 6)) = (univ : Finset (Fin 5)).biUnion S := by
      ext i; simp only [mem_univ, mem_biUnion, true_and, true_iff]; exact hcov i
    have hc := card_biUnion (s := (univ : Finset (Fin 5))) (t := S) (fun a _ b _ h => hdisj a b h)
    rw [← hun, card_univ, Fintype.card_fin] at hc; exact hc.symm
  have hoff_add : ∀ k : Fin 5, off k + (S k).card ≤ 6 := fun k => by
    have hsub : insert k (univ.filter (· < k)) ⊆ (univ : Finset (Fin 5)) := subset_univ _
    have hnot : k ∉ univ.filter (· < k) := by simp
    have hle := sum_le_sum_of_subset (f := fun j => (S j).card) hsub
    rw [sum_insert hnot, hsum] at hle; change (S k).card + off k ≤ 6 at hle; omega
  have hoff_mono : ∀ a b : Fin 5, a < b → off a + (S a).card ≤ off b := fun a b hab => by
    have hsub : insert a (univ.filter (· < a)) ⊆ univ.filter (· < b) := fun j hj => by
      rcases mem_insert.mp hj with rfl | hj'
      · exact mem_filter.mpr ⟨mem_univ _, hab⟩
      · exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hj').2 hab⟩
    have hnot : a ∉ univ.filter (· < a) := by simp
    have hle := sum_le_sum_of_subset (f := fun j => (S j).card) hsub
    rw [sum_insert hnot] at hle; change (S a).card + off a ≤ off b at hle; omega
  choose kOf hkOf using hcov
  have hkOf_uniq : ∀ (i : Fin 6) (k : Fin 5), i ∈ S k → kOf i = k := fun i k hik => by
    by_contra hne
    exact disjoint_left.mp (hdisj (kOf i) k hne) (hkOf i) hik
  let e : ∀ k : Fin 5, ↑(S k) ≃ Fin (S k).card := fun k => equivFin (S k)
  let toFin : Fin 6 → Fin 6 := fun i =>
    ⟨off (kOf i) + (e (kOf i) ⟨i, hkOf i⟩).val,
     by have h1 := (e (kOf i) ⟨i, hkOf i⟩).isLt; have h2 := hoff_add (kOf i); omega⟩
  have hinj : Function.Injective toFin := fun i j hij => by
    have hv : (toFin i).val = (toFin j).val := congrArg Fin.val hij
    simp only [toFin] at hv
    by_cases hk : kOf i = kOf j
    · have heq_val : ∀ {k1 k2 : Fin 5} (he : k1 = k2) (hi1 : i ∈ S k1) (hj1 : j ∈ S k2),
          off k1 + (e k1 ⟨i, hi1⟩).val = off k2 + (e k2 ⟨j, hj1⟩).val → i = j := by
        rintro k1 _ rfl hi1 hj1 hvv
        have h1 : (e k1 ⟨i, hi1⟩).val = (e k1 ⟨j, hj1⟩).val := by omega
        exact congrArg Subtype.val ((e k1).injective (Fin.ext h1))
      exact heq_val hk (hkOf i) (hkOf j) hv
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
      · have h1 := hoff_mono (kOf i) (kOf j) hlt
        have h2 := (e (kOf i) ⟨i, hkOf i⟩).isLt; omega
      · have h1 := hoff_mono (kOf j) (kOf i) hgt
        have h2 := (e (kOf j) ⟨j, hkOf j⟩).isLt; omega
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective toFin (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, fun k i => ?_⟩
  change i ∈ S k ↔ off k ≤ (toFin i).val ∧ (toFin i).val < off k + (S k).card
  simp only [toFin]
  constructor
  · intro hik
    have heq := hkOf_uniq i k hik
    have hlt_k : ∀ {k1 : Fin 5}, k1 = k → ∀ (hi1 : i ∈ S k1),
        off k1 ≤ off k1 + (e k1 ⟨i, hi1⟩).val ∧ off k1 + (e k1 ⟨i, hi1⟩).val < off k1 + (S k1).card := by
      rintro k1 _ hi1; have := (e k1 ⟨i, hi1⟩).isLt; omega
    simpa only [heq] using hlt_k heq (hkOf i)
  · intro ⟨hlo, hhi⟩
    have heq : kOf i = k := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 := hoff_mono (kOf i) k hlt; have h2 := (e (kOf i) ⟨i, hkOf i⟩).isLt; omega
      · have h1 := hoff_mono k (kOf i) hgt; omega
    exact heq ▸ hkOf i

private lemma exists_color_perm3 (A B C : Finset (Fin 6))
    (hAB : Disjoint A B) (hBC : Disjoint B C) :
    ∃ σ : Equiv.Perm (Fin 6),
      (∀ i : Fin 6, i ∈ A ↔ (σ i).val < A.card) ∧
      (∀ i : Fin 6, i ∈ B ↔ A.card ≤ (σ i).val ∧ (σ i).val < A.card + B.card) ∧
      (∀ i : Fin 6, i ∈ C ↔
        (σ i).val < (A ∩ C).card ∨
        (A.card + B.card ≤ (σ i).val ∧ (σ i).val < A.card + B.card + (C \ A).card)) := by
  let S : Fin 5 → Finset (Fin 6)
    | 0 => A ∩ C
    | 1 => A \ C
    | 2 => B
    | 3 => C \ A
    | 4 => univ \ (A ∪ B ∪ C)
  have hdisj : ∀ a b : Fin 5, a ≠ b → Disjoint (S a) (S b) := fun a b hab => by
    rw [disjoint_left]
    intro i hia hib
    have hAB' : i ∈ A → i ∉ B := fun h => disjoint_left.mp hAB h
    have hBC' : i ∈ B → i ∉ C := fun h => disjoint_left.mp hBC h
    fin_cases a <;> fin_cases b
    all_goals try exact hab rfl
    all_goals simp only [S, mem_inter, mem_sdiff, mem_union, mem_univ, true_and] at hia hib
    all_goals tauto
  have hcov : ∀ i : Fin 6, ∃ k : Fin 5, i ∈ S k := fun i => by
    by_cases hA : i ∈ A
    · by_cases hC : i ∈ C
      · exact ⟨0, mem_inter.mpr ⟨hA, hC⟩⟩
      · exact ⟨1, mem_sdiff.mpr ⟨hA, hC⟩⟩
    · by_cases hB : i ∈ B
      · exact ⟨2, hB⟩
      · by_cases hC : i ∈ C
        · exact ⟨3, mem_sdiff.mpr ⟨hC, hA⟩⟩
        · exact ⟨4, mem_sdiff.mpr ⟨mem_univ _, by simp [hA, hB, hC]⟩⟩
  obtain ⟨σ, hσ⟩ := exists_perm_of_5_blocks S hdisj hcov
  have hA_split : (A ∩ C).card + (A \ C).card = A.card := card_inter_add_card_sdiff A C
  have hoff0 : (∑ j ∈ univ.filter (· < (0 : Fin 5)), (S j).card) = 0 := by
    have : (univ.filter (· < (0 : Fin 5))) = ∅ := by decide
    rw [this, sum_empty]
  have hoff1 : (∑ j ∈ univ.filter (· < (1 : Fin 5)), (S j).card) = (A ∩ C).card := by
    have : (univ.filter (· < (1 : Fin 5))) = {0} := by decide
    rw [this, sum_singleton]
  have hoff2 : (∑ j ∈ univ.filter (· < (2 : Fin 5)), (S j).card) = A.card := by
    have : (univ.filter (· < (2 : Fin 5))) = {0, 1} := by decide
    rw [this, sum_pair (by decide)]; exact hA_split
  have hoff3 : (∑ j ∈ univ.filter (· < (3 : Fin 5)), (S j).card) = A.card + B.card := by
    have : (univ.filter (· < (3 : Fin 5))) = {0, 1, 2} := by decide
    rw [this, sum_insert (by decide), sum_pair (by decide)]; change (A ∩ C).card + ((A \ C).card + B.card) = _; omega
  have h0 := hσ 0; have h1 := hσ 1; have h2 := hσ 2; have h3 := hσ 3
  dsimp only [S] at h0 h1 h2 h3
  rw [hoff0] at h0; rw [hoff1] at h1; rw [hoff2] at h2; rw [hoff3] at h3
  refine ⟨σ, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · constructor
    · intro hiA
      by_cases hiC : i ∈ C
      · have := (h0 i).mp (mem_inter.mpr ⟨hiA, hiC⟩); omega
      · have := (h1 i).mp (mem_sdiff.mpr ⟨hiA, hiC⟩); omega
    · intro hlt
      by_cases hlt0 : (σ i).val < (A ∩ C).card
      · exact (mem_inter.mp ((h0 i).mpr ⟨Nat.zero_le _, by omega⟩)).1
      · exact (mem_sdiff.mp ((h1 i).mpr ⟨by omega, by omega⟩)).1
  · exact h2 i
  · constructor
    · intro hiC
      by_cases hiA : i ∈ A
      · left; have := (h0 i).mp (mem_inter.mpr ⟨hiA, hiC⟩); omega
      · right; exact (h3 i).mp (mem_sdiff.mpr ⟨hiC, hiA⟩)
    · rintro (hlt | hrange)
      · exact (mem_inter.mp ((h0 i).mpr ⟨Nat.zero_le _, by omega⟩)).2
      · exact (mem_sdiff.mp ((h3 i).mpr hrange)).1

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

/- Small finite Fin 6 helper lemmas proved outside no_C6 -/

private lemma mem_NE6_iff : ∀ a b : Fin 6,
    (a < b ∧ ¬ ((a.val + 1) % 6 = b.val ∨ (b.val + 1) % 6 = a.val)) ↔
    (a, b) ∈ ({(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 5)} :
      Finset (Fin 6 × Fin 6)) := by decide

private lemma adj6_iff_prev_next : ∀ a b : Fin 6,
    ((a.val + 1) % 6 = b.val ∨ (b.val + 1) % 6 = a.val) ↔ (b = next6 a ∨ b = prev6 a) := by decide

private lemma next6_ne_prev6 : ∀ v : Fin 6, next6 v ≠ prev6 v := by decide

private lemma nonadj6_list : ∀ v w : Fin 6,
    w ≠ v → w ≠ prev6 v → w ≠ next6 v →
    match v with
    | 0 => w = 2 ∨ w = 3 ∨ w = 4
    | 1 => w = 3 ∨ w = 4 ∨ w = 5
    | 2 => w = 0 ∨ w = 4 ∨ w = 5
    | 3 => w = 0 ∨ w = 1 ∨ w = 5
    | 4 => w = 0 ∨ w = 1 ∨ w = 2
    | 5 => w = 1 ∨ w = 2 ∨ w = 3 := by
  intro v w h1 h2 h3; fin_cases v <;> fin_cases w <;> simp_all [prev6, next6]

private lemma hget_upd6 {α : Type} (xs : α × α × α × α × α × α) (i j : Fin 6) (g : α → α) :
    get6 (upd6 xs i g) j = if j = i then g (get6 xs j) else get6 xs j := by
  fin_cases i <;> fin_cases j <;> simp [get6, upd6]

private lemma ble_false_lt {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  have hne : ¬ (a ≤ b) := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
  omega

/- Clean monotonic fold lemma for maxQ6 -/

set_option maxRecDepth 4000 in
private lemma max_fold6 (sc : Bool → Bool → Bool → Bool → Bool → Bool → Nat) (init : Nat)
    (e0 e1 e2 e3 e4 e5 : Bool) :
    let go b0 b1 b2 b3 b4 b5 acc := Nat.max acc (sc b0 b1 b2 b3 b4 b5)
    let go5 b0 b1 b2 b3 b4 a := go b0 b1 b2 b3 b4 true (go b0 b1 b2 b3 b4 false a)
    let go4 b0 b1 b2 b3 a := go5 b0 b1 b2 b3 true (go5 b0 b1 b2 b3 false a)
    let go3 b0 b1 b2 a := go4 b0 b1 b2 true (go4 b0 b1 b2 false a)
    let go2 b0 b1 a := go3 b0 b1 true (go3 b0 b1 false a)
    let go1 b0 a := go2 b0 true (go2 b0 false a)
    sc e0 e1 e2 e3 e4 e5 ≤ go1 true (go1 false init) := by
  have h5_mono : ∀ b0 b1 b2 b3 b4 a1 a2, a1 ≤ a2 →
      Nat.max (Nat.max a1 (sc b0 b1 b2 b3 b4 false)) (sc b0 b1 b2 b3 b4 true) ≤
      Nat.max (Nat.max a2 (sc b0 b1 b2 b3 b4 false)) (sc b0 b1 b2 b3 b4 true) :=
    fun _ _ _ _ _ _ _ h =>
      Nat.max_le.mpr ⟨le_trans (Nat.max_le.mpr ⟨le_trans h (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)
        (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  have h5_ge : ∀ b0 b1 b2 b3 b4 a, a ≤ Nat.max (Nat.max a (sc b0 b1 b2 b3 b4 false)) (sc b0 b1 b2 b3 b4 true) :=
    fun _ _ _ _ _ _ => le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have h5_sc : ∀ b0 b1 b2 b3 b4 b5 a, sc b0 b1 b2 b3 b4 b5 ≤
      Nat.max (Nat.max a (sc b0 b1 b2 b3 b4 false)) (sc b0 b1 b2 b3 b4 true) := fun _ _ _ _ _ b5 _ => by
    cases b5
    · exact le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _
  have lift : ∀ {α : Type} (f : α → Bool → Nat → Nat) (target : α → Bool → Nat),
      (∀ x b a1 a2, a1 ≤ a2 → f x b a1 ≤ f x b a2) →
      (∀ x b a, a ≤ f x b a) →
      (∀ x b a, target x b ≤ f x b a) →
      (∀ x a1 a2, a1 ≤ a2 → f x true (f x false a1) ≤ f x true (f x false a2)) ∧
      (∀ x a, a ≤ f x true (f x false a)) ∧
      (∀ x b a, target x b ≤ f x true (f x false a)) :=
    fun f target hmo hge htg =>
      ⟨fun x _ _ h => hmo x true _ _ (hmo x false _ _ h),
       fun x a => le_trans (hge x false a) (hge x true _),
       fun x b a => by
         cases b
         · exact le_trans (htg x false a) (hge x true _)
         · exact htg x true _⟩
  obtain ⟨h4_mono, h4_ge, h4_sc⟩ := lift (fun (p : Bool × Bool × Bool × Bool) b4 a =>
      Nat.max (Nat.max a (sc p.1 p.2.1 p.2.2.1 p.2.2.2 b4 false)) (sc p.1 p.2.1 p.2.2.1 p.2.2.2 b4 true))
    (fun p b4 => sc p.1 p.2.1 p.2.2.1 p.2.2.2 b4 e5)
    (fun p b4 _ _ h => h5_mono p.1 p.2.1 p.2.2.1 p.2.2.2 b4 _ _ h)
    (fun p b4 a => h5_ge p.1 p.2.1 p.2.2.1 p.2.2.2 b4 a)
    (fun p b4 a => h5_sc p.1 p.2.1 p.2.2.1 p.2.2.2 b4 e5 a)
  obtain ⟨h3_mono, h3_ge, h3_sc⟩ := lift (fun (p : Bool × Bool × Bool) b3 a =>
      let g b4 x := Nat.max (Nat.max x (sc p.1 p.2.1 p.2.2 b3 b4 false)) (sc p.1 p.2.1 p.2.2 b3 b4 true)
      g true (g false a))
    (fun p b3 => sc p.1 p.2.1 p.2.2 b3 e4 e5)
    (fun p b3 _ _ h => h4_mono (p.1, p.2.1, p.2.2, b3) _ _ h)
    (fun p b3 a => h4_ge (p.1, p.2.1, p.2.2, b3) a)
    (fun p b3 a => h4_sc (p.1, p.2.1, p.2.2, b3) e4 a)
  obtain ⟨h2_mono, h2_ge, h2_sc⟩ := lift (fun (p : Bool × Bool) b2 a =>
      let g4 b3 x :=
        let g5 b4 y := Nat.max (Nat.max y (sc p.1 p.2 b2 b3 b4 false)) (sc p.1 p.2 b2 b3 b4 true)
        g5 true (g5 false x)
      g4 true (g4 false a))
    (fun p b2 => sc p.1 p.2 b2 e3 e4 e5)
    (fun p b2 _ _ h => h3_mono (p.1, p.2, b2) _ _ h)
    (fun p b2 a => h3_ge (p.1, p.2, b2) a)
    (fun p b2 a => h3_sc (p.1, p.2, b2) e3 a)
  obtain ⟨h1_mono, h1_ge, h1_sc⟩ := lift (fun (b0 : Bool) b1 a =>
      let g3 b2 x :=
        let g4 b3 y :=
          let g5 b4 z := Nat.max (Nat.max z (sc b0 b1 b2 b3 b4 false)) (sc b0 b1 b2 b3 b4 true)
          g5 true (g5 false y)
        g4 true (g4 false x)
      g3 true (g3 false a))
    (fun b0 b1 => sc b0 b1 e2 e3 e4 e5)
    (fun b0 b1 _ _ h => h2_mono (b0, b1) _ _ h)
    (fun b0 b1 a => h2_ge (b0, b1) a)
    (fun b0 b1 a => h2_sc (b0, b1) e2 a)
  obtain ⟨_, _, h0_sc⟩ := lift (fun (_ : Unit) b0 a =>
      let g2 b1 x :=
        let g3 b2 y :=
          let g4 b3 z :=
            let g5 b4 w := Nat.max (Nat.max w (sc b0 b1 b2 b3 b4 false)) (sc b0 b1 b2 b3 b4 true)
            g5 true (g5 false z)
          g4 true (g4 false y)
        g3 true (g3 false x)
      g2 true (g2 false a))
    (fun _ b0 => sc b0 e1 e2 e3 e4 e5)
    (fun _ b0 _ _ h => h1_mono b0 _ _ h)
    (fun _ b0 a => h1_ge b0 a)
    (fun _ b0 a => h1_sc b0 e1 a)
  exact h0_sc () e0 init

set_option maxRecDepth 2000 in
private lemma scoreE6_le_maxQ6 (fs : F6) (e : M6) :
    let (f0, f1, f2, f3, f4, f5) := fs
    let uAllPop := (((f0.or f1).or (f2.or f3)).or (f4.or f5)).pop
    let p3 (m : M6) : M6 := if Nat.ble 3 m.pop then m else M6.zero
    let b1_0 := (p3 f5).or (p3 f1); let b1_1 := (p3 f0).or (p3 f2)
    let b1_2 := (p3 f1).or (p3 f3); let b1_3 := (p3 f2).or (p3 f4)
    let b1_4 := (p3 f3).or (p3 f5); let b1_5 := (p3 f4).or (p3 f0)
    scoreE6 f0 f1 f2 f3 f4 f5 b1_0 b1_1 b1_2 b1_3 b1_4 b1_5 uAllPop
      e.b0 e.b1 e.b2 e.b3 e.b4 e.b5 ≤ maxQ6 fs := by
  rcases fs with ⟨f0, f1, f2, f3, f4, f5⟩
  rcases e with ⟨e0, e1, e2, e3, e4, e5⟩
  exact max_fold6 (scoreE6 f0 f1 f2 f3 f4 f5 _ _ _ _ _ _ _) 13 e0 e1 e2 e3 e4 e5

private lemma scoreE6_ge13 (f0 f1 f2 f3 f4 f5 b1_0 b1_1 b1_2 b1_3 b1_4 b1_5 : M6) (uA : Nat)
    (e0 e1 e2 e3 e4 e5 : Bool) :
    13 ≤ scoreE6 f0 f1 f2 f3 f4 f5 b1_0 b1_1 b1_2 b1_3 b1_4 b1_5 uA e0 e1 e2 e3 e4 e5 := by
  unfold scoreE6
  extract_lets s m0 m1 m2 m3 m4 m5 u01 u23 u45 uE b0 uX0 uX1 uX2 uX3 uX4 uX5 step r t2 b2 t1_raw t1
  have h0 : 13 ≤ b0 := by dsimp only [b0]; split_ifs <;> decide
  have h2 : b0 ≤ b2 := by dsimp only [b2]; split_ifs; exact Nat.le_max_left _ _; exact le_rfl
  split_ifs
  · exact le_rfl
  · exact le_trans (le_trans h0 h2) (Nat.le_max_left _ _)
  · exact le_trans h0 h2

private lemma step_eq_aux (uE : M6) (ev : Bool) (fv fl fr ul ur b1v : M6) (acc : Nat × M6 × Nat × M6) :
    (if ev then acc
     else
       let vt2 := ((fl.or fr).diff fv).diff ((fl.and ul).or (fr.and ur))
       let vt1 := vt2.diff b1v
       let uvPop := (uE.or fv).pop
       let (t2k, t2c, t1k, t1c) := acc
       let (t2k', t2c') := if vt2.nonempty && Nat.ble uvPop 4 then (t2k + 1, t2c.or vt2) else (t2k, t2c)
       let (t1k', t1c') := if vt1.nonempty && Nat.ble uvPop 5 then (t1k + 1, t1c.or vt1) else (t1k, t1c)
       (t2k', t2c', t1k', t1c')) =
    (let vt2 := ((fl.or fr).diff fv).diff ((fl.and ul).or (fr.and ur))
     let vt1 := vt2.diff b1v
     let uvPop := (uE.or fv).pop
     let ok2 := !ev && vt2.nonempty && Nat.ble uvPop 4
     let ok1 := !ev && vt1.nonempty && Nat.ble uvPop 5
     (acc.1 + bNat ok2, if ok2 then acc.2.1.or vt2 else acc.2.1,
      acc.2.2.1 + bNat ok1, if ok1 then acc.2.2.2.or vt1 else acc.2.2.2)) := by
  rcases acc with ⟨t2k, t2c, t1k, t1c⟩
  cases ev
  · dsimp only
    generalize (((fl.or fr).diff fv).diff ((fl.and ul).or (fr.and ur))).nonempty = b2a
    generalize Nat.ble (uE.or fv).pop 4 = b2b
    generalize ((((fl.or fr).diff fv).diff ((fl.and ul).or (fr.and ur))).diff b1v).nonempty = b1a
    generalize Nat.ble (uE.or fv).pop 5 = b1b
    cases b2a <;> cases b2b <;> cases b1a <;> cases b1b <;> rfl
  · rfl

private def orIf (b : Bool) (a c : M6) : M6 := if b then a.or c else a

private lemma orIf_get (b : Bool) (a c : M6) (i : Fin 6) :
    (orIf b a c).get i = (a.get i || (b && c.get i)) := by
  unfold orIf; cases b <;> simp [m6_get_or]

private lemma scoreE6_ge_bounds (f0 f1 f2 f3 f4 f5 b1_0 b1_1 b1_2 b1_3 b1_4 b1_5 : M6) (uA : Nat)
    (e0 e1 e2 e3 e4 e5 : Bool) (k : Nat)
    (hs6 : Nat.ble 6 (bNat e0 + bNat e1 + bNat e2 + bNat e3 + bNat e4 + bNat e5) = false) :
    (let s := bNat e0 + bNat e1 + bNat e2 + bNat e3 + bNat e4 + bNat e5
     let m0 := if e0 then f0 else M6.zero
     let m1 := if e1 then f1 else M6.zero
     let m2 := if e2 then f2 else M6.zero
     let m3 := if e3 then f3 else M6.zero
     let m4 := if e4 then f4 else M6.zero
     let m5 := if e5 then f5 else M6.zero
     let u01 := m0.or m1; let u23 := m2.or m3; let u45 := m4.or m5
     let uE := (u01.or u23).or u45
     let b0 := if Nat.ble 3 s && Nat.ble uE.pop 4 then 14 else 13
     let uX0 := (m1.or u23).or u45; let uX1 := (m0.or u23).or u45
     let uX2 := (u01.or m3).or u45; let uX3 := (u01.or m2).or u45
     let uX4 := (u01.or u23).or m5; let uX5 := (u01.or u23).or m4
     let vt2 (fv fl fr ul ur : M6) := ((fl.or fr).diff fv).diff ((fl.and ul).or (fr.and ur))
     let vt1 (fv fl fr ul ur b1v : M6) := (vt2 fv fl fr ul ur).diff b1v
     let ok2 (ev : Bool) (fv fl fr ul ur : M6) := !ev && (vt2 fv fl fr ul ur).nonempty && Nat.ble (uE.or fv).pop 4
     let ok1 (ev : Bool) (fv fl fr ul ur b1v : M6) := !ev && (vt1 fv fl fr ul ur b1v).nonempty && Nat.ble (uE.or fv).pop 5
     let r1 := 0 + bNat (ok2 e0 f0 f5 f1 uX5 uX1) + bNat (ok2 e1 f1 f0 f2 uX0 uX2) +
               bNat (ok2 e2 f2 f1 f3 uX1 uX3) + bNat (ok2 e3 f3 f2 f4 uX2 uX4) +
               bNat (ok2 e4 f4 f3 f5 uX3 uX5) + bNat (ok2 e5 f5 f4 f0 uX4 uX0)
     let r2 :=
       orIf (ok2 e5 f5 f4 f0 uX4 uX0)
         (orIf (ok2 e4 f4 f3 f5 uX3 uX5)
           (orIf (ok2 e3 f3 f2 f4 uX2 uX4)
             (orIf (ok2 e2 f2 f1 f3 uX1 uX3)
               (orIf (ok2 e1 f1 f0 f2 uX0 uX2)
                 (orIf (ok2 e0 f0 f5 f1 uX5 uX1) M6.zero (vt2 f0 f5 f1 uX5 uX1))
                 (vt2 f1 f0 f2 uX0 uX2))
               (vt2 f2 f1 f3 uX1 uX3))
             (vt2 f3 f2 f4 uX2 uX4))
           (vt2 f4 f3 f5 uX3 uX5))
         (vt2 f5 f4 f0 uX4 uX0)
     let r3 := 0 + bNat (ok1 e0 f0 f5 f1 uX5 uX1 b1_0) + bNat (ok1 e1 f1 f0 f2 uX0 uX2 b1_1) +
               bNat (ok1 e2 f2 f1 f3 uX1 uX3 b1_2) + bNat (ok1 e3 f3 f2 f4 uX2 uX4 b1_3) +
               bNat (ok1 e4 f4 f3 f5 uX3 uX5 b1_4) + bNat (ok1 e5 f5 f4 f0 uX4 uX0 b1_5)
     let r4 :=
       orIf (ok1 e5 f5 f4 f0 uX4 uX0 b1_5)
         (orIf (ok1 e4 f4 f3 f5 uX3 uX5 b1_4)
           (orIf (ok1 e3 f3 f2 f4 uX2 uX4 b1_3)
             (orIf (ok1 e2 f2 f1 f3 uX1 uX3 b1_2)
               (orIf (ok1 e1 f1 f0 f2 uX0 uX2 b1_1)
                 (orIf (ok1 e0 f0 f5 f1 uX5 uX1 b1_0) M6.zero (vt1 f0 f5 f1 uX5 uX1 b1_0))
                 (vt1 f1 f0 f2 uX0 uX2 b1_1))
               (vt1 f2 f1 f3 uX1 uX3 b1_2))
             (vt1 f3 f2 f4 uX2 uX4 b1_3))
           (vt1 f4 f3 f5 uX3 uX5 b1_4))
         (vt1 f5 f4 f0 uX4 uX0 b1_5)
     let t2 := Nat.min 2 (Nat.min r1 r2.pop)
     let b2 := if Nat.ble 1 t2 then Nat.max b0 (2 * s + 4 + 3 * t2) else b0
     let t1_raw := Nat.min 4 (Nat.min r3 r4.pop)
     let t1 := if s + t1_raw == 6 && Nat.ble 6 uA then t1_raw - 1 else t1_raw
     k ≤ if Nat.ble 1 t1 then Nat.max b2 (2 * s + 2 + 3 * t1) else b2) →
    k ≤ scoreE6 f0 f1 f2 f3 f4 f5 b1_0 b1_1 b1_2 b1_3 b1_4 b1_5 uA e0 e1 e2 e3 e4 e5 := by
  intro hk
  unfold scoreE6
  extract_lets s m0 m1 m2 m3 m4 m5 u01 u23 u45 uE b0 uX0 uX1 uX2 uX3 uX4 uX5 step r t2 b2 t1_raw t1
  rw [if_neg (by dsimp only [s]; rw [hs6]; decide)]
  have hr : r =
      (let vt2 (fv fl fr ul ur : M6) := ((fl.or fr).diff fv).diff ((fl.and ul).or (fr.and ur))
       let vt1 (fv fl fr ul ur b1v : M6) := (vt2 fv fl fr ul ur).diff b1v
       let ok2 (ev : Bool) (fv fl fr ul ur : M6) := !ev && (vt2 fv fl fr ul ur).nonempty && Nat.ble (uE.or fv).pop 4
       let ok1 (ev : Bool) (fv fl fr ul ur b1v : M6) := !ev && (vt1 fv fl fr ul ur b1v).nonempty && Nat.ble (uE.or fv).pop 5
       (0 + bNat (ok2 e0 f0 f5 f1 uX5 uX1) + bNat (ok2 e1 f1 f0 f2 uX0 uX2) +
            bNat (ok2 e2 f2 f1 f3 uX1 uX3) + bNat (ok2 e3 f3 f2 f4 uX2 uX4) +
            bNat (ok2 e4 f4 f3 f5 uX3 uX5) + bNat (ok2 e5 f5 f4 f0 uX4 uX0),
        orIf (ok2 e5 f5 f4 f0 uX4 uX0)
          (orIf (ok2 e4 f4 f3 f5 uX3 uX5)
            (orIf (ok2 e3 f3 f2 f4 uX2 uX4)
              (orIf (ok2 e2 f2 f1 f3 uX1 uX3)
                (orIf (ok2 e1 f1 f0 f2 uX0 uX2)
                  (orIf (ok2 e0 f0 f5 f1 uX5 uX1) M6.zero (vt2 f0 f5 f1 uX5 uX1))
                  (vt2 f1 f0 f2 uX0 uX2))
                (vt2 f2 f1 f3 uX1 uX3))
              (vt2 f3 f2 f4 uX2 uX4))
            (vt2 f4 f3 f5 uX3 uX5))
          (vt2 f5 f4 f0 uX4 uX0),
        0 + bNat (ok1 e0 f0 f5 f1 uX5 uX1 b1_0) + bNat (ok1 e1 f1 f0 f2 uX0 uX2 b1_1) +
            bNat (ok1 e2 f2 f1 f3 uX1 uX3 b1_2) + bNat (ok1 e3 f3 f2 f4 uX2 uX4 b1_3) +
            bNat (ok1 e4 f4 f3 f5 uX3 uX5 b1_4) + bNat (ok1 e5 f5 f4 f0 uX4 uX0 b1_5),
        orIf (ok1 e5 f5 f4 f0 uX4 uX0 b1_5)
          (orIf (ok1 e4 f4 f3 f5 uX3 uX5 b1_4)
            (orIf (ok1 e3 f3 f2 f4 uX2 uX4 b1_3)
              (orIf (ok1 e2 f2 f1 f3 uX1 uX3 b1_2)
                (orIf (ok1 e1 f1 f0 f2 uX0 uX2 b1_1)
                  (orIf (ok1 e0 f0 f5 f1 uX5 uX1 b1_0) M6.zero (vt1 f0 f5 f1 uX5 uX1 b1_0))
                  (vt1 f1 f0 f2 uX0 uX2 b1_1))
                (vt1 f2 f1 f3 uX1 uX3 b1_2))
              (vt1 f3 f2 f4 uX2 uX4 b1_3))
            (vt1 f4 f3 f5 uX3 uX5 b1_4))
          (vt1 f5 f4 f0 uX4 uX0 b1_5))) := by
    dsimp only [r, step, orIf]
    rw [step_eq_aux, step_eq_aux, step_eq_aux, step_eq_aux, step_eq_aux, step_eq_aux]
  have h1 := congrArg Prod.fst hr
  have h2 := congrArg (fun x => x.2.1) hr
  have h3 := congrArg (fun x => x.2.2.1) hr
  have h4 := congrArg (fun x => x.2.2.2) hr
  dsimp only [t1, t1_raw, b2, t2] at hk ⊢
  simp only [h1, h2, h3, h4]
  exact hk

/- Valid mask soundness for distance-2 and opposite non-edges -/

private lemma vmDist2_get_true {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (hmin : ∀ M, Compat6 T c M → score6 T N ≤ score6 T M)
    {f : Fin 6 → Pt} (hinj : Function.Injective f) (hB : ∀ v, f v ∈ B6 T N)
    (_hfE : ∀ v, ({f v, f (next6 v)} : Blk) ∈ E6 T N)
    {a b l m r : Fin 6}
    (hla : ({f l, f a} : Blk) ∈ E6 T N) (hma : ({f m, f a} : Blk) ∈ E6 T N)
    (hbm : ({f b, f m} : Blk) ∈ E6 T N) (hbr : ({f b, f r} : Blk) ∈ E6 T N)
    (hlm : l ≠ m) (hlr : l ≠ r) (hmr : m ≠ r)
    {i : Fin 6} (habNi : ({f a, f b} : Blk) ∈ N i) :
    let fm v := m6Of (freeCols c N (f v))
    (vmDist2 (fm a) (fm b) (fm l) (fm m) (fm r)).get i = true := by
  dsimp only [vmDist2]
  have hnot_a : (m6Of (freeCols c N (f a))).get i = false := by
    cases h : (m6Of (freeCols c N (f a))).get i; rfl
    exact absurd (mem_union_right _ (mem_nCols_iff.mpr ⟨{f a, f b}, habNi, by simp⟩))
      (mem_sdiff.mp ((m6Of_get_true _ _).mp h)).2
  have hnot_b : (m6Of (freeCols c N (f b))).get i = false := by
    cases h : (m6Of (freeCols c N (f b))).get i; rfl
    exact absurd (mem_union_right _ (mem_nCols_iff.mpr ⟨{f a, f b}, habNi, by simp⟩))
      (mem_sdiff.mp ((m6Of_get_true _ _).mp h)).2
  have hM2 : ∀ u, (({f u, f a} : Blk) ∈ E6 T N ∨ ({f u, f b} : Blk) ∈ E6 T N) →
      (m6Of (freeCols c N (f u))).get i = true →
      (m6Of (freeCols c N (f a))).disj (m6Of (freeCols c N (f b))) = true := fun u hu hiu => by
    refine (m6Of_disj _ _).mpr ?_
    rcases hu with hua | hub
    · exact min_M2 hN hmin hua ((m6Of_get_true _ _).mp hiu) habNi
    · exact (min_M2 hN hmin hub ((m6Of_get_true _ _).mp hiu) (pair_comm (f a) (f b) ▸ habNi)).symm
  have hM4 : ∀ u x, u ≠ x → ({f u, f a} : Blk) ∈ E6 T N → ({f b, f x} : Blk) ∈ E6 T N →
      ((m6Of (freeCols c N (f u))).get i && (m6Of (freeCols c N (f x))).get i) = false := fun u x hne hua hbx => by
    cases h1 : (m6Of (freeCols c N (f u))).get i; rfl
    cases h2 : (m6Of (freeCols c N (f x))).get i; rfl
    have hu6 : 6 ≤ dE T N (f u) := by have := (mem_filter.mp (hB u)).2; omega
    exact absurd (min_M4 hN hmin hu6 (fun h => hne (hinj h)) hua hbx
      ((m6Of_get_true _ _).mp h1) ((m6Of_get_true _ _).mp h2) habNi) id
  have hbad0 : ((m6Of (freeCols c N (f a))).or (m6Of (freeCols c N (f b)))).get i = false := by
    rw [m6_get_or, hnot_a, hnot_b]; rfl
  have hbadM2 : (if (m6Of (freeCols c N (f a))).disj (m6Of (freeCols c N (f b))) = true then M6.zero
      else ((m6Of (freeCols c N (f l))).or (m6Of (freeCols c N (f m)))).or (m6Of (freeCols c N (f r)))).get i = false := by
    cases hd : (m6Of (freeCols c N (f a))).disj (m6Of (freeCols c N (f b)))
    · simp only [Bool.false_eq_true, ↓reduceIte, m6_get_or]
      have hl0 : (m6Of (freeCols c N (f l))).get i = false := by
        cases h : (m6Of (freeCols c N (f l))).get i; rfl
        rw [hM2 l (Or.inl hla) h] at hd; cases hd
      have hm0 : (m6Of (freeCols c N (f m))).get i = false := by
        cases h : (m6Of (freeCols c N (f m))).get i; rfl
        rw [hM2 m (Or.inl hma) h] at hd; cases hd
      have hr0 : (m6Of (freeCols c N (f r))).get i = false := by
        cases h : (m6Of (freeCols c N (f r))).get i; rfl
        rw [hM2 r (Or.inr (pair_comm (f b) (f r) ▸ hbr)) h] at hd; cases hd
      rw [hl0, hm0, hr0]; rfl
    · simp only [↓reduceIte]; fin_cases i <;> rfl
  have hbadM4 : (((m6Of (freeCols c N (f l))).and ((m6Of (freeCols c N (f m))).or (m6Of (freeCols c N (f r))))).or
      ((m6Of (freeCols c N (f m))).and (m6Of (freeCols c N (f r))))).get i = false := by
    rw [m6_get_or, m6_get_and, m6_get_or, m6_get_and]
    have h1 := hM4 l m hlm hla hbm
    have h2 := hM4 l r hlr hla hbr
    have h3 := hM4 m r hmr hma hbr
    cases hfl : (m6Of (freeCols c N (f l))).get i <;>
    cases hfm : (m6Of (freeCols c N (f m))).get i <;>
    cases hfr : (m6Of (freeCols c N (f r))).get i <;>
    simp [hfl, hfm, hfr] at h1 h2 h3 ⊢
  rw [m6_get_compl, m6_get_or, m6_get_or, hbad0, hbadM2, hbadM4]; rfl

private lemma vmOpp_get_true {T : Spc} {c : ↑T → Fin 6} {N : Fin 6 → Spc}
    (hN : Compat6 T c N) (hmin : ∀ M, Compat6 T c M → score6 T N ≤ score6 T M)
    {f : Fin 6 → Pt} (hinj : Function.Injective f) (hB : ∀ v, f v ∈ B6 T N)
    {a b a1 a2 b1 b2 : Fin 6}
    (ha1 : ({f a1, f a} : Blk) ∈ E6 T N) (ha2 : ({f a2, f a} : Blk) ∈ E6 T N)
    (hb1 : ({f b, f b1} : Blk) ∈ E6 T N) (hb2 : ({f b, f b2} : Blk) ∈ E6 T N)
    (h11 : a1 ≠ b1) (h12 : a1 ≠ b2) (h21 : a2 ≠ b1) (h22 : a2 ≠ b2)
    {i : Fin 6} (habNi : ({f a, f b} : Blk) ∈ N i) :
    let fm v := m6Of (freeCols c N (f v))
    (vmOpp (fm a) (fm b) (fm a1) (fm a2) (fm b1) (fm b2)).get i = true := by
  dsimp only [vmOpp]
  have hnot_a : (m6Of (freeCols c N (f a))).get i = false := by
    cases h : (m6Of (freeCols c N (f a))).get i; rfl
    exact absurd (mem_union_right _ (mem_nCols_iff.mpr ⟨{f a, f b}, habNi, by simp⟩))
      (mem_sdiff.mp ((m6Of_get_true _ _).mp h)).2
  have hnot_b : (m6Of (freeCols c N (f b))).get i = false := by
    cases h : (m6Of (freeCols c N (f b))).get i; rfl
    exact absurd (mem_union_right _ (mem_nCols_iff.mpr ⟨{f a, f b}, habNi, by simp⟩))
      (mem_sdiff.mp ((m6Of_get_true _ _).mp h)).2
  have hM2 : ∀ u, (({f u, f a} : Blk) ∈ E6 T N ∨ ({f u, f b} : Blk) ∈ E6 T N) →
      (m6Of (freeCols c N (f u))).get i = true →
      (m6Of (freeCols c N (f a))).disj (m6Of (freeCols c N (f b))) = true := fun u hu hiu => by
    refine (m6Of_disj _ _).mpr ?_
    rcases hu with hua | hub
    · exact min_M2 hN hmin hua ((m6Of_get_true _ _).mp hiu) habNi
    · exact (min_M2 hN hmin hub ((m6Of_get_true _ _).mp hiu) (pair_comm (f a) (f b) ▸ habNi)).symm
  have hM4 : ∀ u x, u ≠ x → ({f u, f a} : Blk) ∈ E6 T N → ({f b, f x} : Blk) ∈ E6 T N →
      ((m6Of (freeCols c N (f u))).get i && (m6Of (freeCols c N (f x))).get i) = false := fun u x hne hua hbx => by
    cases h1 : (m6Of (freeCols c N (f u))).get i; rfl
    cases h2 : (m6Of (freeCols c N (f x))).get i; rfl
    have hu6 : 6 ≤ dE T N (f u) := by have := (mem_filter.mp (hB u)).2; omega
    exact absurd (min_M4 hN hmin hu6 (fun h => hne (hinj h)) hua hbx
      ((m6Of_get_true _ _).mp h1) ((m6Of_get_true _ _).mp h2) habNi) id
  have hbad0 : ((m6Of (freeCols c N (f a))).or (m6Of (freeCols c N (f b)))).get i = false := by
    rw [m6_get_or, hnot_a, hnot_b]; rfl
  have hbadM2 : (if (m6Of (freeCols c N (f a))).disj (m6Of (freeCols c N (f b))) = true then M6.zero
      else ((m6Of (freeCols c N (f a1))).or (m6Of (freeCols c N (f a2)))).or
           ((m6Of (freeCols c N (f b1))).or (m6Of (freeCols c N (f b2))))).get i = false := by
    cases hd : (m6Of (freeCols c N (f a))).disj (m6Of (freeCols c N (f b)))
    · simp only [Bool.false_eq_true, ↓reduceIte, m6_get_or]
      have ha1_0 : (m6Of (freeCols c N (f a1))).get i = false := by
        cases h : (m6Of (freeCols c N (f a1))).get i; rfl; rw [hM2 a1 (Or.inl ha1) h] at hd; cases hd
      have ha2_0 : (m6Of (freeCols c N (f a2))).get i = false := by
        cases h : (m6Of (freeCols c N (f a2))).get i; rfl; rw [hM2 a2 (Or.inl ha2) h] at hd; cases hd
      have hb1_0 : (m6Of (freeCols c N (f b1))).get i = false := by
        cases h : (m6Of (freeCols c N (f b1))).get i; rfl
        rw [hM2 b1 (Or.inr (pair_comm (f b) (f b1) ▸ hb1)) h] at hd; cases hd
      have hb2_0 : (m6Of (freeCols c N (f b2))).get i = false := by
        cases h : (m6Of (freeCols c N (f b2))).get i; rfl
        rw [hM2 b2 (Or.inr (pair_comm (f b) (f b2) ▸ hb2)) h] at hd; cases hd
      rw [ha1_0, ha2_0, hb1_0, hb2_0]; rfl
    · simp only [↓reduceIte]; fin_cases i <;> rfl
  have hbadM4 : (((m6Of (freeCols c N (f a1))).or (m6Of (freeCols c N (f a2)))).and
      ((m6Of (freeCols c N (f b1))).or (m6Of (freeCols c N (f b2))))).get i = false := by
    rw [m6_get_and, m6_get_or, m6_get_or]
    have e11 := hM4 a1 b1 h11 ha1 hb1; have e12 := hM4 a1 b2 h12 ha1 hb2
    have e21 := hM4 a2 b1 h21 ha2 hb1; have e22 := hM4 a2 b2 h22 ha2 hb2
    cases ha1g : (m6Of (freeCols c N (f a1))).get i <;>
    cases ha2g : (m6Of (freeCols c N (f a2))).get i <;>
    cases hb1g : (m6Of (freeCols c N (f b1))).get i <;>
    cases hb2g : (m6Of (freeCols c N (f b2))).get i <;>
    simp [ha1g, ha2g, hb1g, hb2g] at e11 e12 e21 e22 ⊢
  rw [m6_get_compl, m6_get_or, m6_get_or, hbad0, hbadM2, hbadM4]; rfl

/- Standalone Bridge: 2*eC + 2*dT + 3*trigC <= fastMq1 fs -/

private lemma bound_q_fast {T : Spc} (hT : Packing T) {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Fin 6 → Spc} (hN : Compat6 T c N) (hmin : ∀ M, Compat6 T c M → score6 T N ≤ score6 T M)
    (hle6 : ∀ v, dE T N v ≤ 6)
    {f : Fin 6 → Pt} (hinj : Function.Injective f) (hB : ∀ v, f v ∈ B6 T N)
    (hedge : ∀ i j : Fin 6, ({f i, f j} : Blk) ∈ E6 T N ↔ (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val)
    (hshort : ∀ q ∈ B6 T N, (∀ i : Fin 6, q ≠ f i) → (univ.filter fun i : Fin 6 => ({q, f i} : Blk) ∈ E6 T N).card ≤ 1)
    {q : Pt} (hq_notC : ∀ v : Fin 6, q ≠ f v) :
    let F (v : Fin 6) := freeCols c N (f v)
    let fs : F6 := (m6Of (F 0), m6Of (F 1), m6Of (F 2), m6Of (F 3), m6Of (F 4), m6Of (F 5))
    let eC := univ.filter fun v : Fin 6 => ({f v, q} : Blk) ∈ E6 T N
    let trigC := univ.filter fun v : Fin 6 => ∃ i : Fin 6, ({f v, q} : Blk) ∈ N i ∧ (i ∈ F (prev6 v) ∨ i ∈ F (next6 v))
    2 * eC.card + 2 * d T q + 3 * trigC.card ≤ fastMq1 fs := by
  intro F fs eC trigC
  have hF_props : ∀ v : Fin 6, (F v).card = d T (f v) + 1 ∧ 2 * d T (f v) + degN N (f v) = 5 ∧
      (d T (f v) = 1 ∨ d T (f v) = 2) := fun v => by
    have h6 : dE T N (f v) = 6 := (mem_filter.mp (hB v)).2
    have h1 := dE_eq hT hN (f v); have h2 : (F v).card + d T (f v) + degN N (f v) = 6 := card_freeCols hc hN (f v)
    have h3 := Packing.full hT (f v)
    exact ⟨by omega, by omega, by omega⟩
  have hf_prev : ∀ v : Fin 6, ({f v, f (prev6 v)} : Blk) ∈ E6 T N := fun v =>
    (hedge v (prev6 v)).mpr (by fin_cases v <;> decide)
  have hf_next : ∀ v : Fin 6, ({f v, f (next6 v)} : Blk) ∈ E6 T N := fun v =>
    (hedge v (next6 v)).mpr (by fin_cases v <;> decide)
  have hF_disj : ∀ v : Fin 6, Disjoint (F v) (F (next6 v)) := fun v => min_M1 hN hmin (hf_next v)
  have hq_eq := dE_eq hT hN q
  have hFq := card_freeCols hc hN q
  have hqdT1 : 1 ≤ d T q := Packing.full hT q
  have hqdT5 : d T q ≤ 5 := deg_le_five hT q
  have hfast_ge14 : 14 ≤ fastMq1 fs := Nat.le_max_left _ _
  have htrig_le_degN : trigC.card ≤ degN N q := by
    rw [← card_Nnbrs hN q, ← card_image_of_injective trigC hinj]
    exact card_le_card fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      obtain ⟨i, hi, _⟩ := (mem_filter.mp hv).2
      exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨i, mem_univ _, by rw [pair_comm]; exact hi⟩⟩
  by_cases hqB : q ∈ B6 T N
  · have he1 : eC.card ≤ 1 := by
      have := hshort q hqB hq_notC
      have heq : eC = univ.filter fun i : Fin 6 => ({q, f i} : Blk) ∈ E6 T N := by ext v; simp [eC, pair_comm]
      rw [heq]; exact this
    have hq6 : dE T N q = 6 := (mem_filter.mp hqB).2
    omega
  · have hdEq5 : dE T N q ≤ 5 := by
      have h1 := hle6 q; have hne6 : dE T N q ≠ 6 := fun h => hqB (mem_filter.mpr ⟨mem_univ _, h⟩); omega
    have he_le_dE : eC.card ≤ dE T N q := by
      rw [← card_Enbrs (T := T) (N := N) q, ← card_image_of_injective eC hinj]
      exact card_le_card fun w hw => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
        exact mem_filter.mpr ⟨mem_univ _, by rw [pair_comm]; exact (mem_filter.mp hv).2⟩
    have hdisj_et : Disjoint eC trigC := disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨i, hi, _⟩ := (mem_filter.mp h2).2
      exact (mem_sdiff.mp (mem_filter.mp h1).2).2 (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
    have hU_disj : Disjoint ((eC ∪ trigC).biUnion F) (freeCols c N q) :=
      disjoint_left.mpr fun i h1 h2 => by
        obtain ⟨v, hv, hiv⟩ := mem_biUnion.mp h1
        rcases mem_union.mp hv with hvE | hvT
        · exact disjoint_left.mp (min_M1 hN hmin (mem_filter.mp hvE).2) hiv h2
        · obtain ⟨j, hjN, hjtr⟩ := (mem_filter.mp hvT).2
          rcases hjtr with h | h
          · exact disjoint_left.mp (min_M2 hN hmin (by rw [pair_comm]; exact hf_prev v) h hjN) hiv h2
          · exact disjoint_left.mp (min_M2 hN hmin (by rw [pair_comm]; exact hf_next v) h hjN) hiv h2
    have hU_tot : ((eC ∪ trigC).biUnion F).card + (freeCols c N q).card ≤ 6 := by
      rw [← card_union_of_disjoint hU_disj]; exact (card_le_univ _).trans (by rw [Fintype.card_fin])
    by_cases htr0 : trigC.card = 0
    · by_cases he5 : eC.card = 5
      · have hcompl1 : (univ \ eC).card = 1 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, he5]
        obtain ⟨skip, hskip⟩ := card_eq_one.mp hcompl1
        have h1in : next6 skip ∈ eC := by
          by_contra hnot
          have hmem : next6 skip ∈ ({skip} : Finset (Fin 6)) := hskip ▸ mem_sdiff.mpr ⟨mem_univ _, hnot⟩
          have heq := mem_singleton.mp hmem
          fin_cases skip <;> simp [next6] at heq
        have h2in : next6 (next6 skip) ∈ eC := by
          by_contra hnot
          have hmem : next6 (next6 skip) ∈ ({skip} : Finset (Fin 6)) := hskip ▸ mem_sdiff.mpr ⟨mem_univ _, hnot⟩
          have heq := mem_singleton.mp hmem
          fin_cases skip <;> simp [next6] at heq
        have hsub : F (next6 skip) ∪ F (next6 (next6 skip)) ⊆ (eC ∪ trigC).biUnion F :=
          union_subset (subset_biUnion_of_mem F (mem_union_left _ h1in))
            (subset_biUnion_of_mem F (mem_union_left _ h2in))
        have hge4 : 4 ≤ ((eC ∪ trigC).biUnion F).card := by
          have hc4 := card_le_card hsub
          rw [card_union_of_disjoint (hF_disj (next6 skip))] at hc4
          have := (hF_props (next6 skip)).1; have := (hF_props (next6 (next6 skip))).1
          have := (hF_props (next6 skip)).2.2; have := (hF_props (next6 (next6 skip))).2.2; omega
        omega
      · omega
    · -- trigC.card >= 1 => dE T N q = 5!
      obtain ⟨v0, hv0⟩ := card_pos.mp (Nat.pos_of_ne_zero htr0)
      obtain ⟨i0, hi0N, hi0tr⟩ := (mem_filter.mp hv0).2
      have hdEq_ge5 : 5 ≤ dE T N q := by
        rcases hi0tr with h | h
        · exact min_M3_B6 hN hmin hle6 (hB _) (by rw [pair_comm]; exact hf_prev v0) h hi0N
        · exact min_M3_B6 hN hmin hle6 (hB _) (by rw [pair_comm]; exact hf_next v0) h hi0N
      have hcard_et : (eC ∪ trigC).card = eC.card + trigC.card := card_union_of_disjoint hdisj_et
      have hst_le6 : eC.card + trigC.card ≤ 6 := by
        rw [← hcard_et]; exact (card_le_univ _).trans (by rw [Fintype.card_fin])
      -- Relate uAll and u0..u5 in fastMq1 to biUnion F
      have huAll_eq : ((((fs.1.or fs.2.1).or (fs.2.2.1.or fs.2.2.2.1)).or (fs.2.2.2.2.1.or fs.2.2.2.2.2))).pop =
          (univ.biUnion F).card := by
        dsimp only [fs]; simp only [m6Of_or, m6Of_pop]; congr 1; ext i
        simp only [mem_union, mem_biUnion, mem_univ, true_and]
        constructor
        · rintro (((h | h) | (h | h)) | (h | h))
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
          · exact ⟨3, h⟩
          · exact ⟨4, h⟩
          · exact ⟨5, h⟩
        · rintro ⟨v, hv⟩; fin_cases v
          · exact Or.inl (Or.inl (Or.inl hv))
          · exact Or.inl (Or.inl (Or.inr hv))
          · exact Or.inl (Or.inr (Or.inl hv))
          · exact Or.inl (Or.inr (Or.inr hv))
          · exact Or.inr (Or.inl hv)
          · exact Or.inr (Or.inr hv)
      let uAll := ((((fs.1.or fs.2.1).or (fs.2.2.1.or fs.2.2.2.1)).or (fs.2.2.2.2.1.or fs.2.2.2.2.2))).pop
      let u0 := (((fs.2.1.or (fs.2.2.1.or fs.2.2.2.1)).or (fs.2.2.2.2.1.or fs.2.2.2.2.2))).pop
      let u1 := (((fs.1.or (fs.2.2.1.or fs.2.2.2.1)).or (fs.2.2.2.2.1.or fs.2.2.2.2.2))).pop
      let u2 := ((((fs.1.or fs.2.1).or fs.2.2.2.1).or (fs.2.2.2.2.1.or fs.2.2.2.2.2))).pop
      let u3 := ((((fs.1.or fs.2.1).or fs.2.2.1).or (fs.2.2.2.2.1.or fs.2.2.2.2.2))).pop
      let u4 := ((((fs.1.or fs.2.1).or (fs.2.2.1.or fs.2.2.2.1)).or fs.2.2.2.2.2)).pop
      let u5 := ((((fs.1.or fs.2.1).or (fs.2.2.1.or fs.2.2.2.1)).or fs.2.2.2.2.1)).pop
      let u5Min := Nat.min (Nat.min (Nat.min u0 u1) (Nat.min u2 u3)) (Nat.min u4 u5)
      have hu5_le : ∀ skip : Fin 6, u5Min ≤ ((univ.erase skip).biUnion F).card := fun skip => by
        have hmk : ∀ (s : Fin 6) (a b c0 d0 e0 : Fin 6), univ.erase s = {a, b, c0, d0, e0} →
            (F a ∪ F b ∪ F c0 ∪ F d0 ∪ F e0) = (univ.erase s).biUnion F := fun s a b c0 d0 e0 heq => by
          rw [heq]; ext i; simp only [mem_union, mem_biUnion, mem_insert, mem_singleton]
          constructor
          · rintro ((((h | h) | h) | h) | h)
            · exact ⟨a, Or.inl rfl, h⟩
            · exact ⟨b, Or.inr (Or.inl rfl), h⟩
            · exact ⟨c0, Or.inr (Or.inr (Or.inl rfl)), h⟩
            · exact ⟨d0, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h⟩
            · exact ⟨e0, Or.inr (Or.inr (Or.inr (Or.inr rfl))), h⟩
          · rintro ⟨v, (rfl | rfl | rfl | rfl | rfl), hv⟩
            · exact Or.inl (Or.inl (Or.inl (Or.inl hv)))
            · exact Or.inl (Or.inl (Or.inl (Or.inr hv)))
            · exact Or.inl (Or.inl (Or.inr hv))
            · exact Or.inl (Or.inr hv)
            · exact Or.inr hv
        dsimp only [u5Min, u0, u1, u2, u3, u4, u5, fs]; simp only [m6Of_or, m6Of_pop]
        have hu_eq : ∀ (A B C D E : Finset (Fin 6)),
            A ∪ (B ∪ C) ∪ (D ∪ E) = A ∪ B ∪ C ∪ D ∪ E := fun _ _ _ _ _ => by simp only [union_assoc]
        have hu_eq2 : ∀ (A B C D E : Finset (Fin 6)),
            (A ∪ B) ∪ C ∪ (D ∪ E) = A ∪ B ∪ C ∪ D ∪ E := fun _ _ _ _ _ => by simp only [union_assoc]
        have hu_eq3 : ∀ (A B C D E : Finset (Fin 6)),
            (A ∪ B) ∪ (C ∪ D) ∪ E = A ∪ B ∪ C ∪ D ∪ E := fun _ _ _ _ _ => by simp only [union_assoc]
        fin_cases skip
        · change _ ≤ ((univ.erase (0 : Fin 6)).biUnion F).card; have heq := hmk 0 1 2 3 4 5 (by decide); rw [← heq, ← hu_eq]
          exact le_trans (Nat.min_le_left _ _) (le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
        · change _ ≤ ((univ.erase (1 : Fin 6)).biUnion F).card; have heq := hmk 1 0 2 3 4 5 (by decide); rw [← heq, ← hu_eq]
          exact le_trans (Nat.min_le_left _ _) (le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _))
        · change _ ≤ ((univ.erase (2 : Fin 6)).biUnion F).card; have heq := hmk 2 0 1 3 4 5 (by decide); rw [← heq, ← hu_eq2]
          exact le_trans (Nat.min_le_left _ _) (le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
        · change _ ≤ ((univ.erase (3 : Fin 6)).biUnion F).card; have heq := hmk 3 0 1 2 4 5 (by decide); rw [← heq, ← hu_eq2]
          exact le_trans (Nat.min_le_left _ _) (le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))
        · change _ ≤ ((univ.erase (4 : Fin 6)).biUnion F).card; have heq := hmk 4 0 1 2 3 5 (by decide); rw [← heq, ← hu_eq3]
          exact le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
        · change _ ≤ ((univ.erase (5 : Fin 6)).biUnion F).card; have heq := hmk 5 0 1 2 3 4 (by decide); rw [← heq, ← hu_eq3]
          exact le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
      have hst_bound : ∀ K : Nat, ((eC ∪ trigC).biUnion F).card ≤ K →
          eC.card + trigC.card ≤ if Nat.ble uAll K then 6 else if Nat.ble u5Min K then 5 else 4 := fun K hK => by
        by_cases h6 : eC.card + trigC.card = 6
        · have hun : eC ∪ trigC = univ := eq_univ_of_card _ (by rw [Fintype.card_fin, hcard_et]; exact h6)
          rw [hun] at hK
          have hble : Nat.ble uAll K = true := Nat.ble_eq.mpr (by rw [show uAll = (univ.biUnion F).card from huAll_eq]; exact hK)
          rw [if_pos hble]; omega
        · by_cases h5 : eC.card + trigC.card = 5
          · have hc1 : (univ \ (eC ∪ trigC)).card = 1 := by
              rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard_et, h5]
            obtain ⟨skip, hskip⟩ := card_eq_one.mp hc1
            have heq : eC ∪ trigC = univ.erase skip := by
              ext v; simp only [mem_erase, mem_univ, and_true]
              have h1 : v ∈ univ \ (eC ∪ trigC) ↔ v = skip := by rw [hskip, mem_singleton]
              simp only [mem_sdiff, mem_univ, true_and] at h1
              exact ⟨fun hv h => h1.mpr h hv, fun hne => by_contra fun hnv => hne (h1.mp hnv)⟩
            rw [heq] at hK
            have hble5 : Nat.ble u5Min K = true := Nat.ble_eq.mpr (le_trans (hu5_le skip) hK)
            rw [if_pos hble5]; split_ifs <;> omega
          · split_ifs <;> omega
      -- Now split on dT q = 2 vs dT q = 1
      by_cases hq2 : d T q = 2
      · have hst := hst_bound 4 (by omega)
        unfold fastMq1
        have hle_b2 : 2 * eC.card + 2 * d T q + 3 * trigC.card ≤
            2 * (if Nat.ble uAll 4 then 6 else if Nat.ble u5Min 4 then 5 else 4) + 6 := by omega
        exact le_trans hle_b2 (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · have hq1 : d T q = 1 := by omega
        have hst := hst_bound 5 (by omega)
        -- Every v in trigC has a valid vt1 trigger color (by M3_B6_2)
        let vt1_v (v : Fin 6) : M6 :=
          let fl := m6Of (F (prev6 v)); let fr := m6Of (F (next6 v)); let fv := m6Of (F v)
          let b := (if Nat.ble 3 fl.pop then fl else M6.zero).or (if Nat.ble 3 fr.pop then fr else M6.zero)
          ((fl.or fr).diff fv).diff b
        have htrig_vt1 : ∀ v ∈ trigC, ∃ i : Fin 6, ({f v, q} : Blk) ∈ N i ∧ (vt1_v v).get i = true := fun v hv => by
          obtain ⟨i, hiN, hitr⟩ := (mem_filter.mp hv).2
          refine ⟨i, hiN, ?_⟩
          dsimp only [vt1_v]
          rw [m6_get_diff, m6_get_diff, m6_get_or, m6_get_or]
          have hnotv : (m6Of (F v)).get i = false := by
            cases h : (m6Of (F v)).get i; rfl
            exact absurd (mem_union_right _ (mem_nCols_iff.mpr ⟨{f v, q}, hiN, by simp⟩))
              (mem_sdiff.mp ((m6Of_get_true _ _).mp h)).2
          have hor : ((m6Of (F (prev6 v))).get i || (m6Of (F (next6 v))).get i) = true := by
            rcases hitr with h | h
            · rw [(m6Of_get_true _ _).mpr h]; rfl
            · rw [(m6Of_get_true _ _).mpr h]; simp
          have hnotb : ∀ u : Fin 6, ({f u, f v} : Blk) ∈ E6 T N →
              (if Nat.ble 3 (m6Of (F u)).pop = true then m6Of (F u) else M6.zero).get i = false := fun u huv => by
            split_ifs with h3
            · cases h : (m6Of (F u)).get i; rfl
              have hu3 : 3 ≤ (F u).card := by rw [← m6Of_pop]; exact Nat.ble_eq.mp h3
              have hu2 : 2 ≤ d T (f u) := by have := (hF_props u).1; omega
              have hq_ge2 := min_M3_B6_2 hN hmin hle6 (hB u) hu2 huv ((m6Of_get_true _ _).mp h) hiN (by omega)
              omega
            · fin_cases i <;> rfl
          rw [hor, hnotv, hnotb (prev6 v) (by rw [pair_comm]; exact hf_prev v),
              hnotb (next6 v) (by rw [pair_comm]; exact hf_next v)]; rfl
        have hvt1_nonempty : ∀ v ∈ trigC, (vt1_v v).nonempty = true := fun v hv => by
          obtain ⟨i, _, hi⟩ := htrig_vt1 v hv; exact (m6_nonempty_iff _).mpr ⟨i, hi⟩
        have ht_le_t1v : trigC.card ≤ bNat (vt1_v 0).nonempty + bNat (vt1_v 1).nonempty +
            bNat (vt1_v 2).nonempty + bNat (vt1_v 3).nonempty + bNat (vt1_v 4).nonempty + bNat (vt1_v 5).nonempty := by
          have h1 : trigC.card = ∑ v : Fin 6, if v ∈ trigC then 1 else 0 := by
            rw [← card_filter]; congr 1; ext v; simp
          rw [h1, Fin.sum_univ_six]
          have hb : ∀ v : Fin 6, (if v ∈ trigC then 1 else 0) ≤ bNat (vt1_v v).nonempty := fun v => by
            by_cases hv : v ∈ trigC
            · simp [hv, hvt1_nonempty v hv, bNat]
            · simp [hv]
          have := hb 0; have := hb 1; have := hb 2; have := hb 3; have := hb 4; have := hb 5; omega
        have ht_le_t1c : trigC.card ≤
            ((((vt1_v 0).or (vt1_v 1)).or ((vt1_v 2).or (vt1_v 3))).or ((vt1_v 4).or (vt1_v 5))).pop := by
          choose col hcol using htrig_vt1
          let Cset : Finset (Fin 6) := trigC.attach.image fun v => col v.1 v.2
          have hinjC : Set.InjOn (fun v : ↑trigC => col v.1 v.2) (trigC.attach : Set ↑trigC) := fun v1 _ v2 _ heq => by
            dsimp only at heq
            apply Subtype.ext; by_contra hne
            have hN1 := (hcol v1.1 v1.2).1; have hN2 : ({f v2.1, q} : Blk) ∈ N (col v1.1 v1.2) := by
              rw [heq]; exact (hcol v2.1 v2.2).1
            have hne_e : ({f v1.1, q} : Blk) ≠ {f v2.1, q} := fun h => by
              have hv1_in : f v1.1 ∈ ({f v2.1, q} : Blk) := h ▸ (by simp)
              rcases mem_insert.mp hv1_in with h' | h'
              · exact hne (hinj h')
              · exact hq_notC v1.1 (mem_singleton.mp h').symm
            exact disjoint_left.mp (Compat6.hmatch hN _ _ hN1 _ hN2 hne_e)
              (mem_insert_of_mem (mem_singleton_self q)) (mem_insert_of_mem (mem_singleton_self q))
          have hcard : trigC.card = Cset.card := by
            rw [card_image_of_injOn hinjC, card_attach]
          rw [hcard]
          refine m6_pop_ge fun i hi => ?_
          obtain ⟨⟨v, hv⟩, _, rfl⟩ := mem_image.mp hi
          exact (fun (v' : Fin 6) (hvi : (vt1_v v').get (col v hv) = true) => by
            rw [m6_get_or, m6_get_or, m6_get_or, m6_get_or, m6_get_or]
            rcases (show v' = 0 ∨ v' = 1 ∨ v' = 2 ∨ v' = 3 ∨ v' = 4 ∨ v' = 5 by fin_cases v' <;> decide) with
              rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hvi]) v (hcol v hv).2
        let t1m := Nat.min 4 (Nat.min
            (bNat (vt1_v 0).nonempty + bNat (vt1_v 1).nonempty + bNat (vt1_v 2).nonempty +
             bNat (vt1_v 3).nonempty + bNat (vt1_v 4).nonempty + bNat (vt1_v 5).nonempty)
            ((((vt1_v 0).or (vt1_v 1)).or ((vt1_v 2).or (vt1_v 3))).or ((vt1_v 4).or (vt1_v 5))).pop)
        have ht_le_t1m : trigC.card ≤ t1m := le_min (by omega) (le_min ht_le_t1v ht_le_t1c)
        have ht1m_pos : 1 ≤ t1m := by omega
        unfold fastMq1
        have hble1 : Nat.ble 1 t1m = true := Nat.ble_eq.mpr ht1m_pos
        have hle_b1 : 2 * eC.card + 2 * d T q + 3 * trigC.card ≤
            (if Nat.ble 1 t1m = true then
              2 * (if Nat.ble uAll 5 then 6 else if Nat.ble u5Min 5 then 5 else 4) + 2 + t1m
             else 13) := by
          rw [if_pos hble1]; omega
        exact le_trans hle_b1 (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/- Standalone Bridge: 2*eC + 2*dT + 3*trigC <= maxQ6 fs -/

set_option maxHeartbeats 800000 in
private lemma bound_q_max {T : Spc} (hT : Packing T) {c : ↑T → Fin 6}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Fin 6 → Spc} (hN : Compat6 T c N) (hmin : ∀ M, Compat6 T c M → score6 T N ≤ score6 T M)
    (hle6 : ∀ v, dE T N v ≤ 6)
    {f : Fin 6 → Pt} (hinj : Function.Injective f) (hB : ∀ v, f v ∈ B6 T N)
    (hedge : ∀ i j : Fin 6, ({f i, f j} : Blk) ∈ E6 T N ↔ (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val)
    (hshort : ∀ q ∈ B6 T N, (∀ i : Fin 6, q ≠ f i) → (univ.filter fun i : Fin 6 => ({q, f i} : Blk) ∈ E6 T N).card ≤ 1)
    {q : Pt} (hq_notC : ∀ v : Fin 6, q ≠ f v) :
    let F (v : Fin 6) := freeCols c N (f v)
    let fs : F6 := (m6Of (F 0), m6Of (F 1), m6Of (F 2), m6Of (F 3), m6Of (F 4), m6Of (F 5))
    let eC := univ.filter fun v : Fin 6 => ({f v, q} : Blk) ∈ E6 T N
    let trigC := univ.filter fun v : Fin 6 => ∃ i : Fin 6, ({f v, q} : Blk) ∈ N i ∧ (i ∈ F (prev6 v) ∨ i ∈ F (next6 v))
    2 * eC.card + 2 * d T q + 3 * trigC.card ≤ maxQ6 fs := by
  intro F fs eC trigC
  let e : M6 := m6Of eC
  refine le_trans ?_ (scoreE6_le_maxQ6 fs e)
  dsimp only [fs]
  have hF_props : ∀ v : Fin 6, (F v).card = d T (f v) + 1 ∧ 2 * d T (f v) + degN N (f v) = 5 ∧
      (d T (f v) = 1 ∨ d T (f v) = 2) := fun v => by
    have h6 : dE T N (f v) = 6 := (mem_filter.mp (hB v)).2
    have h1 := dE_eq hT hN (f v); have h2 : (F v).card + d T (f v) + degN N (f v) = 6 := card_freeCols hc hN (f v)
    have h3 := Packing.full hT (f v)
    exact ⟨by omega, by omega, by omega⟩
  have hf_prev : ∀ v : Fin 6, ({f v, f (prev6 v)} : Blk) ∈ E6 T N := fun v =>
    (hedge v (prev6 v)).mpr (by fin_cases v <;> decide)
  have hf_next : ∀ v : Fin 6, ({f v, f (next6 v)} : Blk) ∈ E6 T N := fun v =>
    (hedge v (next6 v)).mpr (by fin_cases v <;> decide)
  have hF_disj : ∀ v : Fin 6, Disjoint (F v) (F (next6 v)) := fun v => min_M1 hN hmin (hf_next v)
  have hq_eq := dE_eq hT hN q
  have hFq := card_freeCols hc hN q
  have hqdT1 : 1 ≤ d T q := Packing.full hT q
  have hqdT5 : d T q ≤ 5 := deg_le_five hT q
  have htrig_le_degN : trigC.card ≤ degN N q := by
    rw [← card_Nnbrs hN q, ← card_image_of_injective trigC hinj]
    exact card_le_card fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      obtain ⟨i, hi, _⟩ := (mem_filter.mp hv).2
      exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨i, mem_univ _, by rw [pair_comm]; exact hi⟩⟩
  by_cases hqB : q ∈ B6 T N
  · have he1 : eC.card ≤ 1 := by
      have := hshort q hqB hq_notC
      have heq : eC = univ.filter fun i : Fin 6 => ({q, f i} : Blk) ∈ E6 T N := by ext v; simp [eC, pair_comm]
      rw [heq]; exact this
    have hq6 : dE T N q = 6 := (mem_filter.mp hqB).2
    exact le_trans (by omega : 2 * eC.card + 2 * d T q + 3 * trigC.card ≤ 13) (scoreE6_ge13 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  · have hdEq5 : dE T N q ≤ 5 := by
      have h1 := hle6 q; have hne6 : dE T N q ≠ 6 := fun h => hqB (mem_filter.mpr ⟨mem_univ _, h⟩); omega
    have card_Enbrs : (univ.filter fun u => ({q, u} : Blk) ∈ E6 T N).card = dE T N q := by
      unfold dE
      refine card_bij (fun u _ => ({q, u} : Blk))
        (fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).2, by simp⟩)
        (fun u1 hu1 u2 hu2 h => by
          have hqne1 : q ≠ u1 := fun heq => by
            have h2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hu1).2).1).2
            rw [heq, pair_eq_singleton, card_singleton] at h2; omega
          have hu1_in : u1 ∈ ({q, u2} : Blk) := h ▸ (by simp)
          rcases mem_insert.mp hu1_in with h' | h'
          · exact absurd h'.symm hqne1
          · exact mem_singleton.mp h')
        (fun ee he => by
          obtain ⟨heE, hqe⟩ := mem_filter.mp he
          have hu_s : (ee.erase q).card = 1 := by
            rw [card_erase_of_mem hqe]; have := (mem_filter.mp (mem_sdiff.mp heE).1).2; omega
          obtain ⟨w, hw⟩ := card_eq_one.mp hu_s
          have heq : ee = {q, w} := by rw [← insert_erase hqe, hw]
          exact ⟨w, mem_filter.mpr ⟨mem_univ _, heq ▸ heE⟩, heq.symm⟩)
    have he_le_dE : eC.card ≤ dE T N q := by
      rw [← card_Enbrs, ← card_image_of_injective eC hinj]
      exact card_le_card fun w hw => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
        exact mem_filter.mpr ⟨mem_univ _, by rw [pair_comm]; exact (mem_filter.mp hv).2⟩
    have hs_eq : bNat e.b0 + bNat e.b1 + bNat e.b2 + bNat e.b3 + bNat e.b4 + bNat e.b5 = eC.card := by
      change e.pop = eC.card; exact m6Of_pop eC
    have hs_lt6 : ¬ (6 ≤ bNat e.b0 + bNat e.b1 + bNat e.b2 + bNat e.b3 + bNat e.b4 + bNat e.b5) := by omega
    have hble6_f : Nat.ble 6 (bNat e.b0 + bNat e.b1 + bNat e.b2 + bNat e.b3 + bNat e.b4 + bNat e.b5) = false := by
      cases h : Nat.ble 6 (bNat e.b0 + bNat e.b1 + bNat e.b2 + bNat e.b3 + bNat e.b4 + bNat e.b5)
      · rfl
      · exact absurd (Nat.ble_eq.mp h) hs_lt6
    have huE_eq : (((if e.b0 then m6Of (F 0) else M6.zero).or (if e.b1 then m6Of (F 1) else M6.zero)).or
        ((if e.b2 then m6Of (F 2) else M6.zero).or (if e.b3 then m6Of (F 3) else M6.zero))).or
        ((if e.b4 then m6Of (F 4) else M6.zero).or (if e.b5 then m6Of (F 5) else M6.zero)) =
        m6Of (eC.biUnion F) := by
      have hif : ∀ (b : Bool) (S : Finset (Fin 6)), (if b then m6Of S else M6.zero) = m6Of (if b then S else ∅) := fun b S => by
        cases b <;> simp [m6Of, M6.zero]
      have hb_iff : ∀ v : Fin 6, e.get v = true ↔ v ∈ eC := fun v => by
        dsimp only [e]; rw [m6Of_get, decide_eq_true_eq]
      have hb0 : e.b0 = true ↔ 0 ∈ eC := hb_iff 0
      have hb1 : e.b1 = true ↔ 1 ∈ eC := hb_iff 1
      have hb2 : e.b2 = true ↔ 2 ∈ eC := hb_iff 2
      have hb3 : e.b3 = true ↔ 3 ∈ eC := hb_iff 3
      have hb4 : e.b4 = true ↔ 4 ∈ eC := hb_iff 4
      have hb5 : e.b5 = true ↔ 5 ∈ eC := hb_iff 5
      rw [hif, hif, hif, hif, hif, hif]; simp only [m6Of_or]; congr 1; ext i
      simp only [mem_union, mem_biUnion]
      constructor
      · rintro (((h | h) | (h | h)) | (h | h))
        · split_ifs at h with hv; exact ⟨0, hb0.mp hv, h⟩; cases h
        · split_ifs at h with hv; exact ⟨1, hb1.mp hv, h⟩; cases h
        · split_ifs at h with hv; exact ⟨2, hb2.mp hv, h⟩; cases h
        · split_ifs at h with hv; exact ⟨3, hb3.mp hv, h⟩; cases h
        · split_ifs at h with hv; exact ⟨4, hb4.mp hv, h⟩; cases h
        · split_ifs at h with hv; exact ⟨5, hb5.mp hv, h⟩; cases h
      · rintro ⟨v, hv, hiv⟩; fin_cases v
        · exact Or.inl (Or.inl (Or.inl (by rw [if_pos (hb0.mpr hv)]; exact hiv)))
        · exact Or.inl (Or.inl (Or.inr (by rw [if_pos (hb1.mpr hv)]; exact hiv)))
        · exact Or.inl (Or.inr (Or.inl (by rw [if_pos (hb2.mpr hv)]; exact hiv)))
        · exact Or.inl (Or.inr (Or.inr (by rw [if_pos (hb3.mpr hv)]; exact hiv)))
        · exact Or.inr (Or.inl (by rw [if_pos (hb4.mpr hv)]; exact hiv))
        · exact Or.inr (Or.inr (by rw [if_pos (hb5.mpr hv)]; exact hiv))
    have hdisj_et : Disjoint eC trigC := disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨i, hi, _⟩ := (mem_filter.mp h2).2
      exact (mem_sdiff.mp (mem_filter.mp h1).2).2 (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
    have hU_disj : Disjoint ((eC ∪ trigC).biUnion F) (freeCols c N q) :=
      disjoint_left.mpr fun i h1 h2 => by
        obtain ⟨v, hv, hiv⟩ := mem_biUnion.mp h1
        rcases mem_union.mp hv with hvE | hvT
        · exact disjoint_left.mp (min_M1 hN hmin (mem_filter.mp hvE).2) hiv h2
        · obtain ⟨j, hjN, hjtr⟩ := (mem_filter.mp hvT).2
          rcases hjtr with h | h
          · exact disjoint_left.mp (min_M2 hN hmin (by rw [pair_comm]; exact hf_prev v) h hjN) hiv h2
          · exact disjoint_left.mp (min_M2 hN hmin (by rw [pair_comm]; exact hf_next v) h hjN) hiv h2
    have hU_tot : ((eC ∪ trigC).biUnion F).card + (freeCols c N q).card ≤ 6 := by
      rw [← card_union_of_disjoint hU_disj]; exact (card_le_univ _).trans (by rw [Fintype.card_fin])
    have huE_tot : (eC.biUnion F).card + (freeCols c N q).card ≤ 6 := by
      have hsub : eC.biUnion F ⊆ (eC ∪ trigC).biUnion F := biUnion_subset_biUnion_of_subset_left F subset_union_left
      have := card_le_card hsub; omega
    refine scoreE6_ge_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hble6_f ?_
    extract_lets s m0 m1 m2 m3 m4 m5 u01 u23 u45 uE b0 uX0 uX1 uX2 uX3 uX4 uX5 vt2_fn vt1_fn ok2_fn ok1_fn r1 r2 r3 r4 t2 b2 t1_raw t1
    let p3 (m : M6) : M6 := if Nat.ble 3 m.pop then m else M6.zero
    let b1_of (v : Fin 6) : M6 := (p3 (m6Of (F (prev6 v)))).or (p3 (m6Of (F (next6 v))))
    let uAllPop := ((((m6Of (F 0)).or (m6Of (F 1))).or ((m6Of (F 2)).or (m6Of (F 3)))).or ((m6Of (F 4)).or (m6Of (F 5)))).pop
    have hb0_le_b2 : b0 ≤ b2 := by dsimp only [b2]; split_ifs; exact Nat.le_max_left _ _; exact le_rfl
    have hb2_le_fin : b2 ≤ if Nat.ble 1 t1 then Nat.max b2 (2 * s + 2 + 3 * t1) else b2 := by
      split_ifs; exact Nat.le_max_left _ _; exact le_rfl
    by_cases htr0 : trigC.card = 0
    · refine le_trans ?_ (le_trans hb0_le_b2 hb2_le_fin)
      dsimp only [b0]
      by_cases hle13 : 2 * eC.card + 2 * d T q ≤ 13
      · split_ifs <;> omega
      · have he3 : 3 ≤ eC.card := by omega
        have huE4 : (eC.biUnion F).card ≤ 4 := by omega
        have hcond : (Nat.ble 3 s && Nat.ble uE.pop 4) = true := by
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, show s = eC.card from hs_eq,
              show uE = m6Of (eC.biUnion F) from huE_eq, m6Of_pop]
          exact ⟨he3, huE4⟩
        rw [if_pos hcond]
        by_cases he5 : eC.card = 5
        · have hcompl1 : (univ \ eC).card = 1 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, he5]
          obtain ⟨skip, hskip⟩ := card_eq_one.mp hcompl1
          have h1in : next6 skip ∈ eC := by
            by_contra hnot
            have hmem : next6 skip ∈ ({skip} : Finset (Fin 6)) := hskip ▸ mem_sdiff.mpr ⟨mem_univ _, hnot⟩
            have heq := mem_singleton.mp hmem; fin_cases skip <;> simp [next6] at heq
          have h2in : next6 (next6 skip) ∈ eC := by
            by_contra hnot
            have hmem : next6 (next6 skip) ∈ ({skip} : Finset (Fin 6)) := hskip ▸ mem_sdiff.mpr ⟨mem_univ _, hnot⟩
            have heq := mem_singleton.mp hmem; fin_cases skip <;> simp [next6] at heq
          have hge4 : 4 ≤ (eC.biUnion F).card := by
            have hc4 := card_le_card (union_subset (subset_biUnion_of_mem F h1in) (subset_biUnion_of_mem F h2in))
            rw [card_union_of_disjoint (hF_disj (next6 skip))] at hc4
            have := (hF_props (next6 skip)).1; have := (hF_props (next6 (next6 skip))).1
            have := (hF_props (next6 skip)).2.2; have := (hF_props (next6 (next6 skip))).2.2; omega
          omega
        · omega
    · obtain ⟨v0, hv0⟩ := card_pos.mp (Nat.pos_of_ne_zero htr0)
      obtain ⟨i0, hi0N, hi0tr⟩ := (mem_filter.mp hv0).2
      have hdEq_ge5 : 5 ≤ dE T N q := by
        rcases hi0tr with h | h
        · exact min_M3_B6 hN hmin hle6 (hB _) (by rw [pair_comm]; exact hf_prev v0) h hi0N
        · exact min_M3_B6 hN hmin hle6 (hB _) (by rw [pair_comm]; exact hf_next v0) h hi0N
      let m_if (v : Fin 6) : M6 := if e.get v then m6Of (F v) else M6.zero
      let uX_of (w : Fin 6) : M6 := m6Of ((eC.erase w).biUnion F)
      have hm_if_eq : ∀ v : Fin 6, m_if v = m6Of (if v ∈ eC then F v else ∅) := fun v => by
        dsimp only [m_if]; rw [m6Of_get]; by_cases hv : v ∈ eC <;> simp [hv, m6Of, M6.zero]
      have huX_eq : ∀ w : Fin 6,
          (match w with
           | 0 => (m_if 1 |>.or ((m_if 2).or (m_if 3))).or ((m_if 4).or (m_if 5))
           | 1 => (m_if 0 |>.or ((m_if 2).or (m_if 3))).or ((m_if 4).or (m_if 5))
           | 2 => (((m_if 0).or (m_if 1)).or (m_if 3)).or ((m_if 4).or (m_if 5))
           | 3 => (((m_if 0).or (m_if 1)).or (m_if 2)).or ((m_if 4).or (m_if 5))
           | 4 => (((m_if 0).or (m_if 1)).or ((m_if 2).or (m_if 3))).or (m_if 5)
           | 5 => (((m_if 0).or (m_if 1)).or ((m_if 2).or (m_if 3))).or (m_if 4)) = uX_of w := fun w => by
        have hmk : ∀ (w0 a b c0 d0 e0 : Fin 6), univ.erase w0 = {a, b, c0, d0, e0} →
            ((if a ∈ eC then F a else ∅) ∪ ((if b ∈ eC then F b else ∅) ∪
             ((if c0 ∈ eC then F c0 else ∅) ∪ ((if d0 ∈ eC then F d0 else ∅) ∪
             (if e0 ∈ eC then F e0 else ∅))))) = (eC.erase w0).biUnion F := fun w0 a b c0 d0 e0 heq => by
          ext i; simp only [mem_union, mem_biUnion, mem_erase]
          constructor
          · rintro (h | h | h | h | h)
            · split_ifs at h with hv
              · exact ⟨a, ⟨(mem_erase.mp (by rw [heq]; simp)).1, hv⟩, h⟩
              · cases h
            · split_ifs at h with hv
              · exact ⟨b, ⟨(mem_erase.mp (by rw [heq]; simp)).1, hv⟩, h⟩
              · cases h
            · split_ifs at h with hv
              · exact ⟨c0, ⟨(mem_erase.mp (by rw [heq]; simp)).1, hv⟩, h⟩
              · cases h
            · split_ifs at h with hv
              · exact ⟨d0, ⟨(mem_erase.mp (by rw [heq]; simp)).1, hv⟩, h⟩
              · cases h
            · split_ifs at h with hv
              · exact ⟨e0, ⟨(mem_erase.mp (by rw [heq]; simp)).1, hv⟩, h⟩
              · cases h
          · rintro ⟨v, ⟨hvw, hv⟩, hiv⟩
            have hmem : v ∈ ({a, b, c0, d0, e0} : Finset (Fin 6)) := by rw [← heq]; exact mem_erase.mpr ⟨hvw, mem_univ _⟩
            simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl (by simp [hv, hiv])
            · exact Or.inr (Or.inl (by simp [hv, hiv]))
            · exact Or.inr (Or.inr (Or.inl (by simp [hv, hiv])))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [hv, hiv]))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [hv, hiv]))))
        fin_cases w
        · simp only [hm_if_eq, m6Of_or]; congr 1; simp only [union_assoc]; exact hmk 0 1 2 3 4 5 (by decide)
        · simp only [hm_if_eq, m6Of_or]; congr 1; simp only [union_assoc]; exact hmk 1 0 2 3 4 5 (by decide)
        · simp only [hm_if_eq, m6Of_or]; congr 1; simp only [union_assoc]; exact hmk 2 0 1 3 4 5 (by decide)
        · simp only [hm_if_eq, m6Of_or]; congr 1; simp only [union_assoc]; exact hmk 3 0 1 2 4 5 (by decide)
        · simp only [hm_if_eq, m6Of_or]; congr 1; simp only [union_assoc]; exact hmk 4 0 1 2 3 5 (by decide)
        · simp only [hm_if_eq, m6Of_or]; congr 1; simp only [union_assoc]; exact hmk 5 0 1 2 3 4 (by decide)
      let vt2_of (v : Fin 6) : M6 :=
        (((m6Of (F (prev6 v))).or (m6Of (F (next6 v)))).diff (m6Of (F v))).diff
          (((m6Of (F (prev6 v))).and (uX_of (prev6 v))).or ((m6Of (F (next6 v))).and (uX_of (next6 v))))
      let vt1_of (v : Fin 6) : M6 := (vt2_of v).diff (b1_of v)
      have htrig_vt2 : ∀ v ∈ trigC, ∃ i : Fin 6, ({f v, q} : Blk) ∈ N i ∧ (vt2_of v).get i = true ∧
          (d T q = 1 → (vt1_of v).get i = true) := fun v hv => by
        obtain ⟨i, hiN, hitr⟩ := (mem_filter.mp hv).2
        have hnotv : (m6Of (F v)).get i = false := by
          cases h : (m6Of (F v)).get i; rfl
          exact absurd (mem_union_right _ (mem_nCols_iff.mpr ⟨{f v, q}, hiN, by simp⟩))
            (mem_sdiff.mp ((m6Of_get_true _ _).mp h)).2
        have hor : ((m6Of (F (prev6 v))).get i || (m6Of (F (next6 v))).get i) = true := by
          rcases hitr with h | h
          · rw [(m6Of_get_true _ _).mpr h]; rfl
          · rw [(m6Of_get_true _ _).mpr h]; simp
        have hno_m4 : ∀ u : Fin 6, ({f u, f v} : Blk) ∈ E6 T N →
            ((m6Of (F u)).get i && (uX_of u).get i) = false := fun u huv => by
          cases h1 : (m6Of (F u)).get i; rfl
          cases h2 : (uX_of u).get i; rfl
          obtain ⟨x, hx, hix⟩ := mem_biUnion.mp ((m6Of_get_true _ _).mp h2)
          obtain ⟨hxu, hxe⟩ := mem_erase.mp hx
          have hqx : ({q, f x} : Blk) ∈ E6 T N := by rw [pair_comm]; exact (mem_filter.mp hxe).2
          have hu6 : 6 ≤ dE T N (f u) := by have := (mem_filter.mp (hB u)).2; omega
          exact absurd (min_M4 hN hmin hu6 (fun h => hxu (hinj h).symm) huv hqx
            ((m6Of_get_true _ _).mp h1) hix hiN) id
        have hvt2_i : (vt2_of v).get i = true := by
          dsimp only [vt2_of]
          rw [m6_get_diff, m6_get_diff, m6_get_or, m6_get_or, m6_get_and, m6_get_and,
              hor, hnotv, hno_m4 (prev6 v) (by rw [pair_comm]; exact hf_prev v),
              hno_m4 (next6 v) (by rw [pair_comm]; exact hf_next v)]; rfl
        refine ⟨i, hiN, hvt2_i, fun hq1 => ?_⟩
        dsimp only [vt1_of, b1_of]
        rw [m6_get_diff, hvt2_i, m6_get_or]
        have hnotb : ∀ u : Fin 6, ({f u, f v} : Blk) ∈ E6 T N → (p3 (m6Of (F u))).get i = false := fun u huv => by
          dsimp only [p3]; split_ifs with h3
          · cases h : (m6Of (F u)).get i; rfl
            have hu3 : 3 ≤ (F u).card := by rw [← m6Of_pop]; exact Nat.ble_eq.mp h3
            have hu2 : 2 ≤ d T (f u) := by have := (hF_props u).1; omega
            have := min_M3_B6_2 hN hmin hle6 (hB u) hu2 huv ((m6Of_get_true _ _).mp h) hiN (by omega); omega
          · fin_cases i <;> rfl
        rw [hnotb (prev6 v) (by rw [pair_comm]; exact hf_prev v),
            hnotb (next6 v) (by rw [pair_comm]; exact hf_next v)]; rfl
      have huv_le : ∀ v ∈ trigC, (eC.biUnion F ∪ F v).card + (freeCols c N q).card ≤ 6 := fun v hv => by
        have hsub : eC.biUnion F ∪ F v ⊆ (eC ∪ trigC).biUnion F :=
          union_subset (biUnion_subset_biUnion_of_subset_left F subset_union_left)
            (subset_biUnion_of_mem F (mem_union_right _ hv))
        have := card_le_card hsub; omega
      let ok2 (v : Fin 6) : Bool := !e.get v && (vt2_of v).nonempty && Nat.ble (uE.or (m6Of (F v))).pop 4
      let ok1 (v : Fin 6) : Bool := !e.get v && (vt1_of v).nonempty && Nat.ble (uE.or (m6Of (F v))).pop 5
      have hr_eq :
          r1 = bNat (ok2 0) + bNat (ok2 1) + bNat (ok2 2) + bNat (ok2 3) + bNat (ok2 4) + bNat (ok2 5) ∧
          (∀ (v : Fin 6) (i : Fin 6), ok2 v = true → (vt2_of v).get i = true → r2.get i = true) ∧
          r3 = bNat (ok1 0) + bNat (ok1 1) + bNat (ok1 2) + bNat (ok1 3) + bNat (ok1 4) + bNat (ok1 5) ∧
          (∀ (v : Fin 6) (i : Fin 6), ok1 v = true → (vt1_of v).get i = true → r4.get i = true) := by
        have hx0 : uX0 = uX_of 0 := huX_eq 0; have hx1 : uX1 = uX_of 1 := huX_eq 1
        have hx2 : uX2 = uX_of 2 := huX_eq 2; have hx3 : uX3 = uX_of 3 := huX_eq 3
        have hx4 : uX4 = uX_of 4 := huX_eq 4; have hx5 : uX5 = uX_of 5 := huX_eq 5
        have hr1_eq : r1 = 0 + bNat (ok2 0) + bNat (ok2 1) + bNat (ok2 2) + bNat (ok2 3) + bNat (ok2 4) + bNat (ok2 5) := by
          dsimp only [r1, ok2_fn, vt2_fn]; rw [hx0, hx1, hx2, hx3, hx4, hx5]; rfl
        have hr2_eq : r2 =
            orIf (ok2 5) (orIf (ok2 4) (orIf (ok2 3) (orIf (ok2 2) (orIf (ok2 1)
              (orIf (ok2 0) M6.zero (vt2_of 0)) (vt2_of 1)) (vt2_of 2)) (vt2_of 3)) (vt2_of 4)) (vt2_of 5) := by
          dsimp only [r2, ok2_fn, vt2_fn]; rw [hx0, hx1, hx2, hx3, hx4, hx5]; rfl
        have hr3_eq : r3 = 0 + bNat (ok1 0) + bNat (ok1 1) + bNat (ok1 2) + bNat (ok1 3) + bNat (ok1 4) + bNat (ok1 5) := by
          dsimp only [r3, ok1_fn, vt1_fn, vt2_fn]; rw [hx0, hx1, hx2, hx3, hx4, hx5]; rfl
        have hr4_eq : r4 =
            orIf (ok1 5) (orIf (ok1 4) (orIf (ok1 3) (orIf (ok1 2) (orIf (ok1 1)
              (orIf (ok1 0) M6.zero (vt1_of 0)) (vt1_of 1)) (vt1_of 2)) (vt1_of 3)) (vt1_of 4)) (vt1_of 5) := by
          dsimp only [r4, ok1_fn, vt1_fn, vt2_fn]; rw [hx0, hx1, hx2, hx3, hx4, hx5]; rfl
        refine ⟨by rw [hr1_eq]; omega, fun v i hok hi => ?_, by rw [hr3_eq]; omega, fun v i hok hi => ?_⟩
        · rw [hr2_eq]; simp only [orIf_get]
          rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 by fin_cases v <;> decide) with
            rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hok, hi]
        · rw [hr4_eq]; simp only [orIf_get]
          rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 by fin_cases v <;> decide) with
            rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hok, hi]
      obtain ⟨hr1, hr2, hr3, hr4⟩ := hr_eq
      by_cases hq2 : d T q = 2
      · have hok2_mem : ∀ v ∈ trigC, ok2 v = true := fun v hv => by
          obtain ⟨i, _, hi2, _⟩ := htrig_vt2 v hv
          have hnotE : v ∉ eC := fun h => disjoint_left.mp hdisj_et h hv
          have he_f : e.get v = false := by rw [m6Of_get, decide_eq_false hnotE]
          have hne : (vt2_of v).nonempty = true := (m6_nonempty_iff _).mpr ⟨i, hi2⟩
          have hpop4 : (uE.or (m6Of (F v))).pop ≤ 4 := by
            rw [show uE = m6Of (eC.biUnion F) from huE_eq, m6Of_or, m6Of_pop]; have := huv_le v hv; omega
          simp only [ok2, he_f, Bool.not_false, Bool.true_and, hne, Nat.ble_eq.mpr hpop4]
        have ht_le_r1 : trigC.card ≤ r1 := by
          rw [hr1]
          have h1 : trigC.card = ∑ v : Fin 6, if v ∈ trigC then 1 else 0 := by
            rw [← card_filter]; congr 1; ext v; simp
          rw [h1, Fin.sum_univ_six]
          have hb : ∀ v : Fin 6, (if v ∈ trigC then 1 else 0) ≤ bNat (ok2 v) := fun v => by
            by_cases hv : v ∈ trigC; simp [hv, hok2_mem v hv, bNat]; simp [hv]
          have := hb 0; have := hb 1; have := hb 2; have := hb 3; have := hb 4; have := hb 5; omega
        have ht_le_r2 : trigC.card ≤ r2.pop := by
          choose col hcol using htrig_vt2
          let Cset : Finset (Fin 6) := trigC.attach.image fun v => col v.1 v.2
          have hinjC : Set.InjOn (fun v : ↑trigC => col v.1 v.2) (trigC.attach : Set ↑trigC) := fun v1 _ v2 _ heq => by
            dsimp only at heq
            apply Subtype.ext; by_contra hne
            have hN1 := (hcol v1.1 v1.2).1; have hN2 : ({f v2.1, q} : Blk) ∈ N (col v1.1 v1.2) := by rw [heq]; exact (hcol v2.1 v2.2).1
            have hne_e : ({f v1.1, q} : Blk) ≠ {f v2.1, q} := fun h => by
              have hv1_in : f v1.1 ∈ ({f v2.1, q} : Blk) := h ▸ (by simp)
              rcases mem_insert.mp hv1_in with h' | h'
              · exact hne (hinj h')
              · exact hq_notC v1.1 (mem_singleton.mp h').symm
            exact disjoint_left.mp (Compat6.hmatch hN _ _ hN1 _ hN2 hne_e)
              (mem_insert_of_mem (mem_singleton_self q)) (mem_insert_of_mem (mem_singleton_self q))
          have hcard : trigC.card = Cset.card := by rw [card_image_of_injOn hinjC, card_attach]
          rw [hcard]
          exact m6_pop_ge fun i hi => by
            obtain ⟨⟨v, hv⟩, _, rfl⟩ := mem_image.mp hi
            exact hr2 v _ (hok2_mem v hv) (hcol v hv).2.1
        have ht2_ge : trigC.card ≤ t2 := le_min (by omega) (le_min ht_le_r1 ht_le_r2)
        have ht2_pos : Nat.ble 1 t2 = true := Nat.ble_eq.mpr (by omega)
        refine le_trans ?_ hb2_le_fin
        dsimp only [b2]; rw [if_pos ht2_pos, show s = eC.card from hs_eq]
        exact le_trans (by omega) (Nat.le_max_right _ _)
      · have hq1 : d T q = 1 := by omega
        have hok1_mem : ∀ v ∈ trigC, ok1 v = true := fun v hv => by
          obtain ⟨i, _, _, hi1⟩ := htrig_vt2 v hv
          have hnotE : v ∉ eC := fun h => disjoint_left.mp hdisj_et h hv
          have he_f : e.get v = false := by rw [m6Of_get, decide_eq_false hnotE]
          have hne : (vt1_of v).nonempty = true := (m6_nonempty_iff _).mpr ⟨i, hi1 hq1⟩
          have hpop5 : (uE.or (m6Of (F v))).pop ≤ 5 := by
            rw [show uE = m6Of (eC.biUnion F) from huE_eq, m6Of_or, m6Of_pop]; have := huv_le v hv; omega
          simp only [ok1, he_f, Bool.not_false, Bool.true_and, hne, Nat.ble_eq.mpr hpop5]
        have ht_le_r3 : trigC.card ≤ r3 := by
          rw [hr3]
          have h1 : trigC.card = ∑ v : Fin 6, if v ∈ trigC then 1 else 0 := by
            rw [← card_filter]; congr 1; ext v; simp
          rw [h1, Fin.sum_univ_six]
          have hb : ∀ v : Fin 6, (if v ∈ trigC then 1 else 0) ≤ bNat (ok1 v) := fun v => by
            by_cases hv : v ∈ trigC; simp [hv, hok1_mem v hv, bNat]; simp [hv]
          have := hb 0; have := hb 1; have := hb 2; have := hb 3; have := hb 4; have := hb 5; omega
        have ht_le_r4 : trigC.card ≤ r4.pop := by
          choose col hcol using htrig_vt2
          let Cset : Finset (Fin 6) := trigC.attach.image fun v => col v.1 v.2
          have hinjC : Set.InjOn (fun v : ↑trigC => col v.1 v.2) (trigC.attach : Set ↑trigC) := fun v1 _ v2 _ heq => by
            dsimp only at heq
            apply Subtype.ext; by_contra hne
            have hN1 := (hcol v1.1 v1.2).1; have hN2 : ({f v2.1, q} : Blk) ∈ N (col v1.1 v1.2) := by rw [heq]; exact (hcol v2.1 v2.2).1
            have hne_e : ({f v1.1, q} : Blk) ≠ {f v2.1, q} := fun h => by
              have hv1_in : f v1.1 ∈ ({f v2.1, q} : Blk) := h ▸ (by simp)
              rcases mem_insert.mp hv1_in with h' | h'
              · exact hne (hinj h')
              · exact hq_notC v1.1 (mem_singleton.mp h').symm
            exact disjoint_left.mp (Compat6.hmatch hN _ _ hN1 _ hN2 hne_e)
              (mem_insert_of_mem (mem_singleton_self q)) (mem_insert_of_mem (mem_singleton_self q))
          have hcard : trigC.card = Cset.card := by rw [card_image_of_injOn hinjC, card_attach]
          rw [hcard]
          exact m6_pop_ge fun i hi => by
            obtain ⟨⟨v, hv⟩, _, rfl⟩ := mem_image.mp hi
            exact hr4 v _ (hok1_mem v hv) ((hcol v hv).2.2 hq1)
        have ht1_raw_ge : trigC.card ≤ t1_raw := le_min (by omega) (le_min ht_le_r3 ht_le_r4)
        have huAll_eq : uAllPop = (univ.biUnion F).card := by
          dsimp only [uAllPop]; simp only [m6Of_or, m6Of_pop]; congr 1; ext i
          simp only [mem_union, mem_biUnion, mem_univ, true_and]
          constructor
          · rintro (((h | h) | (h | h)) | (h | h))
            · exact ⟨0, h⟩
            · exact ⟨1, h⟩
            · exact ⟨2, h⟩
            · exact ⟨3, h⟩
            · exact ⟨4, h⟩
            · exact ⟨5, h⟩
          · rintro ⟨v, hv⟩; fin_cases v
            · exact Or.inl (Or.inl (Or.inl hv))
            · exact Or.inl (Or.inl (Or.inr hv))
            · exact Or.inl (Or.inr (Or.inl hv))
            · exact Or.inl (Or.inr (Or.inr hv))
            · exact Or.inr (Or.inl hv)
            · exact Or.inr (Or.inr hv)
        have ht1_ge : trigC.card ≤ t1 := by
          dsimp only [t1]; split_ifs with hc6
          · simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hc6
            have hs' : s = eC.card := hs_eq
            have h6U : 6 ≤ (univ.biUnion F).card := by rw [← huAll_eq]; exact hc6.2
            have hne6 : eC.card + trigC.card ≠ 6 := fun h => by
              have hun : eC ∪ trigC = univ := eq_univ_of_card _ (by rw [Fintype.card_fin, card_union_of_disjoint hdisj_et]; exact h)
              rw [hun] at hU_tot; omega
            omega
          · exact ht1_raw_ge
        have ht1_pos : Nat.ble 1 t1 = true := Nat.ble_eq.mpr (by omega)
        rw [if_pos ht1_pos, show s = eC.card from hs_eq]
        exact le_trans (by omega) (Nat.le_max_right _ _)

/- Main proof of H3 (`no_C6`) -/

set_option maxHeartbeats 800000 in
private theorem no_C6 :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro T hT _x _y _hyx _hx _hy h8 _h12 c hc _hpair N hN hmin hle6 _hno3 f hinj hB hedge hshort
  -- Normalize (F 0, F 1, F 2) via 5-block color permutation σ
  have hf01E : ({f 0, f 1} : Blk) ∈ E6 T N := (hedge 0 1).mpr (Or.inl rfl)
  have hf12E : ({f 1, f 2} : Blk) ∈ E6 T N := (hedge 1 2).mpr (Or.inl rfl)
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_color_perm3 (freeCols c N (f 0)) (freeCols c N (f 1)) (freeCols c N (f 2))
    (min_M1 hN hmin hf01E) (min_M1 hN hmin hf12E)
  let c' : ↑T → Fin 6 := σ ∘ c
  let N' : Fin 6 → Spc := fun i => N (σ.symm i)
  have hc' : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B :=
    fun A B hne hneI h => hc A B hne hneI (σ.injective h)
  have hN' : Compat6 T c' N' := perm_Compat6 hN σ
  have hU_eq : U6 N' = U6 N := perm_U6 N σ
  have hE_eq : E6 T N' = E6 T N := by unfold E6; rw [hU_eq]
  have hdE_eq : ∀ v : Pt, dE T N' v = dE T N v := fun v => by unfold dE; rw [hE_eq]
  have hB_eq : B6 T N' = B6 T N := by unfold B6; ext v; simp [hdE_eq]
  have hscore_eq : ∀ M : Fin 6 → Spc, score6 T (fun i => M (σ i)) = score6 T M := fun M => by
    have hU' : U6 (fun i => M (σ i)) = U6 M := perm_U6 M σ.symm
    have hE' : E6 T (fun i => M (σ i)) = E6 T M := by simp [E6, hU']
    have hdE' : ∀ v, dE T (fun i => M (σ i)) v = dE T M v := fun v => by simp [dE, hE']
    have hB' : B6 T (fun i => M (σ i)) = B6 T M := by ext v; simp [B6, hdE']
    have hov' : over6 T (fun i => M (σ i)) = over6 T M := by simp [over6, hdE']
    have hB2' : B6_2 T (fun i => M (σ i)) = B6_2 T M := by simp [B6_2, hB']
    have hEB' : E_B6 T (fun i => M (σ i)) = E_B6 T M := by simp [E_B6, hE', hB']
    simp [score6, hov', hB', hB2', hEB', hE']
  have hmin' : ∀ M : Fin 6 → Spc, Compat6 T c' M → score6 T N' ≤ score6 T M := fun M hM => by
    have hM0 : Compat6 T c (fun i => M (σ i)) := by
      have h := perm_Compat6 hM σ.symm
      have hc0 : (⇑σ.symm ∘ c') = c := by funext A; exact σ.symm_apply_apply (c A)
      simpa only [hc0, Equiv.symm_symm] using h
    have h1 := hmin _ hM0
    have h2 : score6 T N' = score6 T N := by
      have := hscore_eq N'; simpa only [N', Equiv.symm_apply_apply] using this.symm
    rw [h2, ← hscore_eq M]; exact h1
  have hle6' : ∀ v : Pt, dE T N' v ≤ 6 := fun v => by rw [hdE_eq]; exact hle6 v
  have hB' : ∀ i : Fin 6, f i ∈ B6 T N' := fun i => hB_eq.symm ▸ hB i
  have hedge' : ∀ i j : Fin 6, ({f i, f j} : Blk) ∈ E6 T N' ↔ (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val :=
    fun i j => by rw [hE_eq]; exact hedge i j
  have hshort' : ∀ q ∈ B6 T N', (∀ i : Fin 6, q ≠ f i) →
      (univ.filter fun i : Fin 6 => ({q, f i} : Blk) ∈ E6 T N').card ≤ 1 := by
    intro q hq; rw [hB_eq] at hq; simp only [hE_eq]; exact hshort q hq
  -- Set up F and fs
  let F (v : Fin 6) : Finset (Fin 6) := freeCols c' N' (f v)
  let fm (v : Fin 6) : M6 := m6Of (F v)
  let fs : F6 := (fm 0, fm 1, fm 2, fm 3, fm 4, fm 5)
  have hF_props : ∀ v : Fin 6, (F v).card = d T (f v) + 1 ∧ 2 * d T (f v) + degN N' (f v) = 5 ∧
      (d T (f v) = 1 ∨ d T (f v) = 2) := fun v => by
    have h6 : dE T N' (f v) = 6 := (mem_filter.mp (hB' v)).2
    have h1 := dE_eq hT hN' (f v)
    have h2 : (F v).card + d T (f v) + degN N' (f v) = 6 := card_freeCols hc' hN' (f v)
    have h3 := Packing.full hT (f v)
    exact ⟨by omega, by omega, by omega⟩
  have hpop_F : ∀ v : Fin 6, (fm v).pop = (F v).card := fun v => m6Of_pop (F v)
  have hdT_pop : ∀ v : Fin 6, (fm v).pop - 1 = d T (f v) := fun v => by rw [hpop_F v, (hF_props v).1]; omega
  have hdegN_eq : ∀ v : Fin 6, degN_m (fm v) = degN N' (f v) := fun v => by
    unfold degN_m; rw [hpop_F v]; have := (hF_props v).1; have := (hF_props v).2.1; omega
  have hf_prev : ∀ v : Fin 6, ({f v, f (prev6 v)} : Blk) ∈ E6 T N' := fun v =>
    (hedge' v (prev6 v)).mpr (by fin_cases v <;> decide)
  have hf_next : ∀ v : Fin 6, ({f v, f (next6 v)} : Blk) ∈ E6 T N' := fun v =>
    (hedge' v (next6 v)).mpr (by fin_cases v <;> decide)
  have hF_disj : ∀ v : Fin 6, Disjoint (F v) (F (next6 v)) := fun v => min_M1 hN' hmin' (hf_next v)
  have hfm_disj : ∀ v : Fin 6, (fm v).disj (fm (next6 v)) = true := fun v => (m6Of_disj _ _).mpr (hF_disj v)
  have hmem23 : ∀ v : Fin 6, fm v ∈ allM6_23 := fun v =>
    m6Of_mem_allM6_23 (F v) (by have := (hF_props v).1; rcases (hF_props v).2.2 with h | h <;> omega)
  have hmem_p : ∀ {p0 p1 p2 : M6}, fm 0 = p0 → fm 1 = p1 → fm 2 = p2 → fs ∈ allF6_p p0 p1 p2 :=
    fun {p0 p1 p2} hp0 hp1 hp2 => by
      simp only [allF6_p, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true]
      refine ⟨fm 3, ⟨hmem23 3, hp2 ▸ hfm_disj 2⟩, fm 4, ⟨hmem23 4, hfm_disj 3⟩,
        fm 5, ⟨hmem23 5, hfm_disj 4, hp0 ▸ hfm_disj 5⟩, by simp [fs, hp0, hp1, hp2]⟩
  -- Prove checkOne6 fs = true via the 14 canonical (p0, p1, p2) theorems
  have h0_img : F 0 = (freeCols c N (f 0)).image σ := perm_freeCols σ (f 0)
  have h1_img : F 1 = (freeCols c N (f 1)).image σ := perm_freeCols σ (f 1)
  have h2_img : F 2 = (freeCols c N (f 2)).image σ := perm_freeCols σ (f 2)
  have hc0_eq : (F 0).card = (freeCols c N (f 0)).card := by rw [h0_img, card_image_of_injective _ σ.injective]
  have hc1_eq : (F 1).card = (freeCols c N (f 1)).card := by rw [h1_img, card_image_of_injective _ σ.injective]
  have hc2_eq : (F 2).card = (freeCols c N (f 2)).card := by rw [h2_img, card_image_of_injective _ σ.injective]
  have hF0_mem : ∀ i : Fin 6, i ∈ F 0 ↔ i.val < (F 0).card := fun i => by
    rw [hc0_eq, h0_img]; constructor
    · intro hi; obtain ⟨j, hj, rfl⟩ := mem_image.mp hi; exact (hσ0 j).mp hj
    · intro hi; exact mem_image.mpr ⟨σ.symm i, (hσ0 _).mpr (by simpa using hi), σ.apply_symm_apply i⟩
  have hF1_mem : ∀ i : Fin 6, i ∈ F 1 ↔ (F 0).card ≤ i.val ∧ i.val < (F 0).card + (F 1).card := fun i => by
    rw [hc0_eq, hc1_eq, h1_img]; constructor
    · intro hi; obtain ⟨j, hj, rfl⟩ := mem_image.mp hi; exact (hσ1 j).mp hj
    · intro hi; exact mem_image.mpr ⟨σ.symm i, (hσ1 _).mpr (by simpa using hi), σ.apply_symm_apply i⟩
  let kA := (freeCols c N (f 0) ∩ freeCols c N (f 2)).card
  let kC := (freeCols c N (f 2) \ freeCols c N (f 0)).card
  have hkAC_sum : kA + kC = (F 2).card := by
    rw [hc2_eq]; dsimp only [kA, kC]; rw [inter_comm]
    exact card_inter_add_card_sdiff (freeCols c N (f 2)) (freeCols c N (f 0))
  have hkA_le : kA ≤ (F 0).card := by rw [hc0_eq]; exact card_le_card inter_subset_left
  have hkC_le : (F 0).card + (F 1).card + kC ≤ 6 := by
    rw [hc0_eq, hc1_eq]
    have hd01 : Disjoint (freeCols c N (f 0)) (freeCols c N (f 1)) := min_M1 hN hmin hf01E
    have hd2 : Disjoint (freeCols c N (f 0) ∪ freeCols c N (f 1)) (freeCols c N (f 2) \ freeCols c N (f 0)) :=
      disjoint_union_left.mpr ⟨disjoint_sdiff_self_right,
        disjoint_of_subset_right sdiff_subset (min_M1 hN hmin hf12E)⟩
    have h1 := card_le_univ ((freeCols c N (f 0) ∪ freeCols c N (f 1)) ∪ (freeCols c N (f 2) \ freeCols c N (f 0)))
    rw [Fintype.card_fin, card_union_of_disjoint hd2, card_union_of_disjoint hd01] at h1; exact h1
  have hF2_mem : ∀ i : Fin 6, i ∈ F 2 ↔
      i.val < kA ∨ ((F 0).card + (F 1).card ≤ i.val ∧ i.val < (F 0).card + (F 1).card + kC) := fun i => by
    rw [hc0_eq, hc1_eq, h2_img]; constructor
    · intro hi; obtain ⟨j, hj, rfl⟩ := mem_image.mp hi; exact (hσ2 j).mp hj
    · intro hi; exact mem_image.mpr ⟨σ.symm i, (hσ2 _).mpr (by simpa using hi), σ.apply_symm_apply i⟩
  have hchk : checkOne6 fs = true := by
    have hc0 := (hF_props 0).1; have hc1 := (hF_props 1).1; have hc2 := (hF_props 2).1
    rcases (hF_props 0).2.2 with hd0 | hd0 <;> rcases (hF_props 1).2.2 with hd1 | hd1 <;>
      rcases (hF_props 2).2.2 with hd2 | hd2
    · -- (2, 2, 2): kA in {0, 1, 2}
      have hf0 : fm 0 = m01 := hm_eq_m6Of _ _ fun i => by rw [hF0_mem i, hc0, hd0]; fin_cases i <;> decide
      have hf1 : fm 1 = m23 := hm_eq_m6Of _ _ fun i => by rw [hF1_mem i, hc0, hc1, hd0, hd1]; fin_cases i <;> decide
      have hk : kA = 0 ∨ kA = 1 ∨ kA = 2 := by omega
      rcases hk with h | h | h
      · have hk2 : kC = 2 := by omega
        have hf2 : fm 2 = m45 := hm_eq_m6Of _ _ fun i => by rw [hF2_mem i, hc0, hc1, hd0, hd1, h, hk2]; fin_cases i <;> decide
        exact List.all_eq_true.mp c_0 fs (hmem_p hf0 hf1 hf2)
      · have hk2 : kC = 1 := by omega
        have hf2 : fm 2 = m04 := hm_eq_m6Of _ _ fun i => by rw [hF2_mem i, hc0, hc1, hd0, hd1, h, hk2]; fin_cases i <;> decide
        exact List.all_eq_true.mp c_1 fs (hmem_p hf0 hf1 hf2)
      · have hk2 : kC = 0 := by omega
        have hf2 : fm 2 = m01 := hm_eq_m6Of _ _ fun i => by rw [hF2_mem i, hc0, hc1, hd0, hd1, h, hk2]; fin_cases i <;> decide
        exact List.all_eq_true.mp c_2 fs (hmem_p hf0 hf1 hf2)
    · -- (2, 2, 3): kA in {1, 2}
      have hf0 : fm 0 = m01 := hm_eq_m6Of _ _ fun i => by rw [hF0_mem i, hc0, hd0]; fin_cases i <;> decide
      have hf1 : fm 1 = m23 := hm_eq_m6Of _ _ fun i => by rw [hF1_mem i, hc0, hc1, hd0, hd1]; fin_cases i <;> decide
      have hk : kA = 1 ∨ kA = 2 := by omega
      rcases hk with h | h
      · have hk2 : kC = 2 := by omega
        have hf2 : fm 2 = m045 := hm_eq_m6Of _ _ fun i => by rw [hF2_mem i, hc0, hc1, hd0, hd1, h, hk2]; fin_cases i <;> decide
        exact List.all_eq_true.mp c_3 fs (hmem_p hf0 hf1 hf2)
      · have hk2 : kC = 1 := by omega
        have hf2 : fm 2 = m014 := hm_eq_m6Of _ _ fun i => by rw [hF2_mem i, hc0, hc1, hd0, hd1, h, hk2]; fin_cases i <;> decide
        exact List.all_eq_true.mp c_4 fs (hmem_p hf0 hf1 hf2)
    · -- (2, 3, 2): kA in {1, 2}
      have hf0 : fm 0 = m01 := hm_eq_m6Of _ _ fun i => by rw [hF0_mem i, hc0, hd0]; fin_cases i <;> decide
      have hf1 : fm 1 = m234 := hm_eq_m6Of _ _ fun i => by rw [hF1_mem i, hc0, hc1, hd0, hd1]; fin_cases i <;> decide
      have hk : kA = 1 ∨ kA = 2 := by omega
      rcases hk with h | h
      · have hk2 : kC = 1 := by omega
        have hf2 : fm 2 = m05 := hm_eq_m6Of _ _ fun i => by rw [hF2_mem i, hc0, hc1, hd0, hd1, h, hk2]; fin_cases i <;> decide
        exact List.all_eq_true.mp c_5 fs (hmem_p hf0 hf1 hf2)
      · have hk2 : kC = 0 := by omega
        have hf2 : fm 2 = m01 := hm_eq_m6Of _ _ fun i => by rw [hF2_mem i, hc0, hc1, hd0, hd1, h, hk2]; fin_cases i <;> decide
        exact List.all_eq_true.mp c_6 fs (hmem_p hf0 hf1 hf2)
    · -- (2, 3, 3): kA = 2, kC = 1
      have hf0 : fm 0 = m01 := hm_eq_m6Of _ _ fun i => by rw [hF0_mem i, hc0, hd0]; fin_cases i <;> decide
      have hf1 : fm 1 = m234 := hm_eq_m6Of _ _ fun i => by rw [hF1_mem i, hc0, hc1, hd0, hd1]; fin_cases i <;> decide
      have h : kA = 2 := by omega
      have hk2 : kC = 1 := by omega
      have hf2 : fm 2 = m015 := hm_eq_m6Of _ _ fun i => by rw [hF2_mem i, hc0, hc1, hd0, hd1, h, hk2]; fin_cases i <;> decide
      exact List.all_eq_true.mp c_7 fs (hmem_p hf0 hf1 hf2)
    · -- (3, 2, 2): kA in {1, 2}
      have hf0 : fm 0 = m012 := hm_eq_m6Of _ _ fun i => by rw [hF0_mem i, hc0, hd0]; fin_cases i <;> decide
      have hf1 : fm 1 = m34 := hm_eq_m6Of _ _ fun i => by rw [hF1_mem i, hc0, hc1, hd0, hd1]; fin_cases i <;> decide
      have hk : kA = 1 ∨ kA = 2 := by omega
      rcases hk with h | h
      · have hk2 : kC = 1 := by omega
        have hf2 : fm 2 = m05 := hm_eq_m6Of _ _ fun i => by rw [hF2_mem i, hc0, hc1, hd0, hd1, h, hk2]; fin_cases i <;> decide
        exact List.all_eq_true.mp c_8 fs (hmem_p hf0 hf1 hf2)
      · have hk2 : kC = 0 := by omega
        have hf2 : fm 2 = m01 := hm_eq_m6Of _ _ fun i => by rw [hF2_mem i, hc0, hc1, hd0, hd1, h, hk2]; fin_cases i <;> decide
        exact List.all_eq_true.mp c_9 fs (hmem_p hf0 hf1 hf2)
    · -- (3, 2, 3): kA in {2, 3}
      have hf0 : fm 0 = m012 := hm_eq_m6Of _ _ fun i => by rw [hF0_mem i, hc0, hd0]; fin_cases i <;> decide
      have hf1 : fm 1 = m34 := hm_eq_m6Of _ _ fun i => by rw [hF1_mem i, hc0, hc1, hd0, hd1]; fin_cases i <;> decide
      have hk : kA = 2 ∨ kA = 3 := by omega
      rcases hk with h | h
      · have hk2 : kC = 1 := by omega
        have hf2 : fm 2 = m015 := hm_eq_m6Of _ _ fun i => by rw [hF2_mem i, hc0, hc1, hd0, hd1, h, hk2]; fin_cases i <;> decide
        exact List.all_eq_true.mp c_10 fs (hmem_p hf0 hf1 hf2)
      · have hk2 : kC = 0 := by omega
        have hf2 : fm 2 = m012 := hm_eq_m6Of _ _ fun i => by rw [hF2_mem i, hc0, hc1, hd0, hd1, h, hk2]; fin_cases i <;> decide
        exact List.all_eq_true.mp c_11 fs (hmem_p hf0 hf1 hf2)
    · -- (3, 3, 2): kA = 2, kC = 0
      have hf0 : fm 0 = m012 := hm_eq_m6Of _ _ fun i => by rw [hF0_mem i, hc0, hd0]; fin_cases i <;> decide
      have hf1 : fm 1 = m345 := hm_eq_m6Of _ _ fun i => by rw [hF1_mem i, hc0, hc1, hd0, hd1]; fin_cases i <;> decide
      have h : kA = 2 := by omega
      have hk2 : kC = 0 := by omega
      have hf2 : fm 2 = m01 := hm_eq_m6Of _ _ fun i => by rw [hF2_mem i, hc0, hc1, hd0, hd1, h, hk2]; fin_cases i <;> decide
      exact List.all_eq_true.mp c_12 fs (hmem_p hf0 hf1 hf2)
    · -- (3, 3, 3): kA = 3, kC = 0
      have hf0 : fm 0 = m012 := hm_eq_m6Of _ _ fun i => by rw [hF0_mem i, hc0, hd0]; fin_cases i <;> decide
      have hf1 : fm 1 = m345 := hm_eq_m6Of _ _ fun i => by rw [hF1_mem i, hc0, hc1, hd0, hd1]; fin_cases i <;> decide
      have h : kA = 3 := by omega
      have hk2 : kC = 0 := by omega
      have hf2 : fm 2 = m012 := hm_eq_m6Of _ _ fun i => by rw [hF2_mem i, hc0, hc1, hd0, hd1, h, hk2]; fin_cases i <;> decide
      exact List.all_eq_true.mp c_13 fs (hmem_p hf0 hf1 hf2)
  -- Setup C, R, eC, nC, trigC, InPairs, degIn, uCR_v
  let C : Blk := univ.image f
  let R : Blk := univ \ C
  have hC_card : C.card = 6 := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hR_card : R.card = 6 := by rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin, hC_card]
  let isTrig (v : Fin 6) (i : Fin 6) : Prop := i ∈ F (prev6 v) ∨ i ∈ F (next6 v)
  let eC (q : Pt) : Finset (Fin 6) := univ.filter fun v : Fin 6 => ({f v, q} : Blk) ∈ E6 T N'
  let nC (q : Pt) : Finset (Fin 6) := univ.filter fun v : Fin 6 => ({f v, q} : Blk) ∈ U6 N'
  let trigC (q : Pt) : Finset (Fin 6) := univ.filter fun v : Fin 6 =>
    ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ isTrig v i
  let NE_fin : Finset (Fin 6 × Fin 6) := {(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 5)}
  let InPairs : Finset (Fin 6 × Fin 6) := NE_fin.filter fun p => ({f p.1, f p.2} : Blk) ∈ U6 N'
  let degIn (v : Fin 6) : Nat := (univ.filter fun w : Fin 6 => ({f v, f w} : Blk) ∈ U6 N').card
  let uCR_v (v : Fin 6) : Nat := (R.filter fun q => ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ ¬ isTrig v i).card
  -- Global double-counting identities (independent of checkOne6 branch!)
  have hsum_eC : ∑ q ∈ R, (eC q).card = 24 := by
    have hswap : ∑ q ∈ R, (eC q).card = ∑ v : Fin 6, (R.filter fun q => ({f v, q} : Blk) ∈ E6 T N').card := by
      simp only [eC, card_filter]; rw [sum_comm]
    rw [hswap]
    have hv4 : ∀ v : Fin 6, (R.filter fun q => ({f v, q} : Blk) ∈ E6 T N').card = 4 := fun v => by
      have card_Enbrs : (univ.filter fun q => ({f v, q} : Blk) ∈ E6 T N').card = dE T N' (f v) := by
        unfold dE
        refine card_bij (fun q _ => ({f v, q} : Blk))
          (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).2, by simp⟩)
          (fun q1 hq1 q2 hq2 h => by
            have hne1 : f v ≠ q1 := fun heq => by
              have h2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hq1).2).1).2
              rw [heq, pair_eq_singleton, card_singleton] at h2; omega
            have hq1_in : q1 ∈ ({f v, q2} : Blk) := h ▸ (by simp)
            rcases mem_insert.mp hq1_in with h' | h'
            · exact absurd h'.symm hne1
            · exact mem_singleton.mp h')
          (fun ee he => by
            obtain ⟨heE, hve⟩ := mem_filter.mp he
            have hu_s : (ee.erase (f v)).card = 1 := by
              rw [card_erase_of_mem hve]; have := (mem_filter.mp (mem_sdiff.mp heE).1).2; omega
            obtain ⟨w, hw⟩ := card_eq_one.mp hu_s
            have heq : ee = {f v, w} := by rw [← insert_erase hve, hw]
            exact ⟨w, mem_filter.mpr ⟨mem_univ _, heq ▸ heE⟩, heq.symm⟩)
      have hE6 : (univ.filter fun q => ({f v, q} : Blk) ∈ E6 T N').card = 6 := by
        rw [card_Enbrs]; exact (mem_filter.mp (hB' v)).2
      have hsplit : (univ.filter fun q => ({f v, q} : Blk) ∈ E6 T N') =
          (C.filter fun q => ({f v, q} : Blk) ∈ E6 T N') ∪ (R.filter fun q => ({f v, q} : Blk) ∈ E6 T N') := by
        ext q; simp only [R, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        exact ⟨fun h => if hC : q ∈ C then Or.inl ⟨hC, h⟩ else Or.inr ⟨hC, h⟩, fun h => h.elim And.right And.right⟩
      have hdisj : Disjoint (C.filter fun q => ({f v, q} : Blk) ∈ E6 T N')
          (R.filter fun q => ({f v, q} : Blk) ∈ E6 T N') :=
        disjoint_left.mpr fun q h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
      have hC2 : (C.filter fun q => ({f v, q} : Blk) ∈ E6 T N').card = 2 := by
        have hj12 : f (next6 v) ≠ f (prev6 v) := fun h => next6_ne_prev6 v (hinj h)
        have hset : (C.filter fun q => ({f v, q} : Blk) ∈ E6 T N') = {f (next6 v), f (prev6 v)} := by
          ext q; simp only [C, mem_filter, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨⟨w, rfl⟩, hE⟩
            rcases (adj6_iff_prev_next v w).mp ((hedge' v w).mp hE) with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨⟨next6 v, rfl⟩, hf_next v⟩
            · exact ⟨⟨prev6 v, rfl⟩, hf_prev v⟩
        rw [hset, card_pair hj12]
      rw [hsplit, card_union_of_disjoint hdisj, hC2] at hE6; omega
    rw [sum_congr rfl fun v _ => hv4 v, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_dT : 24 - (d T (f 0) + d T (f 1) + d T (f 2) + d T (f 3) + d T (f 4) + d T (f 5)) ≤ ∑ q ∈ R, d T q := by
    have h3T := sum_dT_eq_three_card hT
    have hun : (univ : Blk) = C ∪ R := (union_sdiff_of_subset (subset_univ C)).symm
    have hsp : ∑ q : Pt, d T q = (∑ q ∈ C, d T q) + ∑ q ∈ R, d T q := by rw [hun, sum_union disjoint_sdiff]
    have hCsum : ∑ q ∈ C, d T q = d T (f 0) + d T (f 1) + d T (f 2) + d T (f 3) + d T (f 4) + d T (f 5) := by
      rw [show C = univ.image f from rfl, sum_image (fun _ _ _ _ h => hinj h), Fin.sum_univ_six]
    omega
  have hsum_degIn : ∑ v : Fin 6, degIn v = 2 * InPairs.card := by
    unfold degIn
    have h1 : ∑ v : Fin 6, (univ.filter fun w : Fin 6 => ({f v, f w} : Blk) ∈ U6 N').card =
        ((univ : Finset (Fin 6 × Fin 6)).filter fun p => ({f p.1, f p.2} : Blk) ∈ U6 N').card := by
      rw [card_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun v _ => by rw [card_filter]
    rw [h1]
    let S_ord := (univ : Finset (Fin 6 × Fin 6)).filter fun p => ({f p.1, f p.2} : Blk) ∈ U6 N'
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
        have hna : ¬ ((a.val + 1) % 6 = b.val ∨ (b.val + 1) % 6 = a.val) := fun h => hnotE ((hedge' a b).mpr h)
        exact ⟨(mem_NE6_iff a b).mp ⟨hlt, hna⟩, hU⟩
      · rintro ⟨hNE, hU⟩; exact ⟨hU, ((mem_NE6_iff a b).mpr hNE).1⟩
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
      degN_m (fm 0) + degN_m (fm 1) + degN_m (fm 2) + degN_m (fm 3) + degN_m (fm 4) + degN_m (fm 5) := by
    have hswap : ∑ q ∈ R, (nC q).card = ∑ v : Fin 6, (R.filter fun q => ({f v, q} : Blk) ∈ U6 N').card := by
      simp only [nC, card_filter]; rw [sum_comm]
    rw [hswap, ← hsum_degIn, ← sum_add_distrib]
    have hv_eq : ∀ v : Fin 6, (R.filter fun q => ({f v, q} : Blk) ∈ U6 N').card + degIn v = degN_m (fm v) := fun v => by
      rw [hdegN_eq v, ← card_Nnbrs hN' (f v)]
      have hsplit : (univ.filter fun q => ({f v, q} : Blk) ∈ U6 N') =
          (R.filter fun q => ({f v, q} : Blk) ∈ U6 N') ∪ (C.filter fun q => ({f v, q} : Blk) ∈ U6 N') := by
        ext q; simp only [R, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        exact ⟨fun h => if hC : q ∈ C then Or.inr ⟨hC, h⟩ else Or.inl ⟨hC, h⟩, fun h => h.elim And.right And.right⟩
      have hdisj : Disjoint (R.filter fun q => ({f v, q} : Blk) ∈ U6 N')
          (C.filter fun q => ({f v, q} : Blk) ∈ U6 N') :=
        disjoint_left.mpr fun q h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
      have hCeq : (C.filter fun q => ({f v, q} : Blk) ∈ U6 N').card = degIn v := by
        unfold degIn; symm
        refine card_bij (fun w _ => f w)
          (fun w hw => mem_filter.mpr ⟨mem_image.mpr ⟨w, mem_univ _, rfl⟩, (mem_filter.mp hw).2⟩)
          (fun _ _ _ _ h => hinj h)
          (fun q hq => by
            obtain ⟨hqC, hqU⟩ := mem_filter.mp hq; obtain ⟨w, _, rfl⟩ := mem_image.mp hqC
            exact ⟨w, mem_filter.mpr ⟨mem_univ _, hqU⟩, rfl⟩)
      rw [hsplit, card_union_of_disjoint hdisj, hCeq]
    rw [sum_congr rfl fun v _ => hv_eq v, Fin.sum_univ_six]
  have hsum_trigC : (∑ q ∈ R, (trigC q).card) + (∑ v : Fin 6, uCR_v v) = ∑ q ∈ R, (nC q).card := by
    have h1 : ∑ q ∈ R, (trigC q).card =
        ∑ v : Fin 6, (R.filter fun q => ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ isTrig v i).card := by
      simp only [trigC, card_filter]; rw [sum_comm]
    have h2 : ∑ q ∈ R, (nC q).card = ∑ v : Fin 6, (R.filter fun q => ({f v, q} : Blk) ∈ U6 N').card := by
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
  -- Valid mask soundness for all 9 non-edges (both directions by pair_comm!)
  have hvm_02 : ∀ i, ({f 0, f 2} : Blk) ∈ N' i → (vmDist2 (fm 0) (fm 2) (fm 5) (fm 1) (fm 3)).get i = true :=
    fun _ h => vmDist2_get_true hN' hmin' hinj hB' hf_next (by rw [pair_comm]; exact hf_prev 0) (by rw [pair_comm]; exact hf_next 0)
      (hf_prev 2) (hf_next 2) (by decide) (by decide) (by decide) h
  have hvm_13 : ∀ i, ({f 1, f 3} : Blk) ∈ N' i → (vmDist2 (fm 1) (fm 3) (fm 0) (fm 2) (fm 4)).get i = true :=
    fun _ h => vmDist2_get_true hN' hmin' hinj hB' hf_next (by rw [pair_comm]; exact hf_prev 1) (by rw [pair_comm]; exact hf_next 1)
      (hf_prev 3) (hf_next 3) (by decide) (by decide) (by decide) h
  have hvm_24 : ∀ i, ({f 2, f 4} : Blk) ∈ N' i → (vmDist2 (fm 2) (fm 4) (fm 1) (fm 3) (fm 5)).get i = true :=
    fun _ h => vmDist2_get_true hN' hmin' hinj hB' hf_next (by rw [pair_comm]; exact hf_prev 2) (by rw [pair_comm]; exact hf_next 2)
      (hf_prev 4) (hf_next 4) (by decide) (by decide) (by decide) h
  have hvm_35 : ∀ i, ({f 3, f 5} : Blk) ∈ N' i → (vmDist2 (fm 3) (fm 5) (fm 2) (fm 4) (fm 0)).get i = true :=
    fun _ h => vmDist2_get_true hN' hmin' hinj hB' hf_next (by rw [pair_comm]; exact hf_prev 3) (by rw [pair_comm]; exact hf_next 3)
      (hf_prev 5) (hf_next 5) (by decide) (by decide) (by decide) h
  have hvm_40 : ∀ i, ({f 4, f 0} : Blk) ∈ N' i → (vmDist2 (fm 4) (fm 0) (fm 3) (fm 5) (fm 1)).get i = true :=
    fun _ h => vmDist2_get_true hN' hmin' hinj hB' hf_next (by rw [pair_comm]; exact hf_prev 4) (by rw [pair_comm]; exact hf_next 4)
      (hf_prev 0) (hf_next 0) (by decide) (by decide) (by decide) h
  have hvm_51 : ∀ i, ({f 5, f 1} : Blk) ∈ N' i → (vmDist2 (fm 5) (fm 1) (fm 4) (fm 0) (fm 2)).get i = true :=
    fun _ h => vmDist2_get_true hN' hmin' hinj hB' hf_next (by rw [pair_comm]; exact hf_prev 5) (by rw [pair_comm]; exact hf_next 5)
      (hf_prev 1) (hf_next 1) (by decide) (by decide) (by decide) h
  have hvm_03 : ∀ i, ({f 0, f 3} : Blk) ∈ N' i → (vmOpp (fm 0) (fm 3) (fm 5) (fm 1) (fm 2) (fm 4)).get i = true :=
    fun _ h => vmOpp_get_true hN' hmin' hinj hB' (by rw [pair_comm]; exact hf_prev 0) (by rw [pair_comm]; exact hf_next 0)
      (hf_prev 3) (hf_next 3) (by decide) (by decide) (by decide) (by decide) h
  have hvm_14 : ∀ i, ({f 1, f 4} : Blk) ∈ N' i → (vmOpp (fm 1) (fm 4) (fm 0) (fm 2) (fm 3) (fm 5)).get i = true :=
    fun _ h => vmOpp_get_true hN' hmin' hinj hB' (by rw [pair_comm]; exact hf_prev 1) (by rw [pair_comm]; exact hf_next 1)
      (hf_prev 4) (hf_next 4) (by decide) (by decide) (by decide) (by decide) h
  have hvm_25 : ∀ i, ({f 2, f 5} : Blk) ∈ N' i → (vmOpp (fm 2) (fm 5) (fm 1) (fm 3) (fm 4) (fm 0)).get i = true :=
    fun _ h => vmOpp_get_true hN' hmin' hinj hB' (by rw [pair_comm]; exact hf_prev 2) (by rw [pair_comm]; exact hf_next 2)
      (hf_prev 5) (hf_next 5) (by decide) (by decide) (by decide) (by decide) h
  -- Bridge A: 6 * InPairs.card + 3 * ∑ v, uCR_v v ≤ o1MaxIn6 fs
  have hIn_o1 : 6 * InPairs.card + 3 * (∑ v : Fin 6, uCR_v v) ≤ o1MaxIn6 fs := by
    have hvt_v : ∀ (v w1 w2 w3 : Fin 6) (ma mb mc : M6),
        (∀ w, w ≠ v → w ≠ prev6 v → w ≠ next6 v → w = w1 ∨ w = w2 ∨ w = w3) →
        (∀ i, ({f v, f w1} : Blk) ∈ N' i → ma.get i = true) →
        (∀ i, ({f v, f w2} : Blk) ∈ N' i → mb.get i = true) →
        (∀ i, ({f v, f w3} : Blk) ∈ N' i → mc.get i = true) →
        degIn v + uCR_v v ≤ vterm (fm v) (fm (prev6 v)) (fm (next6 v)) ma mb mc :=
      fun v w1 w2 w3 ma mb mc hnbrs hma hmb hmc => by
        let In_v := univ.filter fun w : Fin 6 => ({f v, f w} : Blk) ∈ U6 N'
        let Su := R.filter fun q => ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ ¬ isTrig v i
        have hcap : degIn v + uCR_v v ≤ degN_m (fm v) := by
          rw [hdegN_eq v, ← card_Nnbrs hN' (f v)]
          have hsub : (In_v.image f) ∪ Su ⊆ univ.filter fun q => ({f v, q} : Blk) ∈ U6 N' :=
            union_subset (fun q hq => by
              obtain ⟨w, hw, rfl⟩ := mem_image.mp hq; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩)
              (fun q hq => by
                obtain ⟨_, i, hi, _⟩ := mem_filter.mp hq
                exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨i, mem_univ _, hi⟩⟩)
          have hdisj : Disjoint (In_v.image f) Su := disjoint_left.mpr fun q h1 h2 => by
            obtain ⟨w, _, rfl⟩ := mem_image.mp h1
            exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_image.mpr ⟨w, mem_univ _, rfl⟩)
          have hle := card_le_card hsub
          rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj] at hle; exact hle
        have hIn_cols : ∀ w ∈ In_v, ∃ i : Fin 6, ({f v, f w} : Blk) ∈ N' i ∧ ((ma.or mb).or mc).get i = true := fun w hw => by
          obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_filter.mp hw).2
          have hne : w ≠ v := fun h => by
            have h2 := (mem_filter.mp (Compat6.hpairs hN' i hi)).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
          have hnotE : ({f v, f w} : Blk) ∉ E6 T N' := fun hE => (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
          have hnp : w ≠ prev6 v := fun h => hnotE (h ▸ hf_prev v)
          have hnn : w ≠ next6 v := fun h => hnotE (h ▸ hf_next v)
          refine ⟨i, hi, ?_⟩
          rw [m6_get_or, m6_get_or]
          rcases hnbrs w hne hnp hnn with rfl | rfl | rfl
          · simp [hma i hi]
          · simp [hmb i hi]
          · simp [hmc i hi]
        have hSu_cols : ∀ q ∈ Su, ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧
            ((fm v).or ((fm (prev6 v)).or (fm (next6 v)))).compl.get i = true := fun q hq => by
          obtain ⟨_, i, hi, hnt⟩ := mem_filter.mp hq
          refine ⟨i, hi, ?_⟩
          rw [m6_get_compl, m6_get_or, m6_get_or]
          have hnv : (fm v).get i = false := by
            cases h : (fm v).get i; rfl
            exact absurd (mem_union_right _ (mem_nCols_iff.mpr ⟨{f v, q}, hi, by simp⟩))
              (mem_sdiff.mp ((m6Of_get_true _ _).mp h)).2
          have hnm : (fm (prev6 v)).get i = false := by
            cases h : (fm (prev6 v)).get i; rfl; exact absurd (Or.inl ((m6Of_get_true _ _).mp h)) hnt
          have hnp : (fm (next6 v)).get i = false := by
            cases h : (fm (next6 v)).get i; rfl; exact absurd (Or.inr ((m6Of_get_true _ _).mp h)) hnt
          rw [hnv, hnm, hnp]; rfl
        -- Inject (In_v.image f) ∪ Su into Fin 6 by incident N-color!
        have hU_cols : ∀ q ∈ (In_v.image f) ∪ Su, ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧
            (((ma.or mb).or mc).or ((fm v).or ((fm (prev6 v)).or (fm (next6 v)))).compl).get i = true := fun q hq => by
          rcases mem_union.mp hq with h1 | h2
          · obtain ⟨w, hw, rfl⟩ := mem_image.mp h1
            obtain ⟨i, hi, hmi⟩ := hIn_cols w hw
            exact ⟨i, hi, by rw [m6_get_or, hmi]; rfl⟩
          · obtain ⟨i, hi, hmi⟩ := hSu_cols q h2
            exact ⟨i, hi, by rw [m6_get_or, hmi]; simp⟩
        have htot_pop : degIn v + uCR_v v ≤ (((ma.or mb).or mc).or ((fm v).or ((fm (prev6 v)).or (fm (next6 v)))).compl).pop := by
          let Uq := (In_v.image f) ∪ Su
          have hdisj : Disjoint (In_v.image f) Su := disjoint_left.mpr fun q h1 h2 => by
            obtain ⟨w, _, rfl⟩ := mem_image.mp h1
            exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_image.mpr ⟨w, mem_univ _, rfl⟩)
          have hUq_card : Uq.card = degIn v + uCR_v v := by
            rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj]
          choose col hcol using hU_cols
          let Cset := Uq.attach.image fun q => col q.1 q.2
          have hinjC : Set.InjOn (fun q : ↑Uq => col q.1 q.2) (Uq.attach : Set ↑Uq) := fun q1 _ q2 _ heq => by
            dsimp only at heq
            apply Subtype.ext; by_contra hne
            have hN1 := (hcol q1.1 q1.2).1; have hN2 : ({f v, q2.1} : Blk) ∈ N' (col q1.1 q1.2) := by rw [heq]; exact (hcol q2.1 q2.2).1
            have hne_e : ({f v, q1.1} : Blk) ≠ {f v, q2.1} := fun h => by
              have hq1_in : q1.1 ∈ ({f v, q2.1} : Blk) := h ▸ (by simp)
              rcases mem_insert.mp hq1_in with h' | h'
              · have h2 := (mem_filter.mp (Compat6.hpairs hN' _ hN1)).2
                rw [h', pair_eq_singleton, card_singleton] at h2; omega
              · exact hne (mem_singleton.mp h')
            exact disjoint_left.mp (Compat6.hmatch hN' _ _ hN1 _ hN2 hne_e)
              (mem_insert_self (f v) _) (mem_insert_self (f v) _)
          rw [← hUq_card, ← card_attach, ← card_image_of_injOn hinjC]
          exact m6_pop_ge fun i hi => by obtain ⟨⟨q, hq⟩, _, rfl⟩ := mem_image.mp hi; exact (hcol q hq).2
        have hIn_pop : degIn v ≤ ((ma.or mb).or mc).pop := by
          choose col hcol using hIn_cols
          let Cset := In_v.attach.image fun w => col w.1 w.2
          have hinjC : Set.InjOn (fun w : ↑In_v => col w.1 w.2) (In_v.attach : Set ↑In_v) := fun w1 _ w2 _ heq => by
            dsimp only at heq
            apply Subtype.ext; by_contra hne
            have hN1 := (hcol w1.1 w1.2).1; have hN2 : ({f v, f w2.1} : Blk) ∈ N' (col w1.1 w1.2) := by rw [heq]; exact (hcol w2.1 w2.2).1
            have hne_e : ({f v, f w1.1} : Blk) ≠ {f v, f w2.1} := fun h => by
              have hw1_in : f w1.1 ∈ ({f v, f w2.1} : Blk) := h ▸ (by simp)
              rcases mem_insert.mp hw1_in with h' | h'
              · have h2 := (mem_filter.mp (Compat6.hpairs hN' _ hN1)).2
                rw [h', pair_eq_singleton, card_singleton] at h2; omega
              · exact hne (hinj (mem_singleton.mp h'))
            exact disjoint_left.mp (Compat6.hmatch hN' _ _ hN1 _ hN2 hne_e)
              (mem_insert_self (f v) _) (mem_insert_self (f v) _)
          change In_v.card ≤ _
          rw [← card_attach, ← card_image_of_injOn hinjC]
          exact m6_pop_ge fun i hi => by obtain ⟨⟨w, hw⟩, _, rfl⟩ := mem_image.mp hi; exact (hcol w hw).2
        have hSu_pop : uCR_v v ≤ ((fm v).or ((fm (prev6 v)).or (fm (next6 v)))).compl.pop := by
          choose col hcol using hSu_cols
          let Cset := Su.attach.image fun q => col q.1 q.2
          have hinjC : Set.InjOn (fun q : ↑Su => col q.1 q.2) (Su.attach : Set ↑Su) := fun q1 _ q2 _ heq => by
            dsimp only at heq
            apply Subtype.ext; by_contra hne
            have hN1 := (hcol q1.1 q1.2).1; have hN2 : ({f v, q2.1} : Blk) ∈ N' (col q1.1 q1.2) := by rw [heq]; exact (hcol q2.1 q2.2).1
            have hne_e : ({f v, q1.1} : Blk) ≠ {f v, q2.1} := fun h => by
              have hq1_in : q1.1 ∈ ({f v, q2.1} : Blk) := h ▸ (by simp)
              rcases mem_insert.mp hq1_in with h' | h'
              · exact (mem_sdiff.mp (mem_filter.mp q1.2).1).2 (h' ▸ mem_image.mpr ⟨v, mem_univ _, rfl⟩)
              · exact hne (mem_singleton.mp h')
            exact disjoint_left.mp (Compat6.hmatch hN' _ _ hN1 _ hN2 hne_e)
              (mem_insert_self (f v) _) (mem_insert_self (f v) _)
          change Su.card ≤ _
          rw [← card_attach, ← card_image_of_injOn hinjC]
          exact m6_pop_ge fun i hi => by obtain ⟨⟨q, hq⟩, _, rfl⟩ := mem_image.mp hi; exact (hcol q hq).2
        have hIn_vn : degIn v ≤ bNat ma.nonempty + bNat mb.nonempty + bNat mc.nonempty := by
          have hsub : In_v ⊆ ({w1, w2, w3} : Finset (Fin 6)) := fun w hw => by
            obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_filter.mp hw).2
            have hne : w ≠ v := fun h => by
              have h2 := (mem_filter.mp (Compat6.hpairs hN' i hi)).2; rw [h, pair_eq_singleton, card_singleton] at h2; omega
            have hnotE : ({f v, f w} : Blk) ∉ E6 T N' := fun hE => (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
            rcases hnbrs w hne (fun h => hnotE (h ▸ hf_prev v)) (fun h => hnotE (h ▸ hf_next v)) with rfl | rfl | rfl <;> simp
          have h1 : In_v.card ≤ (if w1 ∈ In_v then 1 else 0) + (if w2 ∈ In_v then 1 else 0) + (if w3 ∈ In_v then 1 else 0) := by
            have hle := card_le_card (show In_v ⊆ (if w1 ∈ In_v then {w1} else ∅) ∪ ((if w2 ∈ In_v then {w2} else ∅) ∪ (if w3 ∈ In_v then {w3} else ∅)) from fun w hw => by
              rcases mem_insert.mp (hsub hw) with rfl | h2
              · simp [hw]
              · rcases mem_insert.mp h2 with rfl | h3
                · simp [hw]
                · rw [mem_singleton.mp h3] at hw ⊢; simp [hw])
            have hu1 := card_union_le (if w1 ∈ In_v then ({w1} : Finset (Fin 6)) else ∅) ((if w2 ∈ In_v then {w2} else ∅) ∪ (if w3 ∈ In_v then {w3} else ∅))
            have hu2 := card_union_le (if w2 ∈ In_v then ({w2} : Finset (Fin 6)) else ∅) (if w3 ∈ In_v then {w3} else ∅)
            have hc1 : (if w1 ∈ In_v then ({w1} : Finset (Fin 6)) else ∅).card = if w1 ∈ In_v then 1 else 0 := by split_ifs <;> simp
            have hc2 : (if w2 ∈ In_v then ({w2} : Finset (Fin 6)) else ∅).card = if w2 ∈ In_v then 1 else 0 := by split_ifs <;> simp
            have hc3 : (if w3 ∈ In_v then ({w3} : Finset (Fin 6)) else ∅).card = if w3 ∈ In_v then 1 else 0 := by split_ifs <;> simp
            omega
          have ha : (if w1 ∈ In_v then 1 else 0) ≤ bNat ma.nonempty := by
            split_ifs with hw1
            · obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_filter.mp hw1).2
              rw [(m6_nonempty_iff _).mpr ⟨i, hma i hi⟩]; rfl
            · exact Nat.zero_le _
          have hb : (if w2 ∈ In_v then 1 else 0) ≤ bNat mb.nonempty := by
            split_ifs with hw2
            · obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_filter.mp hw2).2
              rw [(m6_nonempty_iff _).mpr ⟨i, hmb i hi⟩]; rfl
            · exact Nat.zero_le _
          have hc' : (if w3 ∈ In_v then 1 else 0) ≤ bNat mc.nonempty := by
            split_ifs with hw3
            · obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_filter.mp hw3).2
              rw [(m6_nonempty_iff _).mpr ⟨i, hmc i hi⟩]; rfl
            · exact Nat.zero_le _
          change In_v.card ≤ _
          omega
        unfold vterm
        have hdin : degIn v ≤ Nat.min (degN_m (fm v))
            (Nat.min (bNat ma.nonempty + bNat mb.nonempty + bNat mc.nonempty) ((ma.or mb).or mc).pop) :=
          le_min (by omega) (le_min hIn_vn hIn_pop)
        exact le_min hcap (le_min htot_pop (by omega))
    have h0 := hvt_v 0 2 3 4 _ _ _ (nonadj6_list 0) hvm_02 hvm_03 (fun i h => hvm_40 i (by rw [pair_comm]; exact h))
    have h1 := hvt_v 1 3 4 5 _ _ _ (nonadj6_list 1) hvm_13 hvm_14 (fun i h => hvm_51 i (by rw [pair_comm]; exact h))
    have h2 := hvt_v 2 0 4 5 _ _ _ (nonadj6_list 2) (fun i h => hvm_02 i (by rw [pair_comm]; exact h)) hvm_24 hvm_25
    have h3 := hvt_v 3 0 1 5 _ _ _ (nonadj6_list 3) (fun i h => hvm_03 i (by rw [pair_comm]; exact h)) (fun i h => hvm_13 i (by rw [pair_comm]; exact h)) hvm_35
    have h4 := hvt_v 4 0 1 2 _ _ _ (nonadj6_list 4) hvm_40 (fun i h => hvm_14 i (by rw [pair_comm]; exact h)) (fun i h => hvm_24 i (by rw [pair_comm]; exact h))
    have h5 := hvt_v 5 1 2 3 _ _ _ (nonadj6_list 5) hvm_51 (fun i h => hvm_25 i (by rw [pair_comm]; exact h)) (fun i h => hvm_35 i (by rw [pair_comm]; exact h))
    dsimp only [prev6, next6] at h0 h1 h2 h3 h4 h5
    rw [Fin.sum_univ_six] at hsum_degIn ⊢
    unfold o1MaxIn6; dsimp only [fs]; omega
  -- Sum over R using fastMq1 and maxQ6
  have hsum_R_exp : ∑ q ∈ R, (2 * (eC q).card + 2 * d T q + 3 * (trigC q).card) =
      2 * (∑ q ∈ R, (eC q).card) + 2 * (∑ q ∈ R, d T q) + 3 * (∑ q ∈ R, (trigC q).card) := by
    simp only [sum_add_distrib, ← mul_sum]
  have hq_fast_sum : ∑ q ∈ R, (2 * (eC q).card + 2 * d T q + 3 * (trigC q).card) ≤ 6 * fastMq1 fs := by
    calc ∑ q ∈ R, (2 * (eC q).card + 2 * d T q + 3 * (trigC q).card)
        ≤ ∑ _q ∈ R, fastMq1 fs := sum_le_sum fun q hq =>
          bound_q_fast hT hc' hN' hmin' hle6' hinj hB' hedge' hshort' (fun v h =>
            (mem_sdiff.mp hq).2 (mem_image.mpr ⟨v, mem_univ _, h.symm⟩))
      _ = 6 * fastMq1 fs := by rw [sum_const, hR_card, smul_eq_mul]
  have hq_max_sum : ∑ q ∈ R, (2 * (eC q).card + 2 * d T q + 3 * (trigC q).card) ≤ 6 * maxQ6 fs := by
    calc ∑ q ∈ R, (2 * (eC q).card + 2 * d T q + 3 * (trigC q).card)
        ≤ ∑ _q ∈ R, maxQ6 fs := sum_le_sum fun q hq =>
          bound_q_max hT hc' hN' hmin' hle6' hinj hB' hedge' hshort' (fun v h =>
            (mem_sdiff.mp hq).2 (mem_image.mpr ⟨v, mem_univ _, h.symm⟩))
      _ = 6 * maxQ6 fs := by rw [sum_const, hR_card, smul_eq_mul]
  -- Unpack the 3 branches of checkOne6 fs = true!
  unfold checkOne6 at hchk
  dsimp only [fs] at hchk hIn_o1 hq_fast_sum hq_max_sum
  split_ifs at hchk with hbr1 hbr2
  · have hlt := Nat.blt_eq.mp hbr1
    rw [hdT_pop 0, hdT_pop 1, hdT_pop 2, hdT_pop 3, hdT_pop 4, hdT_pop 5] at hlt
    rw [hsum_R_exp, hsum_eC] at hq_fast_sum
    omega
  · have hlt := Nat.blt_eq.mp hbr2
    rw [hdT_pop 0, hdT_pop 1, hdT_pop 2, hdT_pop 3, hdT_pop 4, hdT_pop 5] at hlt
    rw [hsum_R_exp, hsum_eC] at hq_max_sum
    omega
  · -- Branch 3 (only 68 tuples): also prove 6 * InPairs.card + 3 * ∑ v, uCR_v v ≤ maxIn6 fs!
    have hlt := Nat.blt_eq.mp hchk
    rw [hdT_pop 0, hdT_pop 1, hdT_pop 2, hdT_pop 3, hdT_pop 4, hdT_pop 5] at hlt
    have hIn_rec : 6 * InPairs.card + 3 * (∑ v : Fin 6, uCR_v v) ≤ maxIn6 fs := by
      let edgeCol (a b : Fin 6) : Option (Fin 6) :=
        if h : ∃ i : Fin 6, ({f a, f b} : Blk) ∈ N' i then some (Classical.choose h) else none
      have hedgeCol_some : ∀ {a b : Fin 6} {i : Fin 6}, edgeCol a b = some i → ({f a, f b} : Blk) ∈ N' i := by
        intro a b i h
        by_cases hex : ∃ j : Fin 6, ({f a, f b} : Blk) ∈ N' j
        · simp only [edgeCol, dif_pos hex, Option.some.injEq] at h
          exact h ▸ Classical.choose_spec hex
        · simp only [edgeCol, dif_neg hex, reduceCtorEq] at h
      have hedgeCol_none : ∀ {a b : Fin 6}, edgeCol a b = none → ({f a, f b} : Blk) ∉ U6 N' := by
        intro a b h hU; unfold edgeCol at h; obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
        rw [dif_pos ⟨i, hi⟩] at h; cases h
      let stepAcc (acc : Nat × F6 × F6 × (Nat × Nat × Nat × Nat × Nat × Nat))
          (abm : Fin 6 × Fin 6 × M6) :=
        let (cnt, uc, ua, dg) := acc
        match edgeCol abm.1 abm.2.1 with
        | none => acc
        | some i =>
          (cnt + 1, upd6 uc i fun m => (m.set abm.1).set abm.2.1,
           upd6 (upd6 ua abm.1 fun m => m.set i) abm.2.1 fun m => m.set i,
           upd6 (upd6 dg abm.1 (· + 1)) abm.2.1 (· + 1))
      have hfold_mono : ∀ (l : List (Fin 6)) (P : Fin 6 → Bool) (g : Fin 6 → Nat) (b : Nat),
          b ≤ l.foldl (fun acc x => if P x = true then Nat.max acc (g x) else acc) b := fun l P g => by
        induction l with
        | nil => intro _; exact le_rfl
        | cons y ys ih =>
          intro b; simp only [List.foldl_cons]
          split_ifs
          · exact le_trans (Nat.le_max_left _ _) (ih _)
          · exact ih b
      have hrec : ∀ (l : List (Fin 6 × Fin 6 × M6)) (seen : Finset (Fin 6 × Fin 6))
          (cnt : Nat) (uc : F6) (ua : F6) (dg : Nat × Nat × Nat × Nat × Nat × Nat),
          (∀ p ∈ seen, p.1 < p.2 ∧ ({f p.1, f p.2} : Blk) ∈ U6 N') →
          (∀ p ∈ l, p.1 < p.2.1 ∧ (p.1, p.2.1) ∉ seen ∧
            ∀ i, ({f p.1, f p.2.1} : Blk) ∈ N' i → p.2.2.get i = true) →
          (l.map fun p => (p.1, p.2.1)).Nodup →
          cnt = seen.card →
          (∀ v : Fin 6, get6 dg v = (seen.filter fun p => p.1 = v ∨ p.2 = v).card) →
          (∀ (v : Fin 6) (i : Fin 6), (get6 ua v).get i = true ↔
            ∃ p ∈ seen, (p.1 = v ∨ p.2 = v) ∧ ({f p.1, f p.2} : Blk) ∈ N' i) →
          (∀ (i : Fin 6) (v : Fin 6), (get6 uc i).get v = true ↔
            ∃ p ∈ seen, (p.1 = v ∨ p.2 = v) ∧ ({f p.1, f p.2} : Blk) ∈ N' i) →
          let res := l.foldl stepAcc (cnt, uc, ua, dg)
          let seenF := seen ∪ (l.map fun p => (p.1, p.2.1)).toFinset.filter fun p => ({f p.1, f p.2} : Blk) ∈ U6 N'
          6 * res.1 + 3 * uCR6 (caps6 fs) (uns6 fs) res.2.2.2 res.2.2.1 ≤ maxInRec6 (caps6 fs) (uns6 fs) l cnt uc ua dg ∧
          res.1 = seenF.card ∧
          (∀ v : Fin 6, get6 res.2.2.2 v = (seenF.filter fun p => p.1 = v ∨ p.2 = v).card) ∧
          (∀ (v : Fin 6) (i : Fin 6), (get6 res.2.2.1 v).get i = true ↔
            ∃ p ∈ seenF, (p.1 = v ∨ p.2 = v) ∧ ({f p.1, f p.2} : Blk) ∈ N' i) := by
        intro l
        induction l with
        | nil =>
          intro seen cnt uc ua dg _ _ _ hcnt hdg hua _
          have hsf : seen ∪ (List.map (fun p : Fin 6 × Fin 6 × M6 => (p.1, p.2.1)) []).toFinset.filter
              (fun p => ({f p.1, f p.2} : Blk) ∈ U6 N') = seen := by simp
          simp only [List.foldl_nil, maxInRec6, hsf]
          exact ⟨le_rfl, hcnt, hdg, hua⟩
        | cons x rest ih =>
          rcases x with ⟨a, b, vm⟩
          intro seen cnt uc ua dg hseen hl hnod hcnt hdg hua huc
          obtain ⟨hab_lt, hab_notS, hab_vm⟩ := hl (a, b, vm) (List.mem_cons_self ..)
          dsimp only at hab_lt hab_notS hab_vm
          have hne_ab : a ≠ b := ne_of_lt hab_lt
          simp only [List.map_cons, List.nodup_cons] at hnod
          obtain ⟨hnot_rest, hrest_nod⟩ := hnod
          cases hec : edgeCol a b with
          | none =>
            have hnotU : ({f a, f b} : Blk) ∉ U6 N' := hedgeCol_none hec
            have hsf_eq : seen ∪ ((a, b) :: rest.map fun p => (p.1, p.2.1)).toFinset.filter (fun p => ({f p.1, f p.2} : Blk) ∈ U6 N') =
                seen ∪ (rest.map fun p => (p.1, p.2.1)).toFinset.filter (fun p => ({f p.1, f p.2} : Blk) ∈ U6 N') := by
              ext p; simp only [List.toFinset_cons, mem_union, mem_filter, mem_insert]
              constructor
              · rintro (h | ⟨rfl | hr, hU⟩)
                · exact Or.inl h
                · exact absurd hU hnotU
                · exact Or.inr ⟨hr, hU⟩
              · rintro (h | ⟨hr, hU⟩)
                · exact Or.inl h
                · exact Or.inr ⟨Or.inr hr, hU⟩
            have hstep_none : stepAcc (cnt, uc, ua, dg) (a, b, vm) = (cnt, uc, ua, dg) := by simp [stepAcc, hec]
            obtain ⟨h1, h2, h3, h4⟩ := ih seen cnt uc ua dg hseen
              (fun p hp => hl p (List.mem_cons_of_mem _ hp)) hrest_nod hcnt hdg hua huc
            simp only [List.foldl_cons, List.map_cons, hstep_none, hsf_eq]
            refine ⟨le_trans h1 ?_, h2, h3, h4⟩
            conv_rhs => unfold maxInRec6
            dsimp only
            split_ifs
            · exact hfold_mono allCols _ _ _
            · exact le_rfl
          | some i =>
            have habNi : ({f a, f b} : Blk) ∈ N' i := hedgeCol_some hec
            have habU : ({f a, f b} : Blk) ∈ U6 N' := mem_biUnion.mpr ⟨i, mem_univ _, habNi⟩
            have hfresh_ab : ∀ p ∈ seen, ({f p.1, f p.2} : Blk) ≠ {f a, f b} := fun p hp heq => by
              have hp_lt := (hseen p hp).1
              have h1 : f p.1 ∈ ({f a, f b} : Blk) := heq ▸ (by simp)
              have h2 : f p.2 ∈ ({f a, f b} : Blk) := heq ▸ (by simp)
              have hpa : p.1 = a ∨ p.1 = b := by
                rcases mem_insert.mp h1 with h | h; exact Or.inl (hinj h); exact Or.inr (hinj (mem_singleton.mp h))
              have hpb : p.2 = a ∨ p.2 = b := by
                rcases mem_insert.mp h2 with h | h; exact Or.inl (hinj h); exact Or.inr (hinj (mem_singleton.mp h))
              rcases hpa with h1' | h1' <;> rcases hpb with h2' | h2'
              · omega
              · exact hab_notS (by rwa [show (a, b) = p from Prod.ext h1'.symm h2'.symm])
              · omega
              · omega
            have hdeg_lt : ∀ u w : Fin 6, ({f u, f w} : Blk) ∈ U6 N' →
                (∀ p ∈ seen, ({f p.1, f p.2} : Blk) ≠ {f u, f w}) → get6 dg u < get6 (caps6 fs) u := fun u w huwU hfr => by
              have hcap_u : get6 (caps6 fs) u = degN N' (f u) := by
                rw [← hdegN_eq u]; fin_cases u <;> rfl
              rw [hdg u, hcap_u, ← card_Nnbrs hN' (f u)]
              let S1 := seen.filter fun p => p.1 = u ∨ p.2 = u
              let other : Fin 6 × Fin 6 → Pt := fun p => if p.1 = u then f p.2 else f p.1
              have hS1_sub : S1.image other ⊆ (univ.filter fun q => ({f u, q} : Blk) ∈ U6 N').erase (f w) := fun q hq => by
                obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
                obtain ⟨hpS, hpu⟩ := mem_filter.mp hp
                have hpU := (hseen p hpS).2
                have hpair_eq : ({f u, other p} : Blk) = {f p.1, f p.2} := by
                  rcases hpu with rfl | rfl
                  · simp [other]
                  · have hne : p.1 ≠ p.2 := ne_of_lt (hseen p hpS).1
                    simp [other, hne, pair_comm]
                refine mem_erase.mpr ⟨fun hqw => hfr p hpS (hpair_eq.symm.trans (by rw [hqw])),
                  mem_filter.mpr ⟨mem_univ _, hpair_eq.symm ▸ hpU⟩⟩
              have hS1_card : (S1.image other).card = S1.card := card_image_of_injOn fun p1 hp1 p2 hp2 hv => by
                obtain ⟨hp1S, hp1u⟩ := mem_filter.mp (mem_coe.mp hp1)
                obtain ⟨hp2S, hp2u⟩ := mem_filter.mp (mem_coe.mp hp2)
                have hlt1 := (hseen p1 hp1S).1; have hlt2 := (hseen p2 hp2S).1
                have hv' : (if p1.1 = u then p1.2 else p1.1) = (if p2.1 = u then p2.2 else p2.1) := by
                  dsimp only [other] at hv; exact hinj (by split_ifs at hv ⊢ <;> exact hv)
                rcases hp1u with h11 | h12 <;> rcases hp2u with h21 | h22
                · simp only [h11, h21, ↓reduceIte] at hv'; exact Prod.ext (h11.trans h21.symm) hv'
                · have h2ne : p2.1 ≠ u := h22 ▸ ne_of_lt hlt2
                  simp only [h11, ↓reduceIte, h2ne] at hv'; omega
                · have h1ne : p1.1 ≠ u := h12 ▸ ne_of_lt hlt1
                  simp only [h1ne, ↓reduceIte, h21] at hv'; omega
                · have h1ne : p1.1 ≠ u := h12 ▸ ne_of_lt hlt1
                  have h2ne : p2.1 ≠ u := h22 ▸ ne_of_lt hlt2
                  simp only [h1ne, h2ne, ↓reduceIte] at hv'; exact Prod.ext hv' (h12.trans h22.symm)
              have hfw_in : f w ∈ univ.filter fun q => ({f u, q} : Blk) ∈ U6 N' := mem_filter.mpr ⟨mem_univ _, huwU⟩
              have hle := card_le_card hS1_sub
              rw [hS1_card, card_erase_of_mem hfw_in] at hle
              have hpos := card_pos.mpr ⟨f w, hfw_in⟩
              change S1.card < _; omega
            have hdga : get6 dg a < get6 (caps6 fs) a := hdeg_lt a b habU hfresh_ab
            have hdgb : get6 dg b < get6 (caps6 fs) b := hdeg_lt b a (pair_comm (f a) (f b) ▸ habU)
              (fun p hp h => hfresh_ab p hp (h.trans (pair_comm (f b) (f a))))
            have hvm_i : vm.get i = true := hab_vm i habNi
            have huc_free : ∀ u : Fin 6, u = a ∨ u = b → (get6 uc i).get u = false := fun u hu => by
              cases h : (get6 uc i).get u; rfl
              obtain ⟨p, hpS, hpu, hpNi⟩ := (huc i u).mp h
              have hdisj := Compat6.hmatch hN' i _ hpNi _ habNi (hfresh_ab p hpS)
              rcases hu with rfl | rfl <;> rcases hpu with rfl | rfl
              · exact False.elim (disjoint_left.mp hdisj (mem_insert_self (f p.1) _) (mem_insert_self (f p.1) _))
              · exact False.elim (disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self (f p.2))) (mem_insert_self (f p.2) _))
              · exact False.elim (disjoint_left.mp hdisj (mem_insert_self (f p.1) _) (mem_insert_of_mem (mem_singleton_self (f p.1))))
              · exact False.elim (disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self (f p.2))) (mem_insert_of_mem (mem_singleton_self (f p.2))))
            have hsame : ∀ j : Fin 6, ({f a, f b} : Blk) ∈ N' j ↔ j = i := fun j =>
              ⟨fun hj => by by_contra hne; exact disjoint_left.mp (Compat6.hunique hN' j i hne) hj habNi,
               fun h => h ▸ habNi⟩
            have hstep_some : stepAcc (cnt, uc, ua, dg) (a, b, vm) =
                (cnt + 1, upd6 uc i fun m => (m.set a).set b,
                 upd6 (upd6 ua a fun m => m.set i) b fun m => m.set i,
                 upd6 (upd6 dg a (· + 1)) b (· + 1)) := by simp [stepAcc, hec]
            have hsf_eq : seen ∪ ((a, b) :: rest.map fun p => (p.1, p.2.1)).toFinset.filter (fun p => ({f p.1, f p.2} : Blk) ∈ U6 N') =
                insert (a, b) seen ∪ (rest.map fun p => (p.1, p.2.1)).toFinset.filter (fun p => ({f p.1, f p.2} : Blk) ∈ U6 N') := by
              ext p; simp only [List.toFinset_cons, mem_union, mem_filter, mem_insert]
              constructor
              · rintro (h | ⟨rfl | hr, hU⟩)
                · exact Or.inl (Or.inr h)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inr ⟨hr, hU⟩
              · rintro ((rfl | h) | ⟨hr, hU⟩)
                · exact Or.inr ⟨Or.inl rfl, habU⟩
                · exact Or.inl h
                · exact Or.inr ⟨Or.inr hr, hU⟩
            obtain ⟨h1, h2, h3, h4⟩ := ih (insert (a, b) seen) (cnt + 1)
              (upd6 uc i fun m => (m.set a).set b)
              (upd6 (upd6 ua a fun m => m.set i) b fun m => m.set i)
              (upd6 (upd6 dg a (· + 1)) b (· + 1))
              (fun p hp => by rcases mem_insert.mp hp with rfl | hp'; exact ⟨hab_lt, habU⟩; exact hseen p hp')
              (fun p hp => by
                obtain ⟨hplt, hpns, hpvm⟩ := hl p (List.mem_cons_of_mem _ hp)
                refine ⟨hplt, fun hmem => ?_, hpvm⟩
                rcases mem_insert.mp hmem with hEq | hmem'
                · exact hnot_rest (List.mem_map.mpr ⟨p, hp, hEq⟩)
                · exact hpns hmem')
              hrest_nod (by rw [card_insert_of_notMem hab_notS, hcnt])
              (fun v => by
                rw [hget_upd6 _ b v, hget_upd6 _ a v, hdg v, filter_insert]
                by_cases hvb : v = b
                · subst hvb; simp [hne_ab.symm, card_insert_of_notMem (fun h => hab_notS (mem_filter.mp h).1)]
                · by_cases hva : v = a
                  · subst hva; simp [hne_ab, card_insert_of_notMem (fun h => hab_notS (mem_filter.mp h).1)]
                  · simp [hva, hvb, Ne.symm hva, Ne.symm hvb])
              (fun v j => by
                rw [hget_upd6 _ b v, hget_upd6 _ a v]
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
                    · exact ⟨(a, b), mem_insert_self _ _, Or.inl hva.symm, habNi⟩
                    · exact ⟨(a, b), mem_insert_self _ _, Or.inr hvb.symm, habNi⟩
                  · rintro ⟨p, hp, hpv, hpN⟩
                    rcases mem_insert.mp hp with rfl | hp'
                    · rcases hpv with rfl | rfl
                      · exact Or.inl (Or.inr rfl)
                      · exact Or.inr rfl
                    · exact Or.inl (Or.inl ⟨p, hp', hpv, hpN⟩)
                · rw [if_neg hji, huc j v]
                  constructor
                  · rintro ⟨p, hp, hpv, hpN⟩; exact ⟨p, mem_insert_of_mem hp, hpv, hpN⟩
                  · rintro ⟨p, hp, hpv, hpN⟩
                    rcases mem_insert.mp hp with rfl | hp'
                    · exact absurd ((hsame j).mp hpN) hji
                    · exact ⟨p, hp', hpv, hpN⟩)
            simp only [List.foldl_cons, List.map_cons, hstep_some, hsf_eq]
            refine ⟨le_trans h1 ?_, h2, h3, h4⟩
            conv_rhs => unfold maxInRec6
            dsimp only
            have hcond : (Nat.blt (get6 dg a) (get6 (caps6 fs) a) && Nat.blt (get6 dg b) (get6 (caps6 fs) b)) = true := by
              rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]; exact ⟨hdga, hdgb⟩
            rw [if_pos hcond]
            have hi_mem : i ∈ allCols := by fin_cases i <;> decide
            have hbranch : (vm.get i && !(get6 uc i).get a && !(get6 uc i).get b) = true := by
              rw [hvm_i, huc_free a (Or.inl rfl), huc_free b (Or.inr rfl)]; rfl
            have hstep_le : ∀ (ls : List (Fin 6)) (acc0 : Nat),
                i ∈ ls →
                maxInRec6 (caps6 fs) (uns6 fs) rest (cnt + 1)
                  (upd6 uc i fun m => (m.set a).set b)
                  (upd6 (upd6 ua a fun m => m.set i) b fun m => m.set i)
                  (upd6 (upd6 dg a (· + 1)) b (· + 1)) ≤
                ls.foldl (fun acc j =>
                  if (vm.get j && !(get6 uc j).get a && !(get6 uc j).get b) = true then
                    Nat.max acc (maxInRec6 (caps6 fs) (uns6 fs) rest (cnt + 1)
                      (upd6 uc j fun m => (m.set a).set b)
                      (upd6 (upd6 ua a fun m => m.set j) b fun m => m.set j)
                      (upd6 (upd6 dg a (· + 1)) b (· + 1)))
                  else acc) acc0 := by
              intro ls; induction ls with
              | nil => intro _ h; cases h
              | cons k ks ihk =>
                intro acc0 hm; simp only [List.foldl_cons]
                have hmono : ∀ (ms : List (Fin 6)) (x : Nat),
                    x ≤ ms.foldl (fun acc j =>
                      if (vm.get j && !(get6 uc j).get a && !(get6 uc j).get b) = true then
                        Nat.max acc (maxInRec6 (caps6 fs) (uns6 fs) rest (cnt + 1)
                          (upd6 uc j fun m => (m.set a).set b)
                          (upd6 (upd6 ua a fun m => m.set j) b fun m => m.set j)
                          (upd6 (upd6 dg a (· + 1)) b (· + 1)))
                      else acc) x := fun ms => by
                  induction ms with
                  | nil => intro _; exact le_rfl
                  | cons y ys ihy =>
                    intro x; simp only [List.foldl_cons]
                    split_ifs
                    · exact le_trans (Nat.le_max_left _ _) (ihy _)
                    · exact ihy x
                rcases List.mem_cons.mp hm with rfl | hks
                · rw [if_pos hbranch]; exact le_trans (Nat.le_max_right _ _) (hmono ks _)
                · exact ihk _ hks
            exact hstep_le allCols _ hi_mem
      let esF := (edgesWithMasks fs).filter fun x => x.2.2.nonempty
      have hes_all : ∀ x ∈ edgesWithMasks fs, x.1 < x.2.1 ∧
          ∀ i, ({f x.1, f x.2.1} : Blk) ∈ N' i → x.2.2.get i = true := by
        intro x hx; simp only [edgesWithMasks, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨show (0 : Fin 6) < 2 by decide, hvm_02⟩
        · exact ⟨show (0 : Fin 6) < 3 by decide, hvm_03⟩
        · exact ⟨show (0 : Fin 6) < 4 by decide, fun i h => hvm_40 i (by rw [pair_comm]; exact h)⟩
        · exact ⟨show (1 : Fin 6) < 3 by decide, hvm_13⟩
        · exact ⟨show (1 : Fin 6) < 4 by decide, hvm_14⟩
        · exact ⟨show (1 : Fin 6) < 5 by decide, fun i h => hvm_51 i (by rw [pair_comm]; exact h)⟩
        · exact ⟨show (2 : Fin 6) < 4 by decide, hvm_24⟩
        · exact ⟨show (2 : Fin 6) < 5 by decide, hvm_25⟩
        · exact ⟨show (3 : Fin 6) < 5 by decide, hvm_35⟩
      have hnod_es : (esF.map fun p => (p.1, p.2.1)).Nodup := by
        have hnod_full : ((edgesWithMasks fs).map fun p => (p.1, p.2.1)).Nodup := by
          simp only [edgesWithMasks, List.map_cons, List.map_nil]; decide
        exact hnod_full.sublist (List.Sublist.map _ (List.filter_sublist))
      have hseenF_eq : (∅ ∪ (esF.map fun p => (p.1, p.2.1)).toFinset.filter fun p => ({f p.1, f p.2} : Blk) ∈ U6 N') = InPairs := by
        ext ⟨a, b⟩; simp only [empty_union, mem_filter, List.mem_toFinset, List.mem_map, InPairs, NE_fin]
        constructor
        · rintro ⟨⟨⟨x1, x2, xm⟩, hxm, heq⟩, hU⟩
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2; subst h1; subst h2
          have hmem : (x1, x2, xm) ∈ edgesWithMasks fs := (List.mem_filter.mp hxm).1
          refine ⟨?_, hU⟩
          simp only [edgesWithMasks, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h | h | h | h | h | h <;> cases h <;> decide
        · rintro ⟨hNE, hU⟩
          obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
          have hex : ∃ xm, (a, b, xm) ∈ edgesWithMasks fs := by
            simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hNE
            rcases hNE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨_, by unfold edgesWithMasks; exact List.mem_cons_self ..⟩
            · exact ⟨_, by unfold edgesWithMasks; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
            · exact ⟨_, by unfold edgesWithMasks; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
            · exact ⟨_, by unfold edgesWithMasks; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩
            · exact ⟨_, by unfold edgesWithMasks; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))⟩
            · exact ⟨_, by unfold edgesWithMasks; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))⟩
            · exact ⟨_, by unfold edgesWithMasks; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))⟩
            · exact ⟨_, by unfold edgesWithMasks; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))⟩
            · exact ⟨_, by unfold edgesWithMasks; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))⟩
          obtain ⟨xm, hxm⟩ := hex
          have hne : xm.nonempty = true := (m6_nonempty_iff xm).mpr ⟨i, (hes_all (a, b, xm) hxm).2 i hi⟩
          exact ⟨⟨(a, b, xm), List.mem_filter.mpr ⟨hxm, hne⟩, rfl⟩, hU⟩
      obtain ⟨hrec_le, hfin_cnt, hfin_dg, hfin_ua⟩ := hrec esF ∅ 0
        (M6.zero, M6.zero, M6.zero, M6.zero, M6.zero, M6.zero)
        (M6.zero, M6.zero, M6.zero, M6.zero, M6.zero, M6.zero) (0, 0, 0, 0, 0, 0)
        (fun _ h => by cases h)
        (fun p hp => ⟨(hes_all p (List.mem_filter.mp hp).1).1, by simp, (hes_all p (List.mem_filter.mp hp).1).2⟩)
        hnod_es rfl (fun v => by fin_cases v <;> rfl)
        (fun v i => by fin_cases v <;> fin_cases i <;> simp [get6, M6.zero, M6.get])
        (fun i v => by fin_cases i <;> fin_cases v <;> simp [get6, M6.zero, M6.get])
      rw [hseenF_eq] at hfin_cnt hfin_dg hfin_ua
      let final := esF.foldl stepAcc (0,
        (M6.zero, M6.zero, M6.zero, M6.zero, M6.zero, M6.zero),
        (M6.zero, M6.zero, M6.zero, M6.zero, M6.zero, M6.zero), (0, 0, 0, 0, 0, 0))
      have huCR_le : ∑ v : Fin 6, uCR_v v ≤ uCR6 (caps6 fs) (uns6 fs) final.2.2.2 final.2.2.1 := by
        rw [Fin.sum_univ_six]
        have hterm : ∀ v : Fin 6, uCR_v v ≤
            Nat.min (get6 (caps6 fs) v - get6 final.2.2.2 v) ((get6 (uns6 fs) v).popDiff (get6 final.2.2.1 v)) := fun v => by
          have hdegIn_eq : degIn v = get6 final.2.2.2 v := by
            rw [hfin_dg v]
            unfold degIn
            refine card_bij (fun w _ => if v < w then (v, w) else (w, v))
              (fun w hw => by
                have hU := (mem_filter.mp hw).2
                have hne : v ≠ w := fun h => by
                  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
                  have h2 := (mem_filter.mp (Compat6.hpairs hN' i hi)).2
                  rw [h, pair_eq_singleton, card_singleton] at h2; omega
                have hnotE : ({f v, f w} : Blk) ∉ E6 T N' := fun hE => (mem_sdiff.mp hE).2 hU
                have hna : ¬ ((v.val + 1) % 6 = w.val ∨ (w.val + 1) % 6 = v.val) := fun h => hnotE ((hedge' v w).mpr h)
                by_cases hlt : v < w
                · rw [if_pos hlt]
                  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_NE6_iff v w).mp ⟨hlt, hna⟩, hU⟩, Or.inl rfl⟩
                · have hgt : w < v := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
                  rw [if_neg hlt]
                  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_NE6_iff w v).mp ⟨hgt, by rwa [or_comm]⟩, by rwa [pair_comm]⟩, Or.inr rfl⟩)
              (fun w1 _ w2 _ heq => by
                split_ifs at heq with h1 h2
                · exact congrArg Prod.snd heq
                · have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; dsimp only at *; omega
                · have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; dsimp only at *; omega
                · exact congrArg Prod.fst heq)
              (fun p hp => by
                obtain ⟨hpIn, hpv⟩ := mem_filter.mp hp
                obtain ⟨hpNE, hpU⟩ := mem_filter.mp hpIn
                have hlt := ((mem_NE6_iff p.1 p.2).mpr hpNE).1
                rcases hpv with rfl | rfl
                · exact ⟨p.2, mem_filter.mpr ⟨mem_univ _, hpU⟩, by simp [hlt]⟩
                · exact ⟨p.1, mem_filter.mpr ⟨mem_univ _, by rwa [pair_comm]⟩, by simp [not_lt.mpr (le_of_lt hlt)]⟩)
          have hcap_v : get6 (caps6 fs) v = degN N' (f v) := by rw [← hdegN_eq v]; fin_cases v <;> rfl
          refine le_min ?_ ?_
          · have hsub : (R.filter fun q => ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ ¬ isTrig v i) ⊆
                (univ.filter fun q => ({f v, q} : Blk) ∈ U6 N') \
                  ((univ.filter fun w : Fin 6 => ({f v, f w} : Blk) ∈ U6 N').image f) := fun q hq => by
              obtain ⟨hqR, i, hqNi, _⟩ := mem_filter.mp hq
              refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨i, mem_univ _, hqNi⟩⟩, ?_⟩
              intro himg; obtain ⟨w, _, rfl⟩ := mem_image.mp himg
              exact (mem_sdiff.mp hqR).2 (mem_image.mpr ⟨w, mem_univ _, rfl⟩)
            have hsub_in : ((univ.filter fun w : Fin 6 => ({f v, f w} : Blk) ∈ U6 N').image f) ⊆
                (univ.filter fun q => ({f v, q} : Blk) ∈ U6 N') := fun q hq => by
              obtain ⟨w, hw, rfl⟩ := mem_image.mp hq; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
            have hle := card_le_card hsub
            rw [card_sdiff_of_subset hsub_in, card_image_of_injective _ hinj, card_Nnbrs hN' (f v)] at hle
            rw [hcap_v, ← hdegIn_eq]; exact hle
          · let Ucols : Finset (Fin 6) := univ.filter fun i : Fin 6 =>
              ∃ q ∈ R, ({f v, q} : Blk) ∈ N' i ∧ ¬ isTrig v i
            have hcard_le : uCR_v v ≤ Ucols.card := by
              let Su := R.filter fun q => ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ ¬ isTrig v i
              have hex : ∀ q ∈ Su, ∃ i : Fin 6, ({f v, q} : Blk) ∈ N' i ∧ ¬ isTrig v i := fun q hq => (mem_filter.mp hq).2
              choose col hcol using hex
              change Su.card ≤ Ucols.card
              refine card_le_card_of_injOn (fun q => if h : q ∈ Su then col q h else 0) ?_ ?_
              · intro q hq
                have hq' : q ∈ Su := mem_coe.mp hq
                simp only [dif_pos hq']
                exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, q, (mem_filter.mp hq').1, hcol q hq'⟩)
              · intro q1 h1 q2 h2 heq
                have h1' : q1 ∈ Su := mem_coe.mp h1; have h2' : q2 ∈ Su := mem_coe.mp h2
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
              have huns : get6 (uns6 fs) v = ((fm v).or ((fm (prev6 v)).or (fm (next6 v)))).compl := by
                fin_cases v <;> rfl
              rw [huns, m6_get_compl, m6_get_or, m6_get_or]
              have hnv : (fm v).get i = false := by
                cases h : (fm v).get i; rfl
                exact absurd (mem_union_right _ (mem_nCols_iff.mpr ⟨{f v, q}, hqNi, by simp⟩))
                  (mem_sdiff.mp ((m6Of_get_true _ _).mp h)).2
              have hnm : (fm (prev6 v)).get i = false := by
                cases h : (fm (prev6 v)).get i; rfl; exact absurd (Or.inl ((m6Of_get_true _ _).mp h)) hnt
              have hnp : (fm (next6 v)).get i = false := by
                cases h : (fm (next6 v)).get i; rfl; exact absurd (Or.inr ((m6Of_get_true _ _).mp h)) hnt
              rw [hnv, hnm, hnp]; rfl
            · intro i hi; obtain ⟨q, hqR, hqNi, _⟩ := (mem_filter.mp hi).2
              cases h : (get6 final.2.2.1 v).get i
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
        have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2
        have h3 := hterm 3; have h4 := hterm 4; have h5 := hterm 5
        dsimp only [uCR6, get6] at h0 h1 h2 h3 h4 h5 ⊢; omega
      have h63 : 6 * InPairs.card + 3 * (∑ v : Fin 6, uCR_v v) ≤
          6 * final.1 + 3 * uCR6 (caps6 fs) (uns6 fs) final.2.2.2 final.2.2.1 := by rw [hfin_cnt]; omega
      exact le_trans h63 hrec_le
    dsimp only [fs] at hIn_rec
    rw [hsum_R_exp, hsum_eC] at hq_max_sum
    omega

end E19NoC6

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 :=
  E19NoC6.no_C6

