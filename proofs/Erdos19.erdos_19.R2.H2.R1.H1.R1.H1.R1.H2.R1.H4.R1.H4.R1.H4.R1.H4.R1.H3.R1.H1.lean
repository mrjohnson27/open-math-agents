import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1


namespace E19Farkas71

def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allRange n p && p n

lemma allRange_spec (n : Nat) (p : Nat → Bool) (h : allRange n p = true) :
    ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [allRange, Bool.and_eq_true] at h
    intro k hk
    by_cases hlt : k < m
    · exact ih h.1 k hlt
    · have hk_eq : k = m := by omega
      subst hk_eq; exact h.2

structure W71 where
  e0 : Int
  e1 : Int
  e2 : Int
  e3 : Int
  e4 : Int
  e5 : Int
  e6 : Int
  e7 : Int
  e8 : Int
  e9 : Int
  u0 : Int
  u1 : Int
  u2 : Int
  u3 : Int
  u4 : Int
  u5 : Int
  u6 : Int
  u7 : Int
  u8 : Int
  u9 : Int
  u10 : Int
  u11 : Int
  u12 : Int
  u13 : Int
  u14 : Int
  u15 : Int
  u16 : Int
  u17 : Int
  u18 : Int
  u19 : Int
  u20 : Int
  u21 : Int
  u22 : Int
  u23 : Int

def w71 (i : Nat) : W71 :=
(if i < 24 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then ⟨(-1), (-4), (-4), (-4), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0⟩ else (if i < 2 then ⟨(-2), (-5), (-8), (-8), 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 12, 9, 9, 12, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 0, 3, 3⟩ else ⟨20, 104, 0, 0, 152, 31, 31, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 33, 33, 18, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 34, 16, 16⟩)) else (if i < 4 then ⟨(-10), 20, (-34), (-52), 39, 0, (-21), 0, 0, 0, 0, 0, 18, 18, 0, 0, 33, 24, 21, 24, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26, 18, 6, 0⟩ else (if i < 5 then ⟨(-4), (-28), (-10), (-10), (-12), 3, 3, 0, 0, 0, 0, 0, 0, 0, 18, 18, 12, 21, 21, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 6, 6⟩ else ⟨(-4), (-4), (-4), (-4), (-3), (-3), (-3), 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0⟩))) else (if i < 9 then (if i < 7 then ⟨45, 45, (-90), (-90), 0, 0, 0, 0, 0, 0, 0, 810, 0, 0, 0, 0, 540, 540, 540, 675, 135, 0, 0, 0, 0, 0, 0, 0, 0, 135, 248, 135, 135, 135⟩ else (if i < 8 then ⟨(-10), (-16), 2, (-16), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 8, 0, 6, 0⟩ else ⟨(-10), (-16), (-16), 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 8, 0, 0, 6⟩)) else (if i < 10 then ⟨(-4), (-4), (-10), (-10), 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 6, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0⟩ else (if i < 11 then ⟨(-2), 10, (-14), (-14), 24, 0, 0, 0, 0, 0, 0, 0, 12, 12, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0⟩ else ⟨(-4), (-10), (-10), (-10), (-3), 0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 3, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0⟩)))) else (if i < 18 then (if i < 15 then (if i < 13 then ⟨(-40), (-46), 208, (-118), 0, 0, 0, 0, 0, 0, 0, 0, 66, 0, 0, 0, 72, 48, 0, 66, 0, 12, 0, 0, 0, 0, 0, 0, 50, 0, 9, 0, 12, 0⟩ else (if i < 14 then ⟨(-40), (-46), (-118), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66, 0, 0, 72, 0, 48, 66, 0, 0, 0, 12, 0, 0, 0, 0, 50, 0, 9, 0, 0, 12⟩ else ⟨(-225), 180, (-1035), (-1035), 0, 0, 0, 0, 0, 0, 0, 810, 810, 810, 0, 0, 540, 0, 0, 675, 135, 0, 0, 0, 0, 0, 0, 0, 0, 0, 518, 135, 0, 0⟩)) else (if i < 16 then ⟨6, 0, 48, (-8), 8, 41, 0, 0, 0, 0, 8, 0, 0, 0, 0, 6, 0, 15, 0, 0, 0, 12, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 0⟩ else (if i < 17 then ⟨4, 4, 26, (-4), 4, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 11, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 8, 0⟩ else ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩))) else (if i < 21 then (if i < 19 then ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩ else (if i < 20 then ⟨2, 8, 4, (-16), 15, (-3), 0, 6, 0, 0, 0, 0, 12, 0, 0, 0, 9, 3, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 6, 0, 0⟩ else ⟨(-4), (-4), 16, (-4), 0, (-3), 0, (-3), 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0⟩)) else (if i < 22 then ⟨2, (-8), 32, (-8), (-6), 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 16, 0, 2, 0, 10, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 10, 0⟩ else (if i < 23 then ⟨6, 0, (-8), 48, 8, 0, 41, 0, 0, 0, 8, 0, 0, 0, 6, 0, 0, 0, 15, 0, 0, 0, 0, 12, 2, 0, 0, 0, 0, 0, 0, 2, 0, 14⟩ else ⟨4, 4, (-4), 26, 4, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 11, 2, 0, 0, 0, 4, 2, 0, 0, 0, 2, 0, 0, 2, 0, 8⟩))))) else (if i < 36 then (if i < 30 then (if i < 27 then (if i < 25 then ⟨2, 8, (-16), 4, 24, 0, (-3), 6, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 3, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 6, 0, 0⟩ else (if i < 26 then ⟨(-4), (-4), (-4), 16, 0, 0, (-3), (-3), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0⟩ else ⟨2, (-8), (-8), 32, (-6), 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 16, 2, 0, 0, 0, 10, 0, 0, 0, 1, 4, 0, 0, 0, 0, 10⟩)) else (if i < 28 then ⟨2, 0, (-24), (-24), 15, 0, 0, 10, 24, 0, 0, 0, 20, 20, 8, 8, 9, 0, 0, 10, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0⟩ else (if i < 29 then ⟨2, 0, (-24), (-24), 15, 0, 0, 10, 0, 0, 0, 0, 20, 20, 8, 8, 9, 0, 0, 10, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 6, 0, 0⟩ else ⟨0, 0, 0, 0, 0, 0, 0, (-1), 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩))) else (if i < 33 then (if i < 31 then ⟨(-2), (-2), (-2), (-2), 0, 0, 0, 0, 0, (-6), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ else (if i < 32 then ⟨(-4), (-4), (-4), (-4), 0, 0, 0, (-3), 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else ⟨(-4), (-4), (-4), (-4), 0, 0, 0, (-3), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0⟩)) else (if i < 34 then ⟨(-2), 0, (-8), (-8), 3, 0, (-3), 0, 0, 0, 0, 0, 4, 4, 0, 0, 5, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0⟩ else (if i < 35 then ⟨(-2), 0, (-8), (-8), 3, (-3), 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 5, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0⟩ else ⟨0, (-2), (-2), (-2), 0, 0, 0, 1, 2, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)))) else (if i < 42 then (if i < 39 then (if i < 37 then ⟨0, (-2), (-2), (-2), 0, 0, 0, 1, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ else (if i < 38 then ⟨(-4), (-4), (-4), (-4), (-3), 0, 0, (-3), 4, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else ⟨(-4), (-4), (-4), (-4), (-3), 0, 0, (-3), 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0⟩)) else (if i < 40 then ⟨(-4), (-10), (-22), (-22), 0, 0, 0, 0, 0, 0, 0, 15, 15, 15, 9, 9, 12, 0, 0, 15, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 3, 0, 0⟩ else (if i < 41 then ⟨(-10), (-22), 0, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 24, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 11, 0, 6, 6⟩ else ⟨(-3), (-4), 16, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 4, 5, 0, 1, 0, 1, 0, 0, 0, 0, 5, 0, 0, 0, 1, 1⟩))) else (if i < 45 then (if i < 43 then ⟨(-4), (-10), 14, (-10), 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 24, 0, 24, 0, 6, 0, 0, 0, 0, 0, 3, 0, 9, 5, 0, 6, 0⟩ else (if i < 44 then ⟨(-4), (-10), (-10), 14, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 24, 24, 0, 0, 0, 6, 0, 0, 0, 3, 0, 9, 5, 0, 0, 6⟩ else ⟨(-1), (-4), (-4), (-4), 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)) else (if i < 47 then (if i < 46 then ⟨0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else ⟨(-2), (-2), (-2), (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0⟩) else (if i < 48 then ⟨(-8), (-8), (-20), (-20), 0, 0, 0, 0, 0, 0, 18, 0, 12, 12, 0, 0, 12, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ else ⟨(-1), (-1), (-4), (-4), 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0⟩))))))

def w71Nonneg (w : W71) : Bool :=
  0 ≤ w.u0 && 0 ≤ w.u1 && 0 ≤ w.u2 && 0 ≤ w.u3 && 0 ≤ w.u4 && 0 ≤ w.u5 && 0 ≤ w.u6 && 0 ≤ w.u7 &&
  0 ≤ w.u8 && 0 ≤ w.u9 && 0 ≤ w.u10 && 0 ≤ w.u11 && 0 ≤ w.u12 && 0 ≤ w.u13 && 0 ≤ w.u14 && 0 ≤ w.u15 &&
  0 ≤ w.u16 && 0 ≤ w.u17 && 0 ≤ w.u18 && 0 ≤ w.u19 && 0 ≤ w.u20 && 0 ≤ w.u21 && 0 ≤ w.u22 && 0 ≤ w.u23

def dot71 (w : W71) (gi tdF pF t4 a4 t5 a5 t6 a6 crit : Nat) : Int :=
  let td := tdF + t4 + t5 + t6
  let ac := pF + a4 + a5 + a6
  let in4 := t4 + a4
  let in5 := t5 + a5
  let in6 := t6 + a6
  let is5_7 : Int := if (gi == 0 || gi == 1) && td == 5 then 1 else 0
  let c2R : Int := if (gi == 2 || gi == 3) && crit == 1 && ac >= 2 then 1 else 0
  let isCR : Int := if gi != 0 && crit == 1 then 1 else 0
  let a4c : Int := if gi == 1 then 0 else if crit == 1 then Int.ofNat a4 else 0
  let a5c : Int := if crit == 1 then Int.ofNat a5 else 0
  let a6c : Int := if crit == 1 then Int.ofNat a6 else 0
  let pm0 : Int := if gi == 0 then Int.ofNat pF else if crit == 0 then Int.ofNat pF else -(Int.ofNat pF)
  let h1 : Int := if gi == 0 then (if in4 == 0 then Int.ofNat pF else 0) else (if crit == 1 && in4 == 1 then -(Int.ofNat pF) else 0)
  let h2 : Int := if gi == 0 then (if in5 == 0 then Int.ofNat pF else 0) else (if crit == 1 && in5 == 1 then -(Int.ofNat pF) else 0)
  let h3 : Int := if gi == 0 then (if in4 == 0 && in5 == 0 then Int.ofNat pF else 0) else (if crit == 1 && in4 == 1 && in5 == 1 then -(Int.ofNat pF) else 0)
  let h4 : Int := if gi == 0 then (if in6 == 0 then Int.ofNat pF else 0) else (if crit == 1 && in6 == 1 then -(Int.ofNat pF) else 0)
  let h5 : Int := if gi == 0 then (if in4 == 0 && in6 == 0 then Int.ofNat pF else 0) else (if crit == 1 && in4 == 1 && in6 == 1 then -(Int.ofNat pF) else 0)
  let h6 : Int := if gi == 0 then (if in5 == 0 && in6 == 0 then Int.ofNat pF else 0) else (if crit == 1 && in5 == 1 && in6 == 1 then -(Int.ofNat pF) else 0)
  let h7 : Int := if gi == 0 then (if in4 == 0 && in5 == 0 && in6 == 0 then Int.ofNat pF else 0) else (if crit == 1 && in4 == 1 && in5 == 1 && in6 == 1 then -(Int.ofNat pF) else 0)
  let s4 : Int := if in4 == 1 then Int.ofNat tdF else 0
  let ov5 : Int := if (gi == 0 || gi == 1) && td == 5 && t5 == 1 && tdF >= 3 then Int.ofNat (tdF - 2) else 0
  let ov6 : Int := if (gi == 0 || gi == 1) && td == 5 && t6 == 1 && tdF >= 3 then Int.ofNat (tdF - 2) else 0
  let s5 : Int := (if in5 == 1 then Int.ofNat tdF else 0) - ov5
  let s6 : Int := (if in6 == 1 then Int.ofNat tdF else 0) - ov6
  let n_tdF : Int := if gi == 0 then Int.ofNat (2 * tdF) else 0
  let n_td : Int := if gi == 0 then Int.ofNat (2 * td) else 0
  let n7_tdF : Int := if gi == 0 || gi == 1 then Int.ofNat (2 * tdF) else 0
  let n7_td : Int := if gi == 0 || gi == 1 then Int.ofNat (2 * td) else 0
  w.e0 * Int.ofNat tdF + w.e1 * Int.ofNat t4 + w.e2 * Int.ofNat t5 + w.e3 * Int.ofNat t6 +
  w.e4 * Int.ofNat a4 + w.e5 * Int.ofNat a5 + w.e6 * Int.ofNat a6 +
  w.e7 * Int.ofNat pF + w.e8 * is5_7 + w.e9 * isCR +
  w.u0 * is5_7 + w.u1 * c2R +
  w.u2 * (if gi == 2 then Int.ofNat t6 else 0) + w.u3 * (if gi == 3 then Int.ofNat t5 else 0) +
  w.u4 * (if gi == 2 then Int.ofNat t4 else 0) + w.u5 * (if gi == 3 then Int.ofNat t4 else 0) +
  w.u6 * (Int.ofNat a4 - 2 * a4c) + w.u7 * (Int.ofNat a5 - 2 * a5c) + w.u8 * (Int.ofNat a6 - 2 * a6c) +
  w.u9 * pm0 + w.u10 * h1 + w.u11 * h2 + w.u12 * h3 + w.u13 * h4 + w.u14 * h5 + w.u15 * h6 + w.u16 * h7 +
  w.u17 * n_tdF + w.u18 * n_td + w.u19 * n7_tdF + w.u20 * n7_td +
  w.u21 * (-s4) + w.u22 * (-s5) + w.u23 * (-s6)

def lb71 (big gn mF mg : Nat) : Nat :=
  if big == 0 || big == gn || mg ≤ 1 then mF
  else if big == 1 then 3
  else 0

def rhs71 (w : W71) (big dm mF m4 m5 m6 sa4 sa5 sa6 spF i5 nC : Nat) : Int :=
  let K := mF + m4 + m5 + m6
  let is5cap : Int := if dm == 0 then 1 else if dm == 1 then 2 else 7
  let c2cap : Int := if dm == 0 then 4 else if dm == 1 then 1 else 0
  let lb4 := lb71 big 2 mF m4
  let lb5 := lb71 big 3 mF m5
  let lb6 := lb71 big 4 mF m6
  w.e0 * Int.ofNat (3 * mF) + w.e1 * Int.ofNat (3 * m4) + w.e2 * Int.ofNat (3 * m5 - 1) + w.e3 * Int.ofNat (3 * m6 - 1) +
  w.e4 * Int.ofNat sa4 + w.e5 * Int.ofNat sa5 + w.e6 * Int.ofNat sa6 +
  w.e7 * Int.ofNat spF + w.e8 * Int.ofNat i5 + w.e9 * Int.ofNat nC +
  w.u0 * is5cap + w.u1 * c2cap +
  w.u2 * Int.ofNat (m6 - 1) + w.u3 * Int.ofNat (m5 - 1) +
  w.u4 * Int.ofNat m4 + w.u5 * Int.ofNat m4 +
  w.u6 * 1 +
  w.u17 * Int.ofNat (15 + 3 * mF) + w.u18 * Int.ofNat (9 + 3 * K) +
  w.u19 * Int.ofNat (21 + 3 * mF) + w.u20 * Int.ofNat (15 + 3 * K) +
  w.u21 * (-(Int.ofNat lb4)) + w.u22 * (-(Int.ofNat lb5)) + w.u23 * (-(Int.ofNat lb6))

def check71Group (w : W71) (gi : Nat) (a7 : Bool) (dm nC : Nat) (mval : Int) : Bool :=
  allRange 5 fun tdF =>
  allRange 5 fun pF =>
    if (gi == 0 && tdF + pF != 4) || (gi == 1 && a7 && tdF + pF != 4) || tdF + pF > 4 || (gi == 0 && pF > nC) then true
    else
      allRange 2 fun t4 => allRange 2 fun a4 =>
        if (gi == 1 && (t4 != 0 || a4 != 1)) || t4 + a4 > 1 || (gi == 0 && !a7 && t4 + a4 == 0) then true
        else
          allRange 2 fun t5 => allRange 2 fun a5 =>
            if (gi == 2 && (t5 != 1 || a5 != 0)) || t5 + a5 > 1 then true
            else
              allRange 2 fun t6 => allRange 2 fun a6 =>
                if (gi == 3 && (t6 != 1 || a6 != 0)) || t6 + a6 > 1 then true
                else
                  let td := tdF + t4 + t5 + t6
                  let ac := pF + a4 + a5 + a6
                  if !(2 ≤ td && td ≤ 5 && td + ac ≤ 7 && 2 * td + ac ≤ 11) then true
                  else if gi == 0 && 2 * td + 1 + ac > 11 then true
                  else
                    allRange 2 fun crit =>
                      if crit == 1 && !(td == 2 && ac ≤ 2) then true
                      else if crit == 1 && (gi == 2 || gi == 3) && ac >= 2 && dm == 2 then true
                      else decide (mval ≤ dot71 w gi tdF pF t4 a4 t5 a5 t6 a6 crit)

def ug71 (i : Nat) : Nat × Bool × Nat × Nat × Int × Int × Int × Int :=
(if i < 39 then (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then (0, false, 0, 5, 12, (-3), (-14), (-14)) else (0, false, 1, 5, 12, (-3), (-14), (-14))) else (if i < 3 then (0, false, 2, 5, 12, (-3), (-14), (-14)) else (0, true, 0, 5, 12, 12, (-14), (-14)))) else (if i < 6 then (if i < 5 then (0, true, 1, 5, 12, 12, (-14), (-14)) else (0, true, 2, 5, 12, 12, (-14), (-14))) else (if i < 7 then (1, false, 0, 5, 57, (-12), (-37), (-37)) else (if i < 8 then (1, false, 1, 5, 57, (-12), (-37), (-37)) else (1, false, 2, 5, 57, (-12), (-37), (-37)))))) else (if i < 14 then (if i < 11 then (if i < 10 then (2, true, 0, 5, 208, 208, (-32), (-32)) else (3, true, 0, 5, 168, 168, (-116), (-116))) else (if i < 12 then (4, true, 0, 5, 96, 96, (-68), (-68)) else (if i < 13 then (5, true, 0, 5, 24, 24, (-20), (-20)) else (6, true, 1, 5, 3242, 3242, (-855), (-855))))) else (if i < 16 then (if i < 15 then (6, true, 2, 5, 3242, 3242, (-855), (-855)) else (7, true, 0, 5, 96, 96, (-62), (-80))) else (if i < 17 then (7, true, 1, 5, 96, 96, (-62), (-80)) else (if i < 18 then (7, true, 2, 5, 96, 96, (-62), (-62)) else (8, true, 0, 5, 96, 96, (-80), (-62))))))) else (if i < 29 then (if i < 24 then (if i < 21 then (if i < 20 then (8, true, 1, 5, 96, 96, (-80), (-62)) else (8, true, 2, 5, 96, 96, (-62), (-62))) else (if i < 22 then (9, false, 0, 5, 30, (-16), (-26), (-26)) else (if i < 23 then (9, false, 1, 5, 30, (-16), (-26), (-26)) else (9, false, 2, 5, 30, (-16), (-26), (-26))))) else (if i < 26 then (if i < 25 then (10, true, 0, 5, 48, 48, (-28), (-28)) else (11, true, 0, 5, 24, 24, (-26), (-26))) else (if i < 27 then (12, false, 0, 5, 384, (-116), 0, (-296)) else (if i < 28 then (12, false, 1, 5, 384, (-116), 0, (-296)) else (12, false, 2, 5, 384, (-116), 0, (-284)))))) else (if i < 34 then (if i < 31 then (if i < 30 then (13, false, 0, 5, 384, (-116), (-296), (-208)) else (13, false, 1, 5, 384, (-116), (-296), (-208))) else (if i < 32 then (13, false, 2, 5, 384, (-116), (-284), (-208)) else (if i < 33 then (14, true, 0, 5, 3242, 3242, (-1935), (-1935)) else (14, true, 1, 5, 3242, 3242, (-1935), (-1935))))) else (if i < 36 then (if i < 35 then (14, true, 2, 5, 3242, 3242, (-1935), (-1935)) else (15, true, 0, 5, 24, 4, 16, (-2))) else (if i < 37 then (16, true, 0, 5, 32, 12, 10, (-4)) else (if i < 38 then (17, true, 0, 5, 8, 0, 0, 0) else (18, true, 0, 5, 8, 8, 0, 0))))))) else (if i < 58 then (if i < 48 then (if i < 43 then (if i < 41 then (if i < 40 then (19, true, 0, 5, 72, 72, 0, (-20)) else (20, true, 0, 5, 0, 0, 0, (-20))) else (if i < 42 then (21, true, 0, 5, 48, 0, 0, (-20)) else (22, true, 0, 5, 24, 4, (-2), 16))) else (if i < 45 then (if i < 44 then (23, true, 0, 5, 32, 12, (-4), 10) else (24, true, 0, 5, 72, 72, (-20), 0)) else (if i < 46 then (25, true, 0, 5, 0, 0, (-20), 0) else (if i < 47 then (26, true, 0, 5, 48, 0, (-20), 0) else (27, true, 0, 5, 8, 8, (-28), (-28)))))) else (if i < 53 then (if i < 50 then (if i < 49 then (28, true, 0, 5, 104, 104, (-28), (-28)) else (29, true, 0, 0, 0, 0, 0, 0)) else (if i < 51 then (29, true, 0, 1, 0, 0, 0, 0) else (if i < 52 then (29, true, 0, 2, 0, 0, 0, 0) else (30, true, 0, 3, 0, 0, (-10), (-10))))) else (if i < 55 then (if i < 54 then (30, true, 0, 4, 0, 0, (-10), (-10)) else (31, true, 0, 5, (-16), (-16), (-20), (-20))) else (if i < 56 then (32, true, 0, 5, 0, 0, (-20), (-20)) else (if i < 57 then (33, true, 0, 5, 24, 24, (-20), (-20)) else (34, true, 0, 5, 24, 24, (-20), (-20))))))) else (if i < 68 then (if i < 63 then (if i < 60 then (if i < 59 then (35, true, 0, 5, 0, 0, (-2), (-2)) else (36, true, 0, 5, 8, 8, (-2), (-2))) else (if i < 61 then (37, true, 0, 5, (-16), (-16), (-20), (-20)) else (if i < 62 then (38, true, 0, 5, 0, 0, (-20), (-20)) else (39, true, 1, 5, 72, 72, (-44), (-44))))) else (if i < 65 then (if i < 64 then (40, true, 0, 5, 96, 96, (-70), 0) else (40, true, 1, 5, 96, 96, (-70), 0)) else (if i < 66 then (41, false, 0, 5, 34, (-6), 0, (-14)) else (if i < 67 then (41, false, 1, 5, 34, (-6), 0, (-14)) else (41, false, 2, 5, 34, (-6), 0, (-14)))))) else (if i < 73 then (if i < 70 then (if i < 69 then (42, true, 1, 5, 120, 96, (-26), (-44)) else (43, true, 1, 5, 120, 96, (-44), (-26))) else (if i < 71 then (44, false, 0, 5, (-4), (-11), (-14), (-14)) else (if i < 72 then (44, false, 1, 5, (-4), (-11), (-14), (-14)) else (44, true, 0, 5, (-4), (-4), (-14), (-14))))) else (if i < 75 then (if i < 74 then (45, true, 1, 5, 0, 0, (-3), (-3)) else (46, true, 2, 5, 24, 24, (-10), (-10))) else (if i < 76 then (47, false, 0, 5, (-12), (-36), (-52), (-52)) else (if i < 77 then (47, false, 1, 5, (-12), (-36), (-52), (-52)) else (48, false, 2, 5, 15, (-8), (-8), (-8)))))))))

def check71MinItem (i : Nat) : Bool :=
  let (wi, a7, dm, nC, m0, m1, m2, m3) := ug71 i
  check71Group (w71 wi) 0 a7 dm nC m0 && check71Group (w71 wi) 1 a7 dm nC m1 &&
  check71Group (w71 wi) 2 a7 dm nC m2 && check71Group (w71 wi) 3 a7 dm nC m3

def lookup71_t0 (k : Nat) : Nat × Nat × Int × Int × Int × Int :=
(if k < 20846 then (if k < 12886 then (if k < 8912 then (if k < 5857 then (if k < 2862 then (if k < 1857 then (if k < 861 then (if k < 837 then (if k == 762 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 857 then (if k == 837 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 857 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 862 then (if k == 861 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 1762 then (if k == 862 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 1762 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 2762 then (if k < 1861 then (if k == 1857 then (7, 15, 96, 96, (-62), (-80)) else (0, 0, 0, 0, 0, 0)) else (if k < 1862 then (if k == 1861 then (8, 18, 96, 96, (-80), (-62)) else (0, 0, 0, 0, 0, 0)) else (if k == 1862 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 2857 then (if k < 2837 then (if k == 2762 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 2837 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))) else (if k < 2861 then (if k == 2857 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 2861 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 4762 then (if k < 3857 then (if k < 3762 then (if k == 2862 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 3837 then (if k == 3762 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 3837 then (6, 13, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)))) else (if k < 3861 then (if k == 3857 then (6, 13, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k < 3862 then (if k == 3861 then (6, 13, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k == 3862 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 4861 then (if k < 4837 then (if k == 4762 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 4857 then (if k == 4837 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 4857 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 5762 then (if k < 4862 then (if k == 4861 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 4862 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))) else (if k < 5837 then (if k == 5762 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 5837 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 6957 then (if k < 6861 then (if k < 6762 then (if k < 5861 then (if k == 5857 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k < 5862 then (if k == 5861 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k == 5862 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 6837 then (if k == 6762 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 6857 then (if k == 6837 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 6857 then (12, 26, 384, (-116), 0, (-296)) else (0, 0, 0, 0, 0, 0))))) else (if k < 6932 then (if k < 6862 then (if k == 6861 then (13, 29, 384, (-116), (-296), (-208)) else (0, 0, 0, 0, 0, 0)) else (if k < 6912 then (if k == 6862 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 6912 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)))) else (if k < 6937 then (if k < 6936 then (if k == 6932 then (12, 26, 384, (-116), 0, (-296)) else (0, 0, 0, 0, 0, 0)) else (if k == 6936 then (13, 29, 384, (-116), (-296), (-208)) else (0, 0, 0, 0, 0, 0))) else (if k < 6956 then (if k == 6937 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 6956 then (41, 65, 34, (-6), 0, (-14)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 7956 then (if k < 7762 then (if k < 6961 then (if k == 6957 then (12, 26, 384, (-116), 0, (-296)) else (0, 0, 0, 0, 0, 0)) else (if k < 6962 then (if k == 6961 then (13, 29, 384, (-116), (-296), (-208)) else (0, 0, 0, 0, 0, 0)) else (if k == 6962 then (47, 75, (-12), (-36), (-52), (-52)) else (0, 0, 0, 0, 0, 0)))) else (if k < 7861 then (if k < 7857 then (if k == 7762 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 7857 then (7, 15, 96, 96, (-62), (-80)) else (0, 0, 0, 0, 0, 0))) else (if k < 7862 then (if k == 7861 then (8, 18, 96, 96, (-80), (-62)) else (0, 0, 0, 0, 0, 0)) else (if k == 7862 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 8837 then (if k < 7962 then (if k == 7956 then (40, 63, 96, 96, (-70), 0) else (0, 0, 0, 0, 0, 0)) else (if k < 8762 then (if k == 7962 then (44, 72, (-4), (-4), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 8762 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)))) else (if k < 8861 then (if k < 8857 then (if k == 8837 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 8857 then (12, 27, 384, (-116), 0, (-296)) else (0, 0, 0, 0, 0, 0))) else (if k < 8862 then (if k == 8861 then (13, 30, 384, (-116), (-296), (-208)) else (0, 0, 0, 0, 0, 0)) else (if k == 8862 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)))))))) else (if k < 10912 then (if k < 9912 then (if k < 8961 then (if k < 8937 then (if k < 8932 then (if k == 8912 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 8936 then (if k == 8932 then (12, 27, 384, (-116), 0, (-296)) else (0, 0, 0, 0, 0, 0)) else (if k == 8936 then (13, 30, 384, (-116), (-296), (-208)) else (0, 0, 0, 0, 0, 0)))) else (if k < 8956 then (if k == 8937 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 8957 then (if k == 8956 then (41, 66, 34, (-6), 0, (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 8957 then (12, 27, 384, (-116), 0, (-296)) else (0, 0, 0, 0, 0, 0))))) else (if k < 9837 then (if k < 8962 then (if k == 8961 then (13, 30, 384, (-116), (-296), (-208)) else (0, 0, 0, 0, 0, 0)) else (if k < 9762 then (if k == 8962 then (47, 76, (-12), (-36), (-52), (-52)) else (0, 0, 0, 0, 0, 0)) else (if k == 9762 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 9861 then (if k < 9857 then (if k == 9837 then (6, 13, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k == 9857 then (7, 16, 96, 96, (-62), (-80)) else (0, 0, 0, 0, 0, 0))) else (if k < 9862 then (if k == 9861 then (8, 19, 96, 96, (-80), (-62)) else (0, 0, 0, 0, 0, 0)) else (if k == 9862 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 9961 then (if k < 9937 then (if k < 9932 then (if k == 9912 then (14, 33, 3242, 3242, (-1935), (-1935)) else (0, 0, 0, 0, 0, 0)) else (if k < 9936 then (if k == 9932 then (6, 13, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k == 9936 then (6, 13, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)))) else (if k < 9956 then (if k == 9937 then (39, 62, 72, 72, (-44), (-44)) else (0, 0, 0, 0, 0, 0)) else (if k < 9957 then (if k == 9956 then (40, 64, 96, 96, (-70), 0) else (0, 0, 0, 0, 0, 0)) else (if k == 9957 then (42, 68, 120, 96, (-26), (-44)) else (0, 0, 0, 0, 0, 0))))) else (if k < 10837 then (if k < 9962 then (if k == 9961 then (43, 69, 120, 96, (-44), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 10762 then (if k == 9962 then (45, 73, 0, 0, (-3), (-3)) else (0, 0, 0, 0, 0, 0)) else (if k == 10762 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)))) else (if k < 10861 then (if k < 10857 then (if k == 10837 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 10857 then (12, 28, 384, (-116), 0, (-284)) else (0, 0, 0, 0, 0, 0))) else (if k < 10862 then (if k == 10861 then (13, 31, 384, (-116), (-284), (-208)) else (0, 0, 0, 0, 0, 0)) else (if k == 10862 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 11912 then (if k < 10961 then (if k < 10937 then (if k < 10932 then (if k == 10912 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 10936 then (if k == 10932 then (12, 28, 384, (-116), 0, (-284)) else (0, 0, 0, 0, 0, 0)) else (if k == 10936 then (13, 31, 384, (-116), (-284), (-208)) else (0, 0, 0, 0, 0, 0)))) else (if k < 10956 then (if k == 10937 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 10957 then (if k == 10956 then (41, 67, 34, (-6), 0, (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 10957 then (12, 28, 384, (-116), 0, (-284)) else (0, 0, 0, 0, 0, 0))))) else (if k < 11837 then (if k < 10962 then (if k == 10961 then (13, 31, 384, (-116), (-284), (-208)) else (0, 0, 0, 0, 0, 0)) else (if k < 11762 then (if k == 10962 then (48, 77, 15, (-8), (-8), (-8)) else (0, 0, 0, 0, 0, 0)) else (if k == 11762 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 11861 then (if k < 11857 then (if k == 11837 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k == 11857 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0))) else (if k < 11862 then (if k == 11861 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k == 11862 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 11962 then (if k < 11937 then (if k < 11932 then (if k == 11912 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k < 11936 then (if k == 11932 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k == 11936 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)))) else (if k < 11957 then (if k < 11956 then (if k == 11937 then (14, 34, 3242, 3242, (-1935), (-1935)) else (0, 0, 0, 0, 0, 0)) else (if k == 11956 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0))) else (if k < 11961 then (if k == 11957 then (7, 17, 96, 96, (-62), (-62)) else (0, 0, 0, 0, 0, 0)) else (if k == 11961 then (8, 20, 96, 96, (-62), (-62)) else (0, 0, 0, 0, 0, 0))))) else (if k < 12786 then (if k < 12687 then (if k == 11962 then (46, 74, 24, 24, (-10), (-10)) else (0, 0, 0, 0, 0, 0)) else (if k < 12782 then (if k == 12687 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 12782 then (12, 26, 384, (-116), 0, (-296)) else (0, 0, 0, 0, 0, 0)))) else (if k < 12881 then (if k < 12787 then (if k == 12786 then (13, 29, 384, (-116), (-296), (-208)) else (0, 0, 0, 0, 0, 0)) else (if k == 12787 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0))) else (if k < 12882 then (if k == 12881 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 12882 then (12, 26, 384, (-116), 0, (-296)) else (0, 0, 0, 0, 0, 0))))))))) else (if k < 18771 then (if k < 16687 then (if k < 14787 then (if k < 13881 then (if k < 13782 then (if k < 12887 then (if k == 12886 then (13, 29, 384, (-116), (-296), (-208)) else (0, 0, 0, 0, 0, 0)) else (if k < 13687 then (if k == 12887 then (44, 70, (-4), (-11), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 13687 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 13786 then (if k == 13782 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 13787 then (if k == 13786 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 13787 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 13887 then (if k < 13882 then (if k == 13881 then (7, 15, 96, 96, (-62), (-80)) else (0, 0, 0, 0, 0, 0)) else (if k < 13886 then (if k == 13882 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 13886 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 14782 then (if k < 14687 then (if k == 13887 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 14687 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0))) else (if k < 14786 then (if k == 14782 then (12, 27, 384, (-116), 0, (-296)) else (0, 0, 0, 0, 0, 0)) else (if k == 14786 then (13, 30, 384, (-116), (-296), (-208)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 15782 then (if k < 14886 then (if k < 14881 then (if k == 14787 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 14882 then (if k == 14881 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 14882 then (12, 27, 384, (-116), 0, (-296)) else (0, 0, 0, 0, 0, 0)))) else (if k < 14887 then (if k == 14886 then (13, 30, 384, (-116), (-296), (-208)) else (0, 0, 0, 0, 0, 0)) else (if k < 15687 then (if k == 14887 then (44, 71, (-4), (-11), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 15687 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 15881 then (if k < 15786 then (if k == 15782 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 15787 then (if k == 15786 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 15787 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 15886 then (if k < 15882 then (if k == 15881 then (6, 13, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k == 15882 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))) else (if k < 15887 then (if k == 15886 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 15887 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 17882 then (if k < 16886 then (if k < 16787 then (if k < 16782 then (if k == 16687 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 16786 then (if k == 16782 then (12, 28, 384, (-116), 0, (-284)) else (0, 0, 0, 0, 0, 0)) else (if k == 16786 then (13, 31, 384, (-116), (-284), (-208)) else (0, 0, 0, 0, 0, 0)))) else (if k < 16881 then (if k == 16787 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 16882 then (if k == 16881 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 16882 then (12, 28, 384, (-116), 0, (-284)) else (0, 0, 0, 0, 0, 0))))) else (if k < 17782 then (if k < 16887 then (if k == 16886 then (13, 31, 384, (-116), (-284), (-208)) else (0, 0, 0, 0, 0, 0)) else (if k < 17687 then (if k == 16887 then (48, 77, 15, (-8), (-8), (-8)) else (0, 0, 0, 0, 0, 0)) else (if k == 17687 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 17787 then (if k < 17786 then (if k == 17782 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 17786 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))) else (if k < 17881 then (if k == 17787 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 17881 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 18672 then (if k < 18572 then (if k < 17886 then (if k == 17882 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 17887 then (if k == 17886 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 17887 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 18667 then (if k < 18647 then (if k == 18572 then (0, 0, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 18647 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))) else (if k < 18671 then (if k == 18667 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 18671 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))))) else (if k < 18746 then (if k < 18722 then (if k == 18672 then (0, 0, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 18742 then (if k == 18722 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 18742 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 18766 then (if k < 18747 then (if k == 18746 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 18747 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))) else (if k < 18767 then (if k == 18766 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 18767 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)))))))) else (if k < 19821 then (if k < 19647 then (if k < 18842 then (if k < 18821 then (if k < 18772 then (if k == 18771 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 18817 then (if k == 18772 then (0, 0, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 18817 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)))) else (if k < 18822 then (if k == 18821 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 18841 then (if k == 18822 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 18841 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))))) else (if k < 18866 then (if k < 18846 then (if k == 18842 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 18847 then (if k == 18846 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 18847 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)))) else (if k < 18871 then (if k < 18867 then (if k == 18866 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 18867 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0))) else (if k < 19572 then (if k == 18871 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 19572 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 19746 then (if k < 19672 then (if k < 19667 then (if k == 19647 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 19671 then (if k == 19667 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 19671 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 19722 then (if k == 19672 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 19742 then (if k == 19722 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 19742 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 19767 then (if k < 19747 then (if k == 19746 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 19766 then (if k == 19747 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 19766 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 19772 then (if k < 19771 then (if k == 19767 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 19771 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))) else (if k < 19817 then (if k == 19772 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 19817 then (14, 32, 3242, 3242, (-1935), (-1935)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 20672 then (if k < 19866 then (if k < 19842 then (if k < 19822 then (if k == 19821 then (8, 18, 96, 96, (-80), (-62)) else (0, 0, 0, 0, 0, 0)) else (if k < 19841 then (if k == 19822 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 19841 then (8, 18, 96, 96, (-80), (-62)) else (0, 0, 0, 0, 0, 0)))) else (if k < 19846 then (if k == 19842 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 19847 then (if k == 19846 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 19847 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 20572 then (if k < 19867 then (if k == 19866 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 19871 then (if k == 19867 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 19871 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 20667 then (if k < 20647 then (if k == 20572 then (0, 1, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 20647 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))) else (if k < 20671 then (if k == 20667 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 20671 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 20771 then (if k < 20746 then (if k < 20722 then (if k == 20672 then (0, 1, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 20742 then (if k == 20722 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 20742 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 20766 then (if k < 20747 then (if k == 20746 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 20747 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))) else (if k < 20767 then (if k == 20766 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 20767 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0))))) else (if k < 20821 then (if k < 20772 then (if k == 20771 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 20817 then (if k == 20772 then (0, 1, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 20817 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)))) else (if k < 20841 then (if k < 20822 then (if k == 20821 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 20822 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0))) else (if k < 20842 then (if k == 20841 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 20842 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)))))))))) else (if k < 25758 then (if k < 23667 then (if k < 21867 then (if k < 21747 then (if k < 21647 then (if k < 20867 then (if k < 20847 then (if k == 20846 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 20866 then (if k == 20847 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 20866 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 20871 then (if k == 20867 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 21572 then (if k == 20871 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 21572 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 21672 then (if k < 21667 then (if k == 21647 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 21671 then (if k == 21667 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 21671 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 21742 then (if k < 21722 then (if k == 21672 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 21722 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))) else (if k < 21746 then (if k == 21742 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 21746 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 21821 then (if k < 21771 then (if k < 21766 then (if k == 21747 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 21767 then (if k == 21766 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 21767 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 21772 then (if k == 21771 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 21817 then (if k == 21772 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 21817 then (6, 13, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0))))) else (if k < 21842 then (if k < 21822 then (if k == 21821 then (6, 13, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k < 21841 then (if k == 21822 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 21841 then (6, 13, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)))) else (if k < 21847 then (if k < 21846 then (if k == 21842 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 21846 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))) else (if k < 21866 then (if k == 21847 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 21866 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 22771 then (if k < 22672 then (if k < 22647 then (if k < 21871 then (if k == 21867 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 22572 then (if k == 21871 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 22572 then (0, 2, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 22667 then (if k == 22647 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 22671 then (if k == 22667 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 22671 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))))) else (if k < 22746 then (if k < 22722 then (if k == 22672 then (0, 2, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 22742 then (if k == 22722 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 22742 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 22766 then (if k < 22747 then (if k == 22746 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 22747 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))) else (if k < 22767 then (if k == 22766 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 22767 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 22846 then (if k < 22821 then (if k < 22772 then (if k == 22771 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 22817 then (if k == 22772 then (0, 2, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 22817 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)))) else (if k < 22841 then (if k < 22822 then (if k == 22821 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 22822 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0))) else (if k < 22842 then (if k == 22841 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 22842 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0))))) else (if k < 22867 then (if k < 22847 then (if k == 22846 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 22866 then (if k == 22847 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 22866 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 23572 then (if k < 22871 then (if k == 22867 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 22871 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))) else (if k < 23647 then (if k == 23572 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 23647 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))))))) else (if k < 24714 then (if k < 23822 then (if k < 23747 then (if k < 23722 then (if k < 23671 then (if k == 23667 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 23672 then (if k == 23671 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 23672 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 23742 then (if k == 23722 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 23746 then (if k == 23742 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 23746 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 23771 then (if k < 23766 then (if k == 23747 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 23767 then (if k == 23766 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 23767 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 23817 then (if k < 23772 then (if k == 23771 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 23772 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))) else (if k < 23821 then (if k == 23817 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k == 23821 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 23867 then (if k < 23846 then (if k < 23841 then (if k == 23822 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 23842 then (if k == 23841 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k == 23842 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 23847 then (if k == 23846 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 23866 then (if k == 23847 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 23866 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 24639 then (if k < 23871 then (if k == 23867 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 24564 then (if k == 23871 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 24564 then (0, 0, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 24663 then (if k < 24659 then (if k == 24639 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 24659 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))) else (if k < 24664 then (if k == 24663 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 24664 then (0, 0, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 24838 then (if k < 24763 then (if k < 24739 then (if k < 24734 then (if k == 24714 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 24738 then (if k == 24734 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 24738 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 24758 then (if k == 24739 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 24759 then (if k == 24758 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 24759 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))))) else (if k < 24813 then (if k < 24764 then (if k == 24763 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 24809 then (if k == 24764 then (0, 0, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 24809 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 24833 then (if k < 24814 then (if k == 24813 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 24814 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0))) else (if k < 24834 then (if k == 24833 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 24834 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 25659 then (if k < 24859 then (if k < 24839 then (if k == 24838 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 24858 then (if k == 24839 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 24858 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 25564 then (if k < 24863 then (if k == 24859 then (1, 6, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 24863 then (9, 21, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0))) else (if k < 25639 then (if k == 25564 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 25639 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 25714 then (if k < 25663 then (if k == 25659 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 25664 then (if k == 25663 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 25664 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 25738 then (if k < 25734 then (if k == 25714 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 25734 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))) else (if k < 25739 then (if k == 25738 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 25739 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))))))) else (if k < 27833 then (if k < 26764 then (if k < 25863 then (if k < 25814 then (if k < 25764 then (if k < 25759 then (if k == 25758 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 25763 then (if k == 25759 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 25763 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 25809 then (if k == 25764 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 25813 then (if k == 25809 then (7, 15, 96, 96, (-62), (-80)) else (0, 0, 0, 0, 0, 0)) else (if k == 25813 then (14, 32, 3242, 3242, (-1935), (-1935)) else (0, 0, 0, 0, 0, 0))))) else (if k < 25838 then (if k < 25833 then (if k == 25814 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 25834 then (if k == 25833 then (7, 15, 96, 96, (-62), (-80)) else (0, 0, 0, 0, 0, 0)) else (if k == 25834 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 25858 then (if k < 25839 then (if k == 25838 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 25839 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))) else (if k < 25859 then (if k == 25858 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 25859 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 26714 then (if k < 26659 then (if k < 26564 then (if k == 25863 then (0, 3, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 26639 then (if k == 26564 then (0, 1, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 26639 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 26663 then (if k == 26659 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 26664 then (if k == 26663 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 26664 then (0, 1, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 26739 then (if k < 26734 then (if k == 26714 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 26738 then (if k == 26734 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 26738 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 26759 then (if k < 26758 then (if k == 26739 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 26758 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))) else (if k < 26763 then (if k == 26759 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 26763 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 27659 then (if k < 26838 then (if k < 26814 then (if k < 26809 then (if k == 26764 then (0, 1, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 26813 then (if k == 26809 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 26813 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)))) else (if k < 26833 then (if k == 26814 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 26834 then (if k == 26833 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 26834 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))))) else (if k < 26859 then (if k < 26839 then (if k == 26838 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 26858 then (if k == 26839 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 26858 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 27564 then (if k < 26863 then (if k == 26859 then (1, 7, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 26863 then (9, 22, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0))) else (if k < 27639 then (if k == 27564 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 27639 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 27758 then (if k < 27714 then (if k < 27663 then (if k == 27659 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 27664 then (if k == 27663 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 27664 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 27738 then (if k < 27734 then (if k == 27714 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 27734 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))) else (if k < 27739 then (if k == 27738 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 27739 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 27764 then (if k < 27759 then (if k == 27758 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 27763 then (if k == 27759 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 27763 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 27813 then (if k < 27809 then (if k == 27764 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 27809 then (6, 13, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0))) else (if k < 27814 then (if k == 27813 then (6, 13, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k == 27814 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))))))) else (if k < 28839 then (if k < 28734 then (if k < 27863 then (if k < 27839 then (if k < 27834 then (if k == 27833 then (6, 13, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k < 27838 then (if k == 27834 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 27838 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 27858 then (if k == 27839 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 27859 then (if k == 27858 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 27859 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 28659 then (if k < 28564 then (if k == 27863 then (0, 4, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 28639 then (if k == 28564 then (0, 2, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 28639 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 28664 then (if k < 28663 then (if k == 28659 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 28663 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))) else (if k < 28714 then (if k == 28664 then (0, 2, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 28714 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 28764 then (if k < 28758 then (if k < 28738 then (if k == 28734 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 28739 then (if k == 28738 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 28739 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 28759 then (if k == 28758 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k < 28763 then (if k == 28759 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 28763 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0))))) else (if k < 28814 then (if k < 28809 then (if k == 28764 then (0, 2, 12, (-3), (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 28813 then (if k == 28809 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 28813 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)))) else (if k < 28834 then (if k < 28833 then (if k == 28814 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 28833 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0))) else (if k < 28838 then (if k == 28834 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 28838 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 29758 then (if k < 29659 then (if k < 28863 then (if k < 28858 then (if k == 28839 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 28859 then (if k == 28858 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)) else (if k == 28859 then (1, 8, 57, (-12), (-37), (-37)) else (0, 0, 0, 0, 0, 0)))) else (if k < 29564 then (if k == 28863 then (9, 23, 30, (-16), (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k < 29639 then (if k == 29564 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 29639 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 29714 then (if k < 29663 then (if k == 29659 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 29664 then (if k == 29663 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 29664 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 29738 then (if k < 29734 then (if k == 29714 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 29734 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))) else (if k < 29739 then (if k == 29738 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 29739 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 29833 then (if k < 29764 then (if k < 29759 then (if k == 29758 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k < 29763 then (if k == 29759 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 29763 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 29813 then (if k < 29809 then (if k == 29764 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 29809 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0))) else (if k < 29814 then (if k == 29813 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k == 29814 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))))) else (if k < 29839 then (if k < 29834 then (if k == 29833 then (6, 14, 3242, 3242, (-855), (-855)) else (0, 0, 0, 0, 0, 0)) else (if k < 29838 then (if k == 29834 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 29838 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))) else (if k < 29859 then (if k < 29858 then (if k == 29839 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 29858 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0))) else (if k < 29863 then (if k == 29859 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)) else (if k == 29863 then (0, 5, 12, 12, (-14), (-14)) else (0, 0, 0, 0, 0, 0)))))))))))

def lookup71_t1 (k : Nat) : Nat × Nat × Int × Int × Int × Int :=
(if k < 123711 then (if k < 117631 then (if k < 53631 then (if k < 53599 then (if k < 53583 then (if k < 53575 then (if k < 53571 then (if k < 53569 then (if k == 53568 then (2, 9, 208, 208, (-32), (-32)) else (0, 0, 0, 0, 0, 0)) else (if k < 53570 then (if k == 53569 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 53570 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))) else (if k < 53573 then (if k < 53572 then (if k == 53571 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 53572 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 53574 then (if k == 53573 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 53574 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))))) else (if k < 53579 then (if k < 53577 then (if k < 53576 then (if k == 53575 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 53576 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 53578 then (if k == 53577 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 53578 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))) else (if k < 53581 then (if k < 53580 then (if k == 53579 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 53580 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 53582 then (if k == 53581 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 53582 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 53591 then (if k < 53587 then (if k < 53585 then (if k < 53584 then (if k == 53583 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 53584 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 53586 then (if k == 53585 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53586 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))) else (if k < 53589 then (if k < 53588 then (if k == 53587 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 53588 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 53590 then (if k == 53589 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 53590 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))))) else (if k < 53595 then (if k < 53593 then (if k < 53592 then (if k == 53591 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 53592 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 53594 then (if k == 53593 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 53594 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))) else (if k < 53597 then (if k < 53596 then (if k == 53595 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 53596 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 53598 then (if k == 53597 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 53598 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 53615 then (if k < 53607 then (if k < 53603 then (if k < 53601 then (if k < 53600 then (if k == 53599 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 53600 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 53602 then (if k == 53601 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53602 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)))) else (if k < 53605 then (if k < 53604 then (if k == 53603 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53604 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 53606 then (if k == 53605 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53606 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))))) else (if k < 53611 then (if k < 53609 then (if k < 53608 then (if k == 53607 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53608 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 53610 then (if k == 53609 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53610 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)))) else (if k < 53613 then (if k < 53612 then (if k == 53611 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53612 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 53614 then (if k == 53613 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53614 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 53623 then (if k < 53619 then (if k < 53617 then (if k < 53616 then (if k == 53615 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 53616 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 53618 then (if k == 53617 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53618 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)))) else (if k < 53621 then (if k < 53620 then (if k == 53619 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53620 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 53622 then (if k == 53621 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53622 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))))) else (if k < 53627 then (if k < 53625 then (if k < 53624 then (if k == 53623 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53624 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 53626 then (if k == 53625 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53626 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)))) else (if k < 53629 then (if k < 53628 then (if k == 53627 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53628 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 53630 then (if k == 53629 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 53630 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)))))))) else (if k < 117599 then (if k < 117583 then (if k < 117575 then (if k < 117571 then (if k < 117569 then (if k < 117568 then (if k == 53631 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 117568 then (10, 24, 48, 48, (-28), (-28)) else (0, 0, 0, 0, 0, 0))) else (if k < 117570 then (if k == 117569 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 117570 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))) else (if k < 117573 then (if k < 117572 then (if k == 117571 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 117572 then (10, 24, 48, 48, (-28), (-28)) else (0, 0, 0, 0, 0, 0))) else (if k < 117574 then (if k == 117573 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 117574 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))))) else (if k < 117579 then (if k < 117577 then (if k < 117576 then (if k == 117575 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 117576 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 117578 then (if k == 117577 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 117578 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))) else (if k < 117581 then (if k < 117580 then (if k == 117579 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 117580 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 117582 then (if k == 117581 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 117582 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 117591 then (if k < 117587 then (if k < 117585 then (if k < 117584 then (if k == 117583 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 117584 then (11, 25, 24, 24, (-26), (-26)) else (0, 0, 0, 0, 0, 0))) else (if k < 117586 then (if k == 117585 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117586 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 117589 then (if k < 117588 then (if k == 117587 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 117588 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 117590 then (if k == 117589 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117590 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 117595 then (if k < 117593 then (if k < 117592 then (if k == 117591 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 117592 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 117594 then (if k == 117593 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117594 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 117597 then (if k < 117596 then (if k == 117595 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 117596 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 117598 then (if k == 117597 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117598 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 117615 then (if k < 117607 then (if k < 117603 then (if k < 117601 then (if k < 117600 then (if k == 117599 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 117600 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 117602 then (if k == 117601 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117602 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 117605 then (if k < 117604 then (if k == 117603 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117604 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 117606 then (if k == 117605 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117606 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 117611 then (if k < 117609 then (if k < 117608 then (if k == 117607 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117608 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 117610 then (if k == 117609 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117610 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 117613 then (if k < 117612 then (if k == 117611 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117612 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 117614 then (if k == 117613 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117614 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 117623 then (if k < 117619 then (if k < 117617 then (if k < 117616 then (if k == 117615 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117616 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 117618 then (if k == 117617 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117618 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 117621 then (if k < 117620 then (if k == 117619 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117620 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 117622 then (if k == 117621 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117622 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 117627 then (if k < 117625 then (if k < 117624 then (if k == 117623 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117624 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 117626 then (if k == 117625 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117626 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 117629 then (if k < 117628 then (if k == 117627 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117628 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 117630 then (if k == 117629 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 117630 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))))))) else (if k < 122430 then (if k < 122398 then (if k < 122382 then (if k < 122374 then (if k < 122370 then (if k < 122368 then (if k == 117631 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k < 122369 then (if k == 122368 then (2, 9, 208, 208, (-32), (-32)) else (0, 0, 0, 0, 0, 0)) else (if k == 122369 then (2, 9, 208, 208, (-32), (-32)) else (0, 0, 0, 0, 0, 0)))) else (if k < 122372 then (if k < 122371 then (if k == 122370 then (2, 9, 208, 208, (-32), (-32)) else (0, 0, 0, 0, 0, 0)) else (if k == 122371 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 122373 then (if k == 122372 then (2, 9, 208, 208, (-32), (-32)) else (0, 0, 0, 0, 0, 0)) else (if k == 122373 then (2, 9, 208, 208, (-32), (-32)) else (0, 0, 0, 0, 0, 0))))) else (if k < 122378 then (if k < 122376 then (if k < 122375 then (if k == 122374 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122375 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 122377 then (if k == 122376 then (2, 9, 208, 208, (-32), (-32)) else (0, 0, 0, 0, 0, 0)) else (if k == 122377 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))) else (if k < 122380 then (if k < 122379 then (if k == 122378 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122379 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 122381 then (if k == 122380 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122381 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 122390 then (if k < 122386 then (if k < 122384 then (if k < 122383 then (if k == 122382 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122383 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 122385 then (if k == 122384 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122385 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))) else (if k < 122388 then (if k < 122387 then (if k == 122386 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122387 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 122389 then (if k == 122388 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122389 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))))) else (if k < 122394 then (if k < 122392 then (if k < 122391 then (if k == 122390 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122391 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 122393 then (if k == 122392 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122393 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))) else (if k < 122396 then (if k < 122395 then (if k == 122394 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122395 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 122397 then (if k == 122396 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122397 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 122414 then (if k < 122406 then (if k < 122402 then (if k < 122400 then (if k < 122399 then (if k == 122398 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122399 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 122401 then (if k == 122400 then (11, 25, 24, 24, (-26), (-26)) else (0, 0, 0, 0, 0, 0)) else (if k == 122401 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 122404 then (if k < 122403 then (if k == 122402 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122403 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 122405 then (if k == 122404 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 122405 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 122410 then (if k < 122408 then (if k < 122407 then (if k == 122406 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122407 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 122409 then (if k == 122408 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 122409 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 122412 then (if k < 122411 then (if k == 122410 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122411 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 122413 then (if k == 122412 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 122413 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 122422 then (if k < 122418 then (if k < 122416 then (if k < 122415 then (if k == 122414 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 122415 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 122417 then (if k == 122416 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 122417 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 122420 then (if k < 122419 then (if k == 122418 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 122419 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 122421 then (if k == 122420 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 122421 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 122426 then (if k < 122424 then (if k < 122423 then (if k == 122422 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 122423 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 122425 then (if k == 122424 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 122425 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 122428 then (if k < 122427 then (if k == 122426 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 122427 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 122429 then (if k == 122428 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 122429 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))))) else (if k < 123679 then (if k < 123663 then (if k < 123654 then (if k < 123650 then (if k < 123648 then (if k < 122431 then (if k == 122430 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 122431 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123649 then (if k == 123648 then (15, 35, 24, 4, 16, (-2)) else (0, 0, 0, 0, 0, 0)) else (if k == 123649 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123652 then (if k < 123651 then (if k == 123650 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123651 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 123653 then (if k == 123652 then (16, 36, 32, 12, 10, (-4)) else (0, 0, 0, 0, 0, 0)) else (if k == 123653 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))))) else (if k < 123659 then (if k < 123657 then (if k < 123655 then (if k == 123654 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123655 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))) else (if k < 123658 then (if k == 123657 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123658 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123661 then (if k < 123660 then (if k == 123659 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123660 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123662 then (if k == 123661 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123662 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 123671 then (if k < 123667 then (if k < 123665 then (if k < 123664 then (if k == 123663 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123664 then (15, 35, 24, 4, 16, (-2)) else (0, 0, 0, 0, 0, 0))) else (if k < 123666 then (if k == 123665 then (15, 35, 24, 4, 16, (-2)) else (0, 0, 0, 0, 0, 0)) else (if k == 123666 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123669 then (if k < 123668 then (if k == 123667 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123668 then (21, 41, 48, 0, 0, (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123670 then (if k == 123669 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123670 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 123675 then (if k < 123673 then (if k < 123672 then (if k == 123671 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123672 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123674 then (if k == 123673 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123674 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123677 then (if k < 123676 then (if k == 123675 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123676 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123678 then (if k == 123677 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123678 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 123695 then (if k < 123687 then (if k < 123683 then (if k < 123681 then (if k < 123680 then (if k == 123679 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123680 then (15, 35, 24, 4, 16, (-2)) else (0, 0, 0, 0, 0, 0))) else (if k < 123682 then (if k == 123681 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123682 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123685 then (if k < 123684 then (if k == 123683 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123684 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123686 then (if k == 123685 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123686 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 123691 then (if k < 123689 then (if k < 123688 then (if k == 123687 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123688 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123690 then (if k == 123689 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123690 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123693 then (if k < 123692 then (if k == 123691 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123692 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123694 then (if k == 123693 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123694 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 123703 then (if k < 123699 then (if k < 123697 then (if k < 123696 then (if k == 123695 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123696 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 123698 then (if k == 123697 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 123698 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123701 then (if k < 123700 then (if k == 123699 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123700 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 123702 then (if k == 123701 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 123702 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 123707 then (if k < 123705 then (if k < 123704 then (if k == 123703 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123704 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 123706 then (if k == 123705 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123706 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123709 then (if k < 123708 then (if k == 123707 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123708 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123710 then (if k == 123709 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123710 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))))))) else (if k < 125249 then (if k < 123967 then (if k < 123935 then (if k < 123919 then (if k < 123911 then (if k < 123907 then (if k < 123904 then (if k == 123711 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k < 123905 then (if k == 123904 then (22, 42, 24, 4, (-2), 16) else (0, 0, 0, 0, 0, 0)) else (if k == 123905 then (23, 43, 32, 12, (-4), 10) else (0, 0, 0, 0, 0, 0)))) else (if k < 123909 then (if k < 123908 then (if k == 123907 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123908 then (22, 42, 24, 4, (-2), 16) else (0, 0, 0, 0, 0, 0))) else (if k < 123910 then (if k == 123909 then (23, 43, 32, 12, (-4), 10) else (0, 0, 0, 0, 0, 0)) else (if k == 123910 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 123915 then (if k < 123913 then (if k < 123912 then (if k == 123911 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123912 then (22, 42, 24, 4, (-2), 16) else (0, 0, 0, 0, 0, 0))) else (if k < 123914 then (if k == 123913 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123914 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123917 then (if k < 123916 then (if k == 123915 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123916 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123918 then (if k == 123917 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123918 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 123927 then (if k < 123923 then (if k < 123921 then (if k < 123920 then (if k == 123919 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123920 then (22, 42, 24, 4, (-2), 16) else (0, 0, 0, 0, 0, 0))) else (if k < 123922 then (if k == 123921 then (26, 46, 48, 0, (-20), 0) else (0, 0, 0, 0, 0, 0)) else (if k == 123922 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123925 then (if k < 123924 then (if k == 123923 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123924 then (22, 42, 24, 4, (-2), 16) else (0, 0, 0, 0, 0, 0))) else (if k < 123926 then (if k == 123925 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123926 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 123931 then (if k < 123929 then (if k < 123928 then (if k == 123927 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123928 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123930 then (if k == 123929 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123930 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123933 then (if k < 123932 then (if k == 123931 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123932 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123934 then (if k == 123933 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123934 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 123951 then (if k < 123943 then (if k < 123939 then (if k < 123937 then (if k < 123936 then (if k == 123935 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123936 then (22, 42, 24, 4, (-2), 16) else (0, 0, 0, 0, 0, 0))) else (if k < 123938 then (if k == 123937 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123938 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123941 then (if k < 123940 then (if k == 123939 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123940 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123942 then (if k == 123941 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123942 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 123947 then (if k < 123945 then (if k < 123944 then (if k == 123943 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123944 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123946 then (if k == 123945 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123946 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123949 then (if k < 123948 then (if k == 123947 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123948 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123950 then (if k == 123949 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123950 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 123959 then (if k < 123955 then (if k < 123953 then (if k < 123952 then (if k == 123951 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123952 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 123954 then (if k == 123953 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 123954 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123957 then (if k < 123956 then (if k == 123955 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123956 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 123958 then (if k == 123957 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 123958 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 123963 then (if k < 123961 then (if k < 123960 then (if k == 123959 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123960 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 123962 then (if k == 123961 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123962 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123965 then (if k < 123964 then (if k == 123963 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123964 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123966 then (if k == 123965 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123966 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))))) else (if k < 124001 then (if k < 123985 then (if k < 123976 then (if k < 123972 then (if k < 123970 then (if k < 123969 then (if k == 123967 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123969 then (33, 56, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123971 then (if k == 123970 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123971 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123974 then (if k < 123973 then (if k == 123972 then (34, 57, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123973 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123975 then (if k == 123974 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123975 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0))))) else (if k < 123980 then (if k < 123978 then (if k < 123977 then (if k == 123976 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123977 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123979 then (if k == 123978 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123979 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123982 then (if k < 123981 then (if k == 123980 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123981 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123983 then (if k == 123982 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)) else (if k == 123983 then (3, 10, 168, 168, (-116), (-116)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 123993 then (if k < 123989 then (if k < 123987 then (if k < 123986 then (if k == 123985 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123986 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123988 then (if k == 123987 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123988 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123991 then (if k < 123990 then (if k == 123989 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123990 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123992 then (if k == 123991 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123992 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 123997 then (if k < 123995 then (if k < 123994 then (if k == 123993 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123994 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 123996 then (if k == 123995 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123996 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 123999 then (if k < 123998 then (if k == 123997 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 123998 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 124000 then (if k == 123999 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124000 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 124017 then (if k < 124009 then (if k < 124005 then (if k < 124003 then (if k < 124002 then (if k == 124001 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124002 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 124004 then (if k == 124003 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124004 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 124007 then (if k < 124006 then (if k == 124005 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124006 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 124008 then (if k == 124007 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124008 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 124013 then (if k < 124011 then (if k < 124010 then (if k == 124009 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124010 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 124012 then (if k == 124011 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124012 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 124015 then (if k < 124014 then (if k == 124013 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124014 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 124016 then (if k == 124015 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124016 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 124025 then (if k < 124021 then (if k < 124019 then (if k < 124018 then (if k == 124017 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124018 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 124020 then (if k == 124019 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124020 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 124023 then (if k < 124022 then (if k == 124021 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124022 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 124024 then (if k == 124023 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124024 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 124029 then (if k < 124027 then (if k < 124026 then (if k == 124025 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124026 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 124028 then (if k == 124027 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124028 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 124031 then (if k < 124030 then (if k == 124029 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 124030 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125248 then (if k == 124031 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125248 then (15, 35, 24, 4, 16, (-2)) else (0, 0, 0, 0, 0, 0))))))))) else (if k < 125504 then (if k < 125280 then (if k < 125264 then (if k < 125256 then (if k < 125252 then (if k < 125250 then (if k == 125249 then (15, 35, 24, 4, 16, (-2)) else (0, 0, 0, 0, 0, 0)) else (if k < 125251 then (if k == 125250 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125251 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125254 then (if k < 125253 then (if k == 125252 then (21, 41, 48, 0, 0, (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125253 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125255 then (if k == 125254 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125255 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 125260 then (if k < 125258 then (if k < 125257 then (if k == 125256 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125257 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125259 then (if k == 125258 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125259 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125262 then (if k < 125261 then (if k == 125260 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125261 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125263 then (if k == 125262 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125263 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 125272 then (if k < 125268 then (if k < 125266 then (if k < 125265 then (if k == 125264 then (15, 35, 24, 4, 16, (-2)) else (0, 0, 0, 0, 0, 0)) else (if k == 125265 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125267 then (if k == 125266 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125267 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125270 then (if k < 125269 then (if k == 125268 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125269 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125271 then (if k == 125270 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125271 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 125276 then (if k < 125274 then (if k < 125273 then (if k == 125272 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125273 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125275 then (if k == 125274 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125275 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125278 then (if k < 125277 then (if k == 125276 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125277 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125279 then (if k == 125278 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125279 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 125296 then (if k < 125288 then (if k < 125284 then (if k < 125282 then (if k < 125281 then (if k == 125280 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125281 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125283 then (if k == 125282 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125283 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125286 then (if k < 125285 then (if k == 125284 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125285 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125287 then (if k == 125286 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125287 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 125292 then (if k < 125290 then (if k < 125289 then (if k == 125288 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125289 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125291 then (if k == 125290 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125291 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125294 then (if k < 125293 then (if k == 125292 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125293 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125295 then (if k == 125294 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125295 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 125304 then (if k < 125300 then (if k < 125298 then (if k < 125297 then (if k == 125296 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 125297 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 125299 then (if k == 125298 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 125299 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125302 then (if k < 125301 then (if k == 125300 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 125301 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 125303 then (if k == 125302 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 125303 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 125308 then (if k < 125306 then (if k < 125305 then (if k == 125304 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 125305 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 125307 then (if k == 125306 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125307 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125310 then (if k < 125309 then (if k == 125308 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 125309 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125311 then (if k == 125310 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125311 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))))) else (if k < 125536 then (if k < 125520 then (if k < 125512 then (if k < 125508 then (if k < 125506 then (if k < 125505 then (if k == 125504 then (22, 42, 24, 4, (-2), 16) else (0, 0, 0, 0, 0, 0)) else (if k == 125505 then (26, 46, 48, 0, (-20), 0) else (0, 0, 0, 0, 0, 0))) else (if k < 125507 then (if k == 125506 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125507 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125510 then (if k < 125509 then (if k == 125508 then (22, 42, 24, 4, (-2), 16) else (0, 0, 0, 0, 0, 0)) else (if k == 125509 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125511 then (if k == 125510 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125511 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 125516 then (if k < 125514 then (if k < 125513 then (if k == 125512 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125513 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125515 then (if k == 125514 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125515 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125518 then (if k < 125517 then (if k == 125516 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125517 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125519 then (if k == 125518 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125519 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 125528 then (if k < 125524 then (if k < 125522 then (if k < 125521 then (if k == 125520 then (22, 42, 24, 4, (-2), 16) else (0, 0, 0, 0, 0, 0)) else (if k == 125521 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125523 then (if k == 125522 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125523 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125526 then (if k < 125525 then (if k == 125524 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125525 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125527 then (if k == 125526 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125527 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 125532 then (if k < 125530 then (if k < 125529 then (if k == 125528 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125529 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125531 then (if k == 125530 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125531 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125534 then (if k < 125533 then (if k == 125532 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125533 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125535 then (if k == 125534 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125535 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 125552 then (if k < 125544 then (if k < 125540 then (if k < 125538 then (if k < 125537 then (if k == 125536 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125537 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125539 then (if k == 125538 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125539 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125542 then (if k < 125541 then (if k == 125540 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125541 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125543 then (if k == 125542 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125543 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 125548 then (if k < 125546 then (if k < 125545 then (if k == 125544 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125545 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125547 then (if k == 125546 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125547 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125550 then (if k < 125549 then (if k == 125548 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125549 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125551 then (if k == 125550 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125551 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 125560 then (if k < 125556 then (if k < 125554 then (if k < 125553 then (if k == 125552 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 125553 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 125555 then (if k == 125554 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 125555 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125558 then (if k < 125557 then (if k == 125556 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 125557 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 125559 then (if k == 125558 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 125559 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 125564 then (if k < 125562 then (if k < 125561 then (if k == 125560 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 125561 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0))) else (if k < 125563 then (if k == 125562 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125563 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))) else (if k < 125566 then (if k < 125565 then (if k == 125564 then (4, 11, 96, 96, (-68), (-68)) else (0, 0, 0, 0, 0, 0)) else (if k == 125565 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 125567 then (if k == 125566 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 125567 then (5, 12, 24, 24, (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))))))))

def lookup71_t2 (k : Nat) : Nat × Nat × Int × Int × Int × Int :=
(if k < 39 then (if k < 19 then (if k < 9 then (if k < 4 then (if k < 2 then (if k < 1 then (if k == 0 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k == 1 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0))) else (if k < 3 then (if k == 2 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k == 3 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0)))) else (if k < 6 then (if k < 5 then (if k == 4 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k == 5 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0))) else (if k < 7 then (if k == 6 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k < 8 then (if k == 7 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k == 8 then (19, 39, 72, 72, 0, (-20)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 14 then (if k < 11 then (if k < 10 then (if k == 9 then (19, 39, 72, 72, 0, (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 10 then (20, 40, 0, 0, 0, (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 12 then (if k == 11 then (20, 40, 0, 0, 0, (-20)) else (0, 0, 0, 0, 0, 0)) else (if k < 13 then (if k == 12 then (20, 40, 0, 0, 0, (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 13 then (20, 40, 0, 0, 0, (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 16 then (if k < 15 then (if k == 14 then (20, 40, 0, 0, 0, (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 15 then (20, 40, 0, 0, 0, (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 17 then (if k == 16 then (20, 40, 0, 0, 0, (-20)) else (0, 0, 0, 0, 0, 0)) else (if k < 18 then (if k == 17 then (20, 40, 0, 0, 0, (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 18 then (20, 40, 0, 0, 0, (-20)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 29 then (if k < 24 then (if k < 21 then (if k < 20 then (if k == 19 then (20, 40, 0, 0, 0, (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 20 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0))) else (if k < 22 then (if k == 21 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k < 23 then (if k == 22 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k == 23 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0))))) else (if k < 26 then (if k < 25 then (if k == 24 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k == 25 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0))) else (if k < 27 then (if k == 26 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k < 28 then (if k == 27 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k == 28 then (24, 44, 72, 72, (-20), 0) else (0, 0, 0, 0, 0, 0)))))) else (if k < 34 then (if k < 31 then (if k < 30 then (if k == 29 then (24, 44, 72, 72, (-20), 0) else (0, 0, 0, 0, 0, 0)) else (if k == 30 then (25, 45, 0, 0, (-20), 0) else (0, 0, 0, 0, 0, 0))) else (if k < 32 then (if k == 31 then (25, 45, 0, 0, (-20), 0) else (0, 0, 0, 0, 0, 0)) else (if k < 33 then (if k == 32 then (25, 45, 0, 0, (-20), 0) else (0, 0, 0, 0, 0, 0)) else (if k == 33 then (25, 45, 0, 0, (-20), 0) else (0, 0, 0, 0, 0, 0))))) else (if k < 36 then (if k < 35 then (if k == 34 then (25, 45, 0, 0, (-20), 0) else (0, 0, 0, 0, 0, 0)) else (if k == 35 then (25, 45, 0, 0, (-20), 0) else (0, 0, 0, 0, 0, 0))) else (if k < 37 then (if k == 36 then (25, 45, 0, 0, (-20), 0) else (0, 0, 0, 0, 0, 0)) else (if k < 38 then (if k == 37 then (25, 45, 0, 0, (-20), 0) else (0, 0, 0, 0, 0, 0)) else (if k == 38 then (25, 45, 0, 0, (-20), 0) else (0, 0, 0, 0, 0, 0)))))))) else (if k < 60 then (if k < 49 then (if k < 44 then (if k < 41 then (if k < 40 then (if k == 39 then (25, 45, 0, 0, (-20), 0) else (0, 0, 0, 0, 0, 0)) else (if k == 40 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0))) else (if k < 42 then (if k == 41 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k < 43 then (if k == 42 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k == 43 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0))))) else (if k < 46 then (if k < 45 then (if k == 44 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k == 45 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0))) else (if k < 47 then (if k == 46 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k < 48 then (if k == 47 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k == 48 then (27, 47, 8, 8, (-28), (-28)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 55 then (if k < 52 then (if k < 50 then (if k == 49 then (28, 48, 104, 104, (-28), (-28)) else (0, 0, 0, 0, 0, 0)) else (if k == 50 then (27, 47, 8, 8, (-28), (-28)) else (0, 0, 0, 0, 0, 0))) else (if k < 53 then (if k == 52 then (31, 54, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k < 54 then (if k == 53 then (32, 55, 0, 0, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 54 then (31, 54, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 57 then (if k < 56 then (if k == 55 then (31, 54, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 56 then (31, 54, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 58 then (if k == 57 then (31, 54, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k < 59 then (if k == 58 then (31, 54, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 59 then (31, 54, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0))))))) else (if k < 70 then (if k < 65 then (if k < 62 then (if k < 61 then (if k == 60 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k == 61 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0))) else (if k < 63 then (if k == 62 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k < 64 then (if k == 63 then (17, 37, 8, 0, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k == 64 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0))))) else (if k < 67 then (if k < 66 then (if k == 65 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k == 66 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0))) else (if k < 68 then (if k == 67 then (18, 38, 8, 8, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k < 69 then (if k == 68 then (35, 58, 0, 0, (-2), (-2)) else (0, 0, 0, 0, 0, 0)) else (if k == 69 then (36, 59, 8, 8, (-2), (-2)) else (0, 0, 0, 0, 0, 0)))))) else (if k < 75 then (if k < 72 then (if k < 71 then (if k == 70 then (37, 60, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 71 then (38, 61, 0, 0, (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 73 then (if k == 72 then (31, 54, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k < 74 then (if k == 73 then (32, 55, 0, 0, (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 74 then (31, 54, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0))))) else (if k < 77 then (if k < 76 then (if k == 75 then (31, 54, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 76 then (31, 54, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0))) else (if k < 78 then (if k == 77 then (31, 54, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k < 79 then (if k == 78 then (31, 54, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0)) else (if k == 79 then (31, 54, (-16), (-16), (-20), (-20)) else (0, 0, 0, 0, 0, 0)))))))))

def lookup71_t3 (k : Nat) : Nat × Nat × Int × Int × Int × Int :=
(if k < 2 then (if k < 1 then (if k == 0 then (29, 49, 0, 0, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k == 1 then (29, 50, 0, 0, 0, 0) else (0, 0, 0, 0, 0, 0))) else (if k < 3 then (if k == 2 then (29, 51, 0, 0, 0, 0) else (0, 0, 0, 0, 0, 0)) else (if k < 4 then (if k == 3 then (30, 52, 0, 0, (-10), (-10)) else (0, 0, 0, 0, 0, 0)) else (if k == 4 then (30, 53, 0, 0, (-10), (-10)) else (0, 0, 0, 0, 0, 0)))))

theorem ok_w71_nonneg : allRange 49 (fun i => w71Nonneg (w71 i)) = true := by decide
theorem ok_mins71_0 : allRange 8 (fun j => check71MinItem (0 + j)) = true := by decide
theorem ok_mins71_1 : allRange 8 (fun j => check71MinItem (8 + j)) = true := by decide
theorem ok_mins71_2 : allRange 8 (fun j => check71MinItem (16 + j)) = true := by decide
theorem ok_mins71_3 : allRange 8 (fun j => check71MinItem (24 + j)) = true := by decide
theorem ok_mins71_4 : allRange 8 (fun j => check71MinItem (32 + j)) = true := by decide
theorem ok_mins71_5 : allRange 8 (fun j => check71MinItem (40 + j)) = true := by decide
theorem ok_mins71_6 : allRange 8 (fun j => check71MinItem (48 + j)) = true := by decide
theorem ok_mins71_7 : allRange 8 (fun j => check71MinItem (56 + j)) = true := by decide
theorem ok_mins71_8 : allRange 8 (fun j => check71MinItem (64 + j)) = true := by decide
theorem ok_mins71_9 : allRange 6 (fun j => check71MinItem (72 + j)) = true := by decide
theorem ok_mins71_all : ∀ i < 78, check71MinItem i = true := by
  intro i hi
  by_cases h0 : i < 8
  · have := allRange_spec 8 _ ok_mins71_0 (i - 0) (by omega)
    have heq : 0 + (i - 0) = i := by omega
    rw [heq] at this; exact this
  by_cases h1 : i < 16
  · have := allRange_spec 8 _ ok_mins71_1 (i - 8) (by omega)
    have heq : 8 + (i - 8) = i := by omega
    rw [heq] at this; exact this
  by_cases h2 : i < 24
  · have := allRange_spec 8 _ ok_mins71_2 (i - 16) (by omega)
    have heq : 16 + (i - 16) = i := by omega
    rw [heq] at this; exact this
  by_cases h3 : i < 32
  · have := allRange_spec 8 _ ok_mins71_3 (i - 24) (by omega)
    have heq : 24 + (i - 24) = i := by omega
    rw [heq] at this; exact this
  by_cases h4 : i < 40
  · have := allRange_spec 8 _ ok_mins71_4 (i - 32) (by omega)
    have heq : 32 + (i - 32) = i := by omega
    rw [heq] at this; exact this
  by_cases h5 : i < 48
  · have := allRange_spec 8 _ ok_mins71_5 (i - 40) (by omega)
    have heq : 40 + (i - 40) = i := by omega
    rw [heq] at this; exact this
  by_cases h6 : i < 56
  · have := allRange_spec 8 _ ok_mins71_6 (i - 48) (by omega)
    have heq : 48 + (i - 48) = i := by omega
    rw [heq] at this; exact this
  by_cases h7 : i < 64
  · have := allRange_spec 8 _ ok_mins71_7 (i - 56) (by omega)
    have heq : 56 + (i - 56) = i := by omega
    rw [heq] at this; exact this
  by_cases h8 : i < 72
  · have := allRange_spec 8 _ ok_mins71_8 (i - 64) (by omega)
    have heq : 64 + (i - 64) = i := by omega
    rw [heq] at this; exact this
  have := allRange_spec 6 _ ok_mins71_9 (i - 72) (by omega)
  have heq : 72 + (i - 72) = i := by omega
  rw [heq] at this; exact this

def isTier1Base (big mF m4 m5 m6 : Nat) : Bool :=
  (big == 0 && mF == 8 && m4 == 1 && m5 == 2 && m6 == 2) ||
  (big == 1 && mF == 8 && m4 == 1 && m5 == 2 && m6 == 2) ||
  (big == 1 && mF == 9 && m4 == 0 && m5 == 2 && m6 == 2) ||
  (big == 1 && mF == 9 && m4 == 1 && m5 == 1 && m6 == 2) ||
  (big == 1 && mF == 9 && m4 == 1 && m5 == 2 && m6 == 1) ||
  (big == 1 && mF == 9 && m4 == 1 && m5 == 2 && m6 == 2) ||
  (big == 1 && mF == 9 && m4 == 2 && m5 == 1 && m6 == 2) ||
  (big == 1 && mF == 9 && m4 == 2 && m5 == 2 && m6 == 1)

def isTier2Case (big mF m4 m5 m6 sa4 sa5 sa6 : Nat) : Bool :=
  big == 1 && mF == 9 && m4 == 1 &&
  ((m5 == 1 && m6 == 2 && sa4 == 1 && sa5 == 4 && sa6 == 0) ||
   (m5 == 2 && m6 == 1 && sa4 == 1 && sa5 == 0 && sa6 == 4) ||
   (m5 == 2 && m6 == 2 && sa4 == 1 && sa5 == 0 && sa6 == 0) ||
   (m5 == 2 && m6 == 2 && sa4 == 3 && sa5 == 0 && sa6 == 0))

def check71_t0 (big dm : Nat) (a7 : Bool) (mF m4 m5 m6 : Nat) : Bool :=
  let K := mF + m4 + m5 + m6
  if !(13 ≤ K && K ≤ 15) then true
  else if big == 0 && !(mF ≤ 8 && m4 ≤ 2 && m5 ≤ 2 && m6 ≤ 2) then true
  else if big == 1 && !(m4 ≤ 2 && m5 ≤ 2 && m6 ≤ 2) then true
  else if big == 2 && !(mF ≤ 8 && m4 >= 3 && m5 ≤ 2 && m6 ≤ 2) then true
  else if big == 3 && !(mF ≤ 8 && m4 ≤ 2 && m5 >= 3 && m6 ≤ 2) then true
  else if big == 4 && !(mF ≤ 8 && m4 ≤ 2 && m5 ≤ 2 && m6 >= 3) then true
  else if a7 && dm == 0 && isTier1Base big mF m4 m5 m6 then true
  else
    let k := (((((big * 3 + dm) * 2 + (if a7 then 1 else 0)) * 10 + mF) * 4 + m4) * 5 + m5) * 5 + m6
    let (wi, ui, m0, m1, m2, m3) := lookup71_t0 k
    let w := w71 wi
    decide (wi < 49 && ui < 78 && ug71 ui == (wi, a7, dm, 5, m0, m1, m2, m3) &&
            w.e4 == 0 && w.e5 == 0 && w.e6 == 0 && w.e7 == 0 && w.e8 == 0 && w.e9 == 0 &&
            rhs71 w big dm mF m4 m5 m6 0 0 0 0 0 5 < 6 * m0 + m1 + 2 * m2 + 2 * m3)

theorem ok_cases71_t0 :
    allRange 5 (fun big => allRange 3 (fun dm => allRange 2 (fun a7i =>
      allRange 10 (fun mF => allRange 4 (fun m4 => allRange 4 (fun m5' => allRange 4 (fun m6' =>
        check71_t0 big dm (a7i == 1) mF m4 (m5' + 1) (m6' + 1)))))))) = true := by decide

def check71_t1 (big mF m4 m5 m6 sa4 sa5 sa6 : Nat) : Bool :=
  if !isTier1Base big mF m4 m5 m6 then true
  else if isTier2Case big mF m4 m5 m6 sa4 sa5 sa6 then true
  else
    let k := ((((((big * 10 + mF) * 4 + m4) * 5 + m5) * 5 + m6) * 4 + (sa4 / 2)) * 4 + (sa5 / 2)) * 4 + (sa6 / 2)
    let (wi, ui, m0, m1, m2, m3) := lookup71_t1 k
    let w := w71 wi
    decide (wi < 49 && ui < 78 && ug71 ui == (wi, true, 0, 5, m0, m1, m2, m3) &&
            w.e7 == 0 && w.e8 == 0 && w.e9 == 0 &&
            rhs71 w big 0 mF m4 m5 m6 sa4 sa5 sa6 0 0 5 < 6 * m0 + m1 + 2 * m2 + 2 * m3)

theorem ok_cases71_t1 :
    allRange 2 (fun big => allRange 2 (fun mF' => allRange 3 (fun m4 =>
      allRange 2 (fun m5' => allRange 2 (fun m6' =>
        allRange 4 (fun i4 => allRange 4 (fun i5 => allRange 4 (fun i6 =>
          check71_t1 big (mF' + 8) m4 (m5' + 1) (m6' + 1) (2 * i4 + 1) (2 * i5) (2 * i6))))))))) = true := by decide

def check71_t2 (p spF i5 : Nat) : Bool :=
  let (m5, m6, sa4, sa5, sa6) :=
    if p == 0 then (1, 2, 1, 4, 0)
    else if p == 1 then (2, 1, 1, 0, 4)
    else if p == 2 then (2, 2, 1, 0, 0)
    else (2, 2, 3, 0, 0)
  if p == 2 && spF == 10 && i5 == 1 then true
  else
    let k := (p * 10 + (spF / 2)) * 2 + i5
    let (wi, ui, m0, m1, m2, m3) := lookup71_t2 k
    let w := w71 wi
    decide (wi < 49 && ui < 78 && ug71 ui == (wi, true, 0, 5, m0, m1, m2, m3) &&
            w.e9 == 0 &&
            rhs71 w 1 0 9 1 m5 m6 sa4 sa5 sa6 spF i5 5 < 6 * m0 + m1 + 2 * m2 + 2 * m3)

theorem ok_cases71_t2 :
    allRange 4 (fun p => allRange 10 (fun hs => allRange 2 (fun i5 =>
      check71_t2 p (2 * hs) i5))) = true := by decide

def check71_t3 (nC : Nat) : Bool :=
  let (wi, ui, m0, m1, m2, m3) := lookup71_t3 nC
  let w := w71 wi
  decide (wi < 49 && ui < 78 && ug71 ui == (wi, true, 0, nC, m0, m1, m2, m3) &&
          rhs71 w 1 0 9 1 2 2 1 0 0 10 1 nC < 6 * m0 + m1 + 2 * m2 + 2 * m3)

theorem ok_cases71_t3 : allRange 5 check71_t3 = true := by decide

end E19Farkas71

open Finset
open scoped Classical

namespace E19H4R1H3

abbrev Pt := Fin 12
abbrev Blk := Finset Pt
abbrev Spc := Finset Blk

/-! ## Section 1: Basic `Fin 7` Absorption Definitions and Helpers -/

private def td (K : Spc) (v : Pt) : ℕ := (K.filter fun a => v ∈ a).card
private def pd (L2 : Spc) (v : Pt) : ℕ := (L2.filter fun e => v ∈ e).card
private def ac (L2 : Spc) (f : ↑L2 → Option (Fin 7)) (v : Pt) : ℕ :=
  (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome).card
private def absCount (L2 : Spc) (f : ↑L2 → Option (Fin 7)) : ℕ :=
  (univ.filter fun e : ↑L2 => (f e).isSome).card

private def ValidC3 (K : Spc) (c3 : ↑K → Fin 7) : Prop :=
  ∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B

private def ValidF (K L2 : Spc) (c3 : ↑K → Fin 7) (f : ↑L2 → Option (Fin 7)) : Prop :=
  (∀ e1 e2 : ↑L2, e1 ≠ e2 → ∀ c : Fin 7, f e1 = some c → f e2 = some c → Disjoint e1.1 e2.1) ∧
  (∀ A : ↑K, ∀ e : ↑L2, f e = some (c3 A) → Disjoint A.1 e.1)

private def tCols (K : Spc) (c3 : ↑K → Fin 7) (v : Pt) : Finset (Fin 7) :=
  (univ.filter fun A : ↑K => v ∈ A.1).image c3

private def pCols (L2 : Spc) (f : ↑L2 → Option (Fin 7)) (v : Pt) : Finset (Fin 7) :=
  univ.filter fun c : Fin 7 => ∃ e : ↑L2, v ∈ e.1 ∧ f e = some c

private def usedCols (K L2 : Spc) (c3 : ↑K → Fin 7) (f : ↑L2 → Option (Fin 7)) (v : Pt) : Finset (Fin 7) :=
  tCols K c3 v ∪ pCols L2 f v

private lemma mem_tCols_iff {K : Spc} {c3 : ↑K → Fin 7} {v : Pt} {c : Fin 7} :
    c ∈ tCols K c3 v ↔ ∃ A : ↑K, v ∈ A.1 ∧ c3 A = c := by
  simp [tCols]

private lemma mem_pCols_iff {L2 : Spc} {f : ↑L2 → Option (Fin 7)} {v : Pt} {c : Fin 7} :
    c ∈ pCols L2 f v ↔ ∃ e : ↑L2, v ∈ e.1 ∧ f e = some c := by
  simp [pCols]

private lemma mem_usedCols_iff {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)} {v : Pt} {c : Fin 7} :
    c ∈ usedCols K L2 c3 f v ↔
      (∃ A : ↑K, v ∈ A.1 ∧ c3 A = c) ∨ (∃ e : ↑L2, v ∈ e.1 ∧ f e = some c) := by
  simp [usedCols, mem_tCols_iff, mem_pCols_iff]

private lemma card_tCols {K : Spc} {c3 : ↑K → Fin 7} (hc3 : ValidC3 K c3) (v : Pt) :
    (tCols K c3 v).card = td K v := by
  unfold tCols td
  rw [card_image_of_injOn]
  · refine card_bij (fun (A : ↑K) _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩)
  · intro A hA B hB hAB
    by_contra hne
    exact hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ hAB

private lemma card_pCols {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (v : Pt) : (pCols L2 f v).card = ac L2 f v := by
  unfold pCols ac
  refine (card_bij (fun (e : ↑L2) (he : e ∈ univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome) =>
    (f e).get (mem_filter.mp he).2.2) ?_ ?_ ?_).symm
  · intro e he
    obtain ⟨_, hv, hsome⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, e, hv, (Option.some_get hsome).symm⟩
  · intro e1 h1 e2 h2 heq
    obtain ⟨_, hv1, hs1⟩ := mem_filter.mp h1; obtain ⟨_, hv2, hs2⟩ := mem_filter.mp h2
    by_contra hne
    exact disjoint_left.mp (hf.1 e1 e2 hne _ (Option.some_get hs1).symm (heq ▸ (Option.some_get hs2).symm)) hv1 hv2
  · intro c hc
    obtain ⟨_, e, hv, hfe⟩ := mem_filter.mp hc
    exact ⟨e, mem_filter.mpr ⟨mem_univ _, hv, by simp [hfe]⟩, by simp [hfe]⟩

private lemma disjoint_tCols_pCols {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (v : Pt) : Disjoint (tCols K c3 v) (pCols L2 f v) := by
  rw [disjoint_left]; intro c ht hp
  obtain ⟨A, hvA, hAc⟩ := mem_tCols_iff.mp ht
  obtain ⟨e, hve, hfe⟩ := mem_pCols_iff.mp hp
  exact disjoint_left.mp (hf.2 A e (hAc.symm ▸ hfe)) hvA hve

private lemma card_usedCols {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hc3 : ValidC3 K c3) (hf : ValidF K L2 c3 f) (v : Pt) :
    (usedCols K L2 c3 f v).card = td K v + ac L2 f v := by
  rw [usedCols, card_union_of_disjoint (disjoint_tCols_pCols hf v), card_tCols hc3 v, card_pCols hf v]

private lemma validF_setSome {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (e₀ : ↑L2) (c : Fin 7)
    (hfree : ∀ x ∈ e₀.1, c ∉ usedCols K L2 c3 f x) :
    ValidF K L2 c3 (Function.update f e₀ (some c)) := by
  refine ⟨?_, ?_⟩
  · intro e1 e2 hne d h1 h2
    by_cases he1 : e1 = e₀
    · subst he1
      rw [Function.update_self] at h1; rw [Function.update_of_ne hne.symm] at h2
      have hdc : c = d := Option.some.inj h1; subst hdc
      rw [disjoint_left]; intro x hx1 hx2
      exact hfree x hx1 (mem_usedCols_iff.mpr (Or.inr ⟨e2, hx2, h2⟩))
    · by_cases he2 : e2 = e₀
      · subst he2
        rw [Function.update_of_ne he1] at h1; rw [Function.update_self] at h2
        have hdc : c = d := Option.some.inj h2; subst hdc
        rw [disjoint_left]; intro x hx1 hx2
        exact hfree x hx2 (mem_usedCols_iff.mpr (Or.inr ⟨e1, hx1, h1⟩))
      · rw [Function.update_of_ne he1] at h1; rw [Function.update_of_ne he2] at h2
        exact hf.1 e1 e2 hne d h1 h2
  · intro A e hfe
    by_cases he : e = e₀
    · subst he; rw [Function.update_self] at hfe
      have hce : c = c3 A := Option.some.inj hfe
      rw [disjoint_left]; intro x hxA hxe
      exact hfree x hxe (mem_usedCols_iff.mpr (Or.inl ⟨A, hxA, hce.symm⟩))
    · rw [Function.update_of_ne he] at hfe; exact hf.2 A e hfe

private lemma validF_setNone {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (e₀ : ↑L2) : ValidF K L2 c3 (Function.update f e₀ none) := by
  refine ⟨?_, ?_⟩
  · intro e1 e2 hne d h1 h2
    by_cases he1 : e1 = e₀
    · subst he1; simp at h1
    · by_cases he2 : e2 = e₀
      · subst he2; simp at h2
      · rw [Function.update_of_ne he1] at h1; rw [Function.update_of_ne he2] at h2
        exact hf.1 e1 e2 hne d h1 h2
  · intro A e hfe
    by_cases he : e = e₀
    · subst he; simp at hfe
    · rw [Function.update_of_ne he] at hfe; exact hf.2 A e hfe

private lemma usedCols_setNone_subset {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (e₀ : ↑L2) (v : Pt) :
    usedCols K L2 c3 (Function.update f e₀ none) v ⊆ usedCols K L2 c3 f v := by
  intro c hc
  rcases mem_usedCols_iff.mp hc with h | ⟨e, hv, hfe⟩
  · exact mem_usedCols_iff.mpr (Or.inl h)
  · by_cases he : e = e₀
    · subst he; simp at hfe
    · rw [Function.update_of_ne he] at hfe; exact mem_usedCols_iff.mpr (Or.inr ⟨e, hv, hfe⟩)

private lemma not_mem_usedCols_setNone_self {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (e₀ : ↑L2) (c : Fin 7) (hfe₀ : f e₀ = some c) (v : Pt) (hv : v ∈ e₀.1) :
    c ∉ usedCols K L2 c3 (Function.update f e₀ none) v := by
  intro hc
  rcases mem_usedCols_iff.mp hc with ⟨A, hvA, hAc⟩ | ⟨e, hve, hfe⟩
  · exact disjoint_left.mp (hf.2 A e₀ (hAc.symm ▸ hfe₀)) hvA hv
  · by_cases he : e = e₀
    · subst he; simp at hfe
    · rw [Function.update_of_ne he] at hfe
      exact disjoint_left.mp (hf.1 e e₀ he c hfe hfe₀) hve hv

private lemma ac_setSome {L2 : Spc} (f : ↑L2 → Option (Fin 7)) (e₀ : ↑L2) (c : Fin 7)
    (hnone : f e₀ = none) (v : Pt) :
    ac L2 (Function.update f e₀ (some c)) v = ac L2 f v + if v ∈ e₀.1 then 1 else 0 := by
  unfold ac
  by_cases hv : v ∈ e₀.1
  · rw [if_pos hv]
    have hset : (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (Function.update f e₀ (some c) e).isSome) =
        insert e₀ (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome) := by
      ext e; simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases he : e = e₀
      · subst he; simp [hv, hnone]
      · simp [he]
    rw [hset, card_insert_of_notMem (by simp [hnone])]
  · rw [if_neg hv, add_zero]
    congr 1; ext e; simp only [mem_filter, mem_univ, true_and]
    by_cases he : e = e₀
    · subst he; simp [hv]
    · simp [Function.update_of_ne he]

private lemma ac_setNone {L2 : Spc} (f : ↑L2 → Option (Fin 7)) (e₀ : ↑L2)
    (hsome : (f e₀).isSome) (v : Pt) :
    ac L2 (Function.update f e₀ none) v = ac L2 f v - if v ∈ e₀.1 then 1 else 0 := by
  unfold ac
  by_cases hv : v ∈ e₀.1
  · rw [if_pos hv]
    have hset : (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (Function.update f e₀ none e).isSome) =
        (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome).erase e₀ := by
      ext e; simp only [mem_filter, mem_univ, true_and, mem_erase]
      by_cases he : e = e₀
      · subst he; simp
      · simp [he]
    rw [hset, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hv, hsome⟩)]
  · rw [if_neg hv, Nat.sub_zero]
    congr 1; ext e; simp only [mem_filter, mem_univ, true_and]
    by_cases he : e = e₀
    · subst he; simp [hv]
    · simp [Function.update_of_ne he]

private lemma absCount_setSome {L2 : Spc} (f : ↑L2 → Option (Fin 7)) (e₀ : ↑L2) (c : Fin 7)
    (hnone : f e₀ = none) : absCount L2 (Function.update f e₀ (some c)) = absCount L2 f + 1 := by
  unfold absCount
  have hset : (univ.filter fun e : ↑L2 => (Function.update f e₀ (some c) e).isSome) =
      insert e₀ (univ.filter fun e : ↑L2 => (f e).isSome) := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases he : e = e₀
    · subst he; simp [hnone]
    · simp [he]
  rw [hset, card_insert_of_notMem (by simp [hnone])]

private lemma absCount_setNone {L2 : Spc} (f : ↑L2 → Option (Fin 7)) (e₀ : ↑L2)
    (hsome : (f e₀).isSome) : absCount L2 (Function.update f e₀ none) = absCount L2 f - 1 := by
  unfold absCount
  have hset : (univ.filter fun e : ↑L2 => (Function.update f e₀ none e).isSome) =
      (univ.filter fun e : ↑L2 => (f e).isSome).erase e₀ := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases he : e = e₀
    · subst he; simp
    · simp [he]
  have hm : e₀ ∈ univ.filter (fun e : ↑L2 => (f e).isSome) := mem_filter.mpr ⟨mem_univ _, hsome⟩
  rw [hset, card_erase_of_mem hm]

private lemma pair_other {e : Blk} (h2 : e.card = 2) {x : Pt} (hx : x ∈ e) :
    ∃ y : Pt, y ≠ x ∧ e = {x, y} := by
  have h1 : (e.erase x).card = 1 := by rw [card_erase_of_mem hx, h2]
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  have hymem : y ∈ e.erase x := by rw [hy]; exact mem_singleton_self y
  obtain ⟨hyx, hye⟩ := mem_erase.mp hymem
  refine ⟨y, hyx, ?_⟩
  ext z; simp only [mem_insert, mem_singleton]
  constructor
  · intro hz
    by_cases hzx : z = x
    · exact Or.inl hzx
    · have : z ∈ e.erase x := mem_erase.mpr ⟨hzx, hz⟩
      rw [hy] at this; exact Or.inr (mem_singleton.mp this)
  · rintro (rfl | rfl); exact hx; exact hye

/-! ## Section 2: `HasW9Split` is Always 6-Colorable -/


private lemma pair_bound_subset_loc {K K' : Spc} (hK' : K' ⊆ K)
    (h3 : ∀ a ∈ K, a.card = 3) (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (S : Finset Pt) :
    2 * (∑ v ∈ S, (K'.filter fun T => v ∈ T).card) ≤ S.card.choose 2 + 3 * K'.card := by
  have hswap : ∑ v ∈ S, (K'.filter fun T => v ∈ T).card = ∑ T ∈ K', (T ∩ S).card := by
    calc ∑ v ∈ S, (K'.filter fun T => v ∈ T).card
        = ∑ v ∈ S, ∑ T ∈ K', if v ∈ T then 1 else 0 := sum_congr rfl fun _ _ => by rw [← card_filter]
      _ = ∑ T ∈ K', ∑ v ∈ S, if v ∈ T then 1 else 0 := sum_comm
      _ = ∑ T ∈ K', (T ∩ S).card := sum_congr rfl fun T _ => by
          rw [← card_filter]; congr 1; ext v; simp [mem_filter, mem_inter, and_comm]
  have hperT : ∀ T ∈ K', 2 * (T ∩ S).card ≤ ((T ∩ S).powersetCard 2).card + 3 := fun T hT => by
    rw [card_powersetCard]
    have hle3 : (T ∩ S).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [h3 T (hK' hT)])
    set a := (T ∩ S).card
    interval_cases a <;> decide
  have hdisj : Set.PairwiseDisjoint (K' : Set Blk) (fun T => (T ∩ S).powersetCard 2) := by
    intro T1 hT1 T2 hT2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨hp1s, hp1c⟩ := mem_powersetCard.mp hp1
    obtain ⟨hp2s, _⟩ := mem_powersetCard.mp hp2
    have hsub : p ⊆ T1 ∩ T2 := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp (hp1s hx)).1, (mem_inter.mp (hp2s hx)).1⟩
    have hle1 := hlin T1 (hK' hT1) T2 (hK' hT2) hne
    have hge2 : 2 ≤ (T1 ∩ T2).card := hp1c ▸ card_le_card hsub
    omega
  have hbi_sub : K'.biUnion (fun T => (T ∩ S).powersetCard 2) ⊆ S.powersetCard 2 := by
    intro p hp; obtain ⟨T, _, hpT⟩ := mem_biUnion.mp hp
    obtain ⟨hps, hpc⟩ := mem_powersetCard.mp hpT
    exact mem_powersetCard.mpr ⟨hps.trans inter_subset_right, hpc⟩
  have hsum_pairs : ∑ T ∈ K', ((T ∩ S).powersetCard 2).card ≤ S.card.choose 2 := by
    rw [← card_biUnion hdisj, ← card_powersetCard]
    exact card_le_card hbi_sub
  rw [hswap, mul_sum]
  calc ∑ T ∈ K', 2 * (T ∩ S).card
      ≤ ∑ T ∈ K', (((T ∩ S).powersetCard 2).card + 3) := sum_le_sum hperT
    _ = (∑ T ∈ K', ((T ∩ S).powersetCard 2).card) + 3 * K'.card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    _ ≤ S.card.choose 2 + 3 * K'.card := by omega


/- ### Farkas Bridge 3: Case `(7, 1)` (100% sound, 4-tier dispatch) -/
private lemma farkas71_contra
    (N X0 R5 R6 : Finset Pt)
    (hN_card : N.card = 6) (hX0_card : X0.card = 1) (hR5_card : R5.card = 2) (hR6_card : R6.card = 2)
    (hdNX : Disjoint N X0) (hdN5 : Disjoint N R5) (hdN6 : Disjoint N R6)
    (hdX5 : Disjoint X0 R5) (hdX6 : Disjoint X0 R6) (hd56 : Disjoint R5 R6)
    (tdF pF t4 a4 t5 a5 t6 a6 crit : Pt → ℕ)
    (big dm : ℕ) (a7 : Bool) (mF m4 m5 m6 : ℕ)
    (hbig : big < 5) (hdm : dm < 3)
    (hmF : mF < 10) (hm4 : m4 < 4) (hm5_lo : 1 ≤ m5) (hm5_hi : m5 ≤ 4) (hm6_lo : 1 ≤ m6) (hm6_hi : m6 ≤ 4)
    (hK13 : 13 ≤ mF + m4 + m5 + m6) (hK15 : mF + m4 + m5 + m6 ≤ 15)
    (hbig_cond :
      (big = 0 → mF ≤ 8 ∧ m4 ≤ 2 ∧ m5 ≤ 2 ∧ m6 ≤ 2) ∧
      (big = 1 → m4 ≤ 2 ∧ m5 ≤ 2 ∧ m6 ≤ 2) ∧
      (big = 2 → mF ≤ 8 ∧ 3 ≤ m4 ∧ m5 ≤ 2 ∧ m6 ≤ 2) ∧
      (big = 3 → mF ≤ 8 ∧ m4 ≤ 2 ∧ 3 ≤ m5 ∧ m6 ≤ 2) ∧
      (big = 4 → mF ≤ 8 ∧ m4 ≤ 2 ∧ m5 ≤ 2 ∧ 3 ≤ m6))
    (nC : ℕ) (hnC_le4 : a7 = true → nC ≤ 4) (heq_nC : ∑ v ∈ X0 ∪ (R5 ∪ R6), crit v = nC)
    (hpF_le_nC : ∀ v ∈ N, pF v ≤ nC)
    (sa4 sa5 sa6 spF i5 : ℕ)
    (hsa4_odd : a7 = true → sa4 = 1 ∨ sa4 = 3 ∨ sa4 = 5 ∨ sa4 = 7)
    (hsa5_even : a7 = true → sa5 = 0 ∨ sa5 = 2 ∨ sa5 = 4 ∨ sa5 = 6)
    (hsa6_even : a7 = true → sa6 = 0 ∨ sa6 = 2 ∨ sa6 = 4 ∨ sa6 = 6)
    (hspF_even : a7 = true → spF % 2 = 0 ∧ spF < 20)
    (heq_sa4 : ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), a4 v = sa4)
    (heq_sa5 : ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), a5 v = sa5)
    (heq_sa6 : ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), a6 v = sa6)
    (heq_spF : ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), pF v = spF)
    (heq_i5 : ∑ v ∈ N ∪ X0, (if tdF v + t4 v + t5 v + t6 v = 5 then (1 : ℕ) else 0) = i5)
    (hvalid : ∀ (gi : ℕ) (S : Finset Pt),
      (gi = 0 ∧ S = N) ∨ (gi = 1 ∧ S = X0) ∨ (gi = 2 ∧ S = R5) ∨ (gi = 3 ∧ S = R6) →
      ∀ v ∈ S,
        tdF v ≤ 4 ∧ pF v ≤ 4 ∧ (gi = 0 → tdF v + pF v = 4) ∧ (gi = 1 → a7 = true → tdF v + pF v = 4) ∧
        tdF v + pF v ≤ 4 ∧
        t4 v ≤ 1 ∧ a4 v ≤ 1 ∧ t4 v + a4 v ≤ 1 ∧ (gi = 1 → t4 v = 0 ∧ a4 v = 1) ∧
        (gi = 0 → a7 = false → t4 v + a4 v ≠ 0) ∧
        t5 v ≤ 1 ∧ a5 v ≤ 1 ∧ t5 v + a5 v ≤ 1 ∧ (gi = 2 → t5 v = 1 ∧ a5 v = 0) ∧
        t6 v ≤ 1 ∧ a6 v ≤ 1 ∧ t6 v + a6 v ≤ 1 ∧ (gi = 3 → t6 v = 1 ∧ a6 v = 0) ∧
        2 ≤ tdF v + t4 v + t5 v + t6 v ∧ tdF v + t4 v + t5 v + t6 v ≤ 5 ∧
        (tdF v + t4 v + t5 v + t6 v) + (pF v + a4 v + a5 v + a6 v) ≤ 7 ∧
        2 * (tdF v + t4 v + t5 v + t6 v) + (pF v + a4 v + a5 v + a6 v) ≤ 11 ∧
        (gi = 0 → 2 * (tdF v + t4 v + t5 v + t6 v) + 1 + (pF v + a4 v + a5 v + a6 v) ≤ 11) ∧
        crit v ≤ 1 ∧ (crit v = 1 → tdF v + t4 v + t5 v + t6 v = 2 ∧ pF v + a4 v + a5 v + a6 v ≤ 2) ∧
        (crit v = 1 → (gi = 2 ∨ gi = 3) → 2 ≤ pF v + a4 v + a5 v + a6 v → dm ≠ 2))
    (heq_tdF : ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), tdF v = 3 * mF)
    (heq_t4 : ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), t4 v = 3 * m4)
    (heq_t5 : ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), t5 v = 3 * m5 - 1)
    (heq_t6 : ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), t6 v = 3 * m6 - 1)
    (hub_is5 : (i5 : ℤ) ≤ if dm = 0 then 1 else if dm = 1 then 2 else 7)
    (hub_c2 : ∑ v ∈ R5 ∪ R6, (if crit v = 1 ∧ 2 ≤ pF v + a4 v + a5 v + a6 v then (1 : ℤ) else 0) ≤
      if dm = 0 then 4 else if dm = 1 then 1 else 0)
    (hub_t6R5 : ∑ v ∈ R5, (t6 v : ℤ) ≤ (m6 : ℤ) - 1)
    (hub_t5R6 : ∑ v ∈ R6, (t5 v : ℤ) ≤ (m5 : ℤ) - 1)
    (hub_t4R5 : ∑ v ∈ R5, (t4 v : ℤ) ≤ (m4 : ℤ))
    (hub_t4R6 : ∑ v ∈ R6, (t4 v : ℤ) ≤ (m4 : ℤ))
    (hub_a4 : (∑ v ∈ N, ((a4 v : ℤ) - 2 * if crit v = 1 then (a4 v : ℤ) else 0)) +
      (∑ v ∈ X0, (a4 v : ℤ)) +
      (∑ v ∈ R5 ∪ R6, ((a4 v : ℤ) - 2 * if crit v = 1 then (a4 v : ℤ) else 0)) ≤ 1)
    (hub_a5 : ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), ((a5 v : ℤ) - 2 * if crit v = 1 then (a5 v : ℤ) else 0) ≤ 0)
    (hub_a6 : ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), ((a6 v : ℤ) - 2 * if crit v = 1 then (a6 v : ℤ) else 0) ≤ 0)
    (hub_pm0 : (∑ v ∈ N, (pF v : ℤ)) +
      (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 0 then (pF v : ℤ) else -(pF v : ℤ)) ≤ 0)
    (hub_h1 : (∑ v ∈ N, if t4 v + a4 v = 0 then (pF v : ℤ) else 0) +
      (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 1 ∧ t4 v + a4 v = 1 then -(pF v : ℤ) else 0) ≤ 0)
    (hub_h2 : (∑ v ∈ N, if t5 v + a5 v = 0 then (pF v : ℤ) else 0) +
      (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 1 ∧ t5 v + a5 v = 1 then -(pF v : ℤ) else 0) ≤ 0)
    (hub_h3 : (∑ v ∈ N, if t4 v + a4 v = 0 ∧ t5 v + a5 v = 0 then (pF v : ℤ) else 0) +
      (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 1 ∧ t4 v + a4 v = 1 ∧ t5 v + a5 v = 1 then -(pF v : ℤ) else 0) ≤ 0)
    (hub_h4 : (∑ v ∈ N, if t6 v + a6 v = 0 then (pF v : ℤ) else 0) +
      (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 1 ∧ t6 v + a6 v = 1 then -(pF v : ℤ) else 0) ≤ 0)
    (hub_h5 : (∑ v ∈ N, if t4 v + a4 v = 0 ∧ t6 v + a6 v = 0 then (pF v : ℤ) else 0) +
      (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 1 ∧ t4 v + a4 v = 1 ∧ t6 v + a6 v = 1 then -(pF v : ℤ) else 0) ≤ 0)
    (hub_h6 : (∑ v ∈ N, if t5 v + a5 v = 0 ∧ t6 v + a6 v = 0 then (pF v : ℤ) else 0) +
      (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 1 ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 1 then -(pF v : ℤ) else 0) ≤ 0)
    (hub_h7 : (∑ v ∈ N, if t4 v + a4 v = 0 ∧ t5 v + a5 v = 0 ∧ t6 v + a6 v = 0 then (pF v : ℤ) else 0) +
      (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 1 ∧ t4 v + a4 v = 1 ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 1 then -(pF v : ℤ) else 0) ≤ 0)
    (hub_ntdF : ∑ v ∈ N, (2 * tdF v : ℤ) ≤ (15 + 3 * mF : ℤ))
    (hub_ntd : ∑ v ∈ N, (2 * (tdF v + t4 v + t5 v + t6 v) : ℤ) ≤ (9 + 3 * (mF + m4 + m5 + m6) : ℤ))
    (hub_n7tdF : ∑ v ∈ N ∪ X0, (2 * tdF v : ℤ) ≤ (21 + 3 * mF : ℤ))
    (hub_n7td : ∑ v ∈ N ∪ X0, (2 * (tdF v + t4 v + t5 v + t6 v) : ℤ) ≤ (15 + 3 * (mF + m4 + m5 + m6) : ℤ))
    (hub_s4 : ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), -(if t4 v + a4 v = 1 then (tdF v : ℤ) else 0) ≤ -(E19Farkas71.lb71 big 2 mF m4 : ℤ))
    (hub_s5 : (∑ v ∈ N ∪ X0, -((if t5 v + a5 v = 1 then (tdF v : ℤ) else 0) -
        if tdF v + t4 v + t5 v + t6 v = 5 ∧ t5 v = 1 ∧ 3 ≤ tdF v then ((tdF v - 2 : ℕ) : ℤ) else 0)) +
      (∑ v ∈ R5 ∪ R6, -(if t5 v + a5 v = 1 then (tdF v : ℤ) else 0)) ≤ -(E19Farkas71.lb71 big 3 mF m5 : ℤ))
    (hub_s6 : (∑ v ∈ N ∪ X0, -((if t6 v + a6 v = 1 then (tdF v : ℤ) else 0) -
        if tdF v + t4 v + t5 v + t6 v = 5 ∧ t6 v = 1 ∧ 3 ≤ tdF v then ((tdF v - 2 : ℕ) : ℤ) else 0)) +
      (∑ v ∈ R5 ∪ R6, -(if t6 v + a6 v = 1 then (tdF v : ℤ) else 0)) ≤ -(E19Farkas71.lb71 big 4 mF m6 : ℤ)) :
    False := by
  -- Extract (wi, ui, nC_use, m0, m1, m2, m3) from tier 0 / 1 / 2 / 3 certificate!
  have hcert : ∃ (wi ui nC_use : ℕ) (m0 m1 m2 m3 : ℤ),
      wi < 49 ∧ ui < 78 ∧
      E19Farkas71.ug71 ui = (wi, a7, dm, nC_use, m0, m1, m2, m3) ∧
      (∀ v ∈ N, pF v ≤ nC_use) ∧
      ((E19Farkas71.w71 wi).e4 = 0 → True) ∧
      (E19Farkas71.w71 wi).e4 * (sa4 : ℤ) + (E19Farkas71.w71 wi).e5 * (sa5 : ℤ) +
      (E19Farkas71.w71 wi).e6 * (sa6 : ℤ) + (E19Farkas71.w71 wi).e7 * (spF : ℤ) +
      (E19Farkas71.w71 wi).e8 * (i5 : ℤ) + (E19Farkas71.w71 wi).e9 * (nC : ℤ) +
      ((E19Farkas71.rhs71 (E19Farkas71.w71 wi) big dm mF m4 m5 m6 sa4 sa5 sa6 spF i5 nC) -
       ((E19Farkas71.w71 wi).e4 * (sa4 : ℤ) + (E19Farkas71.w71 wi).e5 * (sa5 : ℤ) +
        (E19Farkas71.w71 wi).e6 * (sa6 : ℤ) + (E19Farkas71.w71 wi).e7 * (spF : ℤ) +
        (E19Farkas71.w71 wi).e8 * (i5 : ℤ) + (E19Farkas71.w71 wi).e9 * (nC : ℤ))) <
      6 * m0 + m1 + 2 * m2 + 2 * m3 := by
    by_cases ht1 : a7 = true ∧ dm = 0 ∧ E19Farkas71.isTier1Base big mF m4 m5 m6 = true
    · obtain ⟨ha7, hdm0, hbase⟩ := ht1
      have hnC_le4 := hnC_le4 ha7
      have hsa4_odd := hsa4_odd ha7
      have hsa5_even := hsa5_even ha7
      have hsa6_even := hsa6_even ha7
      have hspF_even := hspF_even ha7
      by_cases ht2 : E19Farkas71.isTier2Case big mF m4 m5 m6 sa4 sa5 sa6 = true
      · -- Tier 2 or Tier 3!
        have ht2' := ht2
        unfold E19Farkas71.isTier2Case at ht2'
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] at ht2'
        obtain ⟨hbig1, hmF9, hm41, h4cases⟩ := ht2'
        subst hdm0 hbig1 hmF9 hm41; rw [ha7]
        have hi5_lt2 : i5 < 2 := by omega
        -- Check whether we are in Tier 3 (m5=2, m6=2, sa4=1, sa5=0, sa6=0, spF=10, i5=1)
        by_cases ht3 : m5 = 2 ∧ m6 = 2 ∧ sa4 = 1 ∧ sa5 = 0 ∧ sa6 = 0 ∧ spF = 10 ∧ i5 = 1
        · obtain ⟨hm52, hm62, hsa41, hsa50, hsa60, hspF10, hi51⟩ := ht3
          subst hm52 hm62 hsa41 hsa50 hsa60 hspF10 hi51
          have h := E19Farkas71.allRange_spec 5 _ E19Farkas71.ok_cases71_t3 nC (by omega)
          unfold E19Farkas71.check71_t3 at h; dsimp only at h
          rcases hlu : E19Farkas71.lookup71_t3 nC with ⟨wi, ui, m0, m1, m2, m3⟩
          rw [hlu] at h
          simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
          refine ⟨wi, ui, nC, m0, m1, m2, m3, h.1.1.1, h.1.1.2, h.1.2, hpF_le_nC, fun _ => trivial, ?_⟩
          have := h.2; omega
        · -- Tier 2! Map h4cases to p ∈ {0, 1, 2, 3}
          have hex_p : ∃ p < 4,
              (if p == 0 then (1, 2, 1, 4, 0) else if p == 1 then (2, 1, 1, 0, 4) else if p == 2 then (2, 2, 1, 0, 0) else (2, 2, 3, 0, 0)) =
              (m5, m6, sa4, sa5, sa6) ∧ ¬(p = 2 ∧ spF = 10 ∧ i5 = 1) := by
            rcases h4cases with (((⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl, rfl, rfl⟩)
            · exact ⟨0, by decide, rfl, by omega⟩
            · exact ⟨1, by decide, rfl, by omega⟩
            · exact ⟨2, by decide, rfl, fun ⟨_, h1, h2⟩ => ht3 ⟨rfl, rfl, rfl, rfl, rfl, h1, h2⟩⟩
            · exact ⟨3, by decide, rfl, by omega⟩
          obtain ⟨p, hp4, hpeq, hnot3⟩ := hex_p
          have h := E19Farkas71.allRange_spec 4 _ E19Farkas71.ok_cases71_t2 p hp4
          have h := E19Farkas71.allRange_spec 10 _ h (spF / 2) (by omega)
          have h := E19Farkas71.allRange_spec 2 _ h i5 hi5_lt2
          have hspF_eq : 2 * (spF / 2) = spF := by omega
          rw [hspF_eq] at h
          unfold E19Farkas71.check71_t2 at h; dsimp only at h
          rw [hpeq] at h
          rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; intro ⟨⟨h1, h2⟩, h3⟩; exact hnot3 ⟨h1, h2, h3⟩)] at h
          rcases hlu : E19Farkas71.lookup71_t2 ((p * 10 + spF / 2) * 2 + i5) with ⟨wi, ui, m0, m1, m2, m3⟩
          rw [hlu] at h
          simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
          refine ⟨wi, ui, 5, m0, m1, m2, m3, h.1.1.1.1, h.1.1.1.2, h.1.1.2,
            fun v hv => by have := (hvalid 0 N (Or.inl ⟨rfl, rfl⟩) v hv).2.1; omega,
            fun _ => trivial, ?_⟩
          have he9 : (E19Farkas71.w71 wi).e9 = 0 := h.1.2
          have hlt := h.2
          have hr_eq : E19Farkas71.rhs71 (E19Farkas71.w71 wi) 1 0 9 1 m5 m6 sa4 sa5 sa6 spF i5 nC =
              E19Farkas71.rhs71 (E19Farkas71.w71 wi) 1 0 9 1 m5 m6 sa4 sa5 sa6 spF i5 5 := by
            unfold E19Farkas71.rhs71; simp only [he9, zero_mul]
          rw [hr_eq]; omega
      · -- Tier 1!
        subst hdm0; rw [ha7]
        have hbase' := hbase
        unfold E19Farkas71.isTier1Base at hbase'
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hbase'
        have hbounds : big < 2 ∧ 8 ≤ mF ∧ mF ≤ 9 ∧ m4 < 3 ∧ 1 ≤ m5 ∧ m5 ≤ 2 ∧ 1 ≤ m6 ∧ m6 ≤ 2 := by
          rcases hbase' with (((((((⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl,rfl,rfl⟩) <;> omega
        have h := E19Farkas71.allRange_spec 2 _ E19Farkas71.ok_cases71_t1 big hbounds.1
        have h := E19Farkas71.allRange_spec 2 _ h (mF - 8) (by omega)
        have h := E19Farkas71.allRange_spec 3 _ h m4 hbounds.2.2.2.1
        have h := E19Farkas71.allRange_spec 2 _ h (m5 - 1) (by omega)
        have h := E19Farkas71.allRange_spec 2 _ h (m6 - 1) (by omega)
        have h := E19Farkas71.allRange_spec 4 _ h (sa4 / 2) (by rcases hsa4_odd with rfl|rfl|rfl|rfl <;> omega)
        have h := E19Farkas71.allRange_spec 4 _ h (sa5 / 2) (by rcases hsa5_even with rfl|rfl|rfl|rfl <;> omega)
        have h := E19Farkas71.allRange_spec 4 _ h (sa6 / 2) (by rcases hsa6_even with rfl|rfl|rfl|rfl <;> omega)
        have eq1 : mF - 8 + 8 = mF := by omega
        have eq2 : m5 - 1 + 1 = m5 := by omega
        have eq3 : m6 - 1 + 1 = m6 := by omega
        have eq4 : 2 * (sa4 / 2) + 1 = sa4 := by rcases hsa4_odd with rfl|rfl|rfl|rfl <;> rfl
        have eq5 : 2 * (sa5 / 2) = sa5 := by rcases hsa5_even with rfl|rfl|rfl|rfl <;> rfl
        have eq6 : 2 * (sa6 / 2) = sa6 := by rcases hsa6_even with rfl|rfl|rfl|rfl <;> rfl
        rw [eq1, eq2, eq3, eq4, eq5, eq6] at h
        unfold E19Farkas71.check71_t1 at h; dsimp only at h
        rw [if_neg (by simp [hbase]), if_neg ht2] at h
        rcases hlu : E19Farkas71.lookup71_t1 (((((((big * 10 + mF) * 4 + m4) * 5 + m5) * 5 + m6) * 4 + sa4 / 2) * 4 + sa5 / 2) * 4 + sa6 / 2) with ⟨wi, ui, m0, m1, m2, m3⟩
        rw [hlu] at h
        simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨wi, ui, 5, m0, m1, m2, m3, h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2,
          fun v hv => by have := (hvalid 0 N (Or.inl ⟨rfl, rfl⟩) v hv).2.1; omega,
          fun _ => trivial, ?_⟩
        have he7 := h.1.1.1.2; have he8 := h.1.1.2; have he9 := h.1.2; have hlt := h.2
        have hr_eq : E19Farkas71.rhs71 (E19Farkas71.w71 wi) big 0 mF m4 m5 m6 sa4 sa5 sa6 spF i5 nC =
            E19Farkas71.rhs71 (E19Farkas71.w71 wi) big 0 mF m4 m5 m6 sa4 sa5 sa6 0 0 5 := by
          unfold E19Farkas71.rhs71; simp only [he7, he8, he9, zero_mul]
        rw [hr_eq]; omega
    · -- Tier 0!
      have h := E19Farkas71.allRange_spec 5 _ E19Farkas71.ok_cases71_t0 big hbig
      have h := E19Farkas71.allRange_spec 3 _ h dm hdm
      have h := E19Farkas71.allRange_spec 2 _ h (if a7 then 1 else 0) (by cases a7 <;> decide)
      have h := E19Farkas71.allRange_spec 10 _ h mF hmF
      have h := E19Farkas71.allRange_spec 4 _ h m4 hm4
      have h := E19Farkas71.allRange_spec 4 _ h (m5 - 1) (by omega)
      have h := E19Farkas71.allRange_spec 4 _ h (m6 - 1) (by omega)
      have ha7i : ((if a7 then 1 else 0) == 1) = a7 := by cases a7 <;> rfl
      have eq2 : m5 - 1 + 1 = m5 := by omega
      have eq3 : m6 - 1 + 1 = m6 := by omega
      rw [ha7i, eq2, eq3] at h
      unfold E19Farkas71.check71_t0 at h; dsimp only at h
      rw [if_neg (by intro h'; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h'; omega),
          if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; intro ⟨hb, h'⟩; have := hbig_cond.1 hb; omega),
          if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; intro ⟨hb, h'⟩; have := hbig_cond.2.1 hb; omega),
          if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; intro ⟨hb, h'⟩; have := hbig_cond.2.2.1 hb; omega),
          if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; intro ⟨hb, h'⟩; have := hbig_cond.2.2.2.1 hb; omega),
          if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; intro ⟨hb, h'⟩; have := hbig_cond.2.2.2.2 hb; omega),
          if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; intro ⟨⟨h1, h2⟩, h3⟩; exact ht1 ⟨h1, h2, h3⟩)] at h
      rcases hlu : E19Farkas71.lookup71_t0 ((((((big * 3 + dm) * 2 + if a7 then 1 else 0) * 10 + mF) * 4 + m4) * 5 + m5) * 5 + m6) with ⟨wi, ui, m0, m1, m2, m3⟩
      rw [hlu] at h
      simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨wi, ui, 5, m0, m1, m2, m3, h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2,
        fun v hv => by have := (hvalid 0 N (Or.inl ⟨rfl, rfl⟩) v hv).2.1; omega,
        fun _ => trivial, ?_⟩
      have he4 := h.1.1.1.1.1.1.2; have he5 := h.1.1.1.1.1.2; have he6 := h.1.1.1.1.2
      have he7 := h.1.1.1.2; have he8 := h.1.1.2; have he9 := h.1.2; have hlt := h.2
      have hr_eq : E19Farkas71.rhs71 (E19Farkas71.w71 wi) big dm mF m4 m5 m6 sa4 sa5 sa6 spF i5 nC =
          E19Farkas71.rhs71 (E19Farkas71.w71 wi) big dm mF m4 m5 m6 0 0 0 0 0 5 := by
        unfold E19Farkas71.rhs71; simp only [he4, he5, he6, he7, he8, he9, zero_mul]
      rw [hr_eq]; omega
  obtain ⟨wi, ui, nC_use, m0, m1, m2, m3, hwi_lt, hui_lt, hug_eq, hpF_use, _, hrhs_lt⟩ := hcert
  have hrhs_lt' : E19Farkas71.rhs71 (E19Farkas71.w71 wi) big dm mF m4 m5 m6 sa4 sa5 sa6 spF i5 nC <
      6 * m0 + m1 + 2 * m2 + 2 * m3 := by omega
  set w := E19Farkas71.w71 wi
  have hnn := E19Farkas71.allRange_spec 49 _ E19Farkas71.ok_w71_nonneg wi hwi_lt
  simp only [E19Farkas71.w71Nonneg, Bool.and_eq_true, decide_eq_true_eq] at hnn
  have hmin_item := E19Farkas71.ok_mins71_all ui hui_lt
  simp only [E19Farkas71.check71MinItem, hug_eq, Bool.and_eq_true] at hmin_item
  have hdot_ge : ∀ (gi : ℕ) (S : Finset Pt) (mv : ℤ),
      ((gi = 0 ∧ S = N ∧ mv = m0) ∨ (gi = 1 ∧ S = X0 ∧ mv = m1) ∨
       (gi = 2 ∧ S = R5 ∧ mv = m2) ∨ (gi = 3 ∧ S = R6 ∧ mv = m3)) →
      ∀ v ∈ S, mv ≤ E19Farkas71.dot71 w gi (tdF v) (pF v) (t4 v) (a4 v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v) := by
    intro gi S mv hS v hv
    have hchk : E19Farkas71.check71Group w gi a7 dm nC_use mv = true := by
      rcases hS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hmin_item.1.1.1
      · exact hmin_item.1.1.2
      · exact hmin_item.1.2
      · exact hmin_item.2
    have hval := hvalid gi S (by rcases hS with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> simp) v hv
    unfold E19Farkas71.check71Group at hchk
    have h1 := E19Farkas71.allRange_spec 5 _ hchk (tdF v) (by omega)
    have h2 := E19Farkas71.allRange_spec 5 _ h1 (pF v) (by omega)
    rw [if_neg (by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
      rintro (((⟨rfl, h'⟩ | ⟨⟨rfl, ha7⟩, h'⟩) | h') | ⟨rfl, h'⟩)
      · exact h' (hval.2.2.1 rfl)
      · exact h' (hval.2.2.2.1 rfl ha7)
      · omega
      · have := hpF_use v (by rcases hS with ⟨_, rfl, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩; exact hv; all_goals omega); omega)] at h2
    have h3 := E19Farkas71.allRange_spec 2 _ h2 (t4 v) (by omega)
    have h4 := E19Farkas71.allRange_spec 2 _ h3 (a4 v) (by omega)
    rw [if_neg (by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true']
      rintro ((⟨rfl, h' | h'⟩ | h') | ⟨⟨rfl, ha7⟩, h'⟩)
      · exact h' (hval.2.2.2.2.2.2.2.2.1 rfl).1
      · exact h' (hval.2.2.2.2.2.2.2.2.1 rfl).2
      · omega
      · exact hval.2.2.2.2.2.2.2.2.2.1 rfl ha7 h')] at h4
    have h5 := E19Farkas71.allRange_spec 2 _ h4 (t5 v) (by omega)
    have h6 := E19Farkas71.allRange_spec 2 _ h5 (a5 v) (by omega)
    rw [if_neg (by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
      rintro (⟨rfl, h' | h'⟩ | h')
      · exact h' (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1
      · exact h' (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).2
      · omega)] at h6
    have h7 := E19Farkas71.allRange_spec 2 _ h6 (t6 v) (by omega)
    have h8 := E19Farkas71.allRange_spec 2 _ h7 (a6 v) (by omega)
    rw [if_neg (by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
      rintro (⟨rfl, h' | h'⟩ | h')
      · exact h' (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1
      · exact h' (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).2
      · omega)] at h8
    rw [if_neg (by intro h; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h; omega)] at h8
    rw [if_neg (by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rintro ⟨rfl, h'⟩; have := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl; omega)] at h8
    have h9 := E19Farkas71.allRange_spec 2 _ h8 (crit v) (by omega)
    rw [if_neg (by
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      intro ⟨hc, hbad⟩; have := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc; rcases hbad with h' | h' <;> omega)] at h9
    rw [if_neg (by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      intro ⟨⟨⟨hc, hg⟩, ha⟩, hdm2⟩; exact hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hc hg ha hdm2)] at h9
    exact of_decide_eq_true h9
  have hsum_lo : 6 * m0 + m1 + 2 * m2 + 2 * m3 ≤
      (∑ v ∈ N, E19Farkas71.dot71 w 0 (tdF v) (pF v) (t4 v) (a4 v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) +
      (∑ v ∈ X0, E19Farkas71.dot71 w 1 (tdF v) (pF v) (t4 v) (a4 v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) +
      (∑ v ∈ R5, E19Farkas71.dot71 w 2 (tdF v) (pF v) (t4 v) (a4 v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) +
      (∑ v ∈ R6, E19Farkas71.dot71 w 3 (tdF v) (pF v) (t4 v) (a4 v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) := by
    have h0 : 6 * m0 ≤ ∑ v ∈ N, E19Farkas71.dot71 w 0 (tdF v) (pF v) (t4 v) (a4 v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v) := by
      calc 6 * m0 = ∑ _ ∈ N, m0 := by rw [sum_const, hN_card]; norm_num
        _ ≤ _ := sum_le_sum fun v hv => hdot_ge 0 N m0 (Or.inl ⟨rfl, rfl, rfl⟩) v hv
    have h1 : m1 ≤ ∑ v ∈ X0, E19Farkas71.dot71 w 1 (tdF v) (pF v) (t4 v) (a4 v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v) := by
      calc m1 = ∑ _ ∈ X0, m1 := by rw [sum_const, hX0_card]; norm_num
        _ ≤ _ := sum_le_sum fun v hv => hdot_ge 1 X0 m1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) v hv
    have h2 : 2 * m2 ≤ ∑ v ∈ R5, E19Farkas71.dot71 w 2 (tdF v) (pF v) (t4 v) (a4 v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v) := by
      calc 2 * m2 = ∑ _ ∈ R5, m2 := by rw [sum_const, hR5_card]; norm_num
        _ ≤ _ := sum_le_sum fun v hv => hdot_ge 2 R5 m2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) v hv
    have h3 : 2 * m3 ≤ ∑ v ∈ R6, E19Farkas71.dot71 w 3 (tdF v) (pF v) (t4 v) (a4 v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v) := by
      calc 2 * m3 = ∑ _ ∈ R6, m3 := by rw [sum_const, hR6_card]; norm_num
        _ ≤ _ := sum_le_sum fun v hv => hdot_ge 3 R6 m3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) v hv
    omega
  have hdX56 : Disjoint X0 (R5 ∪ R6) := disjoint_union_right.mpr ⟨hdX5, hdX6⟩
  have hdNR : Disjoint N (X0 ∪ (R5 ∪ R6)) := disjoint_union_right.mpr ⟨hdNX, disjoint_union_right.mpr ⟨hdN5, hdN6⟩⟩
  have hNX_split : ∀ g : Pt → ℤ, (∑ v ∈ N, g v) + (∑ v ∈ X0, g v) = ∑ v ∈ N ∪ X0, g v := fun g => (sum_union hdNX).symm
  have h56_split : ∀ g : Pt → ℤ, (∑ v ∈ R5, g v) + (∑ v ∈ R6, g v) = ∑ v ∈ R5 ∪ R6, g v := fun g => (sum_union hd56).symm
  have hR_split : ∀ g : Pt → ℤ, (∑ v ∈ X0, g v) + (∑ v ∈ R5, g v) + (∑ v ∈ R6, g v) = ∑ v ∈ X0 ∪ (R5 ∪ R6), g v := fun g => by
    rw [sum_union hdX56, sum_union hd56]; ring
  have hU_split : ∀ g : Pt → ℤ, (∑ v ∈ N, g v) + (∑ v ∈ X0, g v) + (∑ v ∈ R5, g v) + (∑ v ∈ R6, g v) =
      ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), g v := fun g => by
    rw [sum_union hdNR, sum_union hdX56, sum_union hd56]; ring
  have hsum_hi :
      (∑ v ∈ N, E19Farkas71.dot71 w 0 (tdF v) (pF v) (t4 v) (a4 v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) +
      (∑ v ∈ X0, E19Farkas71.dot71 w 1 (tdF v) (pF v) (t4 v) (a4 v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) +
      (∑ v ∈ R5, E19Farkas71.dot71 w 2 (tdF v) (pF v) (t4 v) (a4 v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) +
      (∑ v ∈ R6, E19Farkas71.dot71 w 3 (tdF v) (pF v) (t4 v) (a4 v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) ≤
      E19Farkas71.rhs71 w big dm mF m4 m5 m6 sa4 sa5 sa6 spF i5 nC := by
    have b01 : (0 == 1) = false := rfl; have b02 : (0 == 2) = false := rfl; have b03 : (0 == 3) = false := rfl
    have b10 : (1 == 0) = false := rfl; have b12 : (1 == 2) = false := rfl; have b13 : (1 == 3) = false := rfl
    have b20 : (2 == 0) = false := rfl; have b21 : (2 == 1) = false := rfl; have b23 : (2 == 3) = false := rfl
    have b30 : (3 == 0) = false := rfl; have b31 : (3 == 1) = false := rfl; have b32 : (3 == 2) = false := rfl
    have n00 : (0 != 0) = false := rfl; have n10 : (1 != 0) = true := rfl; have n20 : (2 != 0) = true := rfl; have n30 : (3 != 0) = true := rfl
    simp only [E19Farkas71.dot71, E19Farkas71.rhs71, Int.ofNat_eq_coe,
      b01, b02, b03, b10, b12, b13, b20, b21, b23, b30, b31, b32, n00, n10, n20, n30,
      beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      sum_add_distrib, ← mul_sum, sum_const_zero, mul_zero, sub_zero, add_zero, zero_add]
    -- All 10 equalities
    have he0 : ∑ v ∈ N, (tdF v : ℤ) + ∑ v ∈ X0, (tdF v : ℤ) + ∑ v ∈ R5, (tdF v : ℤ) + ∑ v ∈ R6, (tdF v : ℤ) = ((3 * mF : ℕ) : ℤ) := by
      rw [hU_split]; exact_mod_cast heq_tdF
    have he1 : ∑ v ∈ N, (t4 v : ℤ) + ∑ v ∈ X0, (t4 v : ℤ) + ∑ v ∈ R5, (t4 v : ℤ) + ∑ v ∈ R6, (t4 v : ℤ) = ((3 * m4 : ℕ) : ℤ) := by
      rw [hU_split]; exact_mod_cast heq_t4
    have he2 : ∑ v ∈ N, (t5 v : ℤ) + ∑ v ∈ X0, (t5 v : ℤ) + ∑ v ∈ R5, (t5 v : ℤ) + ∑ v ∈ R6, (t5 v : ℤ) = ((3 * m5 - 1 : ℕ) : ℤ) := by
      rw [hU_split]; exact_mod_cast heq_t5
    have he3 : ∑ v ∈ N, (t6 v : ℤ) + ∑ v ∈ X0, (t6 v : ℤ) + ∑ v ∈ R5, (t6 v : ℤ) + ∑ v ∈ R6, (t6 v : ℤ) = ((3 * m6 - 1 : ℕ) : ℤ) := by
      rw [hU_split]; exact_mod_cast heq_t6
    have he4 : ∑ v ∈ N, (a4 v : ℤ) + ∑ v ∈ X0, (a4 v : ℤ) + ∑ v ∈ R5, (a4 v : ℤ) + ∑ v ∈ R6, (a4 v : ℤ) = (sa4 : ℤ) := by
      rw [hU_split]; exact_mod_cast heq_sa4
    have he5 : ∑ v ∈ N, (a5 v : ℤ) + ∑ v ∈ X0, (a5 v : ℤ) + ∑ v ∈ R5, (a5 v : ℤ) + ∑ v ∈ R6, (a5 v : ℤ) = (sa5 : ℤ) := by
      rw [hU_split]; exact_mod_cast heq_sa5
    have he6 : ∑ v ∈ N, (a6 v : ℤ) + ∑ v ∈ X0, (a6 v : ℤ) + ∑ v ∈ R5, (a6 v : ℤ) + ∑ v ∈ R6, (a6 v : ℤ) = (sa6 : ℤ) := by
      rw [hU_split]; exact_mod_cast heq_sa6
    have he7 : ∑ v ∈ N, (pF v : ℤ) + ∑ v ∈ X0, (pF v : ℤ) + ∑ v ∈ R5, (pF v : ℤ) + ∑ v ∈ R6, (pF v : ℤ) = (spF : ℤ) := by
      rw [hU_split]; exact_mod_cast heq_spF
    have he8 : (∑ v ∈ N, if (tdF v + t4 v + t5 v + t6 v == 5) = true then (1 : ℤ) else 0) +
        (∑ v ∈ X0, if (tdF v + t4 v + t5 v + t6 v == 5) = true then (1 : ℤ) else 0) = (i5 : ℤ) := by
      rw [hNX_split]
      have h' : ∑ v ∈ N ∪ X0, (if (tdF v + t4 v + t5 v + t6 v == 5) = true then (1 : ℤ) else 0) =
          ∑ v ∈ N ∪ X0, ((if tdF v + t4 v + t5 v + t6 v = 5 then (1 : ℕ) else 0) : ℤ) :=
        sum_congr rfl fun v _ => by simp [beq_iff_eq]
      rw [h']; exact_mod_cast heq_i5
    have he9 : (∑ v ∈ X0, if (crit v == 1) = true then (1 : ℤ) else 0) +
        (∑ v ∈ R5, if (crit v == 1) = true then (1 : ℤ) else 0) +
        (∑ v ∈ R6, if (crit v == 1) = true then (1 : ℤ) else 0) = (nC : ℤ) := by
      rw [hR_split]
      have h' : ∑ v ∈ X0 ∪ (R5 ∪ R6), (if (crit v == 1) = true then (1 : ℤ) else 0) =
          ∑ v ∈ X0 ∪ (R5 ∪ R6), (crit v : ℤ) := by
        refine sum_congr rfl fun v hv => ?_
        have hcle1 : crit v ≤ 1 := by
          rcases mem_union.mp hv with h1 | h23
          · exact (hvalid 1 X0 (Or.inr (Or.inl ⟨rfl, rfl⟩)) v h1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · rcases mem_union.mp h23 with h2 | h3
            · exact (hvalid 2 R5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) v h2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            · exact (hvalid 3 R6 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) v h3).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [beq_iff_eq]; split_ifs with h1 <;> omega
      rw [h']; exact_mod_cast heq_nC
    -- All 24 inequalities multiplied by nonneg weights
    have hu0 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 hub_is5
    have hu1 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hub_c2
    have hu2 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hub_t6R5
    have hu3 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hub_t5R6
    have hu4 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hub_t4R5
    have hu5 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hub_t4R6
    have hu6 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hub_a4
    have hu7 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hub_a5
    have hu8 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hub_a6
    have hu9 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hub_pm0
    have hu10 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hub_h1
    have hu11 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.1.1.2 hub_h2
    have hu12 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.1.2 hub_h3
    have hu13 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.2 hub_h4
    have hu14 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.2 hub_h5
    have hu15 := int_mul_le hnn.1.1.1.1.1.1.1.1.2 hub_h6
    have hu16 := int_mul_le hnn.1.1.1.1.1.1.1.2 hub_h7
    have hu17 := int_mul_le hnn.1.1.1.1.1.1.2 hub_ntdF
    have hu18 := int_mul_le hnn.1.1.1.1.1.2 hub_ntd
    have hu19 := int_mul_le hnn.1.1.1.1.2 hub_n7tdF
    have hu20 := int_mul_le hnn.1.1.1.2 hub_n7td
    have hu21 := int_mul_le hnn.1.1.2 hub_s4
    have hu22 := int_mul_le hnn.1.2 hub_s5
    have hu23 := int_mul_le hnn.2 hub_s6
    -- Normalize Bool conditionals to Prop conditionals
    have hn_c2 : (∑ v ∈ R5, if (crit v == 1 && decide (pF v + a4 v + a5 v + a6 v ≥ 2)) = true then (1 : ℤ) else 0) +
        (∑ v ∈ R6, if (crit v == 1 && decide (pF v + a4 v + a5 v + a6 v ≥ 2)) = true then (1 : ℤ) else 0) =
        ∑ v ∈ R5 ∪ R6, if crit v = 1 ∧ 2 ≤ pF v + a4 v + a5 v + a6 v then (1 : ℤ) else 0 := by
      rw [h56_split]; exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq]
    have hn_a4 : (∑ v ∈ N, ((a4 v : ℤ) - 2 * if (crit v == 1) = true then (a4 v : ℤ) else 0)) +
        (∑ v ∈ X0, (a4 v : ℤ)) +
        (∑ v ∈ R5, ((a4 v : ℤ) - 2 * if (crit v == 1) = true then (a4 v : ℤ) else 0)) +
        (∑ v ∈ R6, ((a4 v : ℤ) - 2 * if (crit v == 1) = true then (a4 v : ℤ) else 0)) =
        (∑ v ∈ N, ((a4 v : ℤ) - 2 * if crit v = 1 then (a4 v : ℤ) else 0)) + (∑ v ∈ X0, (a4 v : ℤ)) +
        (∑ v ∈ R5 ∪ R6, ((a4 v : ℤ) - 2 * if crit v = 1 then (a4 v : ℤ) else 0)) := by
      rw [add_assoc, h56_split]; congr 1
      · congr 1; exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
      · exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
    have hn_a5 : (∑ v ∈ N, ((a5 v : ℤ) - 2 * if (crit v == 1) = true then (a5 v : ℤ) else 0)) +
        (∑ v ∈ X0, ((a5 v : ℤ) - 2 * if (crit v == 1) = true then (a5 v : ℤ) else 0)) +
        (∑ v ∈ R5, ((a5 v : ℤ) - 2 * if (crit v == 1) = true then (a5 v : ℤ) else 0)) +
        (∑ v ∈ R6, ((a5 v : ℤ) - 2 * if (crit v == 1) = true then (a5 v : ℤ) else 0)) =
        ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), ((a5 v : ℤ) - 2 * if crit v = 1 then (a5 v : ℤ) else 0) := by
      rw [hU_split]; exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
    have hn_a6 : (∑ v ∈ N, ((a6 v : ℤ) - 2 * if (crit v == 1) = true then (a6 v : ℤ) else 0)) +
        (∑ v ∈ X0, ((a6 v : ℤ) - 2 * if (crit v == 1) = true then (a6 v : ℤ) else 0)) +
        (∑ v ∈ R5, ((a6 v : ℤ) - 2 * if (crit v == 1) = true then (a6 v : ℤ) else 0)) +
        (∑ v ∈ R6, ((a6 v : ℤ) - 2 * if (crit v == 1) = true then (a6 v : ℤ) else 0)) =
        ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), ((a6 v : ℤ) - 2 * if crit v = 1 then (a6 v : ℤ) else 0) := by
      rw [hU_split]; exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
    have hn_pm0 : (∑ v ∈ X0, if (crit v == 0) = true then (pF v : ℤ) else -(pF v : ℤ)) +
        (∑ v ∈ R5, if (crit v == 0) = true then (pF v : ℤ) else -(pF v : ℤ)) +
        (∑ v ∈ R6, if (crit v == 0) = true then (pF v : ℤ) else -(pF v : ℤ)) =
        ∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 0 then (pF v : ℤ) else -(pF v : ℤ) := by
      rw [hR_split]; exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
    have hn_h1 : (∑ v ∈ N, if (t4 v + a4 v == 0) = true then (pF v : ℤ) else 0) +
        ((∑ v ∈ X0, if (crit v == 1 && (t4 v + a4 v == 1)) = true then -(pF v : ℤ) else 0) +
         (∑ v ∈ R5, if (crit v == 1 && (t4 v + a4 v == 1)) = true then -(pF v : ℤ) else 0) +
         (∑ v ∈ R6, if (crit v == 1 && (t4 v + a4 v == 1)) = true then -(pF v : ℤ) else 0)) =
        (∑ v ∈ N, if t4 v + a4 v = 0 then (pF v : ℤ) else 0) +
        (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 1 ∧ t4 v + a4 v = 1 then -(pF v : ℤ) else 0) := by
      rw [hR_split]; congr 1
      · exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq]
    have hn_h2 : (∑ v ∈ N, if (t5 v + a5 v == 0) = true then (pF v : ℤ) else 0) +
        ((∑ v ∈ X0, if (crit v == 1 && (t5 v + a5 v == 1)) = true then -(pF v : ℤ) else 0) +
         (∑ v ∈ R5, if (crit v == 1 && (t5 v + a5 v == 1)) = true then -(pF v : ℤ) else 0) +
         (∑ v ∈ R6, if (crit v == 1 && (t5 v + a5 v == 1)) = true then -(pF v : ℤ) else 0)) =
        (∑ v ∈ N, if t5 v + a5 v = 0 then (pF v : ℤ) else 0) +
        (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 1 ∧ t5 v + a5 v = 1 then -(pF v : ℤ) else 0) := by
      rw [hR_split]; congr 1
      · exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq]
    have hn_h3 : (∑ v ∈ N, if ((t4 v + a4 v == 0) && (t5 v + a5 v == 0)) = true then (pF v : ℤ) else 0) +
        ((∑ v ∈ X0, if (crit v == 1 && (t4 v + a4 v == 1) && (t5 v + a5 v == 1)) = true then -(pF v : ℤ) else 0) +
         (∑ v ∈ R5, if (crit v == 1 && (t4 v + a4 v == 1) && (t5 v + a5 v == 1)) = true then -(pF v : ℤ) else 0) +
         (∑ v ∈ R6, if (crit v == 1 && (t4 v + a4 v == 1) && (t5 v + a5 v == 1)) = true then -(pF v : ℤ) else 0)) =
        (∑ v ∈ N, if t4 v + a4 v = 0 ∧ t5 v + a5 v = 0 then (pF v : ℤ) else 0) +
        (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 1 ∧ t4 v + a4 v = 1 ∧ t5 v + a5 v = 1 then -(pF v : ℤ) else 0) := by
      rw [hR_split]; congr 1
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq]
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
    have hn_h4 : (∑ v ∈ N, if (t6 v + a6 v == 0) = true then (pF v : ℤ) else 0) +
        ((∑ v ∈ X0, if (crit v == 1 && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
         (∑ v ∈ R5, if (crit v == 1 && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
         (∑ v ∈ R6, if (crit v == 1 && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0)) =
        (∑ v ∈ N, if t6 v + a6 v = 0 then (pF v : ℤ) else 0) +
        (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 1 ∧ t6 v + a6 v = 1 then -(pF v : ℤ) else 0) := by
      rw [hR_split]; congr 1
      · exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq]
    have hn_h5 : (∑ v ∈ N, if ((t4 v + a4 v == 0) && (t6 v + a6 v == 0)) = true then (pF v : ℤ) else 0) +
        ((∑ v ∈ X0, if (crit v == 1 && (t4 v + a4 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
         (∑ v ∈ R5, if (crit v == 1 && (t4 v + a4 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
         (∑ v ∈ R6, if (crit v == 1 && (t4 v + a4 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0)) =
        (∑ v ∈ N, if t4 v + a4 v = 0 ∧ t6 v + a6 v = 0 then (pF v : ℤ) else 0) +
        (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 1 ∧ t4 v + a4 v = 1 ∧ t6 v + a6 v = 1 then -(pF v : ℤ) else 0) := by
      rw [hR_split]; congr 1
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq]
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
    have hn_h6 : (∑ v ∈ N, if ((t5 v + a5 v == 0) && (t6 v + a6 v == 0)) = true then (pF v : ℤ) else 0) +
        ((∑ v ∈ X0, if (crit v == 1 && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
         (∑ v ∈ R5, if (crit v == 1 && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
         (∑ v ∈ R6, if (crit v == 1 && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0)) =
        (∑ v ∈ N, if t5 v + a5 v = 0 ∧ t6 v + a6 v = 0 then (pF v : ℤ) else 0) +
        (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 1 ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 1 then -(pF v : ℤ) else 0) := by
      rw [hR_split]; congr 1
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq]
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
    have hn_h7 : (∑ v ∈ N, if ((t4 v + a4 v == 0) && (t5 v + a5 v == 0) && (t6 v + a6 v == 0)) = true then (pF v : ℤ) else 0) +
        ((∑ v ∈ X0, if (crit v == 1 && (t4 v + a4 v == 1) && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
         (∑ v ∈ R5, if (crit v == 1 && (t4 v + a4 v == 1) && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
         (∑ v ∈ R6, if (crit v == 1 && (t4 v + a4 v == 1) && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0)) =
        (∑ v ∈ N, if t4 v + a4 v = 0 ∧ t5 v + a5 v = 0 ∧ t6 v + a6 v = 0 then (pF v : ℤ) else 0) +
        (∑ v ∈ X0 ∪ (R5 ∪ R6), if crit v = 1 ∧ t4 v + a4 v = 1 ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 1 then -(pF v : ℤ) else 0) := by
      rw [hR_split]; congr 1
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
    have hn_s4 : (∑ v ∈ N, -(if (t4 v + a4 v == 1) = true then (tdF v : ℤ) else 0)) +
        (∑ v ∈ X0, -(if (t4 v + a4 v == 1) = true then (tdF v : ℤ) else 0)) +
        (∑ v ∈ R5, -(if (t4 v + a4 v == 1) = true then (tdF v : ℤ) else 0)) +
        (∑ v ∈ R6, -(if (t4 v + a4 v == 1) = true then (tdF v : ℤ) else 0)) =
        ∑ v ∈ N ∪ (X0 ∪ (R5 ∪ R6)), -(if t4 v + a4 v = 1 then (tdF v : ℤ) else 0) := by
      rw [hU_split]; exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
    have hn_s5 : ((∑ v ∈ N, -((if (t5 v + a5 v == 1) = true then (tdF v : ℤ) else 0) -
          if ((tdF v + t4 v + t5 v + t6 v == 5) && (t5 v == 1) && decide (tdF v ≥ 3)) = true then ((tdF v - 2 : ℕ) : ℤ) else 0)) +
        (∑ v ∈ X0, -((if (t5 v + a5 v == 1) = true then (tdF v : ℤ) else 0) -
          if ((tdF v + t4 v + t5 v + t6 v == 5) && (t5 v == 1) && decide (tdF v ≥ 3)) = true then ((tdF v - 2 : ℕ) : ℤ) else 0))) +
        ((∑ v ∈ R5, -(if (t5 v + a5 v == 1) = true then (tdF v : ℤ) else 0)) +
         (∑ v ∈ R6, -(if (t5 v + a5 v == 1) = true then (tdF v : ℤ) else 0))) =
        (∑ v ∈ N ∪ X0, -((if t5 v + a5 v = 1 then (tdF v : ℤ) else 0) -
          if tdF v + t4 v + t5 v + t6 v = 5 ∧ t5 v = 1 ∧ 3 ≤ tdF v then ((tdF v - 2 : ℕ) : ℤ) else 0)) +
        (∑ v ∈ R5 ∪ R6, -(if t5 v + a5 v = 1 then (tdF v : ℤ) else 0)) := by
      rw [hNX_split, h56_split]; congr 1
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
      · exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
    have hn_s6 : ((∑ v ∈ N, -((if (t6 v + a6 v == 1) = true then (tdF v : ℤ) else 0) -
          if ((tdF v + t4 v + t5 v + t6 v == 5) && (t6 v == 1) && decide (tdF v ≥ 3)) = true then ((tdF v - 2 : ℕ) : ℤ) else 0)) +
        (∑ v ∈ X0, -((if (t6 v + a6 v == 1) = true then (tdF v : ℤ) else 0) -
          if ((tdF v + t4 v + t5 v + t6 v == 5) && (t6 v == 1) && decide (tdF v ≥ 3)) = true then ((tdF v - 2 : ℕ) : ℤ) else 0))) +
        ((∑ v ∈ R5, -(if (t6 v + a6 v == 1) = true then (tdF v : ℤ) else 0)) +
         (∑ v ∈ R6, -(if (t6 v + a6 v == 1) = true then (tdF v : ℤ) else 0))) =
        (∑ v ∈ N ∪ X0, -((if t6 v + a6 v = 1 then (tdF v : ℤ) else 0) -
          if tdF v + t4 v + t5 v + t6 v = 5 ∧ t6 v = 1 ∧ 3 ≤ tdF v then ((tdF v - 2 : ℕ) : ℤ) else 0)) +
        (∑ v ∈ R5 ∪ R6, -(if t6 v + a6 v = 1 then (tdF v : ℤ) else 0)) := by
      rw [hNX_split, h56_split]; congr 1
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
      · exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
    have hn_ntdF : ∑ v ∈ N, ((2 * tdF v : ℕ) : ℤ) = ∑ v ∈ N, (2 * tdF v : ℤ) :=
      sum_congr rfl fun _ _ => by push_cast; ring
    have hn_ntd : ∑ v ∈ N, ((2 * (tdF v + t4 v + t5 v + t6 v) : ℕ) : ℤ) = ∑ v ∈ N, (2 * (tdF v + t4 v + t5 v + t6 v) : ℤ) :=
      sum_congr rfl fun _ _ => by push_cast; ring
    have hn_n7tdF : (∑ v ∈ N, ((2 * tdF v : ℕ) : ℤ)) + (∑ v ∈ X0, ((2 * tdF v : ℕ) : ℤ)) = ∑ v ∈ N ∪ X0, (2 * tdF v : ℤ) := by
      rw [hNX_split]; exact sum_congr rfl fun _ _ => by push_cast; ring
    have hn_n7td : (∑ v ∈ N, ((2 * (tdF v + t4 v + t5 v + t6 v) : ℕ) : ℤ)) + (∑ v ∈ X0, ((2 * (tdF v + t4 v + t5 v + t6 v) : ℕ) : ℤ)) =
        ∑ v ∈ N ∪ X0, (2 * (tdF v + t4 v + t5 v + t6 v) : ℤ) := by
      rw [hNX_split]; exact sum_congr rfl fun _ _ => by push_cast; ring
    have hdm1 : (if (dm == 0) = true then (1 : ℤ) else if (dm == 1) = true then 2 else 7) =
        (if dm = 0 then 1 else if dm = 1 then 2 else 7) := by simp [beq_iff_eq]
    have hdm2 : (if (dm == 0) = true then (4 : ℤ) else if (dm == 1) = true then 1 else 0) =
        (if dm = 0 then 4 else if dm = 1 then 1 else 0) := by simp [beq_iff_eq]
    have hm5s : ((m5 - 1 : ℕ) : ℤ) = (m5 : ℤ) - 1 := by omega
    have hm6s : ((m6 - 1 : ℕ) : ℤ) = (m6 : ℤ) - 1 := by omega
    have hc1 : ((15 + 3 * mF : ℕ) : ℤ) = 15 + 3 * (mF : ℤ) := by push_cast; ring
    have hc2 : ((9 + 3 * (mF + m4 + m5 + m6) : ℕ) : ℤ) = 9 + 3 * ((mF : ℤ) + (m4 : ℤ) + (m5 : ℤ) + (m6 : ℤ)) := by push_cast; ring
    have hc3 : ((21 + 3 * mF : ℕ) : ℤ) = 21 + 3 * (mF : ℤ) := by push_cast; ring
    have hc4 : ((15 + 3 * (mF + m4 + m5 + m6) : ℕ) : ℤ) = 15 + 3 * ((mF : ℤ) + (m4 : ℤ) + (m5 : ℤ) + (m6 : ℤ)) := by push_cast; ring
    rw [hdm1, hdm2, hm5s, hm6s, hc1, hc2, hc3, hc4]
    have hce0 : w.e0 * (∑ v ∈ N, (tdF v : ℤ)) + w.e0 * (∑ v ∈ X0, (tdF v : ℤ)) + w.e0 * (∑ v ∈ R5, (tdF v : ℤ)) + w.e0 * (∑ v ∈ R6, (tdF v : ℤ)) = w.e0 * ((3 * mF : ℕ) : ℤ) := by
      rw [← mul_add, ← mul_add, ← mul_add, he0]
    have hce1 : w.e1 * (∑ v ∈ N, (t4 v : ℤ)) + w.e1 * (∑ v ∈ X0, (t4 v : ℤ)) + w.e1 * (∑ v ∈ R5, (t4 v : ℤ)) + w.e1 * (∑ v ∈ R6, (t4 v : ℤ)) = w.e1 * ((3 * m4 : ℕ) : ℤ) := by
      rw [← mul_add, ← mul_add, ← mul_add, he1]
    have hce2 : w.e2 * (∑ v ∈ N, (t5 v : ℤ)) + w.e2 * (∑ v ∈ X0, (t5 v : ℤ)) + w.e2 * (∑ v ∈ R5, (t5 v : ℤ)) + w.e2 * (∑ v ∈ R6, (t5 v : ℤ)) = w.e2 * ((3 * m5 - 1 : ℕ) : ℤ) := by
      rw [← mul_add, ← mul_add, ← mul_add, he2]
    have hce3 : w.e3 * (∑ v ∈ N, (t6 v : ℤ)) + w.e3 * (∑ v ∈ X0, (t6 v : ℤ)) + w.e3 * (∑ v ∈ R5, (t6 v : ℤ)) + w.e3 * (∑ v ∈ R6, (t6 v : ℤ)) = w.e3 * ((3 * m6 - 1 : ℕ) : ℤ) := by
      rw [← mul_add, ← mul_add, ← mul_add, he3]
    have hce4 : w.e4 * (∑ v ∈ N, (a4 v : ℤ)) + w.e4 * (∑ v ∈ X0, (a4 v : ℤ)) + w.e4 * (∑ v ∈ R5, (a4 v : ℤ)) + w.e4 * (∑ v ∈ R6, (a4 v : ℤ)) = w.e4 * (sa4 : ℤ) := by
      rw [← mul_add, ← mul_add, ← mul_add, he4]
    have hce5 : w.e5 * (∑ v ∈ N, (a5 v : ℤ)) + w.e5 * (∑ v ∈ X0, (a5 v : ℤ)) + w.e5 * (∑ v ∈ R5, (a5 v : ℤ)) + w.e5 * (∑ v ∈ R6, (a5 v : ℤ)) = w.e5 * (sa5 : ℤ) := by
      rw [← mul_add, ← mul_add, ← mul_add, he5]
    have hce6 : w.e6 * (∑ v ∈ N, (a6 v : ℤ)) + w.e6 * (∑ v ∈ X0, (a6 v : ℤ)) + w.e6 * (∑ v ∈ R5, (a6 v : ℤ)) + w.e6 * (∑ v ∈ R6, (a6 v : ℤ)) = w.e6 * (sa6 : ℤ) := by
      rw [← mul_add, ← mul_add, ← mul_add, he6]
    have hce7 : w.e7 * (∑ v ∈ N, (pF v : ℤ)) + w.e7 * (∑ v ∈ X0, (pF v : ℤ)) + w.e7 * (∑ v ∈ R5, (pF v : ℤ)) + w.e7 * (∑ v ∈ R6, (pF v : ℤ)) = w.e7 * (spF : ℤ) := by
      rw [← mul_add, ← mul_add, ← mul_add, he7]
    have hce8 : w.e8 * (∑ v ∈ N, if (tdF v + t4 v + t5 v + t6 v == 5) = true then (1 : ℤ) else 0) +
        w.e8 * (∑ v ∈ X0, if (tdF v + t4 v + t5 v + t6 v == 5) = true then (1 : ℤ) else 0) = w.e8 * (i5 : ℤ) := by
      rw [← mul_add, he8]
    have hce9 : w.e9 * (∑ v ∈ X0, if (crit v == 1) = true then (1 : ℤ) else 0) +
        w.e9 * (∑ v ∈ R5, if (crit v == 1) = true then (1 : ℤ) else 0) +
        w.e9 * (∑ v ∈ R6, if (crit v == 1) = true then (1 : ℤ) else 0) = w.e9 * (nC : ℤ) := by
      rw [← mul_add, ← mul_add, he9]
    have hcu0 : w.u0 * (∑ v ∈ N, if (tdF v + t4 v + t5 v + t6 v == 5) = true then (1 : ℤ) else 0) +
        w.u0 * (∑ v ∈ X0, if (tdF v + t4 v + t5 v + t6 v == 5) = true then (1 : ℤ) else 0) ≤
        w.u0 * (if dm = 0 then 1 else if dm = 1 then 2 else 7) := by
      rw [← mul_add, he8]; exact hu0
    have hcu1 : w.u1 * (∑ v ∈ R5, if (crit v == 1 && decide (pF v + a4 v + a5 v + a6 v ≥ 2)) = true then (1 : ℤ) else 0) +
        w.u1 * (∑ v ∈ R6, if (crit v == 1 && decide (pF v + a4 v + a5 v + a6 v ≥ 2)) = true then (1 : ℤ) else 0) ≤
        w.u1 * (if dm = 0 then 4 else if dm = 1 then 1 else 0) := by
      rw [← mul_add, hn_c2]; exact hu1
    have hcu6 : w.u6 * (∑ v ∈ N, ((a4 v : ℤ) - 2 * if (crit v == 1) = true then (a4 v : ℤ) else 0)) +
        w.u6 * (∑ v ∈ X0, (a4 v : ℤ)) +
        w.u6 * (∑ v ∈ R5, ((a4 v : ℤ) - 2 * if (crit v == 1) = true then (a4 v : ℤ) else 0)) +
        w.u6 * (∑ v ∈ R6, ((a4 v : ℤ) - 2 * if (crit v == 1) = true then (a4 v : ℤ) else 0)) ≤ w.u6 * 1 := by
      rw [← mul_add, ← mul_add, ← mul_add, hn_a4]; exact hu6
    have hcu7 : w.u7 * (∑ v ∈ N, ((a5 v : ℤ) - 2 * if (crit v == 1) = true then (a5 v : ℤ) else 0)) +
        w.u7 * (∑ v ∈ X0, ((a5 v : ℤ) - 2 * if (crit v == 1) = true then (a5 v : ℤ) else 0)) +
        w.u7 * (∑ v ∈ R5, ((a5 v : ℤ) - 2 * if (crit v == 1) = true then (a5 v : ℤ) else 0)) +
        w.u7 * (∑ v ∈ R6, ((a5 v : ℤ) - 2 * if (crit v == 1) = true then (a5 v : ℤ) else 0)) ≤ 0 := by
      rw [← mul_add, ← mul_add, ← mul_add, hn_a5]; simpa only [mul_zero] using hu7
    have hcu8 : w.u8 * (∑ v ∈ N, ((a6 v : ℤ) - 2 * if (crit v == 1) = true then (a6 v : ℤ) else 0)) +
        w.u8 * (∑ v ∈ X0, ((a6 v : ℤ) - 2 * if (crit v == 1) = true then (a6 v : ℤ) else 0)) +
        w.u8 * (∑ v ∈ R5, ((a6 v : ℤ) - 2 * if (crit v == 1) = true then (a6 v : ℤ) else 0)) +
        w.u8 * (∑ v ∈ R6, ((a6 v : ℤ) - 2 * if (crit v == 1) = true then (a6 v : ℤ) else 0)) ≤ 0 := by
      rw [← mul_add, ← mul_add, ← mul_add, hn_a6]; simpa only [mul_zero] using hu8
    have hcu9 : w.u9 * (∑ v ∈ N, (pF v : ℤ)) +
        w.u9 * (∑ v ∈ X0, if (crit v == 0) = true then (pF v : ℤ) else -(pF v : ℤ)) +
        w.u9 * (∑ v ∈ R5, if (crit v == 0) = true then (pF v : ℤ) else -(pF v : ℤ)) +
        w.u9 * (∑ v ∈ R6, if (crit v == 0) = true then (pF v : ℤ) else -(pF v : ℤ)) ≤ 0 := by
      rw [← mul_add, ← mul_add, ← mul_add, add_assoc, add_assoc, ← add_assoc (∑ v ∈ X0, _), hn_pm0]; simpa only [mul_zero] using hu9
    have hcu10 : w.u10 * (∑ v ∈ N, if (t4 v + a4 v == 0) = true then (pF v : ℤ) else 0) +
        w.u10 * (∑ v ∈ X0, if (crit v == 1 && (t4 v + a4 v == 1)) = true then -(pF v : ℤ) else 0) +
        w.u10 * (∑ v ∈ R5, if (crit v == 1 && (t4 v + a4 v == 1)) = true then -(pF v : ℤ) else 0) +
        w.u10 * (∑ v ∈ R6, if (crit v == 1 && (t4 v + a4 v == 1)) = true then -(pF v : ℤ) else 0) ≤ 0 := by
      rw [← mul_add, ← mul_add, ← mul_add, add_assoc, add_assoc, ← add_assoc (∑ v ∈ X0, _), hn_h1]; simpa only [mul_zero] using hu10
    have hcu11 : w.u11 * (∑ v ∈ N, if (t5 v + a5 v == 0) = true then (pF v : ℤ) else 0) +
        w.u11 * (∑ v ∈ X0, if (crit v == 1 && (t5 v + a5 v == 1)) = true then -(pF v : ℤ) else 0) +
        w.u11 * (∑ v ∈ R5, if (crit v == 1 && (t5 v + a5 v == 1)) = true then -(pF v : ℤ) else 0) +
        w.u11 * (∑ v ∈ R6, if (crit v == 1 && (t5 v + a5 v == 1)) = true then -(pF v : ℤ) else 0) ≤ 0 := by
      rw [← mul_add, ← mul_add, ← mul_add, add_assoc, add_assoc, ← add_assoc (∑ v ∈ X0, _), hn_h2]; simpa only [mul_zero] using hu11
    have hcu12 : w.u12 * (∑ v ∈ N, if ((t4 v + a4 v == 0) && (t5 v + a5 v == 0)) = true then (pF v : ℤ) else 0) +
        w.u12 * (∑ v ∈ X0, if (crit v == 1 && (t4 v + a4 v == 1) && (t5 v + a5 v == 1)) = true then -(pF v : ℤ) else 0) +
        w.u12 * (∑ v ∈ R5, if (crit v == 1 && (t4 v + a4 v == 1) && (t5 v + a5 v == 1)) = true then -(pF v : ℤ) else 0) +
        w.u12 * (∑ v ∈ R6, if (crit v == 1 && (t4 v + a4 v == 1) && (t5 v + a5 v == 1)) = true then -(pF v : ℤ) else 0) ≤ 0 := by
      rw [← mul_add, ← mul_add, ← mul_add, add_assoc, add_assoc, ← add_assoc (∑ v ∈ X0, _), hn_h3]; simpa only [mul_zero] using hu12
    have hcu13 : w.u13 * (∑ v ∈ N, if (t6 v + a6 v == 0) = true then (pF v : ℤ) else 0) +
        w.u13 * (∑ v ∈ X0, if (crit v == 1 && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
        w.u13 * (∑ v ∈ R5, if (crit v == 1 && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
        w.u13 * (∑ v ∈ R6, if (crit v == 1 && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) ≤ 0 := by
      rw [← mul_add, ← mul_add, ← mul_add, add_assoc, add_assoc, ← add_assoc (∑ v ∈ X0, _), hn_h4]; simpa only [mul_zero] using hu13
    have hcu14 : w.u14 * (∑ v ∈ N, if ((t4 v + a4 v == 0) && (t6 v + a6 v == 0)) = true then (pF v : ℤ) else 0) +
        w.u14 * (∑ v ∈ X0, if (crit v == 1 && (t4 v + a4 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
        w.u14 * (∑ v ∈ R5, if (crit v == 1 && (t4 v + a4 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
        w.u14 * (∑ v ∈ R6, if (crit v == 1 && (t4 v + a4 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) ≤ 0 := by
      rw [← mul_add, ← mul_add, ← mul_add, add_assoc, add_assoc, ← add_assoc (∑ v ∈ X0, _), hn_h5]; simpa only [mul_zero] using hu14
    have hcu15 : w.u15 * (∑ v ∈ N, if ((t5 v + a5 v == 0) && (t6 v + a6 v == 0)) = true then (pF v : ℤ) else 0) +
        w.u15 * (∑ v ∈ X0, if (crit v == 1 && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
        w.u15 * (∑ v ∈ R5, if (crit v == 1 && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
        w.u15 * (∑ v ∈ R6, if (crit v == 1 && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) ≤ 0 := by
      rw [← mul_add, ← mul_add, ← mul_add, add_assoc, add_assoc, ← add_assoc (∑ v ∈ X0, _), hn_h6]; simpa only [mul_zero] using hu15
    have hcu16 : w.u16 * (∑ v ∈ N, if ((t4 v + a4 v == 0) && (t5 v + a5 v == 0) && (t6 v + a6 v == 0)) = true then (pF v : ℤ) else 0) +
        w.u16 * (∑ v ∈ X0, if (crit v == 1 && (t4 v + a4 v == 1) && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
        w.u16 * (∑ v ∈ R5, if (crit v == 1 && (t4 v + a4 v == 1) && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
        w.u16 * (∑ v ∈ R6, if (crit v == 1 && (t4 v + a4 v == 1) && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) ≤ 0 := by
      rw [← mul_add, ← mul_add, ← mul_add, add_assoc, add_assoc, ← add_assoc (∑ v ∈ X0, _), hn_h7]; simpa only [mul_zero] using hu16
    have hcu17 : w.u17 * (∑ v ∈ N, ((2 * tdF v : ℕ) : ℤ)) ≤ w.u17 * (15 + 3 * (mF : ℤ)) := by rw [hn_ntdF]; exact hu17
    have hcu18 : w.u18 * (∑ v ∈ N, ((2 * (tdF v + t4 v + t5 v + t6 v) : ℕ) : ℤ)) ≤ w.u18 * (9 + 3 * ((mF : ℤ) + (m4 : ℤ) + (m5 : ℤ) + (m6 : ℤ))) := by rw [hn_ntd]; exact hu18
    have hcu19 : w.u19 * (∑ v ∈ N, ((2 * tdF v : ℕ) : ℤ)) + w.u19 * (∑ v ∈ X0, ((2 * tdF v : ℕ) : ℤ)) ≤ w.u19 * (21 + 3 * (mF : ℤ)) := by
      rw [← mul_add, hn_n7tdF]; exact hu19
    have hcu20 : w.u20 * (∑ v ∈ N, ((2 * (tdF v + t4 v + t5 v + t6 v) : ℕ) : ℤ)) +
        w.u20 * (∑ v ∈ X0, ((2 * (tdF v + t4 v + t5 v + t6 v) : ℕ) : ℤ)) ≤ w.u20 * (15 + 3 * ((mF : ℤ) + (m4 : ℤ) + (m5 : ℤ) + (m6 : ℤ))) := by
      rw [← mul_add, hn_n7td]; exact hu20
    have hcu21 : w.u21 * (∑ v ∈ N, -(if (t4 v + a4 v == 1) = true then (tdF v : ℤ) else 0)) +
        w.u21 * (∑ v ∈ X0, -(if (t4 v + a4 v == 1) = true then (tdF v : ℤ) else 0)) +
        w.u21 * (∑ v ∈ R5, -(if (t4 v + a4 v == 1) = true then (tdF v : ℤ) else 0)) +
        w.u21 * (∑ v ∈ R6, -(if (t4 v + a4 v == 1) = true then (tdF v : ℤ) else 0)) ≤ w.u21 * -(E19Farkas71.lb71 big 2 mF m4 : ℤ) := by
      rw [← mul_add, ← mul_add, ← mul_add, hn_s4]; exact hu21
    have hcu22 : w.u22 * (∑ v ∈ N, -((if (t5 v + a5 v == 1) = true then (tdF v : ℤ) else 0) -
          if ((tdF v + t4 v + t5 v + t6 v == 5) && (t5 v == 1) && decide (tdF v ≥ 3)) = true then ((tdF v - 2 : ℕ) : ℤ) else 0)) +
        w.u22 * (∑ v ∈ X0, -((if (t5 v + a5 v == 1) = true then (tdF v : ℤ) else 0) -
          if ((tdF v + t4 v + t5 v + t6 v == 5) && (t5 v == 1) && decide (tdF v ≥ 3)) = true then ((tdF v - 2 : ℕ) : ℤ) else 0)) +
        w.u22 * (∑ v ∈ R5, -(if (t5 v + a5 v == 1) = true then (tdF v : ℤ) else 0)) +
        w.u22 * (∑ v ∈ R6, -(if (t5 v + a5 v == 1) = true then (tdF v : ℤ) else 0)) ≤ w.u22 * -(E19Farkas71.lb71 big 3 mF m5 : ℤ) := by
      rw [← mul_add, ← mul_add, ← mul_add, add_assoc (∑ v ∈ N, _ + ∑ v ∈ X0, _), hn_s5]; exact hu22
    have hcu23 : w.u23 * (∑ v ∈ N, -((if (t6 v + a6 v == 1) = true then (tdF v : ℤ) else 0) -
          if ((tdF v + t4 v + t5 v + t6 v == 5) && (t6 v == 1) && decide (tdF v ≥ 3)) = true then ((tdF v - 2 : ℕ) : ℤ) else 0)) +
        w.u23 * (∑ v ∈ X0, -((if (t6 v + a6 v == 1) = true then (tdF v : ℤ) else 0) -
          if ((tdF v + t4 v + t5 v + t6 v == 5) && (t6 v == 1) && decide (tdF v ≥ 3)) = true then ((tdF v - 2 : ℕ) : ℤ) else 0)) +
        w.u23 * (∑ v ∈ R5, -(if (t6 v + a6 v == 1) = true then (tdF v : ℤ) else 0)) +
        w.u23 * (∑ v ∈ R6, -(if (t6 v + a6 v == 1) = true then (tdF v : ℤ) else 0)) ≤ w.u23 * -(E19Farkas71.lb71 big 4 mF m6 : ℤ) := by
      rw [← mul_add, ← mul_add, ← mul_add, add_assoc (∑ v ∈ N, _ + ∑ v ∈ X0, _), hn_s6]; exact hu23
    have hA :
        (w.e0 * (∑ v ∈ N, (tdF v : ℤ)) + w.e0 * (∑ v ∈ X0, (tdF v : ℤ)) + w.e0 * (∑ v ∈ R5, (tdF v : ℤ)) + w.e0 * (∑ v ∈ R6, (tdF v : ℤ))) +
        (w.e1 * (∑ v ∈ N, (t4 v : ℤ)) + w.e1 * (∑ v ∈ X0, (t4 v : ℤ)) + w.e1 * (∑ v ∈ R5, (t4 v : ℤ)) + w.e1 * (∑ v ∈ R6, (t4 v : ℤ))) +
        (w.e2 * (∑ v ∈ N, (t5 v : ℤ)) + w.e2 * (∑ v ∈ X0, (t5 v : ℤ)) + w.e2 * (∑ v ∈ R5, (t5 v : ℤ)) + w.e2 * (∑ v ∈ R6, (t5 v : ℤ))) +
        (w.e3 * (∑ v ∈ N, (t6 v : ℤ)) + w.e3 * (∑ v ∈ X0, (t6 v : ℤ)) + w.e3 * (∑ v ∈ R5, (t6 v : ℤ)) + w.e3 * (∑ v ∈ R6, (t6 v : ℤ))) +
        (w.e4 * (∑ v ∈ N, (a4 v : ℤ)) + w.e4 * (∑ v ∈ X0, (a4 v : ℤ)) + w.e4 * (∑ v ∈ R5, (a4 v : ℤ)) + w.e4 * (∑ v ∈ R6, (a4 v : ℤ))) +
        (w.e5 * (∑ v ∈ N, (a5 v : ℤ)) + w.e5 * (∑ v ∈ X0, (a5 v : ℤ)) + w.e5 * (∑ v ∈ R5, (a5 v : ℤ)) + w.e5 * (∑ v ∈ R6, (a5 v : ℤ))) +
        (w.e6 * (∑ v ∈ N, (a6 v : ℤ)) + w.e6 * (∑ v ∈ X0, (a6 v : ℤ)) + w.e6 * (∑ v ∈ R5, (a6 v : ℤ)) + w.e6 * (∑ v ∈ R6, (a6 v : ℤ))) +
        (w.e7 * (∑ v ∈ N, (pF v : ℤ)) + w.e7 * (∑ v ∈ X0, (pF v : ℤ)) + w.e7 * (∑ v ∈ R5, (pF v : ℤ)) + w.e7 * (∑ v ∈ R6, (pF v : ℤ))) +
        (w.e8 * (∑ v ∈ N, if (tdF v + t4 v + t5 v + t6 v == 5) = true then (1 : ℤ) else 0) +
         w.e8 * (∑ v ∈ X0, if (tdF v + t4 v + t5 v + t6 v == 5) = true then (1 : ℤ) else 0)) +
        (w.e9 * (∑ v ∈ X0, if (crit v == 1) = true then (1 : ℤ) else 0) +
         w.e9 * (∑ v ∈ R5, if (crit v == 1) = true then (1 : ℤ) else 0) +
         w.e9 * (∑ v ∈ R6, if (crit v == 1) = true then (1 : ℤ) else 0)) =
        w.e0 * ((3 * mF : ℕ) : ℤ) + w.e1 * ((3 * m4 : ℕ) : ℤ) + w.e2 * ((3 * m5 - 1 : ℕ) : ℤ) +
        w.e3 * ((3 * m6 - 1 : ℕ) : ℤ) + w.e4 * (sa4 : ℤ) + w.e5 * (sa5 : ℤ) + w.e6 * (sa6 : ℤ) +
        w.e7 * (spF : ℤ) + w.e8 * (i5 : ℤ) + w.e9 * (nC : ℤ) := by
      rw [hce0, hce1, hce2, hce3, hce4, hce5, hce6, hce7, hce8, hce9]
    have hB := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (add_le_add (add_le_add hcu0 hcu1) hu2) hu3) hu4) hu5) hcu6) hcu7) hcu8) hcu9
    have hC := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      hcu10 hcu11) hcu12) hcu13) hcu14) hcu15) hcu16
    have hD := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      hcu17 hcu18) hcu19) hcu20) hcu21) hcu22) hcu23
    have hABCD := add_le_add (add_le_add (add_le_add hA.le hB) hC) hD
    refine le_trans (le_of_eq ?_) (hABCD.trans (le_of_eq ?_))
    · abel
    · simp only [add_zero]; abel
  omega




private def BalancedC3 (K : Spc) (c3 : ↑K → Fin 7) : Prop :=
  ∃ γ0 : Fin 7, ∀ γ : Fin 7, γ ≠ γ0 → (univ.filter fun A : ↑K => c3 A = γ).card ≤ 2

set_option maxHeartbeats 2400000 in
/-- Phase 1 for `13 ≤ |K| ≤ 15` with a balanced 7-coloring: there exists a balanced 7-coloring `c3`
and valid absorption `f` such that every vertex has at most 5 unabsorbed pairs. -/
private lemma exists_cap5_balanced_ge13 {K L2 : Spc}
    (hK13 : 13 ≤ K.card) (hK15 : K.card ≤ 15)
    (h3 : ∀ a ∈ K, a.card = 3) (h2L2 : ∀ e ∈ L2, e.card = 2)
    (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (hL2_noK : ∀ e ∈ L2, ∀ T ∈ K, (e ∩ T).card ≤ 1)
    (hbud : ∀ x : Pt, pd L2 x + 2 * td K x ≤ 11)
    (htd2 : ∀ x : Pt, 2 ≤ td K x)
    (c3₀ : ↑K → Fin 7) (hc3₀ : ValidC3 K c3₀) (hbal₀ : BalancedC3 K c3₀) :
    ∃ (c3 : ↑K → Fin 7) (f : ↑L2 → Option (Fin 7)),
      ValidC3 K c3 ∧ ValidF K L2 c3 f ∧ ∀ v : Pt, pd L2 v - ac L2 f v ≤ 5 := by
  let S_cf : Finset ((↑K → Fin 7) × (↑L2 → Option (Fin 7))) :=
    univ.filter fun p => ValidC3 K p.1 ∧ BalancedC3 K p.1 ∧ ValidF K L2 p.1 p.2
  have hS_ne : S_cf.Nonempty := ⟨(c3₀, fun _ => none), mem_filter.mpr ⟨mem_univ _, hc3₀, hbal₀,
    ⟨fun _ _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩⟩⟩
  let excess : (↑L2 → Option (Fin 7)) → Pt → ℕ := fun f v => pd L2 v - ac L2 f v - 5
  let score : (↑K → Fin 7) × (↑L2 → Option (Fin 7)) → ℤ := fun p =>
    -1000 * (∑ v : Pt, (excess p.2 v : ℤ)) - (absCount L2 p.2 : ℤ)
  obtain ⟨⟨c3, f⟩, hmem, hmax⟩ := exists_max_image S_cf score hS_ne
  obtain ⟨_, hc3, hbal, hf⟩ := mem_filter.mp hmem
  dsimp only at hc3 hbal hf
  by_cases hcap : ∀ v : Pt, pd L2 v - ac L2 f v ≤ 5
  · exact ⟨c3, f, hc3, hf, hcap⟩
  exfalso
  push Not at hcap
  obtain ⟨v0, hv0_gt5⟩ := hcap
  -- Basic helper: score comparison
  have hno_better : ∀ (c3' : ↑K → Fin 7) (f' : ↑L2 → Option (Fin 7)),
      ValidC3 K c3' → BalancedC3 K c3' → ValidF K L2 c3' f' → score (c3', f') ≤ score (c3, f) :=
    fun c3' f' h1 h2 h3' => hmax (c3', f') (mem_filter.mpr ⟨mem_univ _, h1, h2, h3'⟩)
  -- Helper: crit x ↔ 5 ≤ pd x - ac x ∧ 1 ≤ ac x
  let crit : Pt → Prop := fun x => 5 ≤ pd L2 x - ac L2 f x ∧ 1 ≤ ac L2 f x
  have hcrit_deg : ∀ x : Pt, crit x → td K x = 2 ∧ ac L2 f x ≤ 2 := fun x hx => by
    have hb := hbud x; have ht := htd2 x; dsimp only [crit] at hx
    have hac_le : ac L2 f x ≤ pd L2 x := card_le_card_of_injOn (fun e : ↑L2 => e.1)
      (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2.1⟩) (fun _ _ _ _ h => Subtype.ext h)
    omega
  -- Basic degree bounds for all x
  have hdeg_all : ∀ x : Pt, 2 ≤ td K x ∧ td K x ≤ 5 ∧ td K x + ac L2 f x ≤ 7 ∧ 2 * td K x + ac L2 f x ≤ 11 := fun x => by
    have hb := hbud x; have ht := htd2 x
    have hu : (usedCols K L2 c3 f x).card ≤ 7 := (card_le_univ _).trans (by rw [Fintype.card_fin])
    rw [card_usedCols hc3 hf x] at hu
    have hac_le : ac L2 f x ≤ pd L2 x := card_le_card_of_injOn (fun e : ↑L2 => e.1)
      (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2.1⟩) (fun _ _ _ _ h => Subtype.ext h)
    omega
  -- Move 1: for unabsorbed {v0, u}, every color not in usedCols v0 MUST be in usedCols u!
  have hMove1 : ∀ (u : Pt) (he : ({v0, u} : Blk) ∈ L2), f ⟨_, he⟩ = none →
      ∀ c : Fin 7, c ∉ usedCols K L2 c3 f v0 → c ∈ usedCols K L2 c3 f u := by
    intro u he hfe c hc0; by_contra hcu
    let e0 : ↑L2 := ⟨{v0, u}, he⟩
    let f' := Function.update f e0 (some c)
    have hf' : ValidF K L2 c3 f' := validF_setSome hf e0 c fun x hx => by
      rcases mem_insert.mp hx with rfl | hx'; exact hc0; rw [mem_singleton.mp hx']; exact hcu
    have hsc := hno_better c3 f' hc3 hbal hf'
    have hex_le : ∀ x : Pt, excess f' x ≤ excess f x := fun x => by
      dsimp only [excess]; rw [ac_setSome f e0 c hfe x]; omega
    have hex_v0 : excess f' v0 + 1 = excess f v0 := by
      dsimp only [excess]; rw [ac_setSome f e0 c hfe v0, if_pos (mem_insert_self _ _)]; omega
    have hsum_ex : (∑ x : Pt, (excess f' x : ℤ)) + 1 ≤ ∑ x : Pt, (excess f x : ℤ) := by
      have h1 : (∑ x ∈ univ.erase v0, (excess f' x : ℤ)) ≤ ∑ x ∈ univ.erase v0, (excess f x : ℤ) :=
        sum_le_sum fun x _ => Int.ofNat_le.mpr (hex_le x)
      have hs1 := add_sum_erase univ (fun x => (excess f' x : ℤ)) (mem_univ v0)
      have hs2 := add_sum_erase univ (fun x => (excess f x : ℤ)) (mem_univ v0)
      omega
    have habs : absCount L2 f' = absCount L2 f + 1 := absCount_setSome f e0 c hfe
    dsimp only [score] at hsc; omega
  -- Move 2: every absorbed edge has at least one crit endpoint!
  have hMove2 : ∀ e : ↑L2, (f e).isSome → ∃ x ∈ e.1, crit x := by
    intro e hs; by_contra hno; push Not at hno
    let f' := Function.update f e none
    have hf' : ValidF K L2 c3 f' := validF_setNone hf e
    have hsc := hno_better c3 f' hc3 hbal hf'
    have hex_eq : ∀ x : Pt, excess f' x = excess f x := fun x => by
      dsimp only [excess]; rw [ac_setNone f e hs x]
      by_cases hx : x ∈ e.1
      · rw [if_pos hx]
        have hacx : 1 ≤ ac L2 f x := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hx, hs⟩⟩
        have := hno x hx; dsimp only [crit] at this; omega
      · rw [if_neg hx]; omega
    have hsum_eq : ∑ x : Pt, (excess f' x : ℤ) = ∑ x : Pt, (excess f x : ℤ) :=
      sum_congr rfl fun x _ => by rw [hex_eq x]
    have habs_pos : 1 ≤ absCount L2 f := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
    have habs : absCount L2 f' = absCount L2 f - 1 := absCount_setNone f e hs
    dsimp only [score] at hsc; omega
  -- Move 3 & Move 4: for unabsorbed {v0, u}, c ∉ usedCols v0, and absorbed e = {u, z} with f e = some c:
  -- crit z AND usedCols u ∪ usedCols z = univ!
  have hMove34 : ∀ (u z : Pt) (he0 : ({v0, u} : Blk) ∈ L2), f ⟨_, he0⟩ = none →
      ∀ (c : Fin 7), c ∉ usedCols K L2 c3 f v0 →
      ∀ (he : ({u, z} : Blk) ∈ L2), f ⟨_, he⟩ = some c →
      crit z ∧ usedCols K L2 c3 f u ∪ usedCols K L2 c3 f z = univ := by
    intro u z he0 hfe0 c hc0 he hfe
    let e0 : ↑L2 := ⟨{v0, u}, he0⟩
    let ez : ↑L2 := ⟨{u, z}, he⟩
    have hne : e0 ≠ ez := fun h => by
      have h1 : f e0 = none := hfe0; have h2 : f ez = some c := hfe
      rw [h] at h1; rw [h2] at h1; simp at h1
    have hzv0 : z ≠ v0 := fun h => by
      subst h; exact hc0 (mem_usedCols_iff.mpr (Or.inr ⟨ez, mem_insert_of_mem (mem_singleton_self _), hfe⟩))
    have huv0 : u ≠ v0 := fun h => by have := h2L2 _ he0; rw [h] at this; simp at this
    have huz : u ≠ z := fun h => by have := h2L2 _ he; rw [h] at this; simp at this
    have hcrit_z : crit z := by
      by_contra hnc
      let f1 := Function.update f ez none
      let f2 := Function.update f1 e0 (some c)
      have hf1 : ValidF K L2 c3 f1 := validF_setNone hf ez
      have hf2 : ValidF K L2 c3 f2 := validF_setSome hf1 e0 c fun x hx => by
        rcases mem_insert.mp hx with hxv | hx'
        · rw [hxv]; exact fun h => hc0 (usedCols_setNone_subset ez v0 h)
        · rw [mem_singleton.mp hx']; exact not_mem_usedCols_setNone_self hf ez c hfe u (mem_insert_self _ _)
      have hsc := hno_better c3 f2 hc3 hbal hf2
      have hf1_e0 : f1 e0 = none := by dsimp only [f1]; rw [Function.update_of_ne hne]; exact hfe0
      have hs_ez : (f ez).isSome := by simp [ez, hfe]
      have hac_f2 : ∀ x : Pt, ac L2 f2 x = ac L2 f x - (if x ∈ ez.1 then 1 else 0) + (if x ∈ e0.1 then 1 else 0) :=
        fun x => by dsimp only [f2, f1]; rw [ac_setSome _ e0 c hf1_e0 x, ac_setNone f ez hs_ez x]
      have hex_le : ∀ x : Pt, excess f2 x ≤ excess f x := fun x => by
        dsimp only [excess]; rw [hac_f2 x]
        by_cases hxz : x = z
        · rw [hxz, if_pos (mem_insert_of_mem (mem_singleton_self _))]
          have hacz : 1 ≤ ac L2 f z := card_pos.mpr ⟨ez, mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem (mem_singleton_self _), hs_ez⟩⟩
          dsimp only [crit] at hnc; omega
        · by_cases hxu : x = u
          · rw [hxu]
            have h1 : u ∈ ez.1 := mem_insert_self _ _
            have h2 : u ∈ e0.1 := mem_insert_of_mem (mem_singleton_self _)
            have hacu : 1 ≤ ac L2 f u := card_pos.mpr ⟨ez, mem_filter.mpr ⟨mem_univ _, h1, hs_ez⟩⟩
            rw [if_pos h1, if_pos h2]; omega
          · have hnot : x ∉ ez.1 := by simp [ez, hxu, hxz]
            rw [if_neg hnot]; omega
      have hex_v0 : excess f2 v0 + 1 = excess f v0 := by
        dsimp only [excess]; rw [hac_f2 v0, if_neg (by simp [ez, huv0.symm, hzv0.symm]), if_pos (mem_insert_self _ _)]; omega
      have hsum_ex : (∑ x : Pt, (excess f2 x : ℤ)) + 1 ≤ ∑ x : Pt, (excess f x : ℤ) := by
        have h1 : (∑ x ∈ univ.erase v0, (excess f2 x : ℤ)) ≤ ∑ x ∈ univ.erase v0, (excess f x : ℤ) :=
          sum_le_sum fun x _ => Int.ofNat_le.mpr (hex_le x)
        have hs1 := add_sum_erase univ (fun x => (excess f2 x : ℤ)) (mem_univ v0)
        have hs2 := add_sum_erase univ (fun x => (excess f x : ℤ)) (mem_univ v0)
        omega
      have habs_pos : 1 ≤ absCount L2 f := card_pos.mpr ⟨ez, mem_filter.mpr ⟨mem_univ _, hs_ez⟩⟩
      have habs : absCount L2 f2 = absCount L2 f := by
        dsimp only [f2, f1]; rw [absCount_setSome _ e0 c hf1_e0, absCount_setNone f ez hs_ez]; omega
      dsimp only [score] at hsc; omega
    refine ⟨hcrit_z, ?_⟩
    by_contra hne_u
    have hlt : (usedCols K L2 c3 f u ∪ usedCols K L2 c3 f z).card < (univ : Finset (Fin 7)).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hne_u⟩)
    obtain ⟨d, hd_not⟩ : ∃ d : Fin 7, d ∉ usedCols K L2 c3 f u ∪ usedCols K L2 c3 f z := by
      have hne_s : (univ \ (usedCols K L2 c3 f u ∪ usedCols K L2 c3 f z)).Nonempty :=
        card_pos.mp (by rw [card_sdiff_of_subset (subset_univ _)]; omega)
      obtain ⟨d, hd⟩ := hne_s; exact ⟨d, (mem_sdiff.mp hd).2⟩
    have hdu : d ∉ usedCols K L2 c3 f u := fun h => hd_not (mem_union.mpr (Or.inl h))
    have hdz : d ∉ usedCols K L2 c3 f z := fun h => hd_not (mem_union.mpr (Or.inr h))
    have hdc : d ≠ c := fun h => hdu (h ▸ mem_usedCols_iff.mpr (Or.inr ⟨ez, mem_insert_self _ _, hfe⟩))
    let f1 := Function.update f ez none
    let f2 := Function.update f1 ez (some d)
    let f3 := Function.update f2 e0 (some c)
    have hf1 : ValidF K L2 c3 f1 := validF_setNone hf ez
    have hf2 : ValidF K L2 c3 f2 := validF_setSome hf1 ez d fun x hx => by
      rcases mem_insert.mp hx with hxu | hx'
      · rw [hxu]; exact fun h => hdu (usedCols_setNone_subset ez u h)
      · rw [mem_singleton.mp hx']; exact fun h => hdz (usedCols_setNone_subset ez z h)
    have hf3 : ValidF K L2 c3 f3 := validF_setSome hf2 e0 c fun x hx => by
      rcases mem_insert.mp hx with hxv | hx'
      · rw [hxv]; intro h
        rcases mem_usedCols_iff.mp h with hT | ⟨e', hv0e', hfe'⟩
        · exact hc0 (mem_usedCols_iff.mpr (Or.inl hT))
        · by_cases he' : e' = ez
          · subst he'; simp [f2] at hfe'; exact hdc hfe'
          · dsimp only [f2] at hfe'; rw [Function.update_of_ne he'] at hfe'
            dsimp only [f1] at hfe'; rw [Function.update_of_ne he'] at hfe'
            exact hc0 (mem_usedCols_iff.mpr (Or.inr ⟨e', hv0e', hfe'⟩))
      · rw [mem_singleton.mp hx']; intro h
        rcases mem_usedCols_iff.mp h with hT | ⟨e', hue', hfe'⟩
        · exact not_mem_usedCols_setNone_self hf ez c hfe u (mem_insert_self _ _) (mem_usedCols_iff.mpr (Or.inl hT))
        · by_cases he' : e' = ez
          · subst he'; simp [f2] at hfe'; exact hdc hfe'
          · dsimp only [f2] at hfe'; rw [Function.update_of_ne he'] at hfe'
            exact not_mem_usedCols_setNone_self hf ez c hfe u (mem_insert_self _ _) (mem_usedCols_iff.mpr (Or.inr ⟨e', hue', hfe'⟩))
    have hsc := hno_better c3 f3 hc3 hbal hf3
    have hf1_ez : f1 ez = none := Function.update_self ez none f
    have hf2_e0 : f2 e0 = none := by
      dsimp only [f2, f1]; rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact hfe0
    have hs_ez : (f ez).isSome := by simp [ez, hfe]
    have hac_f2 : ∀ x : Pt, ac L2 f2 x = ac L2 f x := fun x => by
      dsimp only [f2, f1]; rw [ac_setSome _ ez d hf1_ez x, ac_setNone f ez hs_ez x]
      by_cases hx : x ∈ ez.1
      · have hpos : 1 ≤ ac L2 f x := card_pos.mpr ⟨ez, mem_filter.mpr ⟨mem_univ _, hx, hs_ez⟩⟩
        rw [if_pos hx]; omega
      · rw [if_neg hx]; omega
    have hac_f3 : ∀ x : Pt, ac L2 f3 x = ac L2 f x + if x ∈ e0.1 then 1 else 0 := fun x => by
      dsimp only [f3]; rw [ac_setSome f2 e0 c hf2_e0 x, hac_f2 x]
    have hex_le : ∀ x : Pt, excess f3 x ≤ excess f x := fun x => by
      dsimp only [excess]; rw [hac_f3 x]; omega
    have hex_v0 : excess f3 v0 + 1 = excess f v0 := by
      dsimp only [excess]; rw [hac_f3 v0, if_pos (mem_insert_self _ _)]; omega
    have hsum_ex : (∑ x : Pt, (excess f3 x : ℤ)) + 1 ≤ ∑ x : Pt, (excess f x : ℤ) := by
      have h1 : (∑ x ∈ univ.erase v0, (excess f3 x : ℤ)) ≤ ∑ x ∈ univ.erase v0, (excess f x : ℤ) :=
        sum_le_sum fun x _ => Int.ofNat_le.mpr (hex_le x)
      have hs1 := add_sum_erase univ (fun x => (excess f3 x : ℤ)) (mem_univ v0)
      have hs2 := add_sum_erase univ (fun x => (excess f x : ℤ)) (mem_univ v0)
      omega
    have habs_pos : 1 ≤ absCount L2 f := card_pos.mpr ⟨ez, mem_filter.mpr ⟨mem_univ _, hs_ez⟩⟩
    have habs : absCount L2 f3 = absCount L2 f + 1 := by
      dsimp only [f3, f2, f1]
      rw [absCount_setSome _ e0 c hf2_e0, absCount_setSome _ ez d hf1_ez, absCount_setNone f ez hs_ez]; omega
    dsimp only [score] at hsc; omega
  -- Now determine v0's exact parameters: td v0 = 2, (pd v0, ac v0) ∈ {(7,0), (6,0), (7,1)}!
  have hv0_params : td K v0 = 2 ∧ pd L2 v0 ≤ 7 ∧
      ((pd L2 v0 = 7 ∧ ac L2 f v0 = 0) ∨ (pd L2 v0 = 6 ∧ ac L2 f v0 = 0) ∨ (pd L2 v0 = 7 ∧ ac L2 f v0 = 1)) := by
    have hb := hbud v0; have ht := htd2 v0
    have hac_le : ac L2 f v0 ≤ pd L2 v0 := card_le_card_of_injOn (fun e : ↑L2 => e.1)
      (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2.1⟩) (fun _ _ _ _ h => Subtype.ext h)
    omega
  -- Extract the 2 triples T5, T6 through v0 and their distinct colors c5, c6
  obtain ⟨T5, T6, hT5_ne_T6, hKv0_eq⟩ := card_eq_two.mp hv0_params.1
  have hT5_in : T5 ∈ K.filter fun a => v0 ∈ a := by rw [hKv0_eq]; exact mem_insert_self T5 {T6}
  have hT6_in : T6 ∈ K.filter fun a => v0 ∈ a := by rw [hKv0_eq]; exact mem_insert_of_mem (mem_singleton_self T6)
  have hT5K : T5 ∈ K := (mem_filter.mp hT5_in).1
  have hT5v0 : v0 ∈ T5 := (mem_filter.mp hT5_in).2
  have hT6K : T6 ∈ K := (mem_filter.mp hT6_in).1
  have hT6v0 : v0 ∈ T6 := (mem_filter.mp hT6_in).2
  let c5 : Fin 7 := c3 ⟨T5, hT5K⟩
  let c6 : Fin 7 := c3 ⟨T6, hT6K⟩
  have hc5_ne_c6 : c5 ≠ c6 := hc3 ⟨T5, hT5K⟩ ⟨T6, hT6K⟩ (fun h => hT5_ne_T6 (congrArg Subtype.val h))
    ⟨v0, mem_inter.mpr ⟨hT5v0, hT6v0⟩⟩
  let R5 : Finset Pt := T5.erase v0
  let R6 : Finset Pt := T6.erase v0
  have hR5_card : R5.card = 2 := by rw [card_erase_of_mem hT5v0, h3 T5 hT5K]
  have hR6_card : R6.card = 2 := by rw [card_erase_of_mem hT6v0, h3 T6 hT6K]
  have hd56 : Disjoint R5 R6 := by
    rw [disjoint_left]; intro x hx5 hx6
    have hv0_ne : x ≠ v0 := (mem_erase.mp hx5).1
    have hsub : ({v0, x} : Blk) ⊆ T5 ∩ T6 := by
      intro y hy; rcases mem_insert.mp hy with rfl | hy'
      · exact mem_inter.mpr ⟨hT5v0, hT6v0⟩
      · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨(mem_erase.mp hx5).2, (mem_erase.mp hx6).2⟩
    have hle1 := hlin T5 hT5K T6 hT6K hT5_ne_T6
    have hge2 : 2 ≤ (T5 ∩ T6).card := (card_pair hv0_ne.symm) ▸ card_le_card hsub
    omega
  -- Per-color counting helpers
  let tCol : Fin 7 → Pt → ℕ := fun γ x => if γ ∈ tCols K c3 x then 1 else 0
  let aCol : Fin 7 → Pt → ℕ := fun γ x => if γ ∈ pCols L2 f x then 1 else 0
  let mCol : Fin 7 → ℕ := fun γ => (univ.filter fun A : ↑K => c3 A = γ).card
  have hta_le1 : ∀ γ x, tCol γ x + aCol γ x ≤ 1 := fun γ x => by
    dsimp only [tCol, aCol]; split_ifs with h1 h2
    · exact absurd h2 (disjoint_left.mp (disjoint_tCols_pCols hf x) h1)
    · decide
    · decide
    · decide
  have hsum_tCol : ∀ γ : Fin 7, ∑ x : Pt, tCol γ x = 3 * mCol γ := fun γ => by
    have h1 : ∀ x : Pt, tCol γ x = (univ.filter fun A : ↑K => x ∈ A.1 ∧ c3 A = γ).card := fun x => by
      dsimp only [tCol]; split_ifs with h
      · obtain ⟨A, hxA, hAc⟩ := mem_tCols_iff.mp h
        have heq : (univ.filter fun B : ↑K => x ∈ B.1 ∧ c3 B = γ) = {A} := by
          ext B; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨hxB, hBc⟩; by_contra hne
            exact hc3 B A hne ⟨x, mem_inter.mpr ⟨hxB, hxA⟩⟩ (hBc.trans hAc.symm)
          · rintro rfl; exact ⟨hxA, hAc⟩
        rw [heq, card_singleton]
      · symm; rw [card_eq_zero, filter_eq_empty_iff]; intro A _ ⟨hxA, hAc⟩
        exact h (mem_tCols_iff.mpr ⟨A, hxA, hAc⟩)
    calc ∑ x : Pt, tCol γ x
        = ∑ x : Pt, ∑ A : ↑K, if x ∈ A.1 ∧ c3 A = γ then 1 else 0 := sum_congr rfl fun x _ => by rw [h1 x, ← card_filter]
      _ = ∑ A : ↑K, ∑ x : Pt, if x ∈ A.1 ∧ c3 A = γ then 1 else 0 := sum_comm
      _ = ∑ A : ↑K, if c3 A = γ then 3 else 0 := sum_congr rfl fun A _ => by
          by_cases hc : c3 A = γ
          · rw [if_pos hc]; simp only [hc, and_true, ← card_filter]
            have : (univ.filter fun x : Pt => x ∈ A.1) = A.1 := by ext x; simp
            rw [this, h3 A.1 A.2]
          · rw [if_neg hc]; simp [hc]
      _ = 3 * mCol γ := by dsimp only [mCol]; rw [sum_ite, sum_const, sum_const_zero, add_zero, smul_eq_mul, mul_comm]
  have hmCol_le3 : ∀ γ : Fin 7, tCol γ v0 = 0 → mCol γ ≤ 3 := fun γ h0 => by
    have hsum := hsum_tCol γ
    have hs := add_sum_erase univ (fun x => tCol γ x) (mem_univ v0)
    have hle11 : ∑ x ∈ univ.erase v0, tCol γ x ≤ 11 := by
      calc _ ≤ ∑ _ ∈ univ.erase v0, 1 := sum_le_sum fun x _ => by dsimp only [tCol]; split_ifs <;> omega
        _ = 11 := by rw [sum_const, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]; decide
    omega
  have hmCol_le4 : ∀ γ : Fin 7, mCol γ ≤ 4 := fun γ => by
    have hsum := hsum_tCol γ
    have hle12 : ∑ x : Pt, tCol γ x ≤ 12 := by
      calc _ ≤ ∑ _ : Pt, 1 := sum_le_sum fun x _ => by dsimp only [tCol]; split_ifs <;> omega
        _ = 12 := by rw [sum_const, card_univ, Fintype.card_fin]; decide
    omega
  have hsum_mCol : ∑ γ : Fin 7, mCol γ = K.card := by
    have : ∑ γ : Fin 7, mCol γ = (univ : Finset ↑K).card := by
      dsimp only [mCol]; rw [← card_biUnion]
      · congr 1; ext A; simp
      · intro c1 _ c2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro A h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [this, card_univ, Fintype.card_coe]
  -- Exact aCol parity + Move 2 crit lower bound
  have hsum_aCol : ∀ γ : Fin 7,
      let eγ := (univ.filter fun e : ↑L2 => f e = some γ).card
      (∑ x : Pt, aCol γ x = 2 * eγ) ∧ (eγ ≤ ∑ x : Pt, if crit x then aCol γ x else 0) := by
    intro γ; dsimp only
    have h1 : ∀ x : Pt, aCol γ x = (univ.filter fun e : ↑L2 => x ∈ e.1 ∧ f e = some γ).card := fun x => by
      dsimp only [aCol]; split_ifs with h
      · obtain ⟨e, hxe, hfe⟩ := mem_pCols_iff.mp h
        have heq : (univ.filter fun e' : ↑L2 => x ∈ e'.1 ∧ f e' = some γ) = {e} := by
          ext e'; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨hxe', hfe'⟩; by_contra hne
            exact disjoint_left.mp (hf.1 e' e hne γ hfe' hfe) hxe' hxe
          · rintro rfl; exact ⟨hxe, hfe⟩
        rw [heq, card_singleton]
      · symm; rw [card_eq_zero, filter_eq_empty_iff]; intro e _ ⟨hxe, hfe⟩
        exact h (mem_pCols_iff.mpr ⟨e, hxe, hfe⟩)
    refine ⟨?_, ?_⟩
    · calc ∑ x : Pt, aCol γ x
          = ∑ x : Pt, ∑ e : ↑L2, if x ∈ e.1 ∧ f e = some γ then 1 else 0 := sum_congr rfl fun x _ => by rw [h1 x, ← card_filter]
        _ = ∑ e : ↑L2, ∑ x : Pt, if x ∈ e.1 ∧ f e = some γ then 1 else 0 := sum_comm
        _ = ∑ e : ↑L2, if f e = some γ then 2 else 0 := sum_congr rfl fun e _ => by
            by_cases hc : f e = some γ
            · rw [if_pos hc]; simp only [hc, and_true, ← card_filter]
              have : (univ.filter fun x : Pt => x ∈ e.1) = e.1 := by ext x; simp
              rw [this, h2L2 e.1 e.2]
            · rw [if_neg hc]; simp [hc]
        _ = 2 * (univ.filter fun e : ↑L2 => f e = some γ).card := by
            rw [sum_ite, sum_const, sum_const_zero, add_zero, smul_eq_mul, mul_comm]
    · have hle : (univ.filter fun e : ↑L2 => f e = some γ).card ≤
          (univ.filter fun x : Pt => crit x ∧ aCol γ x = 1).card := by
        refine card_le_card_of_injOn (fun e => if h : (f e).isSome then (hMove2 e h).choose else v0) ?_ ?_
        · intro e he
          have hfe : f e = some γ := (mem_filter.mp he).2
          have hs : (f e).isSome := by simp [hfe]
          simp only [dif_pos hs]
          obtain ⟨hx_e, hx_crit⟩ := (hMove2 e hs).choose_spec
          refine mem_filter.mpr ⟨mem_univ _, hx_crit, ?_⟩
          dsimp only [aCol]; rw [if_pos (mem_pCols_iff.mpr ⟨e, hx_e, hfe⟩)]
        · intro e1 h1' e2 h2' heq
          have hf1' : f e1 = some γ := (mem_filter.mp h1').2
          have hf2' : f e2 = some γ := (mem_filter.mp h2').2
          have hs1 : (f e1).isSome := by simp [hf1']
          have hs2 : (f e2).isSome := by simp [hf2']
          simp only [dif_pos hs1, dif_pos hs2] at heq
          have hx1 := (hMove2 e1 hs1).choose_spec.1
          have hx2 := (hMove2 e2 hs2).choose_spec.1
          by_contra hne
          exact disjoint_left.mp (hf.1 e1 e2 hne γ hf1' hf2') hx1 (heq ▸ hx2)
      have hrhs : (univ.filter fun x : Pt => crit x ∧ aCol γ x = 1).card =
          ∑ x : Pt, if crit x then aCol γ x else 0 := by
        rw [card_filter]; refine sum_congr rfl fun x _ => ?_
        dsimp only [aCol]; by_cases h1 : crit x <;> by_cases h2 : γ ∈ pCols L2 f x <;> simp [h1, h2]
      omega
  -- Linearity bounds on R5 and R6: any color γ ≠ c5 has ∑_{R5} tCol γ ≤ mCol γ (and ≤ mCol γ - 1 if v0 ∈ some γ-triple)
  have htCol_R5_le : ∀ γ : Fin 7, γ ≠ c5 → ∑ r ∈ R5, tCol γ r ≤ mCol γ - tCol γ v0 := fun γ hne => by
    have hinj : (R5.filter fun r => γ ∈ tCols K c3 r).card ≤ (univ.filter fun A : ↑K => c3 A = γ ∧ v0 ∉ A.1).card := by
      refine card_le_card_of_injOn (fun r => if h : γ ∈ tCols K c3 r then (mem_tCols_iff.mp h).choose else ⟨T5, hT5K⟩) ?_ ?_
      · intro r hr
        obtain ⟨hrR5, hγr⟩ := mem_filter.mp hr
        simp only [dif_pos hγr]
        set A := (mem_tCols_iff.mp hγr).choose
        obtain ⟨hrA, hAc⟩ := (mem_tCols_iff.mp hγr).choose_spec
        refine mem_filter.mpr ⟨mem_univ _, hAc, fun hv0A => ?_⟩
        have hAT5 : A.1 ≠ T5 := fun h => hne (hAc.symm.trans (congrArg c3 (Subtype.ext h)))
        have hr_ne : r ≠ v0 := (mem_erase.mp hrR5).1
        have hsub : ({v0, r} : Blk) ⊆ A.1 ∩ T5 := by
          intro y hy; rcases mem_insert.mp hy with rfl | hy'
          · exact mem_inter.mpr ⟨hv0A, hT5v0⟩
          · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hrA, (mem_erase.mp hrR5).2⟩
        have hle1 := hlin A.1 A.2 T5 hT5K hAT5
        have hge2 : 2 ≤ (A.1 ∩ T5).card := (card_pair hr_ne.symm) ▸ card_le_card hsub
        omega
      · intro r1 h1' r2 h2' heq
        obtain ⟨hr1, hγ1⟩ := mem_filter.mp h1'; obtain ⟨hr2, hγ2⟩ := mem_filter.mp h2'
        simp only [dif_pos hγ1, dif_pos hγ2] at heq
        set A := (mem_tCols_iff.mp hγ1).choose
        have hr1A : r1 ∈ A.1 := (mem_tCols_iff.mp hγ1).choose_spec.1
        have hr2A : r2 ∈ A.1 := heq ▸ (mem_tCols_iff.mp hγ2).choose_spec.1
        have hAc : c3 A = γ := (mem_tCols_iff.mp hγ1).choose_spec.2
        have hAT5 : A.1 ≠ T5 := fun h => hne (hAc.symm.trans (congrArg c3 (Subtype.ext h)))
        by_contra hr12
        have hsub : ({r1, r2} : Blk) ⊆ A.1 ∩ T5 := by
          intro y hy; rcases mem_insert.mp hy with rfl | hy'
          · exact mem_inter.mpr ⟨hr1A, (mem_erase.mp hr1).2⟩
          · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hr2A, (mem_erase.mp hr2).2⟩
        have hle1 := hlin A.1 A.2 T5 hT5K hAT5
        have hge2 : 2 ≤ (A.1 ∩ T5).card := (card_pair hr12) ▸ card_le_card hsub
        omega
    have hsum_eq : ∑ r ∈ R5, tCol γ r = (R5.filter fun r => γ ∈ tCols K c3 r).card := by
      dsimp only [tCol]; rw [← card_filter]
    have hpart := card_filter_add_card_filter_not (s := univ.filter fun A : ↑K => c3 A = γ) (p := fun A => v0 ∈ A.1)
    have h1 : ((univ.filter fun A : ↑K => c3 A = γ).filter fun A => v0 ∈ A.1).card = tCol γ v0 := by
      dsimp only [tCol]; split_ifs with h
      · obtain ⟨A, hv0A, hAc⟩ := mem_tCols_iff.mp h
        have heq : ((univ.filter fun B : ↑K => c3 B = γ).filter fun B => v0 ∈ B.1) = {A} := by
          ext B; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨hBc, hv0B⟩; by_contra hne'
            exact hc3 B A hne' ⟨v0, mem_inter.mpr ⟨hv0B, hv0A⟩⟩ (hBc.trans hAc.symm)
          · rintro rfl; exact ⟨hAc, hv0A⟩
        rw [heq, card_singleton]
      · rw [card_eq_zero, filter_eq_empty_iff]; intro A hA hv0A
        exact h (mem_tCols_iff.mpr ⟨A, hv0A, (mem_filter.mp hA).2⟩)
    have h2 : ((univ.filter fun A : ↑K => c3 A = γ).filter fun A => v0 ∉ A.1).card =
        (univ.filter fun A : ↑K => c3 A = γ ∧ v0 ∉ A.1).card := by
      congr 1; ext A; simp [mem_filter]
    change _ + _ = mCol γ at hpart
    omega
  have htCol_R6_le : ∀ γ : Fin 7, γ ≠ c6 → ∑ r ∈ R6, tCol γ r ≤ mCol γ - tCol γ v0 := fun γ hne => by
    have hinj : (R6.filter fun r => γ ∈ tCols K c3 r).card ≤ (univ.filter fun A : ↑K => c3 A = γ ∧ v0 ∉ A.1).card := by
      refine card_le_card_of_injOn (fun r => if h : γ ∈ tCols K c3 r then (mem_tCols_iff.mp h).choose else ⟨T6, hT6K⟩) ?_ ?_
      · intro r hr
        obtain ⟨hrR6, hγr⟩ := mem_filter.mp hr
        simp only [dif_pos hγr]
        set A := (mem_tCols_iff.mp hγr).choose
        obtain ⟨hrA, hAc⟩ := (mem_tCols_iff.mp hγr).choose_spec
        refine mem_filter.mpr ⟨mem_univ _, hAc, fun hv0A => ?_⟩
        have hAT6 : A.1 ≠ T6 := fun h => hne (hAc.symm.trans (congrArg c3 (Subtype.ext h)))
        have hr_ne : r ≠ v0 := (mem_erase.mp hrR6).1
        have hsub : ({v0, r} : Blk) ⊆ A.1 ∩ T6 := by
          intro y hy; rcases mem_insert.mp hy with rfl | hy'
          · exact mem_inter.mpr ⟨hv0A, hT6v0⟩
          · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hrA, (mem_erase.mp hrR6).2⟩
        have hle1 := hlin A.1 A.2 T6 hT6K hAT6
        have hge2 : 2 ≤ (A.1 ∩ T6).card := (card_pair hr_ne.symm) ▸ card_le_card hsub
        omega
      · intro r1 h1' r2 h2' heq
        obtain ⟨hr1, hγ1⟩ := mem_filter.mp h1'; obtain ⟨hr2, hγ2⟩ := mem_filter.mp h2'
        simp only [dif_pos hγ1, dif_pos hγ2] at heq
        set A := (mem_tCols_iff.mp hγ1).choose
        have hr1A : r1 ∈ A.1 := (mem_tCols_iff.mp hγ1).choose_spec.1
        have hr2A : r2 ∈ A.1 := heq ▸ (mem_tCols_iff.mp hγ2).choose_spec.1
        have hAc : c3 A = γ := (mem_tCols_iff.mp hγ1).choose_spec.2
        have hAT6 : A.1 ≠ T6 := fun h => hne (hAc.symm.trans (congrArg c3 (Subtype.ext h)))
        by_contra hr12
        have hsub : ({r1, r2} : Blk) ⊆ A.1 ∩ T6 := by
          intro y hy; rcases mem_insert.mp hy with rfl | hy'
          · exact mem_inter.mpr ⟨hr1A, (mem_erase.mp hr1).2⟩
          · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hr2A, (mem_erase.mp hr2).2⟩
        have hle1 := hlin A.1 A.2 T6 hT6K hAT6
        have hge2 : 2 ≤ (A.1 ∩ T6).card := (card_pair hr12) ▸ card_le_card hsub
        omega
    have hsum_eq : ∑ r ∈ R6, tCol γ r = (R6.filter fun r => γ ∈ tCols K c3 r).card := by
      dsimp only [tCol]; rw [← card_filter]
    have hpart := card_filter_add_card_filter_not (s := univ.filter fun A : ↑K => c3 A = γ) (p := fun A => v0 ∈ A.1)
    have h1 : ((univ.filter fun A : ↑K => c3 A = γ).filter fun A => v0 ∈ A.1).card = tCol γ v0 := by
      dsimp only [tCol]; split_ifs with h
      · obtain ⟨A, hv0A, hAc⟩ := mem_tCols_iff.mp h
        have heq : ((univ.filter fun B : ↑K => c3 B = γ).filter fun B => v0 ∈ B.1) = {A} := by
          ext B; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨hBc, hv0B⟩; by_contra hne'
            exact hc3 B A hne' ⟨v0, mem_inter.mpr ⟨hv0B, hv0A⟩⟩ (hBc.trans hAc.symm)
          · rintro rfl; exact ⟨hAc, hv0A⟩
        rw [heq, card_singleton]
      · rw [card_eq_zero, filter_eq_empty_iff]; intro A hA hv0A
        exact h (mem_tCols_iff.mpr ⟨A, hv0A, (mem_filter.mp hA).2⟩)
    have h2 : ((univ.filter fun A : ↑K => c3 A = γ).filter fun A => v0 ∉ A.1).card =
        (univ.filter fun A : ↑K => c3 A = γ ∧ v0 ∉ A.1).card := by
      congr 1; ext A; simp [mem_filter]
    change _ + _ = mCol γ at hpart
    omega
  -- Key `td = 5` full-coverage lemma: if `{v0, v} ∈ L2` and `td K v = 5`, then every `y ∉ {v0, v}` shares a triple with `v`!
  have htd5_covers : ∀ v : Pt, ({v0, v} : Blk) ∈ L2 → td K v = 5 →
      ∀ y : Pt, y ≠ v0 → y ≠ v → ∃ T ∈ K, v ∈ T ∧ y ∈ T := by
    intro v hev htd5 y hyv0 hyv
    have hvv0 : v ≠ v0 := fun h => by have := h2L2 _ hev; rw [h] at this; simp at this
    let Kv := K.filter fun T => v ∈ T
    have hdisj : Set.PairwiseDisjoint (Kv : Set Blk) (fun T => T.erase v) := by
      intro T1 h1 T2 h2 hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hz1 hz2
      have hzv : z ≠ v := (mem_erase.mp hz1).1
      have hsub : ({v, z} : Blk) ⊆ T1 ∩ T2 := by
        intro q hq; rcases mem_insert.mp hq with rfl | hq'
        · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
        · rw [mem_singleton.mp hq']; exact mem_inter.mpr ⟨(mem_erase.mp hz1).2, (mem_erase.mp hz2).2⟩
      have hle1 := hlin T1 (mem_filter.mp h1).1 T2 (mem_filter.mp h2).1 hne
      have hge2 : 2 ≤ (T1 ∩ T2).card := (card_pair hzv.symm) ▸ card_le_card hsub
      omega
    let Cov : Finset Pt := Kv.biUnion (fun T => T.erase v)
    have hCov_sub : Cov ⊆ (univ.erase v).erase v0 := by
      intro z hz; obtain ⟨T, hT, hzT⟩ := mem_biUnion.mp hz
      obtain ⟨hTK, hvT⟩ := mem_filter.mp hT
      obtain ⟨hzv, hzT'⟩ := mem_erase.mp hzT
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨hzv, mem_univ _⟩⟩
      intro hzv0
      have hv0T : v0 ∈ T := hzv0 ▸ hzT'
      have hsub : ({v0, v} : Blk) ⊆ {v0, v} ∩ T := fun q hq =>
        mem_inter.mpr ⟨hq, by rcases mem_insert.mp hq with rfl | hq'; exact hv0T; rw [mem_singleton.mp hq']; exact hvT⟩
      have hle1 := hL2_noK {v0, v} hev T hTK
      have hge2 : 2 ≤ ({v0, v} ∩ T).card := (h2L2 _ hev) ▸ card_le_card hsub
      omega
    have hCov_card : Cov.card = 10 := by
      rw [card_biUnion hdisj]
      calc ∑ T ∈ Kv, (T.erase v).card = ∑ _ ∈ Kv, 2 := sum_congr rfl fun T hT => by
            rw [card_erase_of_mem (mem_filter.mp hT).2, h3 T (mem_filter.mp hT).1]
        _ = 10 := by rw [sum_const, smul_eq_mul]; change td K v * 2 = 10; omega
    have hCov_eq : Cov = (univ.erase v).erase v0 :=
      eq_of_subset_of_card_le hCov_sub (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hvv0.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hCov_card])
    have hy_mem : y ∈ Cov := hCov_eq.symm ▸ mem_erase.mpr ⟨hyv0, mem_erase.mpr ⟨hyv, mem_univ _⟩⟩
    obtain ⟨T, hT, hyT⟩ := mem_biUnion.mp hy_mem
    exact ⟨T, (mem_filter.mp hT).1, (mem_filter.mp hT).2, (mem_erase.mp hyT).2⟩
  -- Key `d1` linearity lemma on `S_td5 := {v ∈ univ.erase v0 : {v0, v} ∈ L2 ∧ td K v = 5}` vs `C2 := (R5 ∪ R6).filter (crit ∧ ac ≥ 2)`!
  let S_td5 : Finset Pt := (univ.erase v0).filter fun v => ({v0, v} : Blk) ∈ L2 ∧ td K v = 5
  let C2 : Finset Pt := (R5 ∪ R6).filter fun r => crit r ∧ 2 ≤ ac L2 f r
  have hS5_disj_56 : Disjoint S_td5 (R5 ∪ R6) := by
    rw [disjoint_left]; intro v hv hr
    obtain ⟨_, hev, _⟩ := mem_filter.mp hv
    have hL2v : ∀ T ∈ K, v0 ∈ T → v ∉ T := fun T hTK hv0T hvT => by
      have hsub : ({v0, v} : Blk) ⊆ {v0, v} ∩ T := fun q hq =>
        mem_inter.mpr ⟨hq, by rcases mem_insert.mp hq with rfl | hq'; exact hv0T; rw [mem_singleton.mp hq']; exact hvT⟩
      have hle1 := hL2_noK {v0, v} hev T hTK
      have hge2 : 2 ≤ ({v0, v} ∩ T).card := (h2L2 _ hev) ▸ card_le_card hsub
      omega
    rcases mem_union.mp hr with hr5 | hr6
    · exact hL2v T5 hT5K hT5v0 (mem_erase.mp hr5).2
    · exact hL2v T6 hT6K hT6v0 (mem_erase.mp hr6).2
  have hd1_lin : (C2.Nonempty → S_td5.card ≤ 2) ∧ (2 ≤ S_td5.card → C2.card ≤ 1) := by
    -- For every r ∈ C2, there is a unique other triple T_o(r) ≠ T5, T6 through r, and S_td5 ⊆ T_o(r).erase r!
    have hTo : ∀ r ∈ C2, ∃ To ∈ K, r ∈ To ∧ v0 ∉ To ∧ S_td5 ⊆ To.erase r := fun r hr => by
      obtain ⟨hr56, hcr, _⟩ := mem_filter.mp hr
      have htdr2 : td K r = 2 := (hcrit_deg r hcr).1
      obtain ⟨Ta, Tb, hne, hKr⟩ := card_eq_two.mp htdr2
      have hv0_in_one : (T5 ∈ ({Ta, Tb} : Spc)) ∨ (T6 ∈ ({Ta, Tb} : Spc)) := by
        rcases mem_union.mp hr56 with hr5 | hr6
        · exact Or.inl (hKr ▸ mem_filter.mpr ⟨hT5K, (mem_erase.mp hr5).2⟩)
        · exact Or.inr (hKr ▸ mem_filter.mpr ⟨hT6K, (mem_erase.mp hr6).2⟩)
      have hex_other : ∃ To ∈ ({Ta, Tb} : Spc), v0 ∉ To := by
        have hnot_both : ¬ (v0 ∈ Ta ∧ v0 ∈ Tb) := fun ⟨ha, hb⟩ => by
          have ha_in : Ta ∈ K.filter fun a => r ∈ a := by rw [hKr]; exact mem_insert_self Ta {Tb}
          have hb_in : Tb ∈ K.filter fun a => r ∈ a := by rw [hKr]; exact mem_insert_of_mem (mem_singleton_self Tb)
          have haK : Ta ∈ K := (mem_filter.mp ha_in).1
          have hbK : Tb ∈ K := (mem_filter.mp hb_in).1
          have hra : r ∈ Ta := (mem_filter.mp ha_in).2
          have hrb : r ∈ Tb := (mem_filter.mp hb_in).2
          have hrne : r ≠ v0 := by rcases mem_union.mp hr56 with h | h <;> exact (mem_erase.mp h).1
          have hsub : ({v0, r} : Blk) ⊆ Ta ∩ Tb := fun q hq => by
            rcases mem_insert.mp hq with rfl | hq'; exact mem_inter.mpr ⟨ha, hb⟩
            rw [mem_singleton.mp hq']; exact mem_inter.mpr ⟨hra, hrb⟩
          have hle1 := hlin Ta haK Tb hbK hne
          have hge2 : 2 ≤ (Ta ∩ Tb).card := (card_pair hrne.symm) ▸ card_le_card hsub
          omega
        by_cases ha : v0 ∈ Ta
        · exact ⟨Tb, mem_insert_of_mem (mem_singleton_self _), fun hb => hnot_both ⟨ha, hb⟩⟩
        · exact ⟨Ta, mem_insert_self _ _, ha⟩
      obtain ⟨To, hTo_in, hv0_not⟩ := hex_other
      obtain ⟨hToK, hrTo⟩ := mem_filter.mp (hKr.symm ▸ hTo_in)
      refine ⟨To, hToK, hrTo, hv0_not, fun v hv => ?_⟩
      obtain ⟨hvv0_m, hev, htd5⟩ := mem_filter.mp hv
      have hrne : r ≠ v0 := by rcases mem_union.mp hr56 with h | h <;> exact (mem_erase.mp h).1
      have hrv : r ≠ v := fun h => disjoint_left.mp hS5_disj_56 hv (h ▸ hr56)
      obtain ⟨T, hTK, hvT, hrT⟩ := htd5_covers v hev htd5 r hrne hrv
      have hT_in : T ∈ ({Ta, Tb} : Spc) := hKr ▸ mem_filter.mpr ⟨hTK, hrT⟩
      have hTv0 : v0 ∉ T := fun hv0T => by
        have hsub : ({v0, v} : Blk) ⊆ {v0, v} ∩ T := fun q hq =>
          mem_inter.mpr ⟨hq, by rcases mem_insert.mp hq with rfl | hq'; exact hv0T; rw [mem_singleton.mp hq']; exact hvT⟩
        have hle1 := hL2_noK {v0, v} hev T hTK
        have hge2 : 2 ≤ ({v0, v} ∩ T).card := (h2L2 _ hev) ▸ card_le_card hsub
        omega
      have hT_eq_To : T = To := by
        rcases hv0_in_one with h5 | h6
        · rcases mem_insert.mp h5 with rfl | h5'
          · rcases mem_insert.mp hT_in with rfl | hT'
            · exact absurd hT5v0 hTv0
            · rcases mem_insert.mp hTo_in with rfl | hTo'
              · exact absurd hT5v0 hv0_not
              · rw [mem_singleton.mp hT', mem_singleton.mp hTo']
          · rw [← mem_singleton.mp h5'] at hT_in hTo_in
            rcases mem_insert.mp hT_in with rfl | hT'
            · rcases mem_insert.mp hTo_in with rfl | hTo'
              · rfl
              · exact absurd (mem_singleton.mp hTo' ▸ hT5v0) hv0_not
            · exact absurd (mem_singleton.mp hT' ▸ hT5v0) hTv0
        · rcases mem_insert.mp h6 with rfl | h6'
          · rcases mem_insert.mp hT_in with rfl | hT'
            · exact absurd hT6v0 hTv0
            · rcases mem_insert.mp hTo_in with rfl | hTo'
              · exact absurd hT6v0 hv0_not
              · rw [mem_singleton.mp hT', mem_singleton.mp hTo']
          · rw [← mem_singleton.mp h6'] at hT_in hTo_in
            rcases mem_insert.mp hT_in with rfl | hT'
            · rcases mem_insert.mp hTo_in with rfl | hTo'
              · rfl
              · exact absurd (mem_singleton.mp hTo' ▸ hT6v0) hv0_not
            · exact absurd (mem_singleton.mp hT' ▸ hT6v0) hTv0
      exact mem_erase.mpr ⟨hrv.symm, hT_eq_To ▸ hvT⟩
    refine ⟨fun ⟨r, hr⟩ => ?_, fun hge2 => ?_⟩
    · obtain ⟨To, hToK, hrTo, _, hsub⟩ := hTo r hr
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hrTo, h3 To hToK])
    · obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < S_td5.card)
      refine card_le_one.mpr fun r1 hr1 r2 hr2 => ?_
      obtain ⟨T1, hT1K, hr1T1, _, hsub1⟩ := hTo r1 hr1
      obtain ⟨T2, hT2K, hr2T2, _, hsub2⟩ := hTo r2 hr2
      have hT12 : T1 = T2 := by
        by_contra hne
        have hsub : ({v1, v2} : Blk) ⊆ T1 ∩ T2 := fun q hq => by
          rcases mem_insert.mp hq with rfl | hq'
          · exact mem_inter.mpr ⟨(mem_erase.mp (hsub1 hv1)).2, (mem_erase.mp (hsub2 hv1)).2⟩
          · rw [mem_singleton.mp hq']; exact mem_inter.mpr ⟨(mem_erase.mp (hsub1 hv2)).2, (mem_erase.mp (hsub2 hv2)).2⟩
        have hle1 := hlin T1 hT1K T2 hT2K hne
        have hge2' : 2 ≤ (T1 ∩ T2).card := (card_pair hv12) ▸ card_le_card hsub
        omega
      subst hT12
      have hcard_eq : T1 = {r1, v1, v2} := by
        have hsub : ({r1, v1, v2} : Blk) ⊆ T1 := by
          intro q hq; rcases mem_insert.mp hq with rfl | hq'
          · exact hr1T1
          · rcases mem_insert.mp hq' with rfl | hq''
            · exact (mem_erase.mp (hsub1 hv1)).2
            · rw [mem_singleton.mp hq'']; exact (mem_erase.mp (hsub1 hv2)).2
        have hr1_not : r1 ∉ ({v1, v2} : Blk) := fun h => by
          rcases mem_insert.mp h with rfl | h'
          · exact disjoint_left.mp hS5_disj_56 hv1 (mem_filter.mp hr1).1
          · exact disjoint_left.mp hS5_disj_56 hv2 (mem_singleton.mp h' ▸ (mem_filter.mp hr1).1)
        exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hr1_not, card_pair hv12, h3 T1 hT1K])).symm
      rw [hcard_eq] at hr2T2
      rcases mem_insert.mp hr2T2 with rfl | h'
      · rfl
      · exfalso; rcases mem_insert.mp h' with rfl | h''
        · exact disjoint_left.mp hS5_disj_56 hv1 (mem_filter.mp hr2).1
        · exact disjoint_left.mp hS5_disj_56 hv2 (mem_singleton.mp h'' ▸ (mem_filter.mp hr2).1)
  -- Unabsorbed L2-neighbors of v0: N
  let N : Finset Pt := (univ.erase v0).filter fun u => ∃ he : ({v0, u} : Blk) ∈ L2, f ⟨_, he⟩ = none
  have hN_disj_56 : Disjoint N (R5 ∪ R6) := by
    rw [disjoint_left]; intro u hu hr
    obtain ⟨_, heu, _⟩ := mem_filter.mp hu
    have hL2u : ∀ T ∈ K, v0 ∈ T → u ∉ T := fun T hTK hv0T huT => by
      have hsub : ({v0, u} : Blk) ⊆ {v0, u} ∩ T := fun q hq =>
        mem_inter.mpr ⟨hq, by rcases mem_insert.mp hq with rfl | hq'; exact hv0T; rw [mem_singleton.mp hq']; exact huT⟩
      have hle1 := hL2_noK {v0, u} heu T hTK
      have hge2 : 2 ≤ ({v0, u} ∩ T).card := (h2L2 _ heu) ▸ card_le_card hsub
      omega
    rcases mem_union.mp hr with hr5 | hr6
    · exact hL2u T5 hT5K hT5v0 (mem_erase.mp hr5).2
    · exact hL2u T6 hT6K hT6v0 (mem_erase.mp hr6).2
  have hN_card : N.card = pd L2 v0 - ac L2 f v0 := by
    have hbij : N.card = (univ.filter fun e : ↑L2 => v0 ∈ e.1 ∧ f e = none).card :=
      card_bij (fun u hu => ⟨{v0, u}, (mem_filter.mp hu).2.choose⟩)
        (fun u hu => mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _, (mem_filter.mp hu).2.choose_spec⟩)
        (fun u1 h1 u2 h2 heq => by
          have hset : ({v0, u1} : Blk) = {v0, u2} := congrArg Subtype.val heq
          have hu1ne : u1 ≠ v0 := (mem_erase.mp (mem_filter.mp h1).1).1
          have hin : u1 ∈ ({v0, u2} : Blk) := hset ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hin with h | h; exact absurd h hu1ne; exact mem_singleton.mp h)
        (fun e he => by
          obtain ⟨_, hv0e, hfe⟩ := mem_filter.mp he
          obtain ⟨u, huv0, he_eq⟩ := pair_other (h2L2 _ e.2) hv0e
          have hsub : (⟨{v0, u}, he_eq ▸ e.2⟩ : ↑L2) = e := Subtype.ext he_eq.symm
          exact ⟨u, mem_filter.mpr ⟨mem_erase.mpr ⟨huv0, mem_univ _⟩, he_eq ▸ e.2, hsub.symm ▸ hfe⟩, hsub⟩)
    have htot : (univ.filter fun e : ↑L2 => v0 ∈ e.1).card = pd L2 v0 :=
      card_bij (fun e _ => e.1) (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (mem_filter.mp he).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩, rfl⟩)
    have hpart := card_filter_add_card_filter_not (s := univ.filter fun e : ↑L2 => v0 ∈ e.1) (p := fun e => (f e).isSome)
    have h1 : ((univ.filter fun e : ↑L2 => v0 ∈ e.1).filter fun e => (f e).isSome).card = ac L2 f v0 := by
      unfold ac; congr 1; ext e; simp [mem_filter]
    have h2 : ((univ.filter fun e : ↑L2 => v0 ∈ e.1).filter fun e => ¬(f e).isSome).card =
        (univ.filter fun e : ↑L2 => v0 ∈ e.1 ∧ f e = none).card := by
      congr 1; ext e; simp [mem_filter, Option.not_isSome_iff_eq_none]
    omega
  -- Every u ∈ N has 2*td u + 1 + ac u ≤ 11 (since {v0, u} ∈ L2 is unabsorbed)
  have hN_bud : ∀ u ∈ N, 2 * td K u + 1 + ac L2 f u ≤ 11 := fun u hu => by
    obtain ⟨_, heu, hfu⟩ := mem_filter.mp hu
    have hb := hbud u
    have hlt : ac L2 f u + 1 ≤ pd L2 u := by
      have htot : (univ.filter fun e : ↑L2 => u ∈ e.1).card = pd L2 u :=
        card_bij (fun e _ => e.1) (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun e he => ⟨⟨e, (mem_filter.mp he).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩, rfl⟩)
      have hpart := card_filter_add_card_filter_not (s := univ.filter fun e : ↑L2 => u ∈ e.1) (p := fun e => (f e).isSome)
      have h1 : ((univ.filter fun e : ↑L2 => u ∈ e.1).filter fun e => (f e).isSome).card = ac L2 f u := by
        unfold ac; congr 1; ext e; simp [mem_filter]
      have hpos : 1 ≤ ((univ.filter fun e : ↑L2 => u ∈ e.1).filter fun e => ¬(f e).isSome).card :=
        card_pos.mpr ⟨⟨{v0, u}, heu⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem (mem_singleton_self _)⟩, by simp [hfu]⟩⟩
      omega
    omega
  -- Helper: Hall / Move 2 / Move 3-4 sum inequality for F0-edges!
  -- For ANY F0 ⊆ univ \ usedCols v0 and ANY predicates PN on N, PR on R = (univ.erase v0) \ N:
  -- if every F0-edge {u, z} with u ∈ N, PN u satisfies z ∈ R ∧ crit z ∧ PR z,
  -- then ∑_{u ∈ N, PN u} pF u ≤ ∑_{z ∈ R, crit z ∧ PR z} pF z!
  have hF0_hall : ∀ (F0 : Finset (Fin 7)), Disjoint F0 (usedCols K L2 c3 f v0) →
      ∀ (PN PR : Pt → Prop),
      (∀ u ∈ N, PN u → ∀ z : Pt, ∀ c ∈ F0, ∀ he : ({u, z} : Blk) ∈ L2, f ⟨_, he⟩ = some c →
        z ∈ (univ.erase v0) \ N ∧ crit z ∧ PR z) →
      (∑ u ∈ N, if PN u then ((pCols L2 f u ∩ F0).card : ℤ) else 0) ≤
      (∑ z ∈ (univ.erase v0) \ N, if crit z ∧ PR z then ((pCols L2 f z ∩ F0).card : ℤ) else 0) := by
    intro F0 hF0_disj PN PR hcompat
    let E_F0 : Finset ↑L2 := univ.filter fun e : ↑L2 => ∃ c ∈ F0, f e = some c
    have hpF_eq : ∀ x : Pt, (pCols L2 f x ∩ F0).card = (E_F0.filter fun e => x ∈ e.1).card := fun x => by
      refine card_bij (fun c hc => (mem_pCols_iff.mp (mem_inter.mp hc).1).choose) ?_ ?_ ?_
      · intro c hc
        obtain ⟨hcp, hcF⟩ := mem_inter.mp hc
        obtain ⟨hxe, hfe⟩ := (mem_pCols_iff.mp hcp).choose_spec
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, c, hcF, hfe⟩, hxe⟩
      · intro c1 h1 c2 h2 heq
        have hf1' := (mem_pCols_iff.mp (mem_inter.mp h1).1).choose_spec.2
        have hf2' := (mem_pCols_iff.mp (mem_inter.mp h2).1).choose_spec.2
        rw [heq] at hf1'; exact Option.some.inj (hf1'.symm.trans hf2')
      · intro e he
        obtain ⟨heF, hxe⟩ := mem_filter.mp he
        obtain ⟨_, c, hcF, hfe⟩ := mem_filter.mp heF
        refine ⟨c, mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hxe, hfe⟩, hcF⟩, ?_⟩
        set e' := (mem_pCols_iff.mp (mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hxe, hfe⟩, hcF⟩ |> mem_inter.mp).1).choose
        obtain ⟨hxe', hfe'⟩ := (mem_pCols_iff.mp (mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hxe, hfe⟩, hcF⟩ |> mem_inter.mp).1).choose_spec
        by_contra hne
        exact disjoint_left.mp (hf.1 e' e hne c hfe' hfe) hxe' hxe
    have hnat : (∑ u ∈ N, if PN u then (pCols L2 f u ∩ F0).card else 0) ≤
        ∑ z ∈ (univ.erase v0) \ N, if crit z ∧ PR z then (pCols L2 f z ∩ F0).card else 0 := by
      -- Map each pair (u, e) with u ∈ N, PN u, e ∈ E_F0, u ∈ e to (z, e) where e = {u, z}
      have hlhs : ∑ u ∈ N, (if PN u then (pCols L2 f u ∩ F0).card else 0) =
          ∑ e ∈ E_F0, (N.filter fun u => PN u ∧ u ∈ e.1).card := by
        calc _ = ∑ u ∈ N, ∑ e ∈ E_F0, if PN u ∧ u ∈ e.1 then 1 else 0 := sum_congr rfl fun u _ => by
                by_cases h : PN u
                · rw [if_pos h, hpF_eq u, ← card_filter]; congr 1; ext e; simp [h]
                · rw [if_neg h]; simp [h]
          _ = ∑ e ∈ E_F0, ∑ u ∈ N, if PN u ∧ u ∈ e.1 then 1 else 0 := sum_comm
          _ = _ := sum_congr rfl fun e _ => by rw [← card_filter]
      have hrhs : ∑ z ∈ (univ.erase v0) \ N, (if crit z ∧ PR z then (pCols L2 f z ∩ F0).card else 0) =
          ∑ e ∈ E_F0, (((univ.erase v0) \ N).filter fun z => (crit z ∧ PR z) ∧ z ∈ e.1).card := by
        calc _ = ∑ z ∈ (univ.erase v0) \ N, ∑ e ∈ E_F0, if (crit z ∧ PR z) ∧ z ∈ e.1 then 1 else 0 := sum_congr rfl fun z _ => by
                by_cases h : crit z ∧ PR z
                · rw [if_pos h, hpF_eq z, ← card_filter]; congr 1; ext e; simp [h]
                · rw [if_neg h]; simp [h]
          _ = ∑ e ∈ E_F0, ∑ z ∈ (univ.erase v0) \ N, if (crit z ∧ PR z) ∧ z ∈ e.1 then 1 else 0 := sum_comm
          _ = _ := sum_congr rfl fun e _ => by rw [← card_filter]
      rw [hlhs, hrhs]
      refine sum_le_sum fun e he => ?_
      obtain ⟨_, c, hcF, hfe⟩ := mem_filter.mp he
      by_cases hne_u : (N.filter fun u => PN u ∧ u ∈ e.1).Nonempty
      · obtain ⟨u, hu⟩ := hne_u
        obtain ⟨huN, hPNu, hue⟩ := mem_filter.mp hu
        obtain ⟨z, hzu, he_eq⟩ := pair_other (h2L2 _ e.2) hue
        have hsub : (⟨{u, z}, he_eq ▸ e.2⟩ : ↑L2) = e := Subtype.ext he_eq.symm
        obtain ⟨hzR, hz_crit, hz_PR⟩ := hcompat u huN hPNu z c hcF (he_eq ▸ e.2) (hsub.symm ▸ hfe)
        have hz_notN : z ∉ N := (mem_sdiff.mp hzR).2
        have hle1 : (N.filter fun u' => PN u' ∧ u' ∈ e.1).card ≤ 1 := by
          refine card_le_one.mpr fun u1 h1 u2 h2 => ?_
          have hu1e : u1 ∈ ({u, z} : Blk) := he_eq ▸ (mem_filter.mp h1).2.2
          have hu2e : u2 ∈ ({u, z} : Blk) := he_eq ▸ (mem_filter.mp h2).2.2
          rcases mem_insert.mp hu1e with rfl | h1'
          · rcases mem_insert.mp hu2e with rfl | h2'; rfl; exact absurd (mem_singleton.mp h2' ▸ (mem_filter.mp h2).1) hz_notN
          · exact absurd (mem_singleton.mp h1' ▸ (mem_filter.mp h1).1) hz_notN
        have hge1 : 1 ≤ (((univ.erase v0) \ N).filter fun z' => (crit z' ∧ PR z') ∧ z' ∈ e.1).card :=
          card_pos.mpr ⟨z, mem_filter.mpr ⟨hzR, ⟨hz_crit, hz_PR⟩, he_eq ▸ mem_insert_of_mem (mem_singleton_self _)⟩⟩
        omega
      · rw [not_nonempty_iff_eq_empty.mp hne_u, card_empty]; exact Nat.zero_le _
    have hc1 : ∑ u ∈ N, (if PN u then ((pCols L2 f u ∩ F0).card : ℤ) else 0) =
        ((∑ u ∈ N, if PN u then (pCols L2 f u ∩ F0).card else 0 : ℕ) : ℤ) := by
      push_cast; exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
    have hc2 : ∑ z ∈ (univ.erase v0) \ N, (if crit z ∧ PR z then ((pCols L2 f z ∩ F0).card : ℤ) else 0) =
        ((∑ z ∈ (univ.erase v0) \ N, if crit z ∧ PR z then (pCols L2 f z ∩ F0).card else 0 : ℕ) : ℤ) := by
      push_cast; exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
    rw [hc1, hc2]; exact Int.ofNat_le.mpr hnat
  -- Also general Move 2 sum for F0-edges: ∑_{u ∈ N} pF u + ∑_{z ∈ R, ¬crit z} pF z ≤ ∑_{z ∈ R, crit z} pF z!
  have hF0_pm0 : ∀ (F0 : Finset (Fin 7)), Disjoint F0 (usedCols K L2 c3 f v0) →
      (∀ u ∈ N, ¬ crit u) →
      (∑ u ∈ N, ((pCols L2 f u ∩ F0).card : ℤ)) +
      (∑ z ∈ (univ.erase v0) \ N, if ¬ crit z then ((pCols L2 f z ∩ F0).card : ℤ) else -((pCols L2 f z ∩ F0).card : ℤ)) ≤ 0 := by
    intro F0 hF0_disj hN_not_crit
    let E_F0 : Finset ↑L2 := univ.filter fun e : ↑L2 => ∃ c ∈ F0, f e = some c
    have hv0_not : ∀ e ∈ E_F0, v0 ∉ e.1 := fun e he hv0e => by
      obtain ⟨_, c, hcF, hfe⟩ := mem_filter.mp he
      exact disjoint_left.mp hF0_disj hcF (mem_usedCols_iff.mpr (Or.inr ⟨e, hv0e, hfe⟩))
    have hpF_eq : ∀ x : Pt, (pCols L2 f x ∩ F0).card = (E_F0.filter fun e => x ∈ e.1).card := fun x => by
      refine card_bij (fun c hc => (mem_pCols_iff.mp (mem_inter.mp hc).1).choose) ?_ ?_ ?_
      · intro c hc; obtain ⟨hcp, hcF⟩ := mem_inter.mp hc; obtain ⟨hxe, hfe⟩ := (mem_pCols_iff.mp hcp).choose_spec
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, c, hcF, hfe⟩, hxe⟩
      · intro c1 h1 c2 h2 heq
        have hf1' := (mem_pCols_iff.mp (mem_inter.mp h1).1).choose_spec.2
        have hf2' := (mem_pCols_iff.mp (mem_inter.mp h2).1).choose_spec.2
        rw [heq] at hf1'; exact Option.some.inj (hf1'.symm.trans hf2')
      · intro e he; obtain ⟨heF, hxe⟩ := mem_filter.mp he; obtain ⟨_, c, hcF, hfe⟩ := mem_filter.mp heF
        refine ⟨c, mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hxe, hfe⟩, hcF⟩, ?_⟩
        set e' := (mem_pCols_iff.mp (mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hxe, hfe⟩, hcF⟩ |> mem_inter.mp).1).choose
        obtain ⟨hxe', hfe'⟩ := (mem_pCols_iff.mp (mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hxe, hfe⟩, hcF⟩ |> mem_inter.mp).1).choose_spec
        by_contra hne; exact disjoint_left.mp (hf.1 e' e hne c hfe' hfe) hxe' hxe
    have hnat : (∑ x ∈ univ.erase v0, if ¬ crit x then (pCols L2 f x ∩ F0).card else 0) ≤
        ∑ x ∈ univ.erase v0, if crit x then (pCols L2 f x ∩ F0).card else 0 := by
      have hlhs : ∑ x ∈ univ.erase v0, (if ¬ crit x then (pCols L2 f x ∩ F0).card else 0) =
          ∑ e ∈ E_F0, ((univ.erase v0).filter fun x => ¬ crit x ∧ x ∈ e.1).card := by
        calc _ = ∑ x ∈ univ.erase v0, ∑ e ∈ E_F0, if ¬ crit x ∧ x ∈ e.1 then 1 else 0 := sum_congr rfl fun x _ => by
                by_cases h : ¬ crit x
                · rw [if_pos h, hpF_eq x, ← card_filter]; congr 1; ext e; simp [h]
                · rw [if_neg h]; simp [h]
          _ = ∑ e ∈ E_F0, ∑ x ∈ univ.erase v0, if ¬ crit x ∧ x ∈ e.1 then 1 else 0 := sum_comm
          _ = _ := sum_congr rfl fun e _ => by rw [← card_filter]
      have hrhs : ∑ x ∈ univ.erase v0, (if crit x then (pCols L2 f x ∩ F0).card else 0) =
          ∑ e ∈ E_F0, ((univ.erase v0).filter fun x => crit x ∧ x ∈ e.1).card := by
        calc _ = ∑ x ∈ univ.erase v0, ∑ e ∈ E_F0, if crit x ∧ x ∈ e.1 then 1 else 0 := sum_congr rfl fun x _ => by
                by_cases h : crit x
                · rw [if_pos h, hpF_eq x, ← card_filter]; congr 1; ext e; simp [h]
                · rw [if_neg h]; simp [h]
          _ = ∑ e ∈ E_F0, ∑ x ∈ univ.erase v0, if crit x ∧ x ∈ e.1 then 1 else 0 := sum_comm
          _ = _ := sum_congr rfl fun e _ => by rw [← card_filter]
      rw [hlhs, hrhs]; refine sum_le_sum fun e he => ?_
      obtain ⟨_, c, _, hfe⟩ := mem_filter.mp he
      obtain ⟨x, hxe, hxc⟩ := hMove2 e (by simp [hfe])
      have hxv0 : x ≠ v0 := fun h => hv0_not e he (h ▸ hxe)
      have hge1 : 1 ≤ ((univ.erase v0).filter fun z => crit z ∧ z ∈ e.1).card :=
        card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hxv0, mem_univ _⟩, hxc, hxe⟩⟩
      have hsum2 : ((univ.erase v0).filter fun z => ¬ crit z ∧ z ∈ e.1).card +
          ((univ.erase v0).filter fun z => crit z ∧ z ∈ e.1).card ≤ 2 := by
        have hdisj : Disjoint ((univ.erase v0).filter fun z => ¬ crit z ∧ z ∈ e.1)
            ((univ.erase v0).filter fun z => crit z ∧ z ∈ e.1) := by
          rw [disjoint_left]; intro z h1 h2; exact (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
        rw [← card_union_of_disjoint hdisj]
        refine (card_le_card fun z hz => ?_).trans (le_of_eq (h2L2 e.1 e.2))
        rcases mem_union.mp hz with h | h <;> exact (mem_filter.mp h).2.2
      omega
    have hsplit : (∑ u ∈ N, ((pCols L2 f u ∩ F0).card : ℤ)) +
        (∑ z ∈ (univ.erase v0) \ N, if ¬ crit z then ((pCols L2 f z ∩ F0).card : ℤ) else -((pCols L2 f z ∩ F0).card : ℤ)) =
        ((∑ x ∈ univ.erase v0, if ¬ crit x then (pCols L2 f x ∩ F0).card else 0 : ℕ) : ℤ) -
        ((∑ x ∈ univ.erase v0, if crit x then (pCols L2 f x ∩ F0).card else 0 : ℕ) : ℤ) := by
      have hNsub : N ⊆ univ.erase v0 := filter_subset _ _
      have hun := union_sdiff_of_subset hNsub
      have hdisj : Disjoint N ((univ.erase v0) \ N) := disjoint_sdiff_self_right
      have hN_eq : ∑ u ∈ N, ((pCols L2 f u ∩ F0).card : ℤ) =
          ∑ u ∈ N, if ¬ crit u then ((pCols L2 f u ∩ F0).card : ℤ) else -((pCols L2 f u ∩ F0).card : ℤ) :=
        sum_congr rfl fun u hu => by rw [if_pos (hN_not_crit u hu)]
      rw [hN_eq, ← sum_union hdisj, hun]
      push_cast; rw [← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by by_cases h : crit x <;> simp [h]
    rw [hsplit]; omega
  -- Now split into the 3 exact cases: (7, 0), (6, 0), (7, 1)!
  rcases hv0_params.2.2 with ⟨hpd7, hac0⟩ | ⟨hpd6, hac0⟩ | ⟨hpd7, hac1⟩
  · -- ==================== CASE (7, 0) ====================
    have hN7 : N.card = 7 := by omega
    have hU_eq : N ∪ (R5 ∪ R6) = univ.erase v0 := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x hx; rcases mem_union.mp hx with h | h
        · exact (mem_filter.mp h).1
        · rcases mem_union.mp h with h5 | h6
          · exact mem_erase.mpr ⟨(mem_erase.mp h5).1, mem_univ _⟩
          · exact mem_erase.mpr ⟨(mem_erase.mp h6).1, mem_univ _⟩
      · rw [card_union_of_disjoint hN_disj_56, card_union_of_disjoint hd56, hN7, hR5_card, hR6_card,
            card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]
    have hv0_used : usedCols K L2 c3 f v0 = {c5, c6} := by
      ext c; simp only [mem_usedCols_iff, mem_insert, mem_singleton]
      constructor
      · rintro (⟨A, hv0A, rfl⟩ | ⟨e, hv0e, hfe⟩)
        · have hA : A.1 ∈ ({T5, T6} : Spc) := hKv0_eq ▸ mem_filter.mpr ⟨A.2, hv0A⟩
          rcases mem_insert.mp hA with h | h
          · exact Or.inl (congrArg c3 (Subtype.ext h))
          · exact Or.inr (congrArg c3 (Subtype.ext (mem_singleton.mp h)))
        · exfalso; have hpos : 1 ≤ ac L2 f v0 := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hv0e, by simp [hfe]⟩⟩; omega
      · rintro (rfl | rfl)
        · exact Or.inl ⟨⟨T5, hT5K⟩, hT5v0, rfl⟩
        · exact Or.inl ⟨⟨T6, hT6K⟩, hT6v0, rfl⟩
    let F0 : Finset (Fin 7) := univ \ {c5, c6}
    have hF0_card : F0.card = 5 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hc5_ne_c6]
    have hF0_disj : Disjoint F0 (usedCols K L2 c3 f v0) := by rw [hv0_used]; exact disjoint_sdiff_self_left
    let tdF : Pt → ℕ := fun x => (tCols K c3 x ∩ F0).card
    let pF : Pt → ℕ := fun x => (pCols L2 f x ∩ F0).card
    let critN : Pt → ℕ := fun x => if crit x then 1 else 0
    have htd_split : ∀ x : Pt, tdF x + tCol c5 x + tCol c6 x = td K x := fun x => by
      rw [← card_tCols hc3 x]
      have hpart := card_inter_add_card_sdiff (tCols K c3 x) F0
      have hsdiff : tCols K c3 x \ F0 = tCols K c3 x ∩ {c5, c6} := by ext c; simp only [F0, mem_sdiff, mem_inter, mem_univ, true_and, not_not]
      rw [hsdiff] at hpart
      have h56 : (tCols K c3 x ∩ {c5, c6}).card = tCol c5 x + tCol c6 x := by
        have h1 : (tCols K c3 x ∩ {c5, c6}).card = ∑ γ ∈ ({c5, c6} : Finset (Fin 7)), tCol γ x := by
          dsimp only [tCol]; rw [← card_filter]; congr 1; ext γ; simp only [mem_inter, mem_filter]; exact and_comm
        rw [h1, sum_pair hc5_ne_c6]
      dsimp only [tdF]; omega
    have hac_split : ∀ x : Pt, pF x + aCol c5 x + aCol c6 x = ac L2 f x := fun x => by
      rw [← card_pCols hf x]
      have hpart := card_inter_add_card_sdiff (pCols L2 f x) F0
      have hsdiff : pCols L2 f x \ F0 = pCols L2 f x ∩ {c5, c6} := by ext c; simp only [F0, mem_sdiff, mem_inter, mem_univ, true_and, not_not]
      rw [hsdiff] at hpart
      have h56 : (pCols L2 f x ∩ {c5, c6}).card = aCol c5 x + aCol c6 x := by
        have h1 : (pCols L2 f x ∩ {c5, c6}).card = ∑ γ ∈ ({c5, c6} : Finset (Fin 7)), aCol γ x := by
          dsimp only [aCol]; rw [← card_filter]; congr 1; ext γ; simp only [mem_inter, mem_filter]; exact and_comm
        rw [h1, sum_pair hc5_ne_c6]
      dsimp only [pF]; omega
    have hF0_N : ∀ u ∈ N, tdF u + pF u = 5 := fun u hu => by
      obtain ⟨_, heu, hfu⟩ := mem_filter.mp hu
      have hsub : F0 ⊆ usedCols K L2 c3 f u := fun c hc => hMove1 u heu hfu c (disjoint_left.mp hF0_disj hc)
      have hinter : usedCols K L2 c3 f u ∩ F0 = F0 := inter_eq_right.mpr hsub
      have hdisj_u : Disjoint (tCols K c3 u ∩ F0) (pCols L2 f u ∩ F0) :=
        (disjoint_tCols_pCols hf u).mono inter_subset_left inter_subset_left
      have hun_u : (tCols K c3 u ∩ F0) ∪ (pCols L2 f u ∩ F0) = F0 := by
        rw [← union_inter_distrib_right]; exact hinter
      have hc := card_union_of_disjoint hdisj_u; rw [hun_u, hF0_card] at hc; exact hc.symm
    have hF0_all : ∀ x : Pt, tdF x + pF x ≤ 5 := fun x => by
      have hdisj_x : Disjoint (tCols K c3 x ∩ F0) (pCols L2 f x ∩ F0) :=
        (disjoint_tCols_pCols hf x).mono inter_subset_left inter_subset_left
      have hsub : (tCols K c3 x ∩ F0) ∪ (pCols L2 f x ∩ F0) ⊆ F0 := union_subset inter_subset_right inter_subset_right
      calc tdF x + pF x = ((tCols K c3 x ∩ F0) ∪ (pCols L2 f x ∩ F0)).card := (card_union_of_disjoint hdisj_x).symm
        _ ≤ F0.card := card_le_card hsub
        _ = 5 := hF0_card
    have hN_not_crit : ∀ u ∈ N, ¬ crit u := fun u hu hc => by
      have h1 := hcrit_deg u hc; have h2 := hF0_N u hu; have h3' := htd_split u; have h4' := hac_split u; omega
    -- Color counts mF, m5, m6
    let mF : ℕ := ∑ γ ∈ F0, mCol γ
    let m5 : ℕ := mCol c5
    let m6 : ℕ := mCol c6
    have hm_sum : mF + m5 + m6 = K.card := by
      have h1 : (univ : Finset (Fin 7)) = F0 ∪ {c5, c6} := by ext c; simp only [F0, mem_univ, mem_union, mem_sdiff, true_and, true_iff]; exact (em _).symm
      have hdisj : Disjoint F0 {c5, c6} := disjoint_sdiff_self_left
      rw [← hsum_mCol, h1, sum_union hdisj, sum_pair hc5_ne_c6]; dsimp only [mF, m5, m6]; ring
    have hm5_ge1 : 1 ≤ m5 := card_pos.mpr ⟨⟨T5, hT5K⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hm6_ge1 : 1 ≤ m6 := card_pos.mpr ⟨⟨T6, hT6K⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hbal70 : (if mF > 10 then 1 else 0) + (if m5 > 2 then 1 else 0) + (if m6 > 2 then 1 else 0) ≤ 1 := by
      obtain ⟨γ0, hγ0⟩ := hbal
      have hle2 : ∀ γ ≠ γ0, mCol γ ≤ 2 := fun γ h => hγ0 γ h
      have hF0_le : γ0 ∉ F0 → mF ≤ 10 := fun hnot => by
        calc mF = ∑ γ ∈ F0, mCol γ := rfl
          _ ≤ ∑ _ ∈ F0, 2 := sum_le_sum fun γ hγ => hle2 γ (fun h => hnot (h ▸ hγ))
          _ = 10 := by rw [sum_const, hF0_card]; decide
      by_cases h5 : γ0 = c5
      · subst h5; have := hF0_le (by simp [F0]); have := hle2 c6 hc5_ne_c6.symm; split_ifs <;> omega
      · by_cases h6 : γ0 = c6
        · subst h6; have := hF0_le (by simp [F0]); have := hle2 c5 hc5_ne_c6; split_ifs <;> omega
        · have := hle2 c5 (Ne.symm h5); have := hle2 c6 (Ne.symm h6); split_ifs <;> omega
    have hmF_lt12 : mF < 12 := by
      obtain ⟨γ0, hγ0⟩ := hbal
      by_cases h0 : γ0 ∈ F0
      · have hs := add_sum_erase F0 mCol h0
        have h0_le3 : mCol γ0 ≤ 3 := hmCol_le3 γ0 (by
          dsimp only [tCol]; rw [if_neg]; intro h; exact disjoint_left.mp hF0_disj h0 (mem_usedCols_iff.mpr (Or.inl (mem_tCols_iff.mp h))))
        have hrest : ∑ γ ∈ F0.erase γ0, mCol γ ≤ 8 := by
          calc _ ≤ ∑ _ ∈ F0.erase γ0, 2 := sum_le_sum fun γ hγ => hγ0 γ (mem_erase.mp hγ).1
            _ = 8 := by rw [sum_const, card_erase_of_mem h0, hF0_card]; decide
        dsimp only [mF]; omega
      · have : mF ≤ 10 := calc mF ≤ ∑ _ ∈ F0, 2 := sum_le_sum fun γ hγ => hγ0 γ (fun h => h0 (h ▸ hγ))
          _ = 10 := by rw [sum_const, hF0_card]; decide
        omega
    -- S_td5 = N.filter (td K = 5) in (7, 0) since every L2-neighbor of v0 is in N!
    have hS_td5_eq : S_td5 = N.filter fun u => td K u = 5 := by
      ext u; simp only [S_td5, N, mem_filter]
      constructor
      · rintro ⟨hu, he, htd5⟩
        have hfn : f ⟨{v0, u}, he⟩ = none := by
          by_contra hne; have hpos : 1 ≤ ac L2 f v0 := card_pos.mpr ⟨⟨{v0, u}, he⟩, mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _, Option.isSome_iff_ne_none.mpr hne⟩⟩; omega
        exact ⟨⟨hu, he, hfn⟩, htd5⟩
      · rintro ⟨⟨hu, he, _⟩, htd5⟩; exact ⟨hu, he, htd5⟩
    let dm : ℕ := if S_td5.card ≤ 1 then 0 else if S_td5.card = 2 then 1 else 2
    have hdm_lt3 : dm < 3 := by dsimp only [dm]; split_ifs <;> omega
    -- Invoke farkas70_contra!
    apply farkas70_contra N R5 R6 hN7 hR5_card hR6_card
      (disjoint_union_right.mp hN_disj_56).1 (disjoint_union_right.mp hN_disj_56).2 hd56
      tdF pF (tCol c5) (aCol c5) (tCol c6) (aCol c6) critN
      dm mF m5 m6 hdm_lt3 hmF_lt12 hm5_ge1 (hmCol_le4 c5) hm6_ge1 (hmCol_le4 c6)
      (by omega) (by omega) hbal70
    · -- hvalid
      intro gi S hS v hv
      have hd := hdeg_all v; have hts := htd_split v; have has := hac_split v
      have h51 := hta_le1 c5 v; have h61 := hta_le1 c6 v; have hF5 := hF0_all v
      have ht5_le1 : tCol c5 v ≤ 1 := by dsimp only [tCol]; split_ifs <;> omega
      have ha5_le1 : aCol c5 v ≤ 1 := by dsimp only [aCol]; split_ifs <;> omega
      have ht6_le1 : tCol c6 v ≤ 1 := by dsimp only [tCol]; split_ifs <;> omega
      have ha6_le1 : aCol c6 v ≤ 1 := by dsimp only [aCol]; split_ifs <;> omega
      have hcr_le1 : critN v ≤ 1 := by dsimp only [critN]; split_ifs <;> omega
      have hgi0_N : gi = 0 → v ∈ N := fun h => by rcases hS with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩; exact hv; omega; omega
      have hgi1_R5 : gi = 1 → v ∈ R5 := fun h => by rcases hS with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩; omega; exact hv; omega
      have hgi2_R6 : gi = 2 → v ∈ R6 := fun h => by rcases hS with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩; omega; omega; exact hv
      refine ⟨by omega, by omega, fun h => hF0_N v (hgi0_N h), hF5,
        ht5_le1, ha5_le1, h51, fun h => ?_, ht6_le1, ha6_le1, h61, fun h => ?_,
        by omega, by omega, by omega, by omega, fun h => by have := hN_bud v (hgi0_N h); omega,
        hcr_le1, fun h => ?_, fun h1 h2 h3' hdm2 => ?_⟩
      · have hv5 : v ∈ T5 := (mem_erase.mp (hgi1_R5 h)).2
        have ht5 : tCol c5 v = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T5, hT5K⟩, hv5, rfl⟩)]
        omega
      · have hv6 : v ∈ T6 := (mem_erase.mp (hgi2_R6 h)).2
        have ht6 : tCol c6 v = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T6, hT6K⟩, hv6, rfl⟩)]
        omega
      · have hcr : crit v := by by_contra hc; simp [critN, hc] at h
        have := hcrit_deg v hcr; omega
      · have hcr : crit v := by by_contra hc; simp [critN, hc] at h1
        have hv56 : v ∈ R5 ∪ R6 := by
          rcases hS with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact absurd rfl h2
          · exact mem_union_left _ hv
          · exact mem_union_right _ hv
        have hC2_ne : C2.Nonempty := ⟨v, mem_filter.mpr ⟨hv56, hcr, by omega⟩⟩
        have hle2 := hd1_lin.1 hC2_ne
        dsimp only [dm] at hdm2; split_ifs at hdm2 <;> omega
    · -- heq_tdF
      rw [hU_eq]
      have h0 : tdF v0 = 0 := by
        dsimp only [tdF]; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
        exact absurd (mem_union_left _ (mem_inter.mp hc).1) (disjoint_left.mp hF0_disj (mem_inter.mp hc).2)
      have hsum_all : ∑ x : Pt, tdF x = 3 * mF := by
        calc ∑ x : Pt, tdF x = ∑ x : Pt, ∑ γ ∈ F0, tCol γ x := sum_congr rfl fun x _ => by
              dsimp only [tdF, tCol]; rw [← card_filter]; congr 1; ext γ; simp only [mem_inter, mem_filter]; exact and_comm
          _ = ∑ γ ∈ F0, ∑ x : Pt, tCol γ x := sum_comm
          _ = ∑ γ ∈ F0, 3 * mCol γ := sum_congr rfl fun γ _ => hsum_tCol γ
          _ = 3 * mF := by rw [← mul_sum]
      have hs := add_sum_erase univ tdF (mem_univ v0)
      convert (by omega : ∑ x ∈ univ.erase v0, tdF x = 3 * mF)
    · -- heq_t5
      rw [hU_eq]; have hs := add_sum_erase univ (tCol c5) (mem_univ v0)
      have h0 : tCol c5 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T5, hT5K⟩, hT5v0, rfl⟩)]
      have hsum := hsum_tCol c5
      convert (by dsimp only [m5]; omega : ∑ x ∈ univ.erase v0, tCol c5 x = 3 * m5 - 1)
    · -- heq_t6
      rw [hU_eq]; have hs := add_sum_erase univ (tCol c6) (mem_univ v0)
      have h0 : tCol c6 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T6, hT6K⟩, hT6v0, rfl⟩)]
      have hsum := hsum_tCol c6
      convert (by dsimp only [m6]; omega : ∑ x ∈ univ.erase v0, tCol c6 x = 3 * m6 - 1)
    · -- hub_is5
      have heq : ∑ v ∈ N, (if tdF v + tCol c5 v + tCol c6 v = 5 then (1 : ℤ) else 0) = (S_td5.card : ℤ) := by
        rw [hS_td5_eq, ← sum_boole]; exact sum_congr rfl fun v _ => by rw [htd_split v]
      rw [heq]; have hle7 : S_td5.card ≤ 7 := by rw [hS_td5_eq]; exact (card_filter_le _ _).trans (by omega)
      by_cases h1 : S_td5.card ≤ 1; { simp only [dm, if_pos h1, ↓reduceIte]; omega }; { by_cases h2 : S_td5.card = 2; { simp only [dm, if_neg h1, if_pos h2, one_ne_zero, ↓reduceIte]; omega }; { simp only [dm, if_neg h1, if_neg h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]; omega } }
    · -- hub_c2
      have heq : ∑ v ∈ R5 ∪ R6, (if critN v = 1 ∧ 2 ≤ pF v + aCol c5 v + aCol c6 v then (1 : ℤ) else 0) = (C2.card : ℤ) := by
        dsimp only [C2]; rw [← sum_boole]; refine sum_congr rfl fun v _ => ?_
        rw [hac_split v]; dsimp only [critN]; by_cases h1 : crit v <;> by_cases h2 : 2 ≤ ac L2 f v <;> simp [h1, h2]
      rw [heq]
      have hle4 : C2.card ≤ 4 := (card_filter_le _ _).trans (by rw [card_union_of_disjoint hd56, hR5_card, hR6_card])
      by_cases h1 : S_td5.card ≤ 1
      · simp only [dm, if_pos h1, ↓reduceIte]; omega
      · by_cases h2 : S_td5.card = 2
        · simp only [dm, if_neg h1, if_pos h2, one_ne_zero, ↓reduceIte]
          have := hd1_lin.2 (by omega); omega
        · simp only [dm, if_neg h1, if_neg h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
          have h0' : C2 = ∅ := by by_contra hne; have := hd1_lin.1 (nonempty_iff_ne_empty.mpr hne); omega
          rw [h0', card_empty]; decide
    · -- hub_t6R5
      have h := htCol_R5_le c6 hc5_ne_c6.symm
      have h0 : tCol c6 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T6, hT6K⟩, hT6v0, rfl⟩)]
      rw [h0] at h
      have hle : (∑ r ∈ R5, (tCol c6 r : ℤ)) ≤ (m6 : ℤ) - 1 := by
        rw [← Nat.cast_sum]; dsimp only [m6] at hm6_ge1 ⊢; omega
      convert hle
    · -- hub_t5R6
      have h := htCol_R6_le c5 hc5_ne_c6
      have h0 : tCol c5 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T5, hT5K⟩, hT5v0, rfl⟩)]
      rw [h0] at h
      have hle : (∑ r ∈ R6, (tCol c5 r : ℤ)) ≤ (m5 : ℤ) - 1 := by
        rw [← Nat.cast_sum]; dsimp only [m5] at hm5_ge1 ⊢; omega
      convert hle
    · -- hub_a5
      rw [hU_eq]
      obtain ⟨hsum, hle⟩ := hsum_aCol c5
      have h0 : aCol c5 v0 = 0 := by
        dsimp only [aCol]; rw [if_neg]; intro h; have := hta_le1 c5 v0
        have ht5 : tCol c5 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T5, hT5K⟩, hT5v0, rfl⟩)]
        have ha5 : aCol c5 v0 = 1 := by dsimp only [aCol]; rw [if_pos h]
        omega
      have hs1 := add_sum_erase univ (aCol c5) (mem_univ v0)
      have hs2 := add_sum_erase univ (fun x => if crit x then aCol c5 x else 0) (mem_univ v0)
      have h0' : (if crit v0 then aCol c5 v0 else 0) = 0 := by rw [h0]; simp
      rw [sum_sub_distrib, ← mul_sum]
      have he1 : ∑ v ∈ univ.erase v0, (aCol c5 v : ℤ) = ((∑ v ∈ univ.erase v0, aCol c5 v : ℕ) : ℤ) := by push_cast; rfl
      have he2 : ∑ v ∈ univ.erase v0, (if critN v = 1 then (aCol c5 v : ℤ) else 0) =
          ((∑ v ∈ univ.erase v0, if crit v then aCol c5 v else 0 : ℕ) : ℤ) := by
        push_cast; refine sum_congr rfl fun v _ => ?_; dsimp only [critN]; by_cases hc : crit v <;> simp [hc]
      have hineq : (∑ v ∈ univ.erase v0, (aCol c5 v : ℤ)) - 2 * ∑ v ∈ univ.erase v0, (if critN v = 1 then (aCol c5 v : ℤ) else 0) ≤ 0 := by
        rw [he1, he2]; omega
      convert hineq
    · -- hub_a6
      rw [hU_eq]
      obtain ⟨hsum, hle⟩ := hsum_aCol c6
      have h0 : aCol c6 v0 = 0 := by
        dsimp only [aCol]; rw [if_neg]; intro h; have := hta_le1 c6 v0
        have ht6 : tCol c6 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T6, hT6K⟩, hT6v0, rfl⟩)]
        have ha6 : aCol c6 v0 = 1 := by dsimp only [aCol]; rw [if_pos h]
        omega
      have hs1 := add_sum_erase univ (aCol c6) (mem_univ v0)
      have hs2 := add_sum_erase univ (fun x => if crit x then aCol c6 x else 0) (mem_univ v0)
      have h0' : (if crit v0 then aCol c6 v0 else 0) = 0 := by rw [h0]; simp
      rw [sum_sub_distrib, ← mul_sum]
      have he1 : ∑ v ∈ univ.erase v0, (aCol c6 v : ℤ) = ((∑ v ∈ univ.erase v0, aCol c6 v : ℕ) : ℤ) := by push_cast; rfl
      have he2 : ∑ v ∈ univ.erase v0, (if critN v = 1 then (aCol c6 v : ℤ) else 0) =
          ((∑ v ∈ univ.erase v0, if crit v then aCol c6 v else 0 : ℕ) : ℤ) := by
        push_cast; refine sum_congr rfl fun v _ => ?_; dsimp only [critN]; by_cases hc : crit v <;> simp [hc]
      have hineq : (∑ v ∈ univ.erase v0, (aCol c6 v : ℤ)) - 2 * ∑ v ∈ univ.erase v0, (if critN v = 1 then (aCol c6 v : ℤ) else 0) ≤ 0 := by
        rw [he1, he2]; omega
      convert hineq
    · -- hub_pm0
      have hR_eq : R5 ∪ R6 = (univ.erase v0) \ N := by
        rw [← hU_eq, union_sdiff_cancel_left hN_disj_56]
      rw [hR_eq]
      have h := hF0_pm0 F0 hF0_disj hN_not_crit
      dsimp only [pF]; convert h using 2; refine sum_congr rfl fun z _ => ?_; dsimp only [critN]; by_cases hc : crit z <;> simp [hc]
    · -- hub_h5
      have hR_eq : R5 ∪ R6 = (univ.erase v0) \ N := by rw [← hU_eq, union_sdiff_cancel_left hN_disj_56]
      rw [hR_eq]
      have h := hF0_hall F0 hF0_disj (fun u => tCol c5 u + aCol c5 u = 0) (fun z => tCol c5 z + aCol c5 z = 1) (by
        intro u hu h0 z c hcF he hfe
        obtain ⟨_, he0, hfe0⟩ := mem_filter.mp hu
        obtain ⟨hcz, hU⟩ := hMove34 u z he0 hfe0 c (disjoint_left.mp hF0_disj hcF) he hfe
        have hzv0 : z ≠ v0 := fun h => by
          subst h; exact disjoint_left.mp hF0_disj hcF (mem_usedCols_iff.mpr (Or.inr ⟨⟨_, he⟩, mem_insert_of_mem (mem_singleton_self _), hfe⟩))
        have hz_notN : z ∉ N := fun h => hN_not_crit z h hcz
        have hc5_notu : c5 ∉ usedCols K L2 c3 f u := by
          dsimp only [tCol, aCol] at h0; intro hm; rcases mem_union.mp hm with h1 | h2; { simp [h1] at h0 }; { simp [h2] at h0 }
        have hc5_z : c5 ∈ usedCols K L2 c3 f z := by
          have : c5 ∈ usedCols K L2 c3 f u ∪ usedCols K L2 c3 f z := hU ▸ mem_univ c5
          exact (mem_union.mp this).resolve_left hc5_notu
        have h5z : tCol c5 z + aCol c5 z = 1 := by
          have hle1 := hta_le1 c5 z; dsimp only [tCol, aCol] at hle1 ⊢
          rcases mem_union.mp hc5_z with h1 | h2; { simp [h1] at hle1 ⊢; omega }; { simp [h2] at hle1 ⊢; omega }
        exact ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzv0, mem_univ _⟩, hz_notN⟩, hcz, h5z⟩)
      have hneg : ∑ z ∈ (univ.erase v0) \ N, (if critN z = 1 ∧ tCol c5 z + aCol c5 z = 1 then -(pF z : ℤ) else 0) =
          -(∑ z ∈ (univ.erase v0) \ N, if crit z ∧ tCol c5 z + aCol c5 z = 1 then (pF z : ℤ) else 0) := by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun z _ => ?_; dsimp only [critN]; by_cases hc : crit z <;> simp [hc, apply_ite Neg.neg]
      dsimp only [pF] at hneg ⊢; rw [hneg, ← sub_eq_add_neg, sub_nonpos]; convert h
    · -- hub_h6
      have hR_eq : R5 ∪ R6 = (univ.erase v0) \ N := by rw [← hU_eq, union_sdiff_cancel_left hN_disj_56]
      rw [hR_eq]
      have h := hF0_hall F0 hF0_disj (fun u => tCol c6 u + aCol c6 u = 0) (fun z => tCol c6 z + aCol c6 z = 1) (by
        intro u hu h0 z c hcF he hfe
        obtain ⟨_, he0, hfe0⟩ := mem_filter.mp hu
        obtain ⟨hcz, hU⟩ := hMove34 u z he0 hfe0 c (disjoint_left.mp hF0_disj hcF) he hfe
        have hzv0 : z ≠ v0 := fun h => by
          subst h; exact disjoint_left.mp hF0_disj hcF (mem_usedCols_iff.mpr (Or.inr ⟨⟨_, he⟩, mem_insert_of_mem (mem_singleton_self _), hfe⟩))
        have hz_notN : z ∉ N := fun h => hN_not_crit z h hcz
        have hc6_notu : c6 ∉ usedCols K L2 c3 f u := by
          dsimp only [tCol, aCol] at h0; intro hm; rcases mem_union.mp hm with h1 | h2; { simp [h1] at h0 }; { simp [h2] at h0 }
        have hc6_z : c6 ∈ usedCols K L2 c3 f z := by
          have : c6 ∈ usedCols K L2 c3 f u ∪ usedCols K L2 c3 f z := hU ▸ mem_univ c6
          exact (mem_union.mp this).resolve_left hc6_notu
        have h6z : tCol c6 z + aCol c6 z = 1 := by
          have hle1 := hta_le1 c6 z; dsimp only [tCol, aCol] at hle1 ⊢
          rcases mem_union.mp hc6_z with h1 | h2; { simp [h1] at hle1 ⊢; omega }; { simp [h2] at hle1 ⊢; omega }
        exact ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzv0, mem_univ _⟩, hz_notN⟩, hcz, h6z⟩)
      have hneg : ∑ z ∈ (univ.erase v0) \ N, (if critN z = 1 ∧ tCol c6 z + aCol c6 z = 1 then -(pF z : ℤ) else 0) =
          -(∑ z ∈ (univ.erase v0) \ N, if crit z ∧ tCol c6 z + aCol c6 z = 1 then (pF z : ℤ) else 0) := by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun z _ => ?_; dsimp only [critN]; by_cases hc : crit z <;> simp [hc, apply_ite Neg.neg]
      dsimp only [pF] at hneg ⊢; rw [hneg, ← sub_eq_add_neg, sub_nonpos]; convert h
    · -- hub_h56
      have hR_eq : R5 ∪ R6 = (univ.erase v0) \ N := by rw [← hU_eq, union_sdiff_cancel_left hN_disj_56]
      rw [hR_eq]
      have h := hF0_hall F0 hF0_disj (fun u => tCol c5 u + aCol c5 u = 0 ∧ tCol c6 u + aCol c6 u = 0)
        (fun z => tCol c5 z + aCol c5 z = 1 ∧ tCol c6 z + aCol c6 z = 1) (by
        intro u hu ⟨h05, h06⟩ z c hcF he hfe
        obtain ⟨_, he0, hfe0⟩ := mem_filter.mp hu
        obtain ⟨hcz, hU⟩ := hMove34 u z he0 hfe0 c (disjoint_left.mp hF0_disj hcF) he hfe
        have hzv0 : z ≠ v0 := fun h => by
          subst h; exact disjoint_left.mp hF0_disj hcF (mem_usedCols_iff.mpr (Or.inr ⟨⟨_, he⟩, mem_insert_of_mem (mem_singleton_self _), hfe⟩))
        have hz_notN : z ∉ N := fun h => hN_not_crit z h hcz
        have hc5_notu : c5 ∉ usedCols K L2 c3 f u := by
          dsimp only [tCol, aCol] at h05; intro hm; rcases mem_union.mp hm with h1 | h2; { simp [h1] at h05 }; { simp [h2] at h05 }
        have hc6_notu : c6 ∉ usedCols K L2 c3 f u := by
          dsimp only [tCol, aCol] at h06; intro hm; rcases mem_union.mp hm with h1 | h2; { simp [h1] at h06 }; { simp [h2] at h06 }
        have hc5_z : c5 ∈ usedCols K L2 c3 f z := (mem_union.mp (hU ▸ mem_univ c5)).resolve_left hc5_notu
        have hc6_z : c6 ∈ usedCols K L2 c3 f z := (mem_union.mp (hU ▸ mem_univ c6)).resolve_left hc6_notu
        have h5z : tCol c5 z + aCol c5 z = 1 := by
          have hle1 := hta_le1 c5 z; dsimp only [tCol, aCol] at hle1 ⊢
          rcases mem_union.mp hc5_z with h1 | h2; { simp [h1] at hle1 ⊢; omega }; { simp [h2] at hle1 ⊢; omega }
        have h6z : tCol c6 z + aCol c6 z = 1 := by
          have hle1 := hta_le1 c6 z; dsimp only [tCol, aCol] at hle1 ⊢
          rcases mem_union.mp hc6_z with h1 | h2; { simp [h1] at hle1 ⊢; omega }; { simp [h2] at hle1 ⊢; omega }
        exact ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzv0, mem_univ _⟩, hz_notN⟩, hcz, h5z, h6z⟩)
      have hneg : ∑ z ∈ (univ.erase v0) \ N, (if critN z = 1 ∧ tCol c5 z + aCol c5 z = 1 ∧ tCol c6 z + aCol c6 z = 1 then -(pF z : ℤ) else 0) =
          -(∑ z ∈ (univ.erase v0) \ N, if crit z ∧ (tCol c5 z + aCol c5 z = 1 ∧ tCol c6 z + aCol c6 z = 1) then (pF z : ℤ) else 0) := by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun z _ => ?_; dsimp only [critN]; by_cases hc : crit z <;> simp [hc, apply_ite Neg.neg]
      dsimp only [pF] at hneg ⊢; rw [hneg, ← sub_eq_add_neg, sub_nonpos]; convert h
    · -- hub_ntd: pair bound on N (size 7, choose 2 = 21) for K' = K \ {T5, T6}
      let K' := K \ {T5, T6}
      have hK'_card : K'.card = K.card - 2 := by
        have hsub : ({T5, T6} : Spc) ⊆ K := by intro T hT; rcases mem_insert.mp hT with rfl | h'; exact hT5K; exact mem_singleton.mp h' ▸ hT6K
        rw [card_sdiff_of_subset hsub, card_pair hT5_ne_T6]
      have hpb := pair_bound_subset_loc (K' := K') sdiff_subset h3 hlin N
      rw [hN7, hK'_card] at hpb
      have htd_eq : ∀ u ∈ N, (K'.filter fun T => u ∈ T).card = td K u := fun u hu => by
        congr 1; ext T; simp only [K', mem_filter, mem_sdiff, mem_insert, mem_singleton]
        refine ⟨fun ⟨⟨hTK, _⟩, huT⟩ => ⟨hTK, huT⟩, fun ⟨hTK, huT⟩ => ⟨⟨hTK, ?_⟩, huT⟩⟩
        rintro (rfl | rfl)
        · exact disjoint_left.mp hN_disj_56 hu (mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hu).1).1, huT⟩))
        · exact disjoint_left.mp hN_disj_56 hu (mem_union_right _ (mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hu).1).1, huT⟩))
      have hs : ∑ v ∈ N, (2 * (tdF v + tCol c5 v + tCol c6 v) : ℤ) =
          ((2 * ∑ v ∈ N, (K'.filter fun T => v ∈ T).card : ℕ) : ℤ) := by
        rw [mul_sum]; push_cast; refine sum_congr rfl fun u hu => ?_; have h1 := htd_split u; have h2 := htd_eq u hu; omega
      rw [hs]; have : (7 : ℕ).choose 2 = 21 := by decide
      omega
    · -- hub_ntdF: pair bound on N (size 7, choose 2 = 21) for KF = K_F0
      let KF : Spc := (univ.filter fun A : ↑K => c3 A ∈ F0).image Subtype.val
      have hKF_sub : KF ⊆ K := by intro T hT; obtain ⟨A, _, rfl⟩ := mem_image.mp hT; exact A.2
      have hKF_card : KF.card = mF := by
        rw [card_image_of_injective _ Subtype.val_injective]
        dsimp only [mF, mCol]; rw [← card_biUnion]
        · congr 1; ext A; simp
        · intro c1 _ c2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro A h1 h2
          exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hpb := pair_bound_subset_loc (K' := KF) hKF_sub h3 hlin N
      rw [hN7, hKF_card] at hpb
      have htdF_eq : ∀ u : Pt, (KF.filter fun T => u ∈ T).card = tdF u := fun u => by
        dsimp only [tdF]
        refine (card_bij (fun c hc => (mem_tCols_iff.mp (mem_inter.mp hc).1).choose.1) ?_ ?_ ?_).symm
        · intro c hc; obtain ⟨hct, hcF⟩ := mem_inter.mp hc
          set A := (mem_tCols_iff.mp hct).choose; obtain ⟨huA, hAc⟩ := (mem_tCols_iff.mp hct).choose_spec
          exact mem_filter.mpr ⟨mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hAc.symm ▸ hcF⟩, rfl⟩, huA⟩
        · intro c1 h1 c2 h2 heq
          have h1' := (mem_tCols_iff.mp (mem_inter.mp h1).1).choose_spec.2
          have h2' := (mem_tCols_iff.mp (mem_inter.mp h2).1).choose_spec.2
          have hsub : (mem_tCols_iff.mp (mem_inter.mp h1).1).choose = (mem_tCols_iff.mp (mem_inter.mp h2).1).choose := Subtype.ext heq
          rw [hsub] at h1'; exact h1'.symm.trans h2'
        · intro T hT; obtain ⟨hTKF, huT⟩ := mem_filter.mp hT
          obtain ⟨A, hAF, rfl⟩ := mem_image.mp hTKF
          have hAcF : c3 A ∈ F0 := (mem_filter.mp hAF).2
          refine ⟨c3 A, mem_inter.mpr ⟨mem_tCols_iff.mpr ⟨A, huT, rfl⟩, hAcF⟩, ?_⟩
          set B := (mem_tCols_iff.mp (mem_inter.mpr ⟨mem_tCols_iff.mpr ⟨A, huT, rfl⟩, hAcF⟩ |> mem_inter.mp).1).choose
          obtain ⟨huB, hBc⟩ := (mem_tCols_iff.mp (mem_inter.mpr ⟨mem_tCols_iff.mpr ⟨A, huT, rfl⟩, hAcF⟩ |> mem_inter.mp).1).choose_spec
          by_contra hne; exact hc3 B A (fun h => hne (congrArg Subtype.val h)) ⟨u, mem_inter.mpr ⟨huB, huT⟩⟩ hBc
      have hs : ∑ v ∈ N, (2 * tdF v : ℤ) = ((2 * ∑ v ∈ N, (KF.filter fun T => v ∈ T).card : ℕ) : ℤ) := by
        rw [mul_sum]; push_cast; exact sum_congr rfl fun u _ => by rw [htdF_eq u]
      rw [hs]; have : (7 : ℕ).choose 2 = 21 := by decide
      omega
  · -- ==================== CASE (6, 0) ====================
    have hN6 : N.card = 6 := by omega
    let R7 : Finset Pt := (univ.erase v0) \ (N ∪ (R5 ∪ R6))
    have hN56_sub : N ∪ (R5 ∪ R6) ⊆ univ.erase v0 := by
      intro x hx; rcases mem_union.mp hx with h | h
      · exact (mem_filter.mp h).1
      · rcases mem_union.mp h with h5 | h6
        · exact mem_erase.mpr ⟨(mem_erase.mp h5).1, mem_univ _⟩
        · exact mem_erase.mpr ⟨(mem_erase.mp h6).1, mem_univ _⟩
    have hR7_card : R7.card = 1 := by
      dsimp only [R7]
      rw [card_sdiff_of_subset hN56_sub, card_union_of_disjoint hN_disj_56, card_union_of_disjoint hd56,
          card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin, hN6, hR5_card, hR6_card]
    have hdN7 : Disjoint N R7 := disjoint_sdiff_self_right.mono_left subset_union_left
    have hd75 : Disjoint R7 R5 := disjoint_sdiff_self_left.mono_right (subset_union_left.trans subset_union_right)
    have hd76 : Disjoint R7 R6 := disjoint_sdiff_self_left.mono_right (subset_union_right.trans subset_union_right)
    have hU_eq : N ∪ (R7 ∪ (R5 ∪ R6)) = univ.erase v0 := by
      ext x; simp only [R7, mem_union, mem_sdiff]; by_cases h : x ∈ N ∪ (R5 ∪ R6)
      · exact ⟨fun _ => hN56_sub h, fun _ => by rcases mem_union.mp h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr (mem_union.mp h2))⟩
      · simp only [mem_union] at h; tauto
    have hR_eq : R7 ∪ (R5 ∪ R6) = (univ.erase v0) \ N := by
      rw [← hU_eq, union_sdiff_cancel_left (disjoint_union_right.mpr ⟨hdN7, hN_disj_56⟩)]
    have hv0_used : usedCols K L2 c3 f v0 = {c5, c6} := by
      ext c; simp only [mem_usedCols_iff, mem_insert, mem_singleton]
      constructor
      · rintro (⟨A, hv0A, rfl⟩ | ⟨e, hv0e, hfe⟩)
        · have hA : A.1 ∈ ({T5, T6} : Spc) := hKv0_eq ▸ mem_filter.mpr ⟨A.2, hv0A⟩
          rcases mem_insert.mp hA with h | h
          · exact Or.inl (congrArg c3 (Subtype.ext h))
          · exact Or.inr (congrArg c3 (Subtype.ext (mem_singleton.mp h)))
        · exfalso; have hpos : 1 ≤ ac L2 f v0 := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hv0e, by simp [hfe]⟩⟩; omega
      · rintro (rfl | rfl)
        · exact Or.inl ⟨⟨T5, hT5K⟩, hT5v0, rfl⟩
        · exact Or.inl ⟨⟨T6, hT6K⟩, hT6v0, rfl⟩
    let F0 : Finset (Fin 7) := univ \ {c5, c6}
    have hF0_card : F0.card = 5 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hc5_ne_c6]
    have hF0_disj : Disjoint F0 (usedCols K L2 c3 f v0) := by rw [hv0_used]; exact disjoint_sdiff_self_left
    let tdF : Pt → ℕ := fun x => (tCols K c3 x ∩ F0).card
    let pF : Pt → ℕ := fun x => (pCols L2 f x ∩ F0).card
    let critB : Pt → Bool := fun x => decide (crit x)
    have htd_split : ∀ x : Pt, tdF x + tCol c5 x + tCol c6 x = td K x := fun x => by
      rw [← card_tCols hc3 x]
      have hpart := card_inter_add_card_sdiff (tCols K c3 x) F0
      have hsdiff : tCols K c3 x \ F0 = tCols K c3 x ∩ {c5, c6} := by ext c; simp only [F0, mem_sdiff, mem_inter, mem_univ, true_and, not_not]
      rw [hsdiff] at hpart
      have h56 : (tCols K c3 x ∩ {c5, c6}).card = tCol c5 x + tCol c6 x := by
        have h1 : (tCols K c3 x ∩ {c5, c6}).card = ∑ γ ∈ ({c5, c6} : Finset (Fin 7)), tCol γ x := by
          dsimp only [tCol]; rw [← card_filter]; congr 1; ext γ; simp only [mem_inter, mem_filter]; exact and_comm
        rw [h1, sum_pair hc5_ne_c6]
      dsimp only [tdF]; omega
    have hac_split : ∀ x : Pt, pF x + aCol c5 x + aCol c6 x = ac L2 f x := fun x => by
      rw [← card_pCols hf x]
      have hpart := card_inter_add_card_sdiff (pCols L2 f x) F0
      have hsdiff : pCols L2 f x \ F0 = pCols L2 f x ∩ {c5, c6} := by ext c; simp only [F0, mem_sdiff, mem_inter, mem_univ, true_and, not_not]
      rw [hsdiff] at hpart
      have h56 : (pCols L2 f x ∩ {c5, c6}).card = aCol c5 x + aCol c6 x := by
        have h1 : (pCols L2 f x ∩ {c5, c6}).card = ∑ γ ∈ ({c5, c6} : Finset (Fin 7)), aCol γ x := by
          dsimp only [aCol]; rw [← card_filter]; congr 1; ext γ; simp only [mem_inter, mem_filter]; exact and_comm
        rw [h1, sum_pair hc5_ne_c6]
      dsimp only [pF]; omega
    have hF0_N : ∀ u ∈ N, tdF u + pF u = 5 := fun u hu => by
      obtain ⟨_, heu, hfu⟩ := mem_filter.mp hu
      have hsub : F0 ⊆ usedCols K L2 c3 f u := fun c hc => hMove1 u heu hfu c (disjoint_left.mp hF0_disj hc)
      have hinter : usedCols K L2 c3 f u ∩ F0 = F0 := inter_eq_right.mpr hsub
      have hdisj_u : Disjoint (tCols K c3 u ∩ F0) (pCols L2 f u ∩ F0) :=
        (disjoint_tCols_pCols hf u).mono inter_subset_left inter_subset_left
      have hun_u : (tCols K c3 u ∩ F0) ∪ (pCols L2 f u ∩ F0) = F0 := by rw [← union_inter_distrib_right]; exact hinter
      have hc := card_union_of_disjoint hdisj_u; rw [hun_u, hF0_card] at hc; exact hc.symm
    have hF0_all : ∀ x : Pt, tdF x + pF x ≤ 5 := fun x => by
      have hdisj_x : Disjoint (tCols K c3 x ∩ F0) (pCols L2 f x ∩ F0) :=
        (disjoint_tCols_pCols hf x).mono inter_subset_left inter_subset_left
      have hsub : (tCols K c3 x ∩ F0) ∪ (pCols L2 f x ∩ F0) ⊆ F0 := union_subset inter_subset_right inter_subset_right
      calc tdF x + pF x = ((tCols K c3 x ∩ F0) ∪ (pCols L2 f x ∩ F0)).card := (card_union_of_disjoint hdisj_x).symm
        _ ≤ F0.card := card_le_card hsub
        _ = 5 := hF0_card
    have hN_not_crit : ∀ u ∈ N, ¬ crit u := fun u hu hc => by
      have h1 := hcrit_deg u hc; have h2 := hF0_N u hu; have h3' := htd_split u; have h4' := hac_split u; omega
    let mF : ℕ := ∑ γ ∈ F0, mCol γ
    let m5 : ℕ := mCol c5
    let m6 : ℕ := mCol c6
    have hm_sum : mF + m5 + m6 = K.card := by
      have h1 : (univ : Finset (Fin 7)) = F0 ∪ {c5, c6} := by ext c; simp only [F0, mem_univ, mem_union, mem_sdiff, true_and, true_iff]; exact (em _).symm
      rw [← hsum_mCol, h1, sum_union disjoint_sdiff_self_left, sum_pair hc5_ne_c6]; dsimp only [mF, m5, m6]; ring
    have hm5_ge1 : 1 ≤ m5 := card_pos.mpr ⟨⟨T5, hT5K⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hm6_ge1 : 1 ≤ m6 := card_pos.mpr ⟨⟨T6, hT6K⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hbal60 : (if mF > 10 then 1 else 0) + (if m5 > 2 then 1 else 0) + (if m6 > 2 then 1 else 0) ≤ 1 := by
      obtain ⟨γ0, hγ0⟩ := hbal
      have hF0_le : γ0 ∉ F0 → mF ≤ 10 := fun hnot => by
        calc mF ≤ ∑ _ ∈ F0, 2 := sum_le_sum fun γ hγ => hγ0 γ (fun h => hnot (h ▸ hγ))
          _ = 10 := by rw [sum_const, hF0_card]; decide
      by_cases h5 : γ0 = c5
      · subst h5; have := hF0_le (by simp [F0]); have : m6 ≤ 2 := hγ0 c6 hc5_ne_c6.symm; split_ifs <;> omega
      · by_cases h6 : γ0 = c6
        · subst h6; have := hF0_le (by simp [F0]); have : m5 ≤ 2 := hγ0 c5 hc5_ne_c6; split_ifs <;> omega
        · have : m5 ≤ 2 := hγ0 c5 (Ne.symm h5); have : m6 ≤ 2 := hγ0 c6 (Ne.symm h6); split_ifs <;> omega
    have hmF_lt12 : mF < 12 := by
      obtain ⟨γ0, hγ0⟩ := hbal
      by_cases h0 : γ0 ∈ F0
      · have hs := add_sum_erase F0 mCol h0
        have h0_le3 : mCol γ0 ≤ 3 := hmCol_le3 γ0 (by
          dsimp only [tCol]; rw [if_neg]; intro h; exact disjoint_left.mp hF0_disj h0 (mem_usedCols_iff.mpr (Or.inl (mem_tCols_iff.mp h))))
        have hrest : ∑ γ ∈ F0.erase γ0, mCol γ ≤ 8 := by
          calc _ ≤ ∑ _ ∈ F0.erase γ0, 2 := sum_le_sum fun γ hγ => hγ0 γ (mem_erase.mp hγ).1
            _ = 8 := by rw [sum_const, card_erase_of_mem h0, hF0_card]; decide
        dsimp only [mF]; omega
      · have : mF ≤ 10 := calc mF ≤ ∑ _ ∈ F0, 2 := sum_le_sum fun γ hγ => hγ0 γ (fun h => h0 (h ▸ hγ))
          _ = 10 := by rw [sum_const, hF0_card]; decide
        omega
    let R := R7 ∪ (R5 ∪ R6)
    let R10 : Finset Pt := R.filter fun z => critB z = true ∧ tCol c5 z + aCol c5 z = 1 ∧ tCol c6 z + aCol c6 z = 0 ∧ 1 ≤ pF z
    let R01 : Finset Pt := R.filter fun z => critB z = true ∧ tCol c5 z + aCol c5 z = 0 ∧ tCol c6 z + aCol c6 z = 1 ∧ 1 ≤ pF z
    let R11 : Finset Pt := R.filter fun z => critB z = true ∧ tCol c5 z + aCol c5 z = 1 ∧ tCol c6 z + aCol c6 z = 1
    let n10 := R10.card
    let n01 := R01.card
    have hR_card5 : R.card = 5 := by
      rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd75, hd76⟩), card_union_of_disjoint hd56, hR7_card, hR5_card, hR6_card]
    have h10_disj_01 : Disjoint R10 R01 := by
      rw [disjoint_left]; intro z h1 h2; have := (mem_filter.mp h1).2.2.1; have := (mem_filter.mp h2).2.2.1; omega
    have hn_sum : n10 + n01 ≤ 5 := by
      rw [← card_union_of_disjoint h10_disj_01]
      exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (le_of_eq hR_card5)
    let d1 : Bool := decide C2.Nonempty
    have hS_td5_eq : S_td5 = N.filter fun u => td K u = 5 := by
      ext u; simp only [S_td5, N, mem_filter]
      constructor
      · rintro ⟨hu, he, htd5⟩
        have hfn : f ⟨{v0, u}, he⟩ = none := by
          by_contra hne; have hpos : 1 ≤ ac L2 f v0 := card_pos.mpr ⟨⟨{v0, u}, he⟩, mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _, Option.isSome_iff_ne_none.mpr hne⟩⟩; omega
        exact ⟨⟨hu, he, hfn⟩, htd5⟩
      · rintro ⟨⟨hu, he, _⟩, htd5⟩; exact ⟨hu, he, htd5⟩
    apply farkas60_contra N R7 R5 R6 hN6 hR7_card hR5_card hR6_card
      hdN7 (disjoint_union_right.mp hN_disj_56).1 (disjoint_union_right.mp hN_disj_56).2 hd75 hd76 hd56
      tdF pF (tCol c5) (aCol c5) (tCol c6) (aCol c6) critB
      n10 n01 mF m5 m6 d1 (by omega) (by omega) hn_sum
      hmF_lt12 hm5_ge1 (hmCol_le4 c5) hm6_ge1 (hmCol_le4 c6) (by omega) (by omega) hbal60
    · -- hvalidN
      intro v hv
      have hd := hdeg_all v; have hts := htd_split v; have has := hac_split v
      have h51 := hta_le1 c5 v; have h61 := hta_le1 c6 v; have hF5 := hF0_N v hv; have hNb := hN_bud v hv
      have ht5_le1 : tCol c5 v ≤ 1 := by dsimp only [tCol]; split_ifs <;> omega
      have ha5_le1 : aCol c5 v ≤ 1 := by dsimp only [aCol]; split_ifs <;> omega
      have ht6_le1 : tCol c6 v ≤ 1 := by dsimp only [tCol]; split_ifs <;> omega
      have ha6_le1 : aCol c6 v ≤ 1 := by dsimp only [aCol]; split_ifs <;> omega
      omega
    · -- hvalidR
      intro kind S hS v hv
      have hd := hdeg_all v; have hts := htd_split v; have has := hac_split v
      have h51 := hta_le1 c5 v; have h61 := hta_le1 c6 v; have hF5 := hF0_all v
      have ht5_le1 : tCol c5 v ≤ 1 := by dsimp only [tCol]; split_ifs <;> omega
      have ha5_le1 : aCol c5 v ≤ 1 := by dsimp only [aCol]; split_ifs <;> omega
      have ht6_le1 : tCol c6 v ≤ 1 := by dsimp only [tCol]; split_ifs <;> omega
      have ha6_le1 : aCol c6 v ≤ 1 := by dsimp only [aCol]; split_ifs <;> omega
      have hk1 : kind = 1 → v ∈ R5 := fun h => by rcases hS with ⟨h1,_⟩|⟨_,rfl⟩|⟨h1,_⟩; omega; exact hv; omega
      have hk2 : kind = 2 → v ∈ R6 := fun h => by rcases hS with ⟨h1,_⟩|⟨h1,_⟩|⟨_,rfl⟩; omega; omega; exact hv
      refine ⟨by omega, by omega, ht5_le1, ha5_le1, h51, fun h => ?_, ht6_le1, ha6_le1, h61, fun h => ?_,
        by omega, by omega, by omega, by omega, fun hc => ?_, fun hc hk12 ha2 => ?_⟩
      · have ht5 : tCol c5 v = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T5, hT5K⟩, (mem_erase.mp (hk1 h)).2, rfl⟩)]
        omega
      · have ht6 : tCol c6 v = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T6, hT6K⟩, (mem_erase.mp (hk2 h)).2, rfl⟩)]
        omega
      · have hcr : crit v := of_decide_eq_true hc; have := hcrit_deg v hcr; omega
      · have hcr : crit v := of_decide_eq_true hc
        have hv56 : v ∈ R5 ∪ R6 := by
          rcases hk12 with rfl | rfl
          · exact mem_union_left _ (hk1 rfl)
          · exact mem_union_right _ (hk2 rfl)
        exact decide_eq_true ⟨v, mem_filter.mpr ⟨hv56, hcr, by omega⟩⟩
    · -- heq_tdF
      rw [hU_eq]
      have h0 : tdF v0 = 0 := by
        dsimp only [tdF]; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
        exact absurd (mem_union_left _ (mem_inter.mp hc).1) (disjoint_left.mp hF0_disj (mem_inter.mp hc).2)
      have hsum_all : ∑ x : Pt, tdF x = 3 * mF := by
        calc ∑ x : Pt, tdF x = ∑ x : Pt, ∑ γ ∈ F0, tCol γ x := sum_congr rfl fun x _ => by
              dsimp only [tdF, tCol]; rw [← card_filter]; congr 1; ext γ; simp only [mem_inter, mem_filter]; exact and_comm
          _ = ∑ γ ∈ F0, ∑ x : Pt, tCol γ x := sum_comm
          _ = ∑ γ ∈ F0, 3 * mCol γ := sum_congr rfl fun γ _ => hsum_tCol γ
          _ = 3 * mF := by rw [← mul_sum]
      have hs := add_sum_erase univ tdF (mem_univ v0)
      convert (by omega : ∑ x ∈ univ.erase v0, tdF x = 3 * mF)
    · -- heq_t5
      rw [hU_eq]; have hs := add_sum_erase univ (tCol c5) (mem_univ v0)
      have h0 : tCol c5 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T5, hT5K⟩, hT5v0, rfl⟩)]
      have hsum := hsum_tCol c5
      convert (by dsimp only [m5]; omega : ∑ x ∈ univ.erase v0, tCol c5 x = 3 * m5 - 1)
    · -- heq_t6
      rw [hU_eq]; have hs := add_sum_erase univ (tCol c6) (mem_univ v0)
      have h0 : tCol c6 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T6, hT6K⟩, hT6v0, rfl⟩)]
      have hsum := hsum_tCol c6
      convert (by dsimp only [m6]; omega : ∑ x ∈ univ.erase v0, tCol c6 x = 3 * m6 - 1)
    · -- heq_r10
      dsimp only [n10, R10]; rw [← card_filter]
    · -- heq_r01
      dsimp only [n01, R01]; rw [← card_filter]
    · -- hub_is5
      have heq : ∑ v ∈ N, (if tdF v + tCol c5 v + tCol c6 v = 5 then (1 : ℤ) else 0) = (S_td5.card : ℤ) := by
        rw [hS_td5_eq, ← sum_boole]; exact sum_congr rfl fun v _ => by rw [htd_split v]
      rw [heq]; have hle6 : S_td5.card ≤ 6 := by rw [hS_td5_eq]; exact (card_filter_le _ _).trans (by omega)
      by_cases hC2 : C2.Nonempty
      · have hd1t : d1 = true := decide_eq_true hC2; rw [hd1t, if_pos rfl]; have := hd1_lin.1 hC2; omega
      · have hd1f : d1 = false := decide_eq_false hC2; rw [hd1f]; simp; omega
    · -- hub_t6R5
      have h := htCol_R5_le c6 hc5_ne_c6.symm
      have h0 : tCol c6 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T6, hT6K⟩, hT6v0, rfl⟩)]
      rw [h0] at h
      have hle : (∑ r ∈ R5, (tCol c6 r : ℤ)) ≤ (m6 : ℤ) - 1 := by
        rw [← Nat.cast_sum]; dsimp only [m6] at hm6_ge1 ⊢; omega
      convert hle
    · -- hub_t5R6
      have h := htCol_R6_le c5 hc5_ne_c6
      have h0 : tCol c5 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T5, hT5K⟩, hT5v0, rfl⟩)]
      rw [h0] at h
      have hle : (∑ r ∈ R6, (tCol c5 r : ℤ)) ≤ (m5 : ℤ) - 1 := by
        rw [← Nat.cast_sum]; dsimp only [m5] at hm5_ge1 ⊢; omega
      convert hle
    · -- hub_a5
      obtain ⟨hsum, hle⟩ := hsum_aCol c5
      have h0 : aCol c5 v0 = 0 := by
        dsimp only [aCol]; rw [if_neg]; intro h; have := hta_le1 c5 v0
        have ht5 : tCol c5 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T5, hT5K⟩, hT5v0, rfl⟩)]
        have ha5 : aCol c5 v0 = 1 := by dsimp only [aCol]; rw [if_pos h]
        omega
      have hs1 := add_sum_erase univ (aCol c5) (mem_univ v0)
      have hs2 := add_sum_erase univ (fun x => if crit x then aCol c5 x else 0) (mem_univ v0)
      have h0' : (if crit v0 then aCol c5 v0 else 0) = 0 := by rw [h0]; simp
      have hNR : Disjoint N (R7 ∪ (R5 ∪ R6)) := disjoint_union_right.mpr ⟨hdN7, hN_disj_56⟩
      have hN_nc : ∑ v ∈ N, (if critB v = true then (aCol c5 v : ℤ) else 0) = 0 := by
        refine sum_eq_zero fun u hu => ?_; rw [if_neg]; intro h; exact hN_not_crit u hu (of_decide_eq_true h)
      rw [sum_sub_distrib, ← mul_sum]
      have htot : (∑ v ∈ N, (aCol c5 v : ℤ)) + (∑ v ∈ R7 ∪ (R5 ∪ R6), (aCol c5 v : ℤ)) = ((∑ v ∈ univ.erase v0, aCol c5 v : ℕ) : ℤ) := by
        rw [← sum_union hNR, hU_eq]; push_cast; rfl
      have hcrit_tot : ∑ v ∈ R7 ∪ (R5 ∪ R6), (if critB v = true then (aCol c5 v : ℤ) else 0) =
          ((∑ v ∈ univ.erase v0, if crit v then aCol c5 v else 0 : ℕ) : ℤ) := by
        have h1 : (∑ v ∈ N, (if critB v = true then (aCol c5 v : ℤ) else 0)) +
            (∑ v ∈ R7 ∪ (R5 ∪ R6), (if critB v = true then (aCol c5 v : ℤ) else 0)) =
            ∑ v ∈ univ.erase v0, (if critB v = true then (aCol c5 v : ℤ) else 0) := by
          rw [← sum_union hNR, hU_eq]
        rw [hN_nc, zero_add] at h1; rw [h1]; push_cast
        exact sum_congr rfl fun v _ => by dsimp only [critB]; simp
      have hineq : (∑ v ∈ N, (aCol c5 v : ℤ)) +
          ((∑ v ∈ R7 ∪ (R5 ∪ R6), (aCol c5 v : ℤ)) - 2 * ∑ v ∈ R7 ∪ (R5 ∪ R6), if critB v = true then (aCol c5 v : ℤ) else 0) ≤ 0 := by
        omega
      convert hineq
    · -- hub_a6
      obtain ⟨hsum, hle⟩ := hsum_aCol c6
      have h0 : aCol c6 v0 = 0 := by
        dsimp only [aCol]; rw [if_neg]; intro h; have := hta_le1 c6 v0
        have ht6 : tCol c6 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T6, hT6K⟩, hT6v0, rfl⟩)]
        have ha6 : aCol c6 v0 = 1 := by dsimp only [aCol]; rw [if_pos h]
        omega
      have hs1 := add_sum_erase univ (aCol c6) (mem_univ v0)
      have hs2 := add_sum_erase univ (fun x => if crit x then aCol c6 x else 0) (mem_univ v0)
      have h0' : (if crit v0 then aCol c6 v0 else 0) = 0 := by rw [h0]; simp
      have hNR : Disjoint N (R7 ∪ (R5 ∪ R6)) := disjoint_union_right.mpr ⟨hdN7, hN_disj_56⟩
      have hN_nc : ∑ v ∈ N, (if critB v = true then (aCol c6 v : ℤ) else 0) = 0 := by
        refine sum_eq_zero fun u hu => ?_; rw [if_neg]; intro h; exact hN_not_crit u hu (of_decide_eq_true h)
      rw [sum_sub_distrib, ← mul_sum]
      have htot : (∑ v ∈ N, (aCol c6 v : ℤ)) + (∑ v ∈ R7 ∪ (R5 ∪ R6), (aCol c6 v : ℤ)) = ((∑ v ∈ univ.erase v0, aCol c6 v : ℕ) : ℤ) := by
        rw [← sum_union hNR, hU_eq]; push_cast; rfl
      have hcrit_tot : ∑ v ∈ R7 ∪ (R5 ∪ R6), (if critB v = true then (aCol c6 v : ℤ) else 0) =
          ((∑ v ∈ univ.erase v0, if crit v then aCol c6 v else 0 : ℕ) : ℤ) := by
        have h1 : (∑ v ∈ N, (if critB v = true then (aCol c6 v : ℤ) else 0)) +
            (∑ v ∈ R7 ∪ (R5 ∪ R6), (if critB v = true then (aCol c6 v : ℤ) else 0)) =
            ∑ v ∈ univ.erase v0, (if critB v = true then (aCol c6 v : ℤ) else 0) := by
          rw [← sum_union hNR, hU_eq]
        rw [hN_nc, zero_add] at h1; rw [h1]; push_cast
        exact sum_congr rfl fun v _ => by dsimp only [critB]; simp
      have hineq : (∑ v ∈ N, (aCol c6 v : ℤ)) +
          ((∑ v ∈ R7 ∪ (R5 ∪ R6), (aCol c6 v : ℤ)) - 2 * ∑ v ∈ R7 ∪ (R5 ∪ R6), if critB v = true then (aCol c6 v : ℤ) else 0) ≤ 0 := by
        omega
      convert hineq
    · -- hub_pF
      rw [hR_eq]
      dsimp only [pF]; have h := hF0_hall F0 hF0_disj (fun _ => True) (fun _ => True) (by
        intro u hu _ z c hcF he hfe
        obtain ⟨_, he0, hfe0⟩ := mem_filter.mp hu
        obtain ⟨hcz, _⟩ := hMove34 u z he0 hfe0 c (disjoint_left.mp hF0_disj hcF) he hfe
        have hzv0 : z ≠ v0 := fun h => by subst h; exact disjoint_left.mp hF0_disj hcF (mem_usedCols_iff.mpr (Or.inr ⟨⟨_, he⟩, mem_insert_of_mem (mem_singleton_self _), hfe⟩))
        exact ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzv0, mem_univ _⟩, fun h => hN_not_crit z h hcz⟩, hcz, trivial⟩)
      rw [sub_nonpos]
      refine (le_of_eq (sum_congr rfl fun u _ => (if_pos trivial).symm)).trans (h.trans (le_of_eq ?_))
      refine sum_congr rfl fun z _ => ?_; dsimp only [critB]; by_cases hc : crit z <;> simp [hc]
    · -- hub_p5
      rw [hR_eq]
      dsimp only [pF]; have h := hF0_hall F0 hF0_disj (fun u => tCol c5 u + aCol c5 u = 0) (fun z => tCol c5 z + aCol c5 z = 1) (by
        intro u hu h0 z c hcF he hfe
        obtain ⟨_, he0, hfe0⟩ := mem_filter.mp hu
        obtain ⟨hcz, hU⟩ := hMove34 u z he0 hfe0 c (disjoint_left.mp hF0_disj hcF) he hfe
        have hzv0 : z ≠ v0 := fun h => by subst h; exact disjoint_left.mp hF0_disj hcF (mem_usedCols_iff.mpr (Or.inr ⟨⟨_, he⟩, mem_insert_of_mem (mem_singleton_self _), hfe⟩))
        have hc5_notu : c5 ∉ usedCols K L2 c3 f u := by dsimp only [tCol, aCol] at h0; intro hm; rcases mem_union.mp hm with h1 | h2; { simp [h1] at h0 }; { simp [h2] at h0 }
        have hc5_z : c5 ∈ usedCols K L2 c3 f z := (mem_union.mp (hU ▸ mem_univ c5)).resolve_left hc5_notu
        have h5z : tCol c5 z + aCol c5 z = 1 := by
          have hle1 := hta_le1 c5 z; dsimp only [tCol, aCol] at hle1 ⊢; rcases mem_union.mp hc5_z with h1 | h2; { simp [h1] at hle1 ⊢; omega }; { simp [h2] at hle1 ⊢; omega }
        exact ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzv0, mem_univ _⟩, fun h => hN_not_crit z h hcz⟩, hcz, h5z⟩)
      rw [sub_nonpos]
      refine (le_of_eq (sum_congr rfl fun u _ => by congr 1)).trans (h.trans (le_of_eq ?_))
      refine sum_congr rfl fun z _ => ?_; dsimp only [critB]; by_cases hc : crit z <;> by_cases h5 : tCol c5 z + aCol c5 z = 1 <;> simp [hc, h5]
    · -- hub_p6
      rw [hR_eq]
      dsimp only [pF]; have h := hF0_hall F0 hF0_disj (fun u => tCol c6 u + aCol c6 u = 0) (fun z => tCol c6 z + aCol c6 z = 1) (by
        intro u hu h0 z c hcF he hfe
        obtain ⟨_, he0, hfe0⟩ := mem_filter.mp hu
        obtain ⟨hcz, hU⟩ := hMove34 u z he0 hfe0 c (disjoint_left.mp hF0_disj hcF) he hfe
        have hzv0 : z ≠ v0 := fun h => by subst h; exact disjoint_left.mp hF0_disj hcF (mem_usedCols_iff.mpr (Or.inr ⟨⟨_, he⟩, mem_insert_of_mem (mem_singleton_self _), hfe⟩))
        have hc6_notu : c6 ∉ usedCols K L2 c3 f u := by dsimp only [tCol, aCol] at h0; intro hm; rcases mem_union.mp hm with h1 | h2; { simp [h1] at h0 }; { simp [h2] at h0 }
        have hc6_z : c6 ∈ usedCols K L2 c3 f z := (mem_union.mp (hU ▸ mem_univ c6)).resolve_left hc6_notu
        have h6z : tCol c6 z + aCol c6 z = 1 := by
          have hle1 := hta_le1 c6 z; dsimp only [tCol, aCol] at hle1 ⊢; rcases mem_union.mp hc6_z with h1 | h2; { simp [h1] at hle1 ⊢; omega }; { simp [h2] at hle1 ⊢; omega }
        exact ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzv0, mem_univ _⟩, fun h => hN_not_crit z h hcz⟩, hcz, h6z⟩)
      rw [sub_nonpos]
      refine (le_of_eq (sum_congr rfl fun u _ => by congr 1)).trans (h.trans (le_of_eq ?_))
      refine sum_congr rfl fun z _ => ?_; dsimp only [critB]; by_cases hc : crit z <;> by_cases h6 : tCol c6 z + aCol c6 z = 1 <;> simp [hc, h6]
    · -- hub_ov: simple-graph overflow from N into R11!
      let E_F0 : Finset ↑L2 := univ.filter fun e : ↑L2 => ∃ c ∈ F0, f e = some c
      have hpF_eq : ∀ x : Pt, pF x = (E_F0.filter fun e => x ∈ e.1).card := fun x => by
        refine card_bij (fun c hc => (mem_pCols_iff.mp (mem_inter.mp hc).1).choose) ?_ ?_ ?_
        · intro c hc; obtain ⟨hcp, hcF⟩ := mem_inter.mp hc; obtain ⟨hxe, hfe⟩ := (mem_pCols_iff.mp hcp).choose_spec
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, c, hcF, hfe⟩, hxe⟩
        · intro c1 h1 c2 h2 heq
          have hf1' := (mem_pCols_iff.mp (mem_inter.mp h1).1).choose_spec.2
          have hf2' := (mem_pCols_iff.mp (mem_inter.mp h2).1).choose_spec.2
          rw [heq] at hf1'; exact Option.some.inj (hf1'.symm.trans hf2')
        · intro e he; obtain ⟨heF, hxe⟩ := mem_filter.mp he; obtain ⟨_, c, hcF, hfe⟩ := mem_filter.mp heF
          refine ⟨c, mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hxe, hfe⟩, hcF⟩, ?_⟩
          set e' := (mem_pCols_iff.mp (mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hxe, hfe⟩, hcF⟩ |> mem_inter.mp).1).choose
          obtain ⟨hxe', hfe'⟩ := (mem_pCols_iff.mp (mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hxe, hfe⟩, hcF⟩ |> mem_inter.mp).1).choose_spec
          by_contra hne; exact disjoint_left.mp (hf.1 e' e hne c hfe' hfe) hxe' hxe
      -- For each u ∈ N, let nbF u := {z ∈ R : ∃ he : {u, z} ∈ L2, ∃ c ∈ F0, f ⟨_, he⟩ = some c}
      let nbF : Pt → Finset Pt := fun u => R.filter fun z => ∃ he : ({u, z} : Blk) ∈ L2, ∃ c ∈ F0, f ⟨_, he⟩ = some c
      have hnbF_card : ∀ u ∈ N, (nbF u).card = pF u := fun u hu => by
        rw [hpF_eq u]
        refine (card_bij (fun e he => (pair_other (h2L2 _ e.2) (mem_filter.mp he).2).choose) ?_ ?_ ?_).symm
        · intro e he; obtain ⟨heF, hue⟩ := mem_filter.mp he; obtain ⟨_, c, hcF, hfe⟩ := mem_filter.mp heF
          set z := (pair_other (h2L2 _ e.2) hue).choose
          obtain ⟨hzu, he_eq⟩ := (pair_other (h2L2 _ e.2) hue).choose_spec
          have hsub : (⟨{u, z}, he_eq ▸ e.2⟩ : ↑L2) = e := Subtype.ext he_eq.symm
          obtain ⟨_, he0, hfe0⟩ := mem_filter.mp hu
          obtain ⟨hcz, _⟩ := hMove34 u z he0 hfe0 c (disjoint_left.mp hF0_disj hcF) (he_eq ▸ e.2) (hsub.symm ▸ hfe)
          have hzv0 : z ≠ v0 := fun h => by subst h; exact disjoint_left.mp hF0_disj hcF (mem_usedCols_iff.mpr (Or.inr ⟨e, he_eq ▸ mem_insert_of_mem (mem_singleton_self _), hfe⟩))
          have hzR : z ∈ R := by dsimp only [R]; rw [hR_eq]; exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzv0, mem_univ _⟩, fun h => hN_not_crit z h hcz⟩
          exact mem_filter.mpr ⟨hzR, he_eq ▸ e.2, c, hcF, hsub.symm ▸ hfe⟩
        · intro e1 h1 e2 h2 heq
          have hu1 := (mem_filter.mp h1).2; have hu2 := (mem_filter.mp h2).2
          have he1 := (pair_other (h2L2 _ e1.2) hu1).choose_spec.2
          have he2 := (pair_other (h2L2 _ e2.2) hu2).choose_spec.2
          exact Subtype.ext (he1.trans (heq ▸ he2.symm))
        · intro z hz; obtain ⟨_, he, c, hcF, hfe⟩ := mem_filter.mp hz
          refine ⟨⟨{u, z}, he⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, c, hcF, hfe⟩, mem_insert_self _ _⟩, ?_⟩
          set z' := (pair_other (h2L2 _ he) (mem_insert_self u {z})).choose
          obtain ⟨hz'u, he_eq⟩ := (pair_other (h2L2 _ he) (mem_insert_self u {z})).choose_spec
          have hm : z' ∈ ({u, z} : Blk) := he_eq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hm with h | h; exact absurd h hz'u; exact mem_singleton.mp h
      have hov_per_u : ∀ u ∈ N,
          (if tCol c5 u + aCol c5 u = 0 ∧ tCol c6 u + aCol c6 u = 0 then pF u
           else if tCol c5 u + aCol c5 u = 0 ∧ tCol c6 u + aCol c6 u = 1 then pF u - n10
           else if tCol c5 u + aCol c5 u = 1 ∧ tCol c6 u + aCol c6 u = 0 then pF u - n01 else 0) ≤
          (nbF u ∩ R11).card := fun u hu => by
        have hnb_prop : ∀ z ∈ nbF u, crit z ∧ 1 ≤ pF z ∧
            (tCol c5 u + aCol c5 u = 0 → tCol c5 z + aCol c5 z = 1) ∧
            (tCol c6 u + aCol c6 u = 0 → tCol c6 z + aCol c6 z = 1) := fun z hz => by
          obtain ⟨_, he, c, hcF, hfe⟩ := mem_filter.mp hz
          obtain ⟨_, he0, hfe0⟩ := mem_filter.mp hu
          obtain ⟨hcz, hU⟩ := hMove34 u z he0 hfe0 c (disjoint_left.mp hF0_disj hcF) he hfe
          have hpz : 1 ≤ pF z := card_pos.mpr ⟨c, mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨⟨{u, z}, he⟩, mem_insert_of_mem (mem_singleton_self _), hfe⟩, hcF⟩⟩
          refine ⟨hcz, hpz, fun h05 => ?_, fun h06 => ?_⟩
          · have hc5_notu : c5 ∉ usedCols K L2 c3 f u := by dsimp only [tCol, aCol] at h05; intro hm; rcases mem_union.mp hm with h1 | h2; { simp [h1] at h05 }; { simp [h2] at h05 }
            have hc5_z := (mem_union.mp (hU ▸ mem_univ c5)).resolve_left hc5_notu
            have hle1 := hta_le1 c5 z; dsimp only [tCol, aCol] at hle1 ⊢; rcases mem_union.mp hc5_z with h1 | h2; { simp [h1] at hle1 ⊢; omega }; { simp [h2] at hle1 ⊢; omega }
          · have hc6_notu : c6 ∉ usedCols K L2 c3 f u := by dsimp only [tCol, aCol] at h06; intro hm; rcases mem_union.mp hm with h1 | h2; { simp [h1] at h06 }; { simp [h2] at h06 }
            have hc6_z := (mem_union.mp (hU ▸ mem_univ c6)).resolve_left hc6_notu
            have hle1 := hta_le1 c6 z; dsimp only [tCol, aCol] at hle1 ⊢; rcases mem_union.mp hc6_z with h1 | h2; { simp [h1] at hle1 ⊢; omega }; { simp [h2] at hle1 ⊢; omega }
        split_ifs with h00 h01 h10
        · have hsub : nbF u ⊆ nbF u ∩ R11 := fun z hz => by
            obtain ⟨hcz, _, h5, h6⟩ := hnb_prop z hz
            exact mem_inter.mpr ⟨hz, mem_filter.mpr ⟨(mem_filter.mp hz).1, decide_eq_true hcz, h5 h00.1, h6 h00.2⟩⟩
          rw [← hnbF_card u hu]; exact card_le_card hsub
        · have hsub : nbF u ⊆ R10 ∪ (nbF u ∩ R11) := fun z hz => by
            obtain ⟨hcz, hpz, h5, _⟩ := hnb_prop z hz
            have h51 := h5 h01.1; have h6le := hta_le1 c6 z
            by_cases h6 : tCol c6 z + aCol c6 z = 1
            · exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_filter.mpr ⟨(mem_filter.mp hz).1, decide_eq_true hcz, h51, h6⟩⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hz).1, decide_eq_true hcz, h51, by omega, hpz⟩)
          have hle := (card_le_card hsub).trans (card_union_le R10 (nbF u ∩ R11))
          rw [hnbF_card u hu] at hle; dsimp only [n10]; omega
        · have hsub : nbF u ⊆ R01 ∪ (nbF u ∩ R11) := fun z hz => by
            obtain ⟨hcz, hpz, _, h6⟩ := hnb_prop z hz
            have h61 := h6 h10.2; have h5le := hta_le1 c5 z
            by_cases h5 : tCol c5 z + aCol c5 z = 1
            · exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_filter.mpr ⟨(mem_filter.mp hz).1, decide_eq_true hcz, h5, h61⟩⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hz).1, decide_eq_true hcz, by omega, h61, hpz⟩)
          have hle := (card_le_card hsub).trans (card_union_le R01 (nbF u ∩ R11))
          rw [hnbF_card u hu] at hle; dsimp only [n01]; omega
        · exact Nat.zero_le _
      have hsum_nb : ∑ u ∈ N, (nbF u ∩ R11).card ≤ ∑ z ∈ R11, pF z := by
        have hswap : ∑ u ∈ N, (nbF u ∩ R11).card = ∑ z ∈ R11, (N.filter fun u => z ∈ nbF u).card := by
          calc _ = ∑ u ∈ N, ∑ z ∈ R11, if z ∈ nbF u then 1 else 0 := sum_congr rfl fun u _ => by rw [← card_filter]; congr 1; ext z; simp only [mem_inter, mem_filter]; exact and_comm
            _ = ∑ z ∈ R11, ∑ u ∈ N, if z ∈ nbF u then 1 else 0 := sum_comm
            _ = _ := sum_congr rfl fun z _ => by rw [← card_filter]
        rw [hswap]; refine sum_le_sum fun z _ => ?_
        rw [hpF_eq z]
        have hbij_blk : (E_F0.filter fun e => z ∈ e.1).card = ((E_F0.filter fun e => z ∈ e.1).image Subtype.val).card :=
          (card_image_of_injective _ Subtype.val_injective).symm
        rw [hbij_blk]
        refine card_le_card_of_injOn (fun u => ({u, z} : Blk)) ?_ ?_
        · intro u hu; obtain ⟨_, h2⟩ := mem_filter.mp hu; obtain ⟨_, he, c, hcF, hfe⟩ := mem_filter.mp h2
          exact mem_image.mpr ⟨⟨{u, z}, he⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, c, hcF, hfe⟩, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩
        · intro u1 h1 u2 h2 heq
          have hu1z : u1 ≠ z := fun h => by
            obtain ⟨_, he, _, _, _⟩ := mem_filter.mp (mem_filter.mp h1).2
            rw [h] at he; have := h2L2 _ he; simp at this
          have hm : u1 ∈ ({u2, z} : Blk) := by dsimp only at heq; rw [← heq]; exact mem_insert_self _ _
          rcases mem_insert.mp hm with h | h; exact h; exact absurd (mem_singleton.mp h) hu1z
      have hsum_nat : (∑ u ∈ N, (if tCol c5 u + aCol c5 u = 0 ∧ tCol c6 u + aCol c6 u = 0 then pF u
          else if tCol c5 u + aCol c5 u = 0 ∧ tCol c6 u + aCol c6 u = 1 then pF u - n10
          else if tCol c5 u + aCol c5 u = 1 ∧ tCol c6 u + aCol c6 u = 0 then pF u - n01 else 0)) ≤
          ∑ z ∈ R, if critB z = true ∧ tCol c5 z + aCol c5 z = 1 ∧ tCol c6 z + aCol c6 z = 1 then pF z else 0 := by
        calc _ ≤ ∑ u ∈ N, (nbF u ∩ R11).card := sum_le_sum hov_per_u
          _ ≤ ∑ z ∈ R11, pF z := hsum_nb
          _ = _ := by dsimp only [R11]; rw [sum_filter]
      have hcast := Int.ofNat_le.mpr hsum_nat
      rw [Nat.cast_sum, Nat.cast_sum] at hcast
      have hcast2 : ∑ z ∈ R, (if critB z = true ∧ tCol c5 z + aCol c5 z = 1 ∧ tCol c6 z + aCol c6 z = 1 then (pF z : ℤ) else 0) =
          ∑ z ∈ R, ((if critB z = true ∧ tCol c5 z + aCol c5 z = 1 ∧ tCol c6 z + aCol c6 z = 1 then pF z else 0 : ℕ) : ℤ) :=
        sum_congr rfl fun _ _ => by split_ifs <;> simp
      rw [sub_nonpos]; dsimp only [R] at hcast hcast2; rw [hcast2]; exact hcast
    · -- hub_ntdF (size 6, choose 2 = 15)
      let KF : Spc := (univ.filter fun A : ↑K => c3 A ∈ F0).image Subtype.val
      have hKF_sub : KF ⊆ K := by intro T hT; obtain ⟨A, _, rfl⟩ := mem_image.mp hT; exact A.2
      have hKF_card : KF.card = mF := by
        rw [card_image_of_injective _ Subtype.val_injective]
        dsimp only [mF, mCol]; rw [← card_biUnion]
        · congr 1; ext A; simp
        · intro c1 _ c2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro A h1 h2
          exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hpb := pair_bound_subset_loc (K' := KF) hKF_sub h3 hlin N
      rw [hN6, hKF_card] at hpb
      have htdF_eq : ∀ u : Pt, (KF.filter fun T => u ∈ T).card = tdF u := fun u => by
        dsimp only [tdF]
        refine (card_bij (fun c hc => (mem_tCols_iff.mp (mem_inter.mp hc).1).choose.1) ?_ ?_ ?_).symm
        · intro c hc; obtain ⟨hct, hcF⟩ := mem_inter.mp hc
          set A := (mem_tCols_iff.mp hct).choose; obtain ⟨huA, hAc⟩ := (mem_tCols_iff.mp hct).choose_spec
          exact mem_filter.mpr ⟨mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hAc.symm ▸ hcF⟩, rfl⟩, huA⟩
        · intro c1 h1 c2 h2 heq
          have h1' := (mem_tCols_iff.mp (mem_inter.mp h1).1).choose_spec.2
          have h2' := (mem_tCols_iff.mp (mem_inter.mp h2).1).choose_spec.2
          have hsub : (mem_tCols_iff.mp (mem_inter.mp h1).1).choose = (mem_tCols_iff.mp (mem_inter.mp h2).1).choose := Subtype.ext heq
          rw [hsub] at h1'; exact h1'.symm.trans h2'
        · intro T hT; obtain ⟨hTKF, huT⟩ := mem_filter.mp hT; obtain ⟨A, hAF, rfl⟩ := mem_image.mp hTKF
          have hAcF : c3 A ∈ F0 := (mem_filter.mp hAF).2
          refine ⟨c3 A, mem_inter.mpr ⟨mem_tCols_iff.mpr ⟨A, huT, rfl⟩, hAcF⟩, ?_⟩
          set B := (mem_tCols_iff.mp (mem_inter.mpr ⟨mem_tCols_iff.mpr ⟨A, huT, rfl⟩, hAcF⟩ |> mem_inter.mp).1).choose
          obtain ⟨huB, hBc⟩ := (mem_tCols_iff.mp (mem_inter.mpr ⟨mem_tCols_iff.mpr ⟨A, huT, rfl⟩, hAcF⟩ |> mem_inter.mp).1).choose_spec
          by_contra hne; exact hc3 B A (fun h => hne (congrArg Subtype.val h)) ⟨u, mem_inter.mpr ⟨huB, huT⟩⟩ hBc
      have hs : ∑ v ∈ N, (2 * tdF v : ℤ) = ((2 * ∑ v ∈ N, (KF.filter fun T => v ∈ T).card : ℕ) : ℤ) := by
        rw [mul_sum]; push_cast; exact sum_congr rfl fun u _ => by rw [htdF_eq u]
      rw [hs]; have : (6 : ℕ).choose 2 = 15 := by decide
      omega
    · -- hub_ntd (size 6, choose 2 = 15, K \ {T5, T6})
      let K' := K \ {T5, T6}
      have hK'_card : K'.card = K.card - 2 := by
        have hsub : ({T5, T6} : Spc) ⊆ K := by intro T hT; rcases mem_insert.mp hT with rfl | h'; exact hT5K; exact mem_singleton.mp h' ▸ hT6K
        rw [card_sdiff_of_subset hsub, card_pair hT5_ne_T6]
      have hpb := pair_bound_subset_loc (K' := K') sdiff_subset h3 hlin N
      rw [hN6, hK'_card] at hpb
      have htd_eq : ∀ u ∈ N, (K'.filter fun T => u ∈ T).card = td K u := fun u hu => by
        congr 1; ext T; simp only [K', mem_filter, mem_sdiff, mem_insert, mem_singleton]
        refine ⟨fun ⟨⟨hTK, _⟩, huT⟩ => ⟨hTK, huT⟩, fun ⟨hTK, huT⟩ => ⟨⟨hTK, ?_⟩, huT⟩⟩
        rintro (rfl | rfl)
        · exact disjoint_left.mp hN_disj_56 hu (mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hu).1).1, huT⟩))
        · exact disjoint_left.mp hN_disj_56 hu (mem_union_right _ (mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hu).1).1, huT⟩))
      have hs : ∑ v ∈ N, (2 * (tdF v + tCol c5 v + tCol c6 v) : ℤ) =
          ((2 * ∑ v ∈ N, (K'.filter fun T => v ∈ T).card : ℕ) : ℤ) := by
        rw [mul_sum]; push_cast; refine sum_congr rfl fun u hu => ?_; have h1 := htd_split u; have h2 := htd_eq u hu; omega
      rw [hs]; have : (6 : ℕ).choose 2 = 15 := by decide
      omega
  · -- ==================== CASE (7, 1) ====================
    have hN6 : N.card = 6 := by omega
    obtain ⟨e4, he4_eq⟩ := card_eq_one.mp hac1
    have he4_mem : e4 ∈ univ.filter fun e : ↑L2 => v0 ∈ e.1 ∧ (f e).isSome := he4_eq ▸ mem_singleton_self e4
    obtain ⟨_, hv0_e4, hs_e4⟩ := mem_filter.mp he4_mem
    obtain ⟨c4, hc4_eq⟩ := Option.isSome_iff_exists.mp hs_e4
    obtain ⟨x0, hx0_ne_v0, he4_val⟩ := pair_other (h2L2 _ e4.2) hv0_e4
    have he4_L2 : ({v0, x0} : Blk) ∈ L2 := he4_val ▸ e4.2
    have he4_sub : (⟨{v0, x0}, he4_L2⟩ : ↑L2) = e4 := Subtype.ext he4_val.symm
    have hfe4 : f ⟨{v0, x0}, he4_L2⟩ = some c4 := he4_sub.symm ▸ hc4_eq
    have hc4_ne_c5 : c4 ≠ c5 := fun h =>
      disjoint_left.mp (hf.2 ⟨T5, hT5K⟩ e4 (by rw [hc4_eq, h])) hT5v0 hv0_e4
    have hc4_ne_c6 : c4 ≠ c6 := fun h =>
      disjoint_left.mp (hf.2 ⟨T6, hT6K⟩ e4 (by rw [hc4_eq, h])) hT6v0 hv0_e4
    let X0 : Finset Pt := {x0}
    have hX0_card : X0.card = 1 := card_singleton x0
    have hx0_notN : x0 ∉ N := fun h => by
      obtain ⟨_, he', hfn⟩ := mem_filter.mp h
      rw [hfe4] at hfn; simp at hfn
    have hx0_not56 : x0 ∉ R5 ∪ R6 := fun h => by
      have hL2x : ∀ T ∈ K, v0 ∈ T → x0 ∉ T := fun T hTK hv0T hxT => by
        have hsub : ({v0, x0} : Blk) ⊆ {v0, x0} ∩ T := fun q hq =>
          mem_inter.mpr ⟨hq, by rcases mem_insert.mp hq with rfl | hq'; exact hv0T; rw [mem_singleton.mp hq']; exact hxT⟩
        have hle1 := hL2_noK {v0, x0} he4_L2 T hTK
        have hge2 : 2 ≤ ({v0, x0} ∩ T).card := (h2L2 _ he4_L2) ▸ card_le_card hsub
        omega
      rcases mem_union.mp h with h5 | h6
      · exact hL2x T5 hT5K hT5v0 (mem_erase.mp h5).2
      · exact hL2x T6 hT6K hT6v0 (mem_erase.mp h6).2
    have hdNX : Disjoint N X0 := disjoint_singleton_right.mpr hx0_notN
    have hdX5 : Disjoint X0 R5 := disjoint_singleton_left.mpr fun h => hx0_not56 (mem_union_left _ h)
    have hdX6 : Disjoint X0 R6 := disjoint_singleton_left.mpr fun h => hx0_not56 (mem_union_right _ h)
    have hU_eq : N ∪ (X0 ∪ (R5 ∪ R6)) = univ.erase v0 := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x hx; rcases mem_union.mp hx with h | hx'
        · exact (mem_filter.mp h).1
        · rcases mem_union.mp hx' with hX | h56
          · rw [mem_singleton.mp hX]; exact mem_erase.mpr ⟨hx0_ne_v0, mem_univ _⟩
          · rcases mem_union.mp h56 with h5 | h6
            · exact mem_erase.mpr ⟨(mem_erase.mp h5).1, mem_univ _⟩
            · exact mem_erase.mpr ⟨(mem_erase.mp h6).1, mem_univ _⟩
      · rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdNX, hN_disj_56⟩),
            card_union_of_disjoint (disjoint_union_right.mpr ⟨hdX5, hdX6⟩),
            card_union_of_disjoint hd56, hN6, hX0_card, hR5_card, hR6_card,
            card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]
    have hR_eq : X0 ∪ (R5 ∪ R6) = (univ.erase v0) \ N := by
      rw [← hU_eq, union_sdiff_cancel_left (disjoint_union_right.mpr ⟨hdNX, hN_disj_56⟩)]
    have hv0_used : usedCols K L2 c3 f v0 = {c4, c5, c6} := by
      ext c; simp only [mem_usedCols_iff, mem_insert, mem_singleton]
      constructor
      · rintro (⟨A, hv0A, rfl⟩ | ⟨e, hv0e, hfe⟩)
        · have hA : A.1 ∈ ({T5, T6} : Spc) := hKv0_eq ▸ mem_filter.mpr ⟨A.2, hv0A⟩
          rcases mem_insert.mp hA with h | h
          · exact Or.inr (Or.inl (congrArg c3 (Subtype.ext h)))
          · exact Or.inr (Or.inr (congrArg c3 (Subtype.ext (mem_singleton.mp h))))
        · have he_eq : e = e4 := mem_singleton.mp (he4_eq ▸ mem_filter.mpr ⟨mem_univ _, hv0e, by simp [hfe]⟩)
          subst he_eq; rw [hc4_eq] at hfe; exact Or.inl (Option.some.inj hfe).symm
      · rintro (rfl | rfl | rfl)
        · exact Or.inr ⟨e4, hv0_e4, hc4_eq⟩
        · exact Or.inl ⟨⟨T5, hT5K⟩, hT5v0, rfl⟩
        · exact Or.inl ⟨⟨T6, hT6K⟩, hT6v0, rfl⟩
    let F0 : Finset (Fin 7) := univ \ {c4, c5, c6}
    have h456_card : ({c4, c5, c6} : Finset (Fin 7)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hc4_ne_c5, hc4_ne_c6]), card_pair hc5_ne_c6]
    have hF0_card : F0.card = 4 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h456_card]
    have hF0_disj : Disjoint F0 (usedCols K L2 c3 f v0) := by rw [hv0_used]; exact disjoint_sdiff_self_left
    let tdF : Pt → ℕ := fun x => (tCols K c3 x ∩ F0).card
    let pF : Pt → ℕ := fun x => (pCols L2 f x ∩ F0).card
    let critN : Pt → ℕ := fun x => if crit x then 1 else 0
    have htd_split : ∀ x : Pt, tdF x + tCol c4 x + tCol c5 x + tCol c6 x = td K x := fun x => by
      rw [← card_tCols hc3 x]
      have hpart := card_inter_add_card_sdiff (tCols K c3 x) F0
      have hsdiff : tCols K c3 x \ F0 = tCols K c3 x ∩ {c4, c5, c6} := by ext c; simp only [F0, mem_sdiff, mem_inter, mem_univ, true_and, not_not]
      rw [hsdiff] at hpart
      have h456 : (tCols K c3 x ∩ {c4, c5, c6}).card = tCol c4 x + tCol c5 x + tCol c6 x := by
        have h1 : (tCols K c3 x ∩ {c4, c5, c6}).card = ∑ γ ∈ ({c4, c5, c6} : Finset (Fin 7)), tCol γ x := by
          dsimp only [tCol]; rw [← card_filter]; congr 1; ext γ; simp only [mem_inter, mem_filter]; exact and_comm
        rw [h1, sum_insert (by simp [hc4_ne_c5, hc4_ne_c6]), sum_pair hc5_ne_c6]; ring
      dsimp only [tdF]; omega
    have hac_split : ∀ x : Pt, pF x + aCol c4 x + aCol c5 x + aCol c6 x = ac L2 f x := fun x => by
      rw [← card_pCols hf x]
      have hpart := card_inter_add_card_sdiff (pCols L2 f x) F0
      have hsdiff : pCols L2 f x \ F0 = pCols L2 f x ∩ {c4, c5, c6} := by ext c; simp only [F0, mem_sdiff, mem_inter, mem_univ, true_and, not_not]
      rw [hsdiff] at hpart
      have h456 : (pCols L2 f x ∩ {c4, c5, c6}).card = aCol c4 x + aCol c5 x + aCol c6 x := by
        have h1 : (pCols L2 f x ∩ {c4, c5, c6}).card = ∑ γ ∈ ({c4, c5, c6} : Finset (Fin 7)), aCol γ x := by
          dsimp only [aCol]; rw [← card_filter]; congr 1; ext γ; simp only [mem_inter, mem_filter]; exact and_comm
        rw [h1, sum_insert (by simp [hc4_ne_c5, hc4_ne_c6]), sum_pair hc5_ne_c6]; ring
      dsimp only [pF]; omega
    have hF0_N : ∀ u ∈ N, tdF u + pF u = 4 := fun u hu => by
      obtain ⟨_, heu, hfu⟩ := mem_filter.mp hu
      have hsub : F0 ⊆ usedCols K L2 c3 f u := fun c hc => hMove1 u heu hfu c (disjoint_left.mp hF0_disj hc)
      have hdisj_u : Disjoint (tCols K c3 u ∩ F0) (pCols L2 f u ∩ F0) :=
        (disjoint_tCols_pCols hf u).mono inter_subset_left inter_subset_left
      have hun_u : (tCols K c3 u ∩ F0) ∪ (pCols L2 f u ∩ F0) = F0 := by
        rw [← union_inter_distrib_right]; exact inter_eq_right.mpr hsub
      have hc := card_union_of_disjoint hdisj_u; rw [hun_u, hF0_card] at hc; exact hc.symm
    have hF0_all : ∀ x : Pt, tdF x + pF x ≤ 4 := fun x => by
      have hdisj_x : Disjoint (tCols K c3 x ∩ F0) (pCols L2 f x ∩ F0) :=
        (disjoint_tCols_pCols hf x).mono inter_subset_left inter_subset_left
      have hsub : (tCols K c3 x ∩ F0) ∪ (pCols L2 f x ∩ F0) ⊆ F0 := union_subset inter_subset_right inter_subset_right
      calc tdF x + pF x = ((tCols K c3 x ∩ F0) ∪ (pCols L2 f x ∩ F0)).card := (card_union_of_disjoint hdisj_x).symm
        _ ≤ F0.card := card_le_card hsub
        _ = 4 := hF0_card
    -- Key 3-line facts for (7,1):
    -- (1) If u ∈ N has crit u, then usedCols u = F0 (so c4, c5, c6 ∉ usedCols u, hence aCol c4/c5/c6 u = 0).
    have hN_crit_F0 : ∀ u ∈ N, crit u → usedCols K L2 c3 f u = F0 := fun u hu hcu => by
      obtain ⟨_, heu, hfu⟩ := mem_filter.mp hu
      have hsub : F0 ⊆ usedCols K L2 c3 f u := fun c hc => hMove1 u heu hfu c (disjoint_left.mp hF0_disj hc)
      have hle4 : (usedCols K L2 c3 f u).card ≤ 4 := by
        rw [card_usedCols hc3 hf u]; have := hcrit_deg u hcu; omega
      exact (eq_of_subset_of_card_le hsub (by rw [hF0_card]; exact hle4)).symm
    -- (2) No F0-edge can have both endpoints in N!
    have hF0_N_to_R : ∀ u ∈ N, ∀ z : Pt, ∀ c ∈ F0, ∀ he : ({u, z} : Blk) ∈ L2, f ⟨_, he⟩ = some c →
        z ∈ X0 ∪ (R5 ∪ R6) ∧ crit z ∧ usedCols K L2 c3 f u ∪ usedCols K L2 c3 f z = univ := by
      intro u hu z c hcF he hfe
      obtain ⟨_, he0, hfe0⟩ := mem_filter.mp hu
      obtain ⟨hcz, hU⟩ := hMove34 u z he0 hfe0 c (disjoint_left.mp hF0_disj hcF) he hfe
      have hzv0 : z ≠ v0 := fun h => by
        subst h; exact disjoint_left.mp hF0_disj hcF (mem_usedCols_iff.mpr (Or.inr ⟨⟨_, he⟩, mem_insert_of_mem (mem_singleton_self _), hfe⟩))
      have hz_notN : z ∉ N := fun hzN => by
        obtain ⟨_, he0z, hfe0z⟩ := mem_filter.mp hzN
        have he_comm : ({z, u} : Blk) ∈ L2 := pair_comm z u ▸ he
        have hsub_comm : (⟨{z, u}, he_comm⟩ : ↑L2) = ⟨{u, z}, he⟩ := Subtype.ext (pair_comm z u)
        obtain ⟨hcu, _⟩ := hMove34 z u he0z hfe0z c (disjoint_left.mp hF0_disj hcF) he_comm (hsub_comm.symm ▸ hfe)
        rw [hN_crit_F0 u hu hcu, hN_crit_F0 z hzN hcz, union_self] at hU
        have hc := congrArg Finset.card hU; rw [hF0_card, card_univ, Fintype.card_fin] at hc; omega
      exact ⟨hR_eq.symm ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzv0, mem_univ _⟩, hz_notN⟩, hcz, hU⟩
    -- Use critN x := if x ∉ N ∧ crit x then 1 else 0
    let critN : Pt → ℕ := fun x => if x ∉ N ∧ crit x then 1 else 0
    -- Move 5: a7 := decide (∃ u ∈ N, c4 ∉ usedCols u)
    let a7 : Bool := decide (∃ u ∈ N, c4 ∉ usedCols K L2 c3 f u)
    have ha7_spec : (a7 = true → tdF x0 + pF x0 = 4) ∧ (a7 = false → ∀ u ∈ N, tCol c4 u + aCol c4 u = 1) := by
      refine ⟨fun ha7t => ?_, fun ha7f u hu => ?_⟩
      · obtain ⟨u, huN, hc4u⟩ := of_decide_eq_true ha7t
        obtain ⟨_, heu, hfu⟩ := mem_filter.mp huN
        have hsub : F0 ⊆ usedCols K L2 c3 f x0 := by
          intro c hcF; by_contra hcx0
          have hc_ne4 : c ≠ c4 := fun h => disjoint_left.mp hF0_disj hcF (h ▸ hv0_used.symm ▸ mem_insert_self _ _)
          have hc_notv0 : c ∉ usedCols K L2 c3 f v0 := disjoint_left.mp hF0_disj hcF
          let eu : ↑L2 := ⟨{v0, u}, heu⟩
          have heu_ne : eu ≠ e4 := fun h => by have h1 : f eu = none := hfu; rw [h, hc4_eq] at h1; simp at h1
          let f1 := Function.update f e4 none
          let f2 := Function.update f1 e4 (some c)
          let f3 := Function.update f2 eu (some c4)
          have hf1 : ValidF K L2 c3 f1 := validF_setNone hf e4
          have hf2 : ValidF K L2 c3 f2 := validF_setSome hf1 e4 c fun x hx => by
            rw [he4_val] at hx; rcases mem_insert.mp hx with hxv | hx'
            · rw [hxv]; exact fun h => hc_notv0 (usedCols_setNone_subset e4 v0 h)
            · rw [mem_singleton.mp hx']; exact fun h => hcx0 (usedCols_setNone_subset e4 x0 h)
          have hf3 : ValidF K L2 c3 f3 := validF_setSome hf2 eu c4 fun x hx => by
            rcases mem_insert.mp hx with hxv | hx'
            · rw [hxv]; intro h; rcases mem_usedCols_iff.mp h with hT | ⟨e', hv0e', hfe'⟩
              · exact not_mem_usedCols_setNone_self hf e4 c4 hc4_eq v0 hv0_e4 (mem_usedCols_iff.mpr (Or.inl hT))
              · by_cases he' : e' = e4
                · subst he'; simp [f2] at hfe'; exact hc_ne4 hfe'
                · dsimp only [f2] at hfe'; rw [Function.update_of_ne he'] at hfe'
                  exact not_mem_usedCols_setNone_self hf e4 c4 hc4_eq v0 hv0_e4 (mem_usedCols_iff.mpr (Or.inr ⟨e', hv0e', hfe'⟩))
            · rw [mem_singleton.mp hx']; intro h; rcases mem_usedCols_iff.mp h with hT | ⟨e', hue', hfe'⟩
              · exact hc4u (mem_usedCols_iff.mpr (Or.inl hT))
              · by_cases he' : e' = e4
                · subst he'; simp [f2] at hfe'; exact hc_ne4 hfe'
                · dsimp only [f2] at hfe'; rw [Function.update_of_ne he'] at hfe'
                  dsimp only [f1] at hfe'; rw [Function.update_of_ne he'] at hfe'
                  exact hc4u (mem_usedCols_iff.mpr (Or.inr ⟨e', hue', hfe'⟩))
          have hsc := hno_better c3 f3 hc3 hbal hf3
          have hf1_e4 : f1 e4 = none := Function.update_self e4 none f
          have hf2_eu : f2 eu = none := by
            dsimp only [f2, f1]; rw [Function.update_of_ne heu_ne, Function.update_of_ne heu_ne]; exact hfu
          have hac_f2 : ∀ x : Pt, ac L2 f2 x = ac L2 f x := fun x => by
            dsimp only [f2, f1]; rw [ac_setSome _ e4 c hf1_e4 x, ac_setNone f e4 hs_e4 x]
            by_cases hx : x ∈ e4.1
            · have hpos : 1 ≤ ac L2 f x := card_pos.mpr ⟨e4, mem_filter.mpr ⟨mem_univ _, hx, hs_e4⟩⟩
              rw [if_pos hx]; omega
            · rw [if_neg hx]; omega
          have hac_f3 : ∀ x : Pt, ac L2 f3 x = ac L2 f x + if x ∈ eu.1 then 1 else 0 := fun x => by
            dsimp only [f3]; rw [ac_setSome f2 eu c4 hf2_eu x, hac_f2 x]
          have hex_le : ∀ x : Pt, excess f3 x ≤ excess f x := fun x => by dsimp only [excess]; rw [hac_f3 x]; omega
          have hex_v0 : excess f3 v0 + 1 = excess f v0 := by
            dsimp only [excess]; rw [hac_f3 v0, if_pos (mem_insert_self _ _)]; omega
          have hsum_ex : (∑ x : Pt, (excess f3 x : ℤ)) + 1 ≤ ∑ x : Pt, (excess f x : ℤ) := by
            have h1 : (∑ x ∈ univ.erase v0, (excess f3 x : ℤ)) ≤ ∑ x ∈ univ.erase v0, (excess f x : ℤ) :=
              sum_le_sum fun x _ => Int.ofNat_le.mpr (hex_le x)
            have hs1 := add_sum_erase univ (fun x => (excess f3 x : ℤ)) (mem_univ v0)
            have hs2 := add_sum_erase univ (fun x => (excess f x : ℤ)) (mem_univ v0)
            omega
          have habs_pos : 1 ≤ absCount L2 f := card_pos.mpr ⟨e4, mem_filter.mpr ⟨mem_univ _, hs_e4⟩⟩
          have habs : absCount L2 f3 = absCount L2 f + 1 := by
            dsimp only [f3, f2, f1]
            rw [absCount_setSome _ eu c4 hf2_eu, absCount_setSome _ e4 c hf1_e4, absCount_setNone f e4 hs_e4]; omega
          dsimp only [score] at hsc; omega
        have hdisj_x : Disjoint (tCols K c3 x0 ∩ F0) (pCols L2 f x0 ∩ F0) :=
          (disjoint_tCols_pCols hf x0).mono inter_subset_left inter_subset_left
        have hun_x : (tCols K c3 x0 ∩ F0) ∪ (pCols L2 f x0 ∩ F0) = F0 := by
          rw [← union_inter_distrib_right]; exact inter_eq_right.mpr hsub
        have hc := card_union_of_disjoint hdisj_x; rw [hun_x, hF0_card] at hc; exact hc.symm
      · have hnot : ¬ ∃ u ∈ N, c4 ∉ usedCols K L2 c3 f u := of_decide_eq_false ha7f
        push Not at hnot
        have hc4u := hnot u hu
        have hle1 := hta_le1 c4 u; dsimp only [tCol, aCol] at hle1 ⊢
        rcases mem_union.mp hc4u with h1 | h2; { simp [h1] at hle1 ⊢; omega }; { simp [h2] at hle1 ⊢; omega }
    -- Color counts mF, m4, m5, m6 and big ∈ {0,1,2,3,4}
    let mF : ℕ := ∑ γ ∈ F0, mCol γ
    let m4 : ℕ := mCol c4
    let m5 : ℕ := mCol c5
    let m6 : ℕ := mCol c6
    have hm_sum : mF + m4 + m5 + m6 = K.card := by
      have h1 : (univ : Finset (Fin 7)) = F0 ∪ {c4, c5, c6} := by ext c; simp only [F0, mem_univ, mem_union, mem_sdiff, true_and, true_iff]; exact (em _).symm
      rw [← hsum_mCol, h1, sum_union disjoint_sdiff_self_left, sum_insert (by simp [hc4_ne_c5, hc4_ne_c6]), sum_pair hc5_ne_c6]
      dsimp only [mF, m4, m5, m6]; ring
    have hm5_ge1 : 1 ≤ m5 := card_pos.mpr ⟨⟨T5, hT5K⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hm6_ge1 : 1 ≤ m6 := card_pos.mpr ⟨⟨T6, hT6K⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have ht4_v0 : tCol c4 v0 = 0 := by
      dsimp only [tCol]; rw [if_neg]; intro h
      exact disjoint_left.mp (disjoint_tCols_pCols hf v0) h (mem_pCols_iff.mpr ⟨e4, hv0_e4, hc4_eq⟩)
    have hm4_lt4 : m4 < 4 := by have := hmCol_le3 c4 ht4_v0; omega
    have hmF_lt10 : mF < 10 := by
      obtain ⟨γ0, hγ0⟩ := hbal
      by_cases h0 : γ0 ∈ F0
      · have hs := add_sum_erase F0 mCol h0
        have h0_le3 : mCol γ0 ≤ 3 := hmCol_le3 γ0 (by
          dsimp only [tCol]; rw [if_neg]; intro h; exact disjoint_left.mp hF0_disj h0 (mem_union_left _ h))
        have hrest : ∑ γ ∈ F0.erase γ0, mCol γ ≤ 6 := by
          calc _ ≤ ∑ _ ∈ F0.erase γ0, 2 := sum_le_sum fun γ hγ => hγ0 γ (mem_erase.mp hγ).1
            _ = 6 := by rw [sum_const, card_erase_of_mem h0, hF0_card]; decide
        dsimp only [mF]; omega
      · have : mF ≤ 8 := calc mF ≤ ∑ _ ∈ F0, 2 := sum_le_sum fun γ hγ => hγ0 γ (fun h => h0 (h ▸ hγ))
          _ = 8 := by rw [sum_const, hF0_card]; decide
        omega
    -- Determine exact `big` ∈ 0..4 and witness `γ0_big` when `big = 1`!
    have hbig_ex : ∃ big < 5,
        ((big = 0 → ∀ γ : Fin 7, mCol γ ≤ 2) ∧
         (big = 1 → ∃ γ0 ∈ F0, mCol γ0 = 3 ∧ ∀ γ : Fin 7, γ ≠ γ0 → mCol γ ≤ 2) ∧
         (big = 2 → 3 ≤ m4 ∧ ∀ γ : Fin 7, γ ≠ c4 → mCol γ ≤ 2) ∧
         (big = 3 → 3 ≤ m5 ∧ ∀ γ : Fin 7, γ ≠ c5 → mCol γ ≤ 2) ∧
         (big = 4 → 3 ≤ m6 ∧ ∀ γ : Fin 7, γ ≠ c6 → mCol γ ≤ 2)) := by
      by_cases hall2 : ∀ γ : Fin 7, mCol γ ≤ 2
      · exact ⟨0, by decide, fun _ => hall2, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
      · obtain ⟨γ0, hγ0⟩ := hbal
        have hge3 : 3 ≤ mCol γ0 := by
          by_contra hlt; apply hall2; intro γ; by_cases h : γ = γ0; subst h; omega; exact hγ0 γ h
        by_cases h4 : γ0 = c4
        · subst h4; exact ⟨2, by decide, fun h => by omega, fun h => by omega, fun _ => ⟨hge3, hγ0⟩, fun h => by omega, fun h => by omega⟩
        · by_cases h5 : γ0 = c5
          · subst h5; exact ⟨3, by decide, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨hge3, hγ0⟩, fun h => by omega⟩
          · by_cases h6 : γ0 = c6
            · subst h6; exact ⟨4, by decide, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨hge3, hγ0⟩⟩
            · have hF0m : γ0 ∈ F0 := mem_sdiff.mpr ⟨mem_univ _, by simp [h4, h5, h6]⟩
              have hle3 : mCol γ0 ≤ 3 := hmCol_le3 γ0 (by
                dsimp only [tCol]; rw [if_neg]; intro h; exact disjoint_left.mp hF0_disj hF0m (mem_union_left _ h))
              exact ⟨1, by decide, fun h => by omega, fun _ => ⟨γ0, hF0m, by omega, hγ0⟩, fun h => by omega, fun h => by omega, fun h => by omega⟩
    obtain ⟨big, hbig_lt5, hbig_spec⟩ := hbig_ex
    have hbig_cond :
        (big = 0 → mF ≤ 8 ∧ m4 ≤ 2 ∧ m5 ≤ 2 ∧ m6 ≤ 2) ∧
        (big = 1 → m4 ≤ 2 ∧ m5 ≤ 2 ∧ m6 ≤ 2) ∧
        (big = 2 → mF ≤ 8 ∧ 3 ≤ m4 ∧ m5 ≤ 2 ∧ m6 ≤ 2) ∧
        (big = 3 → mF ≤ 8 ∧ m4 ≤ 2 ∧ 3 ≤ m5 ∧ m6 ≤ 2) ∧
        (big = 4 → mF ≤ 8 ∧ m4 ≤ 2 ∧ m5 ≤ 2 ∧ 3 ≤ m6) := by
      have hF_le8 : ∀ (h : ∀ γ ∈ F0, mCol γ ≤ 2), mF ≤ 8 := fun h =>
        (sum_le_sum h).trans (by rw [sum_const, hF0_card]; decide)
      refine ⟨fun hb => by have h := hbig_spec.1 hb; exact ⟨hF_le8 fun γ _ => h γ, h c4, h c5, h c6⟩,
        fun hb => by obtain ⟨γ0, hγ0F, _, h⟩ := hbig_spec.2.1 hb
                     have hn4 : c4 ≠ γ0 := fun heq => (mem_sdiff.mp hγ0F).2 (heq ▸ mem_insert_self _ _)
                     have hn5 : c5 ≠ γ0 := fun heq => (mem_sdiff.mp hγ0F).2 (heq ▸ mem_insert_of_mem (mem_insert_self _ _))
                     have hn6 : c6 ≠ γ0 := fun heq => (mem_sdiff.mp hγ0F).2 (heq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                     exact ⟨h c4 hn4, h c5 hn5, h c6 hn6⟩,
        fun hb => by obtain ⟨h3', h⟩ := hbig_spec.2.2.1 hb
                     exact ⟨hF_le8 fun γ hγ => h γ (fun heq => (mem_sdiff.mp hγ).2 (heq ▸ mem_insert_self _ _)), h3', h c5 hc4_ne_c5.symm, h c6 hc4_ne_c6.symm⟩,
        fun hb => by obtain ⟨h3', h⟩ := hbig_spec.2.2.2.1 hb
                     exact ⟨hF_le8 fun γ hγ => h γ (fun heq => (mem_sdiff.mp hγ).2 (heq ▸ mem_insert_of_mem (mem_insert_self _ _))), h c4 hc4_ne_c5, h3', h c6 hc5_ne_c6.symm⟩,
        fun hb => by obtain ⟨h3', h⟩ := hbig_spec.2.2.2.2 hb
                     exact ⟨hF_le8 fun γ hγ => h γ (fun heq => (mem_sdiff.mp hγ).2 (heq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))), h c4 hc4_ne_c6, h c5 hc5_ne_c6, h3'⟩⟩
    -- S_td5 = (N ∪ X0).filter (td K = 5) in (7, 1) since N ∪ X0 is ALL 7 L2-neighbors of v0!
    have hNX_eq_L2v0 : ∀ v ∈ univ.erase v0, v ∈ N ∪ X0 ↔ ({v0, v} : Blk) ∈ L2 := fun v hv => by
      constructor
      · intro h; rcases mem_union.mp h with hN | hX
        · exact (mem_filter.mp hN).2.choose
        · rw [mem_singleton.mp hX]; exact he4_L2
      · intro hev
        by_cases hf0 : f ⟨{v0, v}, hev⟩ = none
        · exact mem_union_left _ (mem_filter.mpr ⟨hv, hev, hf0⟩)
        · have hm : (⟨{v0, v}, hev⟩ : ↑L2) ∈ univ.filter fun e : ↑L2 => v0 ∈ e.1 ∧ (f e).isSome :=
            mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _, Option.isSome_iff_ne_none.mpr hf0⟩
          have heq : (⟨{v0, v}, hev⟩ : ↑L2) = e4 := mem_singleton.mp (he4_eq ▸ hm)
          have hset : ({v0, v} : Blk) = {v0, x0} := (congrArg Subtype.val heq).trans he4_val
          have hvne : v ≠ v0 := (mem_erase.mp hv).1
          have hmem : v ∈ ({v0, x0} : Blk) := hset ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hmem with h | h; exact absurd h hvne; exact mem_union_right _ (mem_singleton.mpr (mem_singleton.mp h))
    have hS_td5_eq : S_td5 = (N ∪ X0).filter fun v => td K v = 5 := by
      ext v; simp only [S_td5, mem_filter]
      constructor
      · rintro ⟨hv, hev, h5⟩; exact ⟨(hNX_eq_L2v0 v hv).mpr hev, h5⟩
      · rintro ⟨hNX, h5⟩
        have hv : v ∈ univ.erase v0 := by
          rcases mem_union.mp hNX with hN | hX; exact (mem_filter.mp hN).1; rw [mem_singleton.mp hX]; exact mem_erase.mpr ⟨hx0_ne_v0, mem_univ _⟩
        exact ⟨hv, (hNX_eq_L2v0 v hv).mp hNX, h5⟩
    let i5 : ℕ := S_td5.card
    let dm : ℕ := if i5 ≤ 1 then 0 else if i5 = 2 then 1 else 2
    have hdm_lt3 : dm < 3 := by dsimp only [dm]; split_ifs <;> omega
    -- nC, sa4, sa5, sa6, spF and their exact bounds when a7 = true!
    let R := X0 ∪ (R5 ∪ R6)
    let nC : ℕ := ∑ v ∈ R, critN v
    let sa4 : ℕ := ∑ v ∈ N ∪ R, aCol c4 v
    let sa5 : ℕ := ∑ v ∈ N ∪ R, aCol c5 v
    let sa6 : ℕ := ∑ v ∈ N ∪ R, aCol c6 v
    let spF : ℕ := ∑ v ∈ N ∪ R, pF v
    -- Crucial 4-line bound: when a7 = true, x0 is NOT crit AND nC ≤ 3 (else pair bound on N ∪ X0 fails!)
    have hx0_not_crit_of_a7 : a7 = true → ¬ crit x0 := fun ha7t hcx0 => by
      have h1 := hcrit_deg x0 hcx0; have h2 := ha7_spec.1 ha7t
      have h3' := htd_split x0; have h4' := hac_split x0
      have ha4x : aCol c4 x0 = 1 := by dsimp only [aCol]; rw [if_pos (mem_pCols_iff.mpr ⟨e4, he4_val ▸ mem_insert_of_mem (mem_singleton_self _), hc4_eq⟩)]
      omega
    have hnC_le3 : a7 = true → nC ≤ 3 := fun ha7t => by
      by_contra hgt3
      have hx0_0 : critN x0 = 0 := by dsimp only [critN]; rw [if_neg]; intro ⟨_, hc⟩; exact hx0_not_crit_of_a7 ha7t hc
      have h56_le4 : ∑ v ∈ R5 ∪ R6, critN v ≤ 4 := by
        calc _ ≤ ∑ _ ∈ R5 ∪ R6, 1 := sum_le_sum fun v _ => by dsimp only [critN]; split_ifs <;> omega
          _ = 4 := by rw [sum_const, card_union_of_disjoint hd56, hR5_card, hR6_card]; decide
      have hnC_eq : nC = ∑ v ∈ R5 ∪ R6, critN v := by
        dsimp only [nC, R]; rw [sum_union (disjoint_union_right.mpr ⟨hdX5, hdX6⟩), sum_singleton, hx0_0, zero_add]
      have hall_crit56 : ∀ r ∈ R5 ∪ R6, crit r := fun r hr => by
        by_contra hnc
        have hr0 : critN r = 0 := by dsimp only [critN]; rw [if_neg]; intro ⟨_, h⟩; exact hnc h
        have hs := add_sum_erase (R5 ∪ R6) critN hr
        have hle3 : ∑ v ∈ (R5 ∪ R6).erase r, critN v ≤ 3 := by
          calc _ ≤ ∑ _ ∈ (R5 ∪ R6).erase r, 1 := sum_le_sum fun v _ => by dsimp only [critN]; split_ifs <;> omega
            _ = 3 := by rw [sum_const, card_erase_of_mem hr, card_union_of_disjoint hd56, hR5_card, hR6_card]; decide
        omega
      have hsum56_td : ∑ r ∈ R5 ∪ R6, td K r = 8 := by
        calc _ = ∑ _ ∈ R5 ∪ R6, 2 := sum_congr rfl fun r hr => (hcrit_deg r (hall_crit56 r hr)).1
          _ = 8 := by rw [sum_const, card_union_of_disjoint hd56, hR5_card, hR6_card]; decide
      have hsum_all_td : ∑ x : Pt, td K x = 3 * K.card := by
        calc _ = ∑ x : Pt, ∑ T ∈ K, if x ∈ T then 1 else 0 := sum_congr rfl fun _ _ => by unfold td; rw [← card_filter]
          _ = ∑ T ∈ K, ∑ x : Pt, if x ∈ T then 1 else 0 := sum_comm
          _ = ∑ T ∈ K, T.card := sum_congr rfl fun T _ => by rw [← card_filter]; congr 1; ext x; simp
          _ = 3 * K.card := by rw [sum_congr rfl fun T hT => h3 T hT, sum_const, smul_eq_mul, mul_comm]
      have hNX_td : ∑ v ∈ N ∪ X0, td K v = 3 * K.card - 10 := by
        have hs := add_sum_erase univ (td K) (mem_univ v0)
        have hsplit : univ.erase v0 = (N ∪ X0) ∪ (R5 ∪ R6) := by rw [← hU_eq, union_assoc]
        have hdisj_NX56 : Disjoint (N ∪ X0) (R5 ∪ R6) :=
          disjoint_union_left.mpr ⟨hN_disj_56, disjoint_union_right.mpr ⟨hdX5, hdX6⟩⟩
        rw [hsplit, sum_union hdisj_NX56, hsum56_td] at hs
        have := hv0_params.1; omega
      let K' := K \ {T5, T6}
      have hK'_card : K'.card = K.card - 2 := by
        have hsub : ({T5, T6} : Spc) ⊆ K := by intro T hT; rcases mem_insert.mp hT with rfl | h'; exact hT5K; exact mem_singleton.mp h' ▸ hT6K
        rw [card_sdiff_of_subset hsub, card_pair hT5_ne_T6]
      have hpb := pair_bound_subset_loc (K' := K') sdiff_subset h3 hlin (N ∪ X0)
      have hNX_card : (N ∪ X0).card = 7 := by rw [card_union_of_disjoint hdNX, hN6, hX0_card]
      have htd_eq : ∀ v ∈ N ∪ X0, (K'.filter fun T => v ∈ T).card = td K v := fun v hv => by
        congr 1; ext T; simp only [K', mem_filter, mem_sdiff, mem_insert, mem_singleton]
        refine ⟨fun ⟨⟨hTK, _⟩, hvT⟩ => ⟨hTK, hvT⟩, fun ⟨hTK, hvT⟩ => ⟨⟨hTK, ?_⟩, hvT⟩⟩
        have hv_ne : v ≠ v0 := by rcases mem_union.mp hv with hN | hX; exact (mem_erase.mp (mem_filter.mp hN).1).1; rw [mem_singleton.mp hX]; exact hx0_ne_v0
        have hdisj_NX56 : Disjoint (N ∪ X0) (R5 ∪ R6) := disjoint_union_left.mpr ⟨hN_disj_56, disjoint_union_right.mpr ⟨hdX5, hdX6⟩⟩
        rintro (rfl | rfl)
        · exact disjoint_left.mp hdisj_NX56 hv (mem_union_left _ (mem_erase.mpr ⟨hv_ne, hvT⟩))
        · exact disjoint_left.mp hdisj_NX56 hv (mem_union_right _ (mem_erase.mpr ⟨hv_ne, hvT⟩))
      rw [sum_congr rfl htd_eq, hNX_td, hNX_card, hK'_card] at hpb
      have : (7 : ℕ).choose 2 = 21 := by decide
      omega
    have hpF_le_nC : ∀ u ∈ N, pF u ≤ nC := fun u hu => by
      have hnC_card : nC = (R.filter fun z => critN z = 1).card := by
        dsimp only [nC]; rw [card_filter]; refine sum_congr rfl fun z _ => ?_; dsimp only [critN]; by_cases hc : z ∉ N ∧ crit z <;> simp [hc]
      rw [hnC_card]; dsimp only [pF]
      refine card_le_card_of_injOn (fun c =>
        if h : c ∈ pCols L2 f u ∩ F0 then
          (pair_other (h2L2 _ (mem_pCols_iff.mp (mem_inter.mp h).1).choose.2)
            (mem_pCols_iff.mp (mem_inter.mp h).1).choose_spec.1).choose
        else v0) ?_ ?_
      · intro c hc; have hc' : c ∈ pCols L2 f u ∩ F0 := hc; dsimp only; rw [dif_pos hc']
        set e := (mem_pCols_iff.mp (mem_inter.mp hc').1).choose
        obtain ⟨hue, hfe⟩ := (mem_pCols_iff.mp (mem_inter.mp hc').1).choose_spec
        set z := (pair_other (h2L2 _ e.2) hue).choose
        obtain ⟨_, he_eq⟩ := (pair_other (h2L2 _ e.2) hue).choose_spec
        have hsub : (⟨{u, z}, he_eq ▸ e.2⟩ : ↑L2) = e := Subtype.ext he_eq.symm
        obtain ⟨hzR, hcz, _⟩ := hF0_N_to_R u hu z c (mem_inter.mp hc').2 (he_eq ▸ e.2) (hsub.symm ▸ hfe)
        have hz_notN : z ∉ N := (mem_sdiff.mp (hR_eq ▸ hzR)).2
        exact mem_filter.mpr ⟨hzR, by dsimp only [critN]; rw [if_pos ⟨hz_notN, hcz⟩]⟩
      · intro c1 h1 c2 h2 heq
        have h1' : c1 ∈ pCols L2 f u ∩ F0 := h1; have h2' : c2 ∈ pCols L2 f u ∩ F0 := h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        set e1 := (mem_pCols_iff.mp (mem_inter.mp h1').1).choose
        obtain ⟨hu1, hf1'⟩ := (mem_pCols_iff.mp (mem_inter.mp h1').1).choose_spec
        set e2 := (mem_pCols_iff.mp (mem_inter.mp h2').1).choose
        obtain ⟨hu2, hf2'⟩ := (mem_pCols_iff.mp (mem_inter.mp h2').1).choose_spec
        have he1 := (pair_other (h2L2 _ e1.2) hu1).choose_spec.2
        have he2 := (pair_other (h2L2 _ e2.2) hu2).choose_spec.2
        have he_eq : e1 = e2 := Subtype.ext (he1.trans (by rw [heq]; exact he2.symm))
        have hf1'' : f e1 = some c1 := hf1'
        rw [he_eq] at hf1''; exact Option.some.inj (hf1''.symm.trans hf2')
    -- Balancedness-preserving triangle recoloring (Move 6!)
    let KF : Spc := (univ.filter fun A : ↑K => c3 A ∈ F0).image Subtype.val
    have hKF_sub : KF ⊆ K := by intro T hT; obtain ⟨A, _, rfl⟩ := mem_image.mp hT; exact A.2
    have hKF_card : KF.card = mF := by
      rw [card_image_of_injective _ Subtype.val_injective]
      dsimp only [mF, mCol]; rw [← card_biUnion]
      · congr 1; ext A; simp
      · intro c1 _ c2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro A h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have htdF_KF : ∀ u : Pt, (KF.filter fun T => u ∈ T).card = tdF u := fun u => by
      dsimp only [tdF]
      refine (card_bij (fun c hc => (mem_tCols_iff.mp (mem_inter.mp hc).1).choose.1) ?_ ?_ ?_).symm
      · intro c hc; obtain ⟨hct, hcF⟩ := mem_inter.mp hc
        set A := (mem_tCols_iff.mp hct).choose; obtain ⟨huA, hAc⟩ := (mem_tCols_iff.mp hct).choose_spec
        exact mem_filter.mpr ⟨mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hAc.symm ▸ hcF⟩, rfl⟩, huA⟩
      · intro c1 h1 c2 h2 heq
        have h1' := (mem_tCols_iff.mp (mem_inter.mp h1).1).choose_spec.2
        have h2' := (mem_tCols_iff.mp (mem_inter.mp h2).1).choose_spec.2
        have hsub : (mem_tCols_iff.mp (mem_inter.mp h1).1).choose = (mem_tCols_iff.mp (mem_inter.mp h2).1).choose := Subtype.ext heq
        rw [hsub] at h1'; exact h1'.symm.trans h2'
      · intro T hT; obtain ⟨hTKF, huT⟩ := mem_filter.mp hT; obtain ⟨A, hAF, rfl⟩ := mem_image.mp hTKF
        have hAcF : c3 A ∈ F0 := (mem_filter.mp hAF).2
        refine ⟨c3 A, mem_inter.mpr ⟨mem_tCols_iff.mpr ⟨A, huT, rfl⟩, hAcF⟩, ?_⟩
        set B := (mem_tCols_iff.mp (mem_inter.mpr ⟨mem_tCols_iff.mpr ⟨A, huT, rfl⟩, hAcF⟩ |> mem_inter.mp).1).choose
        obtain ⟨huB, hBc⟩ := (mem_tCols_iff.mp (mem_inter.mpr ⟨mem_tCols_iff.mpr ⟨A, huT, rfl⟩, hAcF⟩ |> mem_inter.mp).1).choose_spec
        by_contra hne; exact hc3 B A (fun h => hne (congrArg Subtype.val h)) ⟨u, mem_inter.mpr ⟨huB, huT⟩⟩ hBc
    -- Core Move 6 single-triple recoloring lemma: if T ∈ KF can be recolored to γ ∈ {c4, c5, c6} preserving BalancedC3, then T hits V_γ!
    have hRecolor_KF : ∀ (A : ↑K) (γ : Fin 7), c3 A ∈ F0 → (γ = c4 ∨ γ = c5 ∨ γ = c6) →
        BalancedC3 K (Function.update c3 A γ) →
        ∃ v ∈ A.1, γ ∈ usedCols K L2 c3 f v := by
      intro A γ hAF hγ456 hbal'; by_contra hno; push Not at hno
      have hv0_notA : v0 ∉ A.1 := fun hv0A =>
        disjoint_left.mp hF0_disj hAF (mem_union_left _ (mem_tCols_iff.mpr ⟨A, hv0A, rfl⟩))
      -- First prove A.1 ∩ N is nonempty! (Otherwise A.1 ⊆ R = {x0} ∪ R5 ∪ R6 forces x0 ∈ A.1, A.1 ∩ R5 ≠ ∅, A.1 ∩ R6 ≠ ∅, hitting ALL of V4, V5, V6!)
      have hAN_ne : ∃ u ∈ N, u ∈ A.1 := by
        by_contra hnoN; push Not at hnoN
        have hsubR : A.1 ⊆ X0 ∪ (R5 ∪ R6) := fun v hv => by
          have hv0 : v ≠ v0 := fun h => hv0_notA (h ▸ hv)
          have hmem : v ∈ N ∪ (X0 ∪ (R5 ∪ R6)) := hU_eq.symm ▸ mem_erase.mpr ⟨hv0, mem_univ _⟩
          exact (mem_union.mp hmem).resolve_left fun hN => hnoN v hN hv
        have hle5 : (A.1 ∩ R5).card ≤ 1 := by
          have hne5 : A.1 ≠ T5 := fun h => hv0_notA (h ▸ hT5v0)
          exact (card_le_card (inter_subset_inter_left (erase_subset v0 T5))).trans (hlin A.1 A.2 T5 hT5K hne5)
        have hle6 : (A.1 ∩ R6).card ≤ 1 := by
          have hne6 : A.1 ≠ T6 := fun h => hv0_notA (h ▸ hT6v0)
          exact (card_le_card (inter_subset_inter_left (erase_subset v0 T6))).trans (hlin A.1 A.2 T6 hT6K hne6)
        have hleX : (A.1 ∩ X0).card ≤ 1 := (card_le_card inter_subset_right).trans (by rw [hX0_card])
        have hsum3 : (A.1 ∩ X0).card + (A.1 ∩ R5).card + (A.1 ∩ R6).card = 3 := by
          have h1 : A.1 = (A.1 ∩ X0) ∪ ((A.1 ∩ R5) ∪ (A.1 ∩ R6)) := by
            ext v; simp only [mem_union, mem_inter]; constructor
            · intro hv; rcases mem_union.mp (hsubR hv) with hX | h56
              · exact Or.inl ⟨hv, hX⟩
              · rcases mem_union.mp h56 with h5 | h6; exact Or.inr (Or.inl ⟨hv, h5⟩); exact Or.inr (Or.inr ⟨hv, h6⟩)
            · rintro (⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
          have hd1 : Disjoint (A.1 ∩ X0) ((A.1 ∩ R5) ∪ (A.1 ∩ R6)) :=
            disjoint_union_right.mpr ⟨hdX5.mono inter_subset_right inter_subset_right, hdX6.mono inter_subset_right inter_subset_right⟩
          have hd2 : Disjoint (A.1 ∩ R5) (A.1 ∩ R6) := hd56.mono inter_subset_right inter_subset_right
          have hc := congrArg Finset.card h1
          rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2, h3 A.1 A.2] at hc; omega
        rcases hγ456 with rfl | rfl | rfl
        · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (A.1 ∩ X0).card)
          obtain ⟨hvA, hvX⟩ := mem_inter.mp hv; rw [mem_singleton.mp hvX] at hvA
          exact hno x0 hvA (mem_usedCols_iff.mpr (Or.inr ⟨e4, he4_val ▸ mem_insert_of_mem (mem_singleton_self _), hc4_eq⟩))
        · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (A.1 ∩ R5).card)
          obtain ⟨hvA, hv5⟩ := mem_inter.mp hv
          exact hno v hvA (mem_union_left _ (mem_tCols_iff.mpr ⟨⟨T5, hT5K⟩, (mem_erase.mp hv5).2, rfl⟩))
        · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (A.1 ∩ R6).card)
          obtain ⟨hvA, hv6⟩ := mem_inter.mp hv
          exact hno v hvA (mem_union_left _ (mem_tCols_iff.mpr ⟨⟨T6, hT6K⟩, (mem_erase.mp hv6).2, rfl⟩))
      obtain ⟨u, huN, huA⟩ := hAN_ne
      obtain ⟨_, heu, hfu⟩ := mem_filter.mp huN
      let c := c3 A
      have hc_ne_γ : c ≠ γ := fun h => disjoint_left.mp hF0_disj hAF (by
        rw [hv0_used]; rcases hγ456 with rfl|rfl|rfl <;> (dsimp only [c] at h; rw [h]; simp))
      let c3' := Function.update c3 A γ
      let eu : ↑L2 := ⟨{v0, u}, heu⟩
      let f' := Function.update f eu (some c)
      have hc3' : ValidC3 K c3' := fun B1 B2 hne ⟨x, hx⟩ => by
        obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
        by_cases h1 : B1 = A
        · subst h1; dsimp only [c3']; rw [Function.update_self, Function.update_of_ne hne.symm]
          intro hγB; exact hno x hx1 (mem_union_left _ (mem_tCols_iff.mpr ⟨B2, hx2, hγB.symm⟩))
        · by_cases h2 : B2 = A
          · subst h2; dsimp only [c3']; rw [Function.update_of_ne h1, Function.update_self]
            intro hγB; exact hno x hx2 (mem_union_left _ (mem_tCols_iff.mpr ⟨B1, hx1, hγB⟩))
          · dsimp only [c3']; rw [Function.update_of_ne h1, Function.update_of_ne h2]
            exact hc3 B1 B2 hne ⟨x, hx⟩
      have hf_c3' : ValidF K L2 c3' f := by
        refine ⟨hf.1, fun B e hfe => ?_⟩
        by_cases hB : B = A
        · subst hB; dsimp only [c3'] at hfe; rw [Function.update_self] at hfe
          rw [disjoint_left]; intro x hxA hxe
          exact hno x hxA (mem_usedCols_iff.mpr (Or.inr ⟨e, hxe, hfe⟩))
        · dsimp only [c3'] at hfe; rw [Function.update_of_ne hB] at hfe; exact hf.2 B e hfe
      have hf' : ValidF K L2 c3' f' := validF_setSome hf_c3' eu c fun x hx => by
        rcases mem_insert.mp hx with rfl | hx'
        · intro hm; rcases mem_usedCols_iff.mp hm with ⟨B, hv0B, hBc⟩ | ⟨e, hv0e, hfe⟩
          · by_cases hB : B = A
            · subst hB; exact hv0_notA hv0B
            · dsimp only [c3'] at hBc; rw [Function.update_of_ne hB] at hBc
              exact disjoint_left.mp hF0_disj hAF (mem_union_left _ (mem_tCols_iff.mpr ⟨B, hv0B, hBc⟩))
          · exact disjoint_left.mp hF0_disj hAF (mem_usedCols_iff.mpr (Or.inr ⟨e, hv0e, hfe⟩))
        · rw [mem_singleton.mp hx']; intro hm; rcases mem_usedCols_iff.mp hm with ⟨B, huB, hBc⟩ | ⟨e, hue, hfe⟩
          · by_cases hB : B = A
            · subst hB; dsimp only [c3'] at hBc; rw [Function.update_self] at hBc; exact hc_ne_γ hBc.symm
            · dsimp only [c3'] at hBc; rw [Function.update_of_ne hB] at hBc
              exact hc3 B A hB ⟨u, mem_inter.mpr ⟨huB, huA⟩⟩ hBc
          · exact disjoint_left.mp (hf.2 A e hfe) huA hue
      have hsc := hno_better c3' f' hc3' hbal' hf'
      have hex_le : ∀ x : Pt, excess f' x ≤ excess f x := fun x => by dsimp only [excess]; rw [ac_setSome f eu c hfu x]; omega
      have hex_v0 : excess f' v0 + 1 = excess f v0 := by
        dsimp only [excess]; rw [ac_setSome f eu c hfu v0, if_pos (mem_insert_self _ _)]; omega
      have hsum_ex : (∑ x : Pt, (excess f' x : ℤ)) + 1 ≤ ∑ x : Pt, (excess f x : ℤ) := by
        have h1 : (∑ x ∈ univ.erase v0, (excess f' x : ℤ)) ≤ ∑ x ∈ univ.erase v0, (excess f x : ℤ) :=
          sum_le_sum fun x _ => Int.ofNat_le.mpr (hex_le x)
        have hs1 := add_sum_erase univ (fun x => (excess f' x : ℤ)) (mem_univ v0)
        have hs2 := add_sum_erase univ (fun x => (excess f x : ℤ)) (mem_univ v0)
        omega
      have habs : absCount L2 f' = absCount L2 f + 1 := absCount_setSome f eu c hfu
      dsimp only [score] at hsc; omega
    -- Helper: cardinality change of color classes under `Function.update c3 A γ`
    have hupd_card : ∀ (A : ↑K) (γ δ : Fin 7), γ ≠ c3 A →
        (univ.filter fun B : ↑K => Function.update c3 A γ B = δ).card =
        if δ = γ then mCol γ + 1 else if δ = c3 A then mCol (c3 A) - 1 else mCol δ := by
      intro A γ δ hne
      split_ifs with h1 h2
      · rw [h1]
        have hset : (univ.filter fun B : ↑K => Function.update c3 A γ B = γ) = insert A (univ.filter fun B : ↑K => c3 B = γ) := by
          ext B; simp only [mem_filter, mem_univ, true_and, mem_insert]
          by_cases hB : B = A; { subst hB; simp }; { simp [hB] }
        rw [hset, card_insert_of_notMem (by simp [hne.symm])]
      · rw [h2]
        have hset : (univ.filter fun B : ↑K => Function.update c3 A γ B = c3 A) = (univ.filter fun B : ↑K => c3 B = c3 A).erase A := by
          ext B; simp only [mem_filter, mem_univ, true_and, mem_erase]
          by_cases hB : B = A; { subst hB; simp [hne] }; { simp [hB] }
        have hmemA : A ∈ univ.filter fun B : ↑K => c3 B = c3 A := mem_filter.mpr ⟨mem_univ _, rfl⟩
        dsimp only [mCol]; rw [hset, card_erase_of_mem hmemA]
      · congr 1; ext B; simp only [mem_filter, mem_univ, true_and]
        by_cases hB : B = A; { subst hB; simp [Ne.symm h1, Ne.symm h2] }; { simp [hB] }
    -- Unified lower bound on #{T ∈ KF : T hits V_γ} ≥ lb71 big gn mF (mCol γ)
    have hTri_hit : ∀ (γ : Fin 7) (gn : ℕ), ((gn = 2 ∧ γ = c4) ∨ (gn = 3 ∧ γ = c5) ∨ (gn = 4 ∧ γ = c6)) →
        E19Farkas71.lb71 big gn mF (mCol γ) ≤ (KF.filter fun T => ∃ v ∈ T, γ ∈ usedCols K L2 c3 f v).card := by
      intro γ gn hgn
      have hγ456 : γ = c4 ∨ γ = c5 ∨ γ = c6 := by rcases hgn with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp
      have hγ_notF0 : γ ∉ F0 := by rcases hγ456 with rfl|rfl|rfl <;> simp [F0]
      unfold E19Farkas71.lb71
      by_cases hcond1 : (big == 0 || big == gn || decide (mCol γ ≤ 1)) = true
      · rw [if_pos hcond1]
        have hall_hit : ∀ T ∈ KF, ∃ v ∈ T, γ ∈ usedCols K L2 c3 f v := fun T hT => by
          obtain ⟨A, hAF, rfl⟩ := mem_image.mp hT
          have hcAF : c3 A ∈ F0 := (mem_filter.mp hAF).2
          have hne : γ ≠ c3 A := fun h => hγ_notF0 (h ▸ hcAF)
          refine hRecolor_KF A γ hcAF hγ456 ?_
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond1
          rcases hcond1 with (hb0 | hbgn) | hm1
          · refine ⟨γ, fun δ hδ => ?_⟩
            rw [hupd_card A γ δ hne, if_neg hδ]; split_ifs
            · have := hbig_spec.1 hb0 (c3 A); omega
            · exact hbig_spec.1 hb0 δ
          · refine ⟨γ, fun δ hδ => ?_⟩
            rw [hupd_card A γ δ hne, if_neg hδ]
            have hle2 : ∀ δ' ≠ γ, mCol δ' ≤ 2 := by
              rcases hgn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hbig_spec.2.2.1 hbgn).2
              · exact (hbig_spec.2.2.2.1 hbgn).2
              · exact (hbig_spec.2.2.2.2 hbgn).2
            split_ifs; { have := hle2 (c3 A) hne.symm; omega }; { exact hle2 δ hδ }
          · obtain ⟨γ0, hγ0⟩ := hbal
            refine ⟨γ0, fun δ hδ => ?_⟩
            rw [hupd_card A γ δ hne]
            split_ifs with h1 h2
            · omega
            · have hne0 : c3 A ≠ γ0 := fun h => hδ (h2.trans h)
              have hle : mCol (c3 A) ≤ 2 := hγ0 (c3 A) hne0
              omega
            · exact hγ0 δ hδ
        have hfilt : (KF.filter fun T => ∃ v ∈ T, γ ∈ usedCols K L2 c3 f v) = KF :=
          filter_true_of_mem hall_hit
        rw [hfilt, hKF_card]
      · rw [if_neg hcond1]
        by_cases hb1 : (big == 1) = true
        · rw [if_pos hb1]
          have hb1' : big = 1 := of_decide_eq_true hb1
          obtain ⟨γ0, hγ0F, hγ0_3, hγ0_le2⟩ := hbig_spec.2.1 hb1'
          have hγ_ne0 : γ ≠ γ0 := fun h => hγ_notF0 (h ▸ hγ0F)
          have hsub : ((univ.filter fun A : ↑K => c3 A = γ0).image Subtype.val) ⊆
              (KF.filter fun T => ∃ v ∈ T, γ ∈ usedCols K L2 c3 f v) := by
            intro T hT; obtain ⟨A, hA0, rfl⟩ := mem_image.mp hT
            have hAc0 : c3 A = γ0 := (mem_filter.mp hA0).2
            refine mem_filter.mpr ⟨mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hAc0.symm ▸ hγ0F⟩, rfl⟩, ?_⟩
            refine hRecolor_KF A γ (hAc0.symm ▸ hγ0F) hγ456 ⟨γ, fun δ hδ => ?_⟩
            rw [hupd_card A γ δ (hAc0.symm ▸ hγ_ne0), if_neg hδ]
            split_ifs with h2
            · rw [hAc0, hγ0_3]
            · exact hγ0_le2 δ (fun heq => h2 (heq.trans hAc0.symm))
          have hc := card_le_card hsub
          rw [card_image_of_injective _ Subtype.val_injective] at hc; change mCol γ0 ≤ _ at hc; omega
        · rw [if_neg hb1]; exact Nat.zero_le _
    -- Helper: s_γ - ov_γ ≥ #{T ∈ KF : T hits V_γ} for c5 (and symmetrically c6)!
    have hOv_c56 : ∀ (γ : Fin 7) (Tγ : Blk) (hTγK : Tγ ∈ K) (hTγv0 : v0 ∈ Tγ) (hcT : c3 ⟨Tγ, hTγK⟩ = γ) (hγ_notF0 : γ ∉ F0),
        let Rγ := Tγ.erase v0
        (KF.filter fun T => ∃ v ∈ T, γ ∈ usedCols K L2 c3 f v).card +
        (∑ v ∈ N ∪ X0, if td K v = 5 ∧ tCol γ v = 1 ∧ 3 ≤ tdF v then tdF v - 2 else 0) ≤
        ∑ v ∈ N ∪ R, if tCol γ v + aCol γ v = 1 then tdF v else 0 := by
      intro γ Tγ hTγK hTγv0 hcT hγ_notF0 Rγ
      let Vγ : Finset Pt := (N ∪ R).filter fun v => γ ∈ usedCols K L2 c3 f v
      have hVγ_eq : ∀ v ∈ N ∪ R, (tCol γ v + aCol γ v = 1) ↔ v ∈ Vγ := fun v hv => by
        simp only [Vγ, mem_filter, hv, true_and]
        have hle1 := hta_le1 γ v; dsimp only [tCol, aCol, usedCols] at hle1 ⊢
        by_cases h1 : γ ∈ tCols K c3 v <;> by_cases h2 : γ ∈ pCols L2 f v <;> simp [h1, h2] at hle1 ⊢
      have hsum_Vγ : ∑ v ∈ N ∪ R, (if tCol γ v + aCol γ v = 1 then tdF v else 0) =
          ∑ T ∈ KF, (T ∩ Vγ).card := by
        have h1 : ∑ v ∈ N ∪ R, (if tCol γ v + aCol γ v = 1 then tdF v else 0) = ∑ v ∈ Vγ, tdF v := by
          rw [← sum_filter]; congr 1; ext v; simp only [Vγ, mem_filter]
          constructor; rintro ⟨hv, h⟩; exact ⟨hv, (mem_filter.mp ((hVγ_eq v hv).mp h)).2⟩
          rintro ⟨hv, h⟩; exact ⟨hv, (hVγ_eq v hv).mpr (mem_filter.mpr ⟨hv, h⟩)⟩
        rw [h1]
        calc ∑ v ∈ Vγ, tdF v = ∑ v ∈ Vγ, ∑ T ∈ KF, if v ∈ T then 1 else 0 :=
                sum_congr rfl fun v _ => by rw [← htdF_KF v, ← card_filter]
          _ = ∑ T ∈ KF, ∑ v ∈ Vγ, if v ∈ T then 1 else 0 := sum_comm
          _ = ∑ T ∈ KF, (T ∩ Vγ).card := sum_congr rfl fun T _ => by
                rw [← card_filter]; congr 1; ext v; simp only [mem_inter, mem_filter]; exact and_comm
      let Aγ : Finset Pt := (N ∪ X0).filter fun v => td K v = 5 ∧ tCol γ v = 1 ∧ 3 ≤ tdF v
      have hAγ_sub_Vγ : Aγ ⊆ Vγ := fun v hv => by
        obtain ⟨hNX, _, ht1, _⟩ := mem_filter.mp hv
        have hvU : v ∈ N ∪ R := by rcases mem_union.mp hNX with h1 | h2; exact mem_union_left _ h1; exact mem_union_right _ (mem_union_left _ h2)
        have hγt : γ ∈ tCols K c3 v := by by_contra h; simp [tCol, h] at ht1
        exact mem_filter.mpr ⟨hvU, mem_union_left _ hγt⟩
      have hRγ_sub_Vγ : Rγ ⊆ Vγ := fun r hr => by
        have hr_ne : r ≠ v0 := (mem_erase.mp hr).1
        have hrU : r ∈ N ∪ R := hU_eq.symm ▸ mem_erase.mpr ⟨hr_ne, mem_univ _⟩
        exact mem_filter.mpr ⟨hrU, mem_union_left _ (mem_tCols_iff.mpr ⟨⟨Tγ, hTγK⟩, (mem_erase.mp hr).2, hcT⟩)⟩
      have hAγ_disj_Rγ : Disjoint Aγ Rγ := by
        rw [disjoint_left]; intro v hv hr
        have hNX := (mem_filter.mp hv).1
        have hv0 : v ≠ v0 := (mem_erase.mp hr).1
        have hev : ({v0, v} : Blk) ∈ L2 := (hNX_eq_L2v0 v (mem_erase.mpr ⟨hv0, mem_univ _⟩)).mp hNX
        have hsub : ({v0, v} : Blk) ⊆ {v0, v} ∩ Tγ := fun q hq =>
          mem_inter.mpr ⟨hq, by rcases mem_insert.mp hq with rfl | hq'; exact hTγv0; rw [mem_singleton.mp hq']; exact (mem_erase.mp hr).2⟩
        have hle1 := hL2_noK {v0, v} hev Tγ hTγK
        have hge2 : 2 ≤ ({v0, v} ∩ Tγ).card := (h2L2 _ hev) ▸ card_le_card hsub
        omega
      -- Every v ∈ Aγ shares an F0-triple with ≥ tdF v - 2 vertices of Rγ!
      have hper_v : ∀ v ∈ Aγ, tdF v - 2 ≤ (KF.filter fun T => v ∈ T ∧ (T ∩ Rγ).Nonempty).card := fun v hv => by
        obtain ⟨hNX, htd5, htγ1, htdF3⟩ := mem_filter.mp hv
        have hv_ne : v ≠ v0 := by rcases mem_union.mp hNX with hN | hX; exact (mem_erase.mp (mem_filter.mp hN).1).1; rw [mem_singleton.mp hX]; exact hx0_ne_v0
        have hev : ({v0, v} : Blk) ∈ L2 := (hNX_eq_L2v0 v (mem_erase.mpr ⟨hv_ne, mem_univ _⟩)).mp hNX
        -- Every r ∈ Rγ shares a triple T ∈ K with v; T cannot have color γ (else T ∩ Tγ ≠ ∅ implies T = Tγ, impossible since v ∉ Tγ)
        have hRγ_card : Rγ.card = 2 := by rw [card_erase_of_mem hTγv0, h3 Tγ hTγK]
        let Kv_other : Spc := (K.filter fun T => v ∈ T) \ (KF.filter fun T => v ∈ T)
        -- Every T ∈ Kv_other either has color γ (disjoint from Rγ) or one of the other 2 non-F0 colors (at most 5 - 1 - tdF v = 4 - tdF v such triples, each hitting ≤ 1 of Rγ!)
        have hother_card : (Kv_other.filter fun T => (T ∩ Rγ).Nonempty).card ≤ 4 - tdF v := by
          -- Count triples through v not in KF and not of color γ: there are td K v - tdF v - tCol γ v = 4 - tdF v of them!
          have hγt : γ ∈ tCols K c3 v := by by_contra h; simp [tCol, h] at htγ1
          obtain ⟨Aγv, hvAγ, hAcγ⟩ := mem_tCols_iff.mp hγt
          have hAγv_ne : Aγv.1 ≠ Tγ := fun h => disjoint_left.mp hAγ_disj_Rγ hv (mem_erase.mpr ⟨hv_ne, h ▸ hvAγ⟩)
          have hAγv_disj : Disjoint Aγv.1 Rγ := by
            rw [disjoint_left]; intro r hrA hrR
            exact hc3 Aγv ⟨Tγ, hTγK⟩ (fun h => hAγv_ne (congrArg Subtype.val h)) ⟨r, mem_inter.mpr ⟨hrA, (mem_erase.mp hrR).2⟩⟩ (hAcγ.trans hcT.symm)
          have hsub_er : (Kv_other.filter fun T => (T ∩ Rγ).Nonempty) ⊆ Kv_other.erase Aγv.1 := fun T hT => by
            obtain ⟨hTo, ⟨r, hr⟩⟩ := mem_filter.mp hT
            refine mem_erase.mpr ⟨fun hEq => ?_, hTo⟩
            subst hEq; exact disjoint_left.mp hAγv_disj (mem_inter.mp hr).1 (mem_inter.mp hr).2
          have hAγv_in : Aγv.1 ∈ Kv_other := by
            refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨Aγv.2, hvAγ⟩, fun hm => ?_⟩
            obtain ⟨hKFm, _⟩ := mem_filter.mp hm; obtain ⟨B, hBF, hBA⟩ := mem_image.mp hKFm
            have hBeq : B = Aγv := Subtype.ext hBA
            have hBcF : c3 Aγv ∈ F0 := hBeq ▸ (mem_filter.mp hBF).2
            rw [hAcγ] at hBcF; exact hγ_notF0 hBcF
          have hKFv_sub : (KF.filter fun T => v ∈ T) ⊆ (K.filter fun T => v ∈ T) :=
            fun T hT => mem_filter.mpr ⟨hKF_sub (mem_filter.mp hT).1, (mem_filter.mp hT).2⟩
          have hKo_card : Kv_other.card = 5 - tdF v := by
            dsimp only [Kv_other]; rw [card_sdiff_of_subset hKFv_sub, htdF_KF v]; change td K v - tdF v = 5 - tdF v; omega
          exact (card_le_card hsub_er).trans (by rw [card_erase_of_mem hAγv_in, hKo_card]; omega)
        -- Map each r ∈ Rγ to a triple T ∈ K containing {v, r} (injective by linearity with Tγ!)
        have hhit_all : 2 ≤ ((K.filter fun T => v ∈ T).filter fun T => (T ∩ Rγ).Nonempty).card := by
          rw [← hRγ_card]
          refine card_le_card_of_injOn (fun r => if h : r ≠ v0 ∧ r ≠ v then (htd5_covers v hev htd5 r h.1 h.2).choose else Tγ) ?_ ?_
          · intro r hr
            have hrv0 : r ≠ v0 := (mem_erase.mp hr).1
            have hrv : r ≠ v := fun h => disjoint_left.mp hAγ_disj_Rγ hv (h ▸ hr)
            simp only [dif_pos (⟨hrv0, hrv⟩ : r ≠ v0 ∧ r ≠ v)]
            set T := (htd5_covers v hev htd5 r hrv0 hrv).choose
            obtain ⟨hTK, hvT, hrT⟩ := (htd5_covers v hev htd5 r hrv0 hrv).choose_spec
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨hTK, hvT⟩, ⟨r, mem_inter.mpr ⟨hrT, hr⟩⟩⟩
          · intro r1 h1 r2 h2 heq
            have h1v0 := (mem_erase.mp h1).1; have h1v : r1 ≠ v := fun h => disjoint_left.mp hAγ_disj_Rγ hv (h ▸ h1)
            have h2v0 := (mem_erase.mp h2).1; have h2v : r2 ≠ v := fun h => disjoint_left.mp hAγ_disj_Rγ hv (h ▸ h2)
            simp only [dif_pos (⟨h1v0, h1v⟩ : r1 ≠ v0 ∧ r1 ≠ v), dif_pos (⟨h2v0, h2v⟩ : r2 ≠ v0 ∧ r2 ≠ v)] at heq
            set T := (htd5_covers v hev htd5 r1 h1v0 h1v).choose
            obtain ⟨hTK, hvT, hr1T⟩ := (htd5_covers v hev htd5 r1 h1v0 h1v).choose_spec
            have hr2T : r2 ∈ T := heq ▸ (htd5_covers v hev htd5 r2 h2v0 h2v).choose_spec.2.2
            have hTne : T ≠ Tγ := fun h => disjoint_left.mp hAγ_disj_Rγ hv (mem_erase.mpr ⟨hv_ne, h ▸ hvT⟩)
            by_contra hr12
            have hsub : ({r1, r2} : Blk) ⊆ T ∩ Tγ := fun q hq => by
              rcases mem_insert.mp hq with rfl | hq'; exact mem_inter.mpr ⟨hr1T, (mem_erase.mp h1).2⟩
              rw [mem_singleton.mp hq']; exact mem_inter.mpr ⟨hr2T, (mem_erase.mp h2).2⟩
            have hle1 := hlin T hTK Tγ hTγK hTne
            have hge2 : 2 ≤ (T ∩ Tγ).card := (card_pair hr12) ▸ card_le_card hsub
            omega
        have hpart : ((K.filter fun T => v ∈ T).filter fun T => (T ∩ Rγ).Nonempty) ⊆
            (KF.filter fun T => v ∈ T ∧ (T ∩ Rγ).Nonempty) ∪ (Kv_other.filter fun T => (T ∩ Rγ).Nonempty) := by
          intro T hT; obtain ⟨hKv, hRne⟩ := mem_filter.mp hT
          by_cases hKFm : T ∈ KF
          · exact mem_union_left _ (mem_filter.mpr ⟨hKFm, (mem_filter.mp hKv).2, hRne⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hKv, fun hm => hKFm (mem_filter.mp hm).1⟩, hRne⟩)
        have hle := (card_le_card hpart).trans (card_union_le _ _)
        have hF4 := hF0_all v
        omega
      -- Double count pairs (v, T) with v ∈ Aγ, T ∈ KF, v ∈ T, (T ∩ Rγ).Nonempty!
      have hsum_Aγ : ∑ v ∈ N ∪ X0, (if td K v = 5 ∧ tCol γ v = 1 ∧ 3 ≤ tdF v then tdF v - 2 else 0) =
          ∑ v ∈ Aγ, (tdF v - 2) := by dsimp only [Aγ]; rw [sum_filter]
      rw [hsum_Aγ, hsum_Vγ]
      have hdc : ∑ v ∈ Aγ, (KF.filter fun T => v ∈ T ∧ (T ∩ Rγ).Nonempty).card =
          ∑ T ∈ KF, if (T ∩ Rγ).Nonempty then (T ∩ Aγ).card else 0 := by
        calc _ = ∑ v ∈ Aγ, ∑ T ∈ KF, if v ∈ T ∧ (T ∩ Rγ).Nonempty then 1 else 0 :=
                sum_congr rfl fun v _ => by rw [← card_filter]
          _ = ∑ T ∈ KF, ∑ v ∈ Aγ, if v ∈ T ∧ (T ∩ Rγ).Nonempty then 1 else 0 := sum_comm
          _ = _ := sum_congr rfl fun T _ => by
                by_cases h : (T ∩ Rγ).Nonempty
                · rw [if_pos h]; simp only [h, and_true, ← card_filter]; congr 1; ext v; simp only [mem_inter, mem_filter]; exact and_comm
                · rw [if_neg h]; simp [h]
      have hhit_sum : (KF.filter fun T => ∃ v ∈ T, γ ∈ usedCols K L2 c3 f v).card =
          ∑ T ∈ KF, if (T ∩ Vγ).Nonempty then 1 else 0 := by
        rw [← card_filter]; congr 1; ext T; simp only [mem_filter, Vγ, Finset.Nonempty, mem_inter]
        constructor
        · rintro ⟨hTKF, v, hvT, hγv⟩
          have hv0 : v ≠ v0 := fun h => by
            obtain ⟨A, hAF, rfl⟩ := mem_image.mp hTKF
            exact disjoint_left.mp hF0_disj (mem_filter.mp hAF).2 (mem_union_left _ (mem_tCols_iff.mpr ⟨A, h ▸ hvT, rfl⟩))
          exact ⟨hTKF, v, hvT, hU_eq.symm ▸ mem_erase.mpr ⟨hv0, mem_univ _⟩, hγv⟩
        · rintro ⟨hTKF, v, hvT, _, hγv⟩; exact ⟨hTKF, v, hvT, hγv⟩
      calc (KF.filter fun T => ∃ v ∈ T, γ ∈ usedCols K L2 c3 f v).card + ∑ v ∈ Aγ, (tdF v - 2)
          ≤ (∑ T ∈ KF, if (T ∩ Vγ).Nonempty then 1 else 0) + ∑ v ∈ Aγ, (KF.filter fun T => v ∈ T ∧ (T ∩ Rγ).Nonempty).card := by
            rw [hhit_sum]; exact Nat.add_le_add_left (sum_le_sum hper_v) _
        _ = ∑ T ∈ KF, ((if (T ∩ Vγ).Nonempty then 1 else 0) + (if (T ∩ Rγ).Nonempty then (T ∩ Aγ).card else 0)) := by
            rw [hdc, ← sum_add_distrib]
        _ ≤ ∑ T ∈ KF, (T ∩ Vγ).card := sum_le_sum fun T _ => by
            by_cases hR : (T ∩ Rγ).Nonempty
            · obtain ⟨r, hr⟩ := hR
              have hrV : r ∈ T ∩ Vγ := mem_inter.mpr ⟨(mem_inter.mp hr).1, hRγ_sub_Vγ (mem_inter.mp hr).2⟩
              have hneV : (T ∩ Vγ).Nonempty := ⟨r, hrV⟩
              rw [if_pos hneV, if_pos ⟨r, hr⟩]
              have hsub : insert r (T ∩ Aγ) ⊆ T ∩ Vγ := insert_subset hrV (inter_subset_inter_left hAγ_sub_Vγ)
              have hr_notA : r ∉ T ∩ Aγ := fun h => disjoint_left.mp hAγ_disj_Rγ (mem_inter.mp h).2 (mem_inter.mp hr).2
              have hc := card_le_card hsub; rw [card_insert_of_notMem hr_notA] at hc; omega
            · rw [if_neg hR, add_zero]
              split_ifs with hV; exact card_pos.mpr hV; exact Nat.zero_le _
    -- Hoist F0-edge pm0 inequality (used by BOTH hspF_even and hub_pm0) and Hall-7 helper!
    have hpm0_nat : (∑ u ∈ N, pF u) + (∑ z ∈ R, if critN z = 0 then pF z else 0) ≤ ∑ z ∈ R, if critN z = 1 then pF z else 0 := by
      let E_F0 : Finset ↑L2 := univ.filter fun e : ↑L2 => ∃ c ∈ F0, f e = some c
      have hpF_eq : ∀ x : Pt, pF x = (E_F0.filter fun e => x ∈ e.1).card := fun x => by
        refine card_bij (fun c hc => (mem_pCols_iff.mp (mem_inter.mp hc).1).choose) ?_ ?_ ?_
        · intro c hc; obtain ⟨hcp, hcF⟩ := mem_inter.mp hc; obtain ⟨hxe, hfe⟩ := (mem_pCols_iff.mp hcp).choose_spec
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, c, hcF, hfe⟩, hxe⟩
        · intro c1 h1 c2 h2 heq
          have hf1' := (mem_pCols_iff.mp (mem_inter.mp h1).1).choose_spec.2
          have hf2' := (mem_pCols_iff.mp (mem_inter.mp h2).1).choose_spec.2
          rw [heq] at hf1'; exact Option.some.inj (hf1'.symm.trans hf2')
        · intro e he; obtain ⟨heF, hxe⟩ := mem_filter.mp he; obtain ⟨_, c, hcF, hfe⟩ := mem_filter.mp heF
          refine ⟨c, mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hxe, hfe⟩, hcF⟩, ?_⟩
          set e' := (mem_pCols_iff.mp (mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hxe, hfe⟩, hcF⟩ |> mem_inter.mp).1).choose
          obtain ⟨hxe', hfe'⟩ := (mem_pCols_iff.mp (mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hxe, hfe⟩, hcF⟩ |> mem_inter.mp).1).choose_spec
          by_contra hne; exact disjoint_left.mp (hf.1 e' e hne c hfe' hfe) hxe' hxe
      have h1 : (∑ u ∈ N, pF u) + (∑ z ∈ R, if critN z = 0 then pF z else 0) =
          ∑ x ∈ univ.erase v0, if critN x = 0 then pF x else 0 := by
        have hN0 : ∑ u ∈ N, pF u = ∑ u ∈ N, if critN u = 0 then pF u else 0 :=
          sum_congr rfl fun u hu => by dsimp only [critN]; rw [if_pos (if_neg fun h => h.1 hu)]
        dsimp only [R]; rw [hN0, ← sum_union (disjoint_union_right.mpr ⟨hdNX, hN_disj_56⟩), hU_eq]
      have h2 : ∑ z ∈ R, (if critN z = 1 then pF z else 0) = ∑ x ∈ univ.erase v0, if critN x = 1 then pF x else 0 := by
        have hN1 : ∑ u ∈ N, (if critN u = 1 then pF u else 0) = 0 :=
          sum_eq_zero fun u hu => by dsimp only [critN]; rw [if_neg]; simp [hu]
        calc ∑ z ∈ R, (if critN z = 1 then pF z else 0)
            = (∑ u ∈ N, if critN u = 1 then pF u else 0) + ∑ z ∈ X0 ∪ (R5 ∪ R6), if critN z = 1 then pF z else 0 := by rw [hN1, zero_add]
          _ = ∑ x ∈ univ.erase v0, if critN x = 1 then pF x else 0 := by rw [← sum_union (disjoint_union_right.mpr ⟨hdNX, hN_disj_56⟩), hU_eq]
      rw [h1, h2]
      have hlhs : ∑ x ∈ univ.erase v0, (if critN x = 0 then pF x else 0) =
          ∑ e ∈ E_F0, ((univ.erase v0).filter fun x => critN x = 0 ∧ x ∈ e.1).card := by
        calc _ = ∑ x ∈ univ.erase v0, ∑ e ∈ E_F0, if critN x = 0 ∧ x ∈ e.1 then 1 else 0 := sum_congr rfl fun x _ => by
                by_cases h : critN x = 0
                · rw [if_pos h, hpF_eq x, ← card_filter]; congr 1; ext e; simp only [mem_filter, h, true_and]
                · rw [if_neg h]; simp [h]
          _ = ∑ e ∈ E_F0, ∑ x ∈ univ.erase v0, if critN x = 0 ∧ x ∈ e.1 then 1 else 0 := sum_comm
          _ = _ := sum_congr rfl fun e _ => by rw [← card_filter]
      have hrhs : ∑ x ∈ univ.erase v0, (if critN x = 1 then pF x else 0) =
          ∑ e ∈ E_F0, ((univ.erase v0).filter fun x => critN x = 1 ∧ x ∈ e.1).card := by
        calc _ = ∑ x ∈ univ.erase v0, ∑ e ∈ E_F0, if critN x = 1 ∧ x ∈ e.1 then 1 else 0 := sum_congr rfl fun x _ => by
                by_cases h : critN x = 1
                · rw [if_pos h, hpF_eq x, ← card_filter]; congr 1; ext e; simp only [mem_filter, h, true_and]
                · rw [if_neg h]; simp [h]
          _ = ∑ e ∈ E_F0, ∑ x ∈ univ.erase v0, if critN x = 1 ∧ x ∈ e.1 then 1 else 0 := sum_comm
          _ = _ := sum_congr rfl fun e _ => by rw [← card_filter]
      rw [hlhs, hrhs]; refine sum_le_sum fun e he => ?_
      obtain ⟨_, c, hcF, hfe⟩ := mem_filter.mp he
      have hv0_not : v0 ∉ e.1 := fun hv0e => disjoint_left.mp hF0_disj hcF (mem_usedCols_iff.mpr (Or.inr ⟨e, hv0e, hfe⟩))
      have hex1 : ∃ x ∈ e.1, x ≠ v0 ∧ critN x = 1 := by
        by_cases hN_hit : ∃ u ∈ N, u ∈ e.1
        · obtain ⟨u, huN, hue⟩ := hN_hit
          obtain ⟨z, _, he_eq⟩ := pair_other (h2L2 _ e.2) hue
          have hsub : (⟨{u, z}, he_eq ▸ e.2⟩ : ↑L2) = e := Subtype.ext he_eq.symm
          obtain ⟨hzR, hcz, _⟩ := hF0_N_to_R u huN z c hcF (he_eq ▸ e.2) (hsub.symm ▸ hfe)
          have hz_notN : z ∉ N := (mem_sdiff.mp (hR_eq ▸ hzR)).2
          have hze : z ∈ e.1 := he_eq ▸ mem_insert_of_mem (mem_singleton_self _)
          exact ⟨z, hze, fun h => hv0_not (h ▸ hze), by dsimp only [critN]; rw [if_pos ⟨hz_notN, hcz⟩]⟩
        · push Not at hN_hit
          obtain ⟨x, hxe, hcx⟩ := hMove2 e (by simp [hfe])
          have hx_notN : x ∉ N := fun hxN => hN_hit x hxN hxe
          exact ⟨x, hxe, fun h => hv0_not (h ▸ hxe), by dsimp only [critN]; rw [if_pos ⟨hx_notN, hcx⟩]⟩
      obtain ⟨x, hxe, hxv0, hx1⟩ := hex1
      have hge1 : 1 ≤ ((univ.erase v0).filter fun z => critN z = 1 ∧ z ∈ e.1).card :=
        card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hxv0, mem_univ _⟩, hx1, hxe⟩⟩
      have hsum2 : ((univ.erase v0).filter fun z => critN z = 0 ∧ z ∈ e.1).card +
          ((univ.erase v0).filter fun z => critN z = 1 ∧ z ∈ e.1).card ≤ 2 := by
        have hdisj : Disjoint ((univ.erase v0).filter fun z => critN z = 0 ∧ z ∈ e.1)
            ((univ.erase v0).filter fun z => critN z = 1 ∧ z ∈ e.1) := by
          rw [disjoint_left]; intro z h1' h2'; have := (mem_filter.mp h1').2.1; have := (mem_filter.mp h2').2.1; omega
        rw [← card_union_of_disjoint hdisj]
        refine (card_le_card fun z hz => ?_).trans (le_of_eq (h2L2 e.1 e.2))
        rcases mem_union.mp hz with h | h <;> exact (mem_filter.mp h).2.2
      omega
    have hHall7 : ∀ (b4 b5 b6 : Bool),
        (∑ u ∈ N, if (b4 = false ∨ tCol c4 u + aCol c4 u = 0) ∧ (b5 = false ∨ tCol c5 u + aCol c5 u = 0) ∧ (b6 = false ∨ tCol c6 u + aCol c6 u = 0) then (pF u : ℤ) else 0) +
        (∑ z ∈ R, if critN z = 1 ∧ (b4 = false ∨ tCol c4 z + aCol c4 z = 1) ∧ (b5 = false ∨ tCol c5 z + aCol c5 z = 1) ∧ (b6 = false ∨ tCol c6 z + aCol c6 z = 1) then -(pF z : ℤ) else 0) ≤ 0 := by
      intro b4 b5 b6
      dsimp only [R]; rw [hR_eq]
      have h := hF0_hall F0 hF0_disj
        (fun u => (b4 = false ∨ tCol c4 u + aCol c4 u = 0) ∧ (b5 = false ∨ tCol c5 u + aCol c5 u = 0) ∧ (b6 = false ∨ tCol c6 u + aCol c6 u = 0))
        (fun z => (b4 = false ∨ tCol c4 z + aCol c4 z = 1) ∧ (b5 = false ∨ tCol c5 z + aCol c5 z = 1) ∧ (b6 = false ∨ tCol c6 z + aCol c6 z = 1))
        (by
          intro u hu ⟨h4u, h5u, h6u⟩ z c hcF he hfe
          obtain ⟨hzR, hcz, hU⟩ := hF0_N_to_R u hu z c hcF he hfe
          have hstep : ∀ γ : Fin 7, ∀ b : Bool, (b = false ∨ tCol γ u + aCol γ u = 0) → (b = false ∨ tCol γ z + aCol γ z = 1) := by
            intro γ b hb; rcases hb with rfl | h0; exact Or.inl rfl; right
            have hnotu : γ ∉ usedCols K L2 c3 f u := by dsimp only [tCol, aCol] at h0; intro hm; rcases mem_union.mp hm with h1 | h2; { simp [h1] at h0 }; { simp [h2] at h0 }
            have hzγ := (mem_union.mp (hU ▸ mem_univ γ)).resolve_left hnotu
            have hle1 := hta_le1 γ z; dsimp only [tCol, aCol] at hle1 ⊢; rcases mem_union.mp hzγ with h1 | h2; { simp [h1] at hle1 ⊢; omega }; { simp [h2] at hle1 ⊢; omega }
          exact ⟨hR_eq ▸ hzR, hcz, hstep c4 b4 h4u, hstep c5 b5 h5u, hstep c6 b6 h6u⟩)
      have hneg : ∑ z ∈ (univ.erase v0) \ N, (if critN z = 1 ∧ (b4 = false ∨ tCol c4 z + aCol c4 z = 1) ∧ (b5 = false ∨ tCol c5 z + aCol c5 z = 1) ∧ (b6 = false ∨ tCol c6 z + aCol c6 z = 1) then -(pF z : ℤ) else 0) =
          -(∑ z ∈ (univ.erase v0) \ N, if crit z ∧ (b4 = false ∨ tCol c4 z + aCol c4 z = 1) ∧ (b5 = false ∨ tCol c5 z + aCol c5 z = 1) ∧ (b6 = false ∨ tCol c6 z + aCol c6 z = 1) then (pF z : ℤ) else 0) := by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun z hz => ?_
        have hz_notN : z ∉ N := (mem_sdiff.mp hz).2
        dsimp only [critN]; by_cases hc : crit z <;> simp [hz_notN, hc, apply_ite Neg.neg]
      dsimp only [pF] at hneg ⊢; rw [hneg, ← sub_eq_add_neg, sub_nonpos]; convert h
    -- Finally invoke farkas71_contra!
    apply farkas71_contra N X0 R5 R6 hN6 hX0_card hR5_card hR6_card
      hdNX (disjoint_union_right.mp hN_disj_56).1 (disjoint_union_right.mp hN_disj_56).2 hdX5 hdX6 hd56
      tdF pF (tCol c4) (aCol c4) (tCol c5) (aCol c5) (tCol c6) (aCol c6) critN
      big dm a7 mF m4 m5 m6 hbig_lt5 hdm_lt3 hmF_lt10 hm4_lt4 hm5_ge1 (hmCol_le4 c5) hm6_ge1 (hmCol_le4 c6)
      (by omega) (by omega) hbig_cond nC (fun h => by have := hnC_le3 h; omega) rfl hpF_le_nC
      sa4 sa5 sa6 spF i5
    · -- hsa4_odd (a7 = true → sa4 ∈ {1, 3, 5, 7})
      intro ha7t
      obtain ⟨hsum, hle⟩ := hsum_aCol c4
      have h0 : aCol c4 v0 = 1 := by dsimp only [aCol]; rw [if_pos (mem_pCols_iff.mpr ⟨e4, hv0_e4, hc4_eq⟩)]
      have hs1 := add_sum_erase univ (aCol c4) (mem_univ v0)
      have hsa4_eq : sa4 = 2 * (univ.filter fun e : ↑L2 => f e = some c4).card - 1 := by
        dsimp only [sa4, R]; rw [hU_eq]; omega
      -- Upper bound e4 ≤ 1 + nC ≤ 4!
      have he4_le : (univ.filter fun e : ↑L2 => f e = some c4).card ≤ 1 + nC := by
        have hs2 := add_sum_erase univ (fun x => if crit x then aCol c4 x else 0) (mem_univ v0)
        have hv0_le1 : (if crit v0 then aCol c4 v0 else 0) ≤ 1 := by split_ifs <;> omega
        have hN_0 : ∑ u ∈ N, (if crit u then aCol c4 u else 0) = 0 := by
          refine sum_eq_zero fun u hu => ?_; split_ifs with hcu
          · dsimp only [aCol]; rw [if_neg]; intro h
            have hmem : c4 ∈ usedCols K L2 c3 f u := mem_union_right _ h
            rw [hN_crit_F0 u hu hcu] at hmem; simp [F0] at hmem
          · rfl
        have hR_le : ∑ z ∈ R, (if crit z then aCol c4 z else 0) ≤ nC := by
          dsimp only [nC]; refine sum_le_sum fun z hz => ?_
          have hz_notN : z ∉ N := (mem_sdiff.mp (by rw [← hR_eq]; exact hz)).2
          dsimp only [critN, aCol]; by_cases hc : crit z <;> simp [hz_notN, hc]; split_ifs <;> omega
        have hNR : Disjoint N R := disjoint_union_right.mpr ⟨hdNX, hN_disj_56⟩
        have hsplit : ∑ x ∈ univ.erase v0, (if crit x then aCol c4 x else 0) =
            (∑ u ∈ N, if crit u then aCol c4 u else 0) + ∑ z ∈ R, if crit z then aCol c4 z else 0 := by
          rw [← hU_eq, sum_union hNR]
        omega
      have hpos : 1 ≤ (univ.filter fun e : ↑L2 => f e = some c4).card :=
        card_pos.mpr ⟨e4, mem_filter.mpr ⟨mem_univ _, hc4_eq⟩⟩
      have hle3 := hnC_le3 ha7t
      set k := (univ.filter fun e : ↑L2 => f e = some c4).card
      have hk_le : k ≤ 4 := by omega
      interval_cases k <;> omega
    · -- hsa5_even (a7 = true → sa5 ∈ {0, 2, 4, 6})
      intro ha7t
      obtain ⟨hsum, hle⟩ := hsum_aCol c5
      have h0 : aCol c5 v0 = 0 := by
        dsimp only [aCol]; rw [if_neg]; intro h; exact disjoint_left.mp (disjoint_tCols_pCols hf v0) (mem_tCols_iff.mpr ⟨⟨T5, hT5K⟩, hT5v0, rfl⟩) h
      have hs1 := add_sum_erase univ (aCol c5) (mem_univ v0)
      have hsa5_eq : sa5 = 2 * (univ.filter fun e : ↑L2 => f e = some c5).card := by dsimp only [sa5, R]; rw [hU_eq]; omega
      have he5_le : (univ.filter fun e : ↑L2 => f e = some c5).card ≤ nC := by
        have hs2 := add_sum_erase univ (fun x => if crit x then aCol c5 x else 0) (mem_univ v0)
        have hv0_0 : (if crit v0 then aCol c5 v0 else 0) = 0 := by rw [h0]; simp
        have hN_0 : ∑ u ∈ N, (if crit u then aCol c5 u else 0) = 0 := by
          refine sum_eq_zero fun u hu => ?_; split_ifs with hcu
          · dsimp only [aCol]; rw [if_neg]; intro h
            have hmem : c5 ∈ usedCols K L2 c3 f u := mem_union_right _ h
            rw [hN_crit_F0 u hu hcu] at hmem; simp [F0] at hmem
          · rfl
        have hR_le : ∑ z ∈ R, (if crit z then aCol c5 z else 0) ≤ nC := by
          dsimp only [nC]; refine sum_le_sum fun z hz => ?_
          have hz_notN : z ∉ N := (mem_sdiff.mp (by rw [← hR_eq]; exact hz)).2
          dsimp only [critN, aCol]; by_cases hc : crit z <;> simp [hz_notN, hc]; split_ifs <;> omega
        have hNR : Disjoint N R := disjoint_union_right.mpr ⟨hdNX, hN_disj_56⟩
        have hsplit : ∑ x ∈ univ.erase v0, (if crit x then aCol c5 x else 0) =
            (∑ u ∈ N, if crit u then aCol c5 u else 0) + ∑ z ∈ R, if crit z then aCol c5 z else 0 := by
          rw [← hU_eq, sum_union hNR]
        omega
      have hle3 := hnC_le3 ha7t
      set k := (univ.filter fun e : ↑L2 => f e = some c5).card
      have hk_le : k ≤ 3 := by omega
      interval_cases k <;> omega
    · -- hsa6_even (a7 = true → sa6 ∈ {0, 2, 4, 6})
      intro ha7t
      obtain ⟨hsum, hle⟩ := hsum_aCol c6
      have h0 : aCol c6 v0 = 0 := by
        dsimp only [aCol]; rw [if_neg]; intro h; exact disjoint_left.mp (disjoint_tCols_pCols hf v0) (mem_tCols_iff.mpr ⟨⟨T6, hT6K⟩, hT6v0, rfl⟩) h
      have hs1 := add_sum_erase univ (aCol c6) (mem_univ v0)
      have hsa6_eq : sa6 = 2 * (univ.filter fun e : ↑L2 => f e = some c6).card := by dsimp only [sa6, R]; rw [hU_eq]; omega
      have he6_le : (univ.filter fun e : ↑L2 => f e = some c6).card ≤ nC := by
        have hs2 := add_sum_erase univ (fun x => if crit x then aCol c6 x else 0) (mem_univ v0)
        have hv0_0 : (if crit v0 then aCol c6 v0 else 0) = 0 := by rw [h0]; simp
        have hN_0 : ∑ u ∈ N, (if crit u then aCol c6 u else 0) = 0 := by
          refine sum_eq_zero fun u hu => ?_; split_ifs with hcu
          · dsimp only [aCol]; rw [if_neg]; intro h
            have hmem : c6 ∈ usedCols K L2 c3 f u := mem_union_right _ h
            rw [hN_crit_F0 u hu hcu] at hmem; simp [F0] at hmem
          · rfl
        have hR_le : ∑ z ∈ R, (if crit z then aCol c6 z else 0) ≤ nC := by
          dsimp only [nC]; refine sum_le_sum fun z hz => ?_
          have hz_notN : z ∉ N := (mem_sdiff.mp (by rw [← hR_eq]; exact hz)).2
          dsimp only [critN, aCol]; by_cases hc : crit z <;> simp [hz_notN, hc]; split_ifs <;> omega
        have hNR : Disjoint N R := disjoint_union_right.mpr ⟨hdNX, hN_disj_56⟩
        have hsplit : ∑ x ∈ univ.erase v0, (if crit x then aCol c6 x else 0) =
            (∑ u ∈ N, if crit u then aCol c6 u else 0) + ∑ z ∈ R, if crit z then aCol c6 z else 0 := by
          rw [← hU_eq, sum_union hNR]
        omega
      have hle3 := hnC_le3 ha7t
      set k := (univ.filter fun e : ↑L2 => f e = some c6).card
      have hk_le : k ≤ 3 := by omega
      interval_cases k <;> omega
    · -- hspF_even (a7 = true → spF % 2 = 0 ∧ spF < 20)
      intro ha7t
      have h0 : pF v0 = 0 := by
        dsimp only [pF]; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
        exact absurd (mem_union_right _ (mem_inter.mp hc).1) (disjoint_left.mp hF0_disj (mem_inter.mp hc).2)
      have hsum_all : ∑ x : Pt, pF x = 2 * ∑ γ ∈ F0, (univ.filter fun e : ↑L2 => f e = some γ).card := by
        calc ∑ x : Pt, pF x = ∑ x : Pt, ∑ γ ∈ F0, aCol γ x := sum_congr rfl fun x _ => by
              dsimp only [pF, aCol]; rw [← card_filter]; congr 1; ext γ; simp only [mem_inter, mem_filter]; exact and_comm
          _ = ∑ γ ∈ F0, ∑ x : Pt, aCol γ x := sum_comm
          _ = ∑ γ ∈ F0, 2 * (univ.filter fun e : ↑L2 => f e = some γ).card := sum_congr rfl fun γ _ => (hsum_aCol γ).1
          _ = _ := by rw [← mul_sum]
      have hs := add_sum_erase univ pF (mem_univ v0)
      have hspF_eq : spF = 2 * ∑ γ ∈ F0, (univ.filter fun e : ↑L2 => f e = some γ).card := by
        dsimp only [spF, R]; rw [hU_eq]; omega
      have hR_split : ∑ z ∈ R, pF z = (∑ z ∈ R, if critN z = 0 then pF z else 0) + (∑ z ∈ R, if critN z = 1 then pF z else 0) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun z _ => ?_; dsimp only [critN]; by_cases hc : z ∉ N ∧ crit z <;> simp [hc]
      have hR_crit_le : ∑ z ∈ R, (if critN z = 1 then pF z else 0) ≤ 2 * nC := by
        dsimp only [nC]; rw [mul_sum]; refine sum_le_sum fun z _ => ?_
        dsimp only [critN]; by_cases hcz : z ∉ N ∧ crit z
        · simp only [if_pos hcz, ↓reduceIte]; have hcd := hcrit_deg z hcz.2; have hht := htd2 z; have hac := hac_split z; omega
        · simp only [if_neg hcz, zero_ne_one, ↓reduceIte]; omega
      have hNR : Disjoint N R := disjoint_union_right.mpr ⟨hdNX, hN_disj_56⟩
      have hspF_split : spF = (∑ u ∈ N, pF u) + ∑ z ∈ R, pF z := by dsimp only [spF]; rw [sum_union hNR]
      have hle3 := hnC_le3 ha7t
      omega
    · rfl
    · rfl
    · rfl
    · rfl
    · -- heq_i5
      dsimp only [i5]; rw [hS_td5_eq, card_filter]; exact sum_congr rfl fun v _ => by rw [htd_split v]
    · -- hvalid
      intro gi S hS v hv
      have hd := hdeg_all v; have hts := htd_split v; have has := hac_split v
      have h41 := hta_le1 c4 v; have h51 := hta_le1 c5 v; have h61 := hta_le1 c6 v; have hF4 := hF0_all v
      have ht4_le1 : tCol c4 v ≤ 1 := by dsimp only [tCol]; split_ifs <;> omega
      have ha4_le1 : aCol c4 v ≤ 1 := by dsimp only [aCol]; split_ifs <;> omega
      have ht5_le1 : tCol c5 v ≤ 1 := by dsimp only [tCol]; split_ifs <;> omega
      have ha5_le1 : aCol c5 v ≤ 1 := by dsimp only [aCol]; split_ifs <;> omega
      have ht6_le1 : tCol c6 v ≤ 1 := by dsimp only [tCol]; split_ifs <;> omega
      have ha6_le1 : aCol c6 v ≤ 1 := by dsimp only [aCol]; split_ifs <;> omega
      have hcr_le1 : critN v ≤ 1 := by dsimp only [critN]; split_ifs <;> omega
      have hg0 : gi = 0 → v ∈ N := fun h => by rcases hS with ⟨_,rfl⟩|⟨h1,_⟩|⟨h1,_⟩|⟨h1,_⟩; exact hv; all_goals omega
      have hg1 : gi = 1 → v = x0 := fun h => by rcases hS with ⟨h1,_⟩|⟨_,rfl⟩|⟨h1,_⟩|⟨h1,_⟩; omega; exact mem_singleton.mp hv; all_goals omega
      have hg2 : gi = 2 → v ∈ R5 := fun h => by rcases hS with ⟨h1,_⟩|⟨h1,_⟩|⟨_,rfl⟩|⟨h1,_⟩; omega; omega; exact hv; omega
      have hg3 : gi = 3 → v ∈ R6 := fun h => by rcases hS with ⟨h1,_⟩|⟨h1,_⟩|⟨h1,_⟩|⟨_,rfl⟩; omega; omega; omega; exact hv
      refine ⟨by omega, by omega, fun h => hF0_N v (hg0 h), fun h1 h2 => (hg1 h1) ▸ ha7_spec.1 h2, hF4,
        ht4_le1, ha4_le1, h41, fun h => ?_, fun h1 h2 => by have := ha7_spec.2 h2 v (hg0 h1); omega,
        ht5_le1, ha5_le1, h51, fun h => ?_, ht6_le1, ha6_le1, h61, fun h => ?_,
        by omega, by omega, by omega, by omega, fun h => by have := hN_bud v (hg0 h); omega,
        hcr_le1, fun h => ?_, fun h1 h2 h3' hdm2 => ?_⟩
      · rw [hg1 h]; have ha4x : aCol c4 x0 = 1 := by dsimp only [aCol]; rw [if_pos (mem_pCols_iff.mpr ⟨e4, he4_val ▸ mem_insert_of_mem (mem_singleton_self _), hc4_eq⟩)]
        have := hta_le1 c4 x0; omega
      · have ht5 : tCol c5 v = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T5, hT5K⟩, (mem_erase.mp (hg2 h)).2, rfl⟩)]
        omega
      · have ht6 : tCol c6 v = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T6, hT6K⟩, (mem_erase.mp (hg3 h)).2, rfl⟩)]
        omega
      · have hcr : crit v := by by_contra hc; simp [critN, hc] at h
        have := hcrit_deg v hcr; omega
      · have hcr : crit v := by by_contra hc; simp [critN, hc] at h1
        have hv56 : v ∈ R5 ∪ R6 := by
          rcases h2 with rfl | rfl
          · exact mem_union_left _ (hg2 rfl)
          · exact mem_union_right _ (hg3 rfl)
        have hle2 := hd1_lin.1 ⟨v, mem_filter.mpr ⟨hv56, hcr, by omega⟩⟩
        dsimp only [dm, i5] at hdm2; split_ifs at hdm2 <;> omega
    · -- heq_tdF
      rw [hU_eq]
      have h0 : tdF v0 = 0 := by
        dsimp only [tdF]; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
        exact absurd (mem_union_left _ (mem_inter.mp hc).1) (disjoint_left.mp hF0_disj (mem_inter.mp hc).2)
      have hsum_all : ∑ x : Pt, tdF x = 3 * mF := by
        calc ∑ x : Pt, tdF x = ∑ x : Pt, ∑ γ ∈ F0, tCol γ x := sum_congr rfl fun x _ => by
              dsimp only [tdF, tCol]; rw [← card_filter]; congr 1; ext γ; simp only [mem_inter, mem_filter]; exact and_comm
          _ = ∑ γ ∈ F0, ∑ x : Pt, tCol γ x := sum_comm
          _ = ∑ γ ∈ F0, 3 * mCol γ := sum_congr rfl fun γ _ => hsum_tCol γ
          _ = 3 * mF := by rw [← mul_sum]
      have hs := add_sum_erase univ tdF (mem_univ v0); omega
    · -- heq_t4
      rw [hU_eq]; have hs := add_sum_erase univ (tCol c4) (mem_univ v0)
      have hsum := hsum_tCol c4; omega
    · -- heq_t5
      rw [hU_eq]; have hs := add_sum_erase univ (tCol c5) (mem_univ v0)
      have h0 : tCol c5 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T5, hT5K⟩, hT5v0, rfl⟩)]
      have hsum := hsum_tCol c5; omega
    · -- heq_t6
      rw [hU_eq]; have hs := add_sum_erase univ (tCol c6) (mem_univ v0)
      have h0 : tCol c6 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T6, hT6K⟩, hT6v0, rfl⟩)]
      have hsum := hsum_tCol c6; omega
    · -- hub_is5
      have hle7 : i5 ≤ 7 := by dsimp only [i5]; rw [hS_td5_eq]; exact (card_filter_le _ _).trans (by rw [card_union_of_disjoint hdNX, hN6, hX0_card])
      by_cases h1 : i5 ≤ 1
      · simp only [dm, if_pos h1, ↓reduceIte]; omega
      · by_cases h2 : i5 = 2
        · simp only [dm, if_neg h1, if_pos h2, one_ne_zero, ↓reduceIte]; omega
        · simp only [dm, if_neg h1, if_neg h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]; omega
    · -- hub_c2
      have heq : ∑ v ∈ R5 ∪ R6, (if critN v = 1 ∧ 2 ≤ pF v + aCol c4 v + aCol c5 v + aCol c6 v then (1 : ℤ) else 0) = (C2.card : ℤ) := by
        dsimp only [C2]; rw [← sum_boole]; refine sum_congr rfl fun v hv => ?_
        have hv_notN : v ∉ N := fun h => disjoint_left.mp hN_disj_56 h hv
        rw [hac_split v]; dsimp only [critN]; by_cases h1 : crit v <;> by_cases h2 : 2 ≤ ac L2 f v <;> simp [hv_notN, h1, h2]
      rw [heq]
      have hle4 : C2.card ≤ 4 := (card_filter_le _ _).trans (by rw [card_union_of_disjoint hd56, hR5_card, hR6_card])
      by_cases h1 : i5 ≤ 1
      · simp only [dm, if_pos h1, ↓reduceIte]; omega
      · by_cases h2 : i5 = 2
        · simp only [dm, if_neg h1, if_pos h2, one_ne_zero, ↓reduceIte]
          have := hd1_lin.2 (by dsimp only [i5] at h2; omega); omega
        · simp only [dm, if_neg h1, if_neg h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
          have h0' : C2 = ∅ := by by_contra hne; have := hd1_lin.1 (nonempty_iff_ne_empty.mpr hne); dsimp only [i5] at h1 h2; omega
          rw [h0', card_empty]; decide
    · -- hub_t6R5
      have h := htCol_R5_le c6 hc5_ne_c6.symm
      have h0 : tCol c6 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T6, hT6K⟩, hT6v0, rfl⟩)]
      rw [h0] at h
      have hle : (∑ r ∈ R5, (tCol c6 r : ℤ)) ≤ (m6 : ℤ) - 1 := by
        rw [← Nat.cast_sum]; dsimp only [m6] at hm6_ge1 ⊢; omega
      convert hle
    · -- hub_t5R6
      have h := htCol_R6_le c5 hc5_ne_c6
      have h0 : tCol c5 v0 = 1 := by dsimp only [tCol]; rw [if_pos (mem_tCols_iff.mpr ⟨⟨T5, hT5K⟩, hT5v0, rfl⟩)]
      rw [h0] at h
      have hle : (∑ r ∈ R6, (tCol c5 r : ℤ)) ≤ (m5 : ℤ) - 1 := by
        rw [← Nat.cast_sum]; dsimp only [m5] at hm5_ge1 ⊢; omega
      convert hle
    · -- hub_t4R5
      have h := htCol_R5_le c4 hc4_ne_c5; rw [ht4_v0] at h
      have := Int.ofNat_le.mpr h; push_cast at this; omega
    · -- hub_t4R6
      have h := htCol_R6_le c4 hc4_ne_c6; rw [ht4_v0] at h
      have := Int.ofNat_le.mpr h; push_cast at this; omega
    · -- hub_a4: ∑_N a4 + ∑_X0 a4 + ∑_{R5∪R6} (a4 - 2*a4c) ≤ 1!
      obtain ⟨hsum, hle⟩ := hsum_aCol c4
      have h0 : aCol c4 v0 = 1 := by dsimp only [aCol]; rw [if_pos (mem_pCols_iff.mpr ⟨e4, hv0_e4, hc4_eq⟩)]
      have hs1 := add_sum_erase univ (aCol c4) (mem_univ v0)
      -- Every c4-edge OTHER than e4 = {v0, x0} has a crit endpoint in R5 ∪ R6 (since v0, x0 are on e4 and crit u in N has aCol c4 u = 0)!
      have hother_le : (univ.filter fun e : ↑L2 => f e = some c4).card - 1 ≤ ∑ z ∈ R5 ∪ R6, if critN z = 1 then aCol c4 z else 0 := by
        have he4_in : e4 ∈ univ.filter fun e : ↑L2 => f e = some c4 := mem_filter.mpr ⟨mem_univ _, hc4_eq⟩
        rw [← card_erase_of_mem he4_in]
        have hrhs : ∑ z ∈ R5 ∪ R6, (if critN z = 1 then aCol c4 z else 0) = ((R5 ∪ R6).filter fun z => crit z ∧ aCol c4 z = 1).card := by
          rw [card_filter]; refine sum_congr rfl fun z hz => ?_
          have hz_notN : z ∉ N := fun h => disjoint_left.mp hN_disj_56 h hz
          dsimp only [critN, aCol]; by_cases hc : crit z <;> by_cases ha : c4 ∈ pCols L2 f z <;> simp [hz_notN, hc, ha]
        rw [hrhs]
        refine card_le_card_of_injOn (fun e => if h : (f e).isSome then (hMove2 e h).choose else v0) ?_ ?_
        · intro e he
          obtain ⟨hne4, hfe'⟩ := mem_erase.mp he; have hfe : f e = some c4 := (mem_filter.mp hfe').2
          have hs : (f e).isSome := by simp [hfe]
          simp only [dif_pos hs]
          set z := (hMove2 e hs).choose
          obtain ⟨hze, hcz⟩ := (hMove2 e hs).choose_spec
          have ha4z : aCol c4 z = 1 := by dsimp only [aCol]; rw [if_pos (mem_pCols_iff.mpr ⟨e, hze, hfe⟩)]
          have hz_notv0 : z ≠ v0 := fun h => disjoint_left.mp (hf.1 e e4 hne4 c4 hfe hc4_eq) (h ▸ hze) hv0_e4
          have hz_notx0 : z ≠ x0 := fun h => disjoint_left.mp (hf.1 e e4 hne4 c4 hfe hc4_eq) (h ▸ hze) (he4_val ▸ mem_insert_of_mem (mem_singleton_self _))
          have hz_notN : z ∉ N := fun hzN => by
            have hm : c4 ∈ usedCols K L2 c3 f z := mem_union_right _ (mem_pCols_iff.mpr ⟨e, hze, hfe⟩)
            rw [hN_crit_F0 z hzN hcz] at hm; simp [F0] at hm
          have hz56 : z ∈ R5 ∪ R6 := by
            have hm : z ∈ N ∪ (X0 ∪ (R5 ∪ R6)) := hU_eq.symm ▸ mem_erase.mpr ⟨hz_notv0, mem_univ _⟩
            rcases mem_union.mp hm with hN | hXR
            · exact absurd hN hz_notN
            · exact (mem_union.mp hXR).resolve_left fun hX => hz_notx0 (mem_singleton.mp hX)
          exact mem_filter.mpr ⟨hz56, hcz, ha4z⟩
        · intro e1 h1 e2 h2 heq
          have hf1' : f e1 = some c4 := (mem_filter.mp (mem_erase.mp h1).2).2
          have hf2' : f e2 = some c4 := (mem_filter.mp (mem_erase.mp h2).2).2
          have hs1 : (f e1).isSome := by simp [hf1']
          have hs2 : (f e2).isSome := by simp [hf2']
          simp only [dif_pos hs1, dif_pos hs2] at heq
          by_contra hne; exact disjoint_left.mp (hf.1 e1 e2 hne c4 hf1' hf2') (hMove2 e1 hs1).choose_spec.1 (heq ▸ (hMove2 e2 hs2).choose_spec.1)
      have hN_0 : ∑ u ∈ N, (if critN u = 1 then (aCol c4 u : ℤ) else 0) = 0 := by
        refine sum_eq_zero fun u hu => ?_; simp [critN, hu]
      have hNR : Disjoint N (X0 ∪ (R5 ∪ R6)) := disjoint_union_right.mpr ⟨hdNX, hN_disj_56⟩
      have htot : (∑ v ∈ N, (aCol c4 v : ℤ)) + (∑ v ∈ X0, (aCol c4 v : ℤ)) + (∑ v ∈ R5 ∪ R6, (aCol c4 v : ℤ)) =
          ((∑ v ∈ univ.erase v0, aCol c4 v : ℕ) : ℤ) := by
        rw [add_assoc, ← sum_union (disjoint_union_right.mpr ⟨hdX5, hdX6⟩), ← sum_union hNR, hU_eq]; push_cast; rfl
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hN_0, mul_zero, sub_zero]
      have hcast : ∑ z ∈ R5 ∪ R6, (if critN z = 1 then (aCol c4 z : ℤ) else 0) =
          ((∑ z ∈ R5 ∪ R6, if critN z = 1 then aCol c4 z else 0 : ℕ) : ℤ) := by
        push_cast; exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
      have hpos : 1 ≤ (univ.filter fun e : ↑L2 => f e = some c4).card := card_pos.mpr ⟨e4, mem_filter.mpr ⟨mem_univ _, hc4_eq⟩⟩
      rw [hcast]; omega
    · -- hub_a5
      rw [hU_eq]; obtain ⟨hsum, hle⟩ := hsum_aCol c5
      have h0 : aCol c5 v0 = 0 := by dsimp only [aCol]; rw [if_neg]; intro h; exact disjoint_left.mp (disjoint_tCols_pCols hf v0) (mem_tCols_iff.mpr ⟨⟨T5, hT5K⟩, hT5v0, rfl⟩) h
      have hs1 := add_sum_erase univ (aCol c5) (mem_univ v0)
      have hs2 := add_sum_erase univ (fun x => if crit x then aCol c5 x else 0) (mem_univ v0)
      have h0' : (if crit v0 then aCol c5 v0 else 0) = 0 := by rw [h0]; simp
      have hcr_eq : ∀ x ∈ univ.erase v0, (if critN x = 1 then aCol c5 x else 0) = (if crit x then aCol c5 x else 0) := fun x _ => by
        dsimp only [critN]; by_cases hxN : x ∈ N
        · simp only [hxN, not_true_eq_false, false_and, ↓reduceIte, zero_ne_one]
          by_cases hcx : crit x
          · rw [if_pos hcx]; dsimp only [aCol]; rw [if_neg]; intro h
            have hm : c5 ∈ usedCols K L2 c3 f x := mem_union_right _ h; rw [hN_crit_F0 x hxN hcx] at hm; simp [F0] at hm
          · rw [if_neg hcx]
        · by_cases hcx : crit x <;> simp [hxN, hcx]
      rw [sum_sub_distrib, ← mul_sum]
      have he1 : ∑ v ∈ univ.erase v0, (aCol c5 v : ℤ) = ((∑ v ∈ univ.erase v0, aCol c5 v : ℕ) : ℤ) := by push_cast; rfl
      have he2 : ∑ v ∈ univ.erase v0, (if critN v = 1 then (aCol c5 v : ℤ) else 0) =
          ((∑ v ∈ univ.erase v0, if crit v then aCol c5 v else 0 : ℕ) : ℤ) := by
        rw [Nat.cast_sum]; refine sum_congr rfl fun v hv => ?_
        have h1 := hcr_eq v hv; by_cases hc1 : critN v = 1 <;> by_cases hc2 : crit v <;> simp [hc1, hc2] at h1 ⊢ <;> omega
      rw [he1, he2]; omega
    · -- hub_a6
      rw [hU_eq]; obtain ⟨hsum, hle⟩ := hsum_aCol c6
      have h0 : aCol c6 v0 = 0 := by dsimp only [aCol]; rw [if_neg]; intro h; exact disjoint_left.mp (disjoint_tCols_pCols hf v0) (mem_tCols_iff.mpr ⟨⟨T6, hT6K⟩, hT6v0, rfl⟩) h
      have hs1 := add_sum_erase univ (aCol c6) (mem_univ v0)
      have hs2 := add_sum_erase univ (fun x => if crit x then aCol c6 x else 0) (mem_univ v0)
      have h0' : (if crit v0 then aCol c6 v0 else 0) = 0 := by rw [h0]; simp
      have hcr_eq : ∀ x ∈ univ.erase v0, (if critN x = 1 then aCol c6 x else 0) = (if crit x then aCol c6 x else 0) := fun x _ => by
        dsimp only [critN]; by_cases hxN : x ∈ N
        · simp only [hxN, not_true_eq_false, false_and, ↓reduceIte, zero_ne_one]
          by_cases hcx : crit x
          · rw [if_pos hcx]; dsimp only [aCol]; rw [if_neg]; intro h
            have hm : c6 ∈ usedCols K L2 c3 f x := mem_union_right _ h; rw [hN_crit_F0 x hxN hcx] at hm; simp [F0] at hm
          · rw [if_neg hcx]
        · by_cases hcx : crit x <;> simp [hxN, hcx]
      rw [sum_sub_distrib, ← mul_sum]
      have he1 : ∑ v ∈ univ.erase v0, (aCol c6 v : ℤ) = ((∑ v ∈ univ.erase v0, aCol c6 v : ℕ) : ℤ) := by push_cast; rfl
      have he2 : ∑ v ∈ univ.erase v0, (if critN v = 1 then (aCol c6 v : ℤ) else 0) =
          ((∑ v ∈ univ.erase v0, if crit v then aCol c6 v else 0 : ℕ) : ℤ) := by
        rw [Nat.cast_sum]; refine sum_congr rfl fun v hv => ?_
        have h1 := hcr_eq v hv; by_cases hc1 : critN v = 1 <;> by_cases hc2 : crit v <;> simp [hc1, hc2] at h1 ⊢ <;> omega
      rw [he1, he2]; omega
    · -- hub_pm0
      have hcast := Int.ofNat_le.mpr hpm0_nat
      have hrew : (∑ z ∈ R, if critN z = 0 then (pF z : ℤ) else -(pF z : ℤ)) =
          ((∑ z ∈ R, if critN z = 0 then pF z else 0 : ℕ) : ℤ) - ((∑ z ∈ R, if critN z = 1 then pF z else 0 : ℕ) : ℤ) := by
        push_cast; rw [← sum_sub_distrib]; refine sum_congr rfl fun z _ => ?_
        dsimp only [critN]; by_cases hc : z ∉ N ∧ crit z <;> simp [hc]
      dsimp only [R] at hcast hrew; rw [hrew]; rw [Nat.cast_add, Nat.cast_sum] at hcast; linarith
    · -- hub_h1 .. hub_h7
      simpa using hHall7 true false false
    · simpa using hHall7 false true false
    · simpa using hHall7 true true false
    · simpa using hHall7 false false true
    · simpa using hHall7 true false true
    · simpa using hHall7 false true true
    · simpa using hHall7 true true true
    · -- hub_ntdF (N, size 6, choose 2 = 15, KF)
      have hpb := pair_bound_subset_loc (K' := KF) hKF_sub h3 hlin N
      rw [hN6, hKF_card] at hpb
      have hs : ∑ v ∈ N, (2 * tdF v : ℤ) = ((2 * ∑ v ∈ N, (KF.filter fun T => v ∈ T).card : ℕ) : ℤ) := by
        rw [mul_sum]; push_cast; exact sum_congr rfl fun u _ => by rw [htdF_KF u]
      rw [hs]; have : (6 : ℕ).choose 2 = 15 := by decide
      omega
    · -- hub_ntd (N, size 6, choose 2 = 15, K \ {T5, T6})
      let K' := K \ {T5, T6}
      have hK'_card : K'.card = K.card - 2 := by
        have hsub : ({T5, T6} : Spc) ⊆ K := by intro T hT; rcases mem_insert.mp hT with rfl | h'; exact hT5K; exact mem_singleton.mp h' ▸ hT6K
        rw [card_sdiff_of_subset hsub, card_pair hT5_ne_T6]
      have hpb := pair_bound_subset_loc (K' := K') sdiff_subset h3 hlin N
      rw [hN6, hK'_card] at hpb
      have htd_eq : ∀ u ∈ N, (K'.filter fun T => u ∈ T).card = td K u := fun u hu => by
        congr 1; ext T; simp only [K', mem_filter, mem_sdiff, mem_insert, mem_singleton]
        refine ⟨fun ⟨⟨hTK, _⟩, huT⟩ => ⟨hTK, huT⟩, fun ⟨hTK, huT⟩ => ⟨⟨hTK, ?_⟩, huT⟩⟩
        rintro (rfl | rfl)
        · exact disjoint_left.mp hN_disj_56 hu (mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hu).1).1, huT⟩))
        · exact disjoint_left.mp hN_disj_56 hu (mem_union_right _ (mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hu).1).1, huT⟩))
      have hs : ∑ v ∈ N, (2 * (tdF v + tCol c4 v + tCol c5 v + tCol c6 v) : ℤ) =
          ((2 * ∑ v ∈ N, (K'.filter fun T => v ∈ T).card : ℕ) : ℤ) := by
        rw [mul_sum]; push_cast; refine sum_congr rfl fun u hu => ?_; have h1 := htd_split u; have h2 := htd_eq u hu; omega
      rw [hs]; have : (6 : ℕ).choose 2 = 15 := by decide
      omega
    · -- hub_n7tdF (N ∪ X0, size 7, choose 2 = 21, KF)
      have hpb := pair_bound_subset_loc (K' := KF) hKF_sub h3 hlin (N ∪ X0)
      have hNX_card : (N ∪ X0).card = 7 := by rw [card_union_of_disjoint hdNX, hN6, hX0_card]
      rw [hNX_card, hKF_card] at hpb
      have hs : ∑ v ∈ N ∪ X0, (2 * tdF v : ℤ) = ((2 * ∑ v ∈ N ∪ X0, (KF.filter fun T => v ∈ T).card : ℕ) : ℤ) := by
        rw [mul_sum]; push_cast; exact sum_congr rfl fun u _ => by rw [htdF_KF u]
      rw [hs]; have : (7 : ℕ).choose 2 = 21 := by decide
      omega
    · -- hub_n7td (N ∪ X0, size 7, choose 2 = 21, K \ {T5, T6})
      let K' := K \ {T5, T6}
      have hK'_card : K'.card = K.card - 2 := by
        have hsub : ({T5, T6} : Spc) ⊆ K := by intro T hT; rcases mem_insert.mp hT with rfl | h'; exact hT5K; exact mem_singleton.mp h' ▸ hT6K
        rw [card_sdiff_of_subset hsub, card_pair hT5_ne_T6]
      have hpb := pair_bound_subset_loc (K' := K') sdiff_subset h3 hlin (N ∪ X0)
      have hNX_card : (N ∪ X0).card = 7 := by rw [card_union_of_disjoint hdNX, hN6, hX0_card]
      rw [hNX_card, hK'_card] at hpb
      have htd_eq : ∀ v ∈ N ∪ X0, (K'.filter fun T => v ∈ T).card = td K v := fun v hv => by
        congr 1; ext T; simp only [K', mem_filter, mem_sdiff, mem_insert, mem_singleton]
        refine ⟨fun ⟨⟨hTK, _⟩, hvT⟩ => ⟨hTK, hvT⟩, fun ⟨hTK, hvT⟩ => ⟨⟨hTK, ?_⟩, hvT⟩⟩
        have hv_ne : v ≠ v0 := by rcases mem_union.mp hv with hN | hX; exact (mem_erase.mp (mem_filter.mp hN).1).1; rw [mem_singleton.mp hX]; exact hx0_ne_v0
        have hdisj_NX56 : Disjoint (N ∪ X0) (R5 ∪ R6) := disjoint_union_left.mpr ⟨hN_disj_56, disjoint_union_right.mpr ⟨hdX5, hdX6⟩⟩
        rintro (rfl | rfl)
        · exact disjoint_left.mp hdisj_NX56 hv (mem_union_left _ (mem_erase.mpr ⟨hv_ne, hvT⟩))
        · exact disjoint_left.mp hdisj_NX56 hv (mem_union_right _ (mem_erase.mpr ⟨hv_ne, hvT⟩))
      have hs : ∑ v ∈ N ∪ X0, (2 * (tdF v + tCol c4 v + tCol c5 v + tCol c6 v) : ℤ) =
          ((2 * ∑ v ∈ N ∪ X0, (K'.filter fun T => v ∈ T).card : ℕ) : ℤ) := by
        rw [mul_sum]; push_cast; refine sum_congr rfl fun u hu => ?_; have h1 := htd_split u; have h2 := htd_eq u hu; omega
      rw [hs]; have : (7 : ℕ).choose 2 = 21 := by decide
      omega
    · -- hub_s4
      have hhit := hTri_hit c4 2 (Or.inl ⟨rfl, rfl⟩)
      let V4 : Finset Pt := (N ∪ R).filter fun v => c4 ∈ usedCols K L2 c3 f v
      have hV4_eq : ∀ v ∈ N ∪ R, (tCol c4 v + aCol c4 v = 1) ↔ v ∈ V4 := fun v hv => by
        simp only [V4, mem_filter, hv, true_and]
        have hle1 := hta_le1 c4 v; dsimp only [tCol, aCol, usedCols] at hle1 ⊢
        by_cases h1 : c4 ∈ tCols K c3 v <;> by_cases h2 : c4 ∈ pCols L2 f v <;> simp [h1, h2] at hle1 ⊢
      have hnat : E19Farkas71.lb71 big 2 mF m4 ≤ ∑ v ∈ N ∪ R, if tCol c4 v + aCol c4 v = 1 then tdF v else 0 := by
        calc E19Farkas71.lb71 big 2 mF m4
            ≤ (KF.filter fun T => ∃ v ∈ T, c4 ∈ usedCols K L2 c3 f v).card := hhit
          _ ≤ ∑ T ∈ KF, (T ∩ V4).card := by
              rw [card_filter]; refine sum_le_sum fun T hTKF => ?_
              split_ifs with h
              · obtain ⟨v, hvT, hc4v⟩ := h
                have hv0 : v ≠ v0 := fun h0 => by
                  obtain ⟨A, hAF, rfl⟩ := mem_image.mp hTKF
                  exact disjoint_left.mp hF0_disj (mem_filter.mp hAF).2 (mem_union_left _ (mem_tCols_iff.mpr ⟨A, h0 ▸ hvT, rfl⟩))
                exact card_pos.mpr ⟨v, mem_inter.mpr ⟨hvT, mem_filter.mpr ⟨hU_eq.symm ▸ mem_erase.mpr ⟨hv0, mem_univ _⟩, hc4v⟩⟩⟩
              · exact Nat.zero_le _
          _ = ∑ v ∈ V4, tdF v := by
              calc _ = ∑ T ∈ KF, ∑ v ∈ V4, if v ∈ T then 1 else 0 := sum_congr rfl fun T _ => by rw [← card_filter]; congr 1; ext v; simp only [mem_inter, mem_filter]; exact and_comm
                _ = ∑ v ∈ V4, ∑ T ∈ KF, if v ∈ T then 1 else 0 := sum_comm
                _ = _ := sum_congr rfl fun v _ => by rw [← card_filter, htdF_KF v]
          _ = ∑ v ∈ N ∪ R, if tCol c4 v + aCol c4 v = 1 then tdF v else 0 := by
              rw [← sum_filter]; congr 1; ext v; simp only [V4, mem_filter]
              constructor; rintro ⟨hv, h⟩; exact ⟨hv, (hV4_eq v hv).mpr (mem_filter.mpr ⟨hv, h⟩)⟩
              rintro ⟨hv, h⟩; exact ⟨hv, (mem_filter.mp ((hV4_eq v hv).mp h)).2⟩
      have hcast := Int.ofNat_le.mpr hnat
      rw [sum_neg_distrib]; push_cast at hcast
      have h2 : ∑ v ∈ N ∪ R, (if tCol c4 v + aCol c4 v = 1 then (tdF v : ℤ) else 0) =
          ∑ v ∈ N ∪ R, ((if tCol c4 v + aCol c4 v = 1 then tdF v else 0 : ℕ) : ℤ) :=
        sum_congr rfl fun _ _ => by split_ifs <;> rfl
      rw [h2]; linarith
    · -- hub_s5
      have hhit := hTri_hit c5 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hov := hOv_c56 c5 T5 hT5K hT5v0 rfl (by simp [F0])
      have hnat : E19Farkas71.lb71 big 3 mF m5 + (∑ v ∈ N ∪ X0, if td K v = 5 ∧ tCol c5 v = 1 ∧ 3 ≤ tdF v then tdF v - 2 else 0) ≤
          ∑ v ∈ N ∪ R, if tCol c5 v + aCol c5 v = 1 then tdF v else 0 := by dsimp only [m5]; omega
      have hdisj_NX56 : Disjoint (N ∪ X0) (R5 ∪ R6) := disjoint_union_left.mpr ⟨hN_disj_56, disjoint_union_right.mpr ⟨hdX5, hdX6⟩⟩
      have hNR_eq : N ∪ R = (N ∪ X0) ∪ (R5 ∪ R6) := by dsimp only [R]; rw [union_assoc]
      rw [hNR_eq, sum_union hdisj_NX56] at hnat
      have hcast := Int.ofNat_le.mpr hnat
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum] at hcast
      have hrew : (∑ v ∈ N ∪ X0, -((if tCol c5 v + aCol c5 v = 1 then (tdF v : ℤ) else 0) -
            if tdF v + tCol c4 v + tCol c5 v + tCol c6 v = 5 ∧ tCol c5 v = 1 ∧ 3 ≤ tdF v then ((tdF v - 2 : ℕ) : ℤ) else 0)) +
          (∑ v ∈ R5 ∪ R6, -(if tCol c5 v + aCol c5 v = 1 then (tdF v : ℤ) else 0)) =
          (∑ v ∈ N ∪ X0, ((if td K v = 5 ∧ tCol c5 v = 1 ∧ 3 ≤ tdF v then tdF v - 2 else 0 : ℕ) : ℤ)) -
          (∑ v ∈ N ∪ X0, ((if tCol c5 v + aCol c5 v = 1 then tdF v else 0 : ℕ) : ℤ)) -
          (∑ v ∈ R5 ∪ R6, ((if tCol c5 v + aCol c5 v = 1 then tdF v else 0 : ℕ) : ℤ)) := by
        simp only [neg_sub, sum_sub_distrib, sum_neg_distrib]
        have e1 : ∑ v ∈ N ∪ X0, (if tdF v + tCol c4 v + tCol c5 v + tCol c6 v = 5 ∧ tCol c5 v = 1 ∧ 3 ≤ tdF v then ((tdF v - 2 : ℕ) : ℤ) else 0) =
            ∑ v ∈ N ∪ X0, ((if td K v = 5 ∧ tCol c5 v = 1 ∧ 3 ≤ tdF v then tdF v - 2 else 0 : ℕ) : ℤ) :=
          sum_congr rfl fun v _ => by rw [htd_split v]; split_ifs <;> rfl
        have e2 : ∑ v ∈ N ∪ X0, (if tCol c5 v + aCol c5 v = 1 then (tdF v : ℤ) else 0) =
            ∑ v ∈ N ∪ X0, ((if tCol c5 v + aCol c5 v = 1 then tdF v else 0 : ℕ) : ℤ) :=
          sum_congr rfl fun _ _ => by split_ifs <;> rfl
        have e3 : ∑ v ∈ R5 ∪ R6, (if tCol c5 v + aCol c5 v = 1 then (tdF v : ℤ) else 0) =
            ∑ v ∈ R5 ∪ R6, ((if tCol c5 v + aCol c5 v = 1 then tdF v else 0 : ℕ) : ℤ) :=
          sum_congr rfl fun _ _ => by split_ifs <;> rfl
        rw [e1, e2, e3]; ring
      rw [hrew]; linarith
    · -- hub_s6
      have hhit := hTri_hit c6 4 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      have hov := hOv_c56 c6 T6 hT6K hT6v0 rfl (by simp [F0])
      have hnat : E19Farkas71.lb71 big 4 mF m6 + (∑ v ∈ N ∪ X0, if td K v = 5 ∧ tCol c6 v = 1 ∧ 3 ≤ tdF v then tdF v - 2 else 0) ≤
          ∑ v ∈ N ∪ R, if tCol c6 v + aCol c6 v = 1 then tdF v else 0 := by dsimp only [m6]; omega
      have hdisj_NX56 : Disjoint (N ∪ X0) (R5 ∪ R6) := disjoint_union_left.mpr ⟨hN_disj_56, disjoint_union_right.mpr ⟨hdX5, hdX6⟩⟩
      have hNR_eq : N ∪ R = (N ∪ X0) ∪ (R5 ∪ R6) := by dsimp only [R]; rw [union_assoc]
      rw [hNR_eq, sum_union hdisj_NX56] at hnat
      have hcast := Int.ofNat_le.mpr hnat
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum] at hcast
      have hrew : (∑ v ∈ N ∪ X0, -((if tCol c6 v + aCol c6 v = 1 then (tdF v : ℤ) else 0) -
            if tdF v + tCol c4 v + tCol c5 v + tCol c6 v = 5 ∧ tCol c6 v = 1 ∧ 3 ≤ tdF v then ((tdF v - 2 : ℕ) : ℤ) else 0)) +
          (∑ v ∈ R5 ∪ R6, -(if tCol c6 v + aCol c6 v = 1 then (tdF v : ℤ) else 0)) =
          (∑ v ∈ N ∪ X0, ((if td K v = 5 ∧ tCol c6 v = 1 ∧ 3 ≤ tdF v then tdF v - 2 else 0 : ℕ) : ℤ)) -
          (∑ v ∈ N ∪ X0, ((if tCol c6 v + aCol c6 v = 1 then tdF v else 0 : ℕ) : ℤ)) -
          (∑ v ∈ R5 ∪ R6, ((if tCol c6 v + aCol c6 v = 1 then tdF v else 0 : ℕ) : ℤ)) := by
        simp only [neg_sub, sum_sub_distrib, sum_neg_distrib]
        have e1 : ∑ v ∈ N ∪ X0, (if tdF v + tCol c4 v + tCol c5 v + tCol c6 v = 5 ∧ tCol c6 v = 1 ∧ 3 ≤ tdF v then ((tdF v - 2 : ℕ) : ℤ) else 0) =
            ∑ v ∈ N ∪ X0, ((if td K v = 5 ∧ tCol c6 v = 1 ∧ 3 ≤ tdF v then tdF v - 2 else 0 : ℕ) : ℤ) :=
          sum_congr rfl fun v _ => by rw [htd_split v]; split_ifs <;> rfl
        have e2 : ∑ v ∈ N ∪ X0, (if tCol c6 v + aCol c6 v = 1 then (tdF v : ℤ) else 0) =
            ∑ v ∈ N ∪ X0, ((if tCol c6 v + aCol c6 v = 1 then tdF v else 0 : ℕ) : ℤ) :=
          sum_congr rfl fun _ _ => by split_ifs <;> rfl
        have e3 : ∑ v ∈ R5 ∪ R6, (if tCol c6 v + aCol c6 v = 1 then (tdF v : ℤ) else 0) =
            ∑ v ∈ R5 ∪ R6, ((if tCol c6 v + aCol c6 v = 1 then tdF v else 0 : ℕ) : ℤ) :=
          sum_congr rfl fun _ _ => by split_ifs <;> rfl
        rw [e1, e2, e3]; ring
      rw [hrew]; linarith

end E19H4R1H3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 :=
  fun hK13 hK15 h3 h2L2 hlin hL2_noK hbud htd2 c3₀ hc3₀ hbal₀ =>
    E19H4R1H3.exists_cap5_balanced_ge13 hK13 hK15 h3 h2L2 hlin hL2_noK hbud htd2 c3₀ hc3₀ hbal₀
