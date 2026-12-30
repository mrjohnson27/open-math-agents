import OMAStatements.S_oeis_a283646_c2
import Mathlib

/-!
Rule 694 from a single ON cell. For every stage `n ≥ 11` we prove a partial description of the
evolution (cells that are not described are left unknown):
* near the left corner (`x + n ≤ 6`, all `y`) the pattern is periodic in `n` with period 8 (table `Wd`);
* on the rows `|y| ≤ 3` between the corner and the centre the pattern is fixed in space and
  periodic in `x` with period 8, alternating with the parity of `n` (table `Bo`, some cells unknown);
* the box `|x| ≤ 2`, `|y| ≤ 3` alternates with the parity of `n` (table `Co`, some cells unknown).
The step of the induction is a finite three-valued check: an unknown neighbour is allowed to be
either value. The stages `n ≤ 11` are checked against an explicit table (`Ed`).
This gives the x-axis exactly, then `a n - a (n - 8) = 2 ^ (n - 14) * G (n % 8)` and the closed
form `255 * a n + Hc n = G (n % 8) * 2 ^ (n - 6)`, from which the recurrence and the g.f. follow.
-/

namespace HB66R694

open OMA.S_oeis_a283646_c2
open PowerSeries

def rl (c l rr d u : Bool) : Bool :=
  Nat.testBit 694 (c.toNat + 2 * (l.toNat + rr.toNat + d.toNat + u.toNat))

theorem state_zero (x y : ℤ) : state 694 0 x y = decide (x = 0 ∧ y = 0) := rfl

theorem state_succ (n : ℕ) (x y : ℤ) :
    state 694 (n + 1) x y = rl (state 694 n x y) (state 694 n (x - 1) y) (state 694 n (x + 1) y)
      (state 694 n x (y - 1)) (state 694 n x (y + 1)) := rfl

theorem rl_swap : ∀ c l rr d u : Bool, rl c l rr d u = rl c rr l d u := by decide +kernel

theorem rl_off : rl false false false false false = false := by decide +kernel

theorem toNatEx (z : ℤ) (h : 0 ≤ z) : ∃ i : ℕ, z = (i : ℤ) :=
  ⟨z.toNat, (Int.toNat_of_nonneg h).symm⟩

theorem symm_x (n : ℕ) : ∀ x y : ℤ, state 694 n (-x) y = state 694 n x y := by
  induction n with
  | zero =>
    intro x y
    rw [state_zero, state_zero]
    by_cases hx : x = 0
    · subst hx
      simp
    · have h1 : ¬ (-x = 0 ∧ y = 0) := by omega
      have h2 : ¬ (x = 0 ∧ y = 0) := by omega
      rw [decide_eq_false h1, decide_eq_false h2]
  | succ n ih =>
    intro x y
    rw [state_succ, state_succ]
    have h1 : -x - 1 = -(x + 1) := by ring
    have h2 : -x + 1 = -(x - 1) := by ring
    rw [h1, h2, ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y - 1), ih x (y + 1)]
    exact rl_swap _ _ _ _ _

/-! ### Exact stages `0 ≤ n ≤ 11` -/

def rowsD : List (List ℕ) := [[1], [2, 7, 2], [4, 10, 21, 10, 4], [8, 28, 54, 107, 54, 28, 8], [16, 40, 124, 238, 341, 238, 124, 40, 16], [32, 112, 136, 508, 730, 1707, 730, 508, 136, 112, 32], [64, 160, 336, 584, 1524, 2482, 5981, 2482, 1524, 584, 336, 160, 64], [128, 448, 864, 1584, 3544, 7148, 14198, 26291, 14198, 7148, 3544, 1584, 864, 448, 128], [256, 640, 1984, 3808, 7536, 15288, 30684, 61166, 89461, 61166, 30684, 15288, 7536, 3808, 1984, 640, 256], [512, 1792, 2176, 8128, 15840, 30960, 63352, 126908, 187866, 432843, 187866, 126908, 63352, 30960, 15840, 8128, 2176, 1792, 512], [1024, 2560, 5376, 9344, 32704, 64480, 128496, 257784, 384884, 637874, 1537501, 637874, 384884, 257784, 128496, 64480, 32704, 9344, 5376, 2560, 1024], [2048, 7168, 13824, 25344, 40064, 131008, 260064, 517104, 777704, 1818348, 3635062, 6712115, 3635062, 1818348, 777704, 517104, 260064, 131008, 40064, 25344, 13824, 7168, 2048]]

def Ed (n : ℕ) (x y : ℤ) : Bool :=
  if 0 ≤ x + (n:ℤ) ∧ x ≤ (n:ℤ) ∧ 0 ≤ y + (n:ℤ) ∧ y ≤ (n:ℤ) then
    Nat.testBit ((rowsD.getD n []).getD (y + (n:ℤ)).toNat 0) (x + (n:ℤ)).toNat
  else false

theorem Ed_out (n : ℕ) (x y : ℤ) (h : x < -(n:ℤ) ∨ (n:ℤ) < x ∨ y < -(n:ℤ) ∨ (n:ℤ) < y) :
    Ed n x y = false := by
  unfold Ed
  split
  · exfalso
    omega
  · rfl

theorem Ed_check : ∀ n : ℕ, n < 11 → ∀ i : ℕ, i < 2 * n + 3 → ∀ j : ℕ, j < 2 * n + 3 →
    rl (Ed n ((i:ℤ) - ((n:ℤ) + 1)) ((j:ℤ) - ((n:ℤ) + 1)))
       (Ed n ((i:ℤ) - ((n:ℤ) + 1) - 1) ((j:ℤ) - ((n:ℤ) + 1)))
       (Ed n ((i:ℤ) - ((n:ℤ) + 1) + 1) ((j:ℤ) - ((n:ℤ) + 1)))
       (Ed n ((i:ℤ) - ((n:ℤ) + 1)) ((j:ℤ) - ((n:ℤ) + 1) - 1))
       (Ed n ((i:ℤ) - ((n:ℤ) + 1)) ((j:ℤ) - ((n:ℤ) + 1) + 1))
      = Ed (n + 1) ((i:ℤ) - ((n:ℤ) + 1)) ((j:ℤ) - ((n:ℤ) + 1)) := by
  decide +kernel

theorem Ed_zero (x y : ℤ) : state 694 0 x y = Ed 0 x y := by
  by_cases h : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h
    decide +kernel
  · rw [state_zero, decide_eq_false h, Ed_out 0 x y (by omega)]

theorem Ed_all : ∀ n : ℕ, n ≤ 11 → ∀ x y : ℤ, state 694 n x y = Ed n x y := by
  intro n
  induction n with
  | zero =>
    intro _ x y
    exact Ed_zero x y
  | succ n ih =>
    intro hn x y
    have ih' := ih (by omega)
    rw [state_succ, ih' x y, ih' (x - 1) y, ih' (x + 1) y, ih' x (y - 1), ih' x (y + 1)]
    by_cases hb : -((n:ℤ) + 1) ≤ x ∧ x ≤ (n:ℤ) + 1 ∧ -((n:ℤ) + 1) ≤ y ∧ y ≤ (n:ℤ) + 1
    · obtain ⟨i, hi⟩ := toNatEx (x + ((n:ℤ) + 1)) (by omega)
      obtain ⟨j, hj⟩ := toNatEx (y + ((n:ℤ) + 1)) (by omega)
      have hx : x = (i:ℤ) - ((n:ℤ) + 1) := by omega
      have hy : y = (j:ℤ) - ((n:ℤ) + 1) := by omega
      subst hx hy
      exact Ed_check n (by omega) i (by omega) j (by omega)
    · rw [Ed_out n x y (by omega), Ed_out n (x - 1) y (by omega), Ed_out n (x + 1) y (by omega),
        Ed_out n x (y - 1) (by omega), Ed_out n x (y + 1) (by omega),
        Ed_out (n + 1) x y (by omega)]
      exact rl_off

/-! ### Tables for stages `n ≥ 11` -/

def wrowsD : List (List ℕ) := [[64, 160, 496, 952, 1884, 3822, 7671], [64, 224, 272, 1016, 1980, 3870, 7919], [64, 160, 336, 584, 2044, 4030, 8031], [64, 224, 432, 792, 1252, 4094, 8127], [64, 160, 496, 952, 1364, 2274, 8191], [64, 224, 272, 1016, 1460, 3078, 4841], [64, 160, 336, 584, 1524, 2482, 6141], [64, 224, 432, 792, 1772, 3574, 7099]]

def Wd (k : ℕ) (u y : ℤ) : Bool :=
  if 0 ≤ u ∧ u ≤ 6 ∧ -6 ≤ y ∧ y ≤ 6 then
    Nat.testBit ((wrowsD.getD k []).getD u.toNat 0) (y + 6).toNat
  else false

theorem Wd_out (k : ℕ) (u y : ℤ) (h : u < 0 ∨ 6 < u ∨ y < -6 ∨ 6 < y) : Wd k u y = false := by
  unfold Wd
  split
  · exfalso
    omega
  · rfl

def bmD : List ℕ := [127, 127, 62, 62, 127, 127, 127, 62, 127, 127, 62, 62, 127, 127, 127, 62]
def bvD : List ℕ := [127, 119, 62, 28, 107, 119, 127, 28, 127, 119, 62, 28, 99, 119, 127, 28]
def cmD : List ℕ := [62, 127, 127, 127, 62, 62, 127, 127, 127, 62]
def cvD : List ℕ := [62, 119, 107, 119, 62, 62, 119, 107, 119, 62]

/-- The strip `|y| ≤ 3`: value at a cell with `(-x) % 8 = r % 8` for stages of parity `p`. -/
def Bo (p : ℕ) (r y : ℤ) : Option Bool :=
  if -3 ≤ y ∧ y ≤ 3 then
    (if Nat.testBit (bmD.getD (8 * p + (r % 8).toNat) 0) (y + 3).toNat then
      some (Nat.testBit (bvD.getD (8 * p + (r % 8).toNat) 0) (y + 3).toNat) else none)
  else none

/-- The centre box `|x| ≤ 2`, `|y| ≤ 3` for stages of parity `p`. -/
def Co (p : ℕ) (x y : ℤ) : Option Bool :=
  if -2 ≤ x ∧ x ≤ 2 ∧ -3 ≤ y ∧ y ≤ 3 then
    (if Nat.testBit (cmD.getD (5 * p + (x + 2).toNat) 0) (y + 3).toNat then
      some (Nat.testBit (cvD.getD (5 * p + (x + 2).toNat) 0) (y + 3).toNat) else none)
  else none

/-- Left part, in the frame `u = x + n` of the left corner, for `n % 8 = k`. -/
def Lv (k : ℕ) (u y : ℤ) : Option Bool :=
  if u ≤ 6 then some (Wd k u y) else Bo (k % 2) ((k:ℤ) - u) y

def Kv (n : ℕ) (x y : ℤ) : Option Bool :=
  if x ≤ -3 then Lv (n % 8) (x + n) y else if x ≤ 2 then Co (n % 2) x y else Lv (n % 8) (-x + n) y

def Nb (p : ℕ) (x y : ℤ) : Option Bool :=
  if x ≤ -3 ∨ 3 ≤ x then Bo p 3 y else Co p x y

theorem Bo_out (p : ℕ) (r y : ℤ) (h : y < -3 ∨ 3 < y) : Bo p r y = none := by
  unfold Bo
  rw [if_neg (show ¬ (-3 ≤ y ∧ y ≤ 3) by omega)]

theorem Co_out (p : ℕ) (x y : ℤ) (h : y < -3 ∨ 3 < y) : Co p x y = none := by
  unfold Co
  rw [if_neg (show ¬ (-2 ≤ x ∧ x ≤ 2 ∧ -3 ≤ y ∧ y ≤ 3) by omega)]

theorem Lv_lo (k : ℕ) (u y : ℤ) (h : u ≤ 6) : Lv k u y = some (Wd k u y) := by
  unfold Lv
  rw [if_pos h]

theorem Lv_B (k : ℕ) (u y s : ℤ) (hu : 7 ≤ u) (hr : ((k:ℤ) - u) % 8 = s % 8) :
    Lv k u y = Bo (k % 2) s y := by
  unfold Lv
  rw [if_neg (show ¬ (u ≤ 6) by omega)]
  unfold Bo
  rw [hr]

theorem Lv_none (k : ℕ) (u y : ℤ) (hu : 7 ≤ u) (hy : y < -3 ∨ 3 < y) : Lv k u y = none := by
  unfold Lv
  rw [if_neg (show ¬ (u ≤ 6) by omega)]
  exact Bo_out _ _ _ hy

theorem Kv_L (n : ℕ) (x y : ℤ) (h : x ≤ -3) : Kv n x y = Lv (n % 8) (x + n) y := by
  unfold Kv
  rw [if_pos h]

theorem Kv_C (n : ℕ) (x y : ℤ) (h1 : -2 ≤ x) (h2 : x ≤ 2) : Kv n x y = Co (n % 2) x y := by
  unfold Kv
  rw [if_neg (show ¬ (x ≤ -3) by omega), if_pos h2]

theorem Kv_Nb (n : ℕ) (hn : 10 ≤ n) (x y : ℤ) (h1 : -3 ≤ x) (h2 : x ≤ 3) :
    Kv n x y = Nb (n % 2) x y := by
  unfold Kv Nb
  by_cases ha : x ≤ -3
  · rw [if_pos ha, if_pos (show x ≤ -3 ∨ 3 ≤ x from Or.inl ha)]
    rw [Lv_B (n % 8) (x + n) y 3 (by omega) (by omega)]
    rw [show n % 8 % 2 = n % 2 by omega]
  · rw [if_neg ha]
    by_cases hb : x ≤ 2
    · rw [if_pos hb, if_neg (show ¬ (x ≤ -3 ∨ 3 ≤ x) by omega)]
    · rw [if_neg hb, if_pos (show x ≤ -3 ∨ 3 ≤ x from Or.inr (by omega))]
      rw [Lv_B (n % 8) (-x + n) y 3 (by omega) (by omega)]
      rw [show n % 8 % 2 = n % 2 by omega]

/-! ### Three-valued local check -/

def Ag (o : Option Bool) (v : Bool) : Prop := ∀ b, o = some b → v = b

def opts : Option Bool → List Bool
  | some b => [b]
  | none => [false, true]

theorem mem_opts (o : Option Bool) (v : Bool) (h : Ag o v) : v ∈ opts o := by
  cases o with
  | none => cases v <;> simp [opts]
  | some b =>
    rw [h b rfl]
    simp [opts]

def chk (c l r d u : Option Bool) (t : Bool) : Bool :=
  (opts c).all fun c' => (opts l).all fun l' => (opts r).all fun r' =>
    (opts d).all fun d' => (opts u).all fun u' => rl c' l' r' d' u' == t

theorem chk_sound (c l r d u : Option Bool) (t : Bool) (vc vl vr vd vu : Bool)
    (h : chk c l r d u t = true) (hc : Ag c vc) (hl : Ag l vl) (hr : Ag r vr) (hd : Ag d vd)
    (hu : Ag u vu) : rl vc vl vr vd vu = t := by
  unfold chk at h
  simp only [List.all_eq_true] at h
  have := h vc (mem_opts c vc hc) vl (mem_opts l vl hl) vr (mem_opts r vr hr) vd
    (mem_opts d vd hd) vu (mem_opts u vu hu)
  simpa using this

def cOK (o : Option Bool) (f : Bool → Bool) : Bool :=
  match o with
  | some t => f t
  | none => true

theorem cOK_use (o : Option Bool) (f : Bool → Bool) (h : cOK o f = true) (t : Bool)
    (ho : o = some t) : f t = true := by
  subst ho
  exact h

theorem LstepF : ∀ k : ℕ, k < 8 → ∀ i : ℕ, i < 9 → ∀ j : ℕ, j < 15 →
    cOK (Lv ((k + 1) % 8) (i:ℤ) ((j:ℤ) - 7)) (fun t => chk (Lv k ((i:ℤ) - 1) ((j:ℤ) - 7))
      (Lv k ((i:ℤ) - 2) ((j:ℤ) - 7)) (Lv k (i:ℤ) ((j:ℤ) - 7)) (Lv k ((i:ℤ) - 1) ((j:ℤ) - 7 - 1))
      (Lv k ((i:ℤ) - 1) ((j:ℤ) - 7 + 1)) t) = true := by
  decide +kernel

theorem BstepF : ∀ p : ℕ, p < 2 → ∀ r : ℕ, r < 8 → ∀ j : ℕ, j < 7 →
    cOK (Bo (1 - p) ((r:ℤ) + 1) ((j:ℤ) - 3)) (fun t => chk (Bo p ((r:ℤ) + 1) ((j:ℤ) - 3))
      (Bo p ((r:ℤ) + 2) ((j:ℤ) - 3)) (Bo p (r:ℤ) ((j:ℤ) - 3)) (Bo p ((r:ℤ) + 1) ((j:ℤ) - 3 - 1))
      (Bo p ((r:ℤ) + 1) ((j:ℤ) - 3 + 1)) t) = true := by
  decide +kernel

theorem MstepF : ∀ p : ℕ, p < 2 → ∀ j : ℕ, j < 7 →
    cOK (Bo (1 - p) 3 ((j:ℤ) - 3)) (fun t => chk (Bo p 3 ((j:ℤ) - 3)) (Bo p 4 ((j:ℤ) - 3))
      (Co p (-2) ((j:ℤ) - 3)) (Bo p 3 ((j:ℤ) - 3 - 1)) (Bo p 3 ((j:ℤ) - 3 + 1)) t) = true := by
  decide +kernel

theorem CstepF : ∀ p : ℕ, p < 2 → ∀ i : ℕ, i < 5 → ∀ j : ℕ, j < 7 →
    cOK (Co (1 - p) ((i:ℤ) - 2) ((j:ℤ) - 3)) (fun t => chk (Nb p ((i:ℤ) - 2) ((j:ℤ) - 3))
      (Nb p ((i:ℤ) - 2 - 1) ((j:ℤ) - 3)) (Nb p ((i:ℤ) - 2 + 1) ((j:ℤ) - 3))
      (Nb p ((i:ℤ) - 2) ((j:ℤ) - 3 - 1)) (Nb p ((i:ℤ) - 2) ((j:ℤ) - 3 + 1)) t) = true := by
  decide +kernel

theorem Lstep (k : ℕ) (hk : k < 8) (u y : ℤ) (t : Bool) (ht : Lv ((k + 1) % 8) u y = some t) :
    chk (Lv k (u - 1) y) (Lv k (u - 2) y) (Lv k u y) (Lv k (u - 1) (y - 1)) (Lv k (u - 1) (y + 1))
      t = true := by
  by_cases hA : 0 ≤ u ∧ u ≤ 8 ∧ -7 ≤ y ∧ y ≤ 7
  · obtain ⟨i, hi⟩ := toNatEx u hA.1
    obtain ⟨j, hj⟩ := toNatEx (y + 7) (by omega)
    have hy : y = (j:ℤ) - 7 := by omega
    subst hi hy
    exact cOK_use _ _ (LstepF k hk i (by omega) j (by omega)) t ht
  · by_cases hB : u ≤ 6
    · rw [Lv_lo ((k + 1) % 8) u y hB, Wd_out ((k + 1) % 8) u y (by omega)] at ht
      have ht' : t = false := (Option.some.inj ht).symm
      subst ht'
      rw [Lv_lo k (u - 1) y (by omega), Lv_lo k (u - 2) y (by omega), Lv_lo k u y hB,
        Lv_lo k (u - 1) (y - 1) (by omega), Lv_lo k (u - 1) (y + 1) (by omega)]
      rw [Wd_out k (u - 1) y (by omega), Wd_out k (u - 2) y (by omega), Wd_out k u y (by omega),
        Wd_out k (u - 1) (y - 1) (by omega), Wd_out k (u - 1) (y + 1) (by omega)]
      decide
    · by_cases hy : -3 ≤ y ∧ y ≤ 3
      · obtain ⟨r, hr⟩ := toNatEx (((k:ℤ) - u) % 8) (by omega)
        have hr8 : r < 8 := by omega
        rw [Lv_B ((k + 1) % 8) u y ((r:ℤ) + 1) (by omega) (by omega),
          show (k + 1) % 8 % 2 = 1 - k % 2 by omega] at ht
        rw [Lv_B k (u - 1) y ((r:ℤ) + 1) (by omega) (by omega),
          Lv_B k (u - 2) y ((r:ℤ) + 2) (by omega) (by omega),
          Lv_B k u y (r:ℤ) (by omega) (by omega),
          Lv_B k (u - 1) (y - 1) ((r:ℤ) + 1) (by omega) (by omega),
          Lv_B k (u - 1) (y + 1) ((r:ℤ) + 1) (by omega) (by omega)]
        obtain ⟨j, hj⟩ := toNatEx (y + 3) (by omega)
        have hy' : y = (j:ℤ) - 3 := by omega
        subst hy'
        exact cOK_use _ _ (BstepF (k % 2) (by omega) r hr8 j (by omega)) t ht
      · rw [Lv_none ((k + 1) % 8) u y (by omega) (by omega)] at ht
        cases ht

/-! ### The invariant -/

def Inv (n : ℕ) : Prop :=
  (∀ x y : ℤ, x ≤ -3 → Ag (Lv (n % 8) (x + n) y) (state 694 n x y)) ∧
  (∀ x y : ℤ, -2 ≤ x → x ≤ 2 → Ag (Co (n % 2) x y) (state 694 n x y))

theorem Kag (n : ℕ) (hI : Inv n) (x y : ℤ) : Ag (Kv n x y) (state 694 n x y) := by
  unfold Kv
  by_cases h1 : x ≤ -3
  · rw [if_pos h1]
    exact hI.1 x y h1
  · rw [if_neg h1]
    by_cases h2 : x ≤ 2
    · rw [if_pos h2]
      exact hI.2 x y (by omega) h2
    · rw [if_neg h2, ← symm_x n x y]
      exact hI.1 (-x) y (by omega)

theorem A11_check : ∀ i : ℕ, i < 9 → ∀ j : ℕ, j < 23 →
    cOK (Lv 3 (i:ℤ) ((j:ℤ) - 11)) (fun t => Ed 11 ((i:ℤ) - 11) ((j:ℤ) - 11) == t) = true := by
  decide +kernel

theorem C11_check : ∀ i : ℕ, i < 5 → ∀ j : ℕ, j < 7 →
    cOK (Co 1 ((i:ℤ) - 2) ((j:ℤ) - 3)) (fun t => Ed 11 ((i:ℤ) - 2) ((j:ℤ) - 3) == t) = true := by
  decide +kernel

theorem Inv11 : Inv 11 := by
  constructor
  · intro x y hx t ht
    rw [Ed_all 11 le_rfl x y]
    have e11 : (11:ℕ) % 8 = 3 := by norm_num
    rw [e11] at ht
    by_cases hb : -11 ≤ x ∧ -11 ≤ y ∧ y ≤ 11
    · obtain ⟨i, hi⟩ := toNatEx (x + 11) (by omega)
      obtain ⟨j, hj⟩ := toNatEx (y + 11) (by omega)
      have hx' : x = (i:ℤ) - 11 := by omega
      have hy' : y = (j:ℤ) - 11 := by omega
      subst hx' hy'
      have e : (i:ℤ) - 11 + ((11:ℕ):ℤ) = (i:ℤ) := by norm_num
      rw [e] at ht
      have := cOK_use _ _ (A11_check i (by omega) j (by omega)) t ht
      simpa using this
    · rw [Ed_out 11 x y (by omega)]
      by_cases hu : x + ((11:ℕ):ℤ) ≤ 6
      · rw [Lv_lo 3 (x + ((11:ℕ):ℤ)) y hu, Wd_out 3 (x + ((11:ℕ):ℤ)) y (by omega)] at ht
        exact Option.some.inj ht
      · rw [Lv_none 3 (x + ((11:ℕ):ℤ)) y (by omega) (by omega)] at ht
        cases ht
  · intro x y h1 h2 t ht
    rw [Ed_all 11 le_rfl x y]
    have e11 : (11:ℕ) % 2 = 1 := by norm_num
    rw [e11] at ht
    by_cases hy : -3 ≤ y ∧ y ≤ 3
    · obtain ⟨i, hi⟩ := toNatEx (x + 2) (by omega)
      obtain ⟨j, hj⟩ := toNatEx (y + 3) (by omega)
      have hx' : x = (i:ℤ) - 2 := by omega
      have hy' : y = (j:ℤ) - 3 := by omega
      subst hx' hy'
      have := cOK_use _ _ (C11_check i (by omega) j (by omega)) t ht
      simpa using this
    · rw [Co_out 1 x y (by omega)] at ht
      cases ht

theorem Inv_succ (n : ℕ) (hn : 11 ≤ n) (hI : Inv n) : Inv (n + 1) := by
  have hK := Kag n hI
  constructor
  · intro x y hx t ht
    rw [state_succ]
    refine chk_sound (Kv n x y) (Kv n (x - 1) y) (Kv n (x + 1) y) (Kv n x (y - 1))
      (Kv n x (y + 1)) t _ _ _ _ _ ?_ (hK x y) (hK (x - 1) y) (hK (x + 1) y) (hK x (y - 1))
      (hK x (y + 1))
    by_cases h4 : x ≤ -4
    · rw [Kv_L n x y hx, Kv_L n (x - 1) y (by omega), Kv_L n (x + 1) y (by omega),
        Kv_L n x (y - 1) hx, Kv_L n x (y + 1) hx]
      have e1 : x + (n:ℤ) = x + ((n + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      have e2 : x - 1 + (n:ℤ) = x + ((n + 1 : ℕ) : ℤ) - 2 := by push_cast; ring
      have e3 : x + 1 + (n:ℤ) = x + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2, e3]
      have hm : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
      rw [hm] at ht
      exact Lstep (n % 8) (Nat.mod_lt _ (by norm_num)) _ y t ht
    · obtain rfl : x = -3 := by omega
      rw [Kv_L n (-3) y (by norm_num), Kv_L n (-3 - 1) y (by norm_num),
        Kv_C n (-3 + 1) y (by norm_num) (by norm_num), Kv_L n (-3) (y - 1) (by norm_num),
        Kv_L n (-3) (y + 1) (by norm_num)]
      by_cases hy : -3 ≤ y ∧ y ≤ 3
      · rw [Lv_B (n % 8) (-3 + (n:ℤ)) y 3 (by omega) (by omega),
          Lv_B (n % 8) (-3 - 1 + (n:ℤ)) y 4 (by omega) (by omega),
          Lv_B (n % 8) (-3 + (n:ℤ)) (y - 1) 3 (by omega) (by omega),
          Lv_B (n % 8) (-3 + (n:ℤ)) (y + 1) 3 (by omega) (by omega)]
        rw [show (-3:ℤ) + 1 = -2 by norm_num, show n % 8 % 2 = n % 2 by omega]
        rw [Lv_B ((n + 1) % 8) (-3 + ((n + 1 : ℕ) : ℤ)) y 3 (by omega) (by omega),
          show (n + 1) % 8 % 2 = 1 - n % 2 by omega] at ht
        obtain ⟨j, hj⟩ := toNatEx (y + 3) (by omega)
        have hy' : y = (j:ℤ) - 3 := by omega
        subst hy'
        exact cOK_use _ _ (MstepF (n % 2) (Nat.mod_lt _ (by norm_num)) j (by omega)) t ht
      · rw [Lv_none ((n + 1) % 8) (-3 + ((n + 1 : ℕ) : ℤ)) y (by omega) (by omega)] at ht
        cases ht
  · intro x y h1 h2 t ht
    rw [state_succ]
    have hp : (n + 1) % 2 = 1 - n % 2 := by omega
    rw [hp] at ht
    by_cases hy : -3 ≤ y ∧ y ≤ 3
    · refine chk_sound (Kv n x y) (Kv n (x - 1) y) (Kv n (x + 1) y) (Kv n x (y - 1))
        (Kv n x (y + 1)) t _ _ _ _ _ ?_ (hK x y) (hK (x - 1) y) (hK (x + 1) y) (hK x (y - 1))
        (hK x (y + 1))
      rw [Kv_Nb n (by omega) x y (by omega) (by omega),
        Kv_Nb n (by omega) (x - 1) y (by omega) (by omega),
        Kv_Nb n (by omega) (x + 1) y (by omega) (by omega),
        Kv_Nb n (by omega) x (y - 1) (by omega) (by omega),
        Kv_Nb n (by omega) x (y + 1) (by omega) (by omega)]
      obtain ⟨i, hi⟩ := toNatEx (x + 2) (by omega)
      obtain ⟨j, hj⟩ := toNatEx (y + 3) (by omega)
      have hx' : x = (i:ℤ) - 2 := by omega
      have hy' : y = (j:ℤ) - 3 := by omega
      subst hx' hy'
      exact cOK_use _ _ (CstepF (n % 2) (Nat.mod_lt _ (by norm_num)) i (by omega) j (by omega)) t ht
    · rw [Co_out (1 - n % 2) x y (by omega)] at ht
      cases ht

theorem Inv_all (n : ℕ) (hn : 11 ≤ n) : Inv n := by
  induction n, hn using Nat.le_induction with
  | base => exact Inv11
  | succ n hn ih => exact Inv_succ n hn ih

/-! ### Digit sums in Horner form, base 2 -/

def Hs (f : ℕ → ℤ) (m : ℕ) : ℤ := ∑ i ∈ Finset.range m, f i * 2 ^ (m - 1 - i)

theorem Hs_zero (f : ℕ → ℤ) : Hs f 0 = 0 := by
  unfold Hs
  simp

theorem Hs_succ (f : ℕ → ℤ) (m : ℕ) : Hs f (m + 1) = 2 * Hs f m + f m := by
  unfold Hs
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have h1 : m + 1 - 1 - m = 0 := by omega
  rw [h1, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have h2 : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
  rw [h2, pow_succ]
  ring

theorem Hs_congr (f g : ℕ → ℤ) (m : ℕ) (h : ∀ i, i < m → f i = g i) : Hs f m = Hs g m := by
  unfold Hs
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem Hs_add (f : ℕ → ℤ) (m : ℕ) :
    ∀ j, Hs f (m + j) = 2 ^ j * Hs f m + Hs (fun t => f (m + t)) j := by
  intro j
  induction j with
  | zero => simp [Hs_zero]
  | succ j ih =>
    rw [← Nat.add_assoc, Hs_succ f (m + j), ih, Hs_succ (fun t => f (m + t)) j, pow_succ]
    ring

/-! ### The x-axis -/

def fL (n i : ℕ) : ℕ := (state 694 n ((i:ℤ) - (n:ℤ)) 0).toNat

def tb (n i : ℕ) : ℕ :=
  ((if i + 3 ≤ n then Lv (n % 8) (i:ℤ) 0 else Co (n % 2) ((i:ℤ) - (n:ℤ)) 0).getD false).toNat

theorem ag_toNat (o : Option Bool) (v : Bool) (h : Ag o v) (hs : o.isSome = true) :
    v.toNat = (o.getD false).toNat := by
  cases o with
  | none => simp at hs
  | some b =>
    have hb := h b rfl
    subst hb
    rfl

theorem B0_check : ∀ p : ℕ, p < 2 → ∀ r : ℕ, r < 8 → (Bo p (r:ℤ) 0).isSome = true := by
  decide +kernel

theorem C0_check : ∀ p : ℕ, p < 2 → ∀ i : ℕ, i < 3 → (Co p ((i:ℤ) - 2) 0).isSome = true := by
  decide +kernel

theorem Lv0_some (k : ℕ) (i : ℤ) : (Lv k i 0).isSome = true := by
  by_cases h : i ≤ 6
  · simp [Lv_lo k i 0 h]
  · obtain ⟨r, hr⟩ := toNatEx (((k:ℤ) - i) % 8) (by omega)
    rw [Lv_B k i 0 (r:ℤ) (by omega) (by omega)]
    exact B0_check (k % 2) (Nat.mod_lt _ (by norm_num)) r (by omega)

theorem Co0_some (p : ℕ) (hp : p < 2) (x : ℤ) (h1 : -2 ≤ x) (h2 : x ≤ 0) :
    (Co p x 0).isSome = true := by
  obtain ⟨i, hi⟩ := toNatEx (x + 2) (by omega)
  have hx : x = (i:ℤ) - 2 := by omega
  subst hx
  exact C0_check p hp i (by omega)

theorem fL_tb (n : ℕ) (hI : Inv n) (i : ℕ) (hi : i ≤ n) : fL n i = tb n i := by
  unfold fL tb
  by_cases h : i + 3 ≤ n
  · rw [if_pos h]
    have hA := hI.1 ((i:ℤ) - (n:ℤ)) 0 (by omega)
    rw [show (i:ℤ) - (n:ℤ) + (n:ℤ) = (i:ℤ) by ring] at hA
    exact ag_toNat _ _ hA (Lv0_some (n % 8) (i:ℤ))
  · rw [if_neg h]
    have hC := hI.2 ((i:ℤ) - (n:ℤ)) 0 (by omega) (by omega)
    exact ag_toNat _ _ hC (Co0_some (n % 2) (Nat.mod_lt _ (by norm_num)) ((i:ℤ) - (n:ℤ))
      (by omega) (by omega))

theorem a_eq (n : ℕ) : a n = Hs (fun i => ((fL n i : ℕ) : ℤ)) (n + 1) := by
  unfold OMA.S_oeis_a283646_c2.a OMA.S_oeis_a283646_c2.digits Hs fL
  apply Finset.sum_congr rfl
  intro i _
  rw [show n + 1 - 1 - i = n - i by omega]

theorem a_E (n : ℕ) (hn : n ≤ 11) :
    a n = Hs (fun i => ((Ed n ((i:ℤ) - (n:ℤ)) 0).toNat : ℤ)) (n + 1) := by
  rw [a_eq]
  apply Hs_congr
  intro i _
  unfold fL
  rw [Ed_all n hn]

theorem a_tb (n : ℕ) (hn : 11 ≤ n) : a n = Hs (fun i => ((tb n i : ℕ) : ℤ)) (n + 1) := by
  rw [a_eq]
  apply Hs_congr
  intro i hi
  show ((fL n i : ℕ) : ℤ) = ((tb n i : ℕ) : ℤ)
  rw [fL_tb n (Inv_all n hn) i (by omega)]

def tbk (k i : ℕ) : ℕ := ((Lv k (i:ℤ) 0).getD false).toNat

def Q (k : ℕ) : ℤ := Hs (fun i => ((tbk k i : ℕ) : ℤ)) 15

def P (k : ℕ) : ℤ := Hs (fun i => ((tbk k i : ℕ) : ℤ)) 7

def G (k : ℕ) : ℤ := Q k - P k

def Hc (n : ℕ) : ℤ := if n % 2 = 0 then 221 else 205

theorem Hc_eq (n m : ℕ) (h : n % 2 = m % 2) : Hc n = Hc m := by
  unfold Hc
  rw [h]

theorem tb_shift (n t : ℕ) (hn : 19 ≤ n) (ht : 15 + t ≤ n) : tb n (15 + t) = tb (n - 8) (7 + t) := by
  unfold tb
  have hk : (n - 8) % 8 = n % 8 := by omega
  have hp : (n - 8) % 2 = n % 2 := by omega
  rw [hk, hp]
  by_cases h : 15 + t + 3 ≤ n
  · rw [if_pos h, if_pos (show 7 + t + 3 ≤ n - 8 by omega)]
    rw [Lv_B (n % 8) ((15 + t : ℕ) : ℤ) 0 (((n % 8 : ℕ) : ℤ) - ((15 + t : ℕ) : ℤ)) (by omega) rfl,
      Lv_B (n % 8) ((7 + t : ℕ) : ℤ) 0 (((n % 8 : ℕ) : ℤ) - ((15 + t : ℕ) : ℤ)) (by omega)
        (by omega)]
  · rw [if_neg h, if_neg (show ¬ (7 + t + 3 ≤ n - 8) by omega)]
    rw [show ((15 + t : ℕ) : ℤ) - (n : ℤ) = ((7 + t : ℕ) : ℤ) - ((n - 8 : ℕ) : ℤ) by omega]

theorem tb_lo (n i : ℕ) (hn : 18 ≤ n) (hi : i < 15) : tb n i = tbk (n % 8) i := by
  unfold tb tbk
  rw [if_pos (show i + 3 ≤ n by omega)]

theorem tb_lo8 (n i : ℕ) (hn : 19 ≤ n) (hi : i < 7) : tb (n - 8) i = tbk (n % 8) i := by
  unfold tb tbk
  rw [if_pos (show i + 3 ≤ n - 8 by omega), show (n - 8) % 8 = n % 8 by omega]

theorem Dn (n : ℕ) (hn : 19 ≤ n) : a n - a (n - 8) = 2 ^ (n - 14) * G (n % 8) := by
  have hA : Hs (fun i => ((tb n i : ℕ) : ℤ)) (15 + (n - 14)) =
      2 ^ (n - 14) * Hs (fun i => ((tb n i : ℕ) : ℤ)) 15 +
        Hs (fun t => ((tb n (15 + t) : ℕ) : ℤ)) (n - 14) := Hs_add _ 15 (n - 14)
  have hB : Hs (fun i => ((tb (n - 8) i : ℕ) : ℤ)) (7 + (n - 14)) =
      2 ^ (n - 14) * Hs (fun i => ((tb (n - 8) i : ℕ) : ℤ)) 7 +
        Hs (fun t => ((tb (n - 8) (7 + t) : ℕ) : ℤ)) (n - 14) := Hs_add _ 7 (n - 14)
  have hC : Hs (fun t => ((tb n (15 + t) : ℕ) : ℤ)) (n - 14) =
      Hs (fun t => ((tb (n - 8) (7 + t) : ℕ) : ℤ)) (n - 14) := by
    apply Hs_congr
    intro t ht
    show ((tb n (15 + t) : ℕ) : ℤ) = ((tb (n - 8) (7 + t) : ℕ) : ℤ)
    rw [tb_shift n t hn (by omega)]
  have hQ : Hs (fun i => ((tb n i : ℕ) : ℤ)) 15 = Q (n % 8) := by
    unfold Q
    apply Hs_congr
    intro i hi
    show ((tb n i : ℕ) : ℤ) = ((tbk (n % 8) i : ℕ) : ℤ)
    rw [tb_lo n i (by omega) hi]
  have hP : Hs (fun i => ((tb (n - 8) i : ℕ) : ℤ)) 7 = P (n % 8) := by
    unfold P
    apply Hs_congr
    intro i hi
    show ((tb (n - 8) i : ℕ) : ℤ) = ((tbk (n % 8) i : ℕ) : ℤ)
    rw [tb_lo8 n i hn hi]
  rw [a_tb n (by omega), a_tb (n - 8) (by omega), show n + 1 = 15 + (n - 14) by omega,
    show n - 8 + 1 = 7 + (n - 14) by omega, hA, hB, hC, hQ, hP]
  unfold G
  ring

theorem cf11 : 255 * a 11 + Hc 11 = G (11 % 8) * 2 ^ (11 - 6) := by
  rw [a_tb 11 (by norm_num)]
  decide +kernel

theorem cf12 : 255 * a 12 + Hc 12 = G (12 % 8) * 2 ^ (12 - 6) := by
  rw [a_tb 12 (by norm_num)]
  decide +kernel

theorem cf13 : 255 * a 13 + Hc 13 = G (13 % 8) * 2 ^ (13 - 6) := by
  rw [a_tb 13 (by norm_num)]
  decide +kernel

theorem cf14 : 255 * a 14 + Hc 14 = G (14 % 8) * 2 ^ (14 - 6) := by
  rw [a_tb 14 (by norm_num)]
  decide +kernel

theorem cf15 : 255 * a 15 + Hc 15 = G (15 % 8) * 2 ^ (15 - 6) := by
  rw [a_tb 15 (by norm_num)]
  decide +kernel

theorem cf16 : 255 * a 16 + Hc 16 = G (16 % 8) * 2 ^ (16 - 6) := by
  rw [a_tb 16 (by norm_num)]
  decide +kernel

theorem cf17 : 255 * a 17 + Hc 17 = G (17 % 8) * 2 ^ (17 - 6) := by
  rw [a_tb 17 (by norm_num)]
  decide +kernel

theorem cf18 : 255 * a 18 + Hc 18 = G (18 % 8) * 2 ^ (18 - 6) := by
  rw [a_tb 18 (by norm_num)]
  decide +kernel


theorem closed : ∀ n : ℕ, 11 ≤ n → 255 * a n + Hc n = G (n % 8) * 2 ^ (n - 6) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n ≤ 18
    · interval_cases n
      · exact cf11
      · exact cf12
      · exact cf13
      · exact cf14
      · exact cf15
      · exact cf16
      · exact cf17
      · exact cf18
    · have h8 := ih (n - 8) (by omega) (by omega)
      have hD := Dn n (by omega)
      rw [show (n - 8) % 8 = n % 8 by omega, Hc_eq (n - 8) n (by omega),
        show n - 8 - 6 = n - 14 by omega] at h8
      rw [show n - 6 = (n - 14) + 8 by omega, pow_add]
      generalize (2:ℤ) ^ (n - 14) = T at h8 hD ⊢
      linear_combination 255 * hD + h8

theorem rec_big (n : ℕ) (hn : 21 ≤ n) :
    a n = a (n - 2) + 256 * a (n - 8) - 256 * a (n - 10) := by
  have h0 := closed n (by omega)
  have h2 := closed (n - 2) (by omega)
  have h8 := closed (n - 8) (by omega)
  have h10 := closed (n - 10) (by omega)
  rw [show (n - 8) % 8 = n % 8 by omega, Hc_eq (n - 8) n (by omega)] at h8
  rw [show (n - 10) % 8 = (n - 2) % 8 by omega, Hc_eq (n - 10) n (by omega)] at h10
  rw [Hc_eq (n - 2) n (by omega)] at h2
  rw [show n - 6 = (n - 16) + 10 by omega, pow_add] at h0
  rw [show n - 2 - 6 = (n - 16) + 8 by omega, pow_add] at h2
  rw [show n - 8 - 6 = (n - 16) + 2 by omega, pow_add] at h8
  rw [show n - 10 - 6 = n - 16 by omega] at h10
  generalize (2:ℤ) ^ (n - 16) = T at h0 h2 h8 h10
  generalize G (n % 8) = G0 at h0 h8
  generalize G ((n - 2) % 8) = G2 at h2 h10
  generalize Hc n = H at h0 h2 h8 h10
  have key : (255:ℤ) * (a n - (a (n - 2) + 256 * a (n - 8) - 256 * a (n - 10))) = 0 := by
    linear_combination h0 - h2 - 256 * h8 + 256 * h10
  omega

/-! ### Small values -/

theorem va0 : a 0 = 1 := by
  rw [a_E 0 (by norm_num)]
  decide +kernel

theorem va1 : a 1 = 3 := by
  rw [a_E 1 (by norm_num)]
  decide +kernel

theorem va2 : a 2 = 5 := by
  rw [a_E 2 (by norm_num)]
  decide +kernel

theorem va3 : a 3 = 13 := by
  rw [a_E 3 (by norm_num)]
  decide +kernel

theorem va4 : a 4 = 21 := by
  rw [a_E 4 (by norm_num)]
  decide +kernel

theorem va5 : a 5 = 53 := by
  rw [a_E 5 (by norm_num)]
  decide +kernel

theorem va6 : a 6 = 93 := by
  rw [a_E 6 (by norm_num)]
  decide +kernel

theorem va7 : a 7 = 205 := by
  rw [a_E 7 (by norm_num)]
  decide +kernel

theorem va8 : a 8 = 349 := by
  rw [a_E 8 (by norm_num)]
  decide +kernel

theorem va9 : a 9 = 845 := by
  rw [a_E 9 (by norm_num)]
  decide +kernel

theorem va10 : a 10 = 1501 := by
  rw [a_E 10 (by norm_num)]
  decide +kernel

theorem va11 : a 11 = 3277 := by
  rw [a_E 11 (by norm_num)]
  decide +kernel

theorem va12 : a 12 = 5597 := by
  rw [a_tb 12 (by norm_num)]
  decide +kernel

theorem va13 : a 13 = 13517 := by
  rw [a_tb 13 (by norm_num)]
  decide +kernel

theorem va14 : a 14 = 24029 := by
  rw [a_tb 14 (by norm_num)]
  decide +kernel

theorem va15 : a 15 = 52685 := by
  rw [a_tb 15 (by norm_num)]
  decide +kernel

theorem va16 : a 16 = 89565 := by
  rw [a_tb 16 (by norm_num)]
  decide +kernel

theorem va17 : a 17 = 216525 := by
  rw [a_tb 17 (by norm_num)]
  decide +kernel

theorem va18 : a 18 = 384477 := by
  rw [a_tb 18 (by norm_num)]
  decide +kernel

theorem va19 : a 19 = 839117 := by
  rw [a_tb 19 (by norm_num)]
  decide +kernel

theorem va20 : a 20 = 1433053 := by
  rw [a_tb 20 (by norm_num)]
  decide +kernel


theorem rec_all : ∀ n : ℕ, 15 < n → a n = a (n - 2) + 256 * a (n - 8) - 256 * a (n - 10) := by
  intro n hn
  by_cases h : 21 ≤ n
  · exact rec_big n h
  · interval_cases n <;> norm_num [va6, va7, va8, va9, va10, va11, va12, va13, va14, va15, va16, va17, va18, va19, va20]

theorem gf_main : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) *
      (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4)) = 1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 +
      40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 +
      256 * X ^ 15 := by
  have hL : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) *
      (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4)) =
      PowerSeries.mk a * X ^ 0 - PowerSeries.mk a * X ^ 2 -
        PowerSeries.C (R := ℤ) 256 * (PowerSeries.mk a * X ^ 8) +
        PowerSeries.C (R := ℤ) 256 * (PowerSeries.mk a * X ^ 10) := by
    simp only [map_ofNat]
    ring
  have hR : (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 +
      152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : PowerSeries ℤ) =
      PowerSeries.C (R := ℤ) 1 * X ^ 0 + PowerSeries.C (R := ℤ) 3 * X ^ 1 +
      PowerSeries.C (R := ℤ) 4 * X ^ 2 + PowerSeries.C (R := ℤ) 10 * X ^ 3 +
      PowerSeries.C (R := ℤ) 16 * X ^ 4 + PowerSeries.C (R := ℤ) 40 * X ^ 5 +
      PowerSeries.C (R := ℤ) 72 * X ^ 6 + PowerSeries.C (R := ℤ) 152 * X ^ 7 -
      PowerSeries.C (R := ℤ) 128 * X ^ 9 + PowerSeries.C (R := ℤ) 128 * X ^ 10 -
      PowerSeries.C (R := ℤ) 128 * X ^ 11 + PowerSeries.C (R := ℤ) 256 * X ^ 15 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul_X_pow]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 16 with h | h
  · interval_cases n <;> norm_num [va0, va1, va2, va3, va4, va5, va6, va7, va8, va9, va10, va11, va12, va13, va14, va15]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
    have hr := rec_all (m + 16) (by omega)
    have c0 : m + 16 ≠ 0 := by omega
    have c1 : m + 16 ≠ 1 := by omega
    have c2 : m + 16 ≠ 2 := by omega
    have c3 : m + 16 ≠ 3 := by omega
    have c4 : m + 16 ≠ 4 := by omega
    have c5 : m + 16 ≠ 5 := by omega
    have c6 : m + 16 ≠ 6 := by omega
    have c7 : m + 16 ≠ 7 := by omega
    have c9 : m + 16 ≠ 9 := by omega
    have c10 : m + 16 ≠ 10 := by omega
    have c11 : m + 16 ≠ 11 := by omega
    have c15 : m + 16 ≠ 15 := by omega
    have d0 : 0 ≤ m + 16 := by omega
    have d2 : 2 ≤ m + 16 := by omega
    have d8 : 8 ≤ m + 16 := by omega
    have d10 : 10 ≤ m + 16 := by omega
    simp only [c0, c1, c2, c3, c4, c5, c6, c7, c9, c10, c11, c15, d0, d2, d8, d10, ↓reduceIte,
      Nat.sub_zero, add_zero, sub_zero]
    linarith [hr]

end HB66R694

theorem OMA.solution : type_of% @OMA.S_oeis_a283646_c2.main :=
  ⟨HB66R694.gf_main, HB66R694.rec_all⟩
