import OMAStatements.S_oeis_a284482_c2
import Mathlib

namespace OMA.OEISA284482C2

open OMA.S_oeis_a284482_c2

open OMA.S_oeis_a284482_c2

open PowerSeries

def tb (c l r d u : Bool) : Bool :=
  Nat.testBit 950 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

theorem state_succ (n : ℕ) (x y : ℤ) : state 950 (n + 1) x y =
    tb (state 950 n x y) (state 950 n (x - 1) y) (state 950 n (x + 1) y) (state 950 n x (y - 1))
      (state 950 n x (y + 1)) := rfl

theorem tb_swap : ∀ c l r d u : Bool, tb c l r u d = tb c l r d u := by decide

theorem tb_swap' : ∀ c l r d u : Bool, tb c r l d u = tb c l r d u := by decide

theorem sym_y : ∀ (n : ℕ) (x y : ℤ), state 950 n x (-y) = state 950 n x y := by
  intro n
  induction n with
  | zero =>
    intro x y
    show decide (x = 0 ∧ -y = 0) = decide (x = 0 ∧ y = 0)
    exact decide_eq_decide.mpr (by omega)
  | succ n ih =>
    intro x y
    rw [state_succ, state_succ, ih x y, ih (x - 1) y, ih (x + 1) y,
      show -y - 1 = -(y + 1) by ring, show -y + 1 = -(y - 1) by ring, ih x (y + 1), ih x (y - 1)]
    exact tb_swap _ _ _ _ _

theorem sym_x : ∀ (n : ℕ) (x y : ℤ), state 950 n (-x) y = state 950 n x y := by
  intro n
  induction n with
  | zero =>
    intro x y
    show decide (-x = 0 ∧ y = 0) = decide (x = 0 ∧ y = 0)
    exact decide_eq_decide.mpr (by omega)
  | succ n ih =>
    intro x y
    rw [state_succ, state_succ, ih x y, ih x (y - 1), ih x (y + 1),
      show -x - 1 = -(x + 1) by ring, show -x + 1 = -(x - 1) by ring, ih (x + 1) y, ih (x - 1) y]
    exact tb_swap' _ _ _ _ _

theorem toT {p : Prop} [Decidable p] {b : Bool} (h : b = decide p) (hp : p) : b = true := by
  rw [h]
  exact decide_eq_true hp

theorem toF {p : Prop} [Decidable p] {b : Bool} (h : b = decide p) (hp : ¬ p) : b = false := by
  rw [h]
  exact decide_eq_false hp

theorem goT {p : Prop} [Decidable p] {b : Bool} (hp : p) (h : b = true) : b = decide p := by
  rw [h]
  exact (decide_eq_true hp).symm

theorem goF {p : Prop} [Decidable p] {b : Bool} (hp : ¬ p) (h : b = false) : b = decide p := by
  rw [h]
  exact (decide_eq_false hp).symm

def S (n j x : ℕ) : Bool := state 950 n (x : ℤ) (j : ℤ)

theorem S_step (n j x xl xr jd ju : ℕ) (hl : xl + 1 = x ∨ (x = 0 ∧ xl = 1)) (hr : xr = x + 1)
    (hd : jd + 1 = j ∨ (j = 0 ∧ jd = 1)) (hu : ju = j + 1) :
    S (n + 1) j x = tb (S n j x) (S n j xl) (S n j xr) (S n jd x) (S n ju x) := by
  have e1 : state 950 n ((x : ℤ) - 1) (j : ℤ) = S n j xl := by
    rcases hl with h | ⟨h1, h2⟩
    · rw [show (x : ℤ) - 1 = (xl : ℤ) by omega]
      rfl
    · rw [show (x : ℤ) - 1 = -((xl : ℕ) : ℤ) by omega, sym_x]
      rfl
  have e2 : state 950 n ((x : ℤ) + 1) (j : ℤ) = S n j xr := by
    rw [show (x : ℤ) + 1 = (xr : ℤ) by omega]
    rfl
  have e3 : state 950 n (x : ℤ) ((j : ℤ) - 1) = S n jd x := by
    rcases hd with h | ⟨h1, h2⟩
    · rw [show (j : ℤ) - 1 = (jd : ℤ) by omega]
      rfl
    · rw [show (j : ℤ) - 1 = -((jd : ℕ) : ℤ) by omega, sym_y]
      rfl
  have e4 : state 950 n (x : ℤ) ((j : ℤ) + 1) = S n ju x := by
    rw [show (j : ℤ) + 1 = (ju : ℤ) by omega]
    rfl
  show state 950 (n + 1) (x : ℤ) (j : ℤ) = _
  rw [state_succ, e1, e2, e3, e4]
  rfl

theorem ext_all : ∀ (n x j : ℕ), n + 1 ≤ x + j → S n j x = false := by
  intro n
  induction n with
  | zero =>
    intro x j h
    show decide ((x : ℤ) = 0 ∧ (j : ℤ) = 0) = false
    exact decide_eq_false (by omega)
  | succ n ih =>
    intro x j h
    obtain ⟨xl, hl⟩ : ∃ xl : ℕ, xl + 1 = x ∨ (x = 0 ∧ xl = 1) := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · exact ⟨1, Or.inr ⟨h0, rfl⟩⟩
      · exact ⟨x - 1, Or.inl (by omega)⟩
    obtain ⟨jd, hd⟩ : ∃ jd : ℕ, jd + 1 = j ∨ (j = 0 ∧ jd = 1) := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · exact ⟨1, Or.inr ⟨h0, rfl⟩⟩
      · exact ⟨j - 1, Or.inl (by omega)⟩
    rw [S_step n j x xl (x + 1) jd (j + 1) hl rfl hd rfl, ih x j (by omega), ih xl j (by omega),
      ih (x + 1) j (by omega), ih x jd (by omega), ih x (j + 1) (by omega)]
    rfl

theorem toNat_decide_mul (p : Prop) [Decidable p] (c : ℤ) :
    ((decide p).toNat : ℤ) * c = if p then c else 0 := by
  by_cases h : p <;> simp [h]

def tabS (rows : List ℕ) (s x y : ℕ) : Bool :=
  decide (x + y ≤ s) && Nat.testBit (rows.getD y 0) x

def tabZ (rows : List ℕ) (s : ℕ) (X Y : ℤ) : Bool := tabS rows s X.natAbs Y.natAbs

def stepf (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  tb (f x y) (f (x - 1) y) (f (x + 1) y) (f x (y - 1)) (f x (y + 1))

theorem state_abs (n : ℕ) (X Y : ℤ) : state 950 n X Y = S n Y.natAbs X.natAbs := by
  have hx : ∀ Y' : ℤ, state 950 n X Y' = state 950 n (X.natAbs : ℤ) Y' := by
    intro Y'
    rcases Int.natAbs_eq X with h | h
    · rw [← h]
    · have := sym_x n (X.natAbs : ℤ) Y'
      rw [← h] at this
      exact this
  have hy : ∀ X' : ℤ, state 950 n X' Y = state 950 n X' (Y.natAbs : ℤ) := by
    intro X'
    rcases Int.natAbs_eq Y with h | h
    · rw [← h]
    · have := sym_y n X' (Y.natAbs : ℤ)
      rw [← h] at this
      exact this
  rw [hx, hy]
  rfl

theorem fin0 : ∀ x : ℕ, x < 2 → ∀ y : ℕ, y < 2 → S 0 y x = tabS [1] 0 x y := by
  decide +kernel

theorem tabN0 (x y : ℕ) : S 0 y x = tabS [1] 0 x y := by
  by_cases h : x + y ≤ 0
  · exact fin0 x (by omega) y (by omega)
  · rw [ext_all 0 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF0 : state 950 0 = tabZ [1] 0 := by
  funext X Y
  rw [state_abs]
  exact tabN0 X.natAbs Y.natAbs

theorem fin1 : ∀ x : ℕ, x < 3 → ∀ y : ℕ, y < 3 →
    stepf (tabZ [1] 0) (x : ℤ) (y : ℤ) =
      tabS [3, 1] 1 x y := by
  decide +kernel

theorem tabN1 (x y : ℕ) : S 1 y x = tabS [3, 1] 1 x y := by
  by_cases h : x + y ≤ 1
  · have e : S 1 y x = stepf (state 950 0) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF0]
    exact fin1 x (by omega) y (by omega)
  · rw [ext_all 1 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF1 : state 950 1 = tabZ [3, 1] 1 := by
  funext X Y
  rw [state_abs]
  exact tabN1 X.natAbs Y.natAbs

theorem fin2 : ∀ x : ℕ, x < 4 → ∀ y : ℕ, y < 4 →
    stepf (tabZ [3, 1] 1) (x : ℤ) (y : ℤ) =
      tabS [5, 2, 1] 2 x y := by
  decide +kernel

theorem tabN2 (x y : ℕ) : S 2 y x = tabS [5, 2, 1] 2 x y := by
  by_cases h : x + y ≤ 2
  · have e : S 2 y x = stepf (state 950 1) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF1]
    exact fin2 x (by omega) y (by omega)
  · rw [ext_all 2 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF2 : state 950 2 = tabZ [5, 2, 1] 2 := by
  funext X Y
  rw [state_abs]
  exact tabN2 X.natAbs Y.natAbs

theorem fin3 : ∀ x : ℕ, x < 5 → ∀ y : ℕ, y < 5 →
    stepf (tabZ [5, 2, 1] 2) (x : ℤ) (y : ℤ) =
      tabS [15, 7, 3, 1] 3 x y := by
  decide +kernel

theorem tabN3 (x y : ℕ) : S 3 y x = tabS [15, 7, 3, 1] 3 x y := by
  by_cases h : x + y ≤ 3
  · have e : S 3 y x = stepf (state 950 2) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF2]
    exact fin3 x (by omega) y (by omega)
  · rw [ext_all 3 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF3 : state 950 3 = tabZ [15, 7, 3, 1] 3 := by
  funext X Y
  rw [state_abs]
  exact tabN3 X.natAbs Y.natAbs

theorem fin4 : ∀ x : ℕ, x < 6 → ∀ y : ℕ, y < 6 →
    stepf (tabZ [15, 7, 3, 1] 3) (x : ℤ) (y : ℤ) =
      tabS [23, 15, 7, 2, 1] 4 x y := by
  decide +kernel

theorem tabN4 (x y : ℕ) : S 4 y x = tabS [23, 15, 7, 2, 1] 4 x y := by
  by_cases h : x + y ≤ 4
  · have e : S 4 y x = stepf (state 950 3) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF3]
    exact fin4 x (by omega) y (by omega)
  · rw [ext_all 4 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF4 : state 950 4 = tabZ [23, 15, 7, 2, 1] 4 := by
  funext X Y
  rw [state_abs]
  exact tabN4 X.natAbs Y.natAbs

theorem fin5 : ∀ x : ℕ, x < 7 → ∀ y : ℕ, y < 7 →
    stepf (tabZ [23, 15, 7, 2, 1] 4) (x : ℤ) (y : ℤ) =
      tabS [63, 23, 15, 5, 3, 1] 5 x y := by
  decide +kernel

theorem tabN5 (x y : ℕ) : S 5 y x = tabS [63, 23, 15, 5, 3, 1] 5 x y := by
  by_cases h : x + y ≤ 5
  · have e : S 5 y x = stepf (state 950 4) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF4]
    exact fin5 x (by omega) y (by omega)
  · rw [ext_all 5 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF5 : state 950 5 = tabZ [63, 23, 15, 5, 3, 1] 5 := by
  funext X Y
  rw [state_abs]
  exact tabN5 X.natAbs Y.natAbs

theorem fin6 : ∀ x : ℕ, x < 8 → ∀ y : ℕ, y < 8 →
    stepf (tabZ [63, 23, 15, 5, 3, 1] 5) (x : ℤ) (y : ℤ) =
      tabS [95, 47, 23, 11, 5, 2, 1] 6 x y := by
  decide +kernel

theorem tabN6 (x y : ℕ) : S 6 y x = tabS [95, 47, 23, 11, 5, 2, 1] 6 x y := by
  by_cases h : x + y ≤ 6
  · have e : S 6 y x = stepf (state 950 5) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF5]
    exact fin6 x (by omega) y (by omega)
  · rw [ext_all 6 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF6 : state 950 6 = tabZ [95, 47, 23, 11, 5, 2, 1] 6 := by
  funext X Y
  rw [state_abs]
  exact tabN6 X.natAbs Y.natAbs

theorem fin7 : ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 →
    stepf (tabZ [95, 47, 23, 11, 5, 2, 1] 6) (x : ℤ) (y : ℤ) =
      tabS [239, 127, 63, 31, 14, 7, 3, 1] 7 x y := by
  decide +kernel

theorem tabN7 (x y : ℕ) : S 7 y x = tabS [239, 127, 63, 31, 14, 7, 3, 1] 7 x y := by
  by_cases h : x + y ≤ 7
  · have e : S 7 y x = stepf (state 950 6) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF6]
    exact fin7 x (by omega) y (by omega)
  · rw [ext_all 7 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF7 : state 950 7 = tabZ [239, 127, 63, 31, 14, 7, 3, 1] 7 := by
  funext X Y
  rw [state_abs]
  exact tabN7 X.natAbs Y.natAbs

theorem fin8 : ∀ x : ℕ, x < 10 → ∀ y : ℕ, y < 10 →
    stepf (tabZ [239, 127, 63, 31, 14, 7, 3, 1] 7) (x : ℤ) (y : ℤ) =
      tabS [383, 255, 127, 63, 31, 15, 7, 2, 1] 8 x y := by
  decide +kernel

theorem tabN8 (x y : ℕ) : S 8 y x = tabS [383, 255, 127, 63, 31, 15, 7, 2, 1] 8 x y := by
  by_cases h : x + y ≤ 8
  · have e : S 8 y x = stepf (state 950 7) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF7]
    exact fin8 x (by omega) y (by omega)
  · rw [ext_all 8 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF8 : state 950 8 = tabZ [383, 255, 127, 63, 31, 15, 7, 2, 1] 8 := by
  funext X Y
  rw [state_abs]
  exact tabN8 X.natAbs Y.natAbs

theorem fin9 : ∀ x : ℕ, x < 11 → ∀ y : ℕ, y < 11 →
    stepf (tabZ [383, 255, 127, 63, 31, 15, 7, 2, 1] 8) (x : ℤ) (y : ℤ) =
      tabS [1023, 383, 255, 127, 63, 31, 15, 5, 3, 1] 9 x y := by
  decide +kernel

theorem tabN9 (x y : ℕ) : S 9 y x = tabS [1023, 383, 255, 127, 63, 31, 15, 5, 3, 1] 9 x y := by
  by_cases h : x + y ≤ 9
  · have e : S 9 y x = stepf (state 950 8) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF8]
    exact fin9 x (by omega) y (by omega)
  · rw [ext_all 9 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF9 : state 950 9 = tabZ [1023, 383, 255, 127, 63, 31, 15, 5, 3, 1] 9 := by
  funext X Y
  rw [state_abs]
  exact tabN9 X.natAbs Y.natAbs

theorem fin10 : ∀ x : ℕ, x < 12 → ∀ y : ℕ, y < 12 →
    stepf (tabZ [1023, 383, 255, 127, 63, 31, 15, 5, 3, 1] 9) (x : ℤ) (y : ℤ) =
      tabS [1535, 767, 383, 255, 127, 63, 31, 11, 5, 2, 1] 10 x y := by
  decide +kernel

theorem tabN10 (x y : ℕ) : S 10 y x = tabS [1535, 767, 383, 255, 127, 63, 31, 11, 5, 2, 1] 10 x y := by
  by_cases h : x + y ≤ 10
  · have e : S 10 y x = stepf (state 950 9) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF9]
    exact fin10 x (by omega) y (by omega)
  · rw [ext_all 10 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF10 : state 950 10 = tabZ [1535, 767, 383, 255, 127, 63, 31, 11, 5, 2, 1] 10 := by
  funext X Y
  rw [state_abs]
  exact tabN10 X.natAbs Y.natAbs

theorem tf0 : tb true true true true true = true := by decide

theorem tf1 : tb true true false true true = true := by decide

theorem tf2 : tb false true true true true = true := by decide

theorem tf3 : tb true false false false false = true := by decide

theorem tf4 : tb false true false false false = true := by decide

theorem tf5 : ∀ b1 : Bool, tb true true true true b1 = true := by decide

theorem tf6 : tb true true false false false = false := by decide

theorem tf7 : tb false true false true false = true := by decide

theorem tf8 : tb true true false true false = true := by decide

theorem tf9 : tb true true true false false = true := by decide

theorem tf10 : tb true false false true false = false := by decide

theorem tf11 : tb true false true true true = true := by decide

theorem tf12 : tb true true true false true = true := by decide

theorem step0 (n : ℕ) (hn : n % 4 = 0) (h0 : 6 ≤ n)
    (H0 : ∀ x : ℕ, S n 0 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 2 = n ∨ x = n))
    (H1 : ∀ x : ℕ, S n 1 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n))
    (H2 : ∀ x : ℕ, (x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x + 3 = n ∨ x + 2 = n))
    :
    (∀ x : ℕ, S (n + 1) 0 x = decide (x + 4 ≤ (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1))) ∧
    (∀ x : ℕ, S (n + 1) 1 x = decide (x + 4 ≤ (n + 1) ∨ x + 3 = (n + 1) ∨ x + 1 = (n + 1))) ∧
    (∀ x : ℕ, (x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x) →
        S (n + 1) 2 x = decide (x + 3 = (n + 1) ∨ x + 2 = (n + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 0) (by omega)
      have k1 := toT (H0 1) (by omega)
      have k2 := toT (H1 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toF (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf1
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf2
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toF (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf3
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 0 (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf4
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 0 (by omega)
  · intro x
    rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 0) (by omega)
      have k1 := toT (H1 1) (by omega)
      have k2 := toT (H0 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf5 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf5 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf5 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := toT (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := toT (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf0
    · refine goF (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toF (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf6
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 1 (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf7
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
  · intro x hT
    rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | h | h | h | h | h | h | h | h
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · refine goT (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 x (by omega)) (by omega)
      have k1 := toT (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toT (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf8
    · refine goT (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 2 (by omega)
      have k1 := toT (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toT (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf7
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)

theorem step1 (n : ℕ) (hn : n % 4 = 1) (h0 : 6 ≤ n)
    (H0 : ∀ x : ℕ, S n 0 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n))
    (H1 : ∀ x : ℕ, S n 1 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 1 = n))
    (H2 : ∀ x : ℕ, (x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x + 3 = n ∨ x + 2 = n))
    :
    (∀ x : ℕ, S (n + 1) 0 x = decide (x + 4 ≤ (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x = (n + 1))) ∧
    (∀ x : ℕ, S (n + 1) 1 x = decide (x + 4 ≤ (n + 1) ∨ x + 3 = (n + 1) ∨ x + 1 = (n + 1))) ∧
    (∀ x : ℕ, (x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x) →
        S (n + 1) 2 x = decide (x + 2 = (n + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 0) (by omega)
      have k1 := toT (H0 1) (by omega)
      have k2 := toT (H1 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toF (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf9
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf0
    · refine goF (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf6
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 0 (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf4
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 0 (by omega)
  · intro x
    rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 0) (by omega)
      have k1 := toT (H1 1) (by omega)
      have k2 := toT (H0 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf5 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf5 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf5 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toF (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := toT (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf1
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := toT (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf2
    · refine goF (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toF (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf10
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 1 (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf7
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
  · intro x hT
    rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | h | h | h | h | h | h | h | h
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · refine goF (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 x (by omega)) (by omega)
      have k1 := toT (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toF (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf6
    · refine goT (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 2 (by omega)
      have k1 := toT (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toT (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf7
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)

theorem step2 (n : ℕ) (hn : n % 4 = 2) (h0 : 6 ≤ n)
    (H0 : ∀ x : ℕ, S n 0 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 2 = n ∨ x = n))
    (H1 : ∀ x : ℕ, S n 1 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 1 = n))
    (H2 : ∀ x : ℕ, (x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x + 2 = n))
    :
    (∀ x : ℕ, S (n + 1) 0 x = decide (x + 4 ≤ (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1))) ∧
    (∀ x : ℕ, S (n + 1) 1 x = decide (x + 4 ≤ (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1))) ∧
    (∀ x : ℕ, (x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x) →
        S (n + 1) 2 x = decide (x + 3 = (n + 1) ∨ x + 2 = (n + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 0) (by omega)
      have k1 := toT (H0 1) (by omega)
      have k2 := toT (H1 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf0
    · refine goF (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toF (H0 (x + 1)) (by omega)
      have k3 := toF (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf6
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf2
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toF (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf3
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 0 (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf4
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 0 (by omega)
  · intro x
    rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 0) (by omega)
      have k1 := toT (H1 1) (by omega)
      have k2 := toT (H0 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf5 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf5 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf5 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toF (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := toF (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf8
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := toT (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf2
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toF (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toF (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf3
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 1 (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf7
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
  · intro x hT
    rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | h | h | h | h | h | h | h | h
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · refine goT (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 x (by omega)) (by omega)
      have k1 := toF (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toF (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf3
    · refine goT (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 2 (by omega)
      have k1 := toT (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toT (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf7
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)

theorem step3 (n : ℕ) (hn : n % 4 = 3) (h0 : 6 ≤ n)
    (H0 : ∀ x : ℕ, S n 0 x = decide (x + 4 ≤ n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n))
    (H1 : ∀ x : ℕ, S n 1 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n))
    (H2 : ∀ x : ℕ, (x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x + 3 = n ∨ x + 2 = n))
    :
    (∀ x : ℕ, S (n + 1) 0 x = decide (x + 4 ≤ (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x = (n + 1))) ∧
    (∀ x : ℕ, S (n + 1) 1 x = decide (x + 4 ≤ (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1))) ∧
    (∀ x : ℕ, (x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x) →
        S (n + 1) 2 x = decide (x + 3 = (n + 1) ∨ x + 2 = (n + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 0) (by omega)
      have k1 := toT (H0 1) (by omega)
      have k2 := toT (H1 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toF (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf1
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf2
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toF (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf11
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf0
    · refine goF (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf6
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 0 (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf4
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 0 (by omega)
  · intro x
    rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 0) (by omega)
      have k1 := toT (H1 1) (by omega)
      have k2 := toT (H0 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf5 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf5 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf5 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toF (H0 x) (by omega)
      have k4 := toT (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf12
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := toT (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf8
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 1 (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf7
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
  · intro x hT
    rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | h | h | h | h | h | h | h | h
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · refine goT (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 x (by omega)) (by omega)
      have k1 := toT (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toT (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf8
    · refine goT (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 2 (by omega)
      have k1 := toT (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toT (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf7
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)

theorem fb0 : ∀ x : ℕ, x < 8 → 
    tabS [95, 47, 23, 11, 5, 2, 1] 6 x 0 =
      decide (x + 4 ≤ 6 ∨ x + 3 = 6 ∨ x + 2 = 6 ∨ x = 6) := by
  decide +kernel

theorem fb1 : ∀ x : ℕ, x < 8 → 
    tabS [95, 47, 23, 11, 5, 2, 1] 6 x 1 =
      decide (x + 4 ≤ 6 ∨ x + 3 = 6 ∨ x + 1 = 6) := by
  decide +kernel

theorem fb2 : ∀ x : ℕ, x < 8 → (x + 3 = 6 ∨ x + 2 = 6 ∨ x + 1 = 6 ∨ x = 6 ∨ 6 + 1 ≤ x) →
    
    tabS [95, 47, 23, 11, 5, 2, 1] 6 x 2 =
      decide (x + 2 = 6) := by
  decide +kernel

theorem base :
    (∀ x : ℕ, S 6 0 x = decide (x + 4 ≤ 6 ∨ x + 3 = 6 ∨ x + 2 = 6 ∨ x = 6)) ∧
    (∀ x : ℕ, S 6 1 x = decide (x + 4 ≤ 6 ∨ x + 3 = 6 ∨ x + 1 = 6)) ∧
    (∀ x : ℕ, (x + 3 = 6 ∨ x + 2 = 6 ∨ x + 1 = 6 ∨ x = 6 ∨ 6 + 1 ≤ x) →
        S 6 2 x = decide (x + 2 = 6)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [tabN6 x 0]
    by_cases hx : x < 8
    · exact fb0 x hx
    · refine goF (by omega) ?_
      unfold tabS
      rw [decide_eq_false (show ¬ (x + 0 ≤ 6) by omega)]
      rfl
  · intro x
    rw [tabN6 x 1]
    by_cases hx : x < 8
    · exact fb1 x hx
    · refine goF (by omega) ?_
      unfold tabS
      rw [decide_eq_false (show ¬ (x + 1 ≤ 6) by omega)]
      rfl
  · intro x hT
    rw [tabN6 x 2]
    by_cases hx : x < 8
    · exact fb2 x hx hT
    · refine goF (by omega) ?_
      unfold tabS
      rw [decide_eq_false (show ¬ (x + 2 ≤ 6) by omega)]
      rfl

theorem inv_all : ∀ n : ℕ, 6 ≤ n →
    (n % 4 = 0 →
      ((∀ x : ℕ, S n 0 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 2 = n ∨ x = n)) ∧
      (∀ x : ℕ, S n 1 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n)) ∧
      (∀ x : ℕ, (x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x + 3 = n ∨ x + 2 = n)))) ∧
    (n % 4 = 1 →
      ((∀ x : ℕ, S n 0 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n)) ∧
      (∀ x : ℕ, S n 1 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 1 = n)) ∧
      (∀ x : ℕ, (x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x + 3 = n ∨ x + 2 = n)))) ∧
    (n % 4 = 2 →
      ((∀ x : ℕ, S n 0 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 2 = n ∨ x = n)) ∧
      (∀ x : ℕ, S n 1 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 1 = n)) ∧
      (∀ x : ℕ, (x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x + 2 = n)))) ∧
    (n % 4 = 3 →
      ((∀ x : ℕ, S n 0 x = decide (x + 4 ≤ n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n)) ∧
      (∀ x : ℕ, S n 1 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n)) ∧
      (∀ x : ℕ, (x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x + 3 = n ∨ x + 2 = n)))) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      exact absurd h (by decide)
    · intro h
      exact absurd h (by decide)
    · intro _
      exact base
    · intro h
      exact absurd h (by decide)
  | succ n hn ih =>
    obtain ⟨i0, i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨H0, H1, H2⟩ := i3 (by omega)
      exact step3 n (by omega) hn H0 H1 H2
    · intro h
      obtain ⟨H0, H1, H2⟩ := i0 (by omega)
      exact step0 n (by omega) hn H0 H1 H2
    · intro h
      obtain ⟨H0, H1, H2⟩ := i1 (by omega)
      exact step1 n (by omega) hn H0 H1 H2
    · intro h
      obtain ⟨H0, H1, H2⟩ := i2 (by omega)
      exact step2 n (by omega) hn H0 H1 H2

theorem ax0 (n : ℕ) (hn : n % 4 = 0) (h0 : 6 ≤ n) (x : ℕ) :
    S n 0 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 2 = n ∨ x = n) :=
  (((inv_all n h0).1) hn).1 x

theorem ax1 (n : ℕ) (hn : n % 4 = 1) (h0 : 6 ≤ n) (x : ℕ) :
    S n 0 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n) :=
  (((inv_all n h0).2.1) hn).1 x

theorem ax2 (n : ℕ) (hn : n % 4 = 2) (h0 : 6 ≤ n) (x : ℕ) :
    S n 0 x = decide (x + 4 ≤ n ∨ x + 3 = n ∨ x + 2 = n ∨ x = n) :=
  (((inv_all n h0).2.2.1) hn).1 x

theorem ax3 (n : ℕ) (hn : n % 4 = 3) (h0 : 6 ≤ n) (x : ℕ) :
    S n 0 x = decide (x + 4 ≤ n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n) :=
  (((inv_all n h0).2.2.2) hn).1 x

def G : ℕ → ℤ
  | 0 => 0
  | M + 1 => G M + 2 ^ M

theorem G_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (2 : ℤ) ^ k = G N := by
  intro N
  induction N with
  | zero =>
    rw [Finset.sum_range_zero]
    rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rfl

theorem GC : ∀ M : ℕ, G M + 1 = 2 ^ M := by
  intro M
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [show G (M + 1) = G M + 2 ^ M from rfl, pow_succ]
    linarith

theorem a_sum (n : ℕ) (R : ℕ → Prop) [DecidablePred R]
    (h : ∀ k : ℕ, k < n + 1 → S n 0 (n - k) = decide (R k)) :
    a n = ∑ k ∈ Finset.range (n + 1), (if R k then (2 : ℤ) ^ k else 0) := by
  have hr := Finset.sum_range_reflect (fun k => if R k then (2 : ℤ) ^ k else 0) (n + 1)
  simp only [Nat.add_sub_cancel] at hr
  rw [← hr]
  unfold a digits
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by
    have := Finset.mem_range.mp hj
    omega
  have e := h (n - j) (by omega)
  rw [show n - (n - j) = j by omega] at e
  rw [show state 950 n (j : ℤ) 0 = S n 0 j from rfl, e, toNat_decide_mul]

theorem holes0 (N : ℕ) (R : ℕ → Prop) [DecidablePred R]
    (hpos : ∀ k : ℕ, k < N → R k) :
    ∑ k ∈ Finset.range N, (if R k then (2 : ℤ) ^ k else 0) = G N := by
  have key : ∀ k ∈ Finset.range N, (if R k then (2 : ℤ) ^ k else 0) =
      (2 : ℤ) ^ k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hr : R k := hpos k hk'
    rw [if_pos hr]
  rw [Finset.sum_congr rfl key, G_sum]

theorem holes1 (N : ℕ) (h1 : ℕ) (R : ℕ → Prop) [DecidablePred R]
    (hpos : ∀ k : ℕ, k < N → k ≠ h1 → R k) (nh1 : ¬ R h1) (bh1 : h1 < N) :
    ∑ k ∈ Finset.range N, (if R k then (2 : ℤ) ^ k else 0) = G N - 2 ^ h1 := by
  have key : ∀ k ∈ Finset.range N, (if R k then (2 : ℤ) ^ k else 0) =
      (2 : ℤ) ^ k - (if k = h1 then (2 : ℤ) ^ k else 0) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases c1 : k = h1
    · have hr : ¬ R k := by
        rw [c1]
        exact nh1
      rw [if_neg hr, if_pos c1]
      ring
    · have hr : R k := hpos k hk' c1
      rw [if_pos hr, if_neg c1]
      ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, G_sum,
    Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr bh1)]

theorem aval0 (v : ℕ) (hn : (v + 3) % 4 = 0) (h0 : 6 ≤ v + 3) :
    a (v + 3) = G (v + 4) - 2 ^ 1 := by
  rw [a_sum (v + 3) (fun k => (v + 3 - k) + 4 ≤ (v + 3) ∨ (v + 3 - k) + 3 = (v + 3) ∨ (v + 3 - k) + 2 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (fun k _ => ax0 (v + 3) hn h0 (v + 3 - k))]
  exact holes1 (v + 3 + 1) 1
    (fun k => (v + 3 - k) + 4 ≤ (v + 3) ∨ (v + 3 - k) + 3 = (v + 3) ∨ (v + 3 - k) + 2 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (by intro k hk c1; omega) (by omega) (by omega)

theorem aval1 (v : ℕ) (hn : (v + 3) % 4 = 1) (h0 : 6 ≤ v + 3) :
    a (v + 3) = G (v + 4) := by
  rw [a_sum (v + 3) (fun k => (v + 3 - k) + 4 ≤ (v + 3) ∨ (v + 3 - k) + 3 = (v + 3) ∨ (v + 3 - k) + 2 = (v + 3) ∨ (v + 3 - k) + 1 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (fun k _ => ax1 (v + 3) hn h0 (v + 3 - k))]
  exact holes0 (v + 3 + 1) 
    (fun k => (v + 3 - k) + 4 ≤ (v + 3) ∨ (v + 3 - k) + 3 = (v + 3) ∨ (v + 3 - k) + 2 = (v + 3) ∨ (v + 3 - k) + 1 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (by intro k hk; omega)

theorem aval2 (v : ℕ) (hn : (v + 3) % 4 = 2) (h0 : 6 ≤ v + 3) :
    a (v + 3) = G (v + 4) - 2 ^ 1 := by
  rw [a_sum (v + 3) (fun k => (v + 3 - k) + 4 ≤ (v + 3) ∨ (v + 3 - k) + 3 = (v + 3) ∨ (v + 3 - k) + 2 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (fun k _ => ax2 (v + 3) hn h0 (v + 3 - k))]
  exact holes1 (v + 3 + 1) 1
    (fun k => (v + 3 - k) + 4 ≤ (v + 3) ∨ (v + 3 - k) + 3 = (v + 3) ∨ (v + 3 - k) + 2 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (by intro k hk c1; omega) (by omega) (by omega)

theorem aval3 (v : ℕ) (hn : (v + 3) % 4 = 3) (h0 : 6 ≤ v + 3) :
    a (v + 3) = G (v + 4) - 2 ^ 3 := by
  rw [a_sum (v + 3) (fun k => (v + 3 - k) + 4 ≤ (v + 3) ∨ (v + 3 - k) + 2 = (v + 3) ∨ (v + 3 - k) + 1 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (fun k _ => ax3 (v + 3) hn h0 (v + 3 - k))]
  exact holes1 (v + 3 + 1) 3
    (fun k => (v + 3 - k) + 4 ≤ (v + 3) ∨ (v + 3 - k) + 2 = (v + 3) ∨ (v + 3 - k) + 1 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (by intro k hk c1; omega) (by omega) (by omega)

theorem av0 : a 0 = 1 := by
  unfold a digits
  rw [tabF0]
  decide +kernel

theorem av1 : a 1 = 3 := by
  unfold a digits
  rw [tabF1]
  decide +kernel

theorem av2 : a 2 = 5 := by
  unfold a digits
  rw [tabF2]
  decide +kernel

theorem av3 : a 3 = 15 := by
  unfold a digits
  rw [tabF3]
  decide +kernel

theorem av4 : a 4 = 29 := by
  unfold a digits
  rw [tabF4]
  decide +kernel

theorem av5 : a 5 = 63 := by
  unfold a digits
  rw [tabF5]
  decide +kernel

theorem av6 : a 6 = 125 := by
  unfold a digits
  rw [tabF6]
  decide +kernel

theorem av7 : a 7 = 247 := by
  unfold a digits
  rw [tabF7]
  decide +kernel

theorem av8 : a 8 = 509 := by
  unfold a digits
  rw [tabF8]
  decide +kernel

theorem av9 : a 9 = 1023 := by
  unfold a digits
  rw [tabF9]
  decide +kernel

theorem av10 : a 10 = 2045 := by
  unfold a digits
  rw [tabF10]
  decide +kernel

theorem recN (n : ℕ) (hn : 8 < n) : a n = 2 * a (n - 1) + a (n - 4) - 2 * a (n - 5) := by
  rcases (by omega : n = 9 ∨ n = 10 ∨ 11 ≤ n) with
    h | h | h
  · subst h
    norm_num [av4, av5, av8, av9]
  · subst h
    norm_num [av5, av6, av9, av10]
  · obtain ⟨u, rfl⟩ : ∃ u, n = u + 11 := ⟨n - 11, by omega⟩
    rcases (by omega : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3) with
      hu | hu | hu | hu
    · have A0 : a (u + 11) = G (u + 12) - 2 ^ 3 :=
        aval3 (u + 8) (by omega) (by omega)
      have A1 : a (u + 10) = G (u + 11) - 2 ^ 1 :=
        aval2 (u + 7) (by omega) (by omega)
      have A4 : a (u + 7) = G (u + 8) - 2 ^ 3 :=
        aval3 (u + 4) (by omega) (by omega)
      have A5 : a (u + 6) = G (u + 7) - 2 ^ 1 :=
        aval2 (u + 3) (by omega) (by omega)
      rw [show u + 11 - 1 = u + 10 by omega, show u + 11 - 4 = u + 7 by omega, show u + 11 - 5 = u + 6 by omega,
        A0, A1, A4, A5]
      linear_combination GC (u + 12) - 2 * GC (u + 11) - 1 * GC (u + 8) + 2 * GC (u + 7)
    · have A0 : a (u + 11) = G (u + 12) - 2 ^ 1 :=
        aval0 (u + 8) (by omega) (by omega)
      have A1 : a (u + 10) = G (u + 11) - 2 ^ 3 :=
        aval3 (u + 7) (by omega) (by omega)
      have A4 : a (u + 7) = G (u + 8) - 2 ^ 1 :=
        aval0 (u + 4) (by omega) (by omega)
      have A5 : a (u + 6) = G (u + 7) - 2 ^ 3 :=
        aval3 (u + 3) (by omega) (by omega)
      rw [show u + 11 - 1 = u + 10 by omega, show u + 11 - 4 = u + 7 by omega, show u + 11 - 5 = u + 6 by omega,
        A0, A1, A4, A5]
      linear_combination GC (u + 12) - 2 * GC (u + 11) - 1 * GC (u + 8) + 2 * GC (u + 7)
    · have A0 : a (u + 11) = G (u + 12) :=
        aval1 (u + 8) (by omega) (by omega)
      have A1 : a (u + 10) = G (u + 11) - 2 ^ 1 :=
        aval0 (u + 7) (by omega) (by omega)
      have A4 : a (u + 7) = G (u + 8) :=
        aval1 (u + 4) (by omega) (by omega)
      have A5 : a (u + 6) = G (u + 7) - 2 ^ 1 :=
        aval0 (u + 3) (by omega) (by omega)
      rw [show u + 11 - 1 = u + 10 by omega, show u + 11 - 4 = u + 7 by omega, show u + 11 - 5 = u + 6 by omega,
        A0, A1, A4, A5]
      linear_combination GC (u + 12) - 2 * GC (u + 11) - 1 * GC (u + 8) + 2 * GC (u + 7)
    · have A0 : a (u + 11) = G (u + 12) - 2 ^ 1 :=
        aval2 (u + 8) (by omega) (by omega)
      have A1 : a (u + 10) = G (u + 11) :=
        aval1 (u + 7) (by omega) (by omega)
      have A4 : a (u + 7) = G (u + 8) - 2 ^ 1 :=
        aval2 (u + 4) (by omega) (by omega)
      have A5 : a (u + 6) = G (u + 7) :=
        aval1 (u + 3) (by omega) (by omega)
      rw [show u + 11 - 1 = u + 10 by omega, show u + 11 - 4 = u + 7 by omega, show u + 11 - 5 = u + 6 by omega,
        A0, A1, A4, A5]
      linear_combination GC (u + 12) - 2 * GC (u + 11) - 1 * GC (u + 8) + 2 * GC (u + 7)

def CF (n : ℕ) : Prop :=
    a n - 2 * (if 1 ≤ n then a (n - 1) else 0) - (if 4 ≤ n then a (n - 4) else 0) + 2 * (if 5 ≤ n then a (n - 5) else 0)
      = (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) - (if n = 2 then 1 else 0) + 5 * (if n = 3 then 1 else 0) - 2 * (if n = 4 then 1 else 0) + 4 * (if n = 5 then 1 else 0) - 8 * (if n = 7 then 1 else 0) + 16 * (if n = 8 then 1 else 0)

theorem gf_lemma (h : ∀ n : ℕ, CF n) :
    PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + X ^ 2)) =
      1 + X - X ^ 2 + 5 * X ^ 3 - 2 * X ^ 4 + 4 * X ^ 5 - 8 * X ^ 7 + 16 * X ^ 8 := by
  have e1 : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + X ^ 2))
      = PowerSeries.mk a - (2 : ℕ) • (PowerSeries.mk a * X ^ 1) - PowerSeries.mk a * X ^ 4 + (2 : ℕ) • (PowerSeries.mk a * X ^ 5) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : (1 + X - X ^ 2 + 5 * X ^ 3 - 2 * X ^ 4 + 4 * X ^ 5 - 8 * X ^ 7 + 16 * X ^ 8 : ℤ⟦X⟧)
      = 1 + X - X ^ 2 + (5 : ℕ) • X ^ 3 - (2 : ℕ) • X ^ 4 + (4 : ℕ) • X ^ 5 - (8 : ℕ) • X ^ 7 + (16 : ℕ) • X ^ 8 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [e1, e2]
  ext n
  have hn := h n
  unfold CF at hn
  simp only [map_add, map_sub, map_nsmul]
  simp only [coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X, coeff_X_pow, nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith [hn]

theorem cf0 : CF 0 := by
  unfold CF
  norm_num [av0]

theorem cf1 : CF 1 := by
  unfold CF
  norm_num [av0, av1]

theorem cf2 : CF 2 := by
  unfold CF
  norm_num [av1, av2]

theorem cf3 : CF 3 := by
  unfold CF
  norm_num [av2, av3]

theorem cf4 : CF 4 := by
  unfold CF
  norm_num [av0, av3, av4]

theorem cf5 : CF 5 := by
  unfold CF
  norm_num [av0, av1, av4, av5]

theorem cf6 : CF 6 := by
  unfold CF
  norm_num [av1, av2, av5, av6]

theorem cf7 : CF 7 := by
  unfold CF
  norm_num [av2, av3, av6, av7]

theorem cf8 : CF 8 := by
  unfold CF
  norm_num [av3, av4, av7, av8]

theorem cf_ge (n : ℕ) (hn : 9 ≤ n) : CF n := by
  unfold CF
  have h := recN n (by omega)
  rw [if_pos (show 1 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega),
    if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n = 1 by omega), if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega), if_neg (show ¬ n = 4 by omega), if_neg (show ¬ n = 5 by omega), if_neg (show ¬ n = 7 by omega), if_neg (show ¬ n = 8 by omega)]
  linarith

theorem cf_all (n : ℕ) : CF n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 9 ≤ n)
    with h | h | h | h | h | h | h | h | h | h
  · subst h
    exact cf0
  · subst h
    exact cf1
  · subst h
    exact cf2
  · subst h
    exact cf3
  · subst h
    exact cf4
  · subst h
    exact cf5
  · subst h
    exact cf6
  · subst h
    exact cf7
  · subst h
    exact cf8
  · exact cf_ge n h

theorem main' : 
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + X ^ 2)) =
      1 + X - X ^ 2 + 5 * X ^ 3 - 2 * X ^ 4 + 4 * X ^ 5 - 8 * X ^ 7 + 16 * X ^ 8) ∧
    (∀ n : ℕ, 8 < n → a n = 2 * a (n - 1) + a (n - 4) - 2 * a (n - 5))
    := by
  exact ⟨gf_lemma cf_all, fun n hn => recN n hn⟩

end OMA.OEISA284482C2

theorem OMA.solution : type_of% @OMA.S_oeis_a284482_c2.main := by
  exact OMA.OEISA284482C2.main'
