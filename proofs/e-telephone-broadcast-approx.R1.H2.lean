import OMAReductions.R_e_telephone_broadcast_approx_R1
import Mathlib

-- Credit: @Qwert-ly

namespace BroadcastEncoder
open Turing OMA.S_e_telephone_broadcast_approx
noncomputable section
open Classical

abbrev Word := List Bool

-- X is the input, Z holds the scanned prefix backwards and Y is the
-- reversed answer. The six other stacks are unary counters.
inductive K where
  | X | Z | Y | D | R | V | Q | T | U
  deriving DecidableEq

instance : Fintype K where
  elems := {.X, .Z, .Y, .D, .R, .V, .Q, .T, .U}
  complete := by intro x; cases x <;> simp

inductive PC where
  | pack | unpack | skipN | depth | rounds | row | par | lay | sub | cmp
  | back (hit : Bool)
  | clearT | clearQ | inc
  | emit (second : Bool)
  | half (second : Bool)
  | ret (second : Bool)
  | copyV | uncopy | zeroV | rewind | cleanR | cleanX | output
  deriving DecidableEq

instance : Fintype PC where
  elems :=
    {.pack, .unpack, .skipN, .depth, .rounds, .row, .par, .lay, .sub, .cmp,
     .back false, .back true, .clearT, .clearQ, .inc,
     .emit false, .emit true, .half false, .half true, .ret false, .ret true,
     .copyV, .uncopy, .zeroV, .rewind, .cleanR, .cleanX, .output}
  complete := by intro x; cases x <;> simp

abbrev Code := TM2.Stmt (fun _ : K => Bool) PC Bool
abbrev Config := TM2.Cfg (fun _ : K => Bool) PC Bool

def jump (p : PC) : Code := .load (fun _ => false) (.goto (fun _ => p))
def has (k : K) (yes no : Code) : Code :=
  .peek k (fun _ b => b.isSome) (.branch id yes no)
def toss (k : K) (c : Code) : Code := .pop k (fun b _ => b) c
def grab (k : K) (c : Code) : Code := .pop k (fun _ o => o.getD false) c
def put (k : K) (c : Code) : Code := .push k (fun _ => true) c
def send (b : Bool) (c : Code) : Code := .push .Y (fun _ => b) c
def transfer (i j : K) (p f : PC) : Code :=
  has i (grab i (.push j id (jump p))) (jump f)
def scan (yes : Code) (f : PC) : Code :=
  has .X (grab .X (.push .Z id (.branch id yes (jump f)))) (jump f)

def afterNum (s : Bool) : PC := if s then .inc else .copyV
def afterCmp (h : Bool) : PC := if h then .emit false else .clearT

def prog : PC → Code
  | .pack => has .X (grab .X (toss .X (.push .Z id (jump .pack)))) (jump .unpack)
  | .unpack => transfer .Z .X .unpack .skipN
  | .skipN => grab .X (.branch id (jump .skipN) (jump .depth))
  | .depth => grab .X (.branch id (put .D (put .D (jump .depth))) (jump .rounds))
  | .rounds => has .D (toss .D (put .R (jump .row))) (jump .cleanR)
  | .row => has .X (jump .par) (send false (send false (jump .zeroV)))
  | .par => scan (put .Q (jump .par)) .lay
  | .lay => scan (put .T (put .T (jump .lay))) .sub
  | .sub => scan (toss .T (jump .sub)) .cmp
  | .cmp => has .R
      (has .T (toss .R (toss .T (put .U (jump .cmp)))) (jump (.back false)))
      (has .T (jump (.back false)) (jump (.back true)))
  | .back h => transfer .U .R (.back h) (afterCmp h)
  | .clearT => has .T (toss .T (jump .clearT)) (jump .clearQ)
  | .clearQ => has .Q (toss .Q (jump .clearQ)) (jump .inc)
  | .inc => put .V (jump .row)
  | .emit s => has .Q (jump (.half s)) (send false (send true (jump (afterNum s))))
  | .half s => has .Q (toss .Q (has .Q (toss .Q (put .U (jump (.half s))))
        (send true (send true (jump (.ret s))))))
      (send true (send false (jump (.ret s))))
  | .ret s => transfer .U .Q (.ret s) (.emit s)
  | .copyV => has .V (toss .V (put .Q (put .U (jump .copyV)))) (jump .uncopy)
  | .uncopy => transfer .U .V .uncopy (.emit true)
  | .zeroV => has .V (toss .V (jump .zeroV)) (jump .rewind)
  | .rewind => transfer .Z .X .rewind .rounds
  | .cleanR => has .R (toss .R (jump .cleanR)) (jump .cleanX)
  | .cleanX => has .X (toss .X (jump .cleanX)) (jump .output)
  | .output => has .Y (grab .Y (.push .X id (jump .output))) (.load (fun _ => false) .halt)

abbrev machine : FinTM2 where
  K := K
  k₀ := .X
  k₁ := .X
  Γ _ := Bool
  Λ := PC
  main := .pack
  σ := Bool
  initialState := false
  m := prog

def un (n : ℕ) := List.replicate n true
def store (x z y : Word) (d r v q t u : ℕ) : K → Word
  | .X => x
  | .Z => z
  | .Y => y
  | .D => un d
  | .R => un r
  | .V => un v
  | .Q => un q
  | .T => un t
  | .U => un u

def C (p : PC) (x z y : Word) (d r v q t u : ℕ) : Config :=
  ⟨some p, false, store x z y d r v q t u⟩
def doneC (x : Word) : Config := ⟨none, false, store x [] [] 0 0 0 0 0 0⟩
def step : Config → Option Config := TM2.step prog
def advance : Option Config → Option Config := flip bind step

-- Keep a unit of credit on each bit of the answer until it is reversed.
def Run (a b : Config) (m : ℕ) : Prop :=
  ∃ k : ℕ, advance^[k] (some a) = some b ∧
    k + (b.stk .Y).length ≤ m + (a.stk .Y).length

theorem Run.join {a b c : Config} {m n : ℕ} (h : Run a b m) (g : Run b c n) :
    Run a c (m + n) := by
  obtain ⟨i, hi, h₁⟩ := h
  obtain ⟨j, hj, h₂⟩ := g
  exact ⟨j+i, by rw [Function.iterate_add_apply, hi, hj], by omega⟩

theorem Run.up {a b : Config} {m n : ℕ} (h : Run a b m) (hm : m ≤ n) :
    Run a b n := by
  obtain ⟨i, hi, h₁⟩ := h
  exact ⟨i, hi, by omega⟩

theorem idle (a : Config) : Run a a 0 := ⟨0, rfl, le_rfl⟩

theorem cfgEq {a b : Config} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : ∀ k, a.stk k = b.stk k) : a = b := by
  cases a
  cases b
  rw [TM2.Cfg.mk.injEq]
  exact ⟨hl, hv, funext hs⟩

theorem tick {p : PC} {x z y : Word} {d r v q t u : ℕ} {b : Config} {m : ℕ}
    (e : TM2.stepAux (prog p) false (store x z y d r v q t u) = b)
    (h : 1 + (b.stk .Y).length ≤ m + y.length) :
    Run (C p x z y d r v q t u) b m :=
  ⟨1, congrArg some e, h⟩

-- Concrete instruction equations. Each instruction is a single TM2 step.
section
variable (x z y : Word) (d r v q t u : ℕ) (s : Bool)

theorem packS :
    Run (C .pack (s :: x) z [] 0 0 0 0 0 0)
      (C .pack x.tail (s :: z) [] 0 0 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem packE :
    Run (C .pack [] z [] 0 0 0 0 0 0)
      (C .unpack [] z [] 0 0 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem unpackS :
    Run (C .unpack x (s :: z) [] 0 0 0 0 0 0)
      (C .unpack (s :: x) z [] 0 0 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem unpackE :
    Run (C .unpack x [] [] 0 0 0 0 0 0)
      (C .skipN x [] [] 0 0 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem rewindS :
    Run (C .rewind x (s :: z) y d r 0 0 0 0)
      (C .rewind (s :: x) z y d r 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem rewindE :
    Run (C .rewind x [] y d r 0 0 0 0)
      (C .rounds x [] y d r 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem skipNS :
    Run (C .skipN (true :: x) [] [] 0 0 0 0 0 0)
      (C .skipN x [] [] 0 0 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem skipNE :
    Run (C .skipN (false :: x) [] [] 0 0 0 0 0 0)
      (C .depth x [] [] 0 0 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem skipNN :
    Run (C .skipN [] [] [] 0 0 0 0 0 0)
      (C .depth [] [] [] 0 0 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem depthS :
    Run (C .depth (true :: x) [] [] d 0 0 0 0 0)
      (C .depth x [] [] (d+2) 0 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem depthE :
    Run (C .depth (false :: x) [] [] d 0 0 0 0 0)
      (C .rounds x [] [] d 0 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem depthN :
    Run (C .depth [] [] [] d 0 0 0 0 0)
      (C .rounds [] [] [] d 0 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem parS :
    Run (C .par (true :: x) z y d r v q 0 0)
      (C .par x (true :: z) y d r v (q+1) 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem parE :
    Run (C .par (false :: x) z y d r v q 0 0)
      (C .lay x (false :: z) y d r v q 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem parN :
    Run (C .par [] z y d r v q 0 0)
      (C .lay [] z y d r v q 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem layS :
    Run (C .lay (true :: x) z y d r v q t 0)
      (C .lay x (true :: z) y d r v q (t+2) 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem layE :
    Run (C .lay (false :: x) z y d r v q t 0)
      (C .sub x (false :: z) y d r v q t 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem layN :
    Run (C .lay [] z y d r v q t 0)
      (C .sub [] z y d r v q t 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem subS :
    Run (C .sub (true :: x) z y d r v q t 0)
      (C .sub x (true :: z) y d r v q (t-1) 0) 3 := by
  cases t <;> apply tick <;> first | exact cfgEq rfl rfl (by intro k; cases k <;> rfl) | (simp only [C, store]; omega)

theorem subE :
    Run (C .sub (false :: x) z y d r v q t 0)
      (C .cmp x (false :: z) y d r v q t 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem subN :
    Run (C .sub [] z y d r v q t 0)
      (C .cmp [] z y d r v q t 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem roundS :
    Run (C .rounds x [] y (d+1) r 0 0 0 0)
      (C .row x [] y d (r+1) 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem roundE :
    Run (C .rounds x [] y 0 r 0 0 0 0)
      (C .cleanR x [] y 0 r 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem rowS :
    Run (C .row (s :: x) z y d r v 0 0 0)
      (C .par (s :: x) z y d r v 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem rowE :
    Run (C .row [] z y d r v 0 0 0)
      (C .zeroV [] z (false :: false :: y) d r v 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store, List.length_cons] ; omega

theorem cmpS :
    Run (C .cmp x z y d (r+1) v q (t+1) u)
      (C .cmp x z y d r v q t (u+1)) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem cmpL :
    Run (C .cmp x z y d 0 v q (t+1) u)
      (C (.back false) x z y d 0 v q (t+1) u) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem cmpR :
    Run (C .cmp x z y d (r+1) v q 0 u)
      (C (.back false) x z y d (r+1) v q 0 u) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem cmpE :
    Run (C .cmp x z y d 0 v q 0 u)
      (C (.back true) x z y d 0 v q 0 u) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem backS :
    Run (C (.back s) x z y d r v q t (u+1))
      (C (.back s) x z y d (r+1) v q t u) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem backE :
    Run (C (.back s) x z y d r v q t 0)
      (C (afterCmp s) x z y d r v q t 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem clearTS :
    Run (C .clearT x z y d r v q (t+1) 0)
      (C .clearT x z y d r v q t 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem clearTE :
    Run (C .clearT x z y d r v q 0 0)
      (C .clearQ x z y d r v q 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem clearQS :
    Run (C .clearQ x z y d r v (q+1) 0 0)
      (C .clearQ x z y d r v q 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem clearQE :
    Run (C .clearQ x z y d r v 0 0 0)
      (C .inc x z y d r v 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem zeroVS :
    Run (C .zeroV [] z y d r (v+1) 0 0 0)
      (C .zeroV [] z y d r v 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem zeroVE :
    Run (C .zeroV [] z y d r 0 0 0 0)
      (C .rewind [] z y d r 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem cleanRS :
    Run (C .cleanR x [] y 0 (r+1) 0 0 0 0)
      (C .cleanR x [] y 0 r 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem cleanRE :
    Run (C .cleanR x [] y 0 0 0 0 0 0)
      (C .cleanX x [] y 0 0 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem incS :
    Run (C .inc x z y d r v 0 0 0)
      (C .row x z y d r (v+1) 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem emitS :
    Run (C (.emit s) x z y d r v (q+1) 0 0)
      (C (.half s) x z y d r v (q+1) 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem emitE :
    Run (C (.emit s) x z y d r v 0 0 0)
      (C (afterNum s) x z (true :: false :: y) d r v 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store, List.length_cons] ; omega

theorem halfS :
    Run (C (.half s) x z y d r v (q+2) 0 u)
      (C (.half s) x z y d r v q 0 (u+1)) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem half0 :
    Run (C (.half s) x z y d r v 0 0 u)
      (C (.ret s) x z (false :: true :: y) d r v 0 0 u) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store, List.length_cons] ; omega

theorem half1 :
    Run (C (.half s) x z y d r v 1 0 u)
      (C (.ret s) x z (true :: true :: y) d r v 0 0 u) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store, List.length_cons] ; omega

theorem retS :
    Run (C (.ret s) x z y d r v q 0 (u+1))
      (C (.ret s) x z y d r v (q+1) 0 u) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem retE :
    Run (C (.ret s) x z y d r v q 0 0)
      (C (.emit s) x z y d r v q 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem copyS :
    Run (C .copyV x z y d r (v+1) q 0 u)
      (C .copyV x z y d r v (q+1) 0 (u+1)) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem copyE :
    Run (C .copyV x z y d r 0 q 0 u)
      (C .uncopy x z y d r 0 q 0 u) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem uncopyS :
    Run (C .uncopy x z y d r v q 0 (u+1))
      (C .uncopy x z y d r (v+1) q 0 u) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem uncopyE :
    Run (C .uncopy x z y d r v q 0 0)
      (C (.emit true) x z y d r v q 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem cleanXS :
    Run (C .cleanX (s :: x) [] y 0 0 0 0 0 0)
      (C .cleanX x [] y 0 0 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem cleanXE :
    Run (C .cleanX [] [] y 0 0 0 0 0 0)
      (C .output [] [] y 0 0 0 0 0 0) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store] ; omega

theorem outS :
    Run (C .output x [] (s :: y) 0 0 0 0 0 0)
      (C .output (s :: x) [] y 0 0 0 0 0 0) 0 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [C, store, List.length_cons] ; omega

theorem outE :
    Run (C .output x [] [] 0 0 0 0 0 0)
      (doneC x) 3 := by
  apply tick
  · apply cfgEq
    · rfl
    · rfl
    · intro k
      cases k <;> rfl
  · simp only [doneC, store, List.length_nil] ; omega

end

def rev (w y : Word) : Word := w.reverse ++ y

@[simp] theorem rev_nil (y : Word) : rev [] y = y := rfl
@[simp] theorem rev_cons (b : Bool) (w y : Word) :
    rev (b :: w) y = rev w (b :: y) := by simp [rev]
theorem rev_append (a b y : Word) : rev (a ++ b) y = rev b (rev a y) := by
  simp [rev]

-- Discard the second bit in each input pair.
def strip : Word → Word
  | [] => []
  | [b] => [b]
  | b :: _ :: l => b :: strip l

theorem strip_len (x : Word) : (strip x).length ≤ x.length := by
  induction x using strip.induct <;> simp [strip]
  all_goals omega

theorem doPack (x z : Word) :
    Run (C .pack x z [] 0 0 0 0 0 0)
      (C .unpack [] (rev (strip x) z) [] 0 0 0 0 0 0) (3 * x.length + 3) := by
  induction x using strip.induct generalizing z with
  | case1 => simpa [strip] using packE z
  | case2 b =>
    simpa [strip] using (packS [] z b).join (packE (b :: z))
  | case3 b c l ih =>
    simp only [strip, rev_cons, List.length_cons]
    exact ((packS (c :: l) z b).join (ih (b :: z))).up (by omega)

theorem doUnpack (x z : Word) :
    Run (C .unpack x z [] 0 0 0 0 0 0)
      (C .skipN (rev z x) [] [] 0 0 0 0 0 0) (3 * z.length + 3) := by
  induction z generalizing x with
  | nil => simpa using unpackE x
  | cons b z ih =>
    rw [rev_cons, List.length_cons]
    exact ((unpackS x z b).join (ih (b :: x))).up (by omega)

theorem preprocess (x : Word) :
    Run (C .pack x [] [] 0 0 0 0 0 0)
      (C .skipN (strip x) [] [] 0 0 0 0 0 0) (6 * x.length + 6) := by
  have h := (doPack x []).join (doUnpack [] (rev (strip x) []))
  simp only [rev, List.append_nil, List.reverse_reverse, List.length_reverse] at h
  exact h.up (by have := strip_len x; omega)

-- A possibly unterminated field in x, of value n, leaving w and consuming p.
inductive Field : Word → ℕ → Word → Word → Prop where
  | empty : Field [] 0 [] []
  | stop (w : Word) : Field (false :: w) 0 w [false]
  | more {x : Word} {n : ℕ} {w p : Word} :
      Field x n w p → Field (true :: x) (n+1) w (true :: p)

theorem splitField (x : Word) : ∃ n w p, Field x n w p := by
  induction x with
  | nil => exact ⟨_, _, _, .empty⟩
  | cons b x ih =>
    cases b
    · exact ⟨_, _, _, .stop x⟩
    · obtain ⟨n, w, p, h⟩ := ih
      exact ⟨_, _, _, .more h⟩

namespace Field
variable {x w p : Word} {n : ℕ}

theorem parts (h : Field x n w p) : x = p ++ w ∧ n ≤ p.length ∧
    (x ≠ [] → 0 < p.length) := by
  induction h with
  | empty => simp
  | stop => simp
  | more _ ih =>
    obtain ⟨e, l, _⟩ := ih
    simp [e, l]

theorem bounds (h : Field x n w p) : n + w.length ≤ x.length ∧
    (x ≠ [] → w.length < x.length) := by
  obtain ⟨e, l, a⟩ := h.parts
  have b := congrArg List.length e
  rw [List.length_append] at b
  exact ⟨by omega, fun hx => by have := a hx; omega⟩

theorem skip (h : Field x n w p) :
    Run (C .skipN x [] [] 0 0 0 0 0 0) (C .depth w [] [] 0 0 0 0 0 0)
      (3*n+3) := by
  induction h with
  | empty => exact skipNN
  | stop w => exact skipNE w
  | @more x n w p _ ih => exact ((skipNS x).join ih).up (by omega)

theorem depthRun (h : Field x n w p) (d : ℕ) :
    Run (C .depth x [] [] d 0 0 0 0 0) (C .rounds w [] [] (d+2*n) 0 0 0 0 0)
      (3*n+3) := by
  induction h generalizing d with
  | empty => exact depthN d
  | stop w => exact depthE w d
  | @more x n w p _ ih =>
    rw [show d + 2*(n+1) = d+2+2*n by omega]
    exact ((depthS x d).join (ih (d+2))).up (by omega)

theorem parentRun (h : Field x n w p) (z y : Word) (d r v q : ℕ) :
    Run (C .par x z y d r v q 0 0) (C .lay w (rev p z) y d r v (q+n) 0 0)
      (3*n+3) := by
  induction h generalizing z q with
  | empty => exact parN z y d r v q
  | stop w => simpa using parE w z y d r v q
  | @more x n w p _ ih =>
    rw [rev_cons, show q + (n+1) = q+1+n by omega]
    exact ((parS x z y d r v q).join (ih (true :: z) (q+1))).up (by omega)

theorem layerRun (h : Field x n w p) (z y : Word) (d r v q t : ℕ) :
    Run (C .lay x z y d r v q t 0) (C .sub w (rev p z) y d r v q (t+2*n) 0)
      (3*n+3) := by
  induction h generalizing z t with
  | empty => exact layN z y d r v q t
  | stop w => simpa using layE w z y d r v q t
  | @more x n w p _ ih =>
    rw [rev_cons, show t + 2*(n+1) = t+2+2*n by omega]
    exact ((layS x z y d r v q t).join (ih (true :: z) (t+2))).up (by omega)

theorem subRun (h : Field x n w p) (z y : Word) (d r v q t : ℕ) :
    Run (C .sub x z y d r v q t 0) (C .cmp w (rev p z) y d r v q (t-n) 0)
      (3*n+3) := by
  induction h generalizing z t with
  | empty => exact subN z y d r v q t
  | stop w => simpa using subE w z y d r v q t
  | @more x n w p _ ih =>
    rw [rev_cons, show t - (n+1) = t-1-n by omega]
    exact ((subS x z y d r v q t).join (ih (true :: z) (t-1))).up (by omega)

end Field

section
variable (x z y : Word) (d r v q t u : ℕ) (s : Bool)

theorem restoreR :
    Run (C (.back s) x z y d r v q t u)
      (C (afterCmp s) x z y d (r+u) v q t 0) (3*u+3) := by
  induction u generalizing r with
  | zero => exact backE x z y d r v q t s
  | succ u ih =>
    rw [show r+(u+1) = r+1+u by omega]
    exact ((backS x z y d r v q t u s).join (ih (r+1))).up (by omega)

theorem compareRun :
    Run (C .cmp x z y d r v q t u)
      (C (afterCmp (decide (t = r))) x z y d (r+u) v q (t-r) 0) (6*r+3*u+6) := by
  induction r generalizing t u with
  | zero =>
    cases t with
    | zero =>
      exact ((cmpE x z y d v q u).join (restoreR x z y d 0 v q 0 u true)).up (by omega)
    | succ t =>
      exact ((cmpL x z y d v q t u).join
        (restoreR x z y d 0 v q (t+1) u false)).up (by omega)
  | succ r ih =>
    cases t with
    | zero =>
      have h0 : decide (0 = r+1) = false := by simp
      rw [h0, Nat.zero_sub]
      refine ((cmpR x z y d r v q u).join
        (restoreR x z y d (r+1) v q 0 u false)).up (n := 6 * (r+1) + 3*u + 6) ?_
      omega
    | succ t =>
      rw [show r+1+u = r+(u+1) by omega, Nat.succ_sub_succ_eq_sub,
        show decide (t+1 = r+1) = decide (t = r) by simp]
      exact ((cmpS x z y d r v q t u).join (ih t (u+1))).up (by omega)

theorem wipeT :
    Run (C .clearT x z y d r v q t 0)
      (C .clearQ x z y d r v q 0 0) (3*t+3) := by
  induction t with
  | zero => exact clearTE x z y d r v q
  | succ t ih => exact ((clearTS x z y d r v q t).join ih).up (by omega)

theorem wipeQ :
    Run (C .clearQ x z y d r v q 0 0)
      (C .inc x z y d r v 0 0 0) (3*q+3) := by
  induction q with
  | zero => exact clearQE x z y d r v
  | succ q ih => exact ((clearQS x z y d r v q).join ih).up (by omega)

theorem returnQ :
    Run (C (.ret s) x z y d r v q 0 u)
      (C (.emit s) x z y d r v (q+u) 0 0) (3*u+3) := by
  induction u generalizing q with
  | zero => exact retE x z y d r v q s
  | succ u ih =>
    rw [show q+(u+1) = q+1+u by omega]
    exact ((retS x z y d r v q u s).join (ih (q+1))).up (by omega)

-- Remove pairs until only the low bit remains.
theorem pairs (e : ℕ) :
    Run (C (.half s) x z y d r v (2*q+e) 0 u)
      (C (.half s) x z y d r v e 0 (u+q)) (3*q) := by
  induction q generalizing u with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    exact idle _
  | succ q ih =>
    rw [show 2*(q+1)+e = 2*q+e+2 by omega, show u+(q+1) = u+1+q by omega]
    exact ((halfS x z y d r v (2*q+e) u s).join (ih (u+1))).up (by omega)

theorem oneDigit (b : Bool) (pos : 0 < Nat.bit b q) :
    Run (C (.emit s) x z y d r v (Nat.bit b q) 0 0)
      (C (.emit s) x z (b :: true :: y) d r v q 0 0) (6*q+9) := by
  have start : Run (C (.emit s) x z y d r v (Nat.bit b q) 0 0)
      (C (.half s) x z y d r v (Nat.bit b q) 0 0) 3 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [hk]
    exact emitS x z y d r v k s
  cases b
  · have h := pairs x z y d r v q 0 s 0
    simp only [Nat.add_zero, Nat.zero_add] at h
    have g := returnQ x z (false :: true :: y) d r v 0 q s
    rw [Nat.zero_add] at g
    exact (((start.join h).join (half0 x z y d r v q s)).join g).up (by omega)
  · have h := pairs x z y d r v q 0 s 1
    rw [Nat.zero_add] at h
    have g := returnQ x z (true :: true :: y) d r v 0 q s
    rw [Nat.zero_add] at g
    exact (((start.join h).join (half1 x z y d r v q s)).join g).up (by omega)

theorem numberRun :
    Run (C (.emit s) x z y d r v q 0 0)
      (C (afterNum s) x z (rev (encodeNat q) y) d r v 0 0 0) (15*q+3) := by
  induction q using Nat.binaryRec' generalizing y with
  | zero =>
    simpa [encodeNat, endNum] using emitE x z y d r v s
  | bit b q hb ih =>
    have pos : 0 < Nat.bit b q := by
      cases b <;> simp [Nat.bit] at hb ⊢
      all_goals omega
    have e : encodeNat (Nat.bit b q) = true :: b :: encodeNat q := by
      simp [encodeNat, Nat.bits_append_bit q b hb, digit]
    rw [e, rev_cons, rev_cons]
    refine ((oneDigit x z y d r v q s b pos).join (ih (b :: true :: y))).up ?_
    cases b <;> simp [Nat.bit] at pos ⊢
    all_goals omega

theorem copyRun :
    Run (C .copyV x z y d r v q 0 u)
      (C .uncopy x z y d r 0 (q+v) 0 (u+v)) (3*v+3) := by
  induction v generalizing q u with
  | zero => exact copyE x z y d r q u
  | succ v ih =>
    rw [show q+(v+1) = q+1+v by omega, show u+(v+1) = u+1+v by omega]
    exact ((copyS x z y d r v q u).join (ih (q+1) (u+1))).up (by omega)

theorem uncopyRun :
    Run (C .uncopy x z y d r v q 0 u)
      (C (.emit true) x z y d r (v+u) q 0 0) (3*u+3) := by
  induction u generalizing v with
  | zero => exact uncopyE x z y d r v q
  | succ u ih =>
    rw [show v+(u+1) = v+1+u by omega]
    exact ((uncopyS x z y d r v q u).join (ih (v+1))).up (by omega)

theorem duplicateV :
    Run (C .copyV x z y d r v 0 0 0)
      (C (.emit true) x z y d r v v 0 0) (6*v+6) := by
  have a := copyRun x z y d r v 0 0
  have b := uncopyRun x z y d r 0 v v
  simp only [Nat.zero_add] at a b
  exact (a.join b).up (by omega)

def callBits (r v q t : ℕ) : Word :=
  if t = r then encodeNat q ++ encodeNat v else []

theorem dispatch :
    Run (C .cmp x z y d r v q t 0)
      (C .row x z (rev (callBits r v q t) y) d r (v+1) 0 0 0)
      (6*r + 3*t + 15*q + 21*v + 21) := by
  have h := compareRun x z y d r v q t 0
  by_cases he : t = r
  · subst t
    simp [callBits, rev_append]
    simp [afterCmp] at h
    have a := numberRun x z y d r v q false
    have b := duplicateV x z (rev (encodeNat q) y) d r v
    have c := numberRun x z (rev (encodeNat q) y) d r v v true
    have f := incS x z (rev (encodeNat v) (rev (encodeNat q) y)) d r v
    exact ((((h.join a).join b).join c).join f).up (by omega)
  · simp [callBits, he]
    simp [he, afterCmp] at h
    exact (((h.join (wipeT x z y d r v q (t-r))).join
      (wipeQ x z y d r v q)).join (incS x z y d r v)).up (by omega)

end

def Record (x w : Word) (q t : ℕ) : Prop :=
  x ≠ [] ∧ ∃ (a b : ℕ) (l m p i j : Word),
    Field x q l p ∧ Field l a m i ∧ Field m b w j ∧ t = 2*a-b

theorem Record.shorter {x w : Word} {q t : ℕ} (h : Record x w q t) :
    w.length < x.length := by
  obtain ⟨hx, a, b, l, m, p, i, j, hp, hi, hj, _⟩ := h
  have h₁ := hp.bounds.2 hx
  have h₂ := hi.bounds.1
  have h₃ := hj.bounds.1
  omega

theorem Record.run {x w : Word} {q t : ℕ} (h : Record x w q t)
    (z y : Word) (d r v N : ℕ) (hv : v + x.length ≤ N) (hr : r ≤ 2*N) :
    ∃ k : Word, x = k ++ w ∧
      Run (C .row x z y d r v 0 0 0)
        (C .row w (rev k z) (rev (callBits r v q t) y) d r (v+1) 0 0 0)
        (100*N+100) := by
  obtain ⟨hx, a, b, l, m, p, i, j, hp, hi, hj, rfl⟩ := h
  refine ⟨p ++ (i ++ j), ?_, ?_⟩
  · rw [hp.parts.1, hi.parts.1, hj.parts.1, List.append_assoc, List.append_assoc]
  have start : Run (C .row x z y d r v 0 0 0) (C .par x z y d r v 0 0 0) 3 := by
    cases x with
    | nil => exact (hx rfl).elim
    | cons s x => exact rowS x z y d r v s
  have h₁ := hp.parentRun z y d r v 0
  have h₂ := hi.layerRun (rev p z) y d r v q 0
  have h₃ := hj.subRun (rev i (rev p z)) y d r v q (2*a)
  simp only [Nat.zero_add] at h₁ h₂
  rw [rev_append, rev_append]
  refine ((((start.join h₁).join h₂).join h₃).join
    (dispatch w (rev j (rev i (rev p z))) y d r v q (2*a-b))).up ?_
  have hq := hp.bounds.1
  have ha := hi.bounds.1
  have hb := hj.bounds.1
  omega

-- f r is the entire block of calls for round r, without its terminator.
inductive Rows : Word → ℕ → (ℕ → Word) → Prop where
  | nil (v : ℕ) : Rows [] v (fun _ => [])
  | cons {x w : Word} {v q t : ℕ} {f : ℕ → Word} :
      Record x w q t → Rows w (v+1) f →
      Rows x v (fun r => callBits r v q t ++ f r)

theorem parseRows (x : Word) (v : ℕ) : ∃ f, Rows x v f := by
  by_cases hx : x = []
  · subst x
    exact ⟨_, .nil v⟩
  obtain ⟨q, l, p, hp⟩ := splitField x
  obtain ⟨a, m, i, hi⟩ := splitField l
  obtain ⟨b, w, j, hj⟩ := splitField m
  have h : Record x w q (2*a-b) := ⟨hx, a, b, l, m, p, i, j, hp, hi, hj, rfl⟩
  obtain ⟨f, hf⟩ := parseRows w (v+1)
  exact ⟨_, .cons h hf⟩
termination_by x.length
decreasing_by exact h.shorter

theorem resetV (z y : Word) (d r v : ℕ) :
    Run (C .zeroV [] z y d r v 0 0 0)
      (C .rewind [] z y d r 0 0 0 0) (3*v+3) := by
  induction v with
  | zero => exact zeroVE z y d r
  | succ v ih => exact ((zeroVS z y d r v).join ih).up (by omega)

theorem Rows.run {x : Word} {v : ℕ} {f : ℕ → Word} (h : Rows x v f)
    (z y : Word) (d r N : ℕ) (hv : v + x.length ≤ N) (hr : r ≤ 2*N) :
    Run (C .row x z y d r v 0 0 0)
      (C .rewind [] (rev x z) (rev (f r ++ endRound) y) d r 0 0 0 0)
      ((100*N+100)*x.length + (3*N+6)) := by
  induction h generalizing z y with
  | nil v =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.nil_append,
      endRound, rev_cons, rev_nil]
    exact ((rowE z y d r v).join (resetV z (false :: false :: y) d r v)).up (by omega)
  | @cons x w v q t f h _ ih =>
    have hw := h.shorter
    obtain ⟨k, e, g⟩ := h.run z y d r v N hv hr
    have eq : rev x z = rev w (rev k z) := by rw [e, rev_append]
    rw [eq, List.append_assoc, rev_append]
    refine (g.join (ih (rev k z) (rev (callBits r v q t) y) (by omega))).up ?_
    have b := Nat.mul_le_mul_left (100*N+100) (show w.length+1 ≤ x.length from hw)
    rw [Nat.mul_succ] at b
    omega

theorem doRewind (x z y : Word) (d r : ℕ) :
    Run (C .rewind x z y d r 0 0 0 0)
      (C .rounds (rev z x) [] y d r 0 0 0 0) (3*z.length+3) := by
  induction z generalizing x with
  | nil => simpa using rewindE x y d r
  | cons b z ih =>
    rw [rev_cons, List.length_cons]
    exact ((rewindS x z y d r b).join (ih (b :: x))).up (by omega)

def roundCost (N : ℕ) : ℕ := (100*N+100)*N + (6*N+12)

theorem singleRound {x : Word} {f : ℕ → Word} (h : Rows x 0 f)
    (y : Word) (d r N : ℕ) (hx : x.length ≤ N) (hr : r+1 ≤ 2*N) :
    Run (C .rounds x [] y (d+1) r 0 0 0 0)
      (C .rounds x [] (rev (f (r+1) ++ endRound) y) d (r+1) 0 0 0 0)
      (roundCost N) := by
  have a := h.run [] y d (r+1) N (by omega) hr
  have b := doRewind [] (rev x []) (rev (f (r+1) ++ endRound) y) d (r+1)
  have c := ((roundS x y d r).join a).join b
  simp only [rev, List.append_nil, List.reverse_reverse, List.length_reverse] at c
  refine c.up ?_
  unfold roundCost
  have := Nat.mul_le_mul_left (100*N+100) hx
  omega

def blocks (f : ℕ → Word) (r d : ℕ) :=
  (List.range' (r+1) d).flatMap (fun i => f i ++ endRound)

theorem allRounds {x : Word} {f : ℕ → Word} (h : Rows x 0 f)
    (y : Word) (d r N : ℕ) (hx : x.length ≤ N) (hr : r+d ≤ 2*N) :
    Run (C .rounds x [] y d r 0 0 0 0)
      (C .rounds x [] (rev (blocks f r d) y) 0 (r+d) 0 0 0 0)
      (roundCost N * d) := by
  induction d generalizing y r with
  | zero =>
    simp only [blocks, List.range'_zero, List.flatMap_nil, rev_nil, Nat.add_zero, Nat.mul_zero]
    exact idle _
  | succ d ih =>
    have eq : blocks f r (d+1) = (f (r+1) ++ endRound) ++ blocks f (r+1) d := by
      simp only [blocks, List.range'_succ, List.flatMap_cons]
    rw [eq, rev_append, show r+(d+1) = r+1+d by omega, Nat.mul_succ]
    exact ((singleRound h y d r N hx (by omega)).join
      (ih (rev (f (r+1) ++ endRound) y) (r+1) (by omega))).up (by omega)

theorem wipeR (x y : Word) (r : ℕ) :
    Run (C .cleanR x [] y 0 r 0 0 0 0)
      (C .cleanX x [] y 0 0 0 0 0 0) (3*r+3) := by
  induction r with
  | zero => exact cleanRE x y
  | succ r ih => exact ((cleanRS x y r).join ih).up (by omega)

theorem wipeX (x y : Word) :
    Run (C .cleanX x [] y 0 0 0 0 0 0)
      (C .output [] [] y 0 0 0 0 0 0) (3*x.length+3) := by
  induction x with
  | nil => exact cleanXE y
  | cons b x ih =>
    rw [List.length_cons]
    exact ((cleanXS x y b).join ih).up (by omega)

theorem reverseOut (x y : Word) :
    Run (C .output x [] y 0 0 0 0 0 0) (doneC (rev y x)) 3 := by
  induction y generalizing x with
  | nil => exact outE x
  | cons b y ih =>
    rw [rev_cons]
    exact (outS x y b).join (ih (b :: x))

theorem finish (x y : Word) (r : ℕ) :
    Run (C .rounds x [] (rev y []) 0 r 0 0 0 0)
      (doneC y) (3*r+3*x.length+12) := by
  have g := reverseOut [] (rev y [])
  rw [show rev (rev y []) [] = y by simp [rev]] at g
  exact ((((roundE x (rev y []) r).join (wipeR x (rev y []) r)).join
    (wipeX x (rev y []))).join g).up (by omega)

def timeBound : Polynomial ℕ :=
  let X := Polynomial.X (R := ℕ)
  ((100*X+100)*X + (6*X+12)) * (2*X) + (30*X+24)

theorem bound_eval (n : ℕ) :
    timeBound.eval n = roundCost n * (2*n) + (30*n+24) := by
  simp only [timeBound, roundCost, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat]

def Computes (x y : Word) : Prop :=
  Run (C .pack x [] [] 0 0 0 0 0 0) (doneC y) (timeBound.eval x.length)

theorem execute {x l w p i : Word} {n D : ℕ} {f : ℕ → Word}
    (hn : Field (strip x) n l p) (hd : Field l D w i) (h : Rows w 0 f) :
    Computes x (blocks f 0 (2*D)) := by
  have h₀ := strip_len x
  have h₁ := hn.bounds.1
  have h₂ := hd.bounds.1
  have hg : 2*D ≤ 2*x.length := by omega
  have a := ((preprocess x).join hn.skip).join (hd.depthRun 0)
  rw [Nat.zero_add] at a
  have b := allRounds h [] (2*D) 0 x.length (by omega) (by omega)
  simp only [Nat.zero_add] at b
  unfold Computes
  rw [bound_eval]
  refine ((a.join b).join (finish w (blocks f 0 (2*D)) (2*D))).up ?_
  have := Nat.mul_le_mul_left (roundCost x.length) hg
  omega

theorem total (x : Word) : ∃ y, Computes x y := by
  obtain ⟨n, l, p, hn⟩ := splitField (strip x)
  obtain ⟨D, w, i, hd⟩ := splitField l
  obtain ⟨f, h⟩ := parseRows w 0
  exact ⟨_, execute hn hd h⟩

def encoder (x : Word) : Word := Classical.choose (total x)

theorem done_unique {a : Option Config} {i j : ℕ} {x y : Word}
    (e : advance^[i] a = some (doneC x)) (f : advance^[j] a = some (doneC y))
    (h : i ≤ j) : x = y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, Function.iterate_add_apply, e] at f
  cases m with
  | zero =>
    have eq : doneC x = doneC y := Option.some.inj f
    exact congrArg (fun c : Config => c.stk .X) eq
  | succ m =>
    have hn : advance none = none := rfl
    rw [Function.iterate_succ_apply, show advance (some (doneC x)) = none by rfl,
      Function.iterate_fixed hn] at f
    contradiction

theorem result {x y : Word} (h : Computes x y) : encoder x = y := by
  have g : Computes x (encoder x) := Classical.choose_spec (total x)
  obtain ⟨i, e, _⟩ := g
  obtain ⟨j, f, _⟩ := h
  rcases le_total i j with hij | hji
  · exact done_unique e f hij
  · exact (done_unique f e hji).symm

theorem initial (x : Word) :
    (initList machine x : Config) = C .pack x [] [] 0 0 0 0 0 0 := by
  apply cfgEq
  · rfl
  · rfl
  · intro k
    cases k <;> rfl

theorem terminal (y : Word) :
    (haltList machine y : Config) = doneC y := by
  apply cfgEq
  · rfl
  · rfl
  · intro k
    cases k <;> rfl

theorem timed (x : Word) :
    Nonempty (TM2OutputsInTime machine x (some (encoder x)) (timeBound.eval x.length)) := by
  have g : Computes x (encoder x) := Classical.choose_spec (total x)
  obtain ⟨i, e, h⟩ := g
  refine ⟨{ steps := i, evals_in_steps := ?_, steps_le_m := ?_ }⟩
  · change advance^[i] (some (initList machine x)) = some (haltList machine (encoder x))
    rw [initial, terminal]
    exact e
  · change i + 0 ≤ timeBound.eval x.length + 0 at h
    exact h

def certificate : TM2ComputableInPolyTime
    (id : Word → Word) (id : Word → Word) encoder where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := timeBound
  outputsFun x := by
    have h : TM2OutputsInTime machine x (some (encoder x))
        (timeBound.eval x.length) := Classical.choice (timed x)
    simpa using h

theorem poly : PolyTimeFun encoder := by
  refine ⟨certificate, ?_⟩
  intro k
  exact inferInstanceAs (Finite Bool)

-- Relate the parser to the public encodings.
def compact (n : ℕ) : Word := un n ++ [false]

theorem stripUnary (n : ℕ) (x : Word) :
    strip (unary n ++ x) = compact n ++ strip x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : unary (n+1) = true :: true :: unary n := by
      simp [unary, List.replicate_succ, digit]
    rw [e]
    change true :: strip (unary n ++ x) = true :: (compact n ++ strip x)
    rw [ih]

theorem canonical (n : ℕ) (x : Word) :
    Field (compact n ++ x) n x (compact n) := by
  induction n with
  | zero => exact .stop x
  | succ n ih => exact .more ih

theorem compact_ne (n : ℕ) (x : Word) : compact n ++ x ≠ [] := by
  cases n <;> simp [compact, un]

section
variable {n : ℕ} (q : Fin n → Fin n) (a b : Fin n → ℕ)

def raw (vs : List (Fin n)) : Word :=
  (vs.map fun v => unary (q v).val ++ unary (a v) ++ unary (b v)).flatten

def wanted (vs : List (Fin n)) (r : ℕ) : Word :=
  ((vs.filter fun v => decide (2*a v - b v = r)).map
    fun v => ((q v).val, v.val)).flatMap fun c => encodeNat c.1 ++ encodeNat c.2

theorem raw_cons (v : Fin n) (vs : List (Fin n)) :
    strip (raw q a b (v :: vs)) =
      compact (q v).val ++ (compact (a v) ++ (compact (b v) ++ strip (raw q a b vs))) := by
  simp only [raw, List.map_cons, List.flatten_cons, List.append_assoc, stripUnary]

theorem wanted_cons (v : Fin n) (vs : List (Fin n)) :
    wanted q a b (v :: vs) =
      fun r => callBits r v.val (q v).val (2*a v-b v) ++ wanted q a b vs r := by
  funext r
  by_cases h : 2*a v-b v = r <;> simp [wanted, callBits, h]

theorem validRows (vs : List (Fin n)) (k : ℕ)
    (hk : vs.map Fin.val = List.range' k vs.length) :
    Rows (strip (raw q a b vs)) k (wanted q a b vs) := by
  induction vs generalizing k with
  | nil => exact .nil k
  | cons v vs ih =>
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hk
    obtain ⟨e, h⟩ := hk
    subst k
    rw [raw_cons, wanted_cons]
    refine Rows.cons (w := strip (raw q a b vs)) (q := (q v).val) (t := 2*a v-b v)
      (f := wanted q a b vs) ?_ (ih (v.val+1) h)
    exact ⟨compact_ne _ _, a v, b v, _, _, _, _, _,
      canonical _ _, canonical _ _, canonical _ _, rfl⟩

theorem validInput (D : ℕ) :
    encoder (unary n ++ unary D ++
      (List.ofFn fun v => unary (q v).val ++ unary (a v) ++ unary (b v)).flatten) =
    encodeSchedule ((List.range' 1 (2 * D)).map fun r =>
      ((List.finRange n).filter fun v => decide (2 * a v - b v = r)).map
        fun v => ((q v).val, v.val)) := by
  have hv : (List.finRange n).map Fin.val = List.range' 0 (List.finRange n).length := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  have rows := validRows q a b (List.finRange n) 0 hv
  let w := raw q a b (List.finRange n)
  have head : Field (strip (unary n ++ unary D ++ w)) n
      (compact D ++ strip w) (compact n) := by
    rw [List.append_assoc, stripUnary, stripUnary]
    exact canonical _ _
  have h := result (execute head (canonical D (strip w)) rows)
  rw [List.ofFn_eq_map, encodeSchedule, List.flatMap_map]
  exact h

end

theorem solved : OMA.R_e_telephone_broadcast_approx_R1.H2 := by
  refine ⟨encoder, poly, ?_⟩
  intro n D q a b
  exact validInput q a b D

end
end BroadcastEncoder

theorem OMA.solution : OMA.R_e_telephone_broadcast_approx_R1.H2 := by
  exact BroadcastEncoder.solved
