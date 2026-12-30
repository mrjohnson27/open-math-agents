import OMAReductions.R_bb25_3rb1lb_R1
import Mathlib.Tactic.SplitIfs

-- Step bb25-3rb1lb.R1.H2 of BB(2,5): state B never reads a 2 just right of a pair 3 1.
-- Credit: @Pampasgras

/-!
Every time the head is back at the left end, the tape right of it is a word over {1, 2, 4} that is coded as a stream of letters
(`Tok`). One turn of the machine reads the stream from left to right and writes the next one; the pattern of `H2` can only
appear when the reader gets stuck. The proof is a certificate checked by the kernel:
* `tab` is a finite automaton with 166 states on streams, together with all configurations (state of the input, reader with
  numbers exact below 8 and by parity from 8 on, state of the output) that can occur while an accepted stream is read;
* `cl`: from every accepted stream the reader is never stuck and what it writes is accepted again;
* `s0_acc`: the stream of the real run after the first turn is accepted.
So every stream of the run is accepted, for ever, and state `B` never reads a `2` just right of a pair `3 1`.
The automaton was found by computing the smallest set of streams that is closed under a turn, with the last three events
(gaps up to 4 pairs) as memory, and was then made smaller by merging states.
-/

namespace BB31

/-- Letters of a stream. For a word `W` that is empty or starts with 4, one call `f_B(W)` gives
* `p m`   : exit A, word `2 X`, where `1 X = 1^m W'`      (p 1 = `a`, p 3 = `b`)
* `h m`   : exit A, word `1^m W'`
* `B m`   : exit B, word `1^m W'`                          (B letter, next cell is a 4 or the end)
* `C m y` : exit B, word `1^m 2 X`, where `1 X = 1^y W'`   (B letter together with the `h_y` behind it)
and `W'` (empty or starting with 4) carries the rest of the stream. The empty stream is the empty word. -/
inductive Tok where
  | p (m : ℕ) | h (m : ℕ) | B (m : ℕ) | C (m y : ℕ)
  deriving DecidableEq, Repr

open Tok

/-- Unfold the end of a stream: the empty word reads as one more `a`. -/
def pad : List Tok → List Tok
  | [] => [p 1]
  | s => s

/-- State B enters `1^k W` (`W` with stream `s`): the result as a stream. -/
def eat (k : ℕ) (s : List Tok) : Option (List Tok) :=
  match pad s with
  | p y :: t => if k % 2 = 1 then some (C k y :: t) else none
  | h m :: t => if k % 2 = 1 then some (B (k + m) :: t) else some (h (k + m) :: t)
  | B m :: t => if k % 2 = 1 then some (h (k + m) :: t) else some (B (k + m) :: t)
  | C m y :: t => if k % 2 = 1 then none else some (C (k + m) y :: t)
  | [] => none

/-- The cell 4 has become a 1; state B reads `1^q W`, and what comes back is read once more. -/
def cmb (q : ℕ) (s : List Tok) : Option (List Tok) :=
  match pad s with
  | p m :: t => if q % 2 = 1 then some (h (q + 1 + m) :: t) else none
  | h m :: t => if q % 2 = 1 then eat (q + 1 + m) t else none
  | B m :: t => if q % 2 = 1 then none else eat (q + 1 + m) t
  | C m y :: t => if q % 2 = 1 then none else
      some ((if (q + m) % 2 = 1 then h (q + 1 + m + y) else B (q + 1 + m + y)) :: t)
  | [] => none

/-- State B comes back over `2^c` with the word `1^i W`, `W` with stream `s`. -/
def fin (c i : ℕ) (s : List Tok) : Option (List Tok) :=
  if c % 2 = 0 then some (p (c + i + 1) :: s) else cmb (c + i) s

/-- What the reader is doing inside a block (state A enters the part right of `c` twos):
`Z c K` : `1^K u`, `u` with stream `s`;  `H c L y` : `1^L 2 X`, `1 X = 1^y u`, `u` with stream `s`. -/
inductive Job where
  | Z (c K : ℕ) | H (c L y : ℕ)

open Job

/-- `Out j s t`: job `j` on the stream `s` gives the stream `t`. In particular `Out (Z 0 n) s t` says:
if `u` has stream `s`, then `4 1^n u` has stream `t`. (n even = E(n), n odd = O(n).) -/
inductive Out : Job → List Tok → List Tok → Prop where
  | nil {j t} : Out j [p 1] t → Out j [] t
  -- K = n + 1 odd
  | op {c n y s t} : n % 2 = 0 → Out (H (c + 1) n y) s t → Out (Z c (n + 1)) (p y :: s) t
  | oh {c n z s t} : n % 2 = 0 → Out (Z (c + 1) (n + z)) s t → Out (Z c (n + 1)) (h z :: s) t
  | oB {c n m s t t'} : n % 2 = 0 → Out (Z 0 (n + m)) s t' → fin c 0 t' = some t → Out (Z c (n + 1)) (B m :: s) t
  | oC {c n m y s t t'} : n % 2 = 0 → Out (H 0 (n + m) y) s t' → fin c 0 t' = some t → Out (Z c (n + 1)) (C m y :: s) t
  -- K = n + 1 even
  | ep {c n y s t t'} : n % 2 = 1 → Out (H 0 n y) s t' → fin c 0 t' = some t → Out (Z c (n + 1)) (p y :: s) t
  | eh {c n z s t t'} : n % 2 = 1 → Out (Z 0 (n + z)) s t' → fin c 0 t' = some t → Out (Z c (n + 1)) (h z :: s) t
  | eB {c n m s t} : n % 2 = 1 → Out (Z (c + 1) (n + m)) s t → Out (Z c (n + 1)) (B m :: s) t
  | eC {c n m y s t} : n % 2 = 1 → Out (H (c + 1) (n + m) y) s t → Out (Z c (n + 1)) (C m y :: s) t
  -- half a letter `p y` read
  | h0 {c y s t} : fin c y s = some t → Out (H c 0 y) s t
  | ho {c n y s t} : n % 2 = 0 → Out (Z (c + 1) (n + y)) s t → Out (H c (n + 1) y) s t
  | he {c n y s t t'} : n % 2 = 1 → Out (Z 0 (n + y)) s t' → fin c 0 t' = some t → Out (H c (n + 1) y) s t

/-- One turn at the left end. The normal turn is `Out (Z 0 2) s (p 1 :: s') → Turn (p 1 :: s) (p 1 :: s')`. -/
inductive Turn : List Tok → List Tok → Prop where
  | p {m s t} : Out (Z 0 (m + 1)) s t → Turn (p m :: s) t
  | B {m s t} : Out (Z 0 (m + 2)) s t → Turn (B m :: s) t
  | C {m y s t} : Out (H 0 (m + 2) y) s t → Turn (C m y :: s) t
  | h {m s t} : cmb m s = some t → Turn (h m :: s) t
  | hp {m y s t} : m % 2 = 0 → Out (H 0 (m + 1) y) s t → Turn (h m :: p y :: s) t
  | hh {m z s t} : m % 2 = 0 → Out (Z 0 (m + z + 1)) s t → Turn (h m :: h z :: s) t
  | hB {m z s t} : m % 2 = 1 → Out (Z 0 (m + z + 1)) s t → Turn (h m :: B z :: s) t
  | hC {m z y s t} : m % 2 = 1 → Out (H 0 (m + z + 1) y) s t → Turn (h m :: C z y :: s) t
  | hn {m t} : Turn [h m, p 1] t → Turn [h m] t

/-- Executable form of `Out` (fuel `f`). -/
def out : ℕ → Job → List Tok → Option (List Tok)
  | 0, _, _ => none
  | _ + 1, Z _ 0, _ => none
  | f + 1, Z c (n + 1), s =>
    if n % 2 = 0 then
      match pad s with
      | p y :: s => out f (H (c + 1) n y) s
      | h z :: s => out f (Z (c + 1) (n + z)) s
      | B m :: s => (out f (Z 0 (n + m)) s).bind (fin c 0)
      | C m y :: s => (out f (H 0 (n + m) y) s).bind (fin c 0)
      | [] => none
    else
      match pad s with
      | p y :: s => (out f (H 0 n y) s).bind (fin c 0)
      | h z :: s => (out f (Z 0 (n + z)) s).bind (fin c 0)
      | B m :: s => out f (Z (c + 1) (n + m)) s
      | C m y :: s => out f (H (c + 1) (n + m) y) s
      | [] => none
  | _ + 1, H c 0 y, s => fin c y s
  | f + 1, H c (n + 1) y, s =>
    if n % 2 = 0 then out f (Z (c + 1) (n + y)) s else (out f (Z 0 (n + y)) s).bind (fin c 0)

/-- Executable form of `Turn` (fuel `f`). -/
def turn (f : ℕ) : List Tok → Option (List Tok)
  | p m :: s => out f (Z 0 (m + 1)) s
  | B m :: s => out f (Z 0 (m + 2)) s
  | C m y :: s => out f (H 0 (m + 2) y) s
  | h m :: s =>
    match pad s with
    | p y :: s' => if m % 2 = 0 then out f (H 0 (m + 1) y) s' else cmb m s
    | h z :: s' => if m % 2 = 0 then out f (Z 0 (m + z + 1)) s' else cmb m s
    | B z :: s' => if m % 2 = 1 then out f (Z 0 (m + z + 1)) s' else cmb m s
    | C z y :: s' => if m % 2 = 1 then out f (H 0 (m + z + 1) y) s' else cmb m s
    | [] => none
  | [] => none

def turns (f : ℕ) : ℕ → List Tok → Option (List Tok)
  | 0, s => some s
  | n + 1, s => (turn f s).bind (turns f n)

/-! ## Semantics -/
open OMA.S_bb25_3rb1lb
open Tok Job

abbrev Wd := List Symbol

def flip : State → State
  | .A => .B
  | .B => .A

/-- Outcome of a call: `bad` = a halt or the pattern `3 [A 1]` inside the call
(or a case that is never needed), `warn` = the pattern occurs if the
cell left of the word is a 3, `ret e v` = the call comes back in state `e` with word `v`. -/
inductive Res where
  | bad | warn | ret (e : State) (v : Wd)

open Res

inductive Ev : State → Wd → Res → Prop where
  | s0 {s u} : Ev s (.s0 :: u) bad
  | s3 {s u} : Ev s (.s3 :: u) bad
  | Bnil : Ev .B [] (ret .A [.s2])
  | Anil : Ev .A [] bad
  | B2 {u} : Ev .B (.s2 :: u) (ret .A (.s1 :: u))
  | A2 {u} : Ev .A (.s2 :: u) (ret .B (.s1 :: u))
  | A4 {u} : Ev .A (.s4 :: u) bad
  | B1x {u} : Ev .B u bad → Ev .B (.s1 :: u) bad
  | B1 {u e v} : Ev .B u (ret e v) → Ev .B (.s1 :: u) (ret (flip e) (.s1 :: v))
  | A1x {u} : Ev .B u bad → Ev .A (.s1 :: u) bad
  | A1w {u} : Ev .B u warn → Ev .A (.s1 :: u) bad
  | A1B {u v} : Ev .B u (ret .B v) → Ev .A (.s1 :: u) (ret .B (.s4 :: v))
  | A1Ax {u v} : Ev .B u (ret .A v) → Ev .A v bad → Ev .A (.s1 :: u) bad
  | A1A {u v e w} : Ev .B u (ret .A v) → Ev .A v (ret e w) → Ev .A (.s1 :: u) (ret (flip e) (.s1 :: w))
  | B4x {u} : Ev .A u bad → Ev .B (.s4 :: u) bad
  | B4B {u v} : Ev .A u (ret .B v) → Ev .B (.s4 :: u) (ret .A (.s2 :: v))
  | B4Ax {u v} : Ev .A u (ret .A v) → Ev .B v bad → Ev .B (.s4 :: u) bad
  | B4Aw {u v w} : Ev .A u (ret .A v) → Ev .B v (ret .A w) → Ev .B (.s4 :: u) warn
  | B4Ay {u v Y w} : Ev .A u (ret .A v) → Ev .B v (ret Y w) → Ev Y (.s1 :: w) bad → Ev .B (.s4 :: u) bad
  | B4A {u v Y w e z} : Ev .A u (ret .A v) → Ev .B v (ret Y w) → Ev Y (.s1 :: w) (ret e z) →
      Ev .B (.s4 :: u) (ret e z)

def wp (s : State) (w : Wd) (Q : State → Wd → Prop) : Prop :=
  ¬ Ev s w bad ∧ ∀ e v, Ev s w (ret e v) → Q e v

theorem wp.mono {s w} {Q R : State → Wd → Prop} (h : wp s w Q) (hQ : ∀ e v, Q e v → R e v) : wp s w R :=
  ⟨h.1, fun e v he => hQ e v (h.2 e v he)⟩

theorem wp_B2 {u Q} (h : Q .A (.s1 :: u)) : wp .B (.s2 :: u) Q :=
  ⟨fun h' => (by cases h'), fun e v he => (by cases he; exact h)⟩

theorem wp_A2 {u Q} (h : Q .B (.s1 :: u)) : wp .A (.s2 :: u) Q :=
  ⟨fun h' => (by cases h'), fun e v he => (by cases he; exact h)⟩

theorem wp_B1 {u Q} (h : wp .B u fun e v => Q (flip e) (.s1 :: v)) : wp .B (.s1 :: u) Q :=
  ⟨by intro h'; cases h' with | B1x h' => exact h.1 h',
   by intro e v he; cases he with | B1 he => exact h.2 _ _ he⟩

theorem wp_A1 {u Q} (hw : ¬ Ev .B u warn) (h : wp .B u fun e v => match e with
      | .B => Q .B (.s4 :: v)
      | .A => wp .A v fun e w => Q (flip e) (.s1 :: w)) : wp .A (.s1 :: u) Q := by
  refine ⟨fun h' => ?_, fun e v he => ?_⟩
  · cases h' with
    | A1x h' => exact h.1 h'
    | A1w h' => exact hw h'
    | A1Ax h1 h2 => exact (h.2 _ _ h1).1 h2
  · cases he with
    | A1B h1 => exact h.2 _ _ h1
    | A1A h1 h2 => exact (h.2 _ _ h1).2 _ _ h2

theorem wp_B4 {u Q} (h : wp .A u fun e v => match e with
      | .B => Q .A (.s2 :: v)
      | .A => wp .B v fun Y w => Y = .B ∧ wp .B (.s1 :: w) Q) :
    ¬ Ev .B (.s4 :: u) warn ∧ wp .B (.s4 :: u) Q := by
  refine ⟨fun h' => ?_, fun h' => ?_, fun e v he => ?_⟩
  · cases h' with | B4Aw h1 h2 => exact State.noConfusion ((h.2 _ _ h1).2 _ _ h2).1
  · cases h' with
    | B4x h' => exact h.1 h'
    | B4Ax h1 h2 => exact (h.2 _ _ h1).1 h2
    | B4Ay h1 h2 h3 =>
      obtain ⟨rfl, h4⟩ := (h.2 _ _ h1).2 _ _ h2
      exact h4.1 h3
  · cases he with
    | B4B h1 => exact h.2 _ _ h1
    | B4A h1 h2 h3 =>
      obtain ⟨rfl, h4⟩ := (h.2 _ _ h1).2 _ _ h2
      exact h4.2 _ _ h3

/-- `n` ones. -/
abbrev I (n : ℕ) : Wd := List.replicate n .s1

theorem I_add (m n : ℕ) (w : Wd) : I (m + n) ++ w = I m ++ (I n ++ w) := by
  rw [← List.append_assoc, List.replicate_append_replicate]

theorem I_succ (n : ℕ) (w : Wd) : I (n + 1) ++ w = .s1 :: (I n ++ w) := rfl

theorem I_comm (n : ℕ) (w : Wd) : I n ++ .s1 :: w = I (n + 1) ++ w := by
  rw [I_add n 1]; rfl

/-- The state after passing back over `n` twos. -/
def fl : ℕ → State → State
  | 0, e => e
  | n + 1, e => fl n (flip e)

theorem fl_parity : ∀ n e, fl n e = if n % 2 = 0 then e else flip e
  | 0, _ => rfl
  | n + 1, e => by
    rw [fl, fl_parity n]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]; cases e <;> rfl

theorem fl_even {n} (h : n % 2 = 0) (e) : fl n e = e := by rw [fl_parity, if_pos h]
theorem fl_odd {n} (h : n % 2 = 1) (e) : fl n e = flip e := by rw [fl_parity, if_neg (by omega)]

theorem wp_BI : ∀ {n u Q}, wp .B u (fun e v => Q (fl n e) (I n ++ v)) → wp .B (I n ++ u) Q
  | 0, _, _, hq => hq
  | n + 1, u, Q, hq => wp_B1 (wp_BI (n := n) (Q := fun e v => Q (flip e) (.s1 :: v)) (hq.mono fun e v hq => by
      have : flip (fl n e) = fl (n + 1) e := by
        rw [fl, fl_parity, fl_parity]; split_ifs <;> rfl
      rw [this]; exact hq))

/-! ### Streams of words -/

def T4 (w : Wd) : Prop := w = [] ∨ ∃ u, w = .s4 :: u

/-- The result `(e, v)` of a call matches the letter, `W` is the rest. -/
def TRes : Tok → State → Wd → Wd → Prop
  | p m, e, v, W => e = .A ∧ ∃ X, v = .s2 :: X ∧ .s1 :: X = I m ++ W
  | h m, e, v, W => e = .A ∧ v = I m ++ W
  | B m, e, v, W => e = .B ∧ v = I m ++ W
  | C m y, e, v, W => e = .B ∧ ∃ X, v = I m ++ .s2 :: X ∧ .s1 :: X = I y ++ W

/-- `W` has the stream `s`. -/
def Str : List Tok → Wd → Prop
  | [], W => W = []
  | τ :: t, W => T4 W ∧ ¬ Ev .B W warn ∧ wp .B W fun e v => ∃ W', TRes τ e v W' ∧ Str t W'

/-- A result `(e, v)` is described by the stream `t` (first letter and rest). -/
def Hd : List Tok → State → Wd → Prop
  | [], _, _ => False
  | τ :: t, e, v => ∃ W, TRes τ e v W ∧ Str t W

theorem Str.T4 {s W} (h : Str s W) : T4 W := by
  cases s with
  | nil => exact .inl h
  | cons τ t => exact h.1

theorem Str.wp {τ t W} (h : Str (τ :: t) W) : wp .B W (Hd (τ :: t)) := h.2.2

theorem Str_pad {s W} (h : Str s W) : Str (pad s) W := by
  cases s with
  | cons τ t => exact h
  | nil =>
    obtain rfl : W = [] := h
    exact ⟨.inl rfl, fun h' => (by cases h'), fun h' => (by cases h'), fun e v he => (by
      cases he; exact ⟨[], ⟨rfl, [], rfl, rfl⟩, rfl⟩)⟩

theorem Str.nowarn {s W} (h : Str s W) : ¬ Ev .B W warn := by
  have := Str_pad h
  cases s with
  | nil => exact this.2.1
  | cons τ t => exact this.2.1

/-! ### Soundness of `eat`, `cmb`, `fin` -/

theorem Hd.mk {τ t e v W} (h1 : TRes τ e v W) (h2 : Str t W) : Hd (τ :: t) e v := ⟨W, h1, h2⟩

theorem pad_cons {s} : ∃ τ t, pad s = τ :: t := by
  cases s with
  | nil => exact ⟨_, _, rfl⟩
  | cons τ t => exact ⟨_, _, rfl⟩

theorem eat_sound {k s t W} (he : eat k s = some t) (hs : Str s W) : wp .B (I k ++ W) (Hd t) := by
  have hp := Str_pad hs
  obtain ⟨τ, s', hs'⟩ := pad_cons (s := s)
  rw [hs'] at hp
  refine wp_BI (hp.wp.mono ?_)
  rintro e v ⟨W', hr, hW⟩
  unfold eat at he
  rw [hs'] at he
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [fl_even hk]
    cases τ with
    | p y => simp [hk] at he
    | h m =>
      obtain rfl : _ = t := by simpa [hk] using he
      obtain ⟨rfl, rfl⟩ := hr
      exact .mk ⟨rfl, (I_add ..).symm⟩ hW
    | B m =>
      obtain rfl : _ = t := by simpa [hk] using he
      obtain ⟨rfl, rfl⟩ := hr
      exact .mk ⟨rfl, (I_add ..).symm⟩ hW
    | C m y =>
      obtain rfl : _ = t := by simpa [hk] using he
      obtain ⟨rfl, X, rfl, hX⟩ := hr
      exact .mk ⟨rfl, X, (I_add ..).symm, hX⟩ hW
  · rw [fl_odd hk]
    cases τ with
    | p y =>
      obtain rfl : _ = t := by simpa [hk] using he
      obtain ⟨rfl, X, rfl, hX⟩ := hr
      exact .mk ⟨rfl, X, rfl, hX⟩ hW
    | h m =>
      obtain rfl : _ = t := by simpa [hk] using he
      obtain ⟨rfl, rfl⟩ := hr
      exact .mk ⟨rfl, (I_add ..).symm⟩ hW
    | B m =>
      obtain rfl : _ = t := by simpa [hk] using he
      obtain ⟨rfl, rfl⟩ := hr
      exact .mk ⟨rfl, (I_add ..).symm⟩ hW
    | C m y => simp [hk] at he

/-- State B enters `1^k 2 X`. -/
theorem wp_half {k X y W Q} (hX : .s1 :: X = I y ++ W) (h : Q (fl k .A) (I (k + y) ++ W)) :
    wp .B (I k ++ .s2 :: X) Q :=
  wp_BI (wp_B2 (by rw [hX, ← I_add]; exact h))

theorem cmb_sound {q s t W} (he : cmb q s = some t) (hs : Str s W) :
    wp .B (I q ++ W) fun Y w => Y = .B ∧ wp .B (.s1 :: w) (Hd t) := by
  have hp := Str_pad hs
  obtain ⟨τ, s', hs'⟩ := pad_cons (s := s)
  rw [hs'] at hp
  refine wp_BI (hp.wp.mono ?_)
  rintro e v ⟨W', hr, hW⟩
  unfold cmb at he
  rw [hs'] at he
  have e1 : ∀ m w, Symbol.s1 :: (I q ++ (I m ++ w)) = I (q + 1 + m) ++ w := by
    intro m w; rw [I_add (q + 1) m, I_succ]
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · rw [fl_even hq]
    cases τ with
    | p y => simp [hq] at he
    | h m => simp [hq] at he
    | B m =>
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨rfl, ?_⟩
      rw [e1]
      exact eat_sound (by simpa [hq] using he) hW
    | C m y =>
      obtain ⟨rfl, X, rfl, hX⟩ := hr
      refine ⟨rfl, ?_⟩
      rw [e1]
      refine wp_half hX ?_
      rcases Nat.mod_two_eq_zero_or_one (q + m) with hm | hm
      · obtain rfl : _ = t := by simpa [hq, hm] using he
        rw [fl_odd (by omega)]
        exact .mk ⟨rfl, rfl⟩ hW
      · obtain rfl : _ = t := by simpa [hq, hm] using he
        rw [fl_even (by omega)]
        exact .mk ⟨rfl, rfl⟩ hW
  · rw [fl_odd hq]
    cases τ with
    | p y =>
      obtain rfl : _ = t := by simpa [hq] using he
      obtain ⟨rfl, X, rfl, hX⟩ := hr
      refine ⟨rfl, ?_⟩
      have := wp_half (k := q + 1) (Q := Hd (h (q + 1 + y) :: s')) hX
        (by rw [fl_even (by omega)]; exact .mk ⟨rfl, rfl⟩ hW)
      exact this
    | h m =>
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨rfl, ?_⟩
      rw [e1]
      exact eat_sound (by simpa [hq] using he) hW
    | B m => simp [hq] at he
    | C m y => simp [hq] at he

/-- A call inside a block `4 ...` comes back in state `e` with word `v` onto `2^c 0`; the result has stream `t`. -/
def Fw (c : ℕ) (t : List Tok) (e : State) (v : Wd) : Prop :=
  match fl c e with
  | .B => Hd t .A (.s2 :: (I c ++ v))
  | .A => wp .B (I c ++ v) fun Y w => Y = .B ∧ wp .B (.s1 :: w) (Hd t)

theorem Fw_succ {c : ℕ} {t : List Tok} {e : State} {v : Wd} : Fw (c + 1) t e v = Fw c t (flip e) (.s1 :: v) := by
  unfold Fw
  rw [I_comm]
  rfl

theorem fin_sound {c i s t W} (he : fin c i s = some t) (hs : Str s W) : Fw c t .B (I i ++ W) := by
  unfold fin at he
  unfold Fw
  split_ifs at he with hc
  · rw [fl_even hc]
    obtain rfl : _ = t := by simpa using he
    exact .mk ⟨rfl, _, rfl, by rw [← I_add]; rfl⟩ hs
  · rw [fl_odd (by omega)]
    show wp .B (I c ++ (I i ++ W)) _
    rw [← I_add]
    exact cmb_sound he hs

/-! ### Soundness of one job -/

theorem wp_A1' {c u t} (hw : ¬ Ev .B u warn) (h : wp .B u fun e v => match e with
      | .B => Fw c t .B (.s4 :: v)
      | .A => wp .A v (Fw (c + 1) t)) : wp .A (.s1 :: u) (Fw c t) :=
  wp_A1 hw (h.mono fun e v h => by
    cases e with
    | B => exact h
    | A => exact h.mono fun e v h => by rw [← Fw_succ]; exact h)

theorem nowarn_I {n u} (h : ¬ Ev .B u warn) : ¬ Ev .B (I n ++ u) warn := by
  cases n with
  | zero => exact h
  | succ n => intro h'; cases h'

theorem nowarn_half {n X} : ¬ Ev .B (I n ++ .s2 :: X) warn := nowarn_I (fun h => by cases h)

theorem block {t v} (h : wp .A v (Fw 0 t)) : ¬ Ev .B (.s4 :: v) warn ∧ wp .B (.s4 :: v) (Hd t) :=
  wp_B4 (h.mono fun e v h => by cases e <;> exact h)

theorem fin_ne {c i s t} (h : fin c i s = some t) : t ≠ [] := by
  rintro rfl
  unfold fin cmb eat at h
  split_ifs at h
  repeat' split at h
  all_goals simp at h

theorem block_Str {t v} (ht : t ≠ []) (h : wp .A v (Fw 0 t)) : Str t (.s4 :: v) := by
  cases t with
  | nil => exact absurd rfl ht
  | cons τ t => exact ⟨.inr ⟨_, rfl⟩, block h⟩

def Sem : Job → List Tok → List Tok → Prop
  | Z c K, s, t => ∀ u, Str s u → wp .A (I K ++ u) (Fw c t)
  | H c L y, s, t => ∀ u X, Str s u → .s1 :: X = I y ++ u → wp .A (I L ++ .s2 :: X) (Fw c t)

theorem out_sound {j s t} (h : Out j s t) : t ≠ [] ∧ Sem j s t := by
  -- reading one letter behind `1^(n+1)`
  have rd : ∀ {c n τ s t u}, Str (τ :: s) u → (∀ e v u', TRes τ e v u' → Str s u' → match fl n e with
      | .B => Fw c t .B (.s4 :: (I n ++ v))
      | .A => wp .A (I n ++ v) (Fw (c + 1) t)) → wp .A (I (n + 1) ++ u) (Fw c t) := by
    intro c n τ s t u hu hk
    refine wp_A1' (nowarn_I hu.nowarn) (wp_BI (hu.wp.mono ?_))
    rintro e v ⟨u', h1, h2⟩
    exact hk e v u' h1 h2
  have half : ∀ {c n X y u t}, .s1 :: X = I y ++ u → (match fl n .A with
      | .B => Fw c t .B (.s4 :: (I (n + y) ++ u))
      | .A => wp .A (I (n + y) ++ u) (Fw (c + 1) t)) → wp .A (I (n + 1) ++ .s2 :: X) (Fw c t) := by
    intro c n X y u t hX hk
    exact wp_A1' nowarn_half (wp_half hX hk)
  have fin0 : ∀ {c t t' v}, fin c 0 t' = some t → t' ≠ [] ∧ wp .A v (Fw 0 t') → Fw c t .B (.s4 :: v) := by
    intro c t t' v h1 h2
    exact fin_sound (i := 0) h1 (block_Str h2.1 h2.2)
  induction h with
  | @nil j t _ ih =>
    refine ⟨ih.1, ?_⟩
    cases j with
    | Z c K => exact fun u hu => ih.2 u (Str_pad hu)
    | H c L y => exact fun u X hu => ih.2 u X (Str_pad hu)
  | op hn _ ih =>
    refine ⟨ih.1, fun u hu => rd hu ?_⟩
    rintro e v u' ⟨rfl, X, rfl, hX⟩ h2
    rw [fl_even hn]
    exact ih.2 u' X h2 hX
  | oh hn _ ih =>
    refine ⟨ih.1, fun u hu => rd hu ?_⟩
    rintro e v u' ⟨rfl, rfl⟩ h2
    rw [fl_even hn, ← I_add]
    exact ih.2 u' h2
  | oB hn _ hf ih =>
    refine ⟨fin_ne hf, fun u hu => rd hu ?_⟩
    rintro e v u' ⟨rfl, rfl⟩ h2
    rw [fl_even hn, ← I_add]
    exact fin0 hf ⟨ih.1, ih.2 u' h2⟩
  | oC hn _ hf ih =>
    refine ⟨fin_ne hf, fun u hu => rd hu ?_⟩
    rintro e v u' ⟨rfl, X, rfl, hX⟩ h2
    rw [fl_even hn, ← I_add]
    exact fin0 hf ⟨ih.1, ih.2 u' X h2 hX⟩
  | ep hn _ hf ih =>
    refine ⟨fin_ne hf, fun u hu => rd hu ?_⟩
    rintro e v u' ⟨rfl, X, rfl, hX⟩ h2
    rw [fl_odd hn]
    exact fin0 hf ⟨ih.1, ih.2 u' X h2 hX⟩
  | eh hn _ hf ih =>
    refine ⟨fin_ne hf, fun u hu => rd hu ?_⟩
    rintro e v u' ⟨rfl, rfl⟩ h2
    rw [fl_odd hn, ← I_add]
    exact fin0 hf ⟨ih.1, ih.2 u' h2⟩
  | eB hn _ ih =>
    refine ⟨ih.1, fun u hu => rd hu ?_⟩
    rintro e v u' ⟨rfl, rfl⟩ h2
    rw [fl_odd hn, ← I_add]
    exact ih.2 u' h2
  | eC hn _ ih =>
    refine ⟨ih.1, fun u hu => rd hu ?_⟩
    rintro e v u' ⟨rfl, X, rfl, hX⟩ h2
    rw [fl_odd hn, ← I_add]
    exact ih.2 u' X h2 hX
  | h0 hf =>
    refine ⟨fin_ne hf, fun u X hu hX => wp_A2 ?_⟩
    rw [hX]
    exact fin_sound hf hu
  | ho hn _ ih =>
    refine ⟨ih.1, fun u X hu hX => half hX ?_⟩
    rw [fl_even hn]
    exact ih.2 u hu
  | he hn _ hf ih =>
    refine ⟨fin_ne hf, fun u X hu hX => half hX ?_⟩
    rw [fl_odd hn]
    exact fin0 hf ⟨ih.1, ih.2 u hu⟩

/-! ### From calls to the machine -/

/-- Not the pattern `3 [A 1]`, which `H2` runs into one step later. -/
def Gd (c : Cfg) : Prop := ¬ (c.q = .A ∧ c.h = .s1 ∧ c.l.headD .s0 = .s3)

/-- `k` more steps without a halt and without the pattern. -/
def Safe : ℕ → Cfg → Prop
  | 0, _ => True
  | k + 1, c => Gd c ∧ ∃ d, step c = some d ∧ Safe k d

def ent (s : State) (l w : Wd) : Cfg := ⟨s, l, w.headD .s0, w.tail⟩
def ext (e : State) (l w : Wd) : Cfg := ⟨e, l.tail, l.headD .s0, w⟩

/-- From `c` the machine runs safely for `k` steps, or it leaves the part right of `l` before that, with `P`. -/
def Fine (P : State → Wd → Prop) (l : Wd) : ℕ → Cfg → Prop
  | 0, _ => True
  | k + 1, c => Gd c ∧ ∃ d, step c = some d ∧ ((∃ e w, d = ext e l w ∧ P e w) ∨ Fine P l k d)

def Fin' (P : State → Wd → Prop) (l : Wd) (k : ℕ) (c : Cfg) : Prop :=
  (∃ e w, c = ext e l w ∧ P e w) ∨ Fine P l k c

theorem Fine.one {P l k c d} (hg : Gd c) (h : step c = some d) (hk : ∀ j, j < k → Fin' P l j d) : Fine P l k c := by
  cases k with
  | zero => trivial
  | succ k => exact ⟨hg, d, h, hk k (by omega)⟩

theorem Fine.bind {P Q : State → Wd → Prop} {l l' : Wd} : ∀ {k c}, Fine Q l' k c →
    (∀ j e w, j < k → Q e w → Fin' P l j (ext e l' w)) → Fine P l k c := by
  intro k
  induction k with
  | zero => intros; trivial
  | succ k ih =>
    intro c hf hQ
    obtain ⟨hg, d, hd, h2⟩ := hf
    refine ⟨hg, d, hd, ?_⟩
    rcases h2 with ⟨e, w, rfl, hp⟩ | h2
    · exact hQ k e w (by omega) hp
    · exact .inr (ih h2 fun j e w a => hQ j e w (by omega))

theorem Fine.safe {P : State → Wd → Prop} {l : Wd} : ∀ {k c}, Fine P l k c →
    (∀ j e w, j < k → P e w → Safe j (ext e l w)) → Safe k c := by
  intro k
  induction k with
  | zero => intros; trivial
  | succ k ih =>
    intro c hf hQ
    obtain ⟨hg, d, hd, h2⟩ := hf
    refine ⟨hg, d, hd, ?_⟩
    rcases h2 with ⟨e, w, rfl, hp⟩ | h2
    · exact hQ k e w (by omega) hp
    · exact ih h2 fun j e w a => hQ j e w (by omega)

theorem Gd_B {l h r} : Gd ⟨.B, l, h, r⟩ := fun h => State.noConfusion h.1
theorem Gd_ne {q l h r} (hh : h ≠ .s1) : Gd ⟨q, l, h, r⟩ := fun h => hh h.2.1

theorem adeq : ∀ k s w l Q, wp s w Q → (l.headD .s0 = .s3 → s = .B ∧ ¬ Ev .B w warn) →
    Fine Q l k (ent s l w) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k IH =>
  intro s w l Q hq hl
  -- back over a 2
  have back : ∀ {j e v}, Q (flip e) (.s1 :: v) → Fin' Q l j (ext e (.s2 :: l) v) := by
    intro j e v h
    exact .inr (Fine.one (d := ext (flip e) l (.s1 :: v)) (Gd_ne (by simp)) (by cases e <;> rfl)
      fun _ _ => .inl ⟨_, _, rfl, h⟩)
  cases w with
  | nil =>
    cases s with
    | A => exact absurd .Anil hq.1
    | B => exact Fine.one (d := ext .A l [.s2]) Gd_B rfl fun _ _ => .inl ⟨_, _, rfl, hq.2 _ _ .Bnil⟩
  | cons x u =>
    cases x with
    | s0 => exact absurd .s0 hq.1
    | s3 => exact absurd .s3 hq.1
    | s2 =>
      cases s with
      | A => exact Fine.one (d := ext .B l (.s1 :: u)) (Gd_ne (by simp)) rfl fun _ _ => .inl ⟨_, _, rfl, hq.2 _ _ .A2⟩
      | B => exact Fine.one (d := ext .A l (.s1 :: u)) Gd_B rfl fun _ _ => .inl ⟨_, _, rfl, hq.2 _ _ .B2⟩
    | s1 =>
      cases s with
      | B =>
        refine Fine.one (d := ent .B (.s2 :: l) u) Gd_B rfl fun j hj => .inr ?_
        refine (IH j hj .B u _ (fun e v => Ev .B u (ret e v)) ⟨fun h => hq.1 (.B1x h), fun _ _ h => h⟩
          (by simp)).bind fun i e v _ he => back (hq.2 _ _ (.B1 he))
      | A =>
        have hg : Gd (ent .A l (.s1 :: u)) := fun h => State.noConfusion (hl h.2.2).1
        refine Fine.one (d := ent .B (.s3 :: l) u) hg rfl fun j hj => .inr ?_
        refine (IH j hj .B u _ (fun e v => Ev .B u (ret e v)) ⟨fun h => hq.1 (.A1x h), fun _ _ h => h⟩
          (fun _ => ⟨rfl, fun h => hq.1 (.A1w h)⟩)).bind fun i e v hi he => ?_
        cases e with
        | B => exact .inr (Fine.one (d := ext .B l (.s4 :: v)) Gd_B rfl fun _ _ => .inl ⟨_, _, rfl, hq.2 _ _ (.A1B he)⟩)
        | A =>
          refine .inr (Fine.one (d := ent .A (.s2 :: l) v) (Gd_ne (by simp)) rfl fun i' hi' => .inr ?_)
          exact (IH i' (by omega) .A v _ (fun e w => Ev .A v (ret e w)) ⟨fun h => hq.1 (.A1Ax he h), fun _ _ h => h⟩
            (by simp)).bind fun i e w _ hw => back (hq.2 _ _ (.A1A he hw))
    | s4 =>
      cases s with
      | A => exact absurd .A4 hq.1
      | B =>
        refine Fine.one (d := ent .A (.s0 :: l) u) Gd_B rfl fun j hj => .inr ?_
        refine (IH j hj .A u _ (fun e v => Ev .A u (ret e v)) ⟨fun h => hq.1 (.B4x h), fun _ _ h => h⟩
          (by simp)).bind fun i e v hi he => ?_
        cases e with
        | B => exact .inr (Fine.one (d := ext .A l (.s2 :: v)) Gd_B rfl fun _ _ => .inl ⟨_, _, rfl, hq.2 _ _ (.B4B he)⟩)
        | A =>
          refine .inr (Fine.one (d := ent .B (.s1 :: l) v) (Gd_ne (by simp)) rfl fun i' hi' => .inr ?_)
          refine (IH i' (by omega) .B v _ (fun e w => Ev .B v (ret e w)) ⟨fun h => hq.1 (.B4Ax he h), fun _ _ h => h⟩
            (by simp)).bind fun i'' Y w hi'' hw => .inr ?_
          refine IH i'' (by omega) Y (.s1 :: w) l Q ⟨fun h => hq.1 (.B4Ay he hw h), fun _ _ h => hq.2 _ _ (.B4A he hw h)⟩ ?_
          intro h3
          have := (hl h3).2
          cases Y with
          | A => exact absurd (.B4Aw he hw) this
          | B => exact ⟨rfl, fun h => by cases h⟩

/-! ### The left end -/

/-- The machine has just left the word on the left side, onto the blank tape, with a result of stream `t`. -/
def TopS (t : List Tok) (c : Cfg) : Prop := ∃ e v, c = ext e [] v ∧ Hd t e v

theorem Safe.one {k c d} (hg : Gd c) (h : step c = some d) (hk : ∀ j, j < k → Safe j d) : Safe k c := by
  cases k with
  | zero => trivial
  | succ k => exact ⟨hg, d, h, hk k (by omega)⟩

section Left
variable {t : List Tok}

theorem entB_safe {k w} (h : wp .B w (Hd t)) (hS : ∀ j, j < k → ∀ c, TopS t c → Safe j c) : Safe k (ent .B [] w) :=
  (adeq k .B w [] _ h (by simp)).safe fun j e v hj hv => hS j hj _ ⟨e, v, rfl, hv⟩

theorem entA_safe {k w} (h : wp .A w (Fw 0 t)) (hS : ∀ j, j < k → ∀ c, TopS t c → Safe j c) : Safe k (ent .A [] w) := by
  refine (adeq k .A w [] _ h (by simp)).safe fun j e v hj hv => ?_
  cases e with
  | B => exact Safe.one (d := ext .A [] (.s2 :: v)) Gd_B rfl fun i hi => hS i (by omega) _ ⟨_, _, rfl, hv⟩
  | A =>
    refine Safe.one (d := ent .B [.s1] v) (Gd_ne (by simp)) rfl fun i hi => ?_
    refine (adeq i .B v [.s1] _ hv (by simp)).safe fun i' Y w hi' hw => ?_
    obtain ⟨rfl, hw⟩ := hw
    exact entB_safe hw fun j' hj' => hS j' (by omega)

theorem extA_safe {k v} (h : wp .B v fun Y w => match Y with
      | .B => wp .B (.s1 :: w) (Hd t)
      | .A => wp .A (.s1 :: w) (Fw 0 t)) (hS : ∀ j, j < k → ∀ c, TopS t c → Safe j c) : Safe k (ext .A [] v) := by
  refine Safe.one (d := ent .B [.s1] v) (Gd_ne (by simp)) rfl fun i hi => ?_
  refine (adeq i .B v [.s1] _ h (by simp)).safe fun i' Y w hi' hw => ?_
  cases Y with
  | B => exact entB_safe hw fun j' hj' => hS j' (by omega)
  | A => exact entA_safe hw fun j' hj' => hS j' (by omega)

theorem extB_safe {k v} (h : wp .A (.s1 :: .s1 :: v) (Fw 0 t)) (hS : ∀ j, j < k → ∀ c, TopS t c → Safe j c) :
    Safe k (ext .B [] v) :=
  Safe.one (d := ext .A [] (.s2 :: v)) Gd_B rfl fun _ hi => extA_safe (wp_B2 h) fun j' hj' => hS j' (by omega)

end Left

theorem turn_safe {s t} (h : Turn s t) : ∀ {k c}, TopS s c → (∀ j, j < k → ∀ c, TopS t c → Safe j c) → Safe k c := by
  -- a first letter `h m`, the next letter is read directly
  have hd : ∀ {m τ s' t W k}, Str (τ :: s') W → (∀ e v u', TRes τ e v u' → Str s' u' → fl m e = .A ∧
      wp .A (I (m + 1) ++ v) (Fw 0 t)) → (∀ j, j < k → ∀ c, TopS t c → Safe j c) → Safe k (ext .A [] (I m ++ W)) := by
    intro m τ s' t W k hW hk hS
    refine extA_safe (wp_BI (hW.wp.mono ?_)) hS
    rintro e v ⟨u', h1, h2⟩
    obtain ⟨h3, h4⟩ := hk e v u' h1 h2
    rw [h3]
    exact h4
  induction h with
  | p ho =>
    rintro k c ⟨e, v, rfl, W, ⟨rfl, X, rfl, hX⟩, hW⟩ hS
    refine extA_safe (wp_B2 ?_) hS
    rw [hX]
    exact (out_sound ho).2 W hW
  | B ho =>
    rintro k c ⟨e, v, rfl, W, ⟨rfl, rfl⟩, hW⟩ hS
    exact extB_safe ((out_sound ho).2 W hW) hS
  | C ho =>
    rintro k c ⟨e, v, rfl, W, ⟨rfl, X, rfl, hX⟩, hW⟩ hS
    exact extB_safe ((out_sound ho).2 W X hW hX) hS
  | h hc =>
    rintro k c ⟨e, v, rfl, W, ⟨rfl, rfl⟩, hW⟩ hS
    refine extA_safe ((cmb_sound hc hW).mono ?_) hS
    rintro Y w ⟨rfl, hw⟩
    exact hw
  | hp hm ho =>
    rintro k c ⟨e, v, rfl, W, ⟨rfl, rfl⟩, hW⟩ hS
    refine hd hW ?_ hS
    rintro e v u' ⟨rfl, X, rfl, hX⟩ h2
    exact ⟨fl_even hm _, (out_sound ho).2 u' X h2 hX⟩
  | @hh m z _ _ hm ho =>
    rintro k c ⟨e, v, rfl, W, ⟨rfl, rfl⟩, hW⟩ hS
    refine hd hW ?_ hS
    rintro e v u' ⟨rfl, rfl⟩ h2
    refine ⟨fl_even hm _, ?_⟩
    rw [← I_add, show m + 1 + z = m + z + 1 by omega]
    exact (out_sound ho).2 u' h2
  | @hB m z _ _ hm ho =>
    rintro k c ⟨e, v, rfl, W, ⟨rfl, rfl⟩, hW⟩ hS
    refine hd hW ?_ hS
    rintro e v u' ⟨rfl, rfl⟩ h2
    refine ⟨fl_odd hm _, ?_⟩
    rw [← I_add, show m + 1 + z = m + z + 1 by omega]
    exact (out_sound ho).2 u' h2
  | @hC m z y _ _ hm ho =>
    rintro k c ⟨e, v, rfl, W, ⟨rfl, rfl⟩, hW⟩ hS
    refine hd hW ?_ hS
    rintro e v u' ⟨rfl, X, rfl, hX⟩ h2
    refine ⟨fl_odd hm _, ?_⟩
    rw [← I_add, show m + 1 + z = m + z + 1 by omega]
    exact (out_sound ho).2 u' X h2 hX
  | hn _ ih =>
    rintro k c ⟨e, v, rfl, W, hr, hW⟩ hS
    exact ih ⟨e, v, rfl, W, hr, Str_pad (s := []) hW⟩ hS

/-! ### The executable form -/

theorem out_pad {j s t} (h : Out j (pad s) t) : Out j s t := by
  cases s with
  | nil => exact .nil h
  | cons τ s => exact h

theorem out_exec : ∀ {f j s t}, out f j s = some t → Out j s t := by
  intro f
  induction f with
  | zero => intro j s t h; simp [out] at h
  | succ f ih =>
    intro j s t h
    cases j with
    | Z c K =>
      cases K with
      | zero => simp [out] at h
      | succ n =>
        refine out_pad ?_
        rw [out] at h
        split_ifs at h with hn
        · split at h
          · rename_i hp; rw [hp]; exact .op hn (ih h)
          · rename_i hp; rw [hp]; exact .oh hn (ih h)
          · rename_i hp; rw [hp]
            obtain ⟨t', h1, h2⟩ := Option.bind_eq_some_iff.1 h
            exact .oB hn (ih h1) h2
          · rename_i hp; rw [hp]
            obtain ⟨t', h1, h2⟩ := Option.bind_eq_some_iff.1 h
            exact .oC hn (ih h1) h2
          · simp at h
        · have hn : n % 2 = 1 := by omega
          split at h
          · rename_i hp; rw [hp]
            obtain ⟨t', h1, h2⟩ := Option.bind_eq_some_iff.1 h
            exact .ep hn (ih h1) h2
          · rename_i hp; rw [hp]
            obtain ⟨t', h1, h2⟩ := Option.bind_eq_some_iff.1 h
            exact .eh hn (ih h1) h2
          · rename_i hp; rw [hp]; exact .eB hn (ih h)
          · rename_i hp; rw [hp]; exact .eC hn (ih h)
          · simp at h
    | H c L y =>
      cases L with
      | zero => exact .h0 (by simpa [out] using h)
      | succ n =>
        rw [out] at h
        split_ifs at h with hn
        · exact .ho hn (ih h)
        · obtain ⟨t', h1, h2⟩ := Option.bind_eq_some_iff.1 h
          exact .he (by omega) (ih h1) h2

theorem turn_exec {f s t} (h : turn f s = some t) : Turn s t := by
  cases s with
  | nil => simp [turn] at h
  | cons τ s =>
    cases τ with
    | p m => exact .p (out_exec h)
    | B m => exact .B (out_exec h)
    | C m y => exact .C (out_exec h)
    | h m =>
      have key : ∀ s, turn f (Tok.h m :: s) = some t → s ≠ [] → Turn (Tok.h m :: s) t := by
        intro s h hs
        cases s with
        | nil => exact absurd rfl hs
        | cons τ s =>
          cases τ with
          | p y => simp only [turn, pad] at h; split_ifs at h with hm <;> first | exact .hp hm (out_exec h) | exact .h h
          | h z => simp only [turn, pad] at h; split_ifs at h with hm <;> first | exact .hh hm (out_exec h) | exact .h h
          | B z => simp only [turn, pad] at h; split_ifs at h with hm <;> first | exact .hB hm (out_exec h) | exact .h h
          | C z y => simp only [turn, pad] at h; split_ifs at h with hm <;> first | exact .hC hm (out_exec h) | exact .h h
      cases s with
      | cons τ s => exact key _ h (by simp)
      | nil => exact .hn (key [Tok.p 1] h (by simp))

/-! ### Theorem A -/

theorem Safe_all {Inv : List Tok → Prop} (hs : ∀ s, Inv s → ∃ s', Turn s s' ∧ Inv s') :
    ∀ k s c, Inv s → TopS s c → Safe k c := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro s c hi hc
    obtain ⟨s', h1, h2⟩ := hs s hi
    exact turn_safe h1 hc fun j hj c' hc' => ih j hj s' c' h2 hc'

theorem run_safe {N c} (h : run N = some c) (hc : ∀ k, Safe k c) : ∀ j, ∃ d, run (N + j) = some d ∧ ∀ k, Safe k d
  | 0 => ⟨c, h, hc⟩
  | j + 1 => by
    obtain ⟨d, h1, h2⟩ := run_safe h hc j
    obtain ⟨-, d', h3, -⟩ := h2 1
    refine ⟨d', by rw [← Nat.add_assoc, run, h1]; exact h3, fun k => ?_⟩
    obtain ⟨-, d'', h4, h5⟩ := h2 (k + 1)
    rw [h3] at h4
    cases h4
    exact h5

/-- **Theorem A.** A set of streams that one turn maps into itself, and that the real run enters, gives `H2`. -/
theorem thmA (Inv : List Tok → Prop) (f n : ℕ) (s₀ : List Tok) (h0 : turns f n [p 4] = some s₀) (hi : Inv s₀)
    (hs : ∀ s, Inv s → ∃ s', Turn s s' ∧ Inv s') :
    ∀ (n : ℕ) (l r : List Symbol), run n ≠ some ⟨.B, .s1 :: .s3 :: l, .s2, r⟩ := by
  have hs' : ∀ s, (∃ m s₁, turns f m s = some s₁ ∧ Inv s₁) → ∃ s', Turn s s' ∧ ∃ m s₁, turns f m s' = some s₁ ∧ Inv s₁ := by
    rintro s ⟨m, s₁, h1, h2⟩
    cases m with
    | zero =>
      obtain rfl : s = s₁ := by simpa [turns] using h1
      obtain ⟨s', h3, h4⟩ := hs s h2
      exact ⟨s', h3, 0, s', rfl, h4⟩
    | succ m =>
      obtain ⟨s', h3, h4⟩ := Option.bind_eq_some_iff.1 (show (turn f s).bind (turns f m) = some s₁ from h1)
      exact ⟨s', turn_exec h3, m, s₁, h4, h2⟩
  have start : Out (H 0 1 1) [] [p 4] := .ho rfl (.nil (.op rfl (.h0 rfl)))
  have h2 : ∀ k, Safe k (ent .A [] [.s1, .s2]) := fun k =>
    entA_safe ((out_sound start).2 [] [] rfl rfl) fun j _ c hc => Safe_all hs' j _ c ⟨n, s₀, h0, hi⟩ hc
  intro n l r hn
  match n, hn with
  | 0, hn => cases hn
  | 1, hn => cases hn
  | n + 2, hn =>
    obtain ⟨d, h3, h4⟩ := run_safe (N := 2) rfl h2 n
    rw [Nat.add_comm, hn] at h3
    cases h3
    obtain ⟨-, d', h5, h6, -⟩ := h4 2
    cases h5
    exact h6 ⟨rfl, rfl, rfl⟩

end BB31

namespace BB31
open Tok Job

/-! ## Rules with run lengths, for the proof of the invariant

`Rd σ n s t`: the reader stands before `s` with counter `n` (even); `t` is what it writes from here on, where for
`σ = true` the next `a` has already been swallowed. -/

def Rd (σ : Bool) (n : ℕ) (s t : List Tok) : Prop := Out (Z 0 n) s (if σ then p 1 :: t else t)

/-- Passing over `X` with counter `n` writes `Y` and leaves counter `n'`. -/
def Pass (σ : Bool) (n : ℕ) (X : List Tok) (σ' : Bool) (n' : ℕ) (Y : List Tok) : Prop :=
  ∀ s t, Rd σ' n' s t → Rd σ n (X ++ s) (Y ++ t)

theorem Pass.refl {σ n} : Pass σ n [] σ n [] := fun _ _ h => h

/-! ### Mode E: the first letter of a pair -/

/-! ### Inside a pair, `K` odd (mode E or O) and `K` even (mode P) -/

theorem fin_even {c i s} (hc : c % 2 = 0) : fin c i s = some (p (c + i + 1) :: s) := by simp [fin, hc]

/-! ### Complete pairs -/

/-! ### Alternating runs -/

/-! ### Separators with arbitrary gaps

`Pa n T T'`: with counter `n` the reader is about to read an `a` in slot 1, then `T`; it writes an `a`, then `T'`. -/

/-! ### The front: wall `(b a)^w` and the three phases of a normal turn -/

/-! ### General form of the rules (letters `hs` odd, counter `N` afterwards) -/

/-! ### The end of the stream -/

end BB31

namespace BB31.Cert
open Tok (p)

/-! ## Theorem C: a finite automaton closed under the reader gives `H2`

The reader reads the stream letter by letter. Its configuration is a job `Z c K` (or `C`: the rest is copied) and a list of pending
operations on the first letters of what is written next. Numbers are only used up to 7 exactly, and by parity from 8 on. -/

abbrev Op := Bool × ℕ

/-- `(true, k)` = `eat k`, `(false, q)` = `cmb q` -/
def opf : Op → List Tok → Option (List Tok)
  | (true, k), s => eat k s
  | (false, q), s => cmb q s

/-- all pending operations, innermost first -/
def ap : List Op → List Tok → Option (List Tok)
  | [], s => some s
  | x :: ops, s => (opf x s).bind (ap ops)

/-- a letter goes through the pending operations: written letters and operations that still wait -/
def push : List Op → Tok → Option (List Tok × List Op)
  | [], τ => some ([τ], [])
  | (true, k) :: ops, τ => match τ with
    | p y => if k % 2 = 1 then push ops (.C k y) else none
    | .h m => if k % 2 = 1 then push ops (.B (k + m)) else push ops (.h (k + m))
    | .B m => if k % 2 = 1 then push ops (.h (k + m)) else push ops (.B (k + m))
    | .C m y => if k % 2 = 1 then none else push ops (.C (k + m) y)
  | (false, q) :: ops, τ => match τ with
    | p m => if q % 2 = 1 then push ops (.h (q + 1 + m)) else none
    | .h m => if q % 2 = 1 then some ([], (true, q + 1 + m) :: ops) else none
    | .B m => if q % 2 = 1 then none else some ([], (true, q + 1 + m) :: ops)
    | .C m y => if q % 2 = 1 then none else
        if (q + m) % 2 = 1 then push ops (.h (q + 1 + m + y)) else push ops (.B (q + 1 + m + y))

theorem push_sound : ∀ {ops : List Op} {τ u ops'}, push ops τ = some (u, ops') → ∀ {s t}, ap ops' s = some t → ap ops (τ :: s) = some (u ++ t)
  | [], τ, u, ops', h, s, t, ht => by
    simp only [push, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [ap, Option.some.injEq] at ht ⊢
    rw [ht]; rfl
  | (true, k) :: ops, τ, u, ops', h, s, t, ht => by
    cases τ <;> simp only [push] at h <;> split_ifs at h with h1 <;>
      simp only [ap, opf, eat, pad, h1, if_true, if_false, Option.bind_some] <;> exact push_sound h ht
  | (false, q) :: ops, τ, u, ops', h, s, t, ht => by
    cases τ with
    | p m =>
      simp only [push] at h; split_ifs at h with h1
      simp only [ap, opf, cmb, pad, h1, if_true, Option.bind_some]; exact push_sound h ht
    | h m =>
      simp only [push] at h; split_ifs at h with h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simpa only [ap, opf, cmb, pad, h1, if_true, List.nil_append] using ht
    | B m =>
      simp only [push] at h; split_ifs at h with h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simpa only [ap, opf, cmb, pad, h1, if_false, List.nil_append] using ht
    | C m y =>
      simp only [push] at h; split_ifs at h with h1 h2 <;>
        simp only [ap, opf, cmb, pad, h1, h2, if_true, if_false, Option.bind_some] <;> exact push_sound h ht

/-- the job of a reader -/
inductive Md where
  | Z (c K : ℕ) | C
  deriving DecidableEq

abbrev Rdr := Md × List Op
abbrev Res := Option (List Tok × Rdr)

/-- write `p (c+1)`, or wait (`fin c 0`) -/
def fin0 (c : ℕ) (ops : List Op) : Option (List Tok × List Op) :=
  if c % 2 = 1 then some ([], (false, c) :: ops) else push ops (p (c + 1))

/-- a letter `p y` of which half is read (`H c L y`); `prd` lists the possible values of `L - 1` -/
def hn (prd : ℕ → List ℕ) (c L y : ℕ) (ops : List Op) : List Res :=
  if L = 0 then [if c % 2 = 1 then some ([], .C, (false, c + y) :: ops) else (push ops (p (c + y + 1))).map fun x => (x.1, .C, x.2)]
  else (prd L).map fun n => if n % 2 = 0 then some ([], .Z (c + 1) (n + y), ops) else (fin0 c ops).map fun x => (x.1, .Z 0 (n + y), x.2)

/-- first some output, then more -/
def aft (u : List Tok) (r : Res) : Res := r.map fun x => (u ++ x.1, x.2)

/-- read one letter -/
def stp (prd : ℕ → List ℕ) : Rdr → Tok → List Res
  | (.C, ops), τ => [(push ops τ).map fun x => (x.1, .C, x.2)]
  | (.Z c K, ops), τ => if K = 0 then [none] else (prd K).flatMap fun n =>
    if n % 2 = 0 then match τ with
      | p y => hn prd (c + 1) n y ops
      | .h z => [some ([], .Z (c + 1) (n + z), ops)]
      | .B m => [(fin0 c ops).map fun x => (x.1, .Z 0 (n + m), x.2)]
      | .C m y => match fin0 c ops with
        | none => [none]
        | some x => (hn prd 0 (n + m) y x.2).map (aft x.1)
    else match τ with
      | p y => match fin0 c ops with
        | none => [none]
        | some x => (hn prd 0 n y x.2).map (aft x.1)
      | .h z => [(fin0 c ops).map fun x => (x.1, .Z 0 (n + z), x.2)]
      | .B m => [some ([], .Z (c + 1) (n + m), ops)]
      | .C m y => hn prd (c + 1) (n + m) y ops

/-- exact predecessor -/
def pe (k : ℕ) : List ℕ := [k - 1]

/-- the reader `r` on the stream `s` writes `t` -/
def Run (r : Rdr) (s t : List Tok) : Prop := match r.1 with
  | .Z c K => ∃ t₀, Out (.Z c K) s t₀ ∧ ap r.2 t₀ = some t
  | .C => ap r.2 s = some t

theorem fin0_sound {c ops u ops' t₁ t} (h : fin0 c ops = some (u, ops')) (h1 : ap ops' t₁ = some t) :
    ∃ t₀, fin c 0 t₁ = some t₀ ∧ ap ops t₀ = some (u ++ t) := by
  unfold fin0 at h
  split_ifs at h with hc
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [ap, opf] at h1
    obtain ⟨t₀, h2, h3⟩ := Option.bind_eq_some_iff.1 h1
    exact ⟨t₀, by simpa [fin, hc] using h2, h3⟩
  · exact ⟨_, fin_even (by omega), push_sound h h1⟩

theorem hn_sound {c L y ops u r'} (h : some (u, r') ∈ hn pe c L y ops) {s t} (h1 : Run r' s t) :
    ∃ t₀, Out (.H c L y) s t₀ ∧ ap ops t₀ = some (u ++ t) := by
  unfold hn at h
  split_ifs at h with hL hc
  · subst hL
    simp only [List.mem_singleton, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Run, ap, opf] at h1
    obtain ⟨t₀, h2, h3⟩ := Option.bind_eq_some_iff.1 h1
    exact ⟨t₀, .h0 (by simpa [fin, hc] using h2), h3⟩
  · subst hL
    simp only [List.mem_singleton] at h
    obtain ⟨⟨u', ops'⟩, h2, h3⟩ := Option.map_eq_some_iff.1 h.symm
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨_, .h0 (fin_even (by omega)), push_sound h2 h1⟩
  · obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    simp only [pe, List.map_cons, List.map_nil, List.mem_singleton, Nat.add_sub_cancel] at h
    split_ifs at h with hn
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨t₀, h2, h3⟩ := h1
      exact ⟨t₀, .ho hn h2, h3⟩
    · obtain ⟨⟨u', ops'⟩, h2, h3⟩ := Option.map_eq_some_iff.1 h.symm
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨t₁, h4, h5⟩ := h1
      obtain ⟨t₀, h6, h7⟩ := fin0_sound h2 h5
      exact ⟨t₀, .he (by omega) h4 h6, h7⟩

theorem aft_sound {c L y ops u r'} {v : List Tok} (h : some (u, r') ∈ (hn pe c L y ops).map (aft v)) {s t} (h1 : Run r' s t) :
    ∃ t₁ u', u = v ++ u' ∧ Out (.H c L y) s t₁ ∧ ap ops t₁ = some (u' ++ t) := by
  obtain ⟨x, h2, h3⟩ := List.mem_map.1 h
  obtain ⟨⟨u', r''⟩, rfl, h5⟩ := Option.map_eq_some_iff.1 h3
  simp only [Prod.mk.injEq] at h5
  obtain ⟨rfl, rfl⟩ := h5
  obtain ⟨t₁, h6, h7⟩ := hn_sound h2 h1
  exact ⟨t₁, u', rfl, h6, h7⟩

/-- **One step of the reader.** -/
theorem stp_sound {r τ u r'} (h : some (u, r') ∈ stp pe r τ) {s t} (h1 : Run r' s t) : Run r (τ :: s) (u ++ t) := by
  obtain ⟨md, ops⟩ := r
  have fz : ∀ {c K u r' t}, some (u, r') = (fin0 c ops).map (fun x => (x.1, (Md.Z 0 K, x.2))) → Run r' s t →
      ∃ t₁ t₀, Out (.Z 0 K) s t₁ ∧ fin c 0 t₁ = some t₀ ∧ ap ops t₀ = some (u ++ t) := by
    intro c K u r' t h h1
    obtain ⟨⟨u', ops'⟩, h2, h3⟩ := Option.map_eq_some_iff.1 h.symm
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨t₁, h4, h5⟩ := h1
    obtain ⟨t₀, h6, h7⟩ := fin0_sound h2 h5
    exact ⟨t₁, t₀, h4, h6, h7⟩
  have fh : ∀ {c L y x u r' t}, fin0 c ops = some x → some (u, r') ∈ (hn pe 0 L y x.2).map (aft x.1) → Run r' s t →
      ∃ t₁ t₀, Out (.H 0 L y) s t₁ ∧ fin c 0 t₁ = some t₀ ∧ ap ops t₀ = some (u ++ t) := by
    intro c L y x u r' t hx h h1
    obtain ⟨t₁, u', rfl, h4, h5⟩ := aft_sound h h1
    obtain ⟨t₀, h6, h7⟩ := fin0_sound (u := x.1) (ops' := x.2) hx h5
    exact ⟨t₁, t₀, h4, h6, by rw [h7, List.append_assoc]⟩
  cases md with
  | C =>
    simp only [stp, List.mem_singleton] at h
    obtain ⟨⟨u', ops'⟩, h2, h3⟩ := Option.map_eq_some_iff.1 h.symm
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact push_sound h2 h1
  | Z c K =>
    cases K with
    | zero => simp [stp] at h
    | succ n =>
      simp only [stp, pe, Nat.add_sub_cancel, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        if_neg (Nat.succ_ne_zero n)] at h
      split_ifs at h with hn
      · cases τ with
        | p y => obtain ⟨t₀, h2, h3⟩ := hn_sound h h1; exact ⟨t₀, .op hn h2, h3⟩
        | h z =>
          simp only [List.mem_singleton, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨t₀, h2, h3⟩ := h1; exact ⟨t₀, .oh hn h2, h3⟩
        | B m =>
          obtain ⟨t₁, t₀, h2, h3, h4⟩ := fz (List.mem_singleton.1 h) h1; exact ⟨t₀, .oB hn h2 h3, h4⟩
        | C m y =>
          simp only at h
          split at h
          · simp at h
          · rename_i x hx
            obtain ⟨t₁, t₀, h2, h3, h4⟩ := fh hx h h1; exact ⟨t₀, .oC hn h2 h3, h4⟩
      · have hn : n % 2 = 1 := by omega
        cases τ with
        | p y =>
          simp only at h
          split at h
          · simp at h
          · rename_i x hx
            obtain ⟨t₁, t₀, h2, h3, h4⟩ := fh hx h h1; exact ⟨t₀, .ep hn h2 h3, h4⟩
        | h z => obtain ⟨t₁, t₀, h2, h3, h4⟩ := fz (List.mem_singleton.1 h) h1; exact ⟨t₀, .eh hn h2 h3, h4⟩
        | B m =>
          simp only [List.mem_singleton, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨t₀, h2, h3⟩ := h1; exact ⟨t₀, .eB hn h2, h3⟩
        | C m y => obtain ⟨t₀, h2, h3⟩ := hn_sound h h1; exact ⟨t₀, .eC hn h2, h3⟩

/-! ### Rounding -/

def ab (v : ℕ) : ℕ := if v < 8 then v else 8 + v % 2

/-- possible predecessors after rounding -/
def pa (k : ℕ) : List ℕ := if k < 8 then [k - 1] else if k % 2 = 0 then [7, 9] else [8]

def nt : Tok → Tok
  | p m => p (ab m) | .h m => .h (ab m) | .B m => .B (ab m) | .C m y => .C (ab m) (ab y)

def no (x : Op) : Op := (x.1, ab x.2)

def nr : Rdr → Rdr
  | (.Z c K, ops) => (.Z (ab c) (ab K), ops.map no)
  | (.C, ops) => (.C, ops.map no)

def nq (x : List Tok × List Op) : List Tok × List Op := (x.1.map nt, x.2.map no)
def nz (x : Res) : Res := x.map fun x => (x.1.map nt, nr x.2)

theorem ab_mod {v w} (h : ab v = ab w) : v % 2 = w % 2 := by unfold ab at h; split_ifs at h <;> omega
theorem ab_add {v w v' w'} (h : ab v = ab v') (h' : ab w = ab w') : ab (v + w) = ab (v' + w') := by
  unfold ab at *; split_ifs at * <;> omega
theorem ab_zero {v w} (h : ab v = ab w) : v = 0 ↔ w = 0 := by unfold ab at h; split_ifs at h <;> omega
theorem ab_ab (v) : ab (ab v) = ab v := by unfold ab; split_ifs <;> omega
theorem ab_pred {v w} (h : ab v = ab w) (h0 : v ≠ 0) : ∃ n ∈ pa w, ab (v - 1) = ab n := by
  unfold pa
  unfold ab at h
  split_ifs at h with h1 h2 h2 <;> try omega
  · rw [if_pos h2]; exact ⟨w - 1, by simp, by rw [h]⟩
  · rw [if_neg h2]
    split_ifs with h3
    · by_cases h4 : v = 8
      · exact ⟨7, by simp, by rw [h4]⟩
      · exact ⟨9, by simp, by unfold ab; split_ifs <;> omega⟩
    · exact ⟨8, by simp, by unfold ab; split_ifs <;> omega⟩

theorem nt_nt (τ) : nt (nt τ) = nt τ := by cases τ <;> simp [nt, ab_ab]

theorem push_congr : ∀ {ops ops' : List Op} {τ τ' : Tok}, nt τ = nt τ' → ops.map no = ops'.map no →
    (push ops τ).map nq = (push ops' τ').map nq
  | [], [], τ, τ', h, _ => by simp [push, nq, h]
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | (b, k) :: ops, (b', k') :: ops', τ, τ', h, h' => by
    simp only [List.map_cons, List.cons.injEq, no, Prod.mk.injEq] at h'
    obtain ⟨⟨rfl, hk⟩, ho⟩ := h'
    have hk2 := ab_mod hk
    have h1 : ab 1 = ab 1 := rfl
    cases τ <;> cases τ' <;> simp only [nt, reduceCtorEq, Tok.p.injEq, Tok.h.injEq, Tok.B.injEq, Tok.C.injEq] at h <;> cases b <;>
      simp only [push, ← hk2] <;> split_ifs <;> first
        | rfl
        | (exfalso; have := ab_mod h.1; omega)
        | (refine push_congr ?_ ho; simp only [nt]; first
            | rw [ab_add (ab_add hk h1) h]
            | rw [ab_add hk h]
            | rw [hk, h]
            | rw [ab_add (ab_add (ab_add hk h1) h.1) h.2]
            | rw [ab_add hk h.1, h.2])
        | (simp only [Option.map_some, nq, List.map_cons, no, ab_add (ab_add hk h1) h, ho])

/-- everything the exact reader can do is among the rounded steps -/
def Cov (l l' : List Res) : Prop := ∀ x ∈ l, ∃ x' ∈ l', nz x = nz x'

theorem Cov.one {x x'} (h : nz x = nz x') : Cov [x] [x'] := fun y hy => ⟨x', by simp, by rw [List.mem_singleton.1 hy, h]⟩

theorem map_congr {f : List Tok × List Op → List Tok × Rdr} {x x' : Option (List Tok × List Op)} (h : x.map nq = x'.map nq)
    {f' : List Tok × List Op → List Tok × Rdr}
    (hf : ∀ a a', nq a = nq a' → ((f a).1.map nt, nr (f a).2) = ((f' a').1.map nt, nr (f' a').2)) : nz (x.map f) = nz (x'.map f') := by
  cases x <;> cases x' <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at h
  · rfl
  · simp only [nz, Option.map_some, Option.some.injEq]; exact hf _ _ h

theorem fin0_congr {c c' ops ops'} (hc : ab c = ab c') (ho : ops.map no = ops'.map no) :
    (fin0 c ops).map nq = (fin0 c' ops').map nq := by
  have := ab_mod hc
  unfold fin0
  rw [← this]
  split_ifs
  · simp [nq, no, hc, ho]
  · exact push_congr (by simp only [nt]; rw [ab_add hc rfl]) ho

theorem hn_cov {c c' L L' y y' ops ops'} (hc : ab c = ab c') (hL : ab L = ab L') (hy : ab y = ab y') (ho : ops.map no = ops'.map no) :
    Cov (hn pe c L y ops) (hn pa c' L' y' ops') := by
  have h1 := ab_mod hc
  unfold hn
  by_cases h0 : L = 0
  · rw [if_pos h0, if_pos ((ab_zero hL).1 h0), ← h1]
    refine Cov.one ?_
    split_ifs
    · simp [nz, nr, no, ab_add hc hy, ho]
    · refine map_congr (push_congr (by simp only [nt]; rw [ab_add (ab_add hc hy) rfl]) ho) fun a a' h => ?_
      simp only [nq, Prod.mk.injEq] at h; simp only [nr, h.1, h.2]
  · rw [if_neg h0, if_neg (fun h => h0 ((ab_zero hL).2 h))]
    obtain ⟨n, hn1, hn2⟩ := ab_pred hL h0
    intro x hx
    simp only [pe, List.map_cons, List.map_nil, List.mem_singleton] at hx
    refine ⟨_, List.mem_map.2 ⟨n, hn1, rfl⟩, ?_⟩
    rw [hx, ← ab_mod hn2]
    split_ifs
    · simp [nz, nr, ab_add hc (rfl : ab 1 = ab 1), ab_add hn2 hy, ho]
    · refine map_congr (fin0_congr hc ho) fun a a' h => ?_
      simp only [nq, Prod.mk.injEq] at h; simp only [nr, h.1, h.2, ab_add hn2 hy]

theorem aft_cov {l l' : List Res} {u u' : List Tok} (h : Cov l l') (hu : u.map nt = u'.map nt) : Cov (l.map (aft u)) (l'.map (aft u')) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y', hy', e⟩ := h y hy
  refine ⟨_, List.mem_map.2 ⟨y', hy', rfl⟩, ?_⟩
  cases y <;> cases y' <;> simp only [nz, aft, Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at e ⊢
  exact ⟨by simp only [List.map_append, hu, e.1], e.2⟩

theorem stp_cov {r r' : Rdr} {τ τ' : Tok} (hr : nr r = nr r') (hτ : nt τ = nt τ') : Cov (stp pe r τ) (stp pa r' τ') := by
  obtain ⟨md, ops⟩ := r
  obtain ⟨md', ops'⟩ := r'
  have h1 : ab 1 = ab 1 := rfl
  cases md with
  | C =>
    cases md' with
    | Z c K => simp [nr] at hr
    | C =>
      have ho : ops.map no = ops'.map no := by simpa [nr] using hr
      refine Cov.one (map_congr (push_congr hτ ho) fun a a' h => ?_)
      simp only [nq, Prod.mk.injEq] at h; simp only [nr, h.1, h.2]
  | Z c K =>
    cases md' with
    | C => simp [nr] at hr
    | Z c' K' =>
      simp only [nr, Prod.mk.injEq, Md.Z.injEq] at hr
      obtain ⟨⟨hc, hK⟩, ho⟩ := hr
      unfold stp
      by_cases h0 : K = 0
      · simp only [if_pos h0, if_pos ((ab_zero hK).1 h0)]; exact Cov.one rfl
      · simp only [if_neg h0, if_neg (fun h => h0 ((ab_zero hK).2 h))]
        obtain ⟨n, hn1, hn2⟩ := ab_pred hK h0
        -- enough: the branch of the predecessor `n`
        suffices h : ∀ {l l' : List Res}, Cov l l' → l = l → Cov l l' from by
          intro x hx
          simp only [pe, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
          suffices h2 : ∃ x' ∈ (if n % 2 = 0 then _ else _ : List Res), nz x = nz x' from by
            obtain ⟨x', h3, h4⟩ := h2
            exact ⟨x', List.mem_flatMap.2 ⟨n, hn1, h3⟩, h4⟩
          revert hx
          rw [← ab_mod hn2]
          generalize K - 1 = m at hn2
          have f0 := fin0_congr hc ho
          have fz : ∀ {z z'}, ab z = ab z' → Cov [(fin0 c ops).map fun x => (x.1, (Md.Z 0 (m + z), x.2))]
              [(fin0 c' ops').map fun x => (x.1, (Md.Z 0 (n + z'), x.2))] := fun hz => Cov.one (map_congr f0 fun a a' h => by
            simp only [nq, Prod.mk.injEq] at h; simp only [nr, h.1, h.2, ab_add hn2 hz])
          have fh : ∀ {L L' y y'}, ab L = ab L' → ab y = ab y' → Cov
              (match fin0 c ops with | none => [none] | some x => (hn pe 0 L y x.2).map (aft x.1))
              (match fin0 c' ops' with | none => [none] | some x => (hn pa 0 L' y' x.2).map (aft x.1)) := by
            intro L L' y y' hL hy
            revert f0
            cases fin0 c ops <;> cases fin0 c' ops' <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, false_implies, Option.some.injEq]
            · exact fun _ => Cov.one rfl
            · intro h
              simp only [nq, Prod.mk.injEq] at h
              exact aft_cov (hn_cov rfl hL hy h.2) h.1
          split_ifs with hp
          · cases τ <;> cases τ' <;> simp only [nt, reduceCtorEq, Tok.p.injEq, Tok.h.injEq, Tok.B.injEq, Tok.C.injEq] at hτ <;> intro hx
            · exact hn_cov (ab_add hc h1) hn2 hτ ho x hx
            · exact Cov.one (by simp [nz, nr, ab_add hc h1, ab_add hn2 hτ, ho]) x hx
            · exact fz hτ x hx
            · exact fh (ab_add hn2 hτ.1) hτ.2 x hx
          · cases τ <;> cases τ' <;> simp only [nt, reduceCtorEq, Tok.p.injEq, Tok.h.injEq, Tok.B.injEq, Tok.C.injEq] at hτ <;> intro hx
            · exact fh hn2 hτ x hx
            · exact fz hτ x hx
            · exact Cov.one (by simp [nz, nr, ab_add hc h1, ab_add hn2 hτ, ho]) x hx
            · exact hn_cov (ab_add hc h1) (ab_add hn2 hτ.1) hτ.2 ho x hx
        exact fun h _ => h

/-! ### Letters and automata -/

/-- the 12 letters; `none` = not allowed -/
def lt : Tok → Option ℕ
  | p m => match m with | 1 => some 0 | 3 => some 1 | 4 => some 3 | 5 => some 2 | 7 => some 2 | 9 => some 2 | 6 => some 4 | 8 => some 4 | _ => none
  | .h m => match m with | 3 => some 5 | 5 => some 6 | 7 => some 6 | 9 => some 6 | 8 => some 11 | _ => none
  | .B m => match m with | 6 => some 7 | 8 => some 7 | _ => none
  | .C m y => if m = 5 ∨ m = 7 ∨ m = 9 then match y with | 1 => some 8 | 3 => some 9 | 5 => some 10 | 7 => some 10 | 9 => some 10 | _ => none else none

def vals (σ : ℕ) : List Tok :=
  (((List.range 10).flatMap fun m => [p m, Tok.h m, Tok.B m]) ++ [5, 7, 9].flatMap fun m => [1, 3, 5, 7, 9].map fun y => Tok.C m y).filter
    fun τ => lt τ == some σ

theorem ab_lt (v) : ab v < 10 := by unfold ab; split_ifs <;> omega

theorem vals_ok {τ σ} (h : lt (nt τ) = some σ) : nt τ ∈ vals σ := by
  refine List.mem_filter.2 ⟨List.mem_append.2 ?_, by simp [h]⟩
  cases τ with
  | p m => exact .inl (List.mem_flatMap.2 ⟨ab m, List.mem_range.2 (ab_lt m), by simp [nt]⟩)
  | h m => exact .inl (List.mem_flatMap.2 ⟨ab m, List.mem_range.2 (ab_lt m), by simp [nt]⟩)
  | B m => exact .inl (List.mem_flatMap.2 ⟨ab m, List.mem_range.2 (ab_lt m), by simp [nt]⟩)
  | C m y =>
    simp only [nt, lt] at h
    split_ifs at h with h1
    refine .inr (List.mem_flatMap.2 ⟨ab m, by simpa using h1, List.mem_map.2 ⟨ab y, ?_, rfl⟩⟩)
    split at h <;> simp_all

variable (δ : ℕ → ℕ → Option ℕ) (z : ℕ → Bool)

/-- the automaton accepts the stream from state `i`; at the end `a a a ...` must be allowed for ever (`z`) -/
def acc : ℕ → List Tok → Prop
  | i, [] => z i = true
  | i, τ :: s => ∃ σ i', lt (nt τ) = some σ ∧ δ i σ = some i' ∧ acc i' s

/-- run over output letters -/
def ro : ℕ → List Tok → Option ℕ
  | o, [] => some o
  | o, τ :: u => (lt (nt τ)).bind fun σ => (δ o σ).bind fun o' => ro o' u

theorem ro_congr : ∀ {u u' : List Tok} {o}, u.map nt = u'.map nt → ro δ o u = ro δ o u'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | τ :: u, τ' :: u', o, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [ro, h.1]
    congr 1; funext σ; congr 1; funext o'
    exact ro_congr h.2

theorem acc_append : ∀ {u o o' t}, ro δ o u = some o' → acc δ z o' t → acc δ z o (u ++ t)
  | [], o, o', t, h, ha => by simp only [ro, Option.some.injEq] at h; subst h; exact ha
  | τ :: u, o, o', t, h, ha => by
    obtain ⟨σ, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨o1, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
    exact ⟨σ, o1, h1, h3, acc_append h4 ha⟩

/-! ### Termination at the end of the stream -/

def wo : List Op → ℕ
  | [] => 0
  | (true, _) :: ops => 1 + wo ops
  | (false, _) :: ops => 2 + wo ops

def mu : Rdr → ℕ
  | (.Z _ K, ops) => 3 * K + 1 + wo ops
  | (.C, ops) => wo ops

theorem push_wo : ∀ {ops : List Op} {τ u ops'}, push ops τ = some (u, ops') → wo ops' ≤ wo ops ∧ (ops ≠ [] → wo ops' < wo ops)
  | [], τ, u, ops', h => by simp only [push, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp
  | (b, k) :: ops, τ, u, ops', h => by
    have key : wo ops' < wo ((b, k) :: ops) := by
      cases b <;> cases τ <;> simp only [push] at h <;> split_ifs at h <;> first
        | (have := (push_wo h).1; simp only [wo]; omega)
        | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp only [wo]; omega)
    exact ⟨by omega, fun _ => key⟩

theorem fin0_wo {c ops u ops'} (h : fin0 c ops = some (u, ops')) : wo ops' ≤ wo ops + 2 := by
  unfold fin0 at h
  split_ifs at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp only [wo]; omega
  · have := (push_wo h).1; omega

theorem hn_mu {c L ops u r'} (h : some (u, r') ∈ hn pe c L 1 ops) : mu r' ≤ 3 * L + 3 + wo ops := by
  unfold hn at h
  split_ifs at h
  · simp only [List.mem_singleton, Option.some.injEq, Prod.mk.injEq] at h; rw [h.2]; simp only [mu, wo]; omega
  · simp only [List.mem_singleton] at h
    obtain ⟨⟨u', ops'⟩, h2, h3⟩ := Option.map_eq_some_iff.1 h.symm
    simp only [Prod.mk.injEq] at h3
    rw [← h3.2]; have := (push_wo h2).1; simp only [mu]; omega
  · simp only [pe, List.map_cons, List.map_nil, List.mem_singleton] at h
    split_ifs at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [h.2]; simp only [mu]; omega
    · obtain ⟨⟨u', ops'⟩, h2, h3⟩ := Option.map_eq_some_iff.1 h.symm
      simp only [Prod.mk.injEq] at h3
      rw [← h3.2]; have := fin0_wo h2; simp only [mu]; omega

theorem hn_mu' {c L ops u r'} (hL : L % 2 = 1) (h : some (u, r') ∈ hn pe c L 1 ops) : mu r' ≤ 3 * L + 1 + wo ops := by
  unfold hn at h
  rw [if_neg (by omega)] at h
  simp only [pe, List.map_cons, List.map_nil, List.mem_singleton] at h
  rw [if_pos (by omega)] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [h.2]; simp only [mu]; omega

theorem stp_mu {r u r'} (h : some (u, r') ∈ stp pe r (p 1)) (h0 : r ≠ (.C, [])) : mu r' < mu r := by
  obtain ⟨md, ops⟩ := r
  cases md with
  | C =>
    simp only [stp, List.mem_singleton] at h
    obtain ⟨⟨u', ops'⟩, h2, h3⟩ := Option.map_eq_some_iff.1 h.symm
    simp only [Prod.mk.injEq] at h3
    rw [← h3.2]
    exact (push_wo h2).2 (by rintro rfl; exact h0 rfl)
  | Z c K =>
    cases K with
    | zero => simp [stp] at h
    | succ n =>
      simp only [stp, pe, Nat.add_sub_cancel, List.flatMap_cons, List.flatMap_nil, List.append_nil, if_neg (Nat.succ_ne_zero n)] at h
      split_ifs at h with hn
      · have := hn_mu h
        show mu r' < 3 * (n + 1) + 1 + wo ops
        omega
      · split at h
        · simp at h
        · rename_i x hx
          obtain ⟨y, h2, h3⟩ := List.mem_map.1 h
          obtain ⟨⟨u', r''⟩, rfl, h5⟩ := Option.map_eq_some_iff.1 h3
          simp only [Prod.mk.injEq] at h5
          rw [← h5.2]
          have h6 := hn_mu' (by omega) h2
          have h7 := fin0_wo (u := x.1) (ops' := x.2) hx
          show mu r'' < 3 * (n + 1) + 1 + wo ops
          omega

theorem hn_ne {c L y ops} : hn pe c L y ops ≠ [] := by unfold hn; split_ifs <;> simp [pe]

theorem stp_ne (r τ) : stp pe r τ ≠ [] := by
  obtain ⟨md, ops⟩ := r
  cases md with
  | C => simp [stp]
  | Z c K =>
    simp only [stp]
    split_ifs with h0
    · simp
    · simp only [pe, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      split_ifs <;> cases τ <;> simp only <;> first
        | exact hn_ne
        | (cases fin0 c ops <;> simp [hn_ne]; done)
        | (simp; done)

/-! ### The certificate -/

variable (δ' : ℕ → ℕ → Option ℕ) (z' : ℕ → Bool) (In : ℕ → Rdr → ℕ → Prop)

/-- a result of the reader is fine: its output is allowed from `o`, and the new configuration is in `In` -/
def Good (o i' : ℕ) (x : Res) : Prop := ∃ u r' o', x = some (u, r') ∧ ro δ' o u = some o' ∧ In i' (nr r') o'

/-- `In` is closed: reading any letter allowed by `δ` leads, for every possible rounding, to an output allowed by `δ'` and back into `In`. -/
structure Closed : Prop where
  z0 : ∀ i, z i = true → ∃ i', δ i 0 = some i' ∧ z i' = true
  fin : ∀ i o, In i (.C, []) o → z i = true → z' o = true
  step : ∀ i r o σ i', In i r o → δ i σ = some i' → ∀ τ ∈ vals σ, ∀ x ∈ stp pa r τ, Good δ' In o i' x

variable {δ z δ' z' In}

theorem Good.cov {o i'} {l l' : List Res} (h : Cov l l') (hl : ∀ x ∈ l', Good δ' In o i' x) : ∀ x ∈ l, Good δ' In o i' x := by
  intro x hx
  obtain ⟨x', hx', e⟩ := h x hx
  obtain ⟨u', r1, o', rfl, h2, h3⟩ := hl x' hx'
  cases x with
  | none => simp [nz] at e
  | some y =>
    obtain ⟨u, r'⟩ := y
    simp only [nz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨u, r', o', rfl, by rw [ro_congr δ' e.1]; exact h2, by rw [e.2]; exact h3⟩

theorem Good.ex {o i'} {l : List Res} (h0 : l ≠ []) (h : ∀ x ∈ l, Good δ' In o i' x) :
    ∃ u r' o', some (u, r') ∈ l ∧ ro δ' o u = some o' ∧ In i' (nr r') o' := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h0
  obtain ⟨u, r', o', rfl, h2, h3⟩ := h x hx
  exact ⟨u, r', o', hx, h2, h3⟩

/-- one exact step inside the certificate -/
theorem Closed.one (H : Closed δ z δ' z' In) {i r o τ σ i'} (hI : In i (nr r) o) (hσ : lt (nt τ) = some σ) (hδ : δ i σ = some i') :
    ∃ u r' o', some (u, r') ∈ stp pe r τ ∧ ro δ' o u = some o' ∧ In i' (nr r') o' := by
  have h1 : nr r = nr (nr r) := by obtain ⟨md, ops⟩ := r; cases md <;> simp [nr, no, ab_ab]
  exact Good.ex (stp_ne r τ) (Good.cov (stp_cov h1 (nt_nt τ).symm) (H.step i _ o σ i' hI hδ _ (vals_ok hσ)))

theorem Run_nil {r t} (h0 : r ≠ (.C, [])) (h : Run r [p 1] t) : Run r [] t := by
  obtain ⟨md, ops⟩ := r
  cases md with
  | Z c K => obtain ⟨t₀, h1, h2⟩ := h; exact ⟨t₀, .nil h1, h2⟩
  | C =>
    cases ops with
    | nil => exact absurd rfl h0
    | cons x ops => obtain ⟨b, k⟩ := x; cases b <;> exact h

theorem Closed.main (H : Closed δ z δ' z' In) :
    ∀ (s : List Tok) (r : Rdr) (i o : ℕ), In i (nr r) o → acc δ z i s → ∃ t, Run r s t ∧ acc δ' z' o t
  | [], r, i, o, hI, ha => by
    -- the end: `a` again and again
    have key : ∀ (N : ℕ) (r : Rdr) (i o : ℕ), mu r ≤ N → In i (nr r) o → z i = true → ∃ t, Run r [] t ∧ acc δ' z' o t := by
      intro N
      induction N with
      | zero =>
        intro r i o hN hI hz
        by_cases h0 : r = (.C, [])
        · subst h0; exact ⟨[], rfl, H.fin i o hI hz⟩
        · obtain ⟨i', h1, -⟩ := H.z0 i hz
          obtain ⟨u, r', o', h3, -, -⟩ := H.one (τ := p 1) hI rfl h1
          have := stp_mu h3 h0; omega
      | succ N ih =>
        intro r i o hN hI hz
        by_cases h0 : r = (.C, [])
        · subst h0; exact ⟨[], rfl, H.fin i o hI hz⟩
        · obtain ⟨i', h1, h2⟩ := H.z0 i hz
          obtain ⟨u, r', o', h3, h4, h5⟩ := H.one (τ := p 1) hI rfl h1
          obtain ⟨t, h6, h7⟩ := ih r' i' o' (by have := stp_mu h3 h0; omega) h5 h2
          exact ⟨u ++ t, Run_nil h0 (stp_sound h3 h6), acc_append δ' z' h4 h7⟩
    exact key (mu r) r i o (Nat.le_refl _) hI ha
  | τ :: s, r, i, o, hI, ⟨σ, i', h1, h2, ha⟩ => by
    obtain ⟨u, r', o', h3, h4, h5⟩ := H.one hI h1 h2
    obtain ⟨t, h6, h7⟩ := Closed.main H s r' i' o' h5 ha
    exact ⟨u ++ t, stp_sound h3 h6, acc_append δ' z' h4 h7⟩

/-! ### The first letter of a turn -/

/-- the reader after the first letter, if that is not an `h` -/
def beg1 (prd : ℕ → List ℕ) : Tok → List Res
  | p m => [some ([], .Z 0 (m + 1), [])]
  | .B m => [some ([], .Z 0 (m + 2), [])]
  | .C m y => hn prd 0 (m + 2) y []
  | .h _ => []

/-- the reader after the first two letters `h m`, `τ` -/
def beg2 (prd : ℕ → List ℕ) (m : ℕ) : Tok → List Res
  | p y => if m % 2 = 0 then hn prd 0 (m + 1) y [] else [(push [(false, m)] (p y)).map fun x => (x.1, .C, x.2)]
  | .h y => if m % 2 = 0 then [some ([], .Z 0 (m + y + 1), [])] else [(push [(false, m)] (.h y)).map fun x => (x.1, .C, x.2)]
  | .B y => if m % 2 = 1 then [some ([], .Z 0 (m + y + 1), [])] else [(push [(false, m)] (.B y)).map fun x => (x.1, .C, x.2)]
  | .C k y => if m % 2 = 1 then hn prd 0 (m + k + 1) y [] else [(push [(false, m)] (.C k y)).map fun x => (x.1, .C, x.2)]

theorem hn_turn {L y u r'} (h : some (u, r') ∈ hn pe 0 L y []) {s t} (h1 : Run r' s t) : Out (.H 0 L y) s (u ++ t) := by
  obtain ⟨t₀, h2, h3⟩ := hn_sound h h1
  simp only [ap, Option.some.injEq] at h3
  rwa [← h3]

theorem Z_turn {K u r'} (h : some (u, r') ∈ [some (([] : List Tok), ((Md.Z 0 K, []) : Rdr))]) {s t} (h1 : Run r' s t) : Out (.Z 0 K) s (u ++ t) := by
  simp only [List.mem_singleton, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨t₀, h2, h3⟩ := h1
  simp only [ap, Option.some.injEq] at h3
  rwa [List.nil_append, ← h3]

theorem push_turn {m τ u r'} (h : some (u, r') ∈ [(push [(false, m)] τ).map fun x => (x.1, ((Md.C, x.2) : Rdr))]) {s t} (h1 : Run r' s t) :
    Turn (.h m :: τ :: s) (u ++ t) := by
  obtain ⟨⟨u', ops'⟩, h2, h3⟩ := Option.map_eq_some_iff.1 (List.mem_singleton.1 h).symm
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  have := push_sound h2 h1
  simp only [ap, opf] at this
  exact .h (by simpa using this)

theorem beg1_sound {τ u r'} (h : some (u, r') ∈ beg1 pe τ) {s t} (h1 : Run r' s t) : Turn (τ :: s) (u ++ t) := by
  cases τ with
  | p m => exact .p (Z_turn h h1)
  | B m => exact .B (Z_turn h h1)
  | C m y => exact .C (hn_turn h h1)
  | h m => simp [beg1] at h

theorem beg2_sound {m τ u r'} (h : some (u, r') ∈ beg2 pe m τ) {s t} (h1 : Run r' s t) : Turn (.h m :: τ :: s) (u ++ t) := by
  cases τ <;> simp only [beg2] at h <;> split_ifs at h with hm
  · exact .hp hm (hn_turn h h1)
  · exact push_turn h h1
  · exact .hh hm (Z_turn h h1)
  · exact push_turn h h1
  · exact .hB hm (Z_turn h h1)
  · exact push_turn h h1
  · exact .hC hm (hn_turn h h1)
  · exact push_turn h h1

theorem beg2_ne {m τ} : beg2 pe m τ ≠ [] := by cases τ <;> simp only [beg2] <;> split_ifs <;> first | exact hn_ne | simp

theorem beg1_cov {τ τ' : Tok} (hτ : nt τ = nt τ') : Cov (beg1 pe τ) (beg1 pa τ') := by
  cases τ <;> cases τ' <;> simp only [nt, reduceCtorEq, Tok.p.injEq, Tok.h.injEq, Tok.B.injEq, Tok.C.injEq] at hτ
  · exact Cov.one (by simp [nz, nr, ab_add hτ (rfl : ab 1 = ab 1)])
  · intro x hx; simp [beg1] at hx
  · exact Cov.one (by simp [nz, nr, ab_add hτ (rfl : ab 2 = ab 2)])
  · exact hn_cov rfl (ab_add hτ.1 rfl) hτ.2 rfl

theorem beg2_cov {m m' : ℕ} {τ τ' : Tok} (hm : ab m = ab m') (hτ : nt τ = nt τ') : Cov (beg2 pe m τ) (beg2 pa m' τ') := by
  have h2 := ab_mod hm
  have h1 : ab 1 = ab 1 := rfl
  have key : ∀ {τ τ'}, nt τ = nt τ' → Cov [(push [(false, m)] τ).map fun x => (x.1, ((Md.C, x.2) : Rdr))]
      [(push [(false, m')] τ').map fun x => (x.1, ((Md.C, x.2) : Rdr))] := fun hτ =>
    Cov.one (map_congr (push_congr hτ (by simp [no, hm])) fun a a' h => by
      simp only [nq, Prod.mk.injEq] at h; simp only [nr, h.1, h.2])
  cases τ <;> cases τ' <;> simp only [nt, reduceCtorEq, Tok.p.injEq, Tok.h.injEq, Tok.B.injEq, Tok.C.injEq] at hτ <;>
    simp only [beg2, ← h2] <;> split_ifs
  · exact hn_cov rfl (ab_add hm h1) hτ rfl
  · exact key (by simp [nt, hτ])
  · exact Cov.one (by simp [nz, nr, ab_add (ab_add hm hτ) h1])
  · exact key (by simp [nt, hτ])
  · exact Cov.one (by simp [nz, nr, ab_add (ab_add hm hτ) h1])
  · exact key (by simp [nt, hτ])
  · exact hn_cov rfl (ab_add (ab_add hm hτ.1) h1) hτ.2 rfl
  · exact key (by simp [nt, hτ])

variable (δ δ' In) in
/-- all beginnings of a turn are in `In` -/
structure Begins (q : ℕ) : Prop where
  b1 : ∀ σ i', δ q σ = some i' → ∀ τ ∈ vals σ, ∀ x ∈ beg1 pa τ, Good δ' In q i' x
  b2 : ∀ σ i', δ q σ = some i' → ∀ m, .h m ∈ vals σ → ∀ σ₂ i₂, δ i' σ₂ = some i₂ → ∀ τ ∈ vals σ₂, ∀ x ∈ beg2 pa m τ, Good δ' In q i₂ x

/-- **One turn.** Every stream accepted by `δ` has a next stream, and that is accepted by `δ'`. -/
theorem Closed.turn (H : Closed δ z δ' z' In) {q : ℕ} (hq : z q = false) (hb : Begins δ δ' In q) :
    ∀ s, acc δ z q s → ∃ t, Turn s t ∧ acc δ' z' q t := by
  have two : ∀ {m σ i' τ σ₂ i₂ s}, lt (nt (.h m)) = some σ → δ q σ = some i' → lt (nt τ) = some σ₂ → δ i' σ₂ = some i₂ → acc δ z i₂ s →
      ∃ t, Turn (.h m :: τ :: s) t ∧ acc δ' z' q t := by
    intro m σ i' τ σ₂ i₂ s h1 h2 h3 h4 ha
    obtain ⟨u, r', o', h5, h6, h7⟩ := Good.ex beg2_ne
      (Good.cov (beg2_cov (ab_ab m).symm (nt_nt τ).symm) (hb.b2 σ i' h2 (ab m) (vals_ok h1) σ₂ i₂ h4 _ (vals_ok h3)))
    obtain ⟨t, h8, h9⟩ := H.main s r' i₂ o' h7 ha
    exact ⟨u ++ t, beg2_sound h5 h8, acc_append δ' z' h6 h9⟩
  have one : ∀ {τ σ i' s}, beg1 pe τ ≠ [] → lt (nt τ) = some σ → δ q σ = some i' → acc δ z i' s → ∃ t, Turn (τ :: s) t ∧ acc δ' z' q t := by
    intro τ σ i' s h0 h1 h2 ha
    obtain ⟨u, r', o', h5, h6, h7⟩ := Good.ex h0 (Good.cov (beg1_cov (nt_nt τ).symm) (hb.b1 σ i' h2 _ (vals_ok h1)))
    obtain ⟨t, h8, h9⟩ := H.main s r' i' o' h7 ha
    exact ⟨u ++ t, beg1_sound h5 h8, acc_append δ' z' h6 h9⟩
  intro s hs
  match s, hs with
  | [], hs => simp [acc, hq] at hs
  | p m :: s, ⟨σ, i', h1, h2, ha⟩ => exact one (by simp [beg1]) h1 h2 ha
  | .B m :: s, ⟨σ, i', h1, h2, ha⟩ => exact one (by simp [beg1]) h1 h2 ha
  | .C m y :: s, ⟨σ, i', h1, h2, ha⟩ => exact one hn_ne h1 h2 ha
  | [.h m], ⟨σ, i', h1, h2, ha⟩ =>
    obtain ⟨i₂, h3, h4⟩ := H.z0 i' ha
    obtain ⟨t, h5, h6⟩ := two (τ := p 1) (s := []) h1 h2 rfl h3 h4
    exact ⟨t, .hn h5, h6⟩
  | .h m :: τ :: s, ⟨σ, i', h1, h2, σ₂, i₂, h3, h4, ha⟩ => exact two h1 h2 h3 h4 ha

/-- streams that the machine reaches from `s₀` -/
inductive Reach (s₀ : List Tok) : List Tok → Prop where
  | refl : Reach s₀ s₀
  | turn {s t} : Reach s₀ s → Turn s t → Reach s₀ t

/-- **Theorem C.** An automaton `δ, z` with start `q`, a closed set `In` of configurations with outputs in `δ', z'`, and one stream of the
real run that `δ` accepts give `H2`, if no stream of the real run is accepted by `δ'` only. -/
theorem thmC (H : Closed δ z δ' z' In) {q : ℕ} (hq : z q = false) (hb : Begins δ δ' In q)
    (f n : ℕ) (s₀ : List Tok) (h0 : turns f n [p 4] = some s₀) (hi : acc δ z q s₀)
    (hQ : ∀ s, Reach s₀ s → acc δ' z' q s → acc δ z q s) :
    ∀ (n : ℕ) (l r : List OMA.S_bb25_3rb1lb.Symbol), OMA.S_bb25_3rb1lb.run n ≠ some ⟨.B, .s1 :: .s3 :: l, .s2, r⟩ :=
  thmA (fun s => Reach s₀ s ∧ acc δ z q s) f n s₀ h0 ⟨.refl, hi⟩ fun s hs => by
    obtain ⟨t, h1, h2⟩ := H.turn hq hb s hs.2
    exact ⟨t, h1, hs.1.turn h1, hQ t (hs.1.turn h1) h2⟩

end BB31.Cert

namespace BB31.Chk
open BB31.Cert
open Tok (p)

/-! ## A certificate as a table of numbers -/

/-- `f 0 ∧ f 1 ∧ ... ∧ f (n-1)` -/
def allN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allN n f

theorem allN_iff : ∀ {n f}, allN n f = true → ∀ k, k < n → f k = true
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, f, h, k, hk => by
    simp only [allN, Bool.and_eq_true] at h
    by_cases h1 : k = n
    · exact h1 ▸ h.1
    · exact allN_iff h.2 k (by omega)

/-- evaluate `x` first -/
def fc (x : ℕ) (f : ℕ → Bool) : Bool := match x with
  | 0 => f 0
  | m + 1 => f (m + 1)

theorem fc_eq (x f) : fc x f = f x := by cases x <;> rfl

/-- field number `k` of width `w` -/
def fld (T w k : ℕ) : ℕ := (T >>> (w * k)) % 2 ^ w

/-- bit `k` -/
def bit (m k : ℕ) : Bool := Nat.beq ((m >>> k) % 2) 1

/-- the data: `N` input states (the output automaton has one more state `N`, for exceptions; the table below has none), `R` readers.
`d`: transitions, field 0 = not allowed, 1 = exception, k + 2 = state k. `zT`: states where a a a ... may follow for ever.
`rd`: readers, `rt`: for reader and letter the possible (output letters, next reader), `x`: row number + 1 of a pair (state, reader), `m`: rows, a set of output states each. -/
structure Tab where
  (N R w v d zT x m : ℕ)
  rd : List Rdr
  rt : List (List (List (List ℕ × ℕ)))

variable (T : Tab)

def dl (i σ : ℕ) : Option ℕ := if σ < 12 ∧ i < T.N then
    match fld T.d T.w (12 * i + σ) with | 0 => none | 1 => none | k + 2 => some k
  else none

def dl' (o σ : ℕ) : Option ℕ := if σ < 12 then if o < T.N then
      match fld T.d T.w (12 * o + σ) with | 0 => none | 1 => some T.N | k + 2 => some k
    else some T.N
  else none

def zz (i : ℕ) : Bool := Nat.blt i T.N && bit T.zT i
def zz' (o : ℕ) : Bool := bit (T.zT + 2 ^ T.N) o

def mask (i ρ : ℕ) : ℕ := if i < T.N ∧ ρ < T.R then
    match fld T.x T.v (T.R * i + ρ) with | 0 => 0 | k + 1 => fld T.m (T.N + 1) k
  else 0

def rdr (ρ : ℕ) : Rdr := T.rd.getD ρ (.Z 0 0, [])
def rtr (ρ σ : ℕ) : List (List ℕ × ℕ) := (T.rt.getD ρ []).getD σ []

def InT (i : ℕ) (r : Rdr) (o : ℕ) : Prop := ∃ ρ, rdr T ρ = r ∧ bit (mask T i ρ) o = true

/-- codes of output letters -/
def cds : List Tok → Option (List ℕ)
  | [] => some []
  | τ :: u => (lt (nt τ)).bind fun σ => (cds u).map (σ :: ·)

/-- run of an automaton over codes -/
def rol (δ : ℕ → ℕ → Option ℕ) : ℕ → List ℕ → Option ℕ
  | o, [] => some o
  | o, σ :: c => (δ o σ).bind fun o' => rol δ o' c

theorem rol_ro {δ : ℕ → ℕ → Option ℕ} : ∀ {u c o}, cds u = some c → ro δ o u = rol δ o c
  | [], c, o, h => by simp only [cds, Option.some.injEq] at h; subst h; rfl
  | τ :: u, c, o, h => by
    simp only [cds] at h
    obtain ⟨σ, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    simp only [ro, h1, Option.bind_some, rol]
    congr 1; funext o'; exact rol_ro h3

/-- the reader table is right -/
def chkR : Bool := allN T.R fun ρ => allN 12 fun σ => (rtr T ρ σ).isEmpty ||
  (vals σ).all fun τ => (stp pa (rdr T ρ) τ).all fun x => match x with
    | none => false
    | some (u, r') => (rtr T ρ σ).any fun e => cds u == some e.1 && nr r' == rdr T e.2

/-- every output state in `m` goes with the letters `c` to a state in `m'` -/
def img (m : ℕ) (c : List ℕ) (m' : ℕ) : Bool := match c with
  | [] => Nat.beq (m &&& m') m
  | c => allN (T.N + 1) fun o => !(bit m o) || match rol (dl' T) o c with
    | none => false
    | some o' => bit m' o'

/-- the rows from state `a` on, `n` states -/
def chkC (a n : ℕ) : Bool := allN n fun i => allN T.R fun ρ => fc (mask T (a + i) ρ) fun m => Nat.beq m 0 || allN 12 fun σ => match dl T (a + i) σ with
  | none => true
  | some i' => !(rtr T ρ σ).isEmpty && (rtr T ρ σ).all fun e => fc (mask T i' e.2) fun m' => img T m e.1 m'

def chkZ : Bool := (allN T.N fun i => !(zz T i) || match dl T i 0 with | none => false | some i' => zz T i') &&
  allN T.R fun ρ => !(rdr T ρ == (.C, [])) || allN T.N fun i => !(zz T i) || (mask T i ρ &&& (T.zT + 2 ^ T.N)) == mask T i ρ

def gd (o i' : ℕ) (x : Option (List Tok × Rdr)) : Bool := match x with
  | none => false
  | some (u, r') => match cds u with
    | none => false
    | some c => match rol (dl' T) o c with
      | none => false
      | some o' => !(allN T.R fun ρ => !(rdr T ρ == nr r' && bit (mask T i' ρ) o'))

def chkB (q : ℕ) : Bool := allN 12 fun σ => match dl T q σ with
  | none => true
  | some i' => (vals σ).all fun τ => (beg1 pa τ).all (gd T q i') && match τ with
    | .h m => allN 12 fun σ₂ => match dl T i' σ₂ with
      | none => true
      | some i₂ => (vals σ₂).all fun τ₂ => (beg2 pa m τ₂).all (gd T q i₂)
    | _ => true

/-- the automaton accepts a stream -/
def accb : ℕ → List Tok → Bool
  | i, [] => zz T i
  | i, τ :: s => match lt (nt τ) with
    | none => false
    | some σ => match dl T i σ with
      | none => false
      | some i' => accb i' s

variable {T}

theorem accb_acc : ∀ {s i}, accb T i s = true → acc (dl T) (zz T) i s
  | [], i, h => h
  | τ :: s, i, h => by
    simp only [accb] at h
    split at h
    · simp at h
    · rename_i σ h1
      split at h
      · simp at h
      · rename_i i' h2
        exact ⟨σ, i', h1, h2, accb_acc h⟩

theorem dl_lt {i σ i'} (h : dl T i σ = some i') : σ < 12 ∧ i < T.N := by
  unfold dl at h; split_ifs at h with h1; exact h1

theorem bit_iff {m k} : bit m k = true ↔ m.testBit k = true := by
  rw [bit, Nat.beq_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.shiftRight_eq_div_pow]

theorem bit_zero (k) : bit 0 k = false := by rw [bit, Nat.zero_shiftRight]; rfl

theorem mask_lt (i ρ) : mask T i ρ < 2 ^ (T.N + 1) := by
  unfold mask
  split_ifs
  · split
    · exact Nat.two_pow_pos _
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.two_pow_pos _

theorem mask_bit {i ρ o} (h : bit (mask T i ρ) o = true) : i < T.N ∧ ρ < T.R ∧ o < T.N + 1 := by
  have h1 : i < T.N ∧ ρ < T.R := Classical.byContradiction fun h2 => by
    rw [mask, if_neg h2, bit_zero] at h
    exact Bool.false_ne_true h
  refine ⟨h1.1, h1.2, Classical.byContradiction fun h2 => ?_⟩
  rw [bit_iff, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_lt i ρ) (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h2)))] at h
  exact Bool.false_ne_true h

theorem bit_sub {m m' k} (h : m &&& m' = m) (hk : bit m k = true) : bit m' k = true := by
  rw [bit_iff] at hk ⊢
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at hk
  exact hk.2

theorem img_sound {m c m' o} (h : img T m c m' = true) (ho : bit m o = true) (hN : o < T.N + 1) : ∃ o', rol (dl' T) o c = some o' ∧ bit m' o' = true := by
  unfold img at h
  split at h
  · exact ⟨o, rfl, bit_sub (Nat.eq_of_beq_eq_true h) ho⟩
  · have h1 := allN_iff h o hN
    simp only [ho, Bool.not_true, Bool.false_or] at h1
    split at h1
    · simp at h1
    · rename_i o' h2; exact ⟨o', h2, h1⟩

theorem gd_sound {o i' x} (h : gd T o i' x = true) : Good (dl' T) (InT T) o i' x := by
  unfold gd at h
  split at h
  · simp at h
  · rename_i u r'
    split at h
    · simp at h
    · rename_i c h1
      split at h
      · simp at h
      · rename_i o' h2
        refine Classical.byContradiction fun h3 => ?_
        have h4 : allN T.R (fun ρ => !(rdr T ρ == nr r' && bit (mask T i' ρ) o')) = true := by
          have : ∀ n, allN n (fun ρ => !(rdr T ρ == nr r' && bit (mask T i' ρ) o')) = true := by
            intro n
            induction n with
            | zero => rfl
            | succ n ih =>
              simp only [allN, ih, Bool.and_true, Bool.not_eq_true']
              refine Bool.eq_false_iff.2 fun h5 => ?_
              rw [Bool.and_eq_true] at h5
              exact h3 ⟨u, r', o', rfl, by rw [rol_ro h1, h2], n, by simpa using h5.1, h5.2⟩
          exact this _
        rw [h4] at h; simp at h

/-- **Soundness of the table check.** -/
theorem closed (hR : chkR T = true) (hZ : chkZ T = true) (hC : ∀ i, i < T.N → ∃ a n k, k < n ∧ i = a + k ∧ chkC T a n = true) :
    Closed (dl T) (zz T) (dl' T) (zz' T) (InT T) := by
  simp only [chkZ, Bool.and_eq_true] at hZ
  refine ⟨fun i hi => ?_, fun i o hI hi => ?_, fun i r o σ i' hI hδ τ hτ x hx => ?_⟩
  · have h1 : i < T.N := by simp only [zz, Bool.and_eq_true] at hi; exact Nat.blt_eq.mp hi.1
    have h2 := allN_iff hZ.1 i h1
    simp only [hi, Bool.not_true, Bool.false_or] at h2
    split at h2
    · simp at h2
    · rename_i i' h3; exact ⟨i', h3, h2⟩
  · obtain ⟨ρ, h1, h2⟩ := hI
    obtain ⟨h3, h4, h5⟩ := mask_bit h2
    have h6 := allN_iff hZ.2 ρ h4
    rw [h1] at h6
    simp only [BEq.rfl, Bool.not_true, Bool.false_or] at h6
    have h7 := allN_iff h6 i h3
    simp only [hi, Bool.not_true, Bool.false_or, beq_iff_eq] at h7
    exact bit_sub h7 h2
  · obtain ⟨ρ, rfl, h2⟩ := hI
    obtain ⟨h3, h4, h5⟩ := mask_bit h2
    obtain ⟨a, n, k, hk, rfl, hc⟩ := hC i h3
    have h6 := allN_iff (allN_iff hc k hk) ρ h4
    rw [fc_eq, Bool.or_eq_true] at h6
    rcases h6 with h6 | h6
    · rw [Nat.eq_of_beq_eq_true h6, bit_zero] at h2; simp at h2
    · have h7 := allN_iff h6 σ (dl_lt hδ).1
      simp only [hδ, Bool.and_eq_true, List.all_eq_true] at h7
      have h8 := allN_iff (allN_iff hR ρ h4) σ (dl_lt hδ).1
      rw [Bool.or_eq_true] at h8
      rcases h8 with h8 | h8
      · rw [h8] at h7; simp at h7
      · simp only [List.all_eq_true] at h8
        have h9 := h8 τ hτ x hx
        cases x with
        | none => simp at h9
        | some y =>
          obtain ⟨u, r'⟩ := y
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h9
          obtain ⟨e, he, h10, h11⟩ := h9
          have h12 := h7.2 e he
          rw [fc_eq] at h12
          obtain ⟨o', h13, h14⟩ := img_sound h12 h2 h5
          exact ⟨u, r', o', rfl, by rw [rol_ro h10, h13], e.2, h11.symm, h14⟩

theorem begins {q} (h : chkB T q = true) : Begins (dl T) (dl' T) (InT T) q := by
  refine ⟨fun σ i' hδ τ hτ x hx => ?_, fun σ i' hδ m hm σ₂ i₂ hδ₂ τ hτ x hx => ?_⟩
  · have h1 := allN_iff h σ (dl_lt hδ).1
    simp only [hδ, List.all_eq_true, Bool.and_eq_true] at h1
    exact gd_sound ((h1 τ hτ).1 x hx)
  · have h1 := allN_iff h σ (dl_lt hδ).1
    simp only [hδ, List.all_eq_true, Bool.and_eq_true] at h1
    have h2 := allN_iff (h1 _ hm).2 σ₂ (dl_lt hδ₂).1
    simp only [hδ₂, List.all_eq_true] at h2
    exact gd_sound (h2 τ hτ x hx)

end BB31.Chk

namespace BB31.Data
open BB31.Cert BB31.Chk

/-- 166 states, 81 readers, 1100 rows, 10680 configurations -/
def tab : Tab where
  N := 166
  R := 81
  w := 8
  v := 11
  d := 0x8a9e3b2d9f9f7300000000000000000000006900000000008a0000009f9f73000000000055000000a6a62e00000000000053000000009c0000000000000000000000a50000000000799e00008c8c48007e7e2d11665d722d0b0b0a0000000000119e000047477a0000000000110000004a4a2d00000000005500000096968700000000006c9e3b2d4d4d0a00000000008a9e00009f9f730000000000008100000000890000000000118b00005050a00000000000009e00000000940000000000595d722d0b0b730000000000000000000000a100000000000000000000635200000000006c9e3b2d99990a00000000008a003b2d9f9f7300000000000081000000004600000000009d9e000098988600000000009d0000006d6d8600000000001100000031313000000000000000000000005800000000001100000020205200000000000081000000009b00000000001000000074740e00000000005500000070702e0000000000599e00004b4b7300000000006c5d722d4d4d73000000000000000000008e5200000000001100000045452a00000000000081000000009100000000009d003b2da3a38600000000001f00000023238600000000000000000000008d000000000000000000004a0000000000001f9e0000929248000000000000000000003228000000000000000000000018000000000024000000a2a2480000000000799e00007b7b480000000000008100000000a7007e7e2d11665d722d4d4d0a0000000000110000007e7e870000000000240000006a6a480000000000130000008585520000000000110000006363520000000000000000000000840000000000000000000000830000000000550000008282520000000000000000000000950000000000595d00000b0b730000000000008100000000a100000000000081000000008000000000000000000000007f0000000000119e00004747970000000000100000006f6f2e0000000000660000004d4d7300000000000000000000009300000000001f9e00007b7b480000000000599e3b2d4b4b730000000000550000001b1b000000000000101500006f6f770000000000000000000000760000000000590000000b0b7300000000000000000000009000000000006700000075755200000000000000000000003e0000000000590000005e5e4f007e7e2d11665d652a0b0b0a0000000000009e0000000071000000000000000000006e2d0000000000590000006d6d860000000000110000004747520000000000119e000047476b00000000005500000096962e000000000024000000989886001b1b0011665d652a0b0b730000000000008100000000680000000000110000007e7e2d00000000000081000000007c00000000001100000027272d0000000000110000003d3d2d00000000001100000000632800000000000000000000006400000000001100000065652a0000000000100000006f6f620000000000118b00005050030000000000000000000061520000000000119e000047478800000000000000000000007d00000000000000000000005100000000000000000000452a00000000000000000000005c001b1b0011419e3b2d40407300000000000000000000005b00000000008a0000005a5a7300000000002400000056564800000000001153000047475700000000005500000054542e00000000001153000047475f00000000002400000038382800000000000000000000988600000000000000000000003500000000006700000050504f00000000000000000000002c00000000000000000000007c00000000004e9e652a4d4d0a000000000000000000000089001b1b001141003b2d40407300000000000000000000006000000000001100000047472800000000000000000000001d0000000000005300000000460000000000000000000000440000000000000000000000430000000000110000008e8e000000000000a4003b2d4242860000000000110000008e8e5200000000000000000000342d000000000000000000006328001b1b0011419e3b2d40400300000000000000000000492d00000000000000000000003c000000000000000000003b2d0000000000000000000000780000000000550000003a3a870000000000005300000000390000000000110000001b1b4c0000000000119e000047473700000000001100000036362800000000001f9e3b2d33334800000000001153000047472f00000000001100000031312e00000000001104000047472b0000000000000000000029280000000000269e3b2d25258600000000000000000000003f00000000001f003b2d2323860000000000000000000000220000000000240000009a9a2800000000000015000000002100000000008f003b2d20205200000000000000000000270000000000001f9e3b2d1e1e860000000000550000007e7e2d00000000000053000000001c0000000000110000001b1b000000000000110000007e7e2e00000000000000000000001a00000000001100000019192d0000000000101500001717070000000000001500000000160000000000590400000b0b030000000000550000000c0c5200000000001115000082821600000000000015000000001400000000001300342d1212520000000000110000007e082e007e7e2d110d040c520b0b030000000000100000000f0f0e007e7e2d110d5d0c520b0b0a0908080706050400000b0b03
  zT := 0x3fffffdfff7fffffdfffffffffffffbffffff77ffe
  x := 0x8980000000000112c0000000000000000000000000000011280000000000000000000000000000000000000000000000000001124000000000000000000000224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111c000000000022300000000000000000000000000000000000000000000000000000000000000000000088a0000000000000000000000000000000000000044400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022180000000000442000000000008820000000000000000440000000000000000000000000000000000000000000000000000043f000000000000000000000087c000000000000000000000000000000000000000000000000000000000000000000000000000010f4000000010f00000000000000000000000000000000000000000000000000876000000000000000000000000000000000000000000000000000087400000000000000000000010e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000870000000000000000000000000000000000000000000010dc000000000000000000000000000000000000000000000000000000000000000000000000000021b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d4000000000021a000000000000000000000000000000219800000000000000000000000000000000000000000000000000021900000000000000000000004310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002180000000000042f00000000000000000000000000000042e000000000000000000000000000000000000000000000000000042d000000000000000000000085800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042b00000000000854000000000010a40000000000000000850000000000000000000000000000000000000000000000000000084e000000000000000000000109800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084a0000000000109000000000000000000000000000000108c0000000000000000000000000000000000000000000000000001088000000000000000000000210800000000000000000000000000000000000000000000000000000000000000000000000000004200000000041f83c000000000000000000000000000000000000000000000020e800000000000000000000000000000000000000000000000000020e000000000000000000000041b000000000000000000000000000000000000000000000000000000000000000000000000000008340000000083200000000000000000000000000000000000000000000000004180000000000000000000000000000000000000000000000000000417000000000000000000000082c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041500000000000828000000000000000000000000000000826000000000000000000000000000000000000000000000000000000000000000000000000000010480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008220000000000104000000000000000000000000000000103c0000000000000000000000000000000000000000000000000001038000000000000000000000206800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000103000000000002058000000000000000000000000000002050000000000000000000000000000000000000000000000000000204800000000000000000000040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020380000000000406000000000000000000000000000000405000000000000000000000000000000000000000000000000000040400000000000000000000008060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004020000000000080200000000000000000000000000000080000000000000000000000000000000000000000000000000000007fe0000000000000000000000ff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fa00000000000ff000000000001fd800000fe800000000fe40000000000000000000000000000000000000000000000000000fe000000000fdc000007ec001fa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd000000000001f98000000000000000000000000000000000000000000000000000000000000000000007e4000000000000000000000000000000000000003f1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc000000000001f7800000fb8000000000000000000000000000000000000000000000000000000000000000fb400000000fb000000000000000007d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ea000000000007d200000000000fa000000000000000007ce00000000000000000000000000000000000000000000000000007cc0000000000000000000000f940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c800000000000f8c00000000001f100000000000000000f840000000000000000000000000000000000000000000000000000f800000000000000000000001ef8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7800000000001ee8000000000000000000000000000001ee000000000000000000000000000000000000000000000000000000000000000000000000000003db0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ed000000000003d9000000000007b000000000000000003d700000000000000000000000000000000000000000000000000003d600000000000000000000007aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d4000000000007a600000000000f48000007a2000000007a0000000000000000000000000000000000000000000000000000079e0000000079c000003cd000f3000000000000000000000000000000000000000000000000000000000000000000000000000001e5800000f29e480000000000000000000000000000000000000000000000000f200000000000000000000000000000000000000000000000000000f1c0000000000000000000001e30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f14003c4000001e18000000000000000000000000000001e100000000000000000000000000000000000000000000000000001e080000000000000000000003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001df800000000003be0000000000077a000003bc000000003bb00000000000000000000000000000000000000000000000000003ba000000003b9000001dc00076e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b60000000000076a00000000000000000000000000000076800000000000000000000000000000000000000000000000000000000000000000000000000000ecc00000000000000000000000000000000000000000000000000000000000000000000000000001d9000000001d880000000000000000000000000000000000000000000000000ec000000000000000000000000000000000000000000000000000000000000000000000000000001d7800000000000000000000000000000000000000000000000000000000000000000000000000003ae0000000000000000000000000000000000000000000000000000000000001d6800000000000000000000000000000000000000000000000000000000000000000000000000003ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5800000000003aa0000000000075200000000000000003a800000000000000000000000000000000000000000000000000003a7000000000000000000000074c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a50000000000074800000000000e8c000000000000000074400000000000000000000000000000000000000000000000000007420000000000000000000000e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073e00000000000e7800000000001ce800000000000000000000000000000000000000000000000000000039c00000000000000001cd80000000000000000001cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e6400000000001cc00000000000397000001cb00072a001ca00000000000000000000000000000000000000000000000000001c9800000001c9000000e44003900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c78000000000038e00000000000000000000000000000038d000000000000000000000000000000000000000000000000000038c000000000000000000000071600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038a0000000000071200000000000000000000000000000071000000000000000000000000000000000000000000000000000000000000000000000000000000e1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070c00000000000e14000000000000000000000000000000e1000000000000000000000000000000000000000000000000000000000000000000000000000001c18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0800000000001c080000000000380000001bf800000001bf00000000000000000000000000000000000000000000000000001be800000001be0000000000037b000000000000000000000000000000000000000000000000000000000000000000000000000006f4000000000000000000000000000000000000000000000000000000000000379000000000000000000000000000000000000000000000000000000000000000000000000000006f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000377000000000006ec0000000000000000000000000000006ea00000000000000000000000000000000000000000000000000006e80000000000000000000000dcc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e400000000000dc400000000001b800000000000000000dbc0000000000000000000000000000000000000000000000000000db800000000db400000000001b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dac000006d4001b48000000000000000000000000000001b40000000000000000000000000000000000006ce000000006cc0000036500000000000000000003640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b180000000000362000000000006c20000000000000000360000000000000000000000000000000000000000000000000000035f00000000000000000000006bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035d000000000006b80000000000000000000000000000006b600000000000000000000000000000000000000000000000000000000000000000000000000000d680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b200000000000d60000000000000000000000000000000d5c00000000000000000000000000000000000000000000000000000000000000000000000000001ab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d5400000000001aa0000000000035300000000000000001a900000000000000000000000000000000000000000000000000001a880000000000000000000003500000000000000000000000000000000000000000000000000000000000000000000000000000069e00000000000000000000000000000000000000000000000000000000000034e0000000000000000000000000000000000000000000000000000000000000000000000000000069a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034c0000000000069600000000000d28000000000000000069200000000000000000000000000000000000000000000000000006900000000000000000000000d1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068c00000000000d1400000000001a2000000000000000000000000000000000000000000000000000000034300000000000000001a100000000000000000001a08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000000067e0019f000000cf40033c6760019d0000000019c800000000000000000000000000000000000000000000006700019b80066c0019a800000cd000333000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000199000000000000000000000000000000000000000000003310000000000000000000000000000000000000000000000000000000000000000000000000000066000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032f0000000000000000000000000000000000000000000000000000000000000000000000000000000000197000000000000000000000000000000000000000cb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065800000000000cac0000000000195000000ca400328000c9c0000000000000000000000000000000000000000000000000000c9800000000c940000064800191800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c88000000000019080000000000000000c800000000000000000000000000000000000000000000000000000c7c00000000000000000000000031e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018e8000000000031c00000000000636000000000000000031a0000000000000000000000000000000000000000000000000000319000000003180000000000062e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000316000000000000000000000000000000000000000000000000000000000000000000000000000000000018a800000000000000000000000000000000000000c5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062600000000000c4800000000000000000000000000000000000000000000000000000000000000000000311000000000000000000000000000000000000001880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3c00000000001870000000000030d0000000000000000000000000000000000000000000000000000000618000000000000000030b000000000000000000030a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000184800000000003080000000000060e00000306000000003050000000000000000000000000000000000000000000000000000304000000003030000000000060400000000000000000000000000000000000000000000000000000000000000000000000000000c0400000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000bfc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fc00000000000bf4000000000017e00000000000000000bec0000000000000000000000000000000000000000000000000000be800000000be4000000000017c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bdc000000000017b00000000000000000000000000000017a800000000000000000000000000000000000000000000000000017a00000000000000000000002f3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000179000000000002f10000000000000000000000000000002f000000000000000000000000000000000000000000000000000002ef00000000000000000000005dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ed000000000005d80000000000000000000000000000005d600000000000000000000000000000000000000000000000000005d40000000000000000000000ba400000000000000000000000000000000000000000000000000000000000000000000000000001740000000017380000000000000000000000000000000000000000000000000b980000000000000000000000000000000000000000000000000000b94000000000000000000000172000000000000000000000000000000000000000000000000000000000000000000000000000002e3000000002e20000000000000000000000000000000000000000000000000170800000000000000000000000000000000000000000000000000017000000000000000000000002df00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016f0000000016eadc000000002db5b4000002d90000016c2d7000000000000000000000000000000000000000000000000016b2d5000000002d4000000000005a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d2000000000005a200000000000b400000059e0000000059c000000000000000000000000000000000000000000000000000059a00000000598000002cb000b2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059200000000000b200000000000163800000b1800000000b140000000000000000000000000000000000000000000000000000b1000000000b0c00000000001610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b04000000000016000000000000000000000000000000000000000000000000000000000000000000000057e000000000000000000000000000000000000002be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e800000000000000000000000000000000000000000002bc000000000000000000000000000000000000000000000000000000000000000000000000000005760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ba0000000000057200000000000ae0000000000000000056e000000000000000000000000000000000000000000000000000056c0000000056a00000000000ad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056600000000000ac8000000000015880000000000000000ac00000000000000000000000000000000000000000000000000000abc0000000000000000000001570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab40000000000156000000000002ab0000000000000000155000000000000000000000000000000000000000000000000000015480000000000000000000002a80000000000000000000000000000000000000000000000000000000000000000000000000000054e0000000054ca9400000000000000000000000000000000000000000000002a400000000000000000000000000000000000000000000000000002a3000000002a2000000000005420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00000000000053e00000000000a780000053a0000000053800000000000000000000000000000000000000000000000000005360000000053400000299000a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052e00000000000a58000000000014a800000a5000000000a4c0000000000000000000000000000000000000000000000000000a4800000000a4400000520001478000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3800000000001468000000000028c000000000000000014580000000000000000000000000000000000000000000000000001450000000000000000000000289000000000000000000000000000000000000000000000000000000000000000000000000000005100000000050e0000000000000000000000000000000000000000000000000286000000000000000000000000000000000000000000000000000028500000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002830000000000050400000000000a04000000000000000050000000000000000000000000000000000000000000000000000004fe00000000000000000000009f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fa000000000009f0000000000013d8000009e8000000009e400000000000000000000000000000000000000000000000000009e0000000009dc000004ec0013a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d00000000000139800000000000000000000000000000139000000000000000000000000000000000000000000000000000000000000000000000000000002710000000000000000000000000000000000000000000000000000000000000000004e0000000004de000000004dc9b4000000000000000000000000000000000000000000000026c000000000000000000000000000000000000000000000000000026b00000000000000000000004d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000269000000000000000000000000000000000000000000000000000000000000000000000000000000000013400000000000000000000000000000000000000099c000000000000000000000000000000000000000000000000000000000000000000000000000013300000000132a640000000000000000000000000000000000000000000000098c000000000000000000000000000000000000000000000000000098800000000000000000000013080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800000000097d2f0000000012ea5c00096d2d0004b29612b800000000000000000000000000000000000000000000000009592a80000095129800000948002510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001280000000000024f0000000000049c0000024d0000000024c000000000000000000000000000000000000000000000000000024b0000000024a000001248004900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002470000000000048c0000000000091400000488000000004860000000000000000000000000000000000000000000000000000484000000004820000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047e000000000008f8000000000011e8000008f00023b0008e800000000000000000000000000000000000000000000000000008e4000000008e00000046e0011b0000000000000000000000000000000000000000000000000000000000000000000000000000023500000000000000000000000000000000000000000000000000000000000011a000000000000000000000000000000000000000000000000000000000000000000000000000002330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001190000000000023100000000000460000000000000000022f000000000000000000000000000000000000000000000000000022e000000000000000000000045a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c000000000004560000000000000000000000000000000000000000000000000000000000000000000011522945000000000000000000000000000000000089c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044c00000000000894000000000000000000000000000000890000000000000000000000000000000000000000000000000000088c0000000000000000000001110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000884000000000011000000000000000000000000000000000000000000000000000000000000000000000043e000000000000000021e000000000000000000021d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010e00000086c0021a0000010c80043085c00216000000002150000000000000000000000000000000000000000000000085000213000848002110000000000042000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020f0000000000041c000000000008340000000000000000418000000000000000000000000000000000000000000000000000041600000000414000000000008240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000000000081c000000000010300000081400000000810000000000000000000000000000000000000000000000000000080c000000008080000000000100800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000ff8000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000fe80000000000000000000001fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd800000000001fa000000000003f2000001f8000000001f700000000000000000000000000000000000000000000000000001f6000000001f5000000000003e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f3000000000003e4000000000007c400000000000000003e000000000000000000000000000000000000000000000000000003de000000003dc000000000007b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d8000f58000007a8001e900000000000000000000000007a0000000000000000000000000000000000000000000000000000079c0000000000000000000000f3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079400000000000f2000000000001e3000000f1000000000f080000000000000000000000000000000000000000000000000000f0000000000ef800000000001de000000000000000000000000000000000000000000000000000000000000000000000000000003ba0000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000000000000000000000000000000000000000000000000000000003b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da000000000003b20000000000000000000000000000003b000000000000000000000000000000000000000000000000000003ae00000000000000000000007580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa750e9800000748e89d0000000e78000000000000000073800000000000000000000000000000000000000000000000000007340000000000000000000000e6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072c00000000000e50000000000000000000000000000000e4800000000000000000000000000000000000000000000000000000000000000000000000000001c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3800000718001c5000000e2000386708001c1000000001c0000000000000000000000000000000000000000000000006fc001be0006f4001bc000000000003760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ba00000000000372000000000006e00000036e0000000036c000000000000000000000000000000000000000000000000000036a00000000368000001b30006c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000362000000003606bc000000006b8d68000006b0000003566a800000000000000000000000000000000000000000000000003526a00000000069c00000000000d300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006940000000000000000000000000000000000000000000000000000000000000000000000000000000000348000000000000000000000000000000000000001a30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d1000000000001a100000000000340000000000000000019f000000000000000000000000000000000000000000000000000019e000000000000000000000033a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c000000000003360000000000000000000000000000003340000000000000000000000000000000000000000000000000000332000000000000000000000066000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032e0000000000065800000000000ca80000000000000000650000000000000000000000000000000000000000000000000000064c0000000000000000000000c9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064400000000000c80000000000018f00000000000000000c700000000000000000000000000000000000000000000000000000c6800000000000000000000018c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c58000000000018a000000000003120000018800000000187000000000000000000000000000000000000000000000000000018600000000185000000c2000306000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182000000c09802fe0000017e0005f4be0002f60000017a2f200000000000000000000000000000000000000000000000bc0002ee000bb0002ea000000000005d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e6000000000005c80000000000000000000000000000005c400000000000000000000000000000000000000000000000000000000000000000000000000000b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bc00000000000b70000000000016d00000000000000000b600000000000000000000000000000000000000000000000000000b5800000000000000000000016a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b48000000000016800000000000000000000000000000000000000000000000000000000000000000000059c000002cc0000000000000000000000000000002ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000164000000000002c6000000000005880000000000000000000000000000000000000000000000000000000b08000005800000000057c00000000000000000005780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ba0000000000057000000000000ad8000005680000000056400000000000000000000000000000000000000000000000000005600000000055c000002ac000aa800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055000000000000a98000000000015200000000000000000a88000000000000000000000000000000000002a0000000000000000014f000000000000000000014e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6800000530a594a000000a494828e518a2944286508a09400000000000000000000000000000000000004fc000000004f89e93c2764e89c93826e4d89a80026800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013300000099000262000001300004bc9700025a000000002580000000000000000000000000000000000000000000000095800254000948002500000012700049800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000494000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004900000000048c910000000009092000047c8f00023a4708d800000000000000000000000000000000000000000000000004688c8000004608b8000004580011500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a00000000000113000000000002240000011100000000110000000000000000000000000000000000000000000000000000010f0000000010e0000000000021a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c0000000000021600000000000428000002120008400020e000000000000000000000000000000000000000000000000000020c0000000020a0000010400040c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020400000000000404000000000000000000000000000000400000000000000000000000000000000000000ff000000000000000007f000000000000000000007e800000000000000000000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000007d800000000000000000000000000000000000000000000000000000000000000000000000000000fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c800000000000f80000000000000000000000000000000f700000000000000000000000000000000000000000000000000000f600000000000000000000001ea000000000000000000000000000000000000000000000000000000000000000000000000000003d0798f200000000000000000000000000000000000000000000000000000001e2000000000000000000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001de000000000003b80000000000000000000000000000003b400000000000000000000000000000000000000000000000000003b000000000000000000000007580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a80000000000074800000000000e80000000000000000073800000000000000000000000000000000000000000000000000007300000000072800000000000e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071800000000000e20000000000000000000000000000000e100000000000000000000000000000000000000000000000000000e000000000000000000000001be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000de000000000001ba00000000000370000001b6000000001b400000000000000000000000000000000000000000000000000001b2000000001b00000000000035c000000000000000000000000000000000000000000000000000000000000000000000000000006b0000000000000000000000000000000000000000000000000000000000000354000000000000000000000000000000000000000000000000000000000000000000000000000006a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069000000344000d00000006780019c000000cd000000000cc0000000000000000000000000000000000000000000000032c000ca000000000c90000006400018e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c60000000000018a00000000000310000000000000000018600000000000000000000000000000000000000000000000000001840000000000000000000000304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000bf0002f80000000000000000000000000000002f4000bc1762e85c8b816e2d85a8b41662c8588b015e2b8568ac00000055800000000000000000005500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a40000000000054000000000000a70000000000000000053000000000000000000000000000000000000000000000000000005280000000000000000000000a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051800000000000a20000000000014200000000000000000a0000000000000000000000000000000000000000000000000000009f000000000000000000000013c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d000000000001380000000000026c00000000000000001340000000000000000000000000000000000000000000000000000132000000000000000000000026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e00000000000258000000000000000000000000000000000000000000000000000000000000000000000950000000000000000000000000000000000000004a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c00000124000488000002400008f11c000468000000004600000000000000000000000000000000000000000000000116000450001120004400000021c0008600000000000000000000000000000000000000000000000000000000000000000010a00000000108000000001062084080000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000001fc0007e00000000000000000000000fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d80000000000000000000000000000000000000000000000000000000000001e8000000000000000000000000000000000000000000000000000000000000000000000000000003c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e0000000000003b80000000000000000000000000000003b000000000000000000000000000000000000000000000000000003a80000000000000000000000740e61c8388700de1b83686c0d61a8348680ce198328640c6188308600be1782e85c0b61682c8580ae000000560aa15029800000000000520000000000000000000000000000000510a00000000000000000000000000000000000000000000013c0004e000000000000000000000009a00000000000000000000000000000000000000000000000000000000000000000013000000000000000000000000000000000000000000000000000000000000000000000000096000000000000000000000000000000000000000000000000000000000000000000000000000941240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000011c0000000000000000000000000000000000000000000000000000000000000000000004600000000000000000228000000000000000000022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c0000000000021000000000000410000000000000000000000000000000000000000000000000000000080000000000000000003f0000000003e0000000003d0000000000000000000000000000000000000000000000000000000000000000000000000000007800000000076000000000000000000000000000000000000000000000000003a0000000000000000000000000000000000000000000000000000039000000000000000000003806e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003600000000035068000000000660c8000000620000003005e000000000000000000000000000000000000000000000000002e05a00000000058000000000000ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054000000000000a4000000000001400000009c00000000098000000000000000000000000000000000000000000000000000009400000000090000000000001180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000880000000000010800000000000200000000f80003c0000e800000000000000000000000000000000000000000000000000000e0000000000d800000068000190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e00000000000058000000000000a80000000000000000000000000000000000000000000000000000000140000000000000000009800000000000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000003c070000000000000000000000000000000000000000000000001a000000000000000000000000000000000000000000000000000001800000000000000000000160280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000002000000000000038000000180000000001400000000000000000000000000000000000000000000000000000100000000000c00000004000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  m := 0x80000000000000040000000100800000000000000100000000000000080000000201000000000000000000000000000001000000000200000000000000000000000000000000000000000400000004000000000000000000000002000000000000000000000000040000000000000000000000000000004000000000000000000000000000000000000000008000400000000020000000000000000000000000002220000000000000000000000000000000000040000002000000011000020000000008800000020100000004000000022000040000000011000000040200000000000000000000000000000000000000080000000040080000000000004000000400000001080000000000000000000000000000000000000000100000000400010000000000000000000000100000000000000040000000002000000000000000000000000000220000000000000000000000000000000000000000040000000008000000000000000000000000040000080000000000000000000000000000000000000000104000000000000000000000000000000000000080000000000000000010000000000000000010000000000000000000000000000000000000000010000000010000000000000000000000000000000000000000000000880400100000024000001008040004100000000000000000000000000000000000000000200000400040000040018000001000000402000008800000000000000000000000000000000000000001000000100000000000001000000000000000002000000000810004200010008600100200100000028400510001020008400020010c00200400200000050800a200000000000080000004000000040000000000000200000000000000000000000000000000000000000400010000000088000100000000000000000100000000000080000000020000008000000000000000000008000100000000040000010000000000000000000010000000000000000000020000000000000000000000040000000000000000000040080000000000004000000000000000000000000000100000000000000000200000000000000000000000000000000000000100040440000000000004000004008020000000000200000000000000000000000000000040000000000000040410000800000000400000010800000000080000000000000000000000000000001000000000000002000000000000000000000004000000000000000599c4dd38c9b8109e0c9c0202d494040294aa510040000000001000000008080004002008002104000080000000000000000000000000000000000000000128c626c8c4451080406660001404a020008410000200000000000000000000000000000000000000000400400008000000000000080000000000000000001042213042004b0410290100000005028000088001100000000000000000020200000008000000000000201880900849a80010040800000010000010a0000040000000000000000000000000000000000000000082040000000000000000400000000000080000000000000000000000000000000000000020000000000000000000000000000000000000000040000000000000000000000800000000000000000800000000000000200000000000000000000000000000000000000008000000044000080000000022000000080400000010000000088000100000000044000000100800000000000000000000008000000800000000100000000000000000000000000000000000000000200000002002000000000000000000001000000000000000000000011008004000020081000000102000082000440000000000000000000000000000000000004000009106800000802300000020580a08000142110110000000000000000000000000000000000000020000000020000000000000000200000000400002000000080080002000000010000000040000000000000000800000000000000000000000080000000000000000000000000000000800100000010000000000000200000000000000000000000000020000000000000000000200000000000000000020000000000000000000060000000220000400000000110000000402000010000000000400000000000000000000000800000000000000000000000040000004000200000800004000000000000000000000000000000000001000000001002000000000000000000000000000040000000008400280440100000020600000002000000400000210800500880200000040c000000040000008000004000000000000000000800000000080000010000008000000000000000000000000000000000000000010120c0000000000100000008004000000a000002000001000000000000000000100080000014000004000000000000000000000000200000000020000008000000000000000000000000000000000000000010000002000000000000000200000000000000000000200000000200004000000004080000000000000020000000000000000000000000000000000000000040146313646326b04162b23000091050380042a8001110001000000000600000040000010000000020000010884c008002010408404000000140000000000004211098010004020810808000000280000000000008000000000000000000000000000000000000000010220c000000000000000000a0040000008000002000000000000000000000000000000000000000004000000200000004000000000000000000000004000000000020000000000022000000000010000000000100000040000000000044000000000020000000000200000000000000000000000000000040000000000000040410000800000000400000010800000000080000000800000000000000000000001000000000000000404000000000000000000000080000000000000018000000080000100000000040000000100800004030000000100000200000000080000000201000008000000000000000000000000000000000400000000200400000000000000000002000010008400002000000000000000000000000000000000000800000000000080000000000000000000000800800000000000000004000000000000000000000000000008000000000000000000000000000000000000000010000020002000000000c000000800000200000000400000000004000000000000000000000008000000000000000000400000000000000000000000000000800000000000800000000000000000000000000001000000000000000000000000000000000000000002000000000400000000180000010000004000000008000000000000000000000000000000000000000010000000000080000000000000000000000000000400000010884c008012c1040a404000000140a00002000044211098010025820814808000000281400004000088022000020008000001010000000500000008000110000000000000000002020000000800000000000020441802010000800000000160080000050000244000883000000000000000000280100000020000488000000000000000000000000400200000040000810000000000000000000000000800000000000000020000000080000000000008000000000040000000000000000001000400000080000000000000000000000c0200000000080000010000000000000000000000100000000000000000000000000000000000000000200000004000000000000000000000000000000000c0000000000000000000000000000000000000000080000010000000000000000000000000000000040004482421400180843020a81000808000142002c80a0080000000020000004000000000000000000000040000000000000000400000400000000000000020000000000008000000400000004040000000040030000000000000000000000000000000000000000040000000020100010000000000000000000000002000001109000000402081080800000020000000000000802212000000804102101000000040000000000001000000000000000000202000000000000000000002000000000000000000004000000000000000000004008200000000000000000028010000000000000800010400000000000000000050020000000000001000000000000000000000000080040000000000002000000000000000000000000000000000000000004000000002000000000000000000000000000004000080000004000008000001000000000000000008000000000000000000000000000000000000000010000020002000002000c0000008000002010000044000000000041000080000000000000000080000000000010231200400080412200100008004000000000000100000000000000000000200000000000000000000000804000800201000040400000000000000000000400000008000000000000000000000000000000001006000000022000040000000011000000040200001000404400000000000040000040080200000000002000000020000000000000000010000000000000000a3189b03093502030191800048828080021500000946313606126a04060323000091050100042a000010000000000400000000000000000000000800000000600802010001000040000004000220110800204000000000000000000000000000000000001000000010010000400000002000000008000001000000000028422600c0010080402020001000a000000000000250844c018002010080404000200140000000000004000000000000000000000000400000000000000000110600000000004000880240080000004000001000000000000000000000000000100000000000000000000000080020000004000000000000000000000000000000040000800000004010000000000000004000000000080001000000008020000000000000008000000000000000000000000000000000000000010018984c528013c10c6a414020010140a028422510440000000000000000008080000002000000000000080000000100000000000000000000008000000000020c62488424d400080206000122080000085500002418c4910849a80010040c00024410000010aa000040110900101040000008080004002000002144000080000000000000000010100000004000000200000100000000000000000000000000000000000000000202412020100010c2040008144280200004804204000482404020002184080010288500400009008408000000000000000000000000400200000012010810000000000000000000000000800000000000000020000000000200000000000000000000000000000020000200004000000004002000002000000400000200000000000000000000000000000000000000000400000000000100000000000000000000000000000400000000000000000000000000000000000000000800000000002000000000000000000000000000040000000000400000000000000000000000000000000000000000800000000000000000000000000000000002000000000000000000000000000000000004000000000000010000000000000000000000000000000000000000800000020800400800400000000000040000000001000000041000801000800000000000080000000000020000000000000000000000000000080000000000080000000000000000000000000400000142313006000804020101000080050000000000001a8462600c0010080402020001000a00000000000020000000000000000004000002001000000000000040000000000000000000000000000000000000000081106000000000040008802400a00000040000010000000000000000000000000801400000000000020000000000000000000000001002000000000000040000000000040000000000000000000000000000180000400448a0019000881604000400408088208049104cc0409424dc0049020a01002a0802014a15008020000000001000000000004000000000000001000081020000400000010400200400200000040000020002040000800000020800400800400000080000040000000000010000000000000000000000000000040000000000000000000000000000000000000000080000000000010000000000000000000000020000000000400008000000208004008004000000a000004000008000100000004100080100080000014000008000000000000000000000000000000000000000010000000000004000000000000000000000000000010000000000000000000000000000000000000000020000000000000000000000000000000000000000040000000000004000000000000000000000000200000000000000800088000400040000000044000000048d02312006000804020101000080040000000000001000000000000000000000000000000000000000100064382281204101200202014028084001480020c00b1389b8710060a19d19380405212808050900a240c0104000000000040000800500a0000000000001008000000000000000000000000000000000000000020000000000200000000000000000010000004000801020008400020010c00220400200000050800b200020400108000400218004408004000000a10016400000000000000000000000000000000000000000800000000201200100011000000101400000000020800000000000000000000000000000000000000001000000000001042000000000000000000000008000000000002000008000000000000000000000200008000000004000010000000000000000000000400010000000000000000000000000002000000000000010000000000000200000000000000000000004000000000000000000000000002000000000000000010000000000000000000000000000000000000000020000000000000004000800000000000000200000080000000000000001000000000000000001000000000000200200008000000040000000100000000000000002400400010000000080000000200000000000000004000000000000000000000000400000000000000000000400000000004000080040080000000000001000000000000000000000000000100000000000000000000000000020000004000000000000000000000001020008400020010c00200400200000050800a20000000004000008000001000000000000000008000000000000000080000000000000000000002000000008800840800200082841100000010000004000901411001081000400105082200000020000008001202800000000000000000000000000000000000000400000000100900081000000000080800000000010600000000000000000000000000000000000000000800000000000001000000000000000000000004100000000000000000100000000000000000000000000800000000000000200000000000000000000000001000000000000000000000000000000000000000002008008820200000201000080004000000000100000080000000000000000000000000000000000000000100000000000020000000000000000000000000002000880c00800200000040000000014000000000000400000000000000000000800040008000000000000802203002000800000100000000050000000000001000000000000000000002000100020000000000002008800008002000000400000000100000000000004000000000000000000000000000000000000000008000000000000000001000000000400000000000010020c000000000000000000800400000000000020000408000000000000000000002800000100000040000830000000000000000002001000000000000080000000000000000000000000000000000000000100000000000000000000000008004000000000000200000000000000000000000010000000000000000400000000200000400000080000000000000000400000200000000000000000000000000000000000004000000000001000000000000000000000000000000000000000000001000000000000000000000000000000000000000000800000000000000000000000004010231200400080412200100008004000000000000100000000000004000000000000000000000000200010884d808802010408c8c00008094040000800000421109b011004020811918000101280800010000008022000020008000001010000000501000000000010000000000000000002020000000802000000000020000000000000000000000000000000000000000040c8704100008002400404028050108002800000800190e082000100048008080500a0210005000001000000010000000000000000080040020008000002000000000000000000000000100000000000000004000000000000000800000000000000000000000004084221300200080410210100000005000000000000100000000000000000000000000000000000000000204418000000000000000001400800000100000040000000000000000000000000000000000000000080000000000000008004000000000000000000000200000000000000000000002000000000000000000000000000000000000000004000000000000000000000000000000000000000008000000000000000000000010000000000000000000000020000000000000000000000000000000000000000040000000000000000000000000000000000000000080000000000000000000000000000200000000000000000000000000080000000080001000000000000000000000000008000c00000004400008000000002200000008040000200000000000000800000080000000000000000000000000000000008000000000000000000000000040000000000000000000000000000000000000000080284226c0c0010080406420001000a020000400000200000000000000400000000000000000000040000000000000000008000000000000000000000000040000000000000000000000000000000000000000080000000000000000000000000000000000000000100508c4d01880201008040c0002001400000080000040000000000000000000000000000000000000000080000000000000080000000000000000000000100020462480420940000020600010008000000500000200884800800200000040400020010000000a0000040000000000000000008080000002000000100000080000000000000000000000000000000000000000101208010080008010000000a0140000002000102000000000000000000000000100080000004000204000000000000000000000000200000000000000008000000000000000040000000000800000000000010028422640c0010080406420001000a0200000000002408c48010002010488004000200100000000000004000000000000001040000040000000000000000001001000040000000000000000800000000000000002002000080000000000000001000000000000000000000000000000000000000002000000000000000000000000000000000000000000400000000000000000000000000000000000000000800000000000000000000000000000000000000001000000000000000000000000000000040040000000000000000000000000000220108000000009000000002000001040000800000000000000000000000000000000000080000100090000010002000000008000000800000200200000000000000000000000000000000000000400000000000000000000400000000000000000840000000000000000000000080000000000000000000104000000000000000000100000000000000000000208000000000000000000000000001000000000000008000000000000000000000000000000000000000010000000000000000004000000000000000004000000000000000004000000000000000000000008040000200000000008000000000000000000000010080000400000000000000000000000080004000010000000000000000000000000000000000000000020000000000000000000000040000000100000000000000000508c4d818c1284008048c00020014060000a00000401100001000400000080800040028080001000000962313406200a00020103000080050000002800401000000000000000000202000000080000000000002081000000000000860010020000000000000001000800882020000020100008000400000000010000008000000000000000000000000000000000000000010040200040010002002020000000200000000000020000000000000000000000000000000000000000040000000000000000400000000000000000000020004221300200080000010300000005000000000000100000000000000000000200010002000000000000210884c00800200000040c000000140000000000004000000000000000000000000000000000000000008022000020008000001010000000500000000000010000000000000000002020000000800000000000020040800000000000000000000280000010000004000883000000000004000000280100000028000008000000000000000000000000000000000000000010002208000000000000000000a004000000800000200000000000000000000000010008000001000000400000000000400000020000000200000000000001000422130020008000001030000000500000000000010844260040010000002060000000a00000000000020088000080020000004040000001400000000000040000000000000000008080000002000000000000081106000000000008000000500200000050000010002208000000000000000000a0040000008000002000000000000000000000000100080000010000004000000000000000000000000200000000000000008000201000000000400200100000000000000000000128562602c4812082402062001000a0100004080026508c4c01880201048040c00020014000000800004c011000010004000000808000400280000010000088000000000000000001010000000400000000000010720c0210000000d1011805b01c000002a20006a00044100000000000000000014028000001400005400000000000000000000000020050000002000000800000000000000000010000001000000000200000000000000000000200000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000008000000000080000000000000000080000000000000000000000004080021000080041000881000800000142002c8000000000000000000000000001014000000000008000000004000000000020000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000020000000000000000000000000000000000000000040000000000000000410000800000000000000000800000000000000000800000000000000000000001000000000000000000000000000000000000000002000000000000000000000000000000800000000100000000000004800800000000000000000000400000000000000001001000000000000000000000800000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000004000000000000000000000000000400000000000000000000000000000000010000000000000000000000120020000000000000000000010000000000000000000000000000000000000000020000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000010000000000000000000000000000000000200010000000000000000400a1189a0310040201008180004002800000100000080000000000000000010100008005000000200000100000000000000000000000000000000000000000210884c00800201040840400000014000000000000400000000000000000080000000020000000000000800000000000000000000000000000000000000001000000000000000000080000000000000000000004508c4c018402010488404000200140400002000004a11898030804020910808000400280800004000008000000000000000001010000800500000008000010000000000000000000000000000000000000000020441820810040010000000140280040010000204000883000000000020000000280500080020000408000000000000000000000000400a000000400008100000000000000000000000000000000000000000200000000000000000000080000000000400000000004a11819020004000101900000500280800000000009423032040008000203200000a00501000000000010040000000000000002000001000a0200000000002000000000000000000000000000100000000000004088504100008002000404020050108002000000800110a082000100040008080400a0210004000001000000000000000000000000000140020008000002000000000000000000000000000000000000000004000000000000000000000800000000000000004000000000000000000000000000000000010000000000000000000000000000000000000000020000000000000000000000000000000000000000040000000000000000410000800000000000000010800000000000000000000000000000000000000001000000000000000000000000000000010000004000000000000000518c4d818c9a810588c8c00024414040010a800004000000000000000000808000000200000000000009423136022008000003230000a02501000020000010000000000000000000000000000000000000000020800000200000000200100200100000000000010000000002000004000000800000000200004004000080000004000008000001000000000400008008000100000000000000000000000000000000000010000020012000002000c00000081000020100000440040000000000000000800000000000000000000080000000000400200000000002000000000000002000000000000800000000000000000000000000004000002000001000000000000000000000000000008000004000000000000000000000000000000000010000008000000000000000000000000000000000000000010000000000000000000000000000000002000002000000000000000000000000000000000004000004000000000000000000000000000000000000000008000000000000000000000000000000000000000010000000000000000000000200000000000000000000200000000000000000000000000001000020020000000000000000000000000000000000000000040000000000000008001000000000000000000000100100000000000000000000001000000002000000000000518c4d918c9ac5058ac8c000244140e0010aa00246a1189b03100402091191800050128080001000000800000000000000000101000000040100000000001000000000000000000000000000000000000000002508c4c01e002450082404040a0014020000000024400000000000000000000000000000000000000000800000000000000000000400000000000000002400000000001000000000000000000000000000000100010000000088000100000000000000000100000000000000000000000000001000000000000000800000020000121208002481000080000001000408804030000000000000000002000000000000000000000020000000000000000000000000000000000000000048108020001008000000000004000008002104000880000000000000000000000000000000000000000100000000000000000000020000000000000000000458bc4c4780030108e041542021014000284005900c01000000000400000080000000000000000000000962f1311e000c04238105508084050000a10016403000000000000000000000000000000000000000002508c4c0180020100a040402020014000000000100c00000000000000000000000000000000000000000800000000000000000101000080040000000000001000000000000000000000000000000000000000002000100000000000000000010000000000000000400088300040400003060460168272800002000003800000000000000000000000040000000000000001000220c0010100000c1811805a09ca00000800000e000000000000000000000000000000000000000004000000000000000000000000200500000000000038000000000000000000000000400800000000000010000000000000000000000010000000000000000018040ac4801000201008040440020010000000000000c815890020004020100808800400200000000000019023120040008040201010000800400000000000030000000000000000002020001000800000000000020041000000000010202200140380000000000014000082000000000020004400280500000000000028000000000000000000000000400a000000000000500000000000000000000000008000000000000000200000000000000200000000100000010000000200000a1189a031005020100818000400280000014000009022130022008000201010000800500000020000010044000040010000002020001000a00000040000020000000000000000004040000001000000000000040c83004000000024000000280500000028000008001104000000000000000000500a000000500000100000000000000000000000008014000000800000200000100000000001000200090020000000000000400a1189a03100500010081800040028000001400000942313406200a000201030000800500000028000012044260044010000402020001000a00000040000020088000080020000004040002001400000080000040000000000000000008080000002000000000000081906008000000048000000500a0000005000001000320c010000000090000000a014000000a0000020004410000000000000000001402800000140000040000000000000000000000002005000000200000080000000000800010000000010000000000000000080000000000000000000000000000000200000000002000000000000000000000000200000000000000000000000000000000000000040000000000000000001022120000008041020010000800400000000000010000000000000000000020001000000000000000000000000000000000000040000000000000000000000082000000000000000000280500000000000008000000000000000000000000000a00000000000000000000000000000000000000800000000000000020000000000200000000000020080000000800000020000000000400000000000040100000001000000040166f1375e326f8437a337508095054180ad2a964170040000000010000002020001000200000000000020080000000020000004040002000400000000000040000000080000000000000100000004000000000004020260020000000022200002024010000200000100000000000000000000000000000020000000000002438208000400120020201402808400140000040000000400000000000000000000000800000000000001000000000000000000001002000000000000000000000003000220001000124400000104000000120000000000000000000000000000000000000000200b3389ba75937ca13c59b82405a92a0c056954a248800000000000000000000000000000000000000001000000000000040000000001000000002000002000508c0c818002000080c80000280140400000000004000000000000000000008000400080000000000009423032060008000203200000a0050100000000001000000000000000000000000000000000000000002008800008002000000400000200140400000000004000000000000000000000000000000000000000008000000000000000001000000000400000000000010221c1040002000800101008014042000800000200004080000000000000000000028000001000000400088704100008002000404020050108002000000800000000000000000000000000000000000000001000000000000000000000000080140020008000002000000000000000000100000010010000000000008000000022010804000000900000040201004104000080000044021008000001200000080402008208000100000000000000000000000000000000000010000020012000002000c00000081000020100000440040040024000004001800000102000040200000880080000000000000000000000000000000000000100000000000001000000000000000400000000000000000518c4d81888a41008048c00020014040010800004481189302100402010091800040028080021000008800000000000000000101000080040100002000011000000000000000000000000000000000000000002064382080004081200222094028084001480004400000004000000000000000020050008002800008800000000000000000000000040000000000000001000000000000000000000000002000000000400002000100000000880001000000000000000001000000000200000001100002000000000000000002000000000000000000000000000000000000000002000000000000000000000000000000000000000004000000000000000000000000000000020000004000000000023000b011114000201918000088080800211000008460016022228000403230000110101000422000010000000000000000002000000000202000840000020000000000000000000000000000000000000000040c870410000800040800402081014c0029000008000004080000000000000000400200100052000010000000000000000000000000800000000080000020000000000000000000000000010000000000000080002000000011000000000000000800000020000000004000000022000000000000001000000040000000000000000000000000000000000000000080000000000000000000000000000000000000000080000000000000000000000000000000000000000100000000000000000000000000000000000000000200000000000000000000000000000000400200000000000000000000000000008200010000000000000000090100100000000040000008000000000000000000000080000000000000020800040000000000000000240400400000000100000020000000000000000000000200000000000000000000000000100000000100080000000000000000000000000000000000000000100000000000000000000000000010000000040000000000000000200000000000000000000000001000002000000000000000000000000000000000002000004000000000000000000000000000000000000000008000000000000000000000000000000000000000010000000008000000000000000000000000000102000000000000000000000000000000000000000204000000000000000000000000000000000000000008000000000000000000000000000800000000000010000800000004400008000000000000000008000000000000000000000000000000000000040000000000400000000000000000000000002000000000000200000000000000000000000000000000100000000001000000000000000000000000000000200000000000000002080004000000000000000004000000000000000000000000000000000000000008000000000000000000000000000000000000020000000000001002cde26e9c64df086f466ea1012a0a83015a552c82e00800000000200000040400020004000000000000400000000000000000000800040008000000000000966f1374e326f8437a337508095054180ad2a9641700400000000100000020200010002000000000000200000000000000000000400020004000000000000400000000000000004000004000000000000000200000400080480440804400000c4050200081040870000000000010000000000000000000000000000040001000000008800010000000004400000010088000000000000000000000008000000002010000040000000000000000000000010000000004020000080000100010000010006000000400000100800002200000000000000000000000008000002000000000000000011090210004c20814888000000220500000400088020000000008000001000000000000000000000010044240840013082052220000000881400001000220000000000000000000000000000000000000000040000000000000000008080000000000000004000880000000000000000000000000000000000000000100000000000000000000200000000000000000000220412000002008c0000008160082010040044044000002000000000000000000200000000000000008000104000000000100000000500200000000010110000000000000000000000000000000000000000020000000000000000000000001000800000000000040000000000040000000000000000200000000000100142313606304a00020123000080050180002800001284626c0c6094000402460001000a030000500000240884c00880200008040400020014040000a000004011000010004000000808000400280800010000008190e08a040104048000080500a0210015000091000220c100000208090000100a014002000a000102000441000000000000000000140280040014000204000000000000000000000000200500000020000008000000220000000000022100000024010000000000128c626c0c64d4082c56460001220a0700085400022400c0805048000018088000028010040010220000ca3189b031935020b15918000488281c00215000088000000000000000000000000000000000000000012044260044410000402020001000a020008500002200880000800200000040400020014040000800000400040410200801a040405020040008000100842800190e08a040106048100080590a029805520009100000000000000000000000000000000000000000200044182000004101200002014028004001480024400088200000000000000000028050008002900040800000000000000080040000000405000000000002000000000000000000000000004000000000000000000000000000000000000000000000000000002000040000000000000000000000000004000000000000000000000000000000000000000000010000000000100000000000000000000000000000020000000000200000000000000000000000000000040000000000000000400000000000000000000000800000000000000000000000000000000000000001000000000000000000000000000000000000000080000000000000000001104850200000048100002010280218200044000000200000000000000000000000000000400000990e88a0409003481080a0590a0a940152110910000000000000000200000000000000000000020000000020208000400000000200000008400002000000002000000011000000000000000000000020000000004000000022000000000000000000000040000000000000000000000000000000000000000080000000000000000000000000000000000000000080000000000000000000000000000000000000000100000000000000000000000000000000000100100000000010080000000440000000000000000000000800000000000000000800000000000000000000001000000000000000000000000000000000000000002000000000000000000000000000000000000000002000000000000000000000000000000000000000004000000000000000000000000000000000002000100000040003000009093500020080000008800000020500001806000012126a00040100000011000000040a0000300400000404100000020000000000000008100000600000000000000000040000000000000000000000400020040200020004800002080000000010004280000040080400040001000004100000000020008500000000000000000000000000000000000040010a0000000000000000000000000000000000000000040000000020000000000000000000002000000040000166f1375e366f8437ab375480b5254380a52ac641728462602c2410086d46420101400a0200081100806000000000000000820000020000000000000001000b3189bab1935c20b55998a405a92a1c0429560209800000000000000000000000000040000000000001284626c0c6454082c52460001200a0200085100826000000000000000000000000000000000000000004811098011004000100808000400280800214400088000000000000000000000000000000000000003001721d13509120c6d1a11945ba9c942802a62216e0004438208100400d020202814028004001080421c004c870450200830a40844516885050a00a90084b800000000000000000000000000000000000000001000220c100000208090000100a014002000a40212e00000000200000020010000001001408000081020c00000000000000000000000000000000000000400000000000000000000000000000000000000000800000000000000000020000000000000000000002000000000000000000000000000000000040000200000000000002000000000000000000000000000004000000000000000000000000000000000000000008000000000000000000000000000000000000000010000000002000000000c0000008000002000000044000000000000000000000000000000000000000008000000000000000000000000000000000080010000000000000000000000000000010000000000000000110000000000000000000000000000000000000000020010200005000400104082004002000000400008200c0200000000080000010000000000000000000000100000000000000000000000000000080000020000000000000000000000000000000000000000000220000000000000000000000000000000000000000440000000000000000000000000000000000000000080000000004001000000200000000000000000000003008000000002000000400000000000000000000004000000000000000000000000000000000000000008000000000000000000000000000002000000000100040000000002000000000000000000000000000220080000000004000000000000000000000000000440000000000000000000000000000000000000000880000000000000000000000000000000000000000100000000000004000000000800000000000000220000000000000000000000001000000000000000440000000000000000000000000000000000000000080000000000000000000000000000000000000000100000000000000000000000000000000200000000002000000002000040000000240000000000000000204000000004000080000000480000000000000000408000000000000000000000000000000000000000800020c000000000080010000a014000000800000200599c4d838c9ac10da8c9c02025414040210a841044000000000000000000808000000200000000000008000000000001000008000000000000800000000102cde26ebf6cdf286f566ebb056a4a87514a558c92f508c4c058482010da8c8402028014040010220100ca118980b0904021b5190804050028080020440201966f1375fb66f9437ab375d82b52543a8a52ac649728462602c2410086d46420101400a0200081100806000000000000000000000000000100000000000004b3189bab1935c20b55998a405a92a1d0429560249800000000000000000000000000040000000000001000000000000000000000000000000000000000002508c4d818c8a81058a48c00024014040010a20124c000000000000000000000000000000000000000009022130022008000201010000800501000428800110221c104080200681010140a014002000840210e002e43a26a122418da342328b75392a70154c442dc00b3389baf19370a1bd19380405a92808052954a241c110e0820401003408088a0500a001000420108700800000000000000000000000014002000840210e002e43a26a122418da342328b75392a70154c442dc000000000001000000008080004002808002104000080000000000000000000000400a0010004201087008000000000000000000000000000000000000002002643822810041852042228b4428285005480425c00000000000000000000000000000000000000000008000000000000000000000000000000000000001000220c100000208090000100a014002000a40212e00000000000000000000000200000000320000202244a1189b031825000101918000501280800014000009003020141200000602200000a0040100040880003284626c0c6094000406460001404a0200005000002400c0805048000018088000028010040010220000c811098011004000100808000400280800014000008000000000000000000000000000000000000000010044000040010000002020001000a020000400000206438228000410120020201402808400140002040000040410200801a040405020040008000100842800190e08a000104048008080500a0210005000081000000000000000000000000000000000000000002000441020000000000000000140280040014000204000000000000000000000000200500000020000008000000400000008000001000000000402000008000000000000000000000000000000000000000000020011884d80888a000100c8c0000441404001088000040000000000000000000080004000800000000000084621360222280004032300001105010004220000100000000000000000000000000000000000000000211884d80888a000100c8c000044140400108800004000000000000000000000000000000000000000008022000020008000001010000000501000420000010000000000000000002020000000800000000000020040800000000000000000000280000010000004000c870410000800040800402881014c0029000008000000000000000000000000000a0000004000001000321c104000200010200100a204053000a4000020000000000000000000000000000000000000000040008820400000000000000002801000800290000080000000000000000000000004002000000400000100000000000000000000000100000000010000000000518c4d818c9ac1058a48c000244140e0010a90004ca1189b031915020b14918000480280800214000089022130022008000201010000800501000428000110044000040010000002020001000a020000400000206438228100418120400201642808400548002c4000883040000082024000040280500080029000488001104000000000000000000500a00100052000810000004000000000000200000021001000884000020051ac4d95cddae1058a4cc500246150e8031ab0004ca3589b2b9bb5c20b14998a0048c2a1d0063560009942313646322a041629230000900501000428800132044260044010000402020001000a02000851000220088000080020000004040002001404000080000045c8744d4204831b40846516c87054a00a98885a800b90e89a840906368108ca2d90e0a940153110b5000220c100000208290000100a014002000a40212a000441000000000000000000140280040014800204000000000040000000000004010000000100000004000000000080011000084008020000008000000009100000000000000000000000000000000000000010000418000000000000000009400800000100000040001008009090402124080804000000080020440241c00000000000000000000000000000000000000001000000000000000000000000000000002000002040000000000000000000000000000000000000200004000000000100000000000000000000000200000000000000000000000000000000000000008000000000000000000400000000000000000000000800000000000000000000000000000000000000001000000000000000000000000000000000000000001000008000000000000000000000000000000000002000000000000000000000000000000000000000080000000059bc4dd78c9be10de8cdd420254150602b4aa5905c0100000000040000008080004000800000000000080200000000080000010100008001000000000000100c00088246c30008102408002300814018c500022001000000001000000000000000000002840000000000000200000000000000000000000000000400000000000000000000000000000000000000000800000000100000000060000004000000000000002000000000000000000000000000000000000000004000000000000000000000000000000000000008400008000000004000000000000000000000000000008000000000008000000000000000000000000000010000000000000000000000000000000000000000020000000004000000001800000100000000000000080000000000000000001000000000000000000000100000000000000000000000000000000000000000200000000000000000000000000000000000000208000004000000000000001040000040000000000000002000000000000000002080000080000000000000004000000000000000000000000000000000000000004000000000000000000000000000000000000000008000000000000000000000000000000000002001000000200001200080000010000000000000000000000300400000400100000020000000000000000000000600000000000000000040000000000000000000000400000000000000000000000000000000000000000800040000000000008000004000000000000000500000000000000000000000000000000000000000a000000000000000000000000000000000000000004000000000000000000000000000000000001000008002040000800000020800400800400000080001040000000008000000000002000000000000000010000200000000000000000000000000000000004000100000000000000000000000000000000000000000000946b13656366b84162933140091054380042ac001300000000000000041000001000000000000000080051ac4d958d9ae1058a4cc500244150e0010ab0004c00000000000000104000004000000000000000200142313606322a041629230000900501000428800132044260044010000402020001000a02000851000222e43a26a102418da242328b64382850054c442d400000000000000000000000000000000000000001800990e08a0401061481088a2d10a0a14015201095000220c100000208090000100a014002000a40212a000441000000000000000000140280040014800204000000200000004000000102000000209004304000080000000000000000000000000000000000008000100000000000000000000000000000000000010000200000000000000000000000000000000000020000000000000000000800000000000000000000080000000000000000000000000000000000000000100000000000000000000000000000000000000004000000002000006000440002100248800000328000002244020002000110000200000000000000000210000008000000000000100000000000000000000000000801321d11409120c691a11144b29c952802a42a12e0059fd4dd7ac9be51deacfd6742fc950e02fcaa5b65e0100000000040000008080004000800000000000080200000000080000010100008001000000000000100400000000100000020200010002000000000000259fd4dd7ac9be51deacfd6742fc950e02fcaa5b65e0100000000040000008080004000800000000000080200000000080000010100008001000000000000100400000000100000020200010002000000000000259fd4dd7ac9be51deacfd6742fc950e02fcaa5b65e0100000000040000008080004000800000000000080200000000080000010100008001000000000000100400000000100000020200010002000000000000259fd4dd7ac9be51de8cfd6742fc950602fcaa5b65e01000000000400000080800040008000000000000802000000000800000101000080010000000000001000000000000000000002000100020000000000002000000000000000000000000000000000480000400000000000000000000808000000200000000000008800080000080010000000000000804000011000200000000100000004100000100080000000000008000000000200000008200000200100000000000010000000000000000000000000000000000000000020000000000000000000000000000000000000000020000000000000000000000000000000000000000040000000000000000000000000000000000000208000400000004000000104002004002000000000000200000000000000000008000008000000000000000400000000000000000000000000000000000000000800000000000200000000000000000000000000000800000000000000000000000000000000000000001000000000000000000000000000000000000004081002c5e268bc40100847020ea101080a020140410c80e58bc4d1788020108e041d42021014040280821901c000000000000000000000000000000000000002000000000884800402080040084044000000000087000000000000000000000000000000000000000004000000000000000000000000000400000001008800000000000000000000000000000000000000000004000000000000000000000000000000000000000008000440400400100000020200000008000000000000200000000000000000000000000000000000040008000000001000400000080000000000000000000000c0200000000080000010000000000000000000000100000000400100000020000000000000000000000200800000000200000040000000000000000000000400000000000000000080000000000000000000000800000000000000000000000000000000000000001000000000000000000000000000000000000000002000000000000000000000010000000000000000400000200000000000000000020000000000000000800000000000000000000000040000000000000001000000000000000000000000000000000000000002000000000000000000000000000000000000000004000000000000000000000000000000000000000008000000000000000000000000000000000000008000120462480c00100804020200010008000000400000200804000800201000040400000000000000000020600000000000000000080800000000000000000000800000000000000000000000000000000000000001000080000000000000000008000000000000000200000000008002040820400020000000000000001206010000000004000000800000000000000000000008000000000000000000000000000000000000000010000000000000000000000000000000000000800140000000000000000000000000000000000000004000000000000000800000000000000000000000004040040000800000020800400800400000080000040000000000000000000000000000000000000002000000000000000000082000002000000000000000100000000000000000000000000000000000000000200000000000000000000000000000000000000000300000000000000000000000000000000000000000400000000000000000000000000000000000000020000b3fa9baf5937ca3bd59face85f92a1c05f954b6cbc02000000000800000101000080010000000000001004000000001000000202000100020000000000002008000000002000000404000200040000000000004b3fa9baf5937ca3bd59face85f92a1c05f954b6cbc02000000000800000101000080010000000000001004000000001000000202000100020000000000002008000000002000000404000200040000000000004b3fa9baf5937ca3bd59face85f92a1c05f954b6cbc02000000000800000101000080010000000000001004000000001000000202000100020000000000002008000000002000000404000200040000000000004b3fa9baf5937ca3bd59face85f92a1c05f954b6cbc02000000000800000101000080010000000000001004000000001000000202000100020000000000002008000000002000000404000200040000000000004b3fa9baf5937ca3bd59face85f92a1c05f954b6cbc02000000000800000101000080010000000000001004000000001000000202000100020000000000002008000000002000000404000200040000000000004b3fa9baf5937ca3bd59face85f92a1c05f954b6cbc02000000000800000101000080010000000000001004000000001000000202000100020000000000002008000000002000000404000200040000000000004b3fa9baf5937ca3bd19face85f92a0c05f954b6cbc02000000000800000101000080010000000000001004000000001000000202000100020000000000002008000000002000000404000200040000000000004b3fa9baf59370a3bd197ace85f9280805b954b6c1c000000000000000000010000800100000000000010044000040010000002020001000a000000400000200000000000000000040400000010000000000000400820000000000200004002805000000090000080400000000000000000000000000000000000000100acde26c9f445b286556eeb345080a83d54a412592f0080000000020000004000000000000000000000048318920301140203008080004002000002100000080000000000000000010100000004000000000000100000020000000002000880000000000100002c810508c4d818002010488c84000200140400008000004000000000000080000000000000000000000000400000000000000000000000000000000000000000008000000000000000000000000000000000000040100000000000000000000000000000000000000002000000000000000000000000000000000000000004004220300200080000010100000005000000000000100000000000000000000000000000000000000000200000000000000000000000000000000000000409000000000000008000000000000000000000000040000000000000010000000000000000000000000080000000000000000000000000000000000000000100508c4c0180020104884040002001400000000000040000000000000000008080000002000000000000080000000000000000000000000000000000000000100000000000000000000000000000000000000102800880800800200000040400000010000000000000400000000000000000000000000000000000000000802000000000800000100000000000000000000001000000000000000000000000000000000000000002000000000000000000000000000000000000000002000000000000000000000000000000000000002000020100020008040001010000000000000000000010040000000010000002000000000000000000000020080400080020100004040000000000000000000040000000000000000000000000000000000000000080000000000000000010100000000000000000000100000000000000000000000000000000000000000200010000000000000000001000000000000000040000800000000000000000002801000000000000080000000000000000000000000000000000000000100000000000000000000000000004000000000000200000000000000000000000000000000000000000400000000000000000000000000000000000000001a00422030020008000001010000000500000000000010044000040010000002020000000a0000000000002000000000000000000400000000100000000000004000000000000000000000000000000000000000008110600000000000000000040020000004000001008000000000000000000000080040000008000002010000000000000000000000100000000000000004020000000000000000000000000000000000000008210211000600080012010100008000000000000000120422000c0010002402020001000000000000000020000000000000000004040002000000000000000040000000000000000000000000000000000000000080000000000000000000000000000000000000000100208000000000080010000a01400000000000020000410000000000100020001402800000000000040000000000000000000000002005000000000000080000000000000000000000000000000000000000100000000000000000000000000000000000000000102000000000000000000000000000000000000000006000000000000000000000000000000000000000404000000000000000000000000000000000000000808000000000000000000000000000000000000001000088080080020000004040000001000000000000040000000000000000000000000000000000000000080000000000000000000000000000000000000001000000000000000000000000000000000000000000110880c0080020000004040000001400000000000040000000000000000008000000002000000000000080000000000000000000000000000000000000000100440400000100000020000000008000000000000200000000000000000000000000000000000000000400000000000000000000000000000000000000000400000000000000000000000000000000000000002004404004001000000202000000080000000000002008808008002000000404000000100000000000004000000000000000000808000000200000000000008000000000000000000000000000000000000000010020800000000000000000080040000000000002000000000000000000000000100080000000000004000000000000000000000000200000000000000008000000000000000000000000000000000000000010080000000000000000000000000000000000000000a
  rd := [(.C, []), (.C, [(true, 9)]), (.Z 0 2, []), (.Z 0 4, [(false, 1)]), (.Z 0 4, [(false, 3)]), (.Z 0 4, []), (.Z 0 5, []), (.Z 0 6, [(false, 1)]), (.Z 0 6, [(false, 3)]), (.Z 0 6, []), (.Z 0 7, []), (.Z 0 8, [(false, 1)]), (.Z 0 8, [(false, 3), (false, 1)]), (.Z 0 8, [(false, 3), (true, 7)]), (.Z 0 8, [(false, 3), (true, 9)]), (.Z 0 8, [(false, 3)]), (.Z 0 8, [(false, 5), (false, 1)]), (.Z 0 8, [(false, 5), (true, 7)]), (.Z 0 8, [(false, 5), (true, 9)]), (.Z 0 8, [(false, 5)]), (.Z 0 8, [(false, 7), (false, 1)]), (.Z 0 8, [(false, 7), (true, 7)]), (.Z 0 8, [(false, 7), (true, 9)]), (.Z 0 8, [(false, 7)]), (.Z 0 8, [(false, 9), (false, 1)]), (.Z 0 8, [(false, 9), (true, 7)]), (.Z 0 8, [(false, 9), (true, 9)]), (.Z 0 8, [(false, 9)]), (.Z 0 8, [(true, 7)]), (.Z 0 8, []), (.Z 0 9, []), (.Z 1 1, []), (.Z 1 3, [(false, 1)]), (.Z 1 3, []), (.Z 1 4, []), (.Z 1 5, [(false, 1)]), (.Z 1 5, []), (.Z 1 6, []), (.Z 1 7, [(false, 1)]), (.Z 1 7, [(true, 7)]), (.Z 1 7, [(true, 9)]), (.Z 1 7, []), (.Z 1 8, []), (.Z 1 9, [(false, 1)]), (.Z 1 9, [(true, 7)]), (.Z 1 9, [(true, 9)]), (.Z 1 9, []), (.Z 2 5, []), (.Z 2 7, []), (.Z 2 9, [(false, 1)]), (.Z 2 9, [(true, 7)]), (.Z 2 9, [(true, 9)]), (.Z 2 9, []), (.Z 3 9, [(false, 1)]), (.Z 3 9, [(true, 7)]), (.Z 3 9, [(true, 9)]), (.Z 3 9, []), (.Z 4 9, [(false, 1)]), (.Z 4 9, [(true, 7)]), (.Z 4 9, [(true, 9)]), (.Z 4 9, []), (.Z 5 9, [(false, 1)]), (.Z 5 9, [(true, 7)]), (.Z 5 9, [(true, 9)]), (.Z 5 9, []), (.Z 6 9, [(false, 1)]), (.Z 6 9, [(true, 7)]), (.Z 6 9, [(true, 9)]), (.Z 6 9, []), (.Z 7 9, [(false, 1)]), (.Z 7 9, [(true, 7)]), (.Z 7 9, [(true, 9)]), (.Z 7 9, []), (.Z 8 9, [(false, 1)]), (.Z 8 9, [(true, 7)]), (.Z 8 9, [(true, 9)]), (.Z 8 9, []), (.Z 9 9, [(false, 1)]), (.Z 9 9, [(true, 7)]), (.Z 9 9, [(true, 9)]), (.Z 9 9, [])]
  rt := [
  [[([0], 0)], [([1], 0)], [([2], 0)], [([3], 0)], [([4], 0)], [([5], 0)], [([6], 0)], [([7], 0)], [([8], 0)], [([9], 0)], [([10], 0)], []],
  [[([8], 0)], [([9], 0)], [([10], 0)], [], [], [([7], 0)], [([7], 0)], [], [], [], [], []],
  [[([0], 31)], [([0], 33)], [([0], 36), ([0], 41), ([0], 46)], [([0], 34)], [([0], 37), ([0], 42)], [([0], 5)], [([0], 9), ([0], 29)], [([], 41), ([], 46)], [([], 7), ([], 11)], [([], 11)], [([], 11)], []],
  [[([5], 33)], [([5], 36)], [], [], [], [], [], [], [], [], [], []],
  [[([6], 33)], [([6], 36)], [([6], 41), ([6], 46)], [], [], [], [([6], 29)], [], [], [], [], []],
  [[([0], 33)], [([0], 36)], [([0], 41), ([0], 46)], [([0], 37)], [([0], 42)], [([0], 9)], [([0], 29)], [([], 46)], [([], 11)], [([], 11)], [([], 11)], []],
  [[([], 3)], [([], 7)], [([], 11)], [], [], [], [([], 46)], [], [], [], [], []],
  [[([5], 36)], [([5], 41)], [([5], 46)], [([5], 42)], [([5], 42)], [], [([5], 29)], [], [], [], [], []],
  [[([6], 36)], [([6], 41)], [([6], 46)], [([6], 42)], [([6], 42)], [], [([6], 29)], [], [], [], [], []],
  [[([0], 36)], [([0], 41)], [([0], 46)], [([0], 42)], [([0], 42)], [([0], 29)], [([0], 29)], [([], 46)], [([], 11)], [([], 11)], [([], 11)], []],
  [[([], 7)], [([], 11)], [([], 11)], [], [], [([], 46)], [([], 46)], [], [], [], [], []],
  [[([5], 41), ([5], 46)], [([5], 46)], [([5], 46)], [([5], 42)], [([5], 42)], [], [([5], 29)], [], [], [], [], []],
  [[([], 39), ([], 44)], [([], 44)], [([], 44)], [], [], [], [([], 28)], [], [], [], [], []],
  [[([7], 41), ([7], 46)], [([7], 46)], [], [], [], [], [], [], [], [], [], []],
  [[([7], 41), ([7], 46)], [([7], 46)], [], [], [], [], [], [], [], [], [], []],
  [[([6], 41), ([6], 46)], [([6], 46)], [([6], 46)], [([6], 42)], [([6], 42)], [([6], 29)], [([6], 29)], [], [], [], [], []],
  [[([], 40), ([], 45)], [], [], [], [], [], [], [], [], [], [], []],
  [[([7], 41), ([7], 46)], [], [], [], [], [], [], [], [], [], [], []],
  [[([7], 41), ([7], 46)], [], [], [], [], [], [], [], [], [], [], []],
  [[([6], 41), ([6], 46)], [], [], [], [], [], [], [], [], [], [], []],
  [[([], 40), ([], 45)], [], [], [], [], [], [], [], [], [], [], []],
  [[([7], 41), ([7], 46)], [], [], [], [], [], [], [], [], [], [], []],
  [[([7], 41), ([7], 46)], [], [], [], [], [], [], [], [], [], [], []],
  [[([6], 41), ([6], 46)], [], [], [], [], [], [], [], [], [], [], []],
  [[([], 40), ([], 45)], [], [], [], [], [], [], [], [], [], [], []],
  [[([7], 41), ([7], 46)], [], [], [], [], [], [], [], [], [], [], []],
  [[([7], 41), ([7], 46)], [], [], [], [], [], [], [], [], [], [], []],
  [[([6], 41), ([6], 46)], [], [], [], [], [], [], [], [], [], [], []],
  [[], [([8], 46)], [([8], 46)], [], [], [], [([8], 29)], [], [], [], [], []],
  [[([0], 41), ([0], 46)], [([0], 46)], [([0], 46)], [([0], 42)], [([0], 42)], [([0], 29)], [([0], 29)], [([], 46)], [([], 11)], [([], 11)], [([], 11)], []],
  [[([], 11)], [([], 11)], [([], 11)], [], [], [([], 46)], [([], 46)], [], [], [], [], []],
  [[([3], 0)], [([4], 0)], [([4], 0)], [], [], [], [([], 47), ([], 48), ([], 52)], [], [], [], [], []],
  [[([6], 2)], [([6], 5)], [], [], [], [], [], [], [], [], [], []],
  [[([1], 2)], [([1], 5)], [([1], 9), ([1], 29)], [([1], 6)], [([1], 10), ([1], 30)], [([], 47)], [([], 48), ([], 52)], [([], 11)], [([], 38), ([], 43)], [([], 43)], [([], 43)], []],
  [[([], 32)], [([], 35)], [([], 38), ([], 43)], [], [], [], [([], 11)], [], [], [], [], []],
  [[([6], 5)], [([6], 9)], [([6], 29)], [([6], 10)], [([6], 30)], [], [([], 49)], [], [], [], [], []],
  [[([1], 5)], [([1], 9)], [([1], 29)], [([1], 10)], [([1], 30)], [([], 48)], [([], 52)], [([], 11)], [([], 43)], [([], 43)], [([], 43)], []],
  [[([], 35)], [([], 38)], [([], 43)], [], [], [([], 11)], [([], 11)], [], [], [], [], []],
  [[([6], 9)], [([6], 29)], [([6], 29)], [([6], 30)], [([6], 30)], [], [([], 49)], [], [], [], [], []],
  [[([9], 9)], [([9], 29)], [([9], 29)], [], [], [], [([], 50)], [], [], [], [], []],
  [[([9], 9)], [([9], 29)], [([9], 29)], [], [], [], [([], 51)], [], [], [], [], []],
  [[([1], 9)], [([1], 29)], [([1], 29)], [([1], 30)], [([1], 30)], [([], 52)], [([], 52)], [([], 11)], [([], 43)], [([], 43)], [([], 43)], []],
  [[([], 38), ([], 43)], [([], 43)], [([], 43)], [], [], [([], 11)], [([], 11)], [], [], [], [], []],
  [[([6], 29)], [([6], 29)], [([6], 29)], [([6], 30)], [([6], 30)], [], [([], 49)], [], [], [], [], []],
  [[([9], 29)], [([9], 29)], [([9], 29)], [], [], [], [([], 50)], [], [], [], [], []],
  [[([9], 29)], [([9], 29)], [([9], 29)], [], [], [], [([], 51)], [], [], [], [], []],
  [[([1], 29)], [([1], 29)], [([1], 29)], [([1], 30)], [([1], 30)], [([], 52)], [([], 52)], [([], 11)], [([], 43)], [([], 43)], [([], 43)], []],
  [[([], 4)], [([], 8)], [([], 15)], [], [], [], [([], 56)], [], [], [], [], []],
  [[([], 8)], [([], 15)], [([], 15)], [], [], [([], 56)], [([], 56)], [], [], [], [], []],
  [[([], 12)], [([], 12)], [([], 12)], [], [], [], [([], 53)], [], [], [], [], []],
  [[([], 13)], [([], 13)], [([], 13)], [], [], [], [([], 54)], [], [], [], [], []],
  [[([], 14)], [([], 14)], [([], 14)], [], [], [], [([], 55)], [], [], [], [], []],
  [[([], 15)], [([], 15)], [([], 15)], [], [], [([], 56)], [([], 56)], [], [], [], [], []],
  [[], [([6], 29)], [([6], 29)], [], [], [], [([], 57)], [], [], [], [], []],
  [[], [([10], 29)], [([10], 29)], [], [], [], [([], 58)], [], [], [], [], []],
  [[], [([10], 29)], [([10], 29)], [], [], [], [([], 59)], [], [], [], [], []],
  [[([2], 29)], [([2], 29)], [([2], 29)], [], [], [], [([], 60)], [], [], [], [], []],
  [[], [([], 16)], [([], 16)], [], [], [], [([], 61)], [], [], [], [], []],
  [[], [([], 17)], [([], 17)], [], [], [], [([], 62)], [], [], [], [], []],
  [[], [([], 18)], [([], 18)], [], [], [], [([], 63)], [], [], [], [], []],
  [[], [([], 19)], [([], 19)], [], [], [], [([], 64)], [], [], [], [], []],
  [[], [([6], 29)], [([6], 29)], [], [], [], [([], 65)], [], [], [], [], []],
  [[], [([10], 29)], [([10], 29)], [], [], [], [([], 66)], [], [], [], [], []],
  [[], [([10], 29)], [([10], 29)], [], [], [], [([], 67)], [], [], [], [], []],
  [[], [([2], 29)], [([2], 29)], [], [], [], [([], 68)], [], [], [], [], []],
  [[], [([], 20)], [([], 20)], [], [], [], [([], 69)], [], [], [], [], []],
  [[], [([], 21)], [([], 21)], [], [], [], [([], 70)], [], [], [], [], []],
  [[], [([], 22)], [([], 22)], [], [], [], [([], 71)], [], [], [], [], []],
  [[], [([], 23)], [([], 23)], [], [], [], [([], 72)], [], [], [], [], []],
  [[], [([6], 29)], [([6], 29)], [], [], [], [([], 73)], [], [], [], [], []],
  [[], [([10], 29)], [([10], 29)], [], [], [], [([], 74)], [], [], [], [], []],
  [[], [([10], 29)], [([10], 29)], [], [], [], [([], 75)], [], [], [], [], []],
  [[], [([2], 29)], [([2], 29)], [], [], [], [([], 76)], [], [], [], [], []],
  [[], [([], 24)], [([], 24)], [], [], [], [([], 77)], [], [], [], [], []],
  [[], [([], 25)], [([], 25)], [], [], [], [([], 78)], [], [], [], [], []],
  [[], [([], 26)], [([], 26)], [], [], [], [([], 79)], [], [], [], [], []],
  [[], [([], 27)], [([], 27)], [], [], [], [([], 80)], [], [], [], [], []],
  [[], [([6], 29)], [([6], 29)], [], [], [], [([], 73)], [], [], [], [], []],
  [[], [([10], 29)], [([10], 29)], [], [], [], [([], 74)], [], [], [], [], []],
  [[], [([10], 29)], [([10], 29)], [], [], [], [([], 75)], [], [], [], [], []],
  [[], [([2], 29)], [([2], 29)], [], [], [], [([], 76)], [], [], [], [], []]]

/-- no field of `d` is 1 (exception), and every state is smaller than `N` -/
def nx (T : Tab) : Bool := allN (12 * T.N) fun e => match fld T.d T.w e with
  | 0 => true
  | 1 => false
  | k + 2 => Nat.blt k T.N

/-- a table without exceptions: what the output automaton accepts, the input automaton accepts -/
theorem acc_same {T : Tab} (h : nx T = true) : ∀ {s : List Tok} {i : ℕ}, i < T.N → acc (dl' T) (zz' T) i s → acc (dl T) (zz T) i s
  | [], i, hi, h1 => by
    have h2 : bit (T.zT + 2 ^ T.N) i = true := h1
    rw [bit_iff, Nat.add_comm, Nat.testBit_two_pow_add_gt hi, ← bit_iff] at h2
    have h3 : zz T i = true := by
      unfold zz
      rw [h2, Bool.and_true]
      exact Nat.blt_eq.mpr hi
    exact h3
  | τ :: s, i, hi, h1 => by
    obtain ⟨σ, i', h2, h3, h4⟩ := h1
    unfold dl' at h3
    split_ifs at h3 with h5
    have h6 := allN_iff h (12 * i + σ) (by omega)
    cases hk : fld T.d T.w (12 * i + σ) with
    | zero => simp [hk] at h3
    | succ k =>
      cases k with
      | zero => simp [hk] at h6
      | succ k =>
        simp only [hk] at h6
        have h8 : k = i' := by simpa [hk] using h3
        subst h8
        refine ⟨σ, k, h2, ?_, acc_same h (Nat.blt_eq.mp h6) h4⟩
        unfold dl
        rw [if_pos ⟨h5, hi⟩, hk]


/-- the stream of the real run after one turn -/
def s0 : List Tok := (turns 100 1 [Tok.p 4]).getD []

theorem s0_eq : turns 100 1 [Tok.p 4] = some s0 := by decide +kernel
theorem s0_acc : accb tab 0 s0 = true := by decide +kernel
theorem cR : chkR tab = true := by decide +kernel
theorem cZ : chkZ tab = true := by decide +kernel
theorem cB : chkB tab 0 = true := by decide +kernel
theorem cC : chkC tab 0 166 = true := by decide +kernel

theorem cl : Closed (dl tab) (zz tab) (dl' tab) (zz' tab) (InT tab) :=
  closed cR cZ fun i hi => ⟨0, 166, i, hi, (Nat.zero_add i).symm, cC⟩

theorem cN : nx tab = true := by decide +kernel
theorem hN : 0 < tab.N := by decide +kernel

/-- H2: every stream of the real run is accepted, so state B never reads a 2 just right of a pair 3 1 -/
theorem final : ∀ (n : ℕ) (l r : List OMA.S_bb25_3rb1lb.Symbol), OMA.S_bb25_3rb1lb.run n ≠ some ⟨.B, .s1 :: .s3 :: l, .s2, r⟩ :=
  thmC cl rfl (begins cB) 100 1 s0 s0_eq (accb_acc s0_acc) fun _ _ h => acc_same cN hN h

end BB31.Data

theorem OMA.solution : OMA.R_bb25_3rb1lb_R1.H2 := BB31.Data.final
