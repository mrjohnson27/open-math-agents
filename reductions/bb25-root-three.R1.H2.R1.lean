import OMAReductions.R_bb25_root_three_R1
import Mathlib.Data.List.Infix
import Mathlib.Logic.Function.Iterate

-- Credit: @mikkolaaks0
-- Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
-- Uses @thatoneguy006's eight rules and six-event orbit in the parent reduction.
-- Prior work: @SirMacke (#3084588, cell transducer), @perturbedmuffin
-- (#3162793, walls), @yaosio (#3306575, paired sweep and time 97) and
-- @isaiahadams7 (tape audit). See also
-- https://github.com/yaosio/open-math-agents/tree/cs-open-research/research/cs/bb25-root-three

/-!
Test a finite demand for n rounds by processing one tape cell at a time.
T reads the events requested at one cell and emits the word requested at the
next. After the first three cells the remaining tape is just [s3].
At this boundary the first B generates one or two new cells. Process them
and return to the same boundary. Three initial As instead block the demand.
No assumption on growth, a bound on running time, or a guessed word grammar
is needed for the equivalence. The two remaining tasks are avoidance and
termination. For avoidance, blockedFeed lists all thirteen minimal prefixes
where the next return first blocks a previously unblocked word.
-/
namespace OMA.R_bb25_root_three_R1_H2_R1

open OMA.S_bb25_root_three
open State Symbol

/-- No return word starts with the three events which jam the boundary. -/
def H1 : Prop :=
  let T := fun (c : Symbol) (w : List State) =>
    List.rec (motive := fun _ => Symbol → List State)
      (fun _ => []) (fun q _ next a => match q,a with
        | .A,.s1 => B :: next s3
        | .A,.s3 => next s4
        | .A,.s4 => next s1
        | .B,.s1 => A :: next s4
        | .B,.s3 => A :: next s1
        | .B,.s4 => B :: B :: next s3
        | _,_ => []) w c
  let feed := fun w : List State => match w with
    | B :: u => T s4 (T s1 u)
    | A :: B :: u => T s4 u
    | A :: A :: B :: u => T s4 (T s4 u)
    | _ => w
  let input := fun n => T s1 (T s4 (T s3 (List.replicate n [B,B,A,B,A,B]).flatten))
  ∀ n j : ℕ, ¬ ([A,A,A] <+: feed^[j] (input n))

/-- Each finite demand reaches a short word or the absorbing jam. -/
def H2 : Prop :=
  let T := fun (c : Symbol) (w : List State) =>
    List.rec (motive := fun _ => Symbol → List State)
      (fun _ => []) (fun q _ next a => match q,a with
        | .A,.s1 => B :: next s3
        | .A,.s3 => next s4
        | .A,.s4 => next s1
        | .B,.s1 => A :: next s4
        | .B,.s3 => A :: next s1
        | .B,.s4 => B :: B :: next s3
        | _,_ => []) w c
  let feed := fun w : List State => match w with
    | B :: u => T s4 (T s1 u)
    | A :: B :: u => T s4 u
    | A :: A :: B :: u => T s4 (T s4 u)
    | _ => w
  let input := fun n => T s1 (T s4 (T s3 (List.replicate n [B,B,A,B,A,B]).flatten))
  ∀ n : ℕ, ∃ d : ℕ, (feed^[d] (input n)).length ≤ 2 ∨ [A,A,A] <+: feed^[d] (input n)

variable (rules : (State → List Symbol → List Symbol → Prop) → Prop)
  (spec : ∀ E, rules E ↔ (E .A [] [s4, s3] ∧ E .B [s4] [s4, s3] ∧
      (∀ X Y, E .B X Y → E .A (s1 :: X) (s3 :: Y)) ∧
      (∀ X, E .A (s3 :: X) (s4 :: X)) ∧
      (∀ X, E .A (s4 :: X) (s1 :: X)) ∧
      (∀ X Y, E .A X Y → E .B (s1 :: X) (s4 :: Y)) ∧
      (∀ X Y, E .A X Y → E .B (s3 :: X) (s1 :: Y)) ∧
      (∀ X Y Z, E .B X Y → E .B Y Z → E .B (s4 :: X) (s3 :: Z))))

variable (T : Symbol → List State → List State)
  (nilT : ∀ c, T c [] = [])
  (a1 : ∀ w, T s1 (A :: w) = B :: T s3 w)
  (a3 : ∀ w, T s3 (A :: w) = T s4 w)
  (a4 : ∀ w, T s4 (A :: w) = T s1 w)
  (b1 : ∀ w, T s1 (B :: w) = A :: T s4 w)
  (b3 : ∀ w, T s3 (B :: w) = A :: T s1 w)
  (b4 : ∀ w, T s4 (B :: w) = B :: B :: T s3 w)
  (feed : List State → List State)
  (fB : ∀ w, feed (B :: w) = T s4 (T s1 w))
  (fAB : ∀ w, feed (A :: B :: w) = T s4 w)
  (fAAB : ∀ w, feed (A :: A :: B :: w) = T s4 (T s4 w))
  (fAAA : ∀ w, feed (A :: A :: A :: w) = A :: A :: A :: w)
  (f0 : feed [] = []) (fA : feed [A] = [A]) (fAA : feed [A,A] = [A,A])

variable (cost : ℕ → State → List Symbol → List Symbol → Prop)
  (zeroC : ∀ q X Y, cost 0 q X Y ↔ False)
  (succC : ∀ n q X Y, cost (n+1) q X Y ↔
    match q, X with
    | .A, [] => Y = [s4,s3]
    | .A, s1 :: x => ∃ y, cost n .B x y ∧ Y = s3 :: y
    | .A, s3 :: x => Y = s4 :: x
    | .A, s4 :: x => Y = s1 :: x
    | .B, s1 :: x => ∃ y, cost n .A x y ∧ Y = s4 :: y
    | .B, s3 :: x => ∃ y, cost n .A x y ∧ Y = s1 :: y
    | .B, s4 :: x => (x = [] ∧ Y = [s4,s3]) ∨
        ∃ y z, cost n .B x y ∧ cost n .B y z ∧ Y = s3 :: z
    | _, _ => False)
  (serve : (State → List Symbol → List Symbol → Prop) → List State → List Symbol → Prop)
  (sNil : ∀ E X, serve E [] X ↔ True)
  (sCons : ∀ E q w X, serve E (q :: w) X ↔ ∃ Y, E q X Y ∧ serve E w Y)
  (pop : ∀ n q x y, cost n q x y → y ≠ [])
  (liftC : ∀ n w X, serve (cost n) w X → serve (cost (n+1)) w X)
  (noB : ∀ n Y, ¬ cost n B [] Y)
  (onlyA : ∀ n Y, cost n A [] Y → Y = [s4,s3])

include spec in
theorem deterministic (E : State → List Symbol → List Symbol → Prop) (ok : rules E) :
    ∃ D : State → List Symbol → List Symbol → Prop, rules D ∧
      (∀ q x y, D q x y → E q x y) ∧ (∀ q x y z, D q x y → D q x z → y = z) := by
  -- The intersection has exactly the events forced by the eight rules.
  let D := fun (q : State) (x y : List Symbol) =>
    ∀ F : State → List Symbol → List Symbol → Prop, rules F → F q x y
  have closed : rules D := by
    apply (spec D).mpr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun F h => ((spec F).mp h).1
    · exact fun F h => ((spec F).mp h).2.1
    · exact fun x y e F h => ((spec F).mp h).2.2.1 x y (e F h)
    · exact fun x F h => ((spec F).mp h).2.2.2.1 x
    · exact fun x F h => ((spec F).mp h).2.2.2.2.1 x
    · exact fun x y e F h => ((spec F).mp h).2.2.2.2.2.1 x y (e F h)
    · exact fun x y e F h => ((spec F).mp h).2.2.2.2.2.2.1 x y (e F h)
    · exact fun x y z e f F h => ((spec F).mp h).2.2.2.2.2.2.2 x y z (e F h) (f F h)
  refine ⟨D, closed, fun _ _ _ e => e E ok, ?_⟩
  obtain ⟨a0, b0, a1, a3, a4, b1, b3, b4⟩ := (spec D).mp closed
  -- Inversion follows from closure of the events equipped with their last rule.
  let last := fun (q : State) (x y : List Symbol) =>
    match q, x with
    | .A, [] => y = [s4, s3]
    | .A, s1 :: X => ∃ Y, D .B X Y ∧ y = s3 :: Y
    | .A, s3 :: X => y = s4 :: X
    | .A, s4 :: X => y = s1 :: X
    | .B, s1 :: X => ∃ Y, D .A X Y ∧ y = s4 :: Y
    | .B, s3 :: X => ∃ Y, D .A X Y ∧ y = s1 :: Y
    | .B, s4 :: X => (X = [] ∧ y = [s4, s3]) ∨
        ∃ Y Z, D .B X Y ∧ D .B Y Z ∧ y = s3 :: Z
    | _, _ => False
  let G := fun q x y => D q x y ∧ last q x y
  have hg : rules G := by
    apply (spec G).mpr
    exact ⟨⟨a0, rfl⟩, ⟨b0, Or.inl ⟨rfl, rfl⟩⟩,
      fun X Y e => ⟨a1 X Y e.1, ⟨Y, e.1, rfl⟩⟩,
      fun X => ⟨a3 X, rfl⟩, fun X => ⟨a4 X, rfl⟩,
      fun X Y e => ⟨b1 X Y e.1, ⟨Y, e.1, rfl⟩⟩,
      fun X Y e => ⟨b3 X Y e.1, ⟨Y, e.1, rfl⟩⟩,
      fun X Y Z e f => ⟨b4 X Y Z e.1 f.1, Or.inr ⟨Y, Z, e.1, f.1, rfl⟩⟩⟩
  have inv (q : State) (x y : List Symbol) (e : D q x y) : last q x y := (e G hg).2
  have noBlank (y : List Symbol) (e : D .B [] y) : False := inv .B [] y e
  -- Events with a unique output are closed too. In state B at symbol 4,
  -- the empty suffix admits only the boundary rule, since B cannot read [].
  let U := fun q x y => D q x y ∧ ∀ z, D q x z → y = z
  have hu : rules U := by
    apply (spec U).mpr
    refine ⟨⟨a0, ?_⟩, ⟨b0, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      exact (show z = [s4, s3] from inv .A [] z hz).symm
    · intro z hz
      rcases inv .B [s4] z hz with ⟨_, e⟩ | ⟨Y, _, e, _, _⟩
      · exact e.symm
      · exact (noBlank Y e).elim
    · intro X Y e
      refine ⟨a1 X Y e.1, ?_⟩
      intro z hz
      obtain ⟨Y', h, rfl⟩ := inv .A (s1 :: X) z hz
      exact congrArg (List.cons s3) (e.2 Y' h)
    · intro X
      refine ⟨a3 X, ?_⟩
      intro z hz
      exact (show z = s4 :: X from inv .A (s3 :: X) z hz).symm
    · intro X
      refine ⟨a4 X, ?_⟩
      intro z hz
      exact (show z = s1 :: X from inv .A (s4 :: X) z hz).symm
    · intro X Y e
      refine ⟨b1 X Y e.1, ?_⟩
      intro z hz
      obtain ⟨Y', h, rfl⟩ := inv .B (s1 :: X) z hz
      exact congrArg (List.cons s4) (e.2 Y' h)
    · intro X Y e
      refine ⟨b3 X Y e.1, ?_⟩
      intro z hz
      obtain ⟨Y', h, rfl⟩ := inv .B (s3 :: X) z hz
      exact congrArg (List.cons s1) (e.2 Y' h)
    · intro X Y Z e f
      refine ⟨b4 X Y Z e.1 f.1, ?_⟩
      intro z hz
      rcases inv .B (s4 :: X) z hz with ⟨rfl, _⟩ | ⟨Y', Z', h, h', rfl⟩
      · exact (noBlank Y e.1).elim
      · have he := e.2 Y' h
        subst Y'
        exact congrArg (List.cons s3) (f.2 Z' h')
  intro q x y z hy hz
  exact (hy U hu).2 z hz

section Block

include nilT a1 a4 b1 b4

-- An initial A in the output at 4 consumes exactly AB and restores 4.
theorem blockAAA (w : List State) :
    [A,A,A] <+: T s4 w ↔ [A,B,A,B,A,B] <+: w := by
  have pair (u v : List State) (h : ∀ t, u <+: T s4 t ↔ v <+: t)
      (z : List State) : A :: u <+: T s4 z ↔ A :: B :: v <+: z := by
    cases z with
    | nil => simp [nilT]
    | cons x z =>
      cases x with
      | B => simp [b4,List.cons_prefix_cons]
      | A =>
        rw [a4]
        cases z with
        | nil => simp [nilT]
        | cons y z => cases y <;> simp [a1,b1,List.cons_prefix_cons,h]
  have first := pair [] [] (by intro t; simp)
  have second := pair [A] [A,B] first
  exact pair [A,A] [A,B,A,B] second w

include a3 b3

-- Work backwards through the demanded alternating output. Each nonempty
-- tail is tested once, even when two transitions reach it.
private lemma blockSix (w : List State) :
    [A,B,A,B,A,B] <+: T s1 w ↔
      [B,A,A,A,A,B,A,A,A,A,B,A,A] <+: w ∨
      [B,A,A,A,A,B,A,A,A,A,B,B] <+: w ∨
      [B,A,A,A,A,B,A,A,B,A] <+: w ∨
      [B,A,A,B,A,A,A,B,A,A] <+: w ∨
      [B,A,A,B,A,A,A,B,B] <+: w ∨
      [B,A,A,B,A,B,A] <+: w := by
  have p1B (v : List State) :
      [B] <+: T s1 v ↔ [A] <+: v := by
    cases v with
    | nil => simp [nilT]
    | cons x t => cases x <;> simp [a1,b1,List.cons_prefix_cons]
  have p4B (v : List State) :
      [B] <+: T s4 v ↔ [A,A] <+: v ∨ [B] <+: v := by
    cases v with
    | nil => simp [nilT]
    | cons x t => cases x <;> simp [a4,b4,List.cons_prefix_cons,p1B]
  have p1AB (v : List State) :
      [A,B] <+: T s1 v ↔ [B,A,A] <+: v ∨ [B,B] <+: v := by
    cases v with
    | nil => simp [nilT]
    | cons x t => cases x <;> simp [a1,b1,List.cons_prefix_cons,p4B]
  have p4AB (v : List State) :
      [A,B] <+: T s4 v ↔ [A,B,A,A] <+: v ∨ [A,B,B] <+: v := by
    cases v with
    | nil => simp [nilT]
    | cons x t => cases x <;> simp [a4,b4,List.cons_prefix_cons,p1AB]
  have p3AB (v : List State) :
      [A,B] <+: T s3 v ↔ [A,A,B,A,A] <+: v ∨ [A,A,B,B] <+: v ∨ [B,A] <+: v := by
    cases v with
    | nil => simp [nilT]
    | cons x t => cases x <;> simp [a3,b3,List.cons_prefix_cons,p4AB,p1B]
  have p1BAB (v : List State) :
      [B,A,B] <+: T s1 v ↔ [A,A,A,B,A,A] <+: v ∨ [A,A,A,B,B] <+: v ∨ [A,B,A] <+: v := by
    cases v with
    | nil => simp [nilT]
    | cons x t => cases x <;> simp [a1,b1,List.cons_prefix_cons,p3AB]
  have p4BAB (v : List State) :
      [B,A,B] <+: T s4 v ↔ [A,A,A,A,B,A,A] <+: v ∨ [A,A,A,A,B,B] <+: v ∨ [A,A,B,A] <+: v := by
    cases v with
    | nil => simp [nilT]
    | cons x t => cases x <;> simp [a4,b4,List.cons_prefix_cons,p1BAB]
  have p1ABAB (v : List State) :
      [A,B,A,B] <+: T s1 v ↔ [B,A,A,A,A,B,A,A] <+: v ∨
        [B,A,A,A,A,B,B] <+: v ∨
        [B,A,A,B,A] <+: v := by
    cases v with
    | nil => simp [nilT]
    | cons x t => cases x <;> simp [a1,b1,List.cons_prefix_cons,p4BAB]
  have p4ABAB (v : List State) :
      [A,B,A,B] <+: T s4 v ↔ [A,B,A,A,A,A,B,A,A] <+: v ∨
        [A,B,A,A,A,A,B,B] <+: v ∨
        [A,B,A,A,B,A] <+: v := by
    cases v with
    | nil => simp [nilT]
    | cons x t => cases x <;> simp [a4,b4,List.cons_prefix_cons,p1ABAB]
  have p3ABAB (v : List State) :
      [A,B,A,B] <+: T s3 v ↔ [A,A,B,A,A,A,A,B,A,A] <+: v ∨
        [A,A,B,A,A,A,A,B,B] <+: v ∨
        [A,A,B,A,A,B,A] <+: v ∨
        [B,A,A,A,B,A,A] <+: v ∨
        [B,A,A,A,B,B] <+: v ∨
        [B,A,B,A] <+: v := by
    cases v with
    | nil => simp [nilT]
    | cons x t => cases x <;> simp [a3,b3,List.cons_prefix_cons,p4ABAB,p1BAB]
  have p1BABAB (v : List State) :
      [B,A,B,A,B] <+: T s1 v ↔ [A,A,A,B,A,A,A,A,B,A,A] <+: v ∨
        [A,A,A,B,A,A,A,A,B,B] <+: v ∨
        [A,A,A,B,A,A,B,A] <+: v ∨
        [A,B,A,A,A,B,A,A] <+: v ∨
        [A,B,A,A,A,B,B] <+: v ∨
        [A,B,A,B,A] <+: v := by
    cases v with
    | nil => simp [nilT]
    | cons x t => cases x <;> simp [a1,b1,List.cons_prefix_cons,p3ABAB]
  have p4BABAB (v : List State) :
      [B,A,B,A,B] <+: T s4 v ↔ [A,A,A,A,B,A,A,A,A,B,A,A] <+: v ∨
        [A,A,A,A,B,A,A,A,A,B,B] <+: v ∨
        [A,A,A,A,B,A,A,B,A] <+: v ∨
        [A,A,B,A,A,A,B,A,A] <+: v ∨
        [A,A,B,A,A,A,B,B] <+: v ∨
        [A,A,B,A,B,A] <+: v := by
    cases v with
    | nil => simp [nilT]
    | cons x t => cases x <;> simp [a4,b4,List.cons_prefix_cons,p1BABAB]
  cases w with
  | nil => simp [nilT]
  | cons x t => cases x <;> simp [a1,b1,List.cons_prefix_cons,p4BABAB]

private lemma blockSixFour (w : List State) :
    [A,B,A,B,A,B] <+: T s4 w ↔
      [A,B,A,A,A,A,B,A,A,A,A,B,A,A] <+: w ∨
      [A,B,A,A,A,A,B,A,A,A,A,B,B] <+: w ∨
      [A,B,A,A,A,A,B,A,A,B,A] <+: w ∨
      [A,B,A,A,B,A,A,A,B,A,A] <+: w ∨
      [A,B,A,A,B,A,A,A,B,B] <+: w ∨
      [A,B,A,A,B,A,B,A] <+: w := by
  cases w with
  | nil => simp [nilT]
  | cons x w =>
    cases x <;> simp [a4,b4,List.cons_prefix_cons,blockSix T nilT a1 a3 a4 b1 b3 b4]

include fB fAB fAAB fAAA f0 fA fAA

-- The exceptional words are prefix-free. The first is already blocked.
-- The other thirteen are the minimal prefixes which block the next return.
theorem blockedFeed (w : List State) :
    [A,A,A] <+: feed w ↔
      [A,A,A] <+: w ∨
      [A,A,B,A,B,A,A,A,A,B,A,A,A,A,B,A,A] <+: w ∨
      [A,A,B,A,B,A,A,A,A,B,A,A,A,A,B,B] <+: w ∨
      [A,A,B,A,B,A,A,A,A,B,A,A,B,A] <+: w ∨
      [A,A,B,A,B,A,A,B,A,A,A,B,A,A] <+: w ∨
      [A,A,B,A,B,A,A,B,A,A,A,B,B] <+: w ∨
      [A,A,B,A,B,A,A,B,A,B,A] <+: w ∨
      [A,B,A,B,A,B,A,B] <+: w ∨
      [B,B,A,A,A,A,B,A,A,A,A,B,A,A] <+: w ∨
      [B,B,A,A,A,A,B,A,A,A,A,B,B] <+: w ∨
      [B,B,A,A,A,A,B,A,A,B,A] <+: w ∨
      [B,B,A,A,B,A,A,A,B,A,A] <+: w ∨
      [B,B,A,A,B,A,A,A,B,B] <+: w ∨
      [B,B,A,A,B,A,B,A] <+: w := by
  have y := blockAAA T nilT a1 a4 b1 b4
  have p := blockSix T nilT a1 a3 a4 b1 b3 b4
  have q := blockSixFour T nilT a1 a3 a4 b1 b3 b4
  cases w with
  | nil => simp [f0]
  | cons x w =>
    cases x with
    | B => simp [fB,y,p,List.cons_prefix_cons]
    | A =>
      cases w with
      | nil => simp [fA,List.cons_prefix_cons]
      | cons x w =>
        cases x with
        | B => simp [fAB,y,List.cons_prefix_cons]
        | A =>
          cases w with
          | nil => simp [fAA,List.cons_prefix_cons]
          | cons x w =>
            cases x with
            | A => simp [fAAA,List.cons_prefix_cons]
            | B => simp [fAAB,y,q,List.cons_prefix_cons]

end Block

include spec zeroC succC sNil sCons in
theorem heights :
    rules (fun q x y => ∃ n, cost n q x y) ∧
    (∀ n q x y, cost n q x y → y ≠ []) ∧
    (∀ n w X, serve (cost n) w X → serve (cost (n+1)) w X) ∧
    (∀ n Y, ¬ cost n B [] Y) ∧
    (∀ n Y, cost n A [] Y → Y = [s4,s3]) ∧
    (∀ w X, serve (fun q x y => ∃ n, cost n q x y) w X → ∃ n, serve (cost n) w X) := by
  -- Extra height preserves every transition, including both calls at B,4.
  have up : ∀ n q X Y, cost n q X Y → cost (n+1) q X Y := by
    intro n
    induction n with
    | zero =>
      intro q X Y h
      exact ((zeroC q X Y).mp h).elim
    | succ n ih =>
      intro q X Y h
      have k := (succC n q X Y).mp h
      apply (succC (n+1) q X Y).mpr
      cases X with
      | nil => cases q <;> exact k
      | cons c X =>
        cases q with
        | A =>
          cases c with
          | s1 =>
            obtain ⟨y,e,r⟩ := k
            exact ⟨y, ih B X y e, r⟩
          | _ => exact k
        | B =>
          cases c with
          | s1 =>
            obtain ⟨y,e,r⟩ := k
            exact ⟨y, ih A X y e, r⟩
          | s3 =>
            obtain ⟨y,e,r⟩ := k
            exact ⟨y, ih A X y e, r⟩
          | s4 =>
            rcases k with h0 | ⟨y,z,e,f,r⟩
            · exact Or.inl h0
            · exact Or.inr ⟨y,z,ih B X y e,ih B y z f,r⟩
          | _ => exact k
  have raiseCost {n m : ℕ} (le : n ≤ m) (q : State) (X Y : List Symbol)
      (e : cost n q X Y) : cost m q X Y := by
    induction le with
    | refl => exact e
    | step _ ih => exact up _ q X Y ih
  have liftWord {n m : ℕ} (le : n ≤ m) (w : List State) (X : List Symbol)
      (e : serve (cost n) w X) : serve (cost m) w X := by
    induction w generalizing X with
    | nil => exact (sNil _ _).mpr trivial
    | cons q w ih =>
      obtain ⟨Y,h,t⟩ := (sCons _ _ _ _).mp e
      exact (sCons _ _ _ _).mpr ⟨Y,raiseCost le q X Y h,ih Y t⟩
  refine ⟨?_, ?_, fun n w X h => liftWord (Nat.le_succ n) w X h, ?_, ?_, ?_⟩
  · apply (spec _).mpr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨1, (succC 0 A [] [s4,s3]).mpr rfl⟩
    · exact ⟨1, (succC 0 B [s4] [s4,s3]).mpr (Or.inl ⟨rfl,rfl⟩)⟩
    · rintro X Y ⟨n,h⟩
      exact ⟨n+1, (succC n A (s1 :: X) (s3 :: Y)).mpr ⟨Y,h,rfl⟩⟩
    · intro X
      exact ⟨1, (succC 0 A (s3 :: X) (s4 :: X)).mpr rfl⟩
    · intro X
      exact ⟨1, (succC 0 A (s4 :: X) (s1 :: X)).mpr rfl⟩
    · rintro X Y ⟨n,h⟩
      exact ⟨n+1, (succC n B (s1 :: X) (s4 :: Y)).mpr ⟨Y,h,rfl⟩⟩
    · rintro X Y ⟨n,h⟩
      exact ⟨n+1, (succC n B (s3 :: X) (s1 :: Y)).mpr ⟨Y,h,rfl⟩⟩
    · rintro X Y Z ⟨n,h⟩ ⟨m,k⟩
      exact ⟨max n m + 1, (succC (max n m) B (s4 :: X) (s3 :: Z)).mpr
        (Or.inr ⟨Y,Z,raiseCost (Nat.le_max_left n m) B X Y h,
          raiseCost (Nat.le_max_right n m) B Y Z k,rfl⟩)⟩
  · rintro n q X Y h rfl
    cases n with
    | zero => exact (zeroC _ _ _).mp h
    | succ n =>
      have k := (succC n q X []).mp h
      cases X with
      | nil => cases q <;> simp at k
      | cons c X => cases q <;> cases c <;> simp at k
  · intro n Y h
    cases n with
    | zero => exact (zeroC _ _ _).mp h
    | succ n => exact (succC n B [] Y).mp h
  · intro n Y h
    cases n with
    | zero => exact ((zeroC _ _ _).mp h).elim
    | succ n => exact (succC n A [] Y).mp h
  · -- A finite word admits one common bound on its transition heights.
    intro w X h
    induction w generalizing X with
    | nil => exact ⟨0, (sNil _ _).mpr trivial⟩
    | cons q w ih =>
      obtain ⟨Y,⟨n,e⟩,s⟩ := (sCons _ _ _ _).mp h
      obtain ⟨m,t⟩ := ih Y s
      exact ⟨max n m, (sCons _ _ _ _).mpr ⟨Y,
        raiseCost (Nat.le_max_left n m) q X Y e,
        liftWord (Nat.le_max_right n m) w Y t⟩⟩

section Backward

include nilT a1 a3 a4 b1 b3 b4 succC sNil sCons pop

-- A nonempty suffix rules out the special B event at a lone 4.
-- The suffix after each recursive event stays nonempty by pop.
theorem peelBack (n : ℕ) (w : List State) (X : List Symbol) (hn : X ≠ [])
    (c : Symbol) (hc : c = s1 ∨ c = s3 ∨ c = s4)
    (h : serve (cost (n+1)) w (c :: X)) : serve (cost n) (T c w) X := by
  induction w generalizing X c with
  | nil =>
    rw [nilT]
    exact (sNil _ _).mpr trivial
  | cons q w ih =>
    obtain ⟨Y, e, f⟩ := (sCons _ _ _ _).mp h
    cases q with
    | A =>
      rcases hc with rfl | rfl | rfl
      · obtain ⟨y, hy, rfl⟩ := (succC n A (s1 :: X) Y).mp e
        rw [a1]
        exact (sCons _ _ _ _).mpr
          ⟨y, hy, ih y (pop n B X y hy) s3 (.inr (.inl rfl)) f⟩
      · have ey : Y = s4 :: X := (succC n A (s3 :: X) Y).mp e
        subst Y
        rw [a3]
        exact ih X hn s4 (.inr (.inr rfl)) f
      · have ey : Y = s1 :: X := (succC n A (s4 :: X) Y).mp e
        subst Y
        rw [a4]
        exact ih X hn s1 (.inl rfl) f
    | B =>
      rcases hc with rfl | rfl | rfl
      · obtain ⟨y, hy, rfl⟩ := (succC n B (s1 :: X) Y).mp e
        rw [b1]
        exact (sCons _ _ _ _).mpr
          ⟨y, hy, ih y (pop n A X y hy) s4 (.inr (.inr rfl)) f⟩
      · obtain ⟨y, hy, rfl⟩ := (succC n B (s3 :: X) Y).mp e
        rw [b3]
        exact (sCons _ _ _ _).mpr
          ⟨y, hy, ih y (pop n A X y hy) s1 (.inl rfl) f⟩
      · rcases (succC n B (s4 :: X) Y).mp e with ⟨bad, _⟩ | ⟨y, z, hy, hz, rfl⟩
        · exact (hn bad).elim
        rw [b4]
        exact (sCons _ _ _ _).mpr ⟨y, hy, (sCons _ _ _ _).mpr
          ⟨z, hz, ih z (pop n B y z hz) s3 (.inr (.inl rfl)) f⟩⟩

end Backward

section HeightOne

include zeroC succC sCons

-- At height one a boundary event can create a second cell, but
-- it cannot process that second cell recursively.
theorem heightOne (w : List State) (h : serve (cost 1) w [s3]) :
    w = [] ∨ w = [A] ∨ w = [A,A] ∨ w = [A,B] ∨ w = [A,B,A] := by
  have stop (u : List State) (X : List Symbol)
      (hu : serve (cost 1) u (s1 :: X)) : u = [] := by
    cases u with
    | nil => rfl
    | cons q u =>
      obtain ⟨Y, e, _⟩ := (sCons _ _ _ _).mp hu
      cases q with
      | A =>
        obtain ⟨y, hy, _⟩ := (succC 0 A (s1 :: X) Y).mp e
        exact ((zeroC B X y).mp hy).elim
      | B =>
        obtain ⟨y, hy, _⟩ := (succC 0 B (s1 :: X) Y).mp e
        exact ((zeroC A X y).mp hy).elim
  cases w with
  | nil => exact .inl rfl
  | cons q w =>
    obtain ⟨Y, e, f⟩ := (sCons _ _ _ _).mp h
    cases q with
    | B =>
      obtain ⟨y, hy, _⟩ := (succC 0 B [s3] Y).mp e
      exact ((zeroC A [] y).mp hy).elim
    | A =>
      have ey : Y = [s4] := (succC 0 A [s3] Y).mp e
      subst Y
      cases w with
      | nil => exact .inr (.inl rfl)
      | cons q w =>
        obtain ⟨Z, ez, fz⟩ := (sCons _ _ _ _).mp f
        cases q with
        | A =>
          have eq : Z = [s1] := (succC 0 A [s4] Z).mp ez
          subst Z
          rw [stop w [] fz]
          exact .inr (.inr (.inl rfl))
        | B =>
          rcases (succC 0 B [s4] Z).mp ez with ⟨_, rfl⟩ | ⟨y, _, hy, _, _⟩
          · cases w with
            | nil => exact .inr (.inr (.inr (.inl rfl)))
            | cons q w =>
              obtain ⟨R, er, fr⟩ := (sCons _ _ _ _).mp fz
              cases q with
              | B =>
                rcases (succC 0 B [s4,s3] R).mp er with ⟨bad, _⟩ | ⟨y, _, hy, _, _⟩
                · contradiction
                · exact ((zeroC B [s3] y).mp hy).elim
              | A =>
                have eq : R = [s1,s3] := (succC 0 A [s4,s3] R).mp er
                subst R
                rw [stop w [s3] fr]
                exact .inr (.inr (.inr (.inr rfl)))
          · exact ((zeroC B [] y).mp hy).elim

end HeightOne

section ResetBack

include nilT a1 a3 a4 b1 b3 b4 fB fAB fAAB f0 fA fAA
include succC sNil sCons pop liftC noB onlyA

-- Each first B restores the marker [s3] behind either one or two new
-- symbols. Peel off these symbols, spending one unit of height overall.
theorem backStep (n : ℕ) (hn : 0 < n) (w : List State)
    (h : serve (cost (n+1)) w [s3]) :
    ¬ ([A,A,A] <+: w) ∧ serve (cost n) (feed w) [s3] := by
  have peel := peelBack T nilT a1 a3 a4 b1 b3 b4 cost succC serve sNil sCons pop n
  have twice (v : List State) (c : Symbol) (hc : c = s1 ∨ c = s3 ∨ c = s4)
      (hv : serve (cost (n+1)) v [c,s4,s3]) :
      serve (cost n) (T s4 (T c v)) [s3] := by
    have h' := peel v [s4,s3] (by simp) c hc hv
    exact peel (T c v) [s3] (by simp) s4 (.inr (.inr rfl)) (liftC n _ _ h')
  have initial : cost n A [s3] [s4] ∧ cost n A [s4] [s1] := by
    cases n with
    | zero => omega
    | succ k =>
      exact ⟨(succC k A [s3] [s4]).mpr rfl, (succC k A [s4] [s1]).mpr rfl⟩
  cases w with
  | nil =>
    rw [f0]
    exact ⟨by simp, (sNil _ _).mpr trivial⟩
  | cons q w =>
    obtain ⟨Y, e, f⟩ := (sCons _ _ _ _).mp h
    cases q with
    | B =>
      obtain ⟨y, hy, rfl⟩ := (succC n B [s3] Y).mp e
      have ey := onlyA n y hy
      subst y
      rw [fB]
      exact ⟨by simp [List.cons_prefix_cons], twice w s1 (.inl rfl) f⟩
    | A =>
      have ey : Y = [s4] := (succC n A [s3] Y).mp e
      subst Y
      cases w with
      | nil =>
        rw [fA]
        exact ⟨by simp [List.cons_prefix_cons], (sCons _ _ _ _).mpr
          ⟨[s4], initial.1, (sNil _ _).mpr trivial⟩⟩
      | cons q w =>
        obtain ⟨Z, ez, fz⟩ := (sCons _ _ _ _).mp f
        cases q with
        | B =>
          rcases (succC n B [s4] Z).mp ez with ⟨_, rfl⟩ | ⟨y, _, hy, _, _⟩
          · rw [fAB]
            exact ⟨by simp [List.cons_prefix_cons],
              peel w [s3] (by simp) s4 (.inr (.inr rfl)) fz⟩
          · exact (noB n y hy).elim
        | A =>
          have eq : Z = [s1] := (succC n A [s4] Z).mp ez
          subst Z
          cases w with
          | nil =>
            rw [fAA]
            exact ⟨by simp [List.cons_prefix_cons], (sCons _ _ _ _).mpr
              ⟨[s4], initial.1, (sCons _ _ _ _).mpr
                ⟨[s1], initial.2, (sNil _ _).mpr trivial⟩⟩⟩
          | cons q w =>
            obtain ⟨R, er, fr⟩ := (sCons _ _ _ _).mp fz
            cases q with
            | A =>
              obtain ⟨y, hy, _⟩ := (succC n A [s1] R).mp er
              exact (noB n y hy).elim
            | B =>
              obtain ⟨y, hy, rfl⟩ := (succC n B [s1] R).mp er
              have ey := onlyA n y hy
              subst y
              rw [fAAB]
              exact ⟨by simp [List.cons_prefix_cons], twice w s4 (.inr (.inr rfl)) fr⟩

end ResetBack

section Forward

include spec sNil sCons

-- A two-letter word starting with B creates the stack [s1,s4,s3].
-- BB is immediate on this stack, and that same pair of B events
-- supplies the recursive B-on-4 call needed for BA.
theorem served (D : State → List Symbol → List Symbol → Prop) (ok : rules D)
    (w : List State) (short : w.length ≤ 2) : serve D w [s3] := by
  obtain ⟨ea, eb, ra1, ra3, ra4, rb1, rb3, rb4⟩ := (spec D).mp ok
  have firstB : D B [s3] [s1,s4,s3] := rb3 [] _ ea
  have nextB : D B [s1,s4,s3] [s4,s1,s3] := rb1 _ _ (ra4 [s3])
  have nextA : D A [s1,s4,s3] [s3,s3,s4,s1,s3] :=
    ra1 _ _ (rb4 _ _ _ firstB nextB)
  have stop (X : List Symbol) : serve D [] X := (sNil _ _).mpr trivial
  cases w with
  | nil => exact stop _
  | cons q w =>
    cases w with
    | nil =>
      apply (sCons _ _ _ _).mpr
      cases q with
      | A => exact ⟨_, ra3 [], stop _⟩
      | B => exact ⟨_, firstB, stop _⟩
    | cons r w =>
      simp only [List.length_cons] at short
      have empty : w = [] := List.length_eq_zero_iff.mp (by omega)
      subst w
      apply (sCons _ _ _ _).mpr
      cases q with
      | A =>
        refine ⟨_, ra3 [], (sCons _ _ _ _).mpr ?_⟩
        cases r with
        | A => exact ⟨_, ra4 [], stop _⟩
        | B => exact ⟨_, eb, stop _⟩
      | B =>
        refine ⟨_, firstB, (sCons _ _ _ _).mpr ?_⟩
        cases r with
        | A => exact ⟨_, nextA, stop _⟩
        | B => exact ⟨_, nextB, stop _⟩

include nilT a1 a3 a4 b1 b3 b4

-- Rebuild the events at one more cell. The two leading B events
-- of the fourth-symbol expansion are consumed in their given order.
theorem peel (D : State → List Symbol → List Symbol → Prop) (ok : rules D)
    (w : List State) (X : List Symbol) (c : Symbol) (hc : c = s1 ∨ c = s3 ∨ c = s4)
    (h : serve D (T c w) X) : serve D w (c :: X) := by
  obtain ⟨_, _, ra1, ra3, ra4, rb1, rb3, rb4⟩ := (spec D).mp ok
  induction w generalizing X c with
  | nil =>
    rw [nilT] at h
    exact (sNil _ _).mpr ((sNil _ _).mp h)
  | cons q w ih =>
    apply (sCons _ _ _ _).mpr
    cases q with
    | A =>
      rcases hc with rfl | rfl | rfl
      · rw [a1] at h
        obtain ⟨Y, e, f⟩ := (sCons _ _ _ _).mp h
        exact ⟨_, ra1 _ _ e, ih Y s3 (.inr (.inl rfl)) f⟩
      · rw [a3] at h
        exact ⟨_, ra3 X, ih X s4 (.inr (.inr rfl)) h⟩
      · rw [a4] at h
        exact ⟨_, ra4 X, ih X s1 (.inl rfl) h⟩
    | B =>
      rcases hc with rfl | rfl | rfl
      · rw [b1] at h
        obtain ⟨Y, e, f⟩ := (sCons _ _ _ _).mp h
        exact ⟨_, rb1 _ _ e, ih Y s4 (.inr (.inr rfl)) f⟩
      · rw [b3] at h
        obtain ⟨Y, e, f⟩ := (sCons _ _ _ _).mp h
        exact ⟨_, rb3 _ _ e, ih Y s1 (.inl rfl) f⟩
      · rw [b4] at h
        obtain ⟨Y, e, f⟩ := (sCons _ _ _ _).mp h
        obtain ⟨Z, g, k⟩ := (sCons _ _ _ _).mp f
        exact ⟨_, rb4 _ _ _ e g, ih Z s3 (.inr (.inl rfl)) k⟩

include fB fAB fAAB

-- At the first B the three possible prefixes leave stacks
-- [s1,s4,s3], [s4,s3], and [s4,s4,s3], respectively.
theorem feedBack (D : State → List Symbol → List Symbol → Prop) (ok : rules D)
    (w : List State) (safe : ¬ ([A,A,A] <+: w)) (h : serve D (feed w) [s3]) :
    serve D w [s3] := by
  have small := served rules spec serve sNil sCons D ok
  have cell := peel rules spec T nilT a1 a3 a4 b1 b3 b4 serve sNil sCons D ok
  have four (v : List State) (hv : serve D (T s4 v) [s3]) : serve D v [s4,s3] :=
    cell v [s3] s4 (.inr (.inr rfl)) hv
  obtain ⟨ea, eb, _, ra3, ra4, rb1, rb3, _⟩ := (spec D).mp ok
  cases w with
  | nil => exact small [] (by decide)
  | cons q w =>
    cases q with
    | B =>
      rw [fB] at h
      exact (sCons _ _ _ _).mpr ⟨_, rb3 [] _ ea, cell w [s4,s3] s1 (.inl rfl) (four _ h)⟩
    | A =>
      cases w with
      | nil => exact small [A] (by decide)
      | cons q w =>
        cases q with
        | B =>
          rw [fAB] at h
          exact (sCons _ _ _ _).mpr ⟨_, ra3 [], (sCons _ _ _ _).mpr ⟨_, eb, four w h⟩⟩
        | A =>
          cases w with
          | nil => exact small [A,A] (by decide)
          | cons q w =>
            cases q with
            | A => exact (safe ⟨w, rfl⟩).elim
            | B =>
              rw [fAAB] at h
              exact (sCons _ _ _ _).mpr ⟨_, ra3 [], (sCons _ _ _ _).mpr
                ⟨_, ra4 [], (sCons _ _ _ _).mpr
                  ⟨_, rb1 [] _ ea, cell w [s4,s3] s4 (.inr (.inr rfl)) (four _ h)⟩⟩⟩

end Forward

include sCons in
theorem joinSix (D : State → List Symbol → List Symbol → Prop)
    (uniq : ∀ q x y z, D q x y → D q x z → y = z)
    (many : ∀ n : ℕ, serve D (List.replicate n [B,B,A,B,A,B]).flatten [s3,s4,s1,s3]) :
    ∃ W : ℕ → List Symbol, W 0 = [s3,s4,s1,s3] ∧
      ∀ i, ∃ P Q R S Z, D B (W i) P ∧ D B P Q ∧ D A Q R ∧
        D B R S ∧ D A S Z ∧ D B Z (W (i+1)) := by
  let words := fun n : ℕ => (List.replicate n [B,B,A,B,A,B]).flatten
  let Good := {x : List Symbol // ∀ n, serve D (words n) x}
  -- The first output of the shortest demand works for every longer one.
  have consume (q : State) (u : List State) (x : List Symbol)
      (h : ∀ n, serve D (q :: (u ++ words n)) x) :
      ∃ y, D q x y ∧ ∀ n, serve D (u ++ words n) y := by
    obtain ⟨y,e,_⟩ := (sCons _ _ _ _).mp (h 0)
    refine ⟨y,e,?_⟩
    intro n
    obtain ⟨z,f,t⟩ := (sCons _ _ _ _).mp (h n)
    rw [uniq q x y z e f]
    exact t
  have advance (x : Good) :
      ∃ y : Good, ∃ P Q R S Z, D B x.val P ∧ D B P Q ∧ D A Q R ∧
        D B R S ∧ D A S Z ∧ D B Z y.val := by
    have front (n : ℕ) : serve D (B :: ([B,A,B,A,B] ++ words n)) x.val := by
      have h := x.property (n+1)
      unfold words at h
      rw [List.replicate_succ, List.flatten_cons] at h
      exact h
    obtain ⟨P,e₁,h₁⟩ := consume B [B,A,B,A,B] x.val front
    obtain ⟨Q,e₂,h₂⟩ := consume B [A,B,A,B] P h₁
    obtain ⟨R,e₃,h₃⟩ := consume A [B,A,B] Q h₂
    obtain ⟨S,e₄,h₄⟩ := consume B [A,B] R h₃
    obtain ⟨Z,e₅,h₅⟩ := consume A [B] S h₄
    obtain ⟨Y,e₆,h₆⟩ := consume B [] Z h₅
    exact ⟨⟨Y,h₆⟩,P,Q,R,S,Z,e₁,e₂,e₃,e₄,e₅,e₆⟩
  let seed : Good := ⟨[s3,s4,s1,s3], many⟩
  let walk : ℕ → Good :=
    Nat.rec (motive := fun _ => Good) seed (fun _ x => Classical.choose (advance x))
  exact ⟨fun i => (walk i).val, rfl, fun i => Classical.choose_spec (advance (walk i))⟩

include sNil sCons in
theorem longWords (D : State → List Symbol → List Symbol → Prop) (W : ℕ → List Symbol)
    (w0 : W 0 = [s3,s4,s1,s3])
    (h : ∀ i, ∃ P Q R S Z, D B (W i) P ∧ D B P Q ∧ D A Q R ∧
      D B R S ∧ D A S Z ∧ D B Z (W (i+1))) :
    ∀ n : ℕ, serve D (List.replicate n [B,B,A,B,A,B]).flatten [s3,s4,s1,s3] := by
  have suffix (n i : ℕ) : serve D (List.replicate n [B,B,A,B,A,B]).flatten (W i) := by
    induction n generalizing i with
    | zero => exact (sNil D (W i)).mpr trivial
    | succ n ih =>
      obtain ⟨P,Q,R,S,Z,e₁,e₂,e₃,e₄,e₅,e₆⟩ := h i
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
        sCons]
      exact ⟨P,e₁,Q,e₂,R,e₃,S,e₄,Z,e₅,W (i+1),e₆,ih (i+1)⟩
  intro n
  rw [← w0]
  exact suffix n 0

include nilT a1 a3 a4 b1 b3 b4 fB fAB fAAB f0 fA fAA spec zeroC succC sNil sCons in
theorem criterion :
    let input := fun n => T s1 (T s4 (T s3 (List.replicate n [B,B,A,B,A,B]).flatten))
    OMA.R_bb25_root_three_R1.H2 ↔
      (∀ n j : ℕ, ¬ ([A,A,A] <+: feed^[j] (input n))) ∧
      (∀ n : ℕ, ∃ d : ℕ, (feed^[d] (input n)).length ≤ 2 ∨ [A,A,A] <+: feed^[d] (input n)) := by
  intro input
  constructor
  · intro h
    obtain ⟨cl,np,up,no,only,finite⟩ := heights rules spec cost zeroC succC serve sNil sCons
    let E : State → List Symbol → List Symbol → Prop := fun q x y => ∃ i, cost i q x y
    obtain ⟨W,start,steps⟩ := h E ((spec E).mp cl)
    have many := longWords serve sNil sCons E W start steps
    have bounded (n : ℕ) : ∃ k, serve (cost (k+1)) (input n) [s3] := by
      obtain ⟨k,hk⟩ := finite _ _ (many n)
      have pull := peelBack T nilT a1 a3 a4 b1 b3 b4 cost succC serve sNil sCons np
      have l := up _ _ _ (up _ _ _ (up _ _ _ (up _ _ _ hk)))
      have x := pull (k+3) _ [s4,s1,s3] (by simp) s3 (.inr (.inl rfl)) l
      have y := pull (k+2) _ [s1,s3] (by simp) s4 (.inr (.inr rfl)) x
      exact ⟨k,pull (k+1) _ [s3] (by simp) s1 (.inl rfl) y⟩
    have back := backStep T nilT a1 a3 a4 b1 b3 b4 feed fB fAB fAAB f0 fA fAA
      cost succC serve sNil sCons np up no only
    have ends (k : ℕ) (w : List State) (hw : serve (cost (k+1)) w [s3]) :
        (feed^[k+1] w).length ≤ 2 := by
      induction k generalizing w with
      | zero =>
        rcases heightOne cost zeroC succC serve sCons w hw with rfl|rfl|rfl|rfl|rfl <;>
          simp [f0,fA,fAA,fAB,a4,nilT]
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        exact ih _ (back (k+1) (by omega) w hw).2
    constructor
    · intro n j
      obtain ⟨k,hk⟩ := bounded n
      have hh : serve (cost (k+1)) (feed^[j] (input n)) [s3] := by
        induction j with
        | zero => exact hk
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact (back (k+1) (by omega) _ (up _ _ _ ih)).2
      exact (back (k+1) (by omega) _ (up _ _ _ hh)).1
    · intro n
      obtain ⟨k,hk⟩ := bounded n
      exact ⟨k+1,.inl (ends _ _ hk)⟩
  · rintro ⟨safe,term⟩ E ok
    obtain ⟨D,cl,sub,uniq⟩ := deterministic rules spec E ((spec E).mpr ok)
    have many (n : ℕ) : serve D (List.replicate n [B,B,A,B,A,B]).flatten [s3,s4,s1,s3] := by
      have reach (d : ℕ) (w : List State) (len : (feed^[d] w).length ≤ 2)
          (all : ∀ j, ¬ ([A,A,A] <+: feed^[j] w)) : serve D w [s3] := by
        induction d generalizing w with
        | zero => exact served rules spec serve sNil sCons D cl w len
        | succ d ih =>
          rw [Function.iterate_succ_apply] at len
          apply feedBack rules spec T nilT a1 a3 a4 b1 b3 b4 feed fB fAB fAAB serve sNil sCons D cl w (all 0)
          apply ih (feed w) len
          intro j
          rw [← Function.iterate_succ_apply]
          exact all (j+1)
      obtain ⟨d,endcond⟩ := term n
      have done := reach d (input n) (endcond.resolve_right (safe n d)) (safe n)
      have push := peel rules spec T nilT a1 a3 a4 b1 b3 b4 serve sNil sCons D cl
      exact push _ _ s3 (.inr (.inl rfl)) (push _ _ s4 (.inr (.inr rfl)) (push _ _ s1 (.inl rfl) done))
    obtain ⟨W,hW,steps⟩ := joinSix serve sCons D uniq many
    refine ⟨W,hW,?_⟩
    intro i
    obtain ⟨P,Q,R,S,Z,a,b,c,d,e,f⟩ := steps i
    exact ⟨P,Q,R,S,Z,sub _ _ _ a,sub _ _ _ b,sub _ _ _ c,sub _ _ _ d,sub _ _ _ e,sub _ _ _ f⟩

/-- Both tests are also necessary, by the finite heights of the derivations. -/
theorem exactTest : OMA.R_bb25_root_three_R1.H2 ↔ H1 ∧ H2 := by
  let rules := fun E : State → List Symbol → List Symbol → Prop =>
    (E .A [] [s4, s3] ∧ E .B [s4] [s4, s3] ∧
      (∀ X Y, E .B X Y → E .A (s1 :: X) (s3 :: Y)) ∧
      (∀ X, E .A (s3 :: X) (s4 :: X)) ∧
      (∀ X, E .A (s4 :: X) (s1 :: X)) ∧
      (∀ X Y, E .A X Y → E .B (s1 :: X) (s4 :: Y)) ∧
      (∀ X Y, E .A X Y → E .B (s3 :: X) (s1 :: Y)) ∧
      (∀ X Y Z, E .B X Y → E .B Y Z → E .B (s4 :: X) (s3 :: Z)))
  let T := fun (c : Symbol) (w : List State) =>
    List.rec (motive := fun _ => Symbol → List State)
      (fun _ => []) (fun q _ next a => match q,a with
        | .A,.s1 => B :: next s3
        | .A,.s3 => next s4
        | .A,.s4 => next s1
        | .B,.s1 => A :: next s4
        | .B,.s3 => A :: next s1
        | .B,.s4 => B :: B :: next s3
        | _,_ => []) w c
  let feed := fun w : List State => match w with
    | B :: u => T s4 (T s1 u)
    | A :: B :: u => T s4 u
    | A :: A :: B :: u => T s4 (T s4 u)
    | _ => w
  let serve := fun (E : State → List Symbol → List Symbol → Prop) (w : List State) (X : List Symbol) =>
    List.rec (motive := fun _ => List Symbol → Prop) (fun _ => True)
      (fun q _ next x => ∃ y, E q x y ∧ next y) w X
  let cost := fun n : ℕ =>
    Nat.rec (motive := fun _ => State → List Symbol → List Symbol → Prop)
      (fun _ _ _ => False) (fun _ prev q X Y =>
        match q, X with
        | .A, [] => Y = [s4,s3]
        | .A, s1 :: x => ∃ y, prev .B x y ∧ Y = s3 :: y
        | .A, s3 :: x => Y = s4 :: x
        | .A, s4 :: x => Y = s1 :: x
        | .B, s1 :: x => ∃ y, prev .A x y ∧ Y = s4 :: y
        | .B, s3 :: x => ∃ y, prev .A x y ∧ Y = s1 :: y
        | .B, s4 :: x => (x = [] ∧ Y = [s4,s3]) ∨
            ∃ y z, prev .B x y ∧ prev .B y z ∧ Y = s3 :: z
        | _, _ => False) n
  exact criterion rules (fun _ => Iff.rfl) T (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    feed (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl rfl
    cost (fun _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    serve (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)

theorem main : H1 → H2 → OMA.R_bb25_root_three_R1.H2 :=
  fun a b => exactTest.mpr ⟨a,b⟩

end OMA.R_bb25_root_three_R1_H2_R1
