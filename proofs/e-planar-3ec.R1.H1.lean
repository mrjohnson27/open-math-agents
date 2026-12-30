import OMAReductions.R_e_planar_3ec_R1
import Mathlib

-- Credit: @Qwert-ly

noncomputable section
open Classical
open Turing OMA.S_e_planar_3ec

namespace PlanarRowTM

abbrev Bits := List Bool

def ones (n : ℕ) : Bits := List.replicate n true

def header (n : ℕ) : Bits := ones n ++ [false]

-- The empty input also ends the header. Missing matrix entries read as zero.
def parse : Bits → ℕ × Bits
  | [] => (0, [])
  | false :: x => (0, x)
  | true :: x => ((parse x).1 + 1, (parse x).2)

lemma parse_bound (x : Bits) : (parse x).1 ≤ x.length ∧ (parse x).2.length ≤ x.length := by
  induction x with
  | nil => simp [parse]
  | cons b x ih =>
    cases b <;> simp only [parse, List.length_cons] <;> omega

lemma parse_header (n : ℕ) (x : Bits) : parse (header n ++ x) = (n, x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change parse (true :: (header n ++ x)) = _
    rw [parse, ih]

def bit (x : Bits) := x.head?.getD false

def cells : ℕ → Bits → Bits
  | 0, _ => []
  | n + 1, x => bit x :: cells n x.tail

@[simp] lemma cells_length (n : ℕ) (x : Bits) : (cells n x).length = n := by
  induction n generalizing x <;> simp [cells, *]

lemma cells_append (a x : Bits) : cells a.length (a ++ x) = a := by
  induction a with
  | nil => rfl
  | cons b a ih => simp [cells, bit, ih]

def wt (a : Bits) : ℕ := a.countP id

def pass (d : ℕ) : Bool := decide (d ≤ 3)

def keep (d : ℕ) : Bool := decide (d = 3)

def mask (u b : Bool) := if u then b else false

def clean (a : Bits) := a.map (mask (keep (wt a)))

-- The flag records whether the entire block can be returned.
def block (n : ℕ) : ℕ → Bits → Bool × Bits
  | 0, _ => (true, [])
  | k + 1, x =>
    (pass (wt (cells n x)) && (block n k (x.drop n)).1,
     clean (cells n x) ++ (block n k (x.drop n)).2)

lemma block_length (n k : ℕ) (x : Bits) : (block n k x).2.length = k * n := by
  induction k generalizing x with
  | zero => simp [block]
  | succ k ih => simp [block, clean, ih, Nat.succ_mul, Nat.add_comm]

def answer (n : ℕ) (x : Bits) : Bits :=
  if (block n n x).1 then header n ++ (block n n x).2 else []

def transform (x : Bits) : Bits := answer (parse x).1 (parse x).2

section Matrix

variable {n : ℕ} (A : Fin n → Fin n → Bool)

def deg (i : Fin n) := (Finset.univ.filter fun j => A i j = true).card

def row (i : Fin n) := (List.finRange n).map (A i)

def erased (i j : Fin n) := if deg A i = 3 then A i j else false

lemma wt_row (i : Fin n) : wt (row A i) = deg A i := by
  have h := (List.nodup_finRange n).card_eq_countP (P := fun j => A i j = true)
  simpa [wt, row, deg, Function.comp_def, Bool.decide_coe] using h.symm

lemma clean_row (i : Fin n) : clean (row A i) = row (erased A) i := by
  rw [clean, wt_row]
  simp [row, List.map_map, Function.comp_def, mask, keep, erased]

lemma block_rows (idx : List (Fin n)) :
    ((block n idx.length (idx.flatMap (row A))).1 = true ↔ ∀ i ∈ idx, deg A i ≤ 3) ∧
    (block n idx.length (idx.flatMap (row A))).2 = idx.flatMap (row (erased A)) := by
  induction idx with
  | nil => simp [block]
  | cons i idx ih =>
    have hl : (row A i).length = n := by simp [row]
    have hc : cells n (row A i ++ idx.flatMap (row A)) = row A i :=
      by simpa only [hl] using cells_append (row A i) (idx.flatMap (row A))
    have hd : (row A i ++ idx.flatMap (row A)).drop n = idx.flatMap (row A) :=
      List.drop_left' hl
    simp only [List.length_cons, List.flatMap_cons, block, hc, hd, clean_row, wt_row]
    simp [pass, ih.1, ih.2]

lemma on_matrix :
    ((∀ i, deg A i ≤ 3) → transform (encode n A) = encode n (erased A)) ∧
    (¬ (∀ i, deg A i ≤ 3) → transform (encode n A) = []) := by
  have h := block_rows A (List.finRange n)
  simp only [List.length_finRange, List.mem_finRange, true_implies] at h
  change ((∀ i, deg A i ≤ 3) →
      transform (header n ++ (List.finRange n).flatMap (row A)) =
        header n ++ (List.finRange n).flatMap (row (erased A))) ∧
    (¬ (∀ i, deg A i ≤ 3) →
      transform (header n ++ (List.finRange n).flatMap (row A)) = [])
  simp only [transform, parse_header, answer, h.1, h.2]
  constructor <;> intro ha <;> simp [ha]

end Matrix

-- Four is the overflow state.
def cap (t : ℕ) : Fin 5 := ⟨min t 4, by omega⟩

lemma cap_next (t : ℕ) : cap ((cap t).val + 1) = cap (t + 1) := by
  apply Fin.ext
  simp only [cap]
  omega

lemma pass_cap (t : ℕ) : pass (cap t).val = pass t := by
  by_cases h : t ≤ 3
  · simp [cap, min_eq_left (show t ≤ 4 by omega)]
  · simp [cap, min_eq_right (show 4 ≤ t by omega), pass, h]

lemma keep_cap (t : ℕ) : keep (cap t).val = keep t := by
  by_cases h : t ≤ 3
  · simp [cap, min_eq_left (show t ≤ 4 by omega)]
  · simp [cap, min_eq_right (show 4 ≤ t by omega), keep, show t ≠ 3 by omega]

inductive Key
  | io | rows | width | back | front | acc
  deriving DecidableEq

instance : Fintype Key where
  elems := {.io, .rows, .width, .back, .front, .acc}
  complete := by intro x; cases x <;> simp

inductive PC
  | start
  | nextRow (ok : Bool)
  | scan (ok : Bool) (c : Fin 5)
  | turn (ok save : Bool)
  | emit (ok : Bool)
  | clearWidth (ok : Bool)
  | drain (ok : Bool)
  | finish (ok : Bool)
  deriving DecidableEq, Fintype

abbrev Alphabet (_ : Key) := Bool
abbrev Instr := TM2.Stmt Alphabet PC (Option Bool)
abbrev Config := TM2.Cfg Alphabet PC (Option Bool)

open TM2.Stmt

def jump (q : PC) : Instr := load (fun _ => none) (goto (fun _ => q))

def popBit (k : Key) (s : Instr) : Instr := pop k (fun _ o => o) s

def mark (k : Key) (s : Instr) : Instr := push k (fun _ => true) s

def code : PC → Instr
  | .start =>
    popBit .io (branch (fun o => o.getD false)
      (mark .rows (mark .width (mark .acc (jump .start))))
      (push .acc (fun _ => false) (jump (.nextRow true))))
  | .nextRow ok =>
    popBit .rows (branch Option.isSome
      (jump (.scan ok (cap 0))) (jump (.clearWidth ok)))
  | .scan ok c =>
    popBit .width (branch Option.isSome
      (popBit .io (push .back (fun o => o.getD false)
        (branch (fun o => o.getD false)
          (jump (.scan ok (cap (c.val + 1)))) (jump (.scan ok c)))))
      (jump (.turn (ok && pass c.val) (keep c.val))))
  | .turn ok save =>
    popBit .back (branch Option.isSome
      (push .front (fun o => mask save (o.getD false)) (jump (.turn ok save)))
      (jump (.emit ok)))
  | .emit ok =>
    popBit .front (branch Option.isSome
      (push .acc (fun o => o.getD false) (mark .width (jump (.emit ok))))
      (jump (.nextRow ok)))
  | .clearWidth ok =>
    popBit .width (branch Option.isSome (jump (.clearWidth ok)) (jump (.drain ok)))
  | .drain ok =>
    popBit .io (branch Option.isSome (jump (.drain ok)) (jump (.finish ok)))
  | .finish ok =>
    popBit .acc (branch Option.isSome
      (if ok then push .io (fun o => o.getD false) (jump (.finish ok))
       else jump (.finish ok))
      (load (fun _ => none) halt))

abbrev machine : FinTM2 where
  K := Key
  k₀ := .io
  k₁ := .io
  Γ := Alphabet
  Λ := PC
  main := .start
  σ := Option Bool
  initialState := none
  m := code

def stkVec (x r w a b y : Bits) : Key → Bits
  | .io => x
  | .rows => r
  | .width => w
  | .back => a
  | .front => b
  | .acc => y

def cfg (p : PC) (x r w a b y : Bits) : Config :=
  ⟨some p, none, stkVec x r w a b y⟩

def stopped (x : Bits) : Config := ⟨none, none, stkVec x [] [] [] [] []⟩

lemma initial_eq (x : Bits) : initList machine x = cfg .start x [] [] [] [] [] := by
  have h : (initList machine x).stk = stkVec x [] [] [] [] [] := by
    funext k
    change Key at k
    cases k <;> rfl
  exact congrArg (fun s => (⟨some .start, none, s⟩ : Config)) h

lemma final_eq (x : Bits) : haltList machine x = stopped x := by
  have h : (haltList machine x).stk = stkVec x [] [] [] [] [] := by
    funext k
    change Key at k
    cases k <;> rfl
  exact congrArg (fun s => (⟨none, none, s⟩ : Config)) h

def Run (a b : Config) (t : ℕ) : Prop :=
  (fun z : Option Config => z.bind (TM2.step code))^[t] (some a) = some b

lemma Run.trans {a b c : Config} {s t : ℕ} (h : Run a b s) (g : Run b c t) :
    Run a c (s + t) := by
  unfold Run at *
  rw [Nat.add_comm, Function.iterate_add_apply, h, g]

lemma Run.time {a b : Config} {s t : ℕ} (h : Run a b s) (e : s = t) : Run a b t :=
  e ▸ h

def exec (p : PC) (x r w a b y : Bits) :=
  TM2.stepAux (code p) none (stkVec x r w a b y)

lemma tick {p : PC} {x r w a b y : Bits} {z : Config}
    (hl : (exec p x r w a b y).l = z.l)
    (hv : (exec p x r w a b y).var = z.var)
    (hs : ∀ k, (exec p x r w a b y).stk k = z.stk k) :
    Run (cfg p x r w a b y) z 1 := by
  change some (exec p x r w a b y) = some z
  have he : ∀ u v : Config, u.l = v.l → u.var = v.var → u.stk = v.stk → u = v := by
    intro u v
    cases u
    cases v
    dsimp only
    rintro rfl rfl rfl
    rfl
  exact congrArg some (he _ _ hl hv (funext hs))

lemma start_run (x : Bits) (i : ℕ) :
    Run (cfg .start x (ones i) (ones i) [] [] (ones i))
      (cfg (.nextRow true) (parse x).2 (ones (i + (parse x).1))
        (ones (i + (parse x).1)) [] [] (false :: ones (i + (parse x).1)))
      ((parse x).1 + 1) := by
  induction x generalizing i with
  | nil =>
    apply tick
    · rfl
    · rfl
    · intro k; cases k <;> rfl
  | cons u x ih =>
    cases u with
    | false =>
      apply tick
      · rfl
      · rfl
      · intro k; cases k <;> rfl
    | true =>
      have step : Run (cfg .start (true :: x) (ones i) (ones i) [] [] (ones i))
          (cfg .start x (ones (i+1)) (ones (i+1)) [] [] (ones (i+1))) 1 := by
        apply tick
        · rfl
        · rfl
        · intro k; cases k <;> rfl
      have h := step.trans (ih (i+1))
      rw [show i+1+(parse x).1 = i+((parse x).1+1) by omega] at h
      simp only [parse]
      exact h.time (by omega)

lemma read_one (ok : Bool) (x r a y : Bits) (n t : ℕ) :
    Run (cfg (.scan ok (cap t)) x r (ones (n+1)) a [] y)
      (cfg (.scan ok (cap (t + if bit x then 1 else 0))) x.tail r (ones n)
        (bit x :: a) [] y) 1 := by
  cases x with
  | nil =>
    apply tick
    · rfl
    · rfl
    · intro k; cases k <;> rfl
  | cons u x =>
    cases u with
    | false =>
      apply tick
      · rfl
      · rfl
      · intro k; cases k <;> rfl
    | true =>
      change Run _ (cfg (.scan ok (cap (t+1))) x r (ones n) (true :: a) [] y) 1
      rw [← cap_next t]
      apply tick
      · rfl
      · rfl
      · intro k; cases k <;> rfl

lemma scan_run (ok : Bool) (x r a y : Bits) (n t : ℕ) :
    Run (cfg (.scan ok (cap t)) x r (ones n) a [] y)
      (cfg (.turn (ok && pass (t + wt (cells n x))) (keep (t + wt (cells n x))))
        (x.drop n) r [] ((cells n x).reverse ++ a) [] y) (n+1) := by
  induction n generalizing x a t with
  | zero =>
    have h : Run (cfg (.scan ok (cap t)) x r [] a [] y)
        (cfg (.turn (ok && pass (cap t).val) (keep (cap t).val)) x r [] a [] y) 1 := by
      apply tick
      · rfl
      · rfl
      · intro k; cases k <;> rfl
    rw [pass_cap, keep_cap] at h
    simpa [ones, cells, wt] using h
  | succ n ih =>
    have h := (read_one ok x r a y n t).trans
      (ih x.tail (bit x :: a) (t + if bit x then 1 else 0))
    have e : t + wt (cells (n+1) x) =
        t + (if bit x then 1 else 0) + wt (cells n x.tail) := by
      simp only [cells, wt, List.countP_cons, id_eq]
      omega
    rw [e]
    simpa only [cells, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, List.drop_tail, Nat.one_add] using h

-- The second pass restores forward order, applying the row mask.
lemma turn_run (ok save : Bool) (x r a b y : Bits) :
    Run (cfg (.turn ok save) x r [] a b y)
      (cfg (.emit ok) x r [] [] (a.reverse.map (mask save) ++ b) y)
      (a.length + 1) := by
  induction a generalizing b with
  | nil =>
    simp only [List.reverse_nil, List.map_nil, List.nil_append, List.length_nil]
    apply tick
    · rfl
    · rfl
    · intro k; cases k <;> rfl
  | cons u a ih =>
    have step : Run (cfg (.turn ok save) x r [] (u :: a) b y)
        (cfg (.turn ok save) x r [] a (mask save u :: b) y) 1 := by
      apply tick
      · rfl
      · rfl
      · intro k; cases k <;> rfl
    simpa [Nat.one_add] using step.trans (ih (mask save u :: b))

-- The third pass restores the width stack while appending to the reversed output.
lemma emit_run (ok : Bool) (x r b y : Bits) (i : ℕ) :
    Run (cfg (.emit ok) x r (ones i) [] b y)
      (cfg (.nextRow ok) x r (ones (i + b.length)) [] [] (b.reverse ++ y))
      (b.length + 1) := by
  induction b generalizing i y with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
    apply tick
    · rfl
    · rfl
    · intro k; cases k <;> rfl
  | cons u b ih =>
    have step : Run (cfg (.emit ok) x r (ones i) [] (u :: b) y)
        (cfg (.emit ok) x r (ones (i+1)) [] b (u :: y)) 1 := by
      apply tick
      · rfl
      · rfl
      · intro k; cases k <;> rfl
    have h := step.trans (ih (y := u :: y) (i := i+1))
    rw [show i+1+b.length = i+(b.length+1) by omega] at h
    simpa [Nat.one_add] using h

lemma row_run (ok : Bool) (n k : ℕ) (x y : Bits) :
    Run (cfg (.nextRow ok) x (ones (k+1)) (ones n) [] [] y)
      (cfg (.nextRow (ok && pass (wt (cells n x)))) (x.drop n) (ones k) (ones n)
        [] [] ((clean (cells n x)).reverse ++ y)) (3*n + 4) := by
  have h₀ : Run (cfg (.nextRow ok) x (ones (k+1)) (ones n) [] [] y)
      (cfg (.scan ok (cap 0)) x (ones k) (ones n) [] [] y) 1 := by
    apply tick
    · rfl
    · rfl
    · intro j; cases j <;> rfl
  let a := cells n x
  let valid := ok && pass (wt a)
  have h₁ := scan_run ok x (ones k) [] y n 0
  simp only [Nat.zero_add, List.append_nil] at h₁
  have h₂ := turn_run valid (keep (wt a)) (x.drop n) (ones k) a.reverse [] y
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h₂
  have h₃ := emit_run valid (x.drop n) (ones k) (clean a) y 0
  have ha : a.length = n := cells_length n x
  have hb : (clean a).length = n := by simp [clean, ha]
  rw [hb, Nat.zero_add] at h₃
  exact (((h₀.trans h₁).trans h₂).trans h₃).time (by omega)

lemma block_run (n k : ℕ) (ok : Bool) (x y : Bits) :
    Run (cfg (.nextRow ok) x (ones k) (ones n) [] [] y)
      (cfg (.nextRow (ok && (block n k x).1)) (x.drop (k*n)) [] (ones n)
        [] [] ((block n k x).2.reverse ++ y)) (k * (3*n + 4)) := by
  induction k generalizing ok x y with
  | zero =>
    simp only [block, Bool.and_true, Nat.zero_mul, List.drop_zero, List.reverse_nil,
      List.nil_append]
    rfl
  | succ k ih =>
    have h := (row_run ok n k x y).trans
      (ih (ok && pass (wt (cells n x))) (x.drop n) ((clean (cells n x)).reverse ++ y))
    have e : (k+1)*n = n + k*n := by ring
    have et : (k+1)*(3*n+4) = (3*n+4) + k*(3*n+4) := by ring
    simpa only [block, Bool.and_assoc, List.drop_drop, List.reverse_append,
      List.append_assoc, e, et] using h

lemma width_run (ok : Bool) (x y : Bits) (n : ℕ) :
    Run (cfg (.clearWidth ok) x [] (ones n) [] [] y)
      (cfg (.drain ok) x [] [] [] [] y) (n+1) := by
  induction n with
  | zero =>
    apply tick
    · rfl
    · rfl
    · intro k; cases k <;> rfl
  | succ n ih =>
    have step : Run (cfg (.clearWidth ok) x [] (ones (n+1)) [] [] y)
        (cfg (.clearWidth ok) x [] (ones n) [] [] y) 1 := by
      apply tick
      · rfl
      · rfl
      · intro k; cases k <;> rfl
    exact (step.trans ih).time (by omega)

lemma drain_run (ok : Bool) (x y : Bits) :
    Run (cfg (.drain ok) x [] [] [] [] y)
      (cfg (.finish ok) [] [] [] [] [] y) (x.length+1) := by
  induction x with
  | nil =>
    apply tick
    · rfl
    · rfl
    · intro k; cases k <;> rfl
  | cons u x ih =>
    have step : Run (cfg (.drain ok) (u :: x) [] [] [] [] y)
        (cfg (.drain ok) x [] [] [] [] y) 1 := by
      apply tick
      · rfl
      · rfl
      · intro k; cases k <;> rfl
    exact (step.trans ih).time (by simp [Nat.one_add])

lemma finish_run (ok : Bool) (x y : Bits) :
    Run (cfg (.finish ok) x [] [] [] [] y)
      (stopped ((if ok then y.reverse else []) ++ x)) (y.length+1) := by
  induction y generalizing x with
  | nil =>
    simp only [List.reverse_nil, ite_self, List.nil_append, List.length_nil]
    apply tick
    · rfl
    · rfl
    · intro k; cases k <;> rfl
  | cons u y ih =>
    have step : Run (cfg (.finish ok) x [] [] [] [] (u :: y))
        (cfg (.finish ok) (if ok then u :: x else x) [] [] [] [] y) 1 := by
      cases ok <;> apply tick
      all_goals first | rfl | intro k; cases k <;> rfl
    have h := step.trans (ih (if ok then u :: x else x))
    cases ok <;> simpa [Nat.one_add] using h

lemma close_run (ok : Bool) (n : ℕ) (x y : Bits) :
    Run (cfg (.nextRow ok) x [] (ones n) [] [] y)
      (stopped (if ok then y.reverse else []))
      (1 + (n+1) + (x.length+1) + (y.length+1)) := by
  have step : Run (cfg (.nextRow ok) x [] (ones n) [] [] y)
      (cfg (.clearWidth ok) x [] (ones n) [] [] y) 1 := by
    apply tick
    · rfl
    · rfl
    · intro k; cases k <;> rfl
  have h := finish_run ok [] y
  rw [List.append_nil] at h
  exact ((step.trans (width_run ok x y n)).trans (drain_run ok x y)).trans h

def cost (n : ℕ) (x : Bits) :=
  (n+1) + n*(3*n+4) +
    (1 + (n+1) + ((x.drop (n*n)).length+1) + (n*n+(n+1)+1))

lemma total_run (z : Bits) :
    Run (cfg .start z [] [] [] [] []) (stopped (transform z))
      (cost (parse z).1 (parse z).2) := by
  let n := (parse z).1
  let x := (parse z).2
  let y := (block n n x).2.reverse ++ (false :: ones n)
  have hs := start_run z 0
  simp only [Nat.zero_add] at hs
  have hb := block_run n n true x (false :: ones n)
  rw [Bool.true_and] at hb
  have hc := close_run (block n n x).1 n (x.drop (n*n)) y
  have hy : y.reverse = header n ++ (block n n x).2 := by
    simp [y, header, ones]
  have hl : y.length = n*n + (n+1) := by
    simp [y, ones, block_length]
  rw [hy, hl] at hc
  exact (hs.trans hb).trans hc

open Polynomial

def budget : Polynomial ℕ := C 4 * X * X + C 8 * X + C 6

lemma cost_bound (z : Bits) :
    cost (parse z).1 (parse z).2 ≤ budget.eval z.length := by
  obtain ⟨hn, hx⟩ := parse_bound z
  have hsq := Nat.mul_le_mul hn hn
  simp only [cost, List.length_drop, budget, eval_add, eval_mul, eval_C, eval_X]
  have hd := Nat.sub_le (parse z).2.length ((parse z).1 * (parse z).1)
  nlinarith

def witness : TM2ComputableInPolyTime
    (id : Bits → Bits) (id : Bits → Bits) transform where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := budget
  outputsFun z := by
    change TM2OutputsInTime machine (z.map id) (some ((transform z).map id))
      (budget.eval z.length)
    simp only [List.map_id]
    refine { steps := cost (parse z).1 (parse z).2
             evals_in_steps := ?_
             steps_le_m := cost_bound z }
    change Run (initList machine z) (haltList machine (transform z))
      (cost (parse z).1 (parse z).2)
    rw [initial_eq, final_eq]
    exact total_run z

end PlanarRowTM
end

theorem OMA.solution : OMA.R_e_planar_3ec_R1.H1 := by
  refine ⟨PlanarRowTM.transform, ⟨PlanarRowTM.witness, ?_⟩, ?_⟩
  · intro k
    exact inferInstanceAs (Finite Bool)
  · intro n A
    exact PlanarRowTM.on_matrix A
