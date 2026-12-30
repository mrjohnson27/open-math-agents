import OMAReductions.R_opg_p_vs_pspace_R1_H2_R7

-- Credit: @longvvy

/-!
# A polynomial-time referee for Savitch's midpoint game

Binary arithmetic, the polynomial clock, stack-machine linking and the
stream lemmas are adapted from @longvvy's earlier verifier constructions.
Each round reads a proposed midpoint and one direction. The two endpoint
registers suffice to remember the surviving claim. A single call of the
given transition machine checks the final one-step claim.
-/

open OMA.S_opg_p_vs_pspace Computability Turing StateTransition Function Finset

namespace MidpointGame
def toNat : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * toNat bs + (if b then 1 else 0)

lemma toNat_append (l₁ l₂ : List Bool) :
    toNat (l₁ ++ l₂) = toNat l₁ + 2 ^ l₁.length * toNat l₂ := by
  induction l₁ with
  | nil => simp [toNat]
  | cons b bs ih =>
    simp only [List.cons_append, toNat, ih, List.length_cons, pow_succ]
    ring

lemma toNat_encodePosNum (p : PosNum) : toNat (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [encodePosNum, toNat, ih, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [PosNum.cast_bit0, two_mul]
  | bit1 p ih =>
    simp only [encodePosNum, toNat, ih, ↓reduceIte]
    rw [PosNum.cast_bit1, two_mul]

lemma toNat_encodeNum (m : Num) : toNat (encodeNum m) = (m : ℕ) := by
  cases m with
  | zero => rfl
  | pos p => exact toNat_encodePosNum p

lemma toNat_encodeNat (n : ℕ) : toNat (encodeNat n) = n := by
  unfold encodeNat
  rw [toNat_encodeNum]
  simp

lemma encodeNat_zero : encodeNat 0 = [] := rfl

lemma encodeNat_two_mul_add_one (m : ℕ) :
    encodeNat (2 * m + 1) = true :: encodeNat m := by
  have hm : ((2 * m + 1 : ℕ) : Num) = Num.pos (match (m : Num) with
      | Num.zero => PosNum.one
      | Num.pos p => PosNum.bit1 p) := by
    cases h : (m : Num) with
    | zero =>
      have hm0 : m = 0 := by simpa [h] using (Num.to_of_nat m).symm
      subst hm0; rfl
    | pos p =>
      have hmp : m = (p : ℕ) := by simpa [h] using (Num.to_of_nat m).symm
      rw [hmp]
      have hcast : ((2 * (p : ℕ) + 1 : ℕ) : Num) = ((PosNum.bit1 p : ℕ) : Num) := by
        rw [PosNum.cast_bit1, two_mul]
      rw [hcast]
      change ((Num.pos (PosNum.bit1 p) : ℕ) : Num) = Num.pos (PosNum.bit1 p)
      exact Num.of_to_nat _
  unfold encodeNat
  rw [hm]
  cases h : (m : Num) with
  | zero => rfl
  | pos p => rfl

lemma encodeNat_two_mul {m : ℕ} (hm : 0 < m) :
    encodeNat (2 * m) = false :: encodeNat m := by
  cases h : (m : Num) with
  | zero =>
    have hm0 : m = 0 := by simpa [h] using (Num.to_of_nat m).symm
    omega
  | pos p =>
    have hmp : m = (p : ℕ) := by simpa [h] using (Num.to_of_nat m).symm
    have hcast : ((2 * m : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
      rw [hmp]
      have h1 : 2 * (p : ℕ) = (PosNum.bit0 p : ℕ) := by rw [PosNum.cast_bit0, two_mul]
      rw [h1]
      change ((Num.pos (PosNum.bit0 p) : ℕ) : Num) = Num.pos (PosNum.bit0 p)
      exact Num.of_to_nat _
    unfold encodeNat
    rw [hcast, h]
    rfl

def stripFalse : List Bool → List Bool
  | false :: bs => stripFalse bs
  | bs => bs

lemma toNat_stripFalse_reverse (l : List Bool) :
    toNat (stripFalse l).reverse = toNat l.reverse := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [stripFalse, ih, List.reverse_cons, toNat_append, toNat]
      simp
    | true => rfl

lemma stripFalse_head_or_nil (l : List Bool) :
    stripFalse l = [] ∨ (stripFalse l).head? = some true := by
  induction l with
  | nil => left; rfl
  | cons b bs ih =>
    cases b with
    | false => exact ih
    | true => right; rfl

lemma encodeNat_toNat_of_last_true :
    ∀ bs : List Bool, (bs = [] ∨ bs.getLast? = some true) → encodeNat (toNat bs) = bs := by
  intro bs
  induction bs with
  | nil => intro _; rfl
  | cons b rest ih =>
    intro h
    cases rest with
    | nil =>
      rcases h with h | h
      · cases h
      · simp at h
        subst h
        exact encodeNat_two_mul_add_one 0
    | cons b2 rest2 =>
      have hrest : (b2 :: rest2) = [] ∨ (b2 :: rest2).getLast? = some true := by
        rcases h with h | h
        · cases h
        · right; simpa using h
      have ih' := ih hrest
      have hpos : 0 < toNat (b2 :: rest2) := by
        by_contra h0
        have hz : toNat (b2 :: rest2) = 0 := by omega
        rw [hz, encodeNat_zero] at ih'
        cases ih'
      cases b with
      | false =>
        have hval : toNat (false :: b2 :: rest2) = 2 * toNat (b2 :: rest2) := by
          change 2 * toNat (b2 :: rest2) + (if false then 1 else 0) = _
          simp
        rw [hval, encodeNat_two_mul hpos, ih']
      | true =>
        have hval : toNat (true :: b2 :: rest2) = 2 * toNat (b2 :: rest2) + 1 := rfl
        rw [hval, encodeNat_two_mul_add_one, ih']

lemma stripFalse_reverse_eq_encodeNat (l : List Bool) :
    (stripFalse l).reverse = encodeNat (toNat l.reverse) := by
  rw [← toNat_stripFalse_reverse l]
  have h := stripFalse_head_or_nil l
  have hlast : (stripFalse l).reverse = [] ∨ (stripFalse l).reverse.getLast? = some true := by
    rcases h with h | h
    · left; simp [h]
    · right; rw [List.getLast?_reverse]; exact h
  exact (encodeNat_toNat_of_last_true (stripFalse l).reverse hlast).symm

lemma eq_replicate_false_append_stripFalse (c : List Bool) :
    ∃ m : ℕ, c = List.replicate m false ++ stripFalse c := by
  induction c with
  | nil => exact ⟨0, rfl⟩
  | cons b bs ih =>
    cases b with
    | false =>
      rcases ih with ⟨m, hm⟩
      exact ⟨m + 1, by change false :: bs = false :: (List.replicate m false ++ stripFalse bs); rw [← hm]⟩
    | true =>
      exact ⟨0, rfl⟩

/-! ### Pure trial subtraction, binary addition, and `sqrtRem` arithmetic -/

lemma toNat_lt_two_pow (l : List Bool) : toNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [toNat]
  | cons b bs ih =>
    simp only [toNat, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

lemma sub_bit_eq (rb tb br : Bool) :
    (if (xor rb (xor tb br)) then 1 else 0) + (if tb then 1 else 0) + (if br then 1 else 0) =
      (if rb then 1 else 0) + 2 * (if ((!rb && (tb || br)) || (tb && br)) then 1 else 0) := by
  cases rb <;> cases tb <;> cases br <;> decide

lemma add_bit_eq (xb bb cr : Bool) :
    (if (xor xb (xor bb cr)) then 1 else 0) + 2 * (if ((xb && bb) || (xb && cr) || (bb && cr)) then 1 else 0) =
      (if xb then 1 else 0) + (if bb then 1 else 0) + (if cr then 1 else 0) := by
  cases xb <;> cases bb <;> cases cr <;> decide

lemma sqrt_step_true {s rem b1 b0 : ℕ}
    (hb1 : b1 ≤ 1) (hb0 : b0 ≤ 1)
    (hrem_lt : rem ≤ 2 * s)
    (hle : 4 * s + 1 ≤ 4 * rem + 2 * b1 + b0) :
    (2 * s + 1) * (2 * s + 1) + (4 * rem + 2 * b1 + b0 - (4 * s + 1)) =
      4 * (s * s + rem) + 2 * b1 + b0 ∧
    4 * rem + 2 * b1 + b0 - (4 * s + 1) ≤ 2 * (2 * s + 1) := by
  constructor
  · have h1 : (2 * s + 1) * (2 * s + 1) = 4 * (s * s) + (4 * s + 1) := by ring
    omega
  · omega

lemma sqrt_step_false {s rem b1 b0 : ℕ}
    (hlt : 4 * rem + 2 * b1 + b0 < 4 * s + 1) :
    (2 * s) * (2 * s) + (4 * rem + 2 * b1 + b0) =
      4 * (s * s + rem) + 2 * b1 + b0 ∧
    4 * rem + 2 * b1 + b0 ≤ 2 * (2 * s) := by
  constructor
  · ring
  · omega

lemma sqrt_unique {z s rem : ℕ} (heq : s * s + rem = z) (hle : rem ≤ 2 * s) :
    s = Nat.sqrt z ∧ rem = z - Nat.sqrt z * Nat.sqrt z := by
  have hs : s = Nat.sqrt z := by
    apply le_antisymm
    · exact Nat.le_sqrt.2 (by nlinarith)
    · exact Nat.lt_succ_iff.1 (Nat.sqrt_lt.2 (by nlinarith))
  exact ⟨hs, by subst hs; omega⟩

lemma unpair_eq_branch (z : ℕ) :
    let s := Nat.sqrt z
    let rem := z - s * s
    Nat.unpair z = if rem < s then (rem, s) else (s, rem - s) := by
  simp only [Nat.unpair]

lemma pair_eq_mulAdd (x r : ℕ) :
    Nat.pair x r = if x < r then r * r + x else x * (x + 1) + r := by
  unfold Nat.pair
  split_ifs with h
  · rfl
  · ring



local instance instFinTM2KDec (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance instFinTM2KFin (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance instFinTM2ΛFin (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance instFinTM2σFin (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance instFinTM2Γk₀Fin (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

section StackBound

/-- Maximum number of `push` operations executed in one evaluation of a `TM2.Stmt`. -/
def pushCount {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .goto _ => 0
  | .halt => 0

def totalStkLen (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) : ℕ :=
  ∑ k : tm.K, (S k).length

lemma totalStkLen_update_cons (tm : FinTM2) (S : ∀ k, List (tm.Γ k))
    (k : tm.K) (x : tm.Γ k) :
    totalStkLen tm (update S k (x :: S k)) = totalStkLen tm S + 1 := by
  unfold totalStkLen
  have hfn : (fun j => (update S k (x :: S k) j).length) =
      update (fun j => (S j).length) k ((S k).length + 1) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hfn, Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  omega

lemma totalStkLen_update_tail (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (k : tm.K) :
    totalStkLen tm (update S k (S k).tail) ≤ totalStkLen tm S := by
  unfold totalStkLen
  have hfn : (fun j => (update S k (S k).tail j).length) =
      update (fun j => (S j).length) k (S k).tail.length := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hfn, Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  have htail : (S k).tail.length ≤ (S k).length := by
    cases S k <;> simp
  omega

lemma totalStkLen_stepAux (tm : FinTM2) (q : TM2.Stmt tm.Γ tm.Λ tm.σ)
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    totalStkLen tm (TM2.stepAux q v S).stk ≤ totalStkLen tm S + pushCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h1 := ih v (update S k (f v :: S k))
    rw [totalStkLen_update_cons] at h1
    omega
  | peek k f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h1 := ih (f v (S k).head?) (update S k (S k).tail)
    have h2 := totalStkLen_update_tail tm S k
    omega
  | load f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    simp only [TM2.stepAux, pushCount]
    cases f v
    · simp only [Bool.cond_false]
      have h := ih2 v S
      omega
    · simp only [Bool.cond_true]
      have h := ih1 v S
      omega
  | goto f =>
    simp [TM2.stepAux, pushCount]
  | halt =>
    simp [TM2.stepAux, pushCount]

/-- Uniform per-step stack growth bound of a `FinTM2`. -/
def maxPush (tm : FinTM2) : ℕ :=
  Finset.univ.sup (fun l : tm.Λ => pushCount (tm.m l))

lemma totalStkLen_iter (tm : FinTM2) (t : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[t] (some c) = some c') :
    totalStkLen tm c'.stk ≤ totalStkLen tm c.stk + maxPush tm * t := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind tm.step)^[k] none = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h
      cases h
    | some lbl =>
      have hstep : flip bind tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (tm.m lbl) v S) := rfl
      rw [hstep] at h
      have hrec := ih (TM2.stepAux (tm.m lbl) v S) h
      have h1 := totalStkLen_stepAux tm (tm.m lbl) v S
      have h2 : pushCount (tm.m lbl) ≤ maxPush tm :=
        Finset.le_sup (f := fun l : tm.Λ => pushCount (tm.m l)) (Finset.mem_univ lbl)
      have hmul : maxPush tm * (t + 1) = maxPush tm + maxPush tm * t := by ring
      dsimp only
      omega

lemma totalStkLen_initList (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    totalStkLen tm (initList tm s).stk = s.length := by
  unfold totalStkLen initList
  rw [Finset.sum_eq_single tm.k₀]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ tm.k₀) h

lemma totalStkLen_haltList (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    totalStkLen tm (haltList tm s).stk = s.length := by
  unfold totalStkLen haltList
  rw [Finset.sum_eq_single tm.k₁]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ tm.k₁) h

lemma output_len_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (l' : List (tm.Γ tm.k₁))
    (m : ℕ) (h : TM2OutputsInTime tm l (some l') m) :
    l'.length ≤ l.length + maxPush tm * m := by
  have hiter := totalStkLen_iter tm h.steps (initList tm l) (haltList tm l') h.evals_in_steps
  rw [totalStkLen_initList, totalStkLen_haltList] at hiter
  have hle : maxPush tm * h.steps ≤ maxPush tm * m := Nat.mul_le_mul_left _ h.steps_le_m
  omega

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

end StackBound

section SeqMachine

variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
variable {A : α → β} {B : β → γ}

/-- Stack index type for the sequential composition of `M₁` and `M₂`:
`none` is a `Bool` scratch stack; `some (inl k)` are `M₁`'s stacks; `some (inr k)` are `M₂`'s stacks. -/
abbrev SeqK (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  Option (M₁.tm.K ⊕ M₂.tm.K)

abbrev seqΓ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :
    SeqK M₁ M₂ → Type
  | none => βΓ
  | some (Sum.inl k) => M₁.tm.Γ k
  | some (Sum.inr k) => M₂.tm.Γ k

/-- Label type: `inl l` runs `M₁`, `inr (inl l)` runs `M₂`, `inr (inr 0/1)` are the two transfer loops. -/
abbrev SeqΛ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  M₁.tm.Λ ⊕ M₂.tm.Λ ⊕ Fin 2

/-- State type: `(M₁.σ, M₂.σ, transfer buffer)`. -/
abbrev Seqσ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  M₁.tm.σ × M₂.tm.σ × Option βΓ

/-- Lift a statement of `M₁` into the composed machine, redirecting `halt` to `transfer1`. -/
def liftStmt₁ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ → TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (liftStmt₁ M₁ M₂ q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (liftStmt₁ M₁ M₂ q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (liftStmt₁ M₁ M₂ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmt₁ M₁ M₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt₁ M₁ M₂ q₁) (liftStmt₁ M₁ M₂ q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr 0))

/-- Lift a statement of `M₂` into the composed machine, keeping `halt` as `halt`. -/
def liftStmt₂ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ → TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (liftStmt₂ M₁ M₂ q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt₂ M₁ M₂ q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt₂ M₁ M₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (liftStmt₂ M₁ M₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (liftStmt₂ M₁ M₂ q₁) (liftStmt₂ M₁ M₂ q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt

/-- Transfer loop 1: pop from `M₁`'s output stack, decode via `M₁.outputAlphabet`, push to scratch `none`. -/
def transfer1Stmt [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) :=
  .pop (some (Sum.inl M₁.tm.k₁)) (fun s o => (s.1, s.2.1, o.map M₁.outputAlphabet))
    (.branch (fun s => s.2.2.isSome)
      (.push none (fun s => s.2.2.getD default)
        (.load (fun s => (s.1, s.2.1, none))
          (.goto (fun _ => Sum.inr (Sum.inr 0)))))
      (.goto (fun _ => Sum.inr (Sum.inr 1))))

/-- Transfer loop 2: pop from scratch `none`, encode via `M₂.inputAlphabet.symm`, push to `M₂`'s input stack. -/
def transfer2Stmt [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) :=
  .pop none (fun s o => (s.1, s.2.1, o))
    (.branch (fun s => s.2.2.isSome)
      (.push (some (Sum.inr M₂.tm.k₀)) (fun s => M₂.inputAlphabet.symm (s.2.2.getD default))
        (.load (fun s => (s.1, s.2.1, none))
          (.goto (fun _ => Sum.inr (Sum.inr 1)))))
      (.goto (fun _ => Sum.inr (Sum.inl M₂.tm.main))))

/-- The sequentially composed `FinTM2`. -/
def seqTM [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) : FinTM2 where
  K := SeqK M₁ M₂
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := some (Sum.inl M₁.tm.k₀)
  k₁ := some (Sum.inr M₂.tm.k₁)
  Γ := seqΓ M₁ M₂
  Λ := SeqΛ M₁ M₂
  main := Sum.inl M₁.tm.main
  ΛFin := inferInstance
  σ := Seqσ M₁ M₂
  initialState := (M₁.tm.initialState, M₂.tm.initialState, none)
  σFin := inferInstance
  Γk₀Fin := M₁.tm.Γk₀Fin
  m := fun l =>
    match l with
    | Sum.inl l₁ => liftStmt₁ M₁ M₂ (M₁.tm.m l₁)
    | Sum.inr (Sum.inl l₂) => liftStmt₂ M₁ M₂ (M₂.tm.m l₂)
    | Sum.inr (Sum.inr 0) => transfer1Stmt M₁ M₂
    | Sum.inr (Sum.inr 1) => transfer2Stmt M₁ M₂

/-- Assemble a stack function for `seqTM` from a scratch stack, `M₁` stacks, and `M₂` stacks. -/
def mkStk (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B)
    (sc : List βΓ) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k)) :
    ∀ k : SeqK M₁ M₂, List (seqΓ M₁ M₂ k)
  | none => sc
  | some (Sum.inl k) => S₁ k
  | some (Sum.inr k) => S₂ k

lemma mkStk_update₁ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (sc : List βΓ) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (k : M₁.tm.K) (val : List (seqΓ M₁ M₂ (some (Sum.inl k)))) :
    @update (SeqK M₁ M₂) (fun j => List (seqΓ M₁ M₂ j)) d
        (mkStk M₁ M₂ sc S₁ S₂) (some (Sum.inl k)) val =
      mkStk M₁ M₂ sc (update S₁ k val) S₂ := by
  funext j
  rcases j with _ | (j₁ | j₂)
  · simp [Function.update, mkStk]
  · by_cases h : j₁ = k
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]
  · simp [Function.update, mkStk]

lemma mkStk_update₂ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (sc : List βΓ) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (k : M₂.tm.K) (val : List (seqΓ M₁ M₂ (some (Sum.inr k)))) :
    @update (SeqK M₁ M₂) (fun j => List (seqΓ M₁ M₂ j)) d
        (mkStk M₁ M₂ sc S₁ S₂) (some (Sum.inr k)) val =
      mkStk M₁ M₂ sc S₁ (update S₂ k val) := by
  funext j
  rcases j with _ | (j₁ | j₂)
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]
  · by_cases h : j₂ = k
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]

lemma mkStk_update_sc (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (sc : List βΓ) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (val : List (seqΓ M₁ M₂ none)) :
    @update (SeqK M₁ M₂) (fun j => List (seqΓ M₁ M₂ j)) d
        (mkStk M₁ M₂ sc S₁ S₂) none val =
      mkStk M₁ M₂ val S₁ S₂ := by
  funext j
  rcases j with _ | (j₁ | j₂) <;> simp [Function.update, mkStk]

/-- Lift a configuration of `M₁` into Phase 1 of `seqTM` (with `none` redirected to `transfer1`). -/
def liftCfg₁ [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (c : M₁.tm.Cfg) : (seqTM M₁ M₂).Cfg where
  l := match c.l with
       | some l₁ => some (Sum.inl l₁)
       | none => some (Sum.inr (Sum.inr 0))
  var := (c.var, M₂.tm.initialState, none)
  stk := mkStk M₁ M₂ [] c.stk (fun _ => [])

/-- Lift a configuration of `M₂` into Phase 3 of `seqTM`. -/
def liftCfg₂ [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (c : M₂.tm.Cfg) : (seqTM M₁ M₂).Cfg where
  l := c.l.map (fun l₂ => Sum.inr (Sum.inl l₂))
  var := (M₁.tm.initialState, c.var, none)
  stk := mkStk M₁ M₂ [] (fun _ => []) c.stk

lemma stepAux_liftStmt₁ [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (q : TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ) (v : M₁.tm.σ) (S : ∀ k, List (M₁.tm.Γ k)) :
    @TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) d
        (liftStmt₁ M₁ M₂ q) (v, M₂.tm.initialState, none) (mkStk M₁ M₂ [] S (fun _ => [])) =
      liftCfg₁ M₁ M₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux, mkStk]
    rw [mkStk_update₁ (d := d)]
    exact ih v (update S k (f v :: S k))
  | peek k f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux, mkStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux, mkStk]
    rw [mkStk_update₁ (d := d)]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    dsimp only [liftStmt₁, TM2.stepAux]
    cases f v
    · exact ih2 v S
    · exact ih1 v S
  | goto f =>
    rfl
  | halt =>
    rfl

lemma phase1_iter [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (t : ℕ) (c c' : M₁.tm.Cfg)
    (h : (flip bind M₁.tm.step)^[t] (some c) = some c') :
    (flip bind (seqTM M₁ M₂).step)^[t] (some (liftCfg₁ M₁ M₂ c)) = some (liftCfg₁ M₁ M₂ c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    exact congrArg (liftCfg₁ M₁ M₂) h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind M₁.tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind M₁.tm.step)^[k] none = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h
      cases h
    | some lbl =>
      have h1 : flip bind M₁.tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (M₁.tm.m lbl) v S) := rfl
      have h2 : flip bind (seqTM M₁ M₂).step (some (liftCfg₁ M₁ M₂ ⟨some lbl, v, S⟩)) =
          some (liftCfg₁ M₁ M₂ (TM2.stepAux (M₁.tm.m lbl) v S)) :=
        congrArg some (stepAux_liftStmt₁ M₁ M₂ (d := (seqTM M₁ M₂).kDecidableEq)
          (M₁.tm.m lbl) v S)
      rw [h1] at h
      rw [h2]
      exact ih (TM2.stepAux (M₁.tm.m lbl) v S) h

lemma stepAux_liftStmt₂ [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (q : TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ) (v : M₂.tm.σ) (S : ∀ k, List (M₂.tm.Γ k)) :
    @TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) d
        (liftStmt₂ M₁ M₂ q) (M₁.tm.initialState, v, none) (mkStk M₁ M₂ [] (fun _ => []) S) =
      liftCfg₂ M₁ M₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux, mkStk]
    rw [mkStk_update₂ (d := d)]
    exact ih v (update S k (f v :: S k))
  | peek k f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux, mkStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux, mkStk]
    rw [mkStk_update₂ (d := d)]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    dsimp only [liftStmt₂, TM2.stepAux]
    cases f v
    · exact ih2 v S
    · exact ih1 v S
  | goto f =>
    rfl
  | halt =>
    rfl

lemma phase3_iter [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (t : ℕ) (c c' : M₂.tm.Cfg)
    (h : (flip bind M₂.tm.step)^[t] (some c) = some c') :
    (flip bind (seqTM M₁ M₂).step)^[t] (some (liftCfg₂ M₁ M₂ c)) = some (liftCfg₂ M₁ M₂ c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    exact congrArg (liftCfg₂ M₁ M₂) h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind M₂.tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind M₂.tm.step)^[k] none = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h
      cases h
    | some lbl =>
      have h1 : flip bind M₂.tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (M₂.tm.m lbl) v S) := rfl
      have h2 : flip bind (seqTM M₁ M₂).step (some (liftCfg₂ M₁ M₂ ⟨some lbl, v, S⟩)) =
          some (liftCfg₂ M₁ M₂ (TM2.stepAux (M₂.tm.m lbl) v S)) :=
        congrArg some (stepAux_liftStmt₂ M₁ M₂ (d := (seqTM M₁ M₂).kDecidableEq)
          (M₂.tm.m lbl) v S)
      rw [h1] at h
      rw [h2]
      exact ih (TM2.stepAux (M₂.tm.m lbl) v S) h

/-- Single-stack helper for `M₁`'s output stack. -/
def singleStk₁ (M₁ : TM2ComputableInPolyTime ea eb A) (L : List (M₁.tm.Γ M₁.tm.k₁)) :
    ∀ k, List (M₁.tm.Γ k) :=
  fun k =>
    @dite (List (M₁.tm.Γ k)) (k = M₁.tm.k₁) (M₁.tm.kDecidableEq k M₁.tm.k₁)
      (fun h => by rw [h]; exact L) (fun _ => [])

/-- Single-stack helper for `M₂`'s input stack. -/
def singleStk₂ (M₂ : TM2ComputableInPolyTime eb ec B) (L : List (M₂.tm.Γ M₂.tm.k₀)) :
    ∀ k, List (M₂.tm.Γ k) :=
  fun k =>
    @dite (List (M₂.tm.Γ k)) (k = M₂.tm.k₀) (M₂.tm.kDecidableEq k M₂.tm.k₀)
      (fun h => by rw [h]; exact L) (fun _ => [])

lemma singleStk₁_update (M₁ : TM2ComputableInPolyTime ea eb A)
    (L L' : List (M₁.tm.Γ M₁.tm.k₁)) :
    update (singleStk₁ M₁ L) M₁.tm.k₁ L' = singleStk₁ M₁ L' := by
  funext k
  by_cases h : k = M₁.tm.k₁
  · subst h; simp [Function.update, singleStk₁]
  · simp [Function.update, singleStk₁, h]

lemma singleStk₂_update (M₂ : TM2ComputableInPolyTime eb ec B)
    (L L' : List (M₂.tm.Γ M₂.tm.k₀)) :
    update (singleStk₂ M₂ L) M₂.tm.k₀ L' = singleStk₂ M₂ L' := by
  funext k
  by_cases h : k = M₂.tm.k₀
  · subst h; simp [Function.update, singleStk₂]
  · simp [Function.update, singleStk₂, h]

lemma singleStk₁_nil (M₁ : TM2ComputableInPolyTime ea eb A) :
    singleStk₁ M₁ [] = fun _ => [] := by
  funext k
  unfold singleStk₁
  split_ifs with h
  · subst h; rfl
  · rfl

lemma singleStk₂_nil (M₂ : TM2ComputableInPolyTime eb ec B) :
    singleStk₂ M₂ [] = fun _ => [] := by
  funext k
  unfold singleStk₂
  split_ifs with h
  · subst h; rfl
  · rfl

lemma singleStk₁_self (M₁ : TM2ComputableInPolyTime ea eb A)
    (L : List (M₁.tm.Γ M₁.tm.k₁)) : singleStk₁ M₁ L M₁.tm.k₁ = L := by
  simp [singleStk₁]

lemma singleStk₂_self (M₂ : TM2ComputableInPolyTime eb ec B)
    (L : List (M₂.tm.Γ M₂.tm.k₀)) : singleStk₂ M₂ L M₂.tm.k₀ = L := by
  simp [singleStk₂]

/-- Phase 2a (`transfer1`): pops `L` from `M₁`'s output stack and pushes `L.reverse` onto scratch `none`. -/
lemma transfer1_iter [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (L acc : List βΓ) :
    (flip bind (seqTM M₁ M₂).step)^[L.length + 1]
      (some ⟨some (Sum.inr (Sum.inr 0)),
        (M₁.tm.initialState, M₂.tm.initialState, none),
        mkStk M₁ M₂ acc (singleStk₁ M₁ (L.map M₁.outputAlphabet.symm)) (fun _ => [])⟩) =
    some ⟨some (Sum.inr (Sum.inr 1)),
      (M₁.tm.initialState, M₂.tm.initialState, none),
      mkStk M₁ M₂ (L.reverse ++ acc) (fun _ => []) (fun _ => [])⟩ := by
  induction L generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 0)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ acc (singleStk₁ M₁ []) (fun _ => [])⟩) =
        some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ acc (fun _ => []) (fun _ => [])⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer1Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ acc (singleStk₁ M₁ []) (fun _ => []))) = _
      dsimp only [transfer1Stmt, TM2.stepAux, mkStk]
      rw [singleStk₁_self]
      simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none,
        Bool.cond_false]
      rw [mkStk_update₁ (d := (seqTM M₁ M₂).kDecidableEq), singleStk₁_update, singleStk₁_nil]
      rfl
    simpa [List.reverse_nil, List.nil_append] using hstep
  | cons b L ih =>
    have hlen : (b :: L).length + 1 = (L.length + 1) + 1 := by simp
    rw [hlen, Function.iterate_succ_apply]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 0)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ acc (singleStk₁ M₁ ((b :: L).map M₁.outputAlphabet.symm)) (fun _ => [])⟩) =
        some ⟨some (Sum.inr (Sum.inr 0)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ (b :: acc) (singleStk₁ M₁ (L.map M₁.outputAlphabet.symm)) (fun _ => [])⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer1Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ acc (singleStk₁ M₁ ((b :: L).map M₁.outputAlphabet.symm))
          (fun _ => []))) = _
      dsimp only [transfer1Stmt, TM2.stepAux, mkStk]
      rw [singleStk₁_self]
      simp only [List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
        Option.isSome_some, Bool.cond_true, Option.getD_some]
      rw [Equiv.apply_symm_apply, mkStk_update₁ (d := (seqTM M₁ M₂).kDecidableEq),
        singleStk₁_update, mkStk_update_sc (d := (seqTM M₁ M₂).kDecidableEq)]
      rfl
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)

/-- Phase 2b (`transfer2`): pops `L` from scratch `none` and pushes `L.reverse` onto `M₂`'s input stack. -/
lemma transfer2_iter [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (L acc : List βΓ) :
    (flip bind (seqTM M₁ M₂).step)^[L.length + 1]
      (some ⟨some (Sum.inr (Sum.inr 1)),
        (M₁.tm.initialState, M₂.tm.initialState, none),
        mkStk M₁ M₂ L (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩) =
    some ⟨some (Sum.inr (Sum.inl M₂.tm.main)),
      (M₁.tm.initialState, M₂.tm.initialState, none),
      mkStk M₁ M₂ [] (fun _ => [])
        (singleStk₂ M₂ ((L.reverse ++ acc).map M₂.inputAlphabet.symm))⟩ := by
  induction L generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ [] (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩) =
        some ⟨some (Sum.inr (Sum.inl M₂.tm.main)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ [] (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer2Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ [] (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm)))) = _
      dsimp only [transfer2Stmt, TM2.stepAux, mkStk]
      simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
      rw [mkStk_update_sc (d := (seqTM M₁ M₂).kDecidableEq)]
      rfl
    simpa [List.reverse_nil, List.nil_append] using hstep
  | cons b L ih =>
    have hlen : (b :: L).length + 1 = (L.length + 1) + 1 := by simp
    rw [hlen, Function.iterate_succ_apply]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ (b :: L) (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩) =
        some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ L (fun _ => []) (singleStk₂ M₂ ((b :: acc).map M₂.inputAlphabet.symm))⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer2Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ (b :: L) (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm)))) = _
      dsimp only [transfer2Stmt, TM2.stepAux, mkStk]
      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      rw [mkStk_update_sc (d := (seqTM M₁ M₂).kDecidableEq)]
      dsimp only [mkStk]
      rw [singleStk₂_self, mkStk_update₂ (d := (seqTM M₁ M₂).kDecidableEq), singleStk₂_update]
      rfl
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)

lemma initList_seqTM [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (s : List ((seqTM M₁ M₂).Γ (seqTM M₁ M₂).k₀)) :
    initList (seqTM M₁ M₂) s = liftCfg₁ M₁ M₂ (initList M₁.tm s) := by
  unfold initList liftCfg₁
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  rcases k with _ | (k₁ | k₂)
  · simp [mkStk, seqTM]
  · by_cases hk : k₁ = M₁.tm.k₀
    · subst hk; simp [mkStk, seqTM]; rfl
    · simp [mkStk, seqTM, hk]
  · simp [mkStk, seqTM]

lemma haltList_seqTM [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (s : List ((seqTM M₁ M₂).Γ (seqTM M₁ M₂).k₁)) :
    liftCfg₂ M₁ M₂ (haltList M₂.tm s) = haltList (seqTM M₁ M₂) s := by
  unfold haltList liftCfg₂
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  rcases k with _ | (k₁ | k₂)
  · simp [mkStk, seqTM]
  · simp [mkStk, seqTM]
  · by_cases hk : k₂ = M₂.tm.k₁
    · subst hk; simp [mkStk, seqTM]; rfl
    · simp [mkStk, seqTM, hk]

/-- Full sequential composition of two polynomial-time `FinTM2` computations (intermediate alphabet `Bool`). -/
noncomputable def seqComp [Fintype βΓ] [Inhabited βΓ]
    (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2ComputableInPolyTime ea ec (B ∘ A) :=
  let C : ℕ := maxPush M₁.tm
  let Q : Polynomial ℕ := Polynomial.X + Polynomial.C C * M₁.time
  { tm := seqTM M₁ M₂
    inputAlphabet := M₁.inputAlphabet
    outputAlphabet := M₂.outputAlphabet
    time := M₁.time + Polynomial.C 2 * Q + Polynomial.C 2 + M₂.time.comp Q
    outputsFun := fun a =>
      let h₁ := M₁.outputsFun a
      let h₂ := M₂.outputsFun (A a)
      let out₁ : List βΓ := eb (A a)
      let e1 : EvalsTo (seqTM M₁ M₂).step
          (initList (seqTM M₁ M₂) (List.map M₁.inputAlphabet.symm (ea a)))
          (some ⟨some (Sum.inr (Sum.inr 0)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ [] (singleStk₁ M₁ (out₁.map M₁.outputAlphabet.symm)) (fun _ => [])⟩) :=
        ⟨h₁.steps, by
          rw [initList_seqTM M₁ M₂ (List.map M₁.inputAlphabet.symm (ea a))]
          exact phase1_iter M₁ M₂ h₁.steps
            (initList M₁.tm (List.map M₁.inputAlphabet.symm (ea a)))
            (haltList M₁.tm (List.map M₁.outputAlphabet.symm out₁)) h₁.evals_in_steps⟩
      let e2 : EvalsTo (seqTM M₁ M₂).step
          ⟨some (Sum.inr (Sum.inr 0)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ [] (singleStk₁ M₁ (out₁.map M₁.outputAlphabet.symm)) (fun _ => [])⟩
          (some ⟨some (Sum.inr (Sum.inr 1)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ out₁.reverse (fun _ => [])
              (singleStk₂ M₂ (([] : List βΓ).map M₂.inputAlphabet.symm))⟩) :=
        ⟨out₁.length + 1, by
          have hp := transfer1_iter M₁ M₂ out₁ []
          simpa [singleStk₂_nil] using hp⟩
      let e3 : EvalsTo (seqTM M₁ M₂).step
          ⟨some (Sum.inr (Sum.inr 1)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ out₁.reverse (fun _ => [])
              (singleStk₂ M₂ (([] : List βΓ).map M₂.inputAlphabet.symm))⟩
          (some (liftCfg₂ M₁ M₂ (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁)))) :=
        ⟨out₁.length + 1, by
          have hp := transfer2_iter M₁ M₂ out₁.reverse []
          rw [List.length_reverse] at hp
          have hgoal :
              (⟨some (Sum.inr (Sum.inl M₂.tm.main)),
                (M₁.tm.initialState, M₂.tm.initialState, none),
                mkStk M₁ M₂ [] (fun _ => [])
                  (singleStk₂ M₂ ((out₁.reverse.reverse ++ []).map M₂.inputAlphabet.symm))⟩ :
                (seqTM M₁ M₂).Cfg) =
              liftCfg₂ M₁ M₂ (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁)) := by
            simp only [List.reverse_reverse, List.append_nil]
            rfl
          exact hp.trans (congrArg some hgoal)⟩
      let e4 : EvalsTo (seqTM M₁ M₂).step
          (liftCfg₂ M₁ M₂ (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁)))
          (some (haltList (seqTM M₁ M₂) (List.map M₂.outputAlphabet.symm (ec (B (A a)))))) :=
        ⟨h₂.steps, by
          have hp := phase3_iter M₁ M₂ h₂.steps
            (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁))
            (haltList M₂.tm (List.map M₂.outputAlphabet.symm (ec (B (A a))))) h₂.evals_in_steps
          exact hp.trans
            (congrArg some (haltList_seqTM M₁ M₂ (List.map M₂.outputAlphabet.symm (ec (B (A a))))))⟩
      let e12 := EvalsTo.trans (seqTM M₁ M₂).step _ _ _ e1 e2
      let e123 := EvalsTo.trans (seqTM M₁ M₂).step _ _ _ e12 e3
      let eAll := EvalsTo.trans (seqTM M₁ M₂).step _ _ _ e123 e4
      { toEvalsTo := eAll
        steps_le_m := by
          have hsteps : eAll.steps = h₂.steps + ((out₁.length + 1) + ((out₁.length + 1) + h₁.steps)) :=
            rfl
          rw [hsteps]
          have hout_len : out₁.length ≤ Q.eval (ea a).length := by
            have hbd := output_len_le M₁.tm
              (List.map M₁.inputAlphabet.symm (ea a))
              (List.map M₁.outputAlphabet.symm out₁)
              (M₁.time.eval (ea a).length) h₁
            simp only [List.length_map] at hbd
            simpa [Q, C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_C] using hbd
          have h1le : h₁.steps ≤ M₁.time.eval (ea a).length := h₁.steps_le_m
          have h2le : h₂.steps ≤ M₂.time.eval (Q.eval (ea a).length) :=
            le_trans h₂.steps_le_m (poly_eval_mono M₂.time hout_len)
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_comp]
          omega } }

end SeqMachine

/-! ## Section 3: Reachability helpers, `Option Bool` encodings, `liftTM` & `unliftTM` -/

lemma cfg_eq {K Λ σ : Type*} {Γ : K → Type*} {l : Option Λ} {v : σ}
    {S₁ S₂ : ∀ k, List (Γ k)} (h : ∀ k, S₁ k = S₂ k) :
    (some (TM2.Cfg.mk l v S₁) : Option (TM2.Cfg Γ Λ σ)) = some (TM2.Cfg.mk l v S₂) := by
  congr 1; congr 1; funext k; exact h k

def Reach (tm : FinTM2) (n : ℕ) (c₁ c₂ : tm.Cfg) : Prop :=
  (flip bind tm.step)^[n] (some c₁) = some c₂

lemma reach_refl (tm : FinTM2) (c : tm.Cfg) : Reach tm 0 c c := rfl

lemma reach_step {tm : FinTM2} {c₁ c₂ : tm.Cfg} (h : tm.step c₁ = some c₂) :
    Reach tm 1 c₁ c₂ := h

lemma reach_trans {tm : FinTM2} {m n : ℕ} {c₁ c₂ c₃ : tm.Cfg}
    (h₁ : Reach tm m c₁ c₂) (h₂ : Reach tm n c₂ c₃) : Reach tm (m + n) c₁ c₃ := by
  unfold Reach at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁]
  exact h₂

lemma reach_step_trans {tm : FinTM2} {n : ℕ} {c₁ c₂ c₃ : tm.Cfg}
    (h₁ : tm.step c₁ = some c₂) (h₂ : Reach tm n c₂ c₃) : Reach tm (1 + n) c₁ c₃ :=
  reach_trans (reach_step h₁) h₂

lemma reach_cast {tm : FinTM2} {m n : ℕ} {c₁ c₂ : tm.Cfg}
    (h : Reach tm m c₁ c₂) (heq : m = n) : Reach tm n c₁ c₂ := heq ▸ h

def reach_to_inTime {tm : FinTM2} {n bound : ℕ} {c₁ c₂ : tm.Cfg}
    (h : Reach tm n c₁ c₂) (hle : n ≤ bound) :
    EvalsToInTime tm.step c₁ (some c₂) bound where
  steps := n
  evals_in_steps := h
  steps_le_m := hle

noncomputable def reach_exists_to_inTime {tm : FinTM2} {bound : ℕ} {c₁ c₂ : tm.Cfg}
    (h : ∃ n ≤ bound, Reach tm n c₁ c₂) :
    EvalsToInTime tm.step c₁ (some c₂) bound :=
  reach_to_inTime (Classical.choose_spec h).2 (Classical.choose_spec h).1

def ebNat (n : ℕ) : List (Option Bool) := (encodeNat n).map some

def ebPair (p : ℕ × ℕ) : List (Option Bool) :=
  ebNat p.1 ++ [none] ++ ebNat p.2

def ebTriple (t : ℕ × ℕ × ℕ) : List (Option Bool) :=
  ebNat t.1 ++ [none] ++ ebNat t.2.1 ++ [none] ++ ebNat t.2.2

def unoptB : List (Option Bool) → List Bool := List.map (fun o => o.getD false)

lemma unoptB_map_some (l : List Bool) : unoptB (l.map some) = l := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [unoptB]

lemma map_some_reverse (l : List Bool) : (l.map some).reverse = l.reverse.map some :=
  List.map_reverse.symm

/-! ### `liftTM`: `encodeNat → ebNat` -/

inductive LiftK | k0 | tmp | k1 deriving DecidableEq

instance : Fintype LiftK :=
  ⟨⟨([.k0, .tmp, .k1] : List LiftK), by decide⟩, fun k => by cases k <;> simp⟩

def liftΓ : LiftK → Type
  | .k0 => Bool
  | .tmp => Option Bool
  | .k1 => Option Bool

inductive LiftΛ | p1 | p2 deriving DecidableEq

instance : Fintype LiftΛ :=
  ⟨⟨([.p1, .p2] : List LiftΛ), by decide⟩, fun l => by cases l <;> simp⟩

def mkLiftStk (a : List Bool) (b c : List (Option Bool)) : ∀ k : LiftK, List (liftΓ k)
  | .k0 => a | .tmp => b | .k1 => c

def liftFinTM : FinTM2 where
  K := LiftK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .k0
  k₁ := .k1
  Γ := liftΓ
  Λ := LiftΛ
  main := .p1
  ΛFin := inferInstance
  σ := Option (Option Bool)
  initialState := none
  σFin := inferInstance
  Γk₀Fin := (inferInstance : Fintype Bool)
  m
    | .p1 =>
      .pop .k0 (fun _ o => o.map some)
        (.branch (fun s => s.isSome)
          (.push .tmp (fun s => s.getD none) (.load (fun _ => none) (.goto (fun _ => .p1))))
          (.goto (fun _ => .p2)))
    | .p2 =>
      .pop .tmp (fun _ o => o)
        (.branch (fun s => s.isSome)
          (.push .k1 (fun s => s.getD none) (.load (fun _ => none) (.goto (fun _ => .p2))))
          .halt)

lemma lift_p1 (l : List Bool) (acc : List (Option Bool)) :
    Reach liftFinTM (l.length + 1)
      ⟨some .p1, none, mkLiftStk l acc []⟩
      ⟨some .p2, none, mkLiftStk [] (l.reverse.map some ++ acc) []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (liftFinTM.m .p1) none (mkLiftStk [] acc [])) = _
    simp [liftFinTM, liftΓ, TM2.stepAux, mkLiftStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    have hstep : liftFinTM.step ⟨some .p1, none, mkLiftStk (b :: bs) acc []⟩ =
        some ⟨some .p1, none, mkLiftStk bs (some b :: acc) []⟩ := by
      change some (TM2.stepAux (liftFinTM.m .p1) none (mkLiftStk (b :: bs) acc [])) = _
      simp [liftFinTM, liftΓ, TM2.stepAux, mkLiftStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    have h := reach_step_trans hstep (ih (some b :: acc))
    simpa [List.length_cons, List.reverse_cons, List.map_append, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

lemma lift_p2 (l acc : List (Option Bool)) :
    Reach liftFinTM (l.length + 1)
      ⟨some .p2, none, mkLiftStk [] l acc⟩
      ⟨none, none, mkLiftStk [] [] (l.reverse ++ acc)⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (liftFinTM.m .p2) none (mkLiftStk [] [] acc)) = _
    simp [liftFinTM, liftΓ, TM2.stepAux, mkLiftStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : liftFinTM.step ⟨some .p2, none, mkLiftStk [] (x :: xs) acc⟩ =
        some ⟨some .p2, none, mkLiftStk [] xs (x :: acc)⟩ := by
      change some (TM2.stepAux (liftFinTM.m .p2) none (mkLiftStk [] (x :: xs) acc)) = _
      simp [liftFinTM, liftΓ, TM2.stepAux, mkLiftStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    have h := reach_step_trans hstep (ih (x :: acc))
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

noncomputable def liftTM : TM2ComputableInPolyTime encodeNat ebNat id where
  tm := liftFinTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl (Option Bool)
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun n := by
    unfold TM2OutputsInTime
    have hinit : initList liftFinTM ((encodeNat n).map (Equiv.refl Bool).symm) =
        ⟨some .p1, none, mkLiftStk (encodeNat n) [] []⟩ :=
      (congrArg (initList liftFinTM) (List.map_id (encodeNat n))).trans
        (by unfold initList; congr 1; funext k; cases k <;> rfl)
    have hhalt : haltList liftFinTM ((ebNat n).map (Equiv.refl (Option Bool)).symm) =
        ⟨none, none, mkLiftStk [] [] (ebNat n)⟩ :=
      (congrArg (haltList liftFinTM) (List.map_id (ebNat n))).trans
        (by unfold haltList; congr 1; funext k; cases k <;> rfl)
    change EvalsToInTime liftFinTM.step
      (initList liftFinTM ((encodeNat n).map (Equiv.refl Bool).symm))
      (some (haltList liftFinTM ((ebNat n).map (Equiv.refl (Option Bool)).symm))) _
    rw [hinit, hhalt]
    have h1 := lift_p1 (encodeNat n) []
    have h2 := lift_p2 ((encodeNat n).reverse.map some) []
    simp only [List.append_nil] at h1 h2
    have hall := reach_trans h1 h2
    have hrev : ((encodeNat n).reverse.map some).reverse = ebNat n := by
      rw [← List.map_reverse, List.reverse_reverse]; rfl
    rw [hrev] at hall
    exact reach_to_inTime hall (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        List.length_map, List.length_reverse]
      omega)

/-! ### `unliftTM`: `ebNat → encodeNat` -/

inductive UnliftK | k0 | tmp | k1 deriving DecidableEq

instance : Fintype UnliftK :=
  ⟨⟨([.k0, .tmp, .k1] : List UnliftK), by decide⟩, fun k => by cases k <;> simp⟩

def unliftΓ : UnliftK → Type
  | .k0 => Option Bool
  | .tmp => Bool
  | .k1 => Bool

def mkUnliftStk (a : List (Option Bool)) (b c : List Bool) :
    ∀ k : UnliftK, List (unliftΓ k)
  | .k0 => a | .tmp => b | .k1 => c

def unliftFinTM : FinTM2 where
  K := UnliftK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .k0
  k₁ := .k1
  Γ := unliftΓ
  Λ := LiftΛ
  main := .p1
  ΛFin := inferInstance
  σ := Option Bool
  initialState := none
  σFin := inferInstance
  Γk₀Fin := (inferInstance : Fintype (Option Bool))
  m
    | .p1 =>
      .pop .k0 (fun _ o => o.map (fun x => x.getD false))
        (.branch (fun s => s.isSome)
          (.push .tmp (fun s => s.getD false) (.load (fun _ => none) (.goto (fun _ => .p1))))
          (.goto (fun _ => .p2)))
    | .p2 =>
      .pop .tmp (fun _ o => o)
        (.branch (fun s => s.isSome)
          (.push .k1 (fun s => s.getD false) (.load (fun _ => none) (.goto (fun _ => .p2))))
          .halt)

lemma unlift_p1 (l : List Bool) (acc : List Bool) :
    Reach unliftFinTM (l.length + 1)
      ⟨some .p1, none, mkUnliftStk (l.map some) acc []⟩
      ⟨some .p2, none, mkUnliftStk [] (l.reverse ++ acc) []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unliftFinTM.m .p1) none (mkUnliftStk [] acc [])) = _
    simp [unliftFinTM, unliftΓ, TM2.stepAux, mkUnliftStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    have hstep : unliftFinTM.step ⟨some .p1, none, mkUnliftStk ((b :: bs).map some) acc []⟩ =
        some ⟨some .p1, none, mkUnliftStk (bs.map some) (b :: acc) []⟩ := by
      change some (TM2.stepAux (unliftFinTM.m .p1) none (mkUnliftStk ((b :: bs).map some) acc [])) = _
      simp [unliftFinTM, unliftΓ, TM2.stepAux, mkUnliftStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    have h := reach_step_trans hstep (ih (b :: acc))
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

lemma unlift_p2 (l acc : List Bool) :
    Reach unliftFinTM (l.length + 1)
      ⟨some .p2, none, mkUnliftStk [] l acc⟩
      ⟨none, none, mkUnliftStk [] [] (l.reverse ++ acc)⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unliftFinTM.m .p2) none (mkUnliftStk [] [] acc)) = _
    simp [unliftFinTM, unliftΓ, TM2.stepAux, mkUnliftStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    have hstep : unliftFinTM.step ⟨some .p2, none, mkUnliftStk [] (b :: bs) acc⟩ =
        some ⟨some .p2, none, mkUnliftStk [] bs (b :: acc)⟩ := by
      change some (TM2.stepAux (unliftFinTM.m .p2) none (mkUnliftStk [] (b :: bs) acc)) = _
      simp [unliftFinTM, unliftΓ, TM2.stepAux, mkUnliftStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    have h := reach_step_trans hstep (ih (b :: acc))
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

noncomputable def unliftTM : TM2ComputableInPolyTime ebNat encodeNat id where
  tm := unliftFinTM
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun n := by
    unfold TM2OutputsInTime
    have hinit : initList unliftFinTM ((ebNat n).map (Equiv.refl (Option Bool)).symm) =
        ⟨some .p1, none, mkUnliftStk (ebNat n) [] []⟩ :=
      (congrArg (initList unliftFinTM) (List.map_id (ebNat n))).trans
        (by unfold initList; congr 1; funext k; cases k <;> rfl)
    have hhalt : haltList unliftFinTM ((encodeNat n).map (Equiv.refl Bool).symm) =
        ⟨none, none, mkUnliftStk [] [] (encodeNat n)⟩ :=
      (congrArg (haltList unliftFinTM) (List.map_id (encodeNat n))).trans
        (by unfold haltList; congr 1; funext k; cases k <;> rfl)
    change EvalsToInTime unliftFinTM.step
      (initList unliftFinTM ((ebNat n).map (Equiv.refl (Option Bool)).symm))
      (some (haltList unliftFinTM ((encodeNat n).map (Equiv.refl Bool).symm))) _
    rw [hinit, hhalt]
    have h1 := unlift_p1 (encodeNat n) []
    have h2 := unlift_p2 (encodeNat n).reverse []
    simp only [List.append_nil, List.reverse_reverse] at h1 h2
    have hall := reach_trans h1 h2
    exact reach_to_inTime hall (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        ebNat, List.length_map, List.length_reverse]
      omega)

/-! ## Section 4: `subBits`, `addBits`, and Stage 1 (`sqrtRemTM`) -/

def optBit : Option (Option Bool) → Bool
  | some (some b) => b
  | _ => false

def subBits : List Bool → List Bool → Bool → List Bool × Bool
  | [], [], br => ([], br)
  | r :: rs, [], br =>
    let d := xor r br
    let br' := !r && br
    let p := subBits rs [] br'
    (d :: p.1, p.2)
  | [], t :: ts, br =>
    let d := xor t br
    let br' := t || br
    let p := subBits [] ts br'
    (d :: p.1, p.2)
  | r :: rs, t :: ts, br =>
    let d := xor r (xor t br)
    let br' := (!r && (t || br)) || (t && br)
    let p := subBits rs ts br'
    (d :: p.1, p.2)

lemma subBits_spec (rem t : List Bool) (br : Bool) :
    (subBits rem t br).1.length = max rem.length t.length ∧
    toNat (subBits rem t br).1 + toNat t + (if br then 1 else 0) =
      toNat rem + (if (subBits rem t br).2 then 2 ^ max rem.length t.length else 0) := by
  induction rem generalizing t br with
  | nil =>
    induction t generalizing br with
    | nil =>
      simp only [subBits, List.length_nil, max_self, toNat, pow_zero, Nat.zero_add]
      cases br <;> simp
    | cons tb ts ih =>
      simp only [subBits, List.length_nil, List.length_cons, Nat.zero_max, toNat]
      have h := ih (tb || br)
      simp only [List.length_nil, Nat.zero_max] at h
      refine ⟨by omega, ?_⟩
      simp only [pow_succ, toNat, Nat.zero_add] at h ⊢
      rcases h with ⟨_, heq⟩
      cases tb <;> cases br <;>
        (cases h2 : (subBits [] ts _).2 <;> rw [h2] at heq <;> dsimp at heq ⊢ <;> linarith)
  | cons rb rs ih =>
    cases t with
    | nil =>
      simp only [subBits, List.length_nil, List.length_cons, Nat.max_zero, toNat]
      have h := ih [] (!rb && br)
      simp only [List.length_nil, Nat.max_zero, toNat, Nat.add_zero] at h
      refine ⟨by omega, ?_⟩
      simp only [pow_succ]
      rcases h with ⟨_, heq⟩
      cases rb <;> cases br <;>
        (cases h2 : (subBits rs [] _).2 <;> rw [h2] at heq <;> dsimp at heq ⊢ <;> linarith)
    | cons tb ts =>
      simp only [subBits, List.length_cons, Nat.succ_max_succ, toNat]
      have h := ih ts ((!rb && (tb || br)) || (tb && br))
      refine ⟨by omega, ?_⟩
      simp only [pow_succ]
      rcases h with ⟨_, heq⟩
      cases rb <;> cases tb <;> cases br <;>
        (cases h2 : (subBits rs ts _).2 <;> rw [h2] at heq <;> dsimp at heq ⊢ <;> linarith)

lemma subBits_borrow_iff (rem t : List Bool) :
    (subBits rem t false).2 = true ↔ toNat rem < toNat t := by
  have ⟨hlen, heq⟩ := subBits_spec rem t false
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq
  have h1 : toNat (subBits rem t false).1 < 2 ^ max rem.length t.length := by
    rw [← hlen]; exact toNat_lt_two_pow _
  have h2 : toNat rem < 2 ^ max rem.length t.length :=
    lt_of_lt_of_le (toNat_lt_two_pow rem) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have h3 : toNat t < 2 ^ max rem.length t.length :=
    lt_of_lt_of_le (toNat_lt_two_pow t) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  cases hbr : (subBits rem t false).2 <;> simp [hbr] at heq ⊢ <;> omega

lemma subBits_val_of_false (rem t : List Bool) (h : (subBits rem t false).2 = false) :
    toNat (subBits rem t false).1 = toNat rem - toNat t := by
  have ⟨_, heq⟩ := subBits_spec rem t false
  simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq
  omega

def addBits : List Bool → List Bool → Bool → List Bool
  | [], [], false => []
  | [], [], true => [true]
  | x :: xs, [], cr => xor x cr :: addBits xs [] (x && cr)
  | [], y :: ys, cr => xor y cr :: addBits [] ys (y && cr)
  | x :: xs, y :: ys, cr =>
    xor x (xor y cr) :: addBits xs ys ((x && y) || (x && cr) || (y && cr))

lemma addBits_spec (a b : List Bool) (cr : Bool) :
    toNat (addBits a b cr) = toNat a + toNat b + (if cr then 1 else 0) ∧
    (addBits a b cr).length ≤ max a.length b.length + 1 := by
  induction a generalizing b cr with
  | nil =>
    induction b generalizing cr with
    | nil => cases cr <;> simp [addBits, toNat]
    | cons y ys ih =>
      simp only [addBits, toNat, List.length_nil, List.length_cons, Nat.zero_max]
      have ⟨hv, hl⟩ := ih (y && cr)
      simp only [List.length_nil, Nat.zero_max] at hl
      simp only [toNat, Nat.zero_add] at hv
      have hbit := add_bit_eq false y cr
      simp only [Bool.false_xor, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add] at hbit
      refine ⟨by linarith, by omega⟩
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [addBits, toNat, List.length_nil, List.length_cons, Nat.max_zero]
      have ⟨hv, hl⟩ := ih [] (x && cr)
      simp only [List.length_nil, Nat.max_zero, toNat, Nat.add_zero] at hv hl
      refine ⟨?_, by omega⟩
      cases x <;> cases cr <;> simp at hv ⊢ <;> linarith
    | cons y ys =>
      simp only [addBits, toNat, List.length_cons, Nat.succ_max_succ]
      have ⟨hv, hl⟩ := ih ys ((x && y) || (x && cr) || (y && cr))
      have hbit := add_bit_eq x y cr
      refine ⟨by linarith, by omega⟩

lemma encodeNat_length_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (encodeNat n).length ≤ k := by
  by_contra hgt
  push Not at hgt
  have hne : encodeNat n ≠ [] := by
    intro heq; rw [heq] at hgt; simp at hgt
  have hlast : (encodeNat n).getLast hne = true := by
    have hsf := stripFalse_reverse_eq_encodeNat (encodeNat n).reverse
    rw [List.reverse_reverse, toNat_encodeNat] at hsf
    have hor := stripFalse_head_or_nil (encodeNat n).reverse
    rcases hor with h0 | h1
    · rw [h0] at hsf; simp at hsf; exact (hne hsf).elim
    · have h2 : (encodeNat n).getLast? = some true := by
        rw [← hsf, List.getLast?_reverse]; exact h1
      rw [List.getLast?_eq_some_getLast hne] at h2
      exact Option.some.inj h2
  have hsplit : encodeNat n = (encodeNat n).dropLast ++ [true] := by
    rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
  have hval : n = toNat (encodeNat n) := (toNat_encodeNat n).symm
  rw [hsplit, toNat_append] at hval
  simp only [toNat, List.length_dropLast, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hval
  have hpow : 2 ^ k ≤ 2 ^ ((encodeNat n).length - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ### Stage 1: `sqrtRemTM` -/

inductive SqrtK
  | inp | zRev | s | rem | sCopy | remCopy | diffRev | out
  deriving DecidableEq

instance : Fintype SqrtK :=
  ⟨⟨([.inp, .zRev, .s, .rem, .sCopy, .remCopy, .diffRev, .out] : List SqrtK), by decide⟩,
    fun k => by cases k <;> simp⟩

inductive SqrtΛ
  | rev | outer | subLoop | restoreS
  | drainRem | stripDiff | revDiff
  | drainDiff | stripRemCopy | revRemCopy
  | outRevRem | outStripRem | outEmitRem
  | outRevS | outStripS | outEmitS
  deriving DecidableEq

instance : Fintype SqrtΛ :=
  ⟨⟨([.rev, .outer, .subLoop, .restoreS,
     .drainRem, .stripDiff, .revDiff,
     .drainDiff, .stripRemCopy, .revRemCopy,
     .outRevRem, .outStripRem, .outEmitRem,
     .outRevS, .outStripS, .outEmitS] : List SqrtΛ), by decide⟩,
    fun l => by cases l <;> simp⟩

abbrev Sqrtσ := Option (Option Bool) × Option (Option Bool) × Bool

def mkSqrtStk (inp zRev s rem sCopy remCopy diffRev out : List (Option Bool)) :
    SqrtK → List (Option Bool)
  | .inp => inp | .zRev => zRev | .s => s | .rem => rem
  | .sCopy => sCopy | .remCopy => remCopy | .diffRev => diffRev | .out => out

def sqrtFinTM : FinTM2 where
  K := SqrtK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Option Bool
  Λ := SqrtΛ
  main := .rev
  ΛFin := inferInstance
  σ := Sqrtσ
  initialState := (none, none, false)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m
    | .rev =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .zRev (fun st => st.1.getD none)
            (.load (fun st => (none, none, !st.2.2)) (.goto (fun _ => .rev))))
          (.branch (fun st => st.2.2)
            (.push .zRev (fun _ => some false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .outer))))
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outer)))))
    | .outer =>
      .pop .zRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.pop .zRev (fun st o => (st.1, o, st.2.2))
            (.push .rem (fun st => st.1.getD none)
              (.push .rem (fun st => st.2.1.getD none)
                (.push .s (fun _ => some false)
                  (.push .s (fun _ => some true)
                    (.load (fun _ => (none, none, false)) (.goto (fun _ => .subLoop))))))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outRevRem))))
    | .subLoop =>
      .pop .rem (fun st o => (o, st.2.1, st.2.2))
        (.pop .s (fun st o => (st.1, o, st.2.2))
          (.branch (fun st => st.1.isNone && st.2.1.isNone)
            (.load (fun st => (none, none, st.2.2)) (.goto (fun _ => .restoreS)))
            (.branch (fun st => st.1.isSome)
              (.push .remCopy (fun st => st.1.getD none)
                (.branch (fun st => st.2.1.isSome)
                  (.push .sCopy (fun st => st.2.1.getD none)
                    (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                      (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                        (.goto (fun _ => .subLoop)))))
                  (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                    (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                      (.goto (fun _ => .subLoop))))))
              (.branch (fun st => st.2.1.isSome)
                (.push .sCopy (fun st => st.2.1.getD none)
                  (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                    (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                      (.goto (fun _ => .subLoop)))))
                (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                  (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                    (.goto (fun _ => .subLoop))))))))
    | .restoreS =>
      .pop .sCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .s (fun st => st.1.getD none)
            (.load (fun st => (none, none, st.2.2)) (.goto (fun _ => .restoreS))))
          (.pop .s (fun st _ => st)
            (.pop .s (fun st _ => st)
              (.branch (fun st => st.2.2)
                (.push .s (fun _ => some false)
                  (.load (fun _ => (none, none, false)) (.goto (fun _ => .drainDiff))))
                (.push .s (fun _ => some true)
                  (.load (fun _ => (none, none, false)) (.goto (fun _ => .drainRem))))))))
    | .drainRem =>
      .pop .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .drainRem)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .stripDiff))))
    | .stripDiff =>
      .peek .diffRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1 == some (some false))
          (.pop .diffRev (fun _ _ => (none, none, false)) (.goto (fun _ => .stripDiff)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revDiff))))
    | .revDiff =>
      .pop .diffRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .rem (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revDiff))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outer))))
    | .drainDiff =>
      .pop .diffRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .drainDiff)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .stripRemCopy))))
    | .stripRemCopy =>
      .peek .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1 == some (some false))
          (.pop .remCopy (fun _ _ => (none, none, false)) (.goto (fun _ => .stripRemCopy)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revRemCopy))))
    | .revRemCopy =>
      .pop .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .rem (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revRemCopy))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outer))))
    | .outRevRem =>
      .pop .rem (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .remCopy (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outRevRem))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outStripRem))))
    | .outStripRem =>
      .peek .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1 == some (some false))
          (.pop .remCopy (fun _ _ => (none, none, false)) (.goto (fun _ => .outStripRem)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outEmitRem))))
    | .outEmitRem =>
      .pop .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outEmitRem))))
          (.push .out (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outRevS)))))
    | .outRevS =>
      .pop .s (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .sCopy (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outRevS))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outStripS))))
    | .outStripS =>
      .peek .sCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1 == some (some false))
          (.pop .sCopy (fun _ _ => (none, none, false)) (.goto (fun _ => .outStripS)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outEmitS))))
    | .outEmitS =>
      .pop .sCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outEmitS))))
          .halt)

lemma sqrt_rev (l acc : List (Option Bool)) (p : Bool) :
    Reach sqrtFinTM (l.length + 1)
      ⟨some .rev, (none, none, p), mkSqrtStk l acc [] [] [] [] [] []⟩
      ⟨some .outer, (none, none, false),
        mkSqrtStk [] (if (xor (l.length % 2 == 1) p) then some false :: (l.reverse ++ acc) else l.reverse ++ acc)
          [] [] [] [] [] []⟩ := by
  induction l generalizing acc p with
  | nil =>
    apply reach_step
    cases p <;> {
      change some (TM2.stepAux (sqrtFinTM.m .rev) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    }
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .rev, (none, none, p), mkSqrtStk (x :: xs) acc [] [] [] [] [] []⟩ =
        some ⟨some .rev, (none, none, !p), mkSqrtStk xs (x :: acc) [] [] [] [] [] []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .rev) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    have h := reach_step_trans hstep (ih (x :: acc) (!p))
    have hpar : xor (xs.length % 2 == 1) (!p) = xor ((x :: xs).length % 2 == 1) p := by
      simp only [List.length_cons]
      have : xs.length % 2 = 0 ∨ xs.length % 2 = 1 := by omega
      have hmod : (xs.length + 1) % 2 = 1 - xs.length % 2 := by omega
      rcases this with h0 | h0 <;> cases p <;> simp [h0, hmod]
    rw [hpar] at h
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

lemma sqrt_subLoop (zRev : List (Option Bool)) (rem t : List Bool)
    (sAcc rAcc dAcc : List Bool) (br : Bool) :
    Reach sqrtFinTM (max rem.length t.length + 1)
      ⟨some .subLoop, (none, none, br),
        mkSqrtStk [] zRev (t.map some) (rem.map some) (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩
      ⟨some .restoreS, (none, none, (subBits rem t br).2),
        mkSqrtStk [] zRev [] [] ((t.reverse ++ sAcc).map some) ((rem.reverse ++ rAcc).map some)
          (((subBits rem t br).1.reverse ++ dAcc).map some) []⟩ := by
  induction rem generalizing t sAcc rAcc dAcc br with
  | nil =>
    induction t generalizing sAcc rAcc dAcc br with
    | nil =>
      apply reach_step
      change some (TM2.stepAux (sqrtFinTM.m .subLoop) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update, subBits]; apply cfg_eq; intro k; cases k <;> rfl
    | cons tb ts ih =>
      have hstep : sqrtFinTM.step
          ⟨some .subLoop, (none, none, br),
            mkSqrtStk [] zRev ((tb :: ts).map some) [] (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩ =
          some ⟨some .subLoop, (none, none, tb || br),
            mkSqrtStk [] zRev (ts.map some) [] ((tb :: sAcc).map some) (rAcc.map some)
              ((xor tb br :: dAcc).map some) []⟩ := by
        change some (TM2.stepAux (sqrtFinTM.m .subLoop) _ _) = _
        cases tb <;> cases br <;> {
          simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
        }
      have h := reach_step_trans hstep (ih (tb :: sAcc) rAcc (xor tb br :: dAcc) (tb || br))
      simpa [subBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using h
  | cons rb rs ih =>
    cases t with
    | nil =>
      have hstep : sqrtFinTM.step
          ⟨some .subLoop, (none, none, br),
            mkSqrtStk [] zRev [] ((rb :: rs).map some) (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩ =
          some ⟨some .subLoop, (none, none, !rb && br),
            mkSqrtStk [] zRev [] (rs.map some) (sAcc.map some) ((rb :: rAcc).map some)
              ((xor rb br :: dAcc).map some) []⟩ := by
        change some (TM2.stepAux (sqrtFinTM.m .subLoop) _ _) = _
        cases rb <;> cases br <;> {
          simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
        }
      have h := reach_step_trans hstep (ih [] sAcc (rb :: rAcc) (xor rb br :: dAcc) (!rb && br))
      simpa [subBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using h
    | cons tb ts =>
      have hstep : sqrtFinTM.step
          ⟨some .subLoop, (none, none, br),
            mkSqrtStk [] zRev ((tb :: ts).map some) ((rb :: rs).map some)
              (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩ =
          some ⟨some .subLoop, (none, none, (!rb && (tb || br)) || (tb && br)),
            mkSqrtStk [] zRev (ts.map some) (rs.map some)
              ((tb :: sAcc).map some) ((rb :: rAcc).map some)
              ((xor rb (xor tb br) :: dAcc).map some) []⟩ := by
        change some (TM2.stepAux (sqrtFinTM.m .subLoop) _ _) = _
        cases rb <;> cases tb <;> cases br <;> {
          simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
        }
      have h := reach_step_trans hstep
        (ih ts (tb :: sAcc) (rb :: rAcc) (xor rb (xor tb br) :: dAcc) ((!rb && (tb || br)) || (tb && br)))
      simpa [subBits, List.length_cons, Nat.succ_max_succ, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using h

lemma sqrt_restoreS (zRev sAcc rc dc : List (Option Bool)) (l : List (Option Bool))
    (br : Bool) :
    Reach sqrtFinTM (l.length + 1)
      ⟨some .restoreS, (none, none, br), mkSqrtStk [] zRev sAcc [] l rc dc []⟩
      ⟨some (if br then .drainDiff else .drainRem), (none, none, false),
        mkSqrtStk [] zRev (some (!br) :: (l.reverse ++ sAcc).tail.tail) [] [] rc dc []⟩ := by
  induction l generalizing sAcc with
  | nil =>
    apply reach_step
    cases br <;> {
      change some (TM2.stepAux (sqrtFinTM.m .restoreS) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    }
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .restoreS, (none, none, br), mkSqrtStk [] zRev sAcc [] (x :: xs) rc dc []⟩ =
        some ⟨some .restoreS, (none, none, br), mkSqrtStk [] zRev (x :: sAcc) [] xs rc dc []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .restoreS) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    have h := reach_step_trans hstep (ih (x :: sAcc))
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

lemma sqrt_drainRem (zRev s rc dc : List (Option Bool)) :
    Reach sqrtFinTM (rc.length + 1)
      ⟨some .drainRem, (none, none, false), mkSqrtStk [] zRev s [] [] rc dc []⟩
      ⟨some .stripDiff, (none, none, false), mkSqrtStk [] zRev s [] [] [] dc []⟩ := by
  induction rc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .drainRem) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .drainRem, (none, none, false), mkSqrtStk [] zRev s [] [] (x :: xs) dc []⟩ =
        some ⟨some .drainRem, (none, none, false), mkSqrtStk [] zRev s [] [] xs dc []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .drainRem) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep ih

lemma sqrt_stripDiff (zRev s : List (Option Bool)) (d : List Bool) :
    ∃ t ≤ d.length + 1,
      Reach sqrtFinTM t
        ⟨some .stripDiff, (none, none, false), mkSqrtStk [] zRev s [] [] [] (d.map some) []⟩
        ⟨some .revDiff, (none, none, false), mkSqrtStk [] zRev s [] [] [] ((stripFalse d).map some) []⟩ := by
  induction d with
  | nil =>
    refine ⟨1, by omega, reach_step ?_⟩
    change some (TM2.stepAux (sqrtFinTM.m .stripDiff) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hstep : sqrtFinTM.step ⟨some .stripDiff, (none, none, false),
          mkSqrtStk [] zRev s [] [] [] ((false :: bs).map some) []⟩ =
          some ⟨some .stripDiff, (none, none, false),
            mkSqrtStk [] zRev s [] [] [] (bs.map some) []⟩ := by
        change some (TM2.stepAux (sqrtFinTM.m .stripDiff) _ _) = _
        simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
      rcases ih with ⟨t, ht, hr⟩
      exact ⟨1 + t, by simp; omega, reach_step_trans hstep hr⟩
    | true =>
      refine ⟨1, by simp, reach_step ?_⟩
      change some (TM2.stepAux (sqrtFinTM.m .stripDiff) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl

lemma sqrt_revDiff (zRev s d acc : List (Option Bool)) :
    Reach sqrtFinTM (d.length + 1)
      ⟨some .revDiff, (none, none, false), mkSqrtStk [] zRev s acc [] [] d []⟩
      ⟨some .outer, (none, none, false), mkSqrtStk [] zRev s (d.reverse ++ acc) [] [] [] []⟩ := by
  induction d generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .revDiff) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .revDiff, (none, none, false), mkSqrtStk [] zRev s acc [] [] (x :: xs) []⟩ =
        some ⟨some .revDiff, (none, none, false), mkSqrtStk [] zRev s (x :: acc) [] [] xs []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .revDiff) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma sqrt_drainDiff (zRev s rc dc : List (Option Bool)) :
    Reach sqrtFinTM (dc.length + 1)
      ⟨some .drainDiff, (none, none, false), mkSqrtStk [] zRev s [] [] rc dc []⟩
      ⟨some .stripRemCopy, (none, none, false), mkSqrtStk [] zRev s [] [] rc [] []⟩ := by
  induction dc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .drainDiff) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .drainDiff, (none, none, false), mkSqrtStk [] zRev s [] [] rc (x :: xs) []⟩ =
        some ⟨some .drainDiff, (none, none, false), mkSqrtStk [] zRev s [] [] rc xs []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .drainDiff) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep ih

lemma sqrt_stripRemCopy (zRev s : List (Option Bool)) (r : List Bool) :
    ∃ t ≤ r.length + 1,
      Reach sqrtFinTM t
        ⟨some .stripRemCopy, (none, none, false), mkSqrtStk [] zRev s [] [] (r.map some) [] []⟩
        ⟨some .revRemCopy, (none, none, false), mkSqrtStk [] zRev s [] [] ((stripFalse r).map some) [] []⟩ := by
  induction r with
  | nil =>
    refine ⟨1, by omega, reach_step ?_⟩
    change some (TM2.stepAux (sqrtFinTM.m .stripRemCopy) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hstep : sqrtFinTM.step ⟨some .stripRemCopy, (none, none, false),
          mkSqrtStk [] zRev s [] [] ((false :: bs).map some) [] []⟩ =
          some ⟨some .stripRemCopy, (none, none, false),
            mkSqrtStk [] zRev s [] [] (bs.map some) [] []⟩ := by
        change some (TM2.stepAux (sqrtFinTM.m .stripRemCopy) _ _) = _
        simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
      rcases ih with ⟨t, ht, hr⟩
      exact ⟨1 + t, by simp; omega, reach_step_trans hstep hr⟩
    | true =>
      refine ⟨1, by simp, reach_step ?_⟩
      change some (TM2.stepAux (sqrtFinTM.m .stripRemCopy) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl

lemma sqrt_revRemCopy (zRev s r acc : List (Option Bool)) :
    Reach sqrtFinTM (r.length + 1)
      ⟨some .revRemCopy, (none, none, false), mkSqrtStk [] zRev s acc [] r [] []⟩
      ⟨some .outer, (none, none, false), mkSqrtStk [] zRev s (r.reverse ++ acc) [] [] [] []⟩ := by
  induction r generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .revRemCopy) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .revRemCopy, (none, none, false), mkSqrtStk [] zRev s acc [] (x :: xs) [] []⟩ =
        some ⟨some .revRemCopy, (none, none, false), mkSqrtStk [] zRev s (x :: acc) [] xs [] []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .revRemCopy) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma sqrt_outRevRem (s r acc : List (Option Bool)) :
    Reach sqrtFinTM (r.length + 1)
      ⟨some .outRevRem, (none, none, false), mkSqrtStk [] [] s r [] acc [] []⟩
      ⟨some .outStripRem, (none, none, false), mkSqrtStk [] [] s [] [] (r.reverse ++ acc) [] []⟩ := by
  induction r generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .outRevRem) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .outRevRem, (none, none, false), mkSqrtStk [] [] s (x :: xs) [] acc [] []⟩ =
        some ⟨some .outRevRem, (none, none, false), mkSqrtStk [] [] s xs [] (x :: acc) [] []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .outRevRem) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma sqrt_outStripRem (s : List (Option Bool)) (r : List Bool) :
    ∃ t ≤ r.length + 1,
      Reach sqrtFinTM t
        ⟨some .outStripRem, (none, none, false), mkSqrtStk [] [] s [] [] (r.map some) [] []⟩
        ⟨some .outEmitRem, (none, none, false), mkSqrtStk [] [] s [] [] ((stripFalse r).map some) [] []⟩ := by
  induction r with
  | nil =>
    refine ⟨1, by omega, reach_step ?_⟩
    change some (TM2.stepAux (sqrtFinTM.m .outStripRem) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hstep : sqrtFinTM.step ⟨some .outStripRem, (none, none, false),
          mkSqrtStk [] [] s [] [] ((false :: bs).map some) [] []⟩ =
          some ⟨some .outStripRem, (none, none, false),
            mkSqrtStk [] [] s [] [] (bs.map some) [] []⟩ := by
        change some (TM2.stepAux (sqrtFinTM.m .outStripRem) _ _) = _
        simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
      rcases ih with ⟨t, ht, hr⟩
      exact ⟨1 + t, by simp; omega, reach_step_trans hstep hr⟩
    | true =>
      refine ⟨1, by simp, reach_step ?_⟩
      change some (TM2.stepAux (sqrtFinTM.m .outStripRem) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl

lemma sqrt_outEmitRem (s r acc : List (Option Bool)) :
    Reach sqrtFinTM (r.length + 1)
      ⟨some .outEmitRem, (none, none, false), mkSqrtStk [] [] s [] [] r [] acc⟩
      ⟨some .outRevS, (none, none, false), mkSqrtStk [] [] s [] [] [] [] (none :: (r.reverse ++ acc))⟩ := by
  induction r generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .outEmitRem) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .outEmitRem, (none, none, false), mkSqrtStk [] [] s [] [] (x :: xs) [] acc⟩ =
        some ⟨some .outEmitRem, (none, none, false), mkSqrtStk [] [] s [] [] xs [] (x :: acc)⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .outEmitRem) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma sqrt_outRevS (s acc out : List (Option Bool)) :
    Reach sqrtFinTM (s.length + 1)
      ⟨some .outRevS, (none, none, false), mkSqrtStk [] [] s [] acc [] [] out⟩
      ⟨some .outStripS, (none, none, false), mkSqrtStk [] [] [] [] (s.reverse ++ acc) [] [] out⟩ := by
  induction s generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .outRevS) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .outRevS, (none, none, false), mkSqrtStk [] [] (x :: xs) [] acc [] [] out⟩ =
        some ⟨some .outRevS, (none, none, false), mkSqrtStk [] [] xs [] (x :: acc) [] [] out⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .outRevS) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma sqrt_outStripS (s : List Bool) (out : List (Option Bool)) :
    ∃ t ≤ s.length + 1,
      Reach sqrtFinTM t
        ⟨some .outStripS, (none, none, false), mkSqrtStk [] [] [] [] (s.map some) [] [] out⟩
        ⟨some .outEmitS, (none, none, false), mkSqrtStk [] [] [] [] ((stripFalse s).map some) [] [] out⟩ := by
  induction s with
  | nil =>
    refine ⟨1, by omega, reach_step ?_⟩
    change some (TM2.stepAux (sqrtFinTM.m .outStripS) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hstep : sqrtFinTM.step ⟨some .outStripS, (none, none, false),
          mkSqrtStk [] [] [] [] ((false :: bs).map some) [] [] out⟩ =
          some ⟨some .outStripS, (none, none, false),
            mkSqrtStk [] [] [] [] (bs.map some) [] [] out⟩ := by
        change some (TM2.stepAux (sqrtFinTM.m .outStripS) _ _) = _
        simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
      rcases ih with ⟨t, ht, hr⟩
      exact ⟨1 + t, by simp; omega, reach_step_trans hstep hr⟩
    | true =>
      refine ⟨1, by simp, reach_step ?_⟩
      change some (TM2.stepAux (sqrtFinTM.m .outStripS) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl

lemma sqrt_outEmitS (s acc : List (Option Bool)) :
    Reach sqrtFinTM (s.length + 1)
      ⟨some .outEmitS, (none, none, false), mkSqrtStk [] [] [] [] s [] [] acc⟩
      ⟨none, (none, none, false), mkSqrtStk [] [] [] [] [] [] [] (s.reverse ++ acc)⟩ := by
  induction s generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .outEmitS) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .outEmitS, (none, none, false), mkSqrtStk [] [] [] [] (x :: xs) [] [] acc⟩ =
        some ⟨some .outEmitS, (none, none, false), mkSqrtStk [] [] [] [] xs [] [] (x :: acc)⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .outEmitS) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma sqrt_outer_loop (pairs : List (Bool × Bool)) :
    ∀ (s rem : List Bool) (pref : ℕ),
      toNat s * toNat s + toNat rem = pref →
      toNat rem ≤ 2 * toNat s →
      rem.length ≤ s.length + 1 →
      let z := pairs.foldl (fun acc p => 4 * acc + (if p.1 then 2 else 0) + (if p.2 then 1 else 0)) pref
      let M := s.length + pairs.length
      ∃ (s' rem' : List Bool) (t : ℕ),
        toNat s' * toNat s' + toNat rem' = z ∧
        toNat rem' ≤ 2 * toNat s' ∧
        s'.length = M ∧
        rem'.length ≤ M + 1 ∧
        t ≤ pairs.length * (10 * M + 30) ∧
        Reach sqrtFinTM t
          ⟨some .outer, (none, none, false),
            mkSqrtStk [] ((pairs.flatMap fun p => [p.1, p.2]).map some) (s.map some) (rem.map some) [] [] [] []⟩
          ⟨some .outer, (none, none, false),
            mkSqrtStk [] [] (s'.map some) (rem'.map some) [] [] [] []⟩ := by
  induction pairs with
  | nil =>
    intro s rem pref heq hle hlen
    exact ⟨s, rem, 0, heq, hle, by simp, by simpa using hlen, by simp, reach_refl _ _⟩
  | cons p ps ih =>
    intro s rem pref heq hle hlen
    rcases p with ⟨b1, b0⟩
    set rest := (ps.flatMap fun q => [q.1, q.2]).map some
    set rem1 := b0 :: b1 :: rem
    set t1 := true :: false :: s
    have houter : sqrtFinTM.step
        ⟨some .outer, (none, none, false),
          mkSqrtStk [] (some b1 :: some b0 :: rest) (s.map some) (rem.map some) [] [] [] []⟩ =
        some ⟨some .subLoop, (none, none, false),
          mkSqrtStk [] rest (t1.map some) (rem1.map some) [] [] [] []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .outer) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update, t1, rem1]; apply cfg_eq; intro k; cases k <;> rfl
    have hsub := sqrt_subLoop rest rem1 t1 [] [] [] false
    simp only [List.append_nil] at hsub
    set sub := subBits rem1 t1 false
    have hrest := sqrt_restoreS rest [] (rem1.reverse.map some) (sub.1.reverse.map some) (t1.reverse.map some) sub.2
    simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at hrest
    have htail : (t1.map some).tail.tail = s.map some := rfl
    rw [htail] at hrest
    have hrem1_val : toNat rem1 = 4 * toNat rem + (if b1 then 2 else 0) + (if b0 then 1 else 0) := by
      cases b1 <;> cases b0 <;> simp [rem1, toNat] <;> ring
    have ht1_val : toNat t1 = 4 * toNat s + 1 := by
      simp [t1, toNat]; ring
    have hsub_len : sub.1.length = max rem1.length t1.length := (subBits_spec rem1 t1 false).1
    have hrem1_len : rem1.length = rem.length + 2 := rfl
    have ht1_len : t1.length = s.length + 2 := rfl
    set pref' := 4 * pref + (if b1 then 2 else 0) + (if b0 then 1 else 0)
    cases hbr : sub.2 with
    | false =>
      have hge : toNat t1 ≤ toNat rem1 := by
        by_contra hlt
        have h1 := (subBits_borrow_iff rem1 t1).2 (by omega)
        rw [h1] at hbr; cases hbr
      have hdiff_val : toNat sub.1 = toNat rem1 - toNat t1 := subBits_val_of_false rem1 t1 hbr
      have hdrain := sqrt_drainRem rest (some true :: s.map some) (rem1.reverse.map some) (sub.1.reverse.map some)
      obtain ⟨ts, hts_le, hstrip⟩ := sqrt_stripDiff rest (some true :: s.map some) sub.1.reverse
      have hrev := sqrt_revDiff rest (some true :: s.map some) ((stripFalse sub.1.reverse).map some) []
      simp only [List.append_nil] at hrev
      have hnew_rem : ((stripFalse sub.1.reverse).map some).reverse = (encodeNat (toNat sub.1)).map some := by
        rw [← List.map_reverse, stripFalse_reverse_eq_encodeNat, List.reverse_reverse]
      rw [hnew_rem] at hrev
      have hs1_val : toNat (true :: s) = 2 * toNat s + 1 := by simp [toNat]
      have hstep_arith := sqrt_step_true (s := toNat s) (rem := toNat rem)
        (b1 := if b1 then 1 else 0) (b0 := if b0 then 1 else 0)
        (by cases b1 <;> decide) (by cases b0 <;> decide) hle
        (by rw [ht1_val, hrem1_val] at hge; cases b1 <;> cases b0 <;> simp at hge ⊢ <;> omega)
      have heq' : toNat (true :: s) * toNat (true :: s) + toNat (encodeNat (toNat sub.1)) = pref' := by
        rw [hs1_val, toNat_encodeNat, hdiff_val, hrem1_val, ht1_val]
        cases b1 <;> cases b0 <;> simp [pref'] at hstep_arith ⊢ <;> omega
      have hle' : toNat (encodeNat (toNat sub.1)) ≤ 2 * toNat (true :: s) := by
        rw [toNat_encodeNat, hs1_val, hdiff_val, hrem1_val, ht1_val]
        cases b1 <;> cases b0 <;> simp at hstep_arith ⊢ <;> omega
      have hrem_lt_pow : toNat sub.1 < 2 ^ ((true :: s).length + 1) := by
        have h1 : toNat (true :: s) < 2 ^ (true :: s).length := toNat_lt_two_pow _
        rw [pow_succ]
        rw [toNat_encodeNat] at hle'
        omega
      have hlen' : (encodeNat (toNat sub.1)).length ≤ (true :: s).length + 1 :=
        encodeNat_length_le_of_lt_two_pow hrem_lt_pow
      obtain ⟨s', rem', t_rest, heqf, hlef, hslenf, hremlenf, htle, hreach_rest⟩ :=
        ih (true :: s) (encodeNat (toNat sub.1)) pref' heq' hle' hlen'
      rw [hbr] at hsub hrest
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hrest
      have h1 := reach_step_trans houter hsub
      have h2 := reach_trans h1 hrest
      have h3 := reach_trans h2 hdrain
      have h4 := reach_trans h3 hstrip
      have h5 := reach_trans h4 hrev
      have h6 := reach_trans h5 hreach_rest
      have hM : (true :: s).length + ps.length = s.length + (ps.length + 1) := by simp; omega
      refine ⟨s', rem', _, heqf, hlef, by simp only [List.length_cons] at hslenf ⊢; omega,
        by simp only [List.length_cons] at hremlenf ⊢; omega, ?_, h6⟩
      have hstrip_len : (stripFalse sub.1.reverse).length ≤ sub.1.length := by
        have := (eq_replicate_false_append_stripFalse sub.1.reverse).choose_spec
        have hlen_eq := congrArg List.length this
        simp only [List.length_append, List.length_replicate, List.length_reverse] at hlen_eq
        omega
      simp only [List.length_map, List.length_reverse, List.length_cons] at hts_le htle hM ⊢
      have hmul : ps.length * (10 * (s.length + 1 + ps.length) + 30) =
          ps.length * (10 * (s.length + (ps.length + 1)) + 30) := by
        congr 2; omega
      rw [hmul] at htle
      have hdist : (ps.length + 1) * (10 * (s.length + (ps.length + 1)) + 30) =
          ps.length * (10 * (s.length + (ps.length + 1)) + 30) +
            (10 * (s.length + (ps.length + 1)) + 30) := by ring
      omega
    | true =>
      have hlt : toNat rem1 < toNat t1 := (subBits_borrow_iff rem1 t1).1 hbr
      have hdrain := sqrt_drainDiff rest (some false :: s.map some) (rem1.reverse.map some) (sub.1.reverse.map some)
      obtain ⟨ts, hts_le, hstrip⟩ := sqrt_stripRemCopy rest (some false :: s.map some) rem1.reverse
      have hrev := sqrt_revRemCopy rest (some false :: s.map some) ((stripFalse rem1.reverse).map some) []
      simp only [List.append_nil] at hrev
      have hnew_rem : ((stripFalse rem1.reverse).map some).reverse = (encodeNat (toNat rem1)).map some := by
        rw [← List.map_reverse, stripFalse_reverse_eq_encodeNat, List.reverse_reverse]
      rw [hnew_rem] at hrev
      have hs0_val : toNat (false :: s) = 2 * toNat s := by simp [toNat]
      have hstep_arith := sqrt_step_false (s := toNat s) (rem := toNat rem)
        (b1 := if b1 then 1 else 0) (b0 := if b0 then 1 else 0)
        (by rw [ht1_val, hrem1_val] at hlt; cases b1 <;> cases b0 <;> simp at hlt ⊢ <;> omega)
      have heq' : toNat (false :: s) * toNat (false :: s) + toNat (encodeNat (toNat rem1)) = pref' := by
        rw [hs0_val, toNat_encodeNat, hrem1_val]
        cases b1 <;> cases b0 <;> simp [pref'] at hstep_arith ⊢ <;> omega
      have hle' : toNat (encodeNat (toNat rem1)) ≤ 2 * toNat (false :: s) := by
        rw [toNat_encodeNat, hs0_val, hrem1_val]
        cases b1 <;> cases b0 <;> simp at hstep_arith ⊢ <;> omega
      have hrem_lt_pow : toNat rem1 < 2 ^ ((false :: s).length + 1) := by
        have h1 : toNat (false :: s) < 2 ^ (false :: s).length := toNat_lt_two_pow _
        rw [pow_succ]
        rw [toNat_encodeNat] at hle'
        omega
      have hlen' : (encodeNat (toNat rem1)).length ≤ (false :: s).length + 1 :=
        encodeNat_length_le_of_lt_two_pow hrem_lt_pow
      obtain ⟨s', rem', t_rest, heqf, hlef, hslenf, hremlenf, htle, hreach_rest⟩ :=
        ih (false :: s) (encodeNat (toNat rem1)) pref' heq' hle' hlen'
      rw [hbr] at hsub hrest
      simp only [↓reduceIte, Bool.not_true] at hrest
      have h1 := reach_step_trans houter hsub
      have h2 := reach_trans h1 hrest
      have h3 := reach_trans h2 hdrain
      have h4 := reach_trans h3 hstrip
      have h5 := reach_trans h4 hrev
      have h6 := reach_trans h5 hreach_rest
      have hstrip_len : (stripFalse rem1.reverse).length ≤ rem1.length := by
        have := (eq_replicate_false_append_stripFalse rem1.reverse).choose_spec
        have hlen_eq := congrArg List.length this
        simp only [List.length_append, List.length_replicate, List.length_reverse] at hlen_eq
        omega
      refine ⟨s', rem', _, heqf, hlef, by simp only [List.length_cons] at hslenf ⊢; omega,
        by simp only [List.length_cons] at hremlenf ⊢; omega, ?_, h6⟩
      simp only [List.length_map, List.length_reverse, List.length_cons] at hts_le htle ⊢
      have hmul : ps.length * (10 * (s.length + 1 + ps.length) + 30) =
          ps.length * (10 * (s.length + (ps.length + 1)) + 30) := by
        congr 2; omega
      rw [hmul] at htle
      have hdist : (ps.length + 1) * (10 * (s.length + (ps.length + 1)) + 30) =
          ps.length * (10 * (s.length + (ps.length + 1)) + 30) +
            (10 * (s.length + (ps.length + 1)) + 30) := by ring
      omega

def toPairs : List Bool → List (Bool × Bool)
  | b1 :: b0 :: rest => (b1, b0) :: toPairs rest
  | _ => []

lemma toPairs_flatMap (l : List Bool) (heven : l.length % 2 = 0) :
    (toPairs l).flatMap (fun p => [p.1, p.2]) = l ∧ 2 * (toPairs l).length = l.length := by
  match l with
  | [] => simp [toPairs]
  | [b] => simp at heven
  | b1 :: b0 :: rest =>
    have hrest : rest.length % 2 = 0 := by simp at heven; omega
    have ⟨h1, h2⟩ := toPairs_flatMap rest hrest
    refine ⟨by simp [toPairs, h1], by simp [toPairs]; omega⟩

lemma toPairs_foldl (l : List Bool) (heven : l.length % 2 = 0) (pref : ℕ) :
    (toPairs l).foldl (fun acc p => 4 * acc + (if p.1 then 2 else 0) + (if p.2 then 1 else 0)) pref =
      2 ^ l.length * pref + toNat l.reverse := by
  match l with
  | [] => simp [toPairs, toNat]
  | [b] => simp at heven
  | b1 :: b0 :: rest =>
    have hrest : rest.length % 2 = 0 := by simp at heven; omega
    have ih := toPairs_foldl rest hrest (4 * pref + (if b1 then 2 else 0) + (if b0 then 1 else 0))
    simp only [toPairs, List.foldl_cons, ih]
    have hrev : (b1 :: b0 :: rest).reverse = rest.reverse ++ [b0, b1] := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev, toNat_append]
    simp only [List.length_reverse, List.length_cons, pow_succ, toNat]
    cases b1 <;> cases b0 <;> simp <;> ring

def sqrtRemFn (z : ℕ) : ℕ × ℕ :=
  (Nat.sqrt z, z - Nat.sqrt z * Nat.sqrt z)

noncomputable def sqrtRemTM : TM2ComputableInPolyTime ebNat ebPair sqrtRemFn where
  tm := sqrtFinTM
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl (Option Bool)
  time := Polynomial.C 12 * Polynomial.X ^ 2 + Polynomial.C 60 * Polynomial.X + Polynomial.C 60
  outputsFun z := by
    unfold TM2OutputsInTime
    have hinit : initList sqrtFinTM ((ebNat z).map (Equiv.refl (Option Bool)).symm) =
        ⟨some .rev, (none, none, false), mkSqrtStk (ebNat z) [] [] [] [] [] [] []⟩ :=
      (congrArg (initList sqrtFinTM) (List.map_id (ebNat z))).trans
        (by unfold initList; congr 1; funext k; cases k <;> rfl)
    have hhalt : haltList sqrtFinTM ((ebPair (sqrtRemFn z)).map (Equiv.refl (Option Bool)).symm) =
        ⟨none, (none, none, false), mkSqrtStk [] [] [] [] [] [] [] (ebPair (sqrtRemFn z))⟩ :=
      (congrArg (haltList sqrtFinTM) (List.map_id (ebPair (sqrtRemFn z)))).trans
        (by unfold haltList; congr 1; funext k; cases k <;> rfl)
    change EvalsToInTime sqrtFinTM.step
      (initList sqrtFinTM ((ebNat z).map (Equiv.refl (Option Bool)).symm))
      (some (haltList sqrtFinTM ((ebPair (sqrtRemFn z)).map (Equiv.refl (Option Bool)).symm))) _
    rw [hinit, hhalt]
    apply reach_exists_to_inTime
    have h1 := sqrt_rev (ebNat z) [] false
    simp only [List.append_nil, Bool.xor_false] at h1
    set l0 : List Bool := if (encodeNat z).length % 2 == 1 then false :: (encodeNat z).reverse else (encodeNat z).reverse
    have hl0_map : (if (ebNat z).length % 2 == 1 then some false :: (ebNat z).reverse else (ebNat z).reverse) =
        l0.map some := by
      simp only [ebNat, List.length_map, ← List.map_reverse, l0]
      split_ifs <;> rfl
    rw [hl0_map] at h1
    have hl0_even : l0.length % 2 = 0 := by
      simp only [l0]; split_ifs with h
      · simp at h ⊢; omega
      · simp at h ⊢; omega
    have hl0_len : l0.length ≤ (encodeNat z).length + 1 := by
      simp only [l0]; split_ifs <;> simp
    have hl0_val : toNat l0.reverse = z := by
      simp only [l0]; split_ifs
      · simp only [List.reverse_cons, List.reverse_reverse, toNat_append, toNat,
          Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero, toNat_encodeNat]
      · rw [List.reverse_reverse, toNat_encodeNat]
    have ⟨hflat, hplen⟩ := toPairs_flatMap l0 hl0_even
    have hfold := toPairs_foldl l0 hl0_even 0
    simp only [Nat.mul_zero, Nat.zero_add, hl0_val] at hfold
    obtain ⟨s', rem', t_loop, heq, hle, hslen, hremlen, ht_loop, hloop⟩ :=
      sqrt_outer_loop (toPairs l0) [] [] 0 (by simp [toNat]) (by simp [toNat]) (by simp)
    rw [hflat] at hloop; rw [hfold] at heq
    have ⟨hs_eq, hrem_eq⟩ := sqrt_unique heq hle
    have hdone : sqrtFinTM.step
        ⟨some .outer, (none, none, false), mkSqrtStk [] [] (s'.map some) (rem'.map some) [] [] [] []⟩ =
        some ⟨some .outRevRem, (none, none, false), mkSqrtStk [] [] (s'.map some) (rem'.map some) [] [] [] []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .outer) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    have ho1 := sqrt_outRevRem (s'.map some) (rem'.map some) []
    simp only [List.append_nil, ← List.map_reverse] at ho1
    obtain ⟨t_sr, ht_sr, ho2⟩ := sqrt_outStripRem (s'.map some) rem'.reverse
    have ho3 := sqrt_outEmitRem (s'.map some) ((stripFalse rem'.reverse).map some) []
    simp only [List.append_nil, ← List.map_reverse, stripFalse_reverse_eq_encodeNat,
      List.reverse_reverse, hrem_eq] at ho3
    have ho4 := sqrt_outRevS (s'.map some) [] (none :: (encodeNat (z - Nat.sqrt z * Nat.sqrt z)).map some)
    simp only [List.append_nil, ← List.map_reverse] at ho4
    obtain ⟨t_ss, ht_ss, ho5⟩ := sqrt_outStripS s'.reverse (none :: (encodeNat (z - Nat.sqrt z * Nat.sqrt z)).map some)
    have ho6 := sqrt_outEmitS ((stripFalse s'.reverse).map some) (none :: (encodeNat (z - Nat.sqrt z * Nat.sqrt z)).map some)
    simp only [← List.map_reverse, stripFalse_reverse_eq_encodeNat, List.reverse_reverse, hs_eq] at ho6
    have hall := reach_trans h1 (reach_trans hloop (reach_step_trans hdone
      (reach_trans ho1 (reach_trans ho2 (reach_trans ho3 (reach_trans ho4 (reach_trans ho5 ho6)))))))
    have hpair_eq : (encodeNat (Nat.sqrt z)).map some ++ none :: (encodeNat (z - Nat.sqrt z * Nat.sqrt z)).map some =
        ebPair (sqrtRemFn z) := by
      simp [ebPair, ebNat, sqrtRemFn]
    rw [hpair_eq] at hall
    refine ⟨_, ?_, hall⟩
    ·
      have hsr_len : (stripFalse rem'.reverse).length ≤ rem'.length := by
        have := (eq_replicate_false_append_stripFalse rem'.reverse).choose_spec
        have hlen_eq := congrArg List.length this
        simp only [List.length_append, List.length_replicate, List.length_reverse] at hlen_eq
        omega
      have hss_len : (stripFalse s'.reverse).length ≤ s'.length := by
        have := (eq_replicate_false_append_stripFalse s'.reverse).choose_spec
        have hlen_eq := congrArg List.length this
        simp only [List.length_append, List.length_replicate, List.length_reverse] at hlen_eq
        omega
      simp only [List.length_nil, Nat.zero_add, List.length_map, List.length_reverse,
        ebNat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] at ht_loop hslen hremlen ht_sr ht_ss ⊢
      set L := (encodeNat z).length
      have hM : (toPairs l0).length ≤ L := by omega
      have hquad : (toPairs l0).length * (10 * (toPairs l0).length + 30) ≤ 10 * L ^ 2 + 30 * L := by
        nlinarith
      nlinarith

/-! ## Section 5: Stage 2 (`unpairFinishTM`) -/

inductive UnpK
  | inp | s | rem | sCopy | remCopy | diffRev | out
  deriving DecidableEq

instance : Fintype UnpK :=
  ⟨⟨([.inp, .s, .rem, .sCopy, .remCopy, .diffRev, .out] : List UnpK), by decide⟩,
    fun k => by cases k <;> simp⟩

inductive UnpΛ
  | splitS | revS | splitR | revR | subLoop
  | ltDrainDiff | ltEmitS | ltEmitR
  | geDrainRem | geStripDiff | geEmitDiff | geEmitS
  deriving DecidableEq

instance : Fintype UnpΛ :=
  ⟨⟨([.splitS, .revS, .splitR, .revR, .subLoop,
     .ltDrainDiff, .ltEmitS, .ltEmitR,
     .geDrainRem, .geStripDiff, .geEmitDiff, .geEmitS] : List UnpΛ), by decide⟩,
    fun l => by cases l <;> simp⟩

def mkUnpStk (inp s rem sCopy remCopy diffRev out : List (Option Bool)) :
    UnpK → List (Option Bool)
  | .inp => inp | .s => s | .rem => rem
  | .sCopy => sCopy | .remCopy => remCopy | .diffRev => diffRev | .out => out

def unpFinTM : FinTM2 where
  K := UnpK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Option Bool
  Λ := UnpΛ
  main := .splitS
  ΛFin := inferInstance
  σ := Sqrtσ
  initialState := (none, none, false)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m
    | .splitS =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => match st.1 with | some (some _) => true | _ => false)
          (.push .sCopy (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitS))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revS))))
    | .revS =>
      .pop .sCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .s (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revS))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitR))))
    | .splitR =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .remCopy (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitR))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revR))))
    | .revR =>
      .pop .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .rem (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revR))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .subLoop))))
    | .subLoop =>
      .pop .rem (fun st o => (o, st.2.1, st.2.2))
        (.pop .s (fun st o => (st.1, o, st.2.2))
          (.branch (fun st => st.1.isNone && st.2.1.isNone)
            (.branch (fun st => st.2.2)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltDrainDiff)))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .geDrainRem))))
            (.branch (fun st => st.1.isSome)
              (.push .remCopy (fun st => st.1.getD none)
                (.branch (fun st => st.2.1.isSome)
                  (.push .sCopy (fun st => st.2.1.getD none)
                    (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                      (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                        (.goto (fun _ => .subLoop)))))
                  (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                    (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                      (.goto (fun _ => .subLoop))))))
              (.branch (fun st => st.2.1.isSome)
                (.push .sCopy (fun st => st.2.1.getD none)
                  (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                    (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                      (.goto (fun _ => .subLoop)))))
                (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                  (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                    (.goto (fun _ => .subLoop))))))))
    | .ltDrainDiff =>
      .pop .diffRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltDrainDiff)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitS))))
    | .ltEmitS =>
      .pop .sCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitS))))
          (.push .out (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitR)))))
    | .ltEmitR =>
      .pop .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitR))))
          .halt)
    | .geDrainRem =>
      .pop .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .geDrainRem)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .geStripDiff))))
    | .geStripDiff =>
      .peek .diffRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1 == some (some false))
          (.pop .diffRev (fun _ _ => (none, none, false)) (.goto (fun _ => .geStripDiff)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitDiff))))
    | .geEmitDiff =>
      .pop .diffRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitDiff))))
          (.push .out (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitS)))))
    | .geEmitS =>
      .pop .sCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitS))))
          .halt)

lemma unp_splitS (l : List Bool) (rest acc : List (Option Bool)) :
    Reach unpFinTM (l.length + 1)
      ⟨some .splitS, (none, none, false), mkUnpStk (l.map some ++ none :: rest) [] [] acc [] [] []⟩
      ⟨some .revS, (none, none, false), mkUnpStk rest [] [] (l.reverse.map some ++ acc) [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .splitS) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    have hstep : unpFinTM.step
        ⟨some .splitS, (none, none, false), mkUnpStk ((b :: bs).map some ++ none :: rest) [] [] acc [] [] []⟩ =
        some ⟨some .splitS, (none, none, false), mkUnpStk (bs.map some ++ none :: rest) [] [] (some b :: acc) [] [] []⟩ := by
      change some (TM2.stepAux (unpFinTM.m .splitS) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.map_append, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (some b :: acc))

lemma unp_revS (rest l acc : List (Option Bool)) :
    Reach unpFinTM (l.length + 1)
      ⟨some .revS, (none, none, false), mkUnpStk rest acc [] l [] [] []⟩
      ⟨some .splitR, (none, none, false), mkUnpStk rest (l.reverse ++ acc) [] [] [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .revS) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .revS, (none, none, false), mkUnpStk rest acc [] (x :: xs) [] [] []⟩ =
        some ⟨some .revS, (none, none, false), mkUnpStk rest (x :: acc) [] xs [] [] []⟩ := by
      change some (TM2.stepAux (unpFinTM.m .revS) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma unp_splitR (s l acc : List (Option Bool)) :
    Reach unpFinTM (l.length + 1)
      ⟨some .splitR, (none, none, false), mkUnpStk l s [] [] acc [] []⟩
      ⟨some .revR, (none, none, false), mkUnpStk [] s [] [] (l.reverse ++ acc) [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .splitR) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .splitR, (none, none, false), mkUnpStk (x :: xs) s [] [] acc [] []⟩ =
        some ⟨some .splitR, (none, none, false), mkUnpStk xs s [] [] (x :: acc) [] []⟩ := by
      change some (TM2.stepAux (unpFinTM.m .splitR) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma unp_revR (s l acc : List (Option Bool)) :
    Reach unpFinTM (l.length + 1)
      ⟨some .revR, (none, none, false), mkUnpStk [] s acc [] l [] []⟩
      ⟨some .subLoop, (none, none, false), mkUnpStk [] s (l.reverse ++ acc) [] [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .revR) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .revR, (none, none, false), mkUnpStk [] s acc [] (x :: xs) [] []⟩ =
        some ⟨some .revR, (none, none, false), mkUnpStk [] s (x :: acc) [] xs [] []⟩ := by
      change some (TM2.stepAux (unpFinTM.m .revR) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma unp_subLoop (rem t sAcc rAcc dAcc : List Bool) (br : Bool) :
    Reach unpFinTM (max rem.length t.length + 1)
      ⟨some .subLoop, (none, none, br),
        mkUnpStk [] (t.map some) (rem.map some) (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩
      ⟨some (if (subBits rem t br).2 then .ltDrainDiff else .geDrainRem), (none, none, false),
        mkUnpStk [] [] [] ((t.reverse ++ sAcc).map some) ((rem.reverse ++ rAcc).map some)
          (((subBits rem t br).1.reverse ++ dAcc).map some) []⟩ := by
  induction rem generalizing t sAcc rAcc dAcc br with
  | nil =>
    induction t generalizing sAcc rAcc dAcc br with
    | nil =>
      apply reach_step
      cases br <;> {
        change some (TM2.stepAux (unpFinTM.m .subLoop) _ _) = _
        simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update, subBits]; apply cfg_eq; intro k; cases k <;> rfl
      }
    | cons tb ts ih =>
      have hstep : unpFinTM.step
          ⟨some .subLoop, (none, none, br),
            mkUnpStk [] ((tb :: ts).map some) [] (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩ =
          some ⟨some .subLoop, (none, none, tb || br),
            mkUnpStk [] (ts.map some) [] ((tb :: sAcc).map some) (rAcc.map some)
              ((xor tb br :: dAcc).map some) []⟩ := by
        change some (TM2.stepAux (unpFinTM.m .subLoop) _ _) = _
        cases tb <;> cases br <;> {
          simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [subBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using
        reach_step_trans hstep (ih (tb :: sAcc) rAcc (xor tb br :: dAcc) (tb || br))
  | cons rb rs ih =>
    cases t with
    | nil =>
      have hstep : unpFinTM.step
          ⟨some .subLoop, (none, none, br),
            mkUnpStk [] [] ((rb :: rs).map some) (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩ =
          some ⟨some .subLoop, (none, none, !rb && br),
            mkUnpStk [] [] (rs.map some) (sAcc.map some) ((rb :: rAcc).map some)
              ((xor rb br :: dAcc).map some) []⟩ := by
        change some (TM2.stepAux (unpFinTM.m .subLoop) _ _) = _
        cases rb <;> cases br <;> {
          simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [subBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using
        reach_step_trans hstep (ih [] sAcc (rb :: rAcc) (xor rb br :: dAcc) (!rb && br))
    | cons tb ts =>
      have hstep : unpFinTM.step
          ⟨some .subLoop, (none, none, br),
            mkUnpStk [] ((tb :: ts).map some) ((rb :: rs).map some)
              (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩ =
          some ⟨some .subLoop, (none, none, (!rb && (tb || br)) || (tb && br)),
            mkUnpStk [] (ts.map some) (rs.map some)
              ((tb :: sAcc).map some) ((rb :: rAcc).map some)
              ((xor rb (xor tb br) :: dAcc).map some) []⟩ := by
        change some (TM2.stepAux (unpFinTM.m .subLoop) _ _) = _
        cases rb <;> cases tb <;> cases br <;> {
          simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [subBits, List.length_cons, Nat.succ_max_succ, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using
        reach_step_trans hstep
          (ih ts (tb :: sAcc) (rb :: rAcc) (xor rb (xor tb br) :: dAcc) ((!rb && (tb || br)) || (tb && br)))

lemma unp_ltDrainDiff (sc rc dc : List (Option Bool)) :
    Reach unpFinTM (dc.length + 1)
      ⟨some .ltDrainDiff, (none, none, false), mkUnpStk [] [] [] sc rc dc []⟩
      ⟨some .ltEmitS, (none, none, false), mkUnpStk [] [] [] sc rc [] []⟩ := by
  induction dc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .ltDrainDiff) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .ltDrainDiff, (none, none, false), mkUnpStk [] [] [] sc rc (x :: xs) []⟩ =
        some ⟨some .ltDrainDiff, (none, none, false), mkUnpStk [] [] [] sc rc xs []⟩ := by
      change some (TM2.stepAux (unpFinTM.m .ltDrainDiff) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep ih

lemma unp_ltEmitS (sc rc acc : List (Option Bool)) :
    Reach unpFinTM (sc.length + 1)
      ⟨some .ltEmitS, (none, none, false), mkUnpStk [] [] [] sc rc [] acc⟩
      ⟨some .ltEmitR, (none, none, false), mkUnpStk [] [] [] [] rc [] (none :: (sc.reverse ++ acc))⟩ := by
  induction sc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .ltEmitS) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .ltEmitS, (none, none, false), mkUnpStk [] [] [] (x :: xs) rc [] acc⟩ =
        some ⟨some .ltEmitS, (none, none, false), mkUnpStk [] [] [] xs rc [] (x :: acc)⟩ := by
      change some (TM2.stepAux (unpFinTM.m .ltEmitS) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma unp_ltEmitR (rc acc : List (Option Bool)) :
    Reach unpFinTM (rc.length + 1)
      ⟨some .ltEmitR, (none, none, false), mkUnpStk [] [] [] [] rc [] acc⟩
      ⟨none, (none, none, false), mkUnpStk [] [] [] [] [] [] (rc.reverse ++ acc)⟩ := by
  induction rc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .ltEmitR) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .ltEmitR, (none, none, false), mkUnpStk [] [] [] [] (x :: xs) [] acc⟩ =
        some ⟨some .ltEmitR, (none, none, false), mkUnpStk [] [] [] [] xs [] (x :: acc)⟩ := by
      change some (TM2.stepAux (unpFinTM.m .ltEmitR) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma unp_geDrainRem (sc rc dc : List (Option Bool)) :
    Reach unpFinTM (rc.length + 1)
      ⟨some .geDrainRem, (none, none, false), mkUnpStk [] [] [] sc rc dc []⟩
      ⟨some .geStripDiff, (none, none, false), mkUnpStk [] [] [] sc [] dc []⟩ := by
  induction rc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .geDrainRem) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .geDrainRem, (none, none, false), mkUnpStk [] [] [] sc (x :: xs) dc []⟩ =
        some ⟨some .geDrainRem, (none, none, false), mkUnpStk [] [] [] sc xs dc []⟩ := by
      change some (TM2.stepAux (unpFinTM.m .geDrainRem) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep ih

lemma unp_geStripDiff (sc : List (Option Bool)) (d : List Bool) :
    ∃ t ≤ d.length + 1,
      Reach unpFinTM t
        ⟨some .geStripDiff, (none, none, false), mkUnpStk [] [] [] sc [] (d.map some) []⟩
        ⟨some .geEmitDiff, (none, none, false), mkUnpStk [] [] [] sc [] ((stripFalse d).map some) []⟩ := by
  induction d with
  | nil =>
    refine ⟨1, by omega, reach_step ?_⟩
    change some (TM2.stepAux (unpFinTM.m .geStripDiff) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hstep : unpFinTM.step ⟨some .geStripDiff, (none, none, false),
          mkUnpStk [] [] [] sc [] ((false :: bs).map some) []⟩ =
          some ⟨some .geStripDiff, (none, none, false),
            mkUnpStk [] [] [] sc [] (bs.map some) []⟩ := by
        change some (TM2.stepAux (unpFinTM.m .geStripDiff) _ _) = _
        simp [unpFinTM, TM2.stepAux, mkUnpStk]; apply cfg_eq; intro k; cases k <;> rfl
      rcases ih with ⟨t, ht, hr⟩
      exact ⟨1 + t, by simp; omega, reach_step_trans hstep hr⟩
    | true =>
      refine ⟨1, by simp, reach_step ?_⟩
      change some (TM2.stepAux (unpFinTM.m .geStripDiff) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl

lemma unp_geEmitDiff (sc dc acc : List (Option Bool)) :
    Reach unpFinTM (dc.length + 1)
      ⟨some .geEmitDiff, (none, none, false), mkUnpStk [] [] [] sc [] dc acc⟩
      ⟨some .geEmitS, (none, none, false), mkUnpStk [] [] [] sc [] [] (none :: (dc.reverse ++ acc))⟩ := by
  induction dc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .geEmitDiff) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .geEmitDiff, (none, none, false), mkUnpStk [] [] [] sc [] (x :: xs) acc⟩ =
        some ⟨some .geEmitDiff, (none, none, false), mkUnpStk [] [] [] sc [] xs (x :: acc)⟩ := by
      change some (TM2.stepAux (unpFinTM.m .geEmitDiff) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma unp_geEmitS (sc acc : List (Option Bool)) :
    Reach unpFinTM (sc.length + 1)
      ⟨some .geEmitS, (none, none, false), mkUnpStk [] [] [] sc [] [] acc⟩
      ⟨none, (none, none, false), mkUnpStk [] [] [] [] [] [] (sc.reverse ++ acc)⟩ := by
  induction sc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .geEmitS) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .geEmitS, (none, none, false), mkUnpStk [] [] [] (x :: xs) [] [] acc⟩ =
        some ⟨some .geEmitS, (none, none, false), mkUnpStk [] [] [] xs [] [] (x :: acc)⟩ := by
      change some (TM2.stepAux (unpFinTM.m .geEmitS) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

def unpairFinishFn (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 < p.1 then (p.2, p.1) else (p.1, p.2 - p.1)

noncomputable def unpairFinishTM : TM2ComputableInPolyTime ebPair ebPair unpairFinishFn where
  tm := unpFinTM
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl (Option Bool)
  time := Polynomial.C 12 * Polynomial.X + Polynomial.C 20
  outputsFun p := by
    rcases p with ⟨s, rem⟩
    unfold TM2OutputsInTime
    have hinit : initList unpFinTM ((ebPair (s, rem)).map (Equiv.refl (Option Bool)).symm) =
        ⟨some .splitS, (none, none, false), mkUnpStk (ebPair (s, rem)) [] [] [] [] [] []⟩ :=
      (congrArg (initList unpFinTM) (List.map_id (ebPair (s, rem)))).trans
        (by unfold initList; congr 1; funext k; cases k <;> rfl)
    have hhalt : haltList unpFinTM ((ebPair (unpairFinishFn (s, rem))).map (Equiv.refl (Option Bool)).symm) =
        ⟨none, (none, none, false), mkUnpStk [] [] [] [] [] [] (ebPair (unpairFinishFn (s, rem)))⟩ :=
      (congrArg (haltList unpFinTM) (List.map_id (ebPair (unpairFinishFn (s, rem))))).trans
        (by unfold haltList; congr 1; funext k; cases k <;> rfl)
    change EvalsToInTime unpFinTM.step
      (initList unpFinTM ((ebPair (s, rem)).map (Equiv.refl (Option Bool)).symm))
      (some (haltList unpFinTM ((ebPair (unpairFinishFn (s, rem))).map (Equiv.refl (Option Bool)).symm))) _
    rw [hinit, hhalt]
    apply reach_exists_to_inTime
    have hpair_in : ebPair (s, rem) = (encodeNat s).map some ++ none :: (encodeNat rem).map some := by
      simp [ebPair, ebNat]
    rw [hpair_in]
    have h1 := unp_splitS (encodeNat s) ((encodeNat rem).map some) []
    simp only [List.append_nil] at h1
    have h2 := unp_revS ((encodeNat rem).map some) ((encodeNat s).reverse.map some) []
    simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h2
    have h3 := unp_splitR ((encodeNat s).map some) ((encodeNat rem).map some) []
    simp only [List.append_nil] at h3
    have h4 := unp_revR ((encodeNat s).map some) ((encodeNat rem).map some).reverse []
    simp only [List.append_nil, List.reverse_reverse] at h4
    have h5 := unp_subLoop (encodeNat rem) (encodeNat s) [] [] [] false
    simp only [List.append_nil] at h5
    set sub := subBits (encodeNat rem) (encodeNat s) false
    have hsub_len : sub.1.length = max (encodeNat rem).length (encodeNat s).length :=
      (subBits_spec (encodeNat rem) (encodeNat s) false).1
    have hlen_inp : (ebPair (s, rem)).length = (encodeNat s).length + 1 + (encodeNat rem).length := by
      simp [ebPair, ebNat]; omega
    cases hbr : sub.2 with
    | true =>
      have hlt : rem < s := by
        have := (subBits_borrow_iff (encodeNat rem) (encodeNat s)).1 hbr
        simpa [toNat_encodeNat] using this
      rw [hbr] at h5
      simp only [↓reduceIte] at h5
      have h6 := unp_ltDrainDiff ((encodeNat s).reverse.map some) ((encodeNat rem).reverse.map some) (sub.1.reverse.map some)
      have h7 := unp_ltEmitS ((encodeNat s).reverse.map some) ((encodeNat rem).reverse.map some) []
      simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h7
      have h8 := unp_ltEmitR ((encodeNat rem).reverse.map some) (none :: (encodeNat s).map some)
      simp only [← List.map_reverse, List.reverse_reverse] at h8
      have hall := reach_trans h1 (reach_trans h2 (reach_trans h3 (reach_trans h4
        (reach_trans h5 (reach_trans h6 (reach_trans h7 h8))))))
      have hout : (encodeNat rem).map some ++ none :: (encodeNat s).map some = ebPair (unpairFinishFn (s, rem)) := by
        simp [unpairFinishFn, hlt, ebPair, ebNat]
      rw [hout] at hall
      refine ⟨_, ?_, hall⟩
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        List.length_append, List.length_cons, List.length_map, List.length_reverse]
      omega
    | false =>
      have hge : ¬ (rem < s) := by
        intro hlt
        have h1' := (subBits_borrow_iff (encodeNat rem) (encodeNat s)).2 (by simpa [toNat_encodeNat] using hlt)
        rw [h1'] at hbr; cases hbr
      have hval : toNat sub.1 = rem - s := by
        simpa [toNat_encodeNat] using subBits_val_of_false (encodeNat rem) (encodeNat s) hbr
      rw [hbr] at h5
      simp only [Bool.false_eq_true, ↓reduceIte] at h5
      have h6 := unp_geDrainRem ((encodeNat s).reverse.map some) ((encodeNat rem).reverse.map some) (sub.1.reverse.map some)
      obtain ⟨ts, hts_le, h7⟩ := unp_geStripDiff ((encodeNat s).reverse.map some) sub.1.reverse
      have h8 := unp_geEmitDiff ((encodeNat s).reverse.map some) ((stripFalse sub.1.reverse).map some) []
      simp only [List.append_nil, ← List.map_reverse, stripFalse_reverse_eq_encodeNat, List.reverse_reverse, hval] at h8
      have h9 := unp_geEmitS ((encodeNat s).reverse.map some) (none :: (encodeNat (rem - s)).map some)
      simp only [← List.map_reverse, List.reverse_reverse] at h9
      have hall := reach_trans h1 (reach_trans h2 (reach_trans h3 (reach_trans h4
        (reach_trans h5 (reach_trans h6 (reach_trans h7 (reach_trans h8 h9)))))))
      have hout : (encodeNat s).map some ++ none :: (encodeNat (rem - s)).map some = ebPair (unpairFinishFn (s, rem)) := by
        simp [unpairFinishFn, hge, ebPair, ebNat]
      rw [hout] at hall
      refine ⟨_, ?_, hall⟩
      have hst_len : (stripFalse sub.1.reverse).length ≤ sub.1.length := by
        have := (eq_replicate_false_append_stripFalse sub.1.reverse).choose_spec
        have hlen_eq := congrArg List.length this
        simp only [List.length_append, List.length_replicate, List.length_reverse] at hlen_eq
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        List.length_append, List.length_cons, List.length_map, List.length_reverse] at hts_le ⊢
      omega

/-! ## Section 7: Stage 4 (`pairBranchTM`) -/

lemma addBits_nil_false (l : List Bool) : addBits l [] false = l := by
  induction l with
  | nil => simp [addBits]
  | cons b bs ih => simp [addBits, ih]

lemma addBits_nil_true_last :
    ∀ (l : List Bool), (l = [] ∨ l.getLast? = some true) →
      (addBits l [] true).getLast? = some true := by
  intro l
  induction l with
  | nil => intro _; simp [addBits]
  | cons b bs ih =>
    intro h
    cases bs with
    | nil =>
      rcases h with h | h
      · cases h
      · simp at h; subst h; simp [addBits]
    | cons b2 bs2 =>
      have hrest : (b2 :: bs2) = [] ∨ (b2 :: bs2).getLast? = some true := by
        rcases h with h | h
        · cases h
        · right; simpa using h
      cases b with
      | false =>
        simp only [addBits, Bool.false_xor, Bool.false_and, addBits_nil_false]
        rcases hrest with h0 | h1
        · cases h0
        · simpa using h1
      | true =>
        have hstep : addBits (true :: b2 :: bs2) [] true = false :: addBits (b2 :: bs2) [] true := by
          rw [addBits]; rfl
        rw [hstep]
        have hih := ih hrest
        have hne : addBits (b2 :: bs2) [] true ≠ [] := by
          intro heq; rw [heq] at hih; cases hih
        rw [List.getLast?_cons_of_ne_nil hne]; exact hih

lemma addBits_encodeNat_inc (n : ℕ) :
    addBits (encodeNat n) [] true = encodeNat (n + 1) := by
  have hsf := stripFalse_reverse_eq_encodeNat (encodeNat n).reverse
  rw [List.reverse_reverse, toNat_encodeNat] at hsf
  have hlast_n : encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
    rcases stripFalse_head_or_nil (encodeNat n).reverse with h0 | h1
    · left; rw [← hsf, h0]; rfl
    · right; rw [← hsf, List.getLast?_reverse]; exact h1
  have hlast := addBits_nil_true_last (encodeNat n) hlast_n
  have heq := encodeNat_toNat_of_last_true (addBits (encodeNat n) [] true) (Or.inr hlast)
  have hval := (addBits_spec (encodeNat n) [] true).1
  simp only [toNat_encodeNat, toNat, Nat.add_zero, ↓reduceIte] at hval
  rw [hval] at heq
  exact heq.symm

inductive PBK
  | inp | xStk | rStk | xCopy | rCopy | tmp | out
  deriving DecidableEq

instance : Fintype PBK :=
  ⟨⟨([.inp, .xStk, .rStk, .xCopy, .rCopy, .tmp, .out] : List PBK), by decide⟩,
    fun k => by cases k <;> simp⟩

inductive PBΛ
  | splitX | revX | splitR | revR | cmpLoop
  | ltEmitX | ltCopyR | ltRevR | ltEmitR2
  | geEmitR | geRevX | geInc | geEmitInc | geEmitX
  deriving DecidableEq

instance : Fintype PBΛ :=
  ⟨⟨([.splitX, .revX, .splitR, .revR, .cmpLoop,
      .ltEmitX, .ltCopyR, .ltRevR, .ltEmitR2,
      .geEmitR, .geRevX, .geInc, .geEmitInc, .geEmitX] : List PBΛ), by decide⟩,
    fun l => by cases l <;> simp⟩

def mkPBStk (inp xStk rStk xCopy rCopy tmp out : List (Option Bool)) :
    PBK → List (Option Bool)
  | .inp => inp | .xStk => xStk | .rStk => rStk
  | .xCopy => xCopy | .rCopy => rCopy | .tmp => tmp | .out => out

def pbFinTM : FinTM2 where
  K := PBK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Option Bool
  Λ := PBΛ
  main := .splitX
  ΛFin := inferInstance
  σ := Sqrtσ
  initialState := (none, none, false)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m
    | .splitX =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => match st.1 with | some (some _) => true | _ => false)
          (.push .xCopy (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitX))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revX))))
    | .revX =>
      .pop .xCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .xStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revX))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitR))))
    | .splitR =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .rCopy (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitR))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revR))))
    | .revR =>
      .pop .rCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .rStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revR))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .cmpLoop))))
    | .cmpLoop =>
      .pop .xStk (fun st o => (o, st.2.1, st.2.2))
        (.pop .rStk (fun st o => (st.1, o, st.2.2))
          (.branch (fun st => st.1.isNone && st.2.1.isNone)
            (.branch (fun st => st.2.2)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitX)))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitR))))
            (.branch (fun st => st.1.isSome)
              (.push .xCopy (fun st => st.1.getD none)
                (.branch (fun st => st.2.1.isSome)
                  (.push .rCopy (fun st => st.2.1.getD none)
                    (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                      (.goto (fun _ => .cmpLoop))))
                  (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                    (.goto (fun _ => .cmpLoop)))))
              (.branch (fun st => st.2.1.isSome)
                (.push .rCopy (fun st => st.2.1.getD none)
                  (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                    (.goto (fun _ => .cmpLoop))))
                (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                  (.goto (fun _ => .cmpLoop)))))))
    | .ltEmitX =>
      .pop .xCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitX))))
          (.push .out (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltCopyR)))))
    | .ltCopyR =>
      .pop .rCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.push .tmp (fun st => st.1.getD none)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltCopyR)))))
          (.push .out (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltRevR)))))
    | .ltRevR =>
      .pop .tmp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .rCopy (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltRevR))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitR2))))
    | .ltEmitR2 =>
      .pop .rCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitR2))))
          .halt)
    | .geEmitR =>
      .pop .rCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitR))))
          (.push .out (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geRevX)))))
    | .geRevX =>
      .pop .xCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .xStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geRevX))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => .geInc))))
    | .geInc =>
      .pop .xStk (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .xCopy (fun st => st.1.getD none)
            (.push .tmp (fun st => some (xor (optBit st.1) st.2.2))
              (.load (fun st => (none, none, optBit st.1 && st.2.2)) (.goto (fun _ => .geInc)))))
          (.branch (fun st => st.2.2)
            (.push .tmp (fun _ => some true)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitInc))))
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitInc)))))
    | .geEmitInc =>
      .pop .tmp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitInc))))
          (.push .out (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitX)))))
    | .geEmitX =>
      .pop .xCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitX))))
          .halt)

lemma pb_splitX (l : List Bool) (rest acc : List (Option Bool)) :
    Reach pbFinTM (l.length + 1)
      ⟨some .splitX, (none, none, false), mkPBStk (l.map some ++ none :: rest) [] [] acc [] [] []⟩
      ⟨some .revX, (none, none, false), mkPBStk rest [] [] (l.reverse.map some ++ acc) [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .splitX) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    have hstep : pbFinTM.step
        ⟨some .splitX, (none, none, false), mkPBStk ((b :: bs).map some ++ none :: rest) [] [] acc [] [] []⟩ =
        some ⟨some .splitX, (none, none, false), mkPBStk (bs.map some ++ none :: rest) [] [] (some b :: acc) [] [] []⟩ := by
      change some (TM2.stepAux (pbFinTM.m .splitX) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.map_append, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (some b :: acc))

lemma pb_revX (rest l acc : List (Option Bool)) :
    Reach pbFinTM (l.length + 1)
      ⟨some .revX, (none, none, false), mkPBStk rest acc [] l [] [] []⟩
      ⟨some .splitR, (none, none, false), mkPBStk rest (l.reverse ++ acc) [] [] [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .revX) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .revX, (none, none, false), mkPBStk rest acc [] (x :: xs) [] [] []⟩ =
        some ⟨some .revX, (none, none, false), mkPBStk rest (x :: acc) [] xs [] [] []⟩ := by
      change some (TM2.stepAux (pbFinTM.m .revX) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma pb_splitR (xStk l acc : List (Option Bool)) :
    Reach pbFinTM (l.length + 1)
      ⟨some .splitR, (none, none, false), mkPBStk l xStk [] [] acc [] []⟩
      ⟨some .revR, (none, none, false), mkPBStk [] xStk [] [] (l.reverse ++ acc) [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .splitR) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .splitR, (none, none, false), mkPBStk (x :: xs) xStk [] [] acc [] []⟩ =
        some ⟨some .splitR, (none, none, false), mkPBStk xs xStk [] [] (x :: acc) [] []⟩ := by
      change some (TM2.stepAux (pbFinTM.m .splitR) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma pb_revR (xStk l acc : List (Option Bool)) :
    Reach pbFinTM (l.length + 1)
      ⟨some .revR, (none, none, false), mkPBStk [] xStk acc [] l [] []⟩
      ⟨some .cmpLoop, (none, none, false), mkPBStk [] xStk (l.reverse ++ acc) [] [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .revR) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .revR, (none, none, false), mkPBStk [] xStk acc [] (x :: xs) [] []⟩ =
        some ⟨some .revR, (none, none, false), mkPBStk [] xStk (x :: acc) [] xs [] []⟩ := by
      change some (TM2.stepAux (pbFinTM.m .revR) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma pb_cmpLoop (x r xAcc rAcc : List Bool) (br : Bool) :
    Reach pbFinTM (max x.length r.length + 1)
      ⟨some .cmpLoop, (none, none, br),
        mkPBStk [] (x.map some) (r.map some) (xAcc.map some) (rAcc.map some) [] []⟩
      ⟨some (if (subBits x r br).2 then .ltEmitX else .geEmitR), (none, none, false),
        mkPBStk [] [] [] ((x.reverse ++ xAcc).map some) ((r.reverse ++ rAcc).map some) [] []⟩ := by
  induction x generalizing r xAcc rAcc br with
  | nil =>
    induction r generalizing xAcc rAcc br with
    | nil =>
      apply reach_step
      cases br <;> {
        change some (TM2.stepAux (pbFinTM.m .cmpLoop) _ _) = _
        simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update, subBits]
        apply cfg_eq; intro k; cases k <;> rfl
      }
    | cons rb rs ih =>
      have hstep : pbFinTM.step
          ⟨some .cmpLoop, (none, none, br),
            mkPBStk [] [] ((rb :: rs).map some) (xAcc.map some) (rAcc.map some) [] []⟩ =
          some ⟨some .cmpLoop, (none, none, rb || br),
            mkPBStk [] [] (rs.map some) (xAcc.map some) ((rb :: rAcc).map some) [] []⟩ := by
        change some (TM2.stepAux (pbFinTM.m .cmpLoop) _ _) = _
        cases rb <;> cases br <;> {
          simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update, optBit]
          apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [subBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih xAcc (rb :: rAcc) (rb || br))
  | cons xb xs ih =>
    cases r with
    | nil =>
      have hstep : pbFinTM.step
          ⟨some .cmpLoop, (none, none, br),
            mkPBStk [] ((xb :: xs).map some) [] (xAcc.map some) (rAcc.map some) [] []⟩ =
          some ⟨some .cmpLoop, (none, none, !xb && br),
            mkPBStk [] (xs.map some) [] ((xb :: xAcc).map some) (rAcc.map some) [] []⟩ := by
        change some (TM2.stepAux (pbFinTM.m .cmpLoop) _ _) = _
        cases xb <;> cases br <;> {
          simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update, optBit]
          apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [subBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih [] (xb :: xAcc) rAcc (!xb && br))
    | cons rb rs =>
      have hstep : pbFinTM.step
          ⟨some .cmpLoop, (none, none, br),
            mkPBStk [] ((xb :: xs).map some) ((rb :: rs).map some) (xAcc.map some) (rAcc.map some) [] []⟩ =
          some ⟨some .cmpLoop, (none, none, (!xb && (rb || br)) || (rb && br)),
            mkPBStk [] (xs.map some) (rs.map some) ((xb :: xAcc).map some) ((rb :: rAcc).map some) [] []⟩ := by
        change some (TM2.stepAux (pbFinTM.m .cmpLoop) _ _) = _
        cases xb <;> cases rb <;> cases br <;> {
          simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update, optBit]
          apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [subBits, List.length_cons, Nat.succ_max_succ, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using
        reach_step_trans hstep (ih rs (xb :: xAcc) (rb :: rAcc) ((!xb && (rb || br)) || (rb && br)))

lemma pb_ltEmitX (xc rc acc : List (Option Bool)) :
    Reach pbFinTM (xc.length + 1)
      ⟨some .ltEmitX, (none, none, false), mkPBStk [] [] [] xc rc [] acc⟩
      ⟨some .ltCopyR, (none, none, false), mkPBStk [] [] [] [] rc [] (none :: (xc.reverse ++ acc))⟩ := by
  induction xc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .ltEmitX) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .ltEmitX, (none, none, false), mkPBStk [] [] [] (x :: xs) rc [] acc⟩ =
        some ⟨some .ltEmitX, (none, none, false), mkPBStk [] [] [] xs rc [] (x :: acc)⟩ := by
      change some (TM2.stepAux (pbFinTM.m .ltEmitX) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma pb_ltCopyR (rc tmpAcc outAcc : List (Option Bool)) :
    Reach pbFinTM (rc.length + 1)
      ⟨some .ltCopyR, (none, none, false), mkPBStk [] [] [] [] rc tmpAcc outAcc⟩
      ⟨some .ltRevR, (none, none, false),
        mkPBStk [] [] [] [] [] (rc.reverse ++ tmpAcc) (none :: (rc.reverse ++ outAcc))⟩ := by
  induction rc generalizing tmpAcc outAcc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .ltCopyR) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .ltCopyR, (none, none, false), mkPBStk [] [] [] [] (x :: xs) tmpAcc outAcc⟩ =
        some ⟨some .ltCopyR, (none, none, false), mkPBStk [] [] [] [] xs (x :: tmpAcc) (x :: outAcc)⟩ := by
      change some (TM2.stepAux (pbFinTM.m .ltCopyR) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: tmpAcc) (x :: outAcc))

lemma pb_ltRevR (tmp rcAcc out : List (Option Bool)) :
    Reach pbFinTM (tmp.length + 1)
      ⟨some .ltRevR, (none, none, false), mkPBStk [] [] [] [] rcAcc tmp out⟩
      ⟨some .ltEmitR2, (none, none, false), mkPBStk [] [] [] [] (tmp.reverse ++ rcAcc) [] out⟩ := by
  induction tmp generalizing rcAcc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .ltRevR) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .ltRevR, (none, none, false), mkPBStk [] [] [] [] rcAcc (x :: xs) out⟩ =
        some ⟨some .ltRevR, (none, none, false), mkPBStk [] [] [] [] (x :: rcAcc) xs out⟩ := by
      change some (TM2.stepAux (pbFinTM.m .ltRevR) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: rcAcc))

lemma pb_ltEmitR2 (rc acc : List (Option Bool)) :
    Reach pbFinTM (rc.length + 1)
      ⟨some .ltEmitR2, (none, none, false), mkPBStk [] [] [] [] rc [] acc⟩
      ⟨none, (none, none, false), mkPBStk [] [] [] [] [] [] (rc.reverse ++ acc)⟩ := by
  induction rc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .ltEmitR2) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .ltEmitR2, (none, none, false), mkPBStk [] [] [] [] (x :: xs) [] acc⟩ =
        some ⟨some .ltEmitR2, (none, none, false), mkPBStk [] [] [] [] xs [] (x :: acc)⟩ := by
      change some (TM2.stepAux (pbFinTM.m .ltEmitR2) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma pb_geEmitR (xc rc acc : List (Option Bool)) :
    Reach pbFinTM (rc.length + 1)
      ⟨some .geEmitR, (none, none, false), mkPBStk [] [] [] xc rc [] acc⟩
      ⟨some .geRevX, (none, none, false), mkPBStk [] [] [] xc [] [] (none :: (rc.reverse ++ acc))⟩ := by
  induction rc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .geEmitR) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .geEmitR, (none, none, false), mkPBStk [] [] [] xc (x :: xs) [] acc⟩ =
        some ⟨some .geEmitR, (none, none, false), mkPBStk [] [] [] xc xs [] (x :: acc)⟩ := by
      change some (TM2.stepAux (pbFinTM.m .geEmitR) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma pb_geRevX (xc acc out : List (Option Bool)) :
    Reach pbFinTM (xc.length + 1)
      ⟨some .geRevX, (none, none, false), mkPBStk [] acc [] xc [] [] out⟩
      ⟨some .geInc, (none, none, true), mkPBStk [] (xc.reverse ++ acc) [] [] [] [] out⟩ := by
  induction xc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .geRevX) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .geRevX, (none, none, false), mkPBStk [] acc [] (x :: xs) [] [] out⟩ =
        some ⟨some .geRevX, (none, none, false), mkPBStk [] (x :: acc) [] xs [] [] out⟩ := by
      change some (TM2.stepAux (pbFinTM.m .geRevX) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma pb_geInc (x xAcc tmpAcc : List Bool) (cr : Bool) (out : List (Option Bool)) :
    Reach pbFinTM (x.length + 1)
      ⟨some .geInc, (none, none, cr), mkPBStk [] (x.map some) [] (xAcc.map some) [] (tmpAcc.map some) out⟩
      ⟨some .geEmitInc, (none, none, false),
        mkPBStk [] [] [] ((x.reverse ++ xAcc).map some) [] (((addBits x [] cr).reverse ++ tmpAcc).map some) out⟩ := by
  induction x generalizing xAcc tmpAcc cr with
  | nil =>
    apply reach_step
    cases cr <;> {
      change some (TM2.stepAux (pbFinTM.m .geInc) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update, addBits]
      apply cfg_eq; intro k; cases k <;> rfl
    }
  | cons b bs ih =>
    have hstep : pbFinTM.step
        ⟨some .geInc, (none, none, cr), mkPBStk [] ((b :: bs).map some) [] (xAcc.map some) [] (tmpAcc.map some) out⟩ =
        some ⟨some .geInc, (none, none, b && cr),
          mkPBStk [] (bs.map some) [] ((b :: xAcc).map some) [] ((xor b cr :: tmpAcc).map some) out⟩ := by
      change some (TM2.stepAux (pbFinTM.m .geInc) _ _) = _
      cases b <;> cases cr <;> {
        simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update, optBit]
        apply cfg_eq; intro k; cases k <;> rfl
      }
    simpa [addBits, List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (b :: xAcc) (xor b cr :: tmpAcc) (b && cr))

lemma pb_geEmitInc (xc tmp acc : List (Option Bool)) :
    Reach pbFinTM (tmp.length + 1)
      ⟨some .geEmitInc, (none, none, false), mkPBStk [] [] [] xc [] tmp acc⟩
      ⟨some .geEmitX, (none, none, false), mkPBStk [] [] [] xc [] [] (none :: (tmp.reverse ++ acc))⟩ := by
  induction tmp generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .geEmitInc) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .geEmitInc, (none, none, false), mkPBStk [] [] [] xc [] (x :: xs) acc⟩ =
        some ⟨some .geEmitInc, (none, none, false), mkPBStk [] [] [] xc [] xs (x :: acc)⟩ := by
      change some (TM2.stepAux (pbFinTM.m .geEmitInc) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma pb_geEmitX (xc acc : List (Option Bool)) :
    Reach pbFinTM (xc.length + 1)
      ⟨some .geEmitX, (none, none, false), mkPBStk [] [] [] xc [] [] acc⟩
      ⟨none, (none, none, false), mkPBStk [] [] [] [] [] [] (xc.reverse ++ acc)⟩ := by
  induction xc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .geEmitX) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .geEmitX, (none, none, false), mkPBStk [] [] [] (x :: xs) [] [] acc⟩ =
        some ⟨some .geEmitX, (none, none, false), mkPBStk [] [] [] xs [] [] (x :: acc)⟩ := by
      change some (TM2.stepAux (pbFinTM.m .geEmitX) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

def pairBranchFn (p : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if p.1 < p.2 then (p.2, p.2, p.1) else (p.1, p.1 + 1, p.2)

noncomputable def pairBranchTM : TM2ComputableInPolyTime ebPair ebTriple pairBranchFn where
  tm := pbFinTM
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl (Option Bool)
  time := Polynomial.C 12 * Polynomial.X + Polynomial.C 25
  outputsFun p := by
    rcases p with ⟨x, r⟩
    unfold TM2OutputsInTime
    have hinit : initList pbFinTM ((ebPair (x, r)).map (Equiv.refl (Option Bool)).symm) =
        ⟨some .splitX, (none, none, false), mkPBStk (ebPair (x, r)) [] [] [] [] [] []⟩ :=
      (congrArg (initList pbFinTM) (List.map_id (ebPair (x, r)))).trans
        (by unfold initList; congr 1; funext j; cases j <;> rfl)
    have hhalt : haltList pbFinTM ((ebTriple (pairBranchFn (x, r))).map (Equiv.refl (Option Bool)).symm) =
        ⟨none, (none, none, false), mkPBStk [] [] [] [] [] [] (ebTriple (pairBranchFn (x, r)))⟩ :=
      (congrArg (haltList pbFinTM) (List.map_id (ebTriple (pairBranchFn (x, r))))).trans
        (by unfold haltList; congr 1; funext j; cases j <;> rfl)
    change EvalsToInTime pbFinTM.step
      (initList pbFinTM ((ebPair (x, r)).map (Equiv.refl (Option Bool)).symm))
      (some (haltList pbFinTM ((ebTriple (pairBranchFn (x, r))).map (Equiv.refl (Option Bool)).symm))) _
    rw [hinit, hhalt]
    have hpair_in : ebPair (x, r) = (encodeNat x).map some ++ none :: (encodeNat r).map some := by
      simp [ebPair, ebNat]
    rw [hpair_in]
    have h1 := pb_splitX (encodeNat x) ((encodeNat r).map some) []
    simp only [List.append_nil] at h1
    have h2 := pb_revX ((encodeNat r).map some) ((encodeNat x).reverse.map some) []
    simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h2
    have h3 := pb_splitR ((encodeNat x).map some) ((encodeNat r).map some) []
    simp only [List.append_nil] at h3
    have h4 := pb_revR ((encodeNat x).map some) ((encodeNat r).map some).reverse []
    simp only [List.append_nil, List.reverse_reverse] at h4
    have h5 := pb_cmpLoop (encodeNat x) (encodeNat r) [] [] false
    simp only [List.append_nil] at h5
    have hlen_inp : (ebPair (x, r)).length = (encodeNat x).length + 1 + (encodeNat r).length := by
      simp [ebPair, ebNat]; omega
    cases hbr : (subBits (encodeNat x) (encodeNat r) false).2 with
    | true =>
      have hlt : x < r := by
        simpa [toNat_encodeNat] using (subBits_borrow_iff (encodeNat x) (encodeNat r)).1 hbr
      rw [hbr] at h5
      simp only [↓reduceIte] at h5
      have h6 := pb_ltEmitX ((encodeNat x).reverse.map some) ((encodeNat r).reverse.map some) []
      simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h6
      have h7 := pb_ltCopyR ((encodeNat r).reverse.map some) [] (none :: (encodeNat x).map some)
      simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h7
      have h8 := pb_ltRevR ((encodeNat r).map some) [] (none :: ((encodeNat r).map some ++ none :: (encodeNat x).map some))
      simp only [List.append_nil, ← List.map_reverse] at h8
      have h9 := pb_ltEmitR2 ((encodeNat r).reverse.map some) (none :: ((encodeNat r).map some ++ none :: (encodeNat x).map some))
      simp only [← List.map_reverse, List.reverse_reverse] at h9
      have hall := reach_trans h1 (reach_trans h2 (reach_trans h3 (reach_trans h4
        (reach_trans h5 (reach_trans h6 (reach_trans h7 (reach_trans h8 h9)))))))
      have hout : (encodeNat r).map some ++ none :: ((encodeNat r).map some ++ none :: (encodeNat x).map some) =
          ebTriple (pairBranchFn (x, r)) := by
        simp [pairBranchFn, hlt, ebTriple, ebNat, List.append_assoc]
      rw [hout] at hall
      exact reach_to_inTime hall (by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          List.length_append, List.length_cons, List.length_map, List.length_reverse]
        omega)
    | false =>
      have hge : ¬ (x < r) := by
        intro hlt
        have h1' := (subBits_borrow_iff (encodeNat x) (encodeNat r)).2 (by simpa [toNat_encodeNat] using hlt)
        rw [h1'] at hbr; cases hbr
      rw [hbr] at h5
      simp only [Bool.false_eq_true, ↓reduceIte] at h5
      have h6 := pb_geEmitR ((encodeNat x).reverse.map some) ((encodeNat r).reverse.map some) []
      simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h6
      have h7 := pb_geRevX ((encodeNat x).reverse.map some) [] (none :: (encodeNat r).map some)
      simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h7
      have h8 := pb_geInc (encodeNat x) [] [] true (none :: (encodeNat r).map some)
      simp only [List.append_nil, addBits_encodeNat_inc] at h8
      have h9 := pb_geEmitInc ((encodeNat x).reverse.map some) ((encodeNat (x + 1)).reverse.map some) (none :: (encodeNat r).map some)
      simp only [← List.map_reverse, List.reverse_reverse] at h9
      have h10 := pb_geEmitX ((encodeNat x).reverse.map some) (none :: ((encodeNat (x + 1)).map some ++ none :: (encodeNat r).map some))
      simp only [← List.map_reverse, List.reverse_reverse] at h10
      have hall := reach_trans h1 (reach_trans h2 (reach_trans h3 (reach_trans h4
        (reach_trans h5 (reach_trans h6 (reach_trans h7 (reach_trans h8 (reach_trans h9 h10))))))))
      have hout : (encodeNat x).map some ++ none :: ((encodeNat (x + 1)).map some ++ none :: (encodeNat r).map some) =
          ebTriple (pairBranchFn (x, r)) := by
        simp [pairBranchFn, hge, ebTriple, ebNat, List.append_assoc]
      rw [hout] at hall
      have hinc_len : (encodeNat (x + 1)).length ≤ (encodeNat x).length + 1 := by
        rw [← addBits_encodeNat_inc]
        have := (addBits_spec (encodeNat x) [] true).2
        simp at this; omega
      exact reach_to_inTime hall (by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          List.length_append, List.length_cons, List.length_map, List.length_reverse]
        omega)

/-! ## Section 8: Stage 5 (`mulAddTM`) -/

inductive MAK
  | inp | aStk | bStk | accStk | bCopy | sumRev | out
  deriving DecidableEq

instance : Fintype MAK :=
  ⟨⟨([.inp, .aStk, .bStk, .accStk, .bCopy, .sumRev, .out] : List MAK), by decide⟩,
    fun k => by cases k <;> simp⟩

inductive MAΛ
  | splitA | revA | splitB | revB | splitC | revC
  | mulLoop | addLoop | revSum | revB2
  | drainB | outRev | outStrip | outEmit
  deriving DecidableEq

instance : Fintype MAΛ :=
  ⟨⟨([.splitA, .revA, .splitB, .revB, .splitC, .revC,
      .mulLoop, .addLoop, .revSum, .revB2,
      .drainB, .outRev, .outStrip, .outEmit] : List MAΛ), by decide⟩,
    fun l => by cases l <;> simp⟩

def mkMAStk (inp aStk bStk accStk bCopy sumRev out : List (Option Bool)) :
    MAK → List (Option Bool)
  | .inp => inp | .aStk => aStk | .bStk => bStk | .accStk => accStk
  | .bCopy => bCopy | .sumRev => sumRev | .out => out

def maFinTM : FinTM2 where
  K := MAK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Option Bool
  Λ := MAΛ
  main := .splitA
  ΛFin := inferInstance
  σ := Sqrtσ
  initialState := (none, none, false)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m
    | .splitA =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => match st.1 with | some (some _) => true | _ => false)
          (.push .sumRev (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitA))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revA))))
    | .revA =>
      .pop .sumRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .aStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revA))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitB))))
    | .splitB =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => match st.1 with | some (some _) => true | _ => false)
          (.push .sumRev (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitB))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revB))))
    | .revB =>
      .pop .sumRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .bStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revB))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitC))))
    | .splitC =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .sumRev (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitC))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revC))))
    | .revC =>
      .pop .sumRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .accStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revC))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulLoop))))
    | .mulLoop =>
      .pop .aStk (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.branch (fun st => optBit st.1)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .addLoop)))
            (.push .bStk (fun _ => some false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulLoop)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .drainB))))
    | .addLoop =>
      .pop .accStk (fun st o => (o, st.2.1, st.2.2))
        (.pop .bStk (fun st o => (st.1, o, st.2.2))
          (.branch (fun st => st.1.isNone && st.2.1.isNone)
            (.branch (fun st => st.2.2)
              (.push .sumRev (fun _ => some true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => .revSum))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .revSum))))
            (.branch (fun st => st.2.1.isSome)
              (.push .bCopy (fun st => st.2.1.getD none)
                (.push .sumRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                  (.load (fun st => (none, none, (optBit st.1 && optBit st.2.1) || (optBit st.1 && st.2.2) || (optBit st.2.1 && st.2.2)))
                    (.goto (fun _ => .addLoop)))))
              (.push .sumRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                (.load (fun st => (none, none, (optBit st.1 && optBit st.2.1) || (optBit st.1 && st.2.2) || (optBit st.2.1 && st.2.2)))
                  (.goto (fun _ => .addLoop)))))))
    | .revSum =>
      .pop .sumRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .accStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revSum))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revB2))))
    | .revB2 =>
      .pop .bCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .bStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revB2))))
          (.push .bStk (fun _ => some false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulLoop)))))
    | .drainB =>
      .pop .bStk (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .drainB)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outRev))))
    | .outRev =>
      .pop .accStk (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .sumRev (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outRev))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outStrip))))
    | .outStrip =>
      .peek .sumRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1 == some (some false))
          (.pop .sumRev (fun _ _ => (none, none, false)) (.goto (fun _ => .outStrip)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outEmit))))
    | .outEmit =>
      .pop .sumRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outEmit))))
          .halt)

lemma ma_splitA (l : List Bool) (rest acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .splitA, (none, none, false), mkMAStk (l.map some ++ none :: rest) [] [] [] [] acc []⟩
      ⟨some .revA, (none, none, false), mkMAStk rest [] [] [] [] (l.reverse.map some ++ acc) []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .splitA) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    have hstep : maFinTM.step
        ⟨some .splitA, (none, none, false), mkMAStk ((b :: bs).map some ++ none :: rest) [] [] [] [] acc []⟩ =
        some ⟨some .splitA, (none, none, false), mkMAStk (bs.map some ++ none :: rest) [] [] [] [] (some b :: acc) []⟩ := by
      change some (TM2.stepAux (maFinTM.m .splitA) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.map_append, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (some b :: acc))

lemma ma_revA (rest l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .revA, (none, none, false), mkMAStk rest acc [] [] [] l []⟩
      ⟨some .splitB, (none, none, false), mkMAStk rest (l.reverse ++ acc) [] [] [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .revA) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .revA, (none, none, false), mkMAStk rest acc [] [] [] (x :: xs) []⟩ =
        some ⟨some .revA, (none, none, false), mkMAStk rest (x :: acc) [] [] [] xs []⟩ := by
      change some (TM2.stepAux (maFinTM.m .revA) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma ma_splitB (aStk : List (Option Bool)) (l : List Bool) (rest acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .splitB, (none, none, false), mkMAStk (l.map some ++ none :: rest) aStk [] [] [] acc []⟩
      ⟨some .revB, (none, none, false), mkMAStk rest aStk [] [] [] (l.reverse.map some ++ acc) []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .splitB) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    have hstep : maFinTM.step
        ⟨some .splitB, (none, none, false), mkMAStk ((b :: bs).map some ++ none :: rest) aStk [] [] [] acc []⟩ =
        some ⟨some .splitB, (none, none, false), mkMAStk (bs.map some ++ none :: rest) aStk [] [] [] (some b :: acc) []⟩ := by
      change some (TM2.stepAux (maFinTM.m .splitB) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.map_append, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (some b :: acc))

lemma ma_revB (rest aStk l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .revB, (none, none, false), mkMAStk rest aStk acc [] [] l []⟩
      ⟨some .splitC, (none, none, false), mkMAStk rest aStk (l.reverse ++ acc) [] [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .revB) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .revB, (none, none, false), mkMAStk rest aStk acc [] [] (x :: xs) []⟩ =
        some ⟨some .revB, (none, none, false), mkMAStk rest aStk (x :: acc) [] [] xs []⟩ := by
      change some (TM2.stepAux (maFinTM.m .revB) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma ma_splitC (aStk bStk l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .splitC, (none, none, false), mkMAStk l aStk bStk [] [] acc []⟩
      ⟨some .revC, (none, none, false), mkMAStk [] aStk bStk [] [] (l.reverse ++ acc) []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .splitC) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .splitC, (none, none, false), mkMAStk (x :: xs) aStk bStk [] [] acc []⟩ =
        some ⟨some .splitC, (none, none, false), mkMAStk xs aStk bStk [] [] (x :: acc) []⟩ := by
      change some (TM2.stepAux (maFinTM.m .splitC) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma ma_revC (aStk bStk l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .revC, (none, none, false), mkMAStk [] aStk bStk acc [] l []⟩
      ⟨some .mulLoop, (none, none, false), mkMAStk [] aStk bStk (l.reverse ++ acc) [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .revC) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .revC, (none, none, false), mkMAStk [] aStk bStk acc [] (x :: xs) []⟩ =
        some ⟨some .revC, (none, none, false), mkMAStk [] aStk bStk (x :: acc) [] xs []⟩ := by
      change some (TM2.stepAux (maFinTM.m .revC) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma ma_addLoop (aStk : List (Option Bool)) (acc b bAcc sAcc : List Bool) (cr : Bool) :
    Reach maFinTM (max acc.length b.length + 1)
      ⟨some .addLoop, (none, none, cr),
        mkMAStk [] aStk (b.map some) (acc.map some) (bAcc.map some) (sAcc.map some) []⟩
      ⟨some .revSum, (none, none, false),
        mkMAStk [] aStk [] [] ((b.reverse ++ bAcc).map some) (((addBits acc b cr).reverse ++ sAcc).map some) []⟩ := by
  induction acc generalizing b bAcc sAcc cr with
  | nil =>
    induction b generalizing bAcc sAcc cr with
    | nil =>
      apply reach_step
      cases cr <;> {
        change some (TM2.stepAux (maFinTM.m .addLoop) _ _) = _
        simp [maFinTM, TM2.stepAux, mkMAStk, Function.update, addBits]
        apply cfg_eq; intro k; cases k <;> rfl
      }
    | cons yb ys ih =>
      have hstep : maFinTM.step
          ⟨some .addLoop, (none, none, cr),
            mkMAStk [] aStk ((yb :: ys).map some) [] (bAcc.map some) (sAcc.map some) []⟩ =
          some ⟨some .addLoop, (none, none, yb && cr),
            mkMAStk [] aStk (ys.map some) [] ((yb :: bAcc).map some) ((xor yb cr :: sAcc).map some) []⟩ := by
        change some (TM2.stepAux (maFinTM.m .addLoop) _ _) = _
        cases yb <;> cases cr <;> {
          simp [maFinTM, TM2.stepAux, mkMAStk, Function.update, optBit]
          apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [addBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (yb :: bAcc) (xor yb cr :: sAcc) (yb && cr))
  | cons xb xs ih =>
    cases b with
    | nil =>
      have hstep : maFinTM.step
          ⟨some .addLoop, (none, none, cr),
            mkMAStk [] aStk [] ((xb :: xs).map some) (bAcc.map some) (sAcc.map some) []⟩ =
          some ⟨some .addLoop, (none, none, xb && cr),
            mkMAStk [] aStk [] (xs.map some) (bAcc.map some) ((xor xb cr :: sAcc).map some) []⟩ := by
        change some (TM2.stepAux (maFinTM.m .addLoop) _ _) = _
        cases xb <;> cases cr <;> {
          simp [maFinTM, TM2.stepAux, mkMAStk, Function.update, optBit]
          apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [addBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih [] bAcc (xor xb cr :: sAcc) (xb && cr))
    | cons yb ys =>
      have hstep : maFinTM.step
          ⟨some .addLoop, (none, none, cr),
            mkMAStk [] aStk ((yb :: ys).map some) ((xb :: xs).map some) (bAcc.map some) (sAcc.map some) []⟩ =
          some ⟨some .addLoop, (none, none, (xb && yb) || (xb && cr) || (yb && cr)),
            mkMAStk [] aStk (ys.map some) (xs.map some) ((yb :: bAcc).map some)
              ((xor xb (xor yb cr) :: sAcc).map some) []⟩ := by
        change some (TM2.stepAux (maFinTM.m .addLoop) _ _) = _
        cases xb <;> cases yb <;> cases cr <;> {
          simp [maFinTM, TM2.stepAux, mkMAStk, Function.update, optBit]
          apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [addBits, List.length_cons, Nat.succ_max_succ, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using
        reach_step_trans hstep (ih ys (yb :: bAcc) (xor xb (xor yb cr) :: sAcc) ((xb && yb) || (xb && cr) || (yb && cr)))

lemma ma_revSum (aStk bCopy l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .revSum, (none, none, false), mkMAStk [] aStk [] acc bCopy l []⟩
      ⟨some .revB2, (none, none, false), mkMAStk [] aStk [] (l.reverse ++ acc) bCopy [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .revSum) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .revSum, (none, none, false), mkMAStk [] aStk [] acc bCopy (x :: xs) []⟩ =
        some ⟨some .revSum, (none, none, false), mkMAStk [] aStk [] (x :: acc) bCopy xs []⟩ := by
      change some (TM2.stepAux (maFinTM.m .revSum) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma ma_revB2 (aStk accStk l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .revB2, (none, none, false), mkMAStk [] aStk acc accStk l [] []⟩
      ⟨some .mulLoop, (none, none, false), mkMAStk [] aStk (some false :: (l.reverse ++ acc)) accStk [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .revB2) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .revB2, (none, none, false), mkMAStk [] aStk acc accStk (x :: xs) [] []⟩ =
        some ⟨some .revB2, (none, none, false), mkMAStk [] aStk (x :: acc) accStk xs [] []⟩ := by
      change some (TM2.stepAux (maFinTM.m .revB2) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma ma_mulLoop (a : List Bool) :
    ∀ (b acc : List Bool),
      let M := max acc.length (b.length + a.length) + a.length
      ∃ (b' acc' : List Bool) (t : ℕ),
        toNat acc' = toNat a * toNat b + toNat acc ∧
        b'.length = b.length + a.length ∧
        acc'.length ≤ M ∧
        t ≤ a.length * (3 * M + 10) + 1 ∧
        Reach maFinTM t
          ⟨some .mulLoop, (none, none, false), mkMAStk [] (a.map some) (b.map some) (acc.map some) [] [] []⟩
          ⟨some .drainB, (none, none, false), mkMAStk [] [] (b'.map some) (acc'.map some) [] [] []⟩ := by
  induction a with
  | nil =>
    intro b acc
    refine ⟨b, acc, 1, by simp [toNat], by simp, by omega, by simp, reach_step ?_⟩
    change some (TM2.stepAux (maFinTM.m .mulLoop) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons ab as ih =>
    intro b acc
    set M := max acc.length (b.length + (ab :: as).length) + (ab :: as).length
    cases ab with
    | false =>
      have hstep : maFinTM.step
          ⟨some .mulLoop, (none, none, false), mkMAStk [] ((false :: as).map some) (b.map some) (acc.map some) [] [] []⟩ =
          some ⟨some .mulLoop, (none, none, false), mkMAStk [] (as.map some) ((false :: b).map some) (acc.map some) [] [] []⟩ := by
        change some (TM2.stepAux (maFinTM.m .mulLoop) _ _) = _
        simp [maFinTM, TM2.stepAux, mkMAStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
      obtain ⟨b', acc', t_rest, hval, hblen, hacclen, htle, hreach⟩ := ih (false :: b) acc
      have hM' : max acc.length ((false :: b).length + as.length) + as.length ≤ M := by
        simp only [M, List.length_cons]; omega
      have hval' : toNat acc' = toNat (false :: as) * toNat b + toNat acc := by
        rw [hval]; simp [toNat]; ring
      refine ⟨b', acc', 1 + t_rest, hval', by simp [hblen]; omega, le_trans hacclen hM', ?_, reach_step_trans hstep hreach⟩
      have hmono : as.length * (3 * (max acc.length ((false :: b).length + as.length) + as.length) + 10) ≤
          as.length * (3 * M + 10) := Nat.mul_le_mul_left _ (by omega)
      have hdist : (as.length + 1) * (3 * M + 10) = as.length * (3 * M + 10) + (3 * M + 10) := by ring
      simp only [List.length_cons]; omega
    | true =>
      have hstep : maFinTM.step
          ⟨some .mulLoop, (none, none, false), mkMAStk [] ((true :: as).map some) (b.map some) (acc.map some) [] [] []⟩ =
          some ⟨some .addLoop, (none, none, false), mkMAStk [] (as.map some) (b.map some) (acc.map some) [] [] []⟩ := by
        change some (TM2.stepAux (maFinTM.m .mulLoop) _ _) = _
        simp [maFinTM, TM2.stepAux, mkMAStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
      have hadd := ma_addLoop (as.map some) acc b [] [] false
      simp only [List.append_nil] at hadd
      set acc1 := addBits acc b false
      have ⟨hacc1_val, hacc1_len⟩ := addBits_spec acc b false
      change acc1.length ≤ max acc.length b.length + 1 at hacc1_len
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hacc1_val
      have hrev1 := ma_revSum (as.map some) (b.reverse.map some) (acc1.reverse.map some) []
      simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at hrev1
      have hrev2 := ma_revB2 (as.map some) (acc1.map some) (b.reverse.map some) []
      simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at hrev2
      obtain ⟨b', acc', t_rest, hval, hblen, hacclen, htle, hreach⟩ := ih (false :: b) acc1
      have hM' : max acc1.length ((false :: b).length + as.length) + as.length ≤ M := by
        simp only [M, List.length_cons]; omega
      have hval' : toNat acc' = toNat (true :: as) * toNat b + toNat acc := by
        rw [hval, hacc1_val]; simp [toNat]; ring
      have hall := reach_step_trans hstep (reach_trans hadd (reach_trans hrev1 (reach_trans hrev2 hreach)))
      refine ⟨b', acc', _, hval', by simp [hblen]; omega, le_trans hacclen hM', ?_, hall⟩
      have hmono : as.length * (3 * (max acc1.length ((false :: b).length + as.length) + as.length) + 10) ≤
          as.length * (3 * M + 10) := Nat.mul_le_mul_left _ (by omega)
      have hdist : (as.length + 1) * (3 * M + 10) = as.length * (3 * M + 10) + (3 * M + 10) := by ring
      simp only [List.length_map, List.length_reverse, List.length_cons] at htle hmono ⊢
      have hb_le : b.length ≤ M := by simp only [M, List.length_cons]; omega
      have hacc_le : acc.length ≤ M := by simp only [M, List.length_cons]; omega
      have hacc1_le : acc1.length ≤ M := by simp only [M, List.length_cons]; omega
      omega

lemma ma_drainB (b acc : List (Option Bool)) :
    Reach maFinTM (b.length + 1)
      ⟨some .drainB, (none, none, false), mkMAStk [] [] b acc [] [] []⟩
      ⟨some .outRev, (none, none, false), mkMAStk [] [] [] acc [] [] []⟩ := by
  induction b with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .drainB) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .drainB, (none, none, false), mkMAStk [] [] (x :: xs) acc [] [] []⟩ =
        some ⟨some .drainB, (none, none, false), mkMAStk [] [] xs acc [] [] []⟩ := by
      change some (TM2.stepAux (maFinTM.m .drainB) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep ih

lemma ma_outRev (l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .outRev, (none, none, false), mkMAStk [] [] [] l [] acc []⟩
      ⟨some .outStrip, (none, none, false), mkMAStk [] [] [] [] [] (l.reverse ++ acc) []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .outRev) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .outRev, (none, none, false), mkMAStk [] [] [] (x :: xs) [] acc []⟩ =
        some ⟨some .outRev, (none, none, false), mkMAStk [] [] [] xs [] (x :: acc) []⟩ := by
      change some (TM2.stepAux (maFinTM.m .outRev) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

lemma ma_outStrip (l : List Bool) :
    ∃ t ≤ l.length + 1,
      Reach maFinTM t
        ⟨some .outStrip, (none, none, false), mkMAStk [] [] [] [] [] (l.map some) []⟩
        ⟨some .outEmit, (none, none, false), mkMAStk [] [] [] [] [] ((stripFalse l).map some) []⟩ := by
  induction l with
  | nil =>
    refine ⟨1, by omega, reach_step ?_⟩
    change some (TM2.stepAux (maFinTM.m .outStrip) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hstep : maFinTM.step ⟨some .outStrip, (none, none, false), mkMAStk [] [] [] [] [] ((false :: bs).map some) []⟩ =
          some ⟨some .outStrip, (none, none, false), mkMAStk [] [] [] [] [] (bs.map some) []⟩ := by
        change some (TM2.stepAux (maFinTM.m .outStrip) _ _) = _
        simp [maFinTM, TM2.stepAux, mkMAStk]; apply cfg_eq; intro k; cases k <;> rfl
      rcases ih with ⟨t, ht, hr⟩
      exact ⟨1 + t, by simp; omega, reach_step_trans hstep hr⟩
    | true =>
      refine ⟨1, by simp, reach_step ?_⟩
      change some (TM2.stepAux (maFinTM.m .outStrip) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl

lemma ma_outEmit (l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .outEmit, (none, none, false), mkMAStk [] [] [] [] [] l acc⟩
      ⟨none, (none, none, false), mkMAStk [] [] [] [] [] [] (l.reverse ++ acc)⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .outEmit) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .outEmit, (none, none, false), mkMAStk [] [] [] [] [] (x :: xs) acc⟩ =
        some ⟨some .outEmit, (none, none, false), mkMAStk [] [] [] [] [] xs (x :: acc)⟩ := by
      change some (TM2.stepAux (maFinTM.m .outEmit) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

def mulAddFn (t : ℕ × ℕ × ℕ) : ℕ := t.1 * t.2.1 + t.2.2

noncomputable def mulAddTM : TM2ComputableInPolyTime ebTriple ebNat mulAddFn where
  tm := maFinTM
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl (Option Bool)
  time := Polynomial.C 12 * Polynomial.X ^ 2 + Polynomial.C 40 * Polynomial.X + Polynomial.C 40
  outputsFun t := by
    rcases t with ⟨a, b, c⟩
    unfold TM2OutputsInTime
    have hinit : initList maFinTM ((ebTriple (a, b, c)).map (Equiv.refl (Option Bool)).symm) =
        ⟨some .splitA, (none, none, false), mkMAStk (ebTriple (a, b, c)) [] [] [] [] [] []⟩ :=
      (congrArg (initList maFinTM) (List.map_id (ebTriple (a, b, c)))).trans
        (by unfold initList; congr 1; funext j; cases j <;> rfl)
    have hhalt : haltList maFinTM ((ebNat (mulAddFn (a, b, c))).map (Equiv.refl (Option Bool)).symm) =
        ⟨none, (none, none, false), mkMAStk [] [] [] [] [] [] (ebNat (mulAddFn (a, b, c)))⟩ :=
      (congrArg (haltList maFinTM) (List.map_id (ebNat (mulAddFn (a, b, c))))).trans
        (by unfold haltList; congr 1; funext j; cases j <;> rfl)
    change EvalsToInTime maFinTM.step
      (initList maFinTM ((ebTriple (a, b, c)).map (Equiv.refl (Option Bool)).symm))
      (some (haltList maFinTM ((ebNat (mulAddFn (a, b, c))).map (Equiv.refl (Option Bool)).symm))) _
    rw [hinit, hhalt]
    apply reach_exists_to_inTime
    have htr : ebTriple (a, b, c) =
        (encodeNat a).map some ++ none :: ((encodeNat b).map some ++ none :: (encodeNat c).map some) := by
      simp [ebTriple, ebNat, List.append_assoc]
    rw [htr]
    have h1 := ma_splitA (encodeNat a) ((encodeNat b).map some ++ none :: (encodeNat c).map some) []
    simp only [List.append_nil] at h1
    have h2 := ma_revA ((encodeNat b).map some ++ none :: (encodeNat c).map some) ((encodeNat a).reverse.map some) []
    simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h2
    have h3 := ma_splitB ((encodeNat a).map some) (encodeNat b) ((encodeNat c).map some) []
    simp only [List.append_nil] at h3
    have h4 := ma_revB ((encodeNat c).map some) ((encodeNat a).map some) ((encodeNat b).reverse.map some) []
    simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h4
    have h5 := ma_splitC ((encodeNat a).map some) ((encodeNat b).map some) ((encodeNat c).map some) []
    simp only [List.append_nil] at h5
    have h6 := ma_revC ((encodeNat a).map some) ((encodeNat b).map some) ((encodeNat c).map some).reverse []
    simp only [List.append_nil, List.reverse_reverse] at h6
    obtain ⟨b', acc', tmul, hval, hblen, hacclen, htmul, h7⟩ :=
      ma_mulLoop (encodeNat a) (encodeNat b) (encodeNat c)
    simp only [toNat_encodeNat] at hval
    have h8 := ma_drainB (b'.map some) (acc'.map some)
    have h9 := ma_outRev (acc'.map some) []
    simp only [List.append_nil, ← List.map_reverse] at h9
    obtain ⟨tstrip, htstrip, h10⟩ := ma_outStrip acc'.reverse
    have h11 := ma_outEmit ((stripFalse acc'.reverse).map some) []
    simp only [List.append_nil, ← List.map_reverse, stripFalse_reverse_eq_encodeNat, List.reverse_reverse, hval] at h11
    have hall := reach_trans h1 (reach_trans h2 (reach_trans h3 (reach_trans h4
      (reach_trans h5 (reach_trans h6 (reach_trans h7 (reach_trans h8
        (reach_trans h9 (reach_trans h10 h11)))))))))
    have hout : (encodeNat (a * b + c)).map some = ebNat (mulAddFn (a, b, c)) := rfl
    rw [hout] at hall
    refine ⟨_, ?_, hall⟩
    ·
      set L := (ebTriple (a, b, c)).length
      have hL : L = (encodeNat a).length + 1 + (encodeNat b).length + 1 + (encodeNat c).length := by
        simp [L, ebTriple, ebNat]; omega
      have hst_len : (stripFalse acc'.reverse).length ≤ acc'.length := by
        have := (eq_replicate_false_append_stripFalse acc'.reverse).choose_spec
        have hlen_eq := congrArg List.length this
        simp only [List.length_append, List.length_replicate, List.length_reverse] at hlen_eq
        omega
      set M := max (encodeNat c).length ((encodeNat b).length + (encodeNat a).length) + (encodeNat a).length
      have hM_le : M ≤ 2 * L := by omega
      have hquad : (encodeNat a).length * (3 * M + 10) ≤ 6 * L ^ 2 + 10 * L := by
        have ha : (encodeNat a).length ≤ L := by omega
        nlinarith
      simp only [List.length_map, List.length_reverse,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] at htmul htstrip ⊢
      have hL_eq : ((encodeNat a).map some ++ none :: ((encodeNat b).map some ++ none :: (encodeNat c).map some)).length = L := by
        simp [L, ebTriple, ebNat]
      rw [hL_eq]
      nlinarith


/-! ## Linking finite register programs

A block runs inside any label space containing its code, with a supplied
return address. Only the registers persist across block boundaries.
-/

abbrev Sym := Option Bool
abbrev Word := List Sym

inductive Reg
  | io | x | y | z | m | cnt | w | tmp | buf | len | rhs | rev | ans
  deriving DecidableEq

instance : Fintype Reg :=
  ⟨{.io, .x, .y, .z, .m, .cnt, .w, .tmp, .buf, .len, .rhs, .rev, .ans}, by intro r; cases r <;> decide⟩

structure Mem where
  io : Word := []
  x : Word := []
  y : Word := []
  z : Word := []
  m : Word := []
  cnt : Word := []
  w : Word := []
  tmp : Word := []
  buf : Word := []
  len : Word := []
  rhs : Word := []
  rev : Word := []
  ans : Word := []

def Mem.atR (s : Mem) : Reg → Word
  | .io => s.io
  | .x => s.x
  | .y => s.y
  | .z => s.z
  | .m => s.m
  | .cnt => s.cnt
  | .w => s.w
  | .tmp => s.tmp
  | .buf => s.buf
  | .len => s.len
  | .rhs => s.rhs
  | .rev => s.rev
  | .ans => s.ans

def Mem.put (s : Mem) (r : Reg) (a : Word) : Mem :=
  match r with
  | .io => { s with io := a }
  | .x => { s with x := a }
  | .y => { s with y := a }
  | .z => { s with z := a }
  | .m => { s with m := a }
  | .cnt => { s with cnt := a }
  | .w => { s with w := a }
  | .tmp => { s with tmp := a }
  | .buf => { s with buf := a }
  | .len => { s with len := a }
  | .rhs => { s with rhs := a }
  | .rev => { s with rev := a }
  | .ans => { s with ans := a }

lemma get_put (s : Mem) (r j : Reg) (a : Word) :
    (s.put r a).atR j = if j = r then a else s.atR j := by
  cases r <;> cases j <;> rfl

inductive Port
  | split | join | test
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.split, .join, .test}, by intro r; cases r <;> decide⟩

structure Bank where
  M : Port → FinTM2
  loadIn : ∀ i, Sym → (M i).Γ (M i).k₀
  readOut : ∀ i, (M i).Γ (M i).k₁ → Sym

variable {b : Bank}

abbrev Keys (b : Bank) := Reg ⊕ (Σ i, (b.M i).K)
abbrev Alpha (b : Bank) : Keys b → Type
  | .inl _ => Sym
  | .inr ⟨i, k⟩ => (b.M i).Γ k

abbrev State (b : Bank) := Option Sym × (∀ i, (b.M i).σ)
abbrev Code (b : Bank) (L : Type) := L → TM2.Stmt (Alpha b) L (State b)
abbrev Config (b : Bank) (L : Type) := TM2.Cfg (Alpha b) L (State b)
abbrev Store (b : Bank) := ∀ k, List (Alpha b k)

def emptyVar (b : Bank) : State b := (none, fun i => (b.M i).initialState)
def clean (b : Bank) (s : Mem) : Store b
  | .inl r => s.atR r
  | .inr _ => []

lemma clean_put (s : Mem) (r : Reg) (a : Word) :
    update (clean b s) (.inl r) a = clean b (s.put r a) := by
  funext k
  cases k with
  | inr j => rw [update_of_ne (by simp)]; rfl
  | inl j =>
    by_cases h : j = r
    · subst j; rw [update_self]; exact ((get_put s r r a).trans (if_pos rfl)).symm
    · rw [update_of_ne (by simpa using h)]
      exact ((get_put s r j a).trans (if_neg h)).symm

variable {L : Type}

def start (b : Bank) (l : L) (s : Mem) : Config b L :=
  ⟨some l, emptyVar b, clean b s⟩

def PathTo (c : Code b L) (x y : Config b L) (n : ℕ) : Prop :=
  ∃ t ≤ n, (flip bind (TM2.step c))^[t] (some x) = some y

variable {c : Code b L} {a d e : Config b L} {n m : ℕ}

lemma PathTo.one {l : L} {v : State b} {S : Store b}
    (h : TM2.stepAux (c l) v S = d) : PathTo c ⟨some l, v, S⟩ d 1 :=
  ⟨1, le_rfl, congrArg some h⟩

lemma PathTo.trans (h : PathTo c a d n) (g : PathTo c d e m) : PathTo c a e (n + m) := by
  obtain ⟨i, hi, h⟩ := h
  obtain ⟨j, hj, g⟩ := g
  refine ⟨j + i, by omega, ?_⟩
  rw [Function.iterate_add_apply, h, g]

lemma PathTo.mono (h : PathTo c a d n) (hn : n ≤ m) : PathTo c a d m := by
  obtain ⟨i, hi, g⟩ := h
  exact ⟨i, hi.trans hn, g⟩

structure Block (b : Bank) where
  Lab : Type
  fin : Fintype Lab
  first : Lab
  body : ∀ {L : Type}, (Lab → L) → L → Lab → TM2.Stmt (Alpha b) L (State b)

def Runs (P : Block b) (s t : Mem) (n : ℕ) : Prop :=
  ∀ (L : Type) (c : Code b L) (f : P.Lab → L) (ret : L),
    (∀ l, c (f l) = P.body f ret l) → PathTo c (start b (f P.first) s) (start b ret t) n

def chain (P Q : Block b) : Block b :=
  letI := P.fin
  letI := Q.fin
  { Lab := P.Lab ⊕ Q.Lab
    fin := inferInstance
    first := .inl P.first
    body := fun f ret => Sum.elim (P.body (f ∘ Sum.inl) (f (.inr Q.first)))
      (Q.body (f ∘ Sum.inr) ret) }


variable {s t u : Mem} {P Q : Block b}

lemma Runs.chain (h : Runs P s t n) (g : Runs Q t u m) : Runs (MidpointGame.chain P Q) s u (n+m) := by
  intro L c f ret hc
  exact (h L c (f ∘ Sum.inl) (f (.inr Q.first)) (fun i => hc (.inl i))).trans
    (g L c (f ∘ Sum.inr) ret (fun i => hc (.inr i)))

lemma Runs.mono (h : Runs P s t n) (hn : n ≤ m) : Runs P s t m := by
  intro L c f ret hc
  exact (h L c f ret hc).mono hn

abbrev loop (r : Reg) (p : Option Sym → Bool) (P : Block b) : Block b :=
  letI := P.fin
  { Lab := Option P.Lab
    fin := inferInstance
    first := none
    body := fun f ret l => match l with
      | none => .peek (.inl r) (fun v a => (a, v.2))
          (.branch (fun v => p v.1)
            (.load (fun _ => emptyVar b) (.goto fun _ => f (some P.first)))
            (.load (fun _ => emptyVar b) (.goto fun _ => ret)))
      | some i => P.body (f ∘ some) (f none) i }

lemma run_stop {r : Reg} {p : Option Sym → Bool}
    (hp : p (s.atR r).head? = false) : Runs (loop r p P) s s 1 := by
  intro L c f ret hc
  apply PathTo.one
  rw [hc]
  simp only [TM2.stepAux, clean, hp]
  rfl

lemma run_more {r : Reg} {p : Option Sym → Bool} (hp : p (s.atR r).head? = true)
    (h : Runs P s t n) (g : Runs (loop r p P) t u m) :
    Runs (loop r p P) s u (1 + n + m) := by
  intro L c f ret hc
  have first : PathTo c (start b (f none) s) (start b (f (some P.first)) s) 1 := by
    apply PathTo.one
    rw [hc none]
    simp only [TM2.stepAux, clean, hp]
    rfl
  exact (first.trans (h L c (f ∘ some) (f none) (fun i => hc (some i)))).trans (g L c f ret hc)

/-- Finite straight-line stack instructions. -/
inductive Act
  | done
  | push (r : Reg) (a : Sym) (next : Act)
  | pop (r : Reg) (next : Option Sym → Act)

def Act.exec : Act → Mem → Mem
  | .done, s => s
  | .push r a q, s => q.exec (s.put r (a :: s.atR r))
  | .pop r q, s => (q (s.atR r).head?).exec (s.put r (s.atR r).tail)

def Act.compile (b : Bank) (ret : L) : Act → TM2.Stmt (Alpha b) L (State b)
  | .done => .load (fun _ => emptyVar b) (.goto fun _ => ret)
  | .push r a q => .push (.inl r) (fun _ => a) (q.compile b ret)
  | .pop r q => .pop (.inl r) (fun v a => (a, v.2))
      (.branch (fun v => v.1.isSome)
        (.branch (fun v => (v.1.getD none).isSome)
          (.branch (fun v => (v.1.getD none).getD false)
            ((q (some (some true))).compile b ret)
            ((q (some (some false))).compile b ret))
          ((q (some none)).compile b ret))
        ((q none).compile b ret))

def atom {b : Bank} (q : Act) : Block b :=
  { Lab := Unit
    fin := inferInstance
    first := ()
    body := fun _ ret _ => q.compile b ret }

lemma act_correct (b : Bank) (ret : L) (q : Act) (s : Mem) (v : State b) :
    TM2.stepAux (q.compile b ret) v (clean b s) = start b ret (q.exec s) := by
  induction q generalizing s v with
  | done => rfl
  | push r a q ih =>
    rw [Act.compile, TM2.stepAux, clean_put]
    exact ih _ _
  | pop r q ih =>
    rw [Act.compile, TM2.stepAux, clean_put, Act.exec]
    generalize hx : (s.atR r).head? = x
    have he : (clean b s (.inl r)).head? = x := hx
    rw [he]
    rcases x with _ | (_ | (_ | _)) <;> exact ih _ _ _

lemma run_atom (b : Bank) (q : Act) (s : Mem) : Runs (atom (b := b) q) s (q.exec s) 1 := by
  intro L c f ret hc
  apply PathTo.one
  rw [hc]
  exact act_correct b ret q s _

/-! ## Subroutines

The input and output of a call are in reverse order on register io.
The two linear transfers reverse them while crossing the bank boundary.
-/

variable {b : Bank} {i : Port} {L : Type}

abbrev LocalStk (M : FinTM2) := ∀ k, List (M.Γ k)

def bankStk (s : Mem) (S : LocalStk (b.M i)) : Store b
  | .inl r => s.atR r
  | .inr ⟨j,k⟩ => (show LocalStk (b.M j) from if h : i = j then h ▸ S else fun _ => []) k

lemma bank_get (s : Mem) (S : LocalStk (b.M i)) (k : (b.M i).K) :
    bankStk (b := b) (i := i) s S (.inr ⟨i,k⟩) = S k := by simp [bankStk]

lemma bank_edit (s : Mem) (S : LocalStk (b.M i)) (k : (b.M i).K) (a : List ((b.M i).Γ k)) :
    update (bankStk (b := b) (i := i) s S) (.inr ⟨i,k⟩) a =
      bankStk (b := b) (i := i) s (update S k a) := by
  funext r
  rcases r with r | ⟨j,l⟩
  · rw [update_of_ne (by simp)]; rfl
  by_cases hij : i = j
  · subst j
    by_cases h : l = k
    · subst l; rw [update_self, bank_get, update_self]
    · rw [update_of_ne (by simpa using h), bank_get, bank_get, update_of_ne h]
  · have hn : (Sum.inr ⟨j,l⟩ : Keys b) ≠ .inr ⟨i,k⟩ := by
      intro h
      exact hij (congrArg Sigma.fst (Sum.inr.inj h)).symm
    rw [update_of_ne hn]
    simp [bankStk, hij]

lemma bank_io (s : Mem) (S : LocalStk (b.M i)) (a : Word) :
    update (bankStk (b := b) (i := i) s S) (.inl .io) a =
      bankStk (b := b) (i := i) {s with io := a} S := by
  funext r
  rcases r with r | r
  · cases r <;> first | rw [update_self]; rfl | rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl

lemma bank_empty (b : Bank) (i : Port) (s : Mem) :
    bankStk (b := b) (i := i) s (fun _ => []) = clean b s := by
  funext r
  rcases r with r | ⟨j,k⟩
  · rfl
  by_cases h : i = j
  · subst j; rw [bank_get]; rfl
  · simp [bankStk, h, clean]

def inside (b : Bank) (i : Port) (f : (b.M i).Λ → L) (ret : L)
    (s : Mem) (c : (b.M i).Cfg) : Config b L :=
  ⟨some (c.l.elim ret f), (none, update (emptyVar b).2 i c.var),
    bankStk (b := b) (i := i) s c.stk⟩

def translate (b : Bank) (i : Port) (f : (b.M i).Λ → L) (ret : L) :
    TM2.Stmt (b.M i).Γ (b.M i).Λ (b.M i).σ → TM2.Stmt (Alpha b) L (State b)
  | .push k g q => .push (.inr ⟨i,k⟩) (fun v => g (v.2 i)) (translate b i f ret q)
  | .pop k g q => .pop (.inr ⟨i,k⟩)
      (fun v a => (none, update v.2 i (g (v.2 i) a))) (translate b i f ret q)
  | .peek k g q => .peek (.inr ⟨i,k⟩)
      (fun v a => (none, update v.2 i (g (v.2 i) a))) (translate b i f ret q)
  | .load g q => .load (fun v => (none, update v.2 i (g (v.2 i)))) (translate b i f ret q)
  | .branch g q t => .branch (fun v => g (v.2 i)) (translate b i f ret q) (translate b i f ret t)
  | .goto g => .goto (fun v => f (g (v.2 i)))
  | .halt => .goto fun _ => ret

lemma translate_aux (b : Bank) (i : Port) (f : (b.M i).Λ → L) (ret : L)
    (s : Mem) (q : TM2.Stmt (b.M i).Γ (b.M i).Λ (b.M i).σ)
    (v : (b.M i).σ) (S : LocalStk (b.M i)) :
    TM2.stepAux (translate b i f ret q) (none, update (emptyVar b).2 i v)
      (bankStk (b := b) (i := i) s S) =
    inside b i f ret s (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k g q ih =>
    simp only [translate, TM2.stepAux, bank_edit, bank_get, update_self]
    apply ih
  | peek k g q ih =>
    simp only [translate, TM2.stepAux, bank_get, update_self, update_idem]
    apply ih
  | pop k g q ih =>
    simp only [translate, TM2.stepAux, bank_get, bank_edit, update_self, update_idem]
    apply ih
  | load g q ih =>
    simp only [translate, TM2.stepAux, update_self, update_idem]
    apply ih
  | branch g q t ih ih' =>
    simp only [translate, TM2.stepAux, update_self]
    cases g v
    · apply ih'
    · apply ih
  | goto g => simp only [translate, TM2.stepAux, update_self]; rfl
  | halt => rfl

lemma translate_iter (b : Bank) (i : Port) (f : (b.M i).Λ → L) (ret : L)
    (s : Mem) (c : Code b L) (hc : ∀ l, c (f l) = translate b i f ret ((b.M i).m l))
    (x y : (b.M i).Cfg) (n : ℕ) (h : (flip bind (b.M i).step)^[n] (some x) = some y) :
    PathTo c (inside b i f ret s x) (inside b i f ret s y) n := by
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst y
    exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    rcases x with ⟨_ | l,v,S⟩
    · change (flip bind (b.M i).step)^[n] none = some y at h
      have he : ∀ m, (flip bind (b.M i).step)^[m] none = none := by
        intro m
        induction m with
        | zero => rfl
        | succ m hm => rw [Function.iterate_succ_apply]; exact hm
      rw [he] at h
      cases h
    · have hs : PathTo c (inside b i f ret s ⟨some l,v,S⟩)
          (inside b i f ret s (TM2.stepAux ((b.M i).m l) v S)) 1 := by
        apply PathTo.one
        change TM2.stepAux (c (f l)) _ _ = _
        rw [hc]
        apply translate_aux
      exact (hs.trans (ih _ h)).mono (by omega)

def lone (M : FinTM2) (k : M.K) (a : List (M.Γ k)) : LocalStk M :=
  update (fun _ => []) k a

lemma lone_here (M : FinTM2) (k : M.K) (a : List (M.Γ k)) : lone M k a k = a :=
  update_self ..

lemma lone_nil (M : FinTM2) (k : M.K) : lone M k [] = fun _ => [] := by
  funext j
  by_cases h : j = k
  · subst j; exact lone_here ..
  · exact update_of_ne h ..

lemma lone_edit (M : FinTM2) (k : M.K) (a d : List (M.Γ k)) :
    update (lone M k a) k d = lone M k d := by simp [lone]

lemma init_lone (M : FinTM2) (a : List (M.Γ M.k₀)) :
    initList M a = ⟨some M.main, M.initialState, lone M M.k₀ a⟩ := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = M.k₀
  · subst k; rw [dif_pos rfl, lone_here]; rfl
  · rw [dif_neg h, lone, update_of_ne h]

lemma halt_lone (M : FinTM2) (a : List (M.Γ M.k₁)) :
    haltList M a = ⟨none, M.initialState, lone M M.k₁ a⟩ := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = M.k₁
  · subst k; rw [dif_pos rfl, lone_here]; rfl
  · rw [dif_neg h, lone, update_of_ne h]

def feed (b : Bank) (i : Port) (again next : L) : TM2.Stmt (Alpha b) L (State b) :=
  .pop (.inl .io) (fun v a => (a, v.2))
    (.branch (fun v => v.1.isSome)
      (.push (.inr ⟨i,(b.M i).k₀⟩) (fun v => b.loadIn i (v.1.getD none))
        (.load (fun _ => emptyVar b) (.goto fun _ => again)))
      (.load (fun _ => emptyVar b) (.goto fun _ => next)))

def drain (b : Bank) (i : Port) (again next : L) : TM2.Stmt (Alpha b) L (State b) :=
  .pop (.inr ⟨i,(b.M i).k₁⟩) (fun v a => (a.map (b.readOut i), v.2))
    (.branch (fun v => v.1.isSome)
      (.push (.inl .io) (fun v => v.1.getD none)
        (.load (fun _ => emptyVar b) (.goto fun _ => again)))
      (.load (fun _ => emptyVar b) (.goto fun _ => next)))

abbrev call (b : Bank) (i : Port) : Block b where
  Lab := Bool ⊕ (b.M i).Λ
  fin := inferInstance
  first := .inl false
  body := fun f ret l => match l with
    | .inl false => feed b i (f (.inl false)) (f (.inr (b.M i).main))
    | .inl true => drain b i (f (.inl true)) ret
    | .inr l => translate b i (f ∘ Sum.inr) (f (.inl true)) ((b.M i).m l)

abbrev loaded (b : Bank) (i : Port) (l : L) (s : Mem) (a : Word)
    (acc : List ((b.M i).Γ (b.M i).k₀)) : Config b L :=
  ⟨some l, emptyVar b, bankStk (b := b) (i := i) {s with io := a}
    (lone (b.M i) (b.M i).k₀ acc)⟩

abbrev emptied (b : Bank) (i : Port) (l : L) (s : Mem)
    (a : List ((b.M i).Γ (b.M i).k₁)) (acc : Word) : Config b L :=
  ⟨some l, emptyVar b, bankStk (b := b) (i := i) {s with io := acc}
    (lone (b.M i) (b.M i).k₁ a)⟩

lemma run_feed (b : Bank) (i : Port) (s : Mem) (c : Code b L) (l next : L)
    (hc : c l = feed b i l next) (a : Word) (acc : List ((b.M i).Γ (b.M i).k₀)) :
    PathTo c (loaded b i l s a acc)
      (loaded b i next s [] (a.reverse.map (b.loadIn i) ++ acc)) (a.length * 2 + 1) := by
  induction a generalizing acc with
  | nil =>
    apply PathTo.one
    rw [hc, feed, TM2.stepAux, bank_io]
    rfl
  | cons x xs ih =>
    have h : PathTo c (loaded b i l s (x :: xs) acc)
        (loaded b i l s xs (b.loadIn i x :: acc)) 1 := by
      apply PathTo.one
      rw [hc, feed, TM2.stepAux, bank_io]
      simp only [TM2.stepAux, bank_get, lone_here, bank_edit, lone_edit]
      rfl
    rw [List.reverse_cons, List.map_append, List.append_assoc, List.length_cons]
    exact (h.trans (ih (b.loadIn i x :: acc))).mono (by omega)

lemma run_drain (b : Bank) (i : Port) (s : Mem) (c : Code b L) (l next : L)
    (hc : c l = drain b i l next) (a : List ((b.M i).Γ (b.M i).k₁)) (acc : Word) :
    PathTo c (emptied b i l s a acc)
      (start b next {s with io := a.reverse.map (b.readOut i) ++ acc}) (a.length * 2 + 1) := by
  induction a generalizing acc with
  | nil =>
    apply PathTo.one
    rw [hc, drain, TM2.stepAux, bank_get, lone_here, bank_edit, lone_edit]
    simp only [List.tail_nil, lone_nil, bank_empty]
    rfl
  | cons x xs ih =>
    have h : PathTo c (emptied b i l s (x :: xs) acc)
        (emptied b i l s xs (b.readOut i x :: acc)) 1 := by
      apply PathTo.one
      rw [hc, drain, TM2.stepAux, bank_get, lone_here, bank_edit, lone_edit]
      simp only [TM2.stepAux, bank_io]
      rfl
    rw [List.reverse_cons, List.map_append, List.append_assoc, List.length_cons]
    exact (h.trans (ih (b.readOut i x :: acc))).mono (by omega)

def Works (b : Bank) (i : Port) (a d : Word) (n : ℕ) : Prop :=
  ∃ out, List.map (b.readOut i) out = d ∧
    Nonempty (TM2OutputsInTime (b.M i) (a.map (b.loadIn i)) (some out) n)

lemma run_call {a d : Word} {n : ℕ} (s : Mem) (h : Works b i a d n) :
    Runs (call b i) {s with io := a.reverse} {s with io := d.reverse}
      (2 * a.length + n + 2 * d.length + 2) := by
  intro L c f ret hc
  obtain ⟨out,rfl,⟨ev⟩⟩ := h
  have h₁ := run_feed b i s c (f (.inl false)) (f (.inr (b.M i).main))
    (hc (.inl false)) a.reverse []
  have h₂ := translate_iter b i (f ∘ Sum.inr) (f (.inl true)) {s with io := []} c
    (fun l => hc (.inr l)) (initList (b.M i) (a.map (b.loadIn i))) (haltList (b.M i) out)
    ev.steps ev.evals_in_steps
  have h₃ := run_drain b i s c (f (.inl true)) ret (hc (.inl true)) out []
  have he : update (emptyVar b).2 i (b.M i).initialState = (emptyVar b).2 := by
    exact update_eq_self i (emptyVar b).2
  simp only [loaded, lone_nil, bank_empty, List.reverse_reverse, List.append_nil,
    List.length_reverse] at h₁
  simp only [init_lone, halt_lone, inside, he] at h₂
  simp only [List.append_nil, List.map_reverse] at h₃
  apply (h₁.trans (h₂.trans h₃)).mono
  rw [List.length_map]
  have := ev.steps_le_m
  omega

/-- Finish a closed block with a single halt instruction. -/
abbrev link {b : Bank} (P : Block b) : FinTM2 where
  K := Keys b
  kFin := inferInstance
  kDecidableEq := inferInstance
  k₀ := .inl .io
  k₁ := .inl .io
  Γ := Alpha b
  Γk₀Fin := inferInstanceAs (Fintype Sym)
  σ := State b
  σFin := inferInstance
  initialState := emptyVar b
  Λ := Option P.Lab
  ΛFin := by letI := P.fin; infer_instance
  main := some P.first
  m := fun l => match l with
    | none => .halt
    | some l => P.body some none l

def ebBit (a : Bool) : Word := [some a]

lemma closed_run (P : Block b) (a d : Word) (n : ℕ)
    (h : Runs P {io := a} {io := d} n) :
    Nonempty (TM2OutputsInTime (link P) a (some d) (n+1)) := by
  let c : Code b (Option P.Lab) := (link P).m
  have hr := h _ c some none (fun _ => rfl)
  have he : PathTo c (start b none {io := d}) ⟨none, emptyVar b, clean b {io := d}⟩ 1 :=
    PathTo.one rfl
  have hi : initList (link P) a = start b (some P.first) {io := a} := by
    rw [init_lone]
    unfold start
    congr 1
    funext k
    change update (fun j : Keys b => ([] : List (Alpha b j))) (.inl .io) a k = clean b {io := a} k
    rcases k with r | r
    · cases r <;> rfl
    · rfl
  have hd : haltList (link P) d = (⟨none, emptyVar b, clean b {io := d}⟩ : Config b (Option P.Lab)) := by
    rw [halt_lone]
    congr 1
    funext k
    change update (fun j : Keys b => ([] : List (Alpha b j))) (.inl .io) d k = clean b {io := d} k
    rcases k with r | r
    · cases r <;> rfl
    · rfl
  obtain ⟨m,hm,hstep⟩ := hr.trans he
  refine ⟨⟨⟨m, ?_⟩, hm⟩⟩
  change (flip bind (link P).step)^[m] (some (initList (link P) a)) = some (haltList (link P) d)
  rw [hi, hd]
  exact hstep

/-! ## Linear stack operations and the polynomial counter -/

variable {b : Bank}

abbrev unary (n : ℕ) : Word := List.replicate n none
def discard (r : Reg) : Act := .pop r fun _ => .done
def move (r d : Reg) : Act := .pop r fun a => .push d (a.getD none) .done
def dup (r d e : Reg) : Act :=
  .pop r fun a => .push d (a.getD none) (.push e (a.getD none) .done)
def sweep (r : Reg) (a : Act) : Block b := loop r Option.isSome (atom a)

lemma run_sweep (b : Bank) (r : Reg) (q : Act) (F : Word → Word → Word → Mem)
    (get : ∀ x y z, (F x y z).atR r = x)
    (step : ∀ a x y z, q.exec (F (a :: x) y z) = F x (a :: y) (a :: z))
    (x y z : Word) :
    Runs (sweep (b := b) r q) (F x y z) (F [] (x.reverse ++ y) (x.reverse ++ z))
      (2*x.length+1) := by
  induction x generalizing y z with
  | nil => exact run_stop (by rw [get]; rfl)
  | cons a x ih =>
    have ha := run_atom b q (F (a :: x) y z)
    rw [step] at ha
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact (run_more (p := Option.isSome) (r := r) (by rw [get]; rfl) ha
      (ih (a :: y) (a :: z))).mono (by omega)

abbrev op_io_tmp : Block b := sweep .io (move .io .tmp)

lemma go_io_tmp (b : Bank) (s : Mem) (x y : Word) :
    Runs (op_io_tmp (b := b)) {s with io := x, tmp := y}
      {s with io := [], tmp := x.reverse ++ y} (2*x.length+1) :=
  run_sweep b .io (move .io .tmp) (fun x y _ => {s with io := x, tmp := y})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) x y []

abbrev op_tmp_buf : Block b := sweep .tmp (move .tmp .buf)

lemma go_tmp_buf (b : Bank) (s : Mem) (x y : Word) :
    Runs (op_tmp_buf (b := b)) {s with tmp := x, buf := y}
      {s with tmp := [], buf := x.reverse ++ y} (2*x.length+1) :=
  run_sweep b .tmp (move .tmp .buf) (fun x y _ => {s with tmp := x, buf := y})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) x y []

abbrev op_buf_io : Block b := sweep .buf (move .buf .io)

lemma go_buf_io (b : Bank) (s : Mem) (x y : Word) :
    Runs (op_buf_io (b := b)) {s with buf := x, io := y}
      {s with buf := [], io := x.reverse ++ y} (2*x.length+1) :=
  run_sweep b .buf (move .buf .io) (fun x y _ => {s with buf := x, io := y})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) x y []

abbrev op_tmp_x : Block b := sweep .tmp (move .tmp .x)

lemma go_tmp_x (b : Bank) (s : Mem) (x y : Word) :
    Runs (op_tmp_x (b := b)) {s with tmp := x, x := y}
      {s with tmp := [], x := x.reverse ++ y} (2*x.length+1) :=
  run_sweep b .tmp (move .tmp .x) (fun x y _ => {s with tmp := x, x := y})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) x y []

abbrev op_tmp_m : Block b := sweep .tmp (move .tmp .m)

lemma go_tmp_m (b : Bank) (s : Mem) (x y : Word) :
    Runs (op_tmp_m (b := b)) {s with tmp := x, m := y}
      {s with tmp := [], m := x.reverse ++ y} (2*x.length+1) :=
  run_sweep b .tmp (move .tmp .m) (fun x y _ => {s with tmp := x, m := y})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) x y []

abbrev op_len_m : Block b := sweep .len (move .len .m)

lemma go_len_m (b : Bank) (s : Mem) (x y : Word) :
    Runs (op_len_m (b := b)) {s with len := x, m := y}
      {s with len := [], m := x.reverse ++ y} (2*x.length+1) :=
  run_sweep b .len (move .len .m) (fun x y _ => {s with len := x, m := y})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) x y []

abbrev op_buf_len : Block b := sweep .buf (move .buf .len)

lemma go_buf_len (b : Bank) (s : Mem) (x y : Word) :
    Runs (op_buf_len (b := b)) {s with buf := x, len := y}
      {s with buf := [], len := x.reverse ++ y} (2*x.length+1) :=
  run_sweep b .buf (move .buf .len) (fun x y _ => {s with buf := x, len := y})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) x y []

abbrev op_rev_io : Block b := sweep .rev (move .rev .io)

lemma go_rev_io (b : Bank) (s : Mem) (x y : Word) :
    Runs (op_rev_io (b := b)) {s with rev := x, io := y}
      {s with rev := [], io := x.reverse ++ y} (2*x.length+1) :=
  run_sweep b .rev (move .rev .io) (fun x y _ => {s with rev := x, io := y})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) x y []

abbrev op_m_tmp_len : Block b := sweep .m (dup .m .tmp .len)

lemma go_m_tmp_len (b : Bank) (s : Mem) (x y z : Word) :
    Runs (op_m_tmp_len (b := b)) {s with m := x, tmp := y, len := z}
      {s with m := [], tmp := x.reverse ++ y, len := x.reverse ++ z} (2*x.length+1) :=
  run_sweep b .m (dup .m .tmp .len) (fun x y z => {s with m := x, tmp := y, len := z})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) x y z

abbrev op_m_tmp_cnt : Block b := sweep .m (dup .m .tmp .cnt)

lemma go_m_tmp_cnt (b : Bank) (s : Mem) (x y z : Word) :
    Runs (op_m_tmp_cnt (b := b)) {s with m := x, tmp := y, cnt := z}
      {s with m := [], tmp := x.reverse ++ y, cnt := x.reverse ++ z} (2*x.length+1) :=
  run_sweep b .m (dup .m .tmp .cnt) (fun x y z => {s with m := x, tmp := y, cnt := z})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) x y z

abbrev op_y : Block b := sweep .y (discard .y)

lemma go_y (b : Bank) (s : Mem) (x : Word) :
    Runs (op_y (b := b)) {s with y := x}
      {s with y := []} (2*x.length+1) :=
  run_sweep b .y (discard .y) (fun x _ _ => {s with y := x})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) x [] []

abbrev op_m : Block b := sweep .m (discard .m)

lemma go_m (b : Bank) (s : Mem) (x : Word) :
    Runs (op_m (b := b)) {s with m := x}
      {s with m := []} (2*x.length+1) :=
  run_sweep b .m (discard .m) (fun x _ _ => {s with m := x})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) x [] []

def turn : Block b := chain op_io_tmp (chain op_tmp_buf op_buf_io)

lemma go_turn (b : Bank) (s : Mem) (a : Word) :
    Runs (turn (b := b)) {s with io := a, tmp := [], buf := []}
      {s with io := a.reverse, tmp := [], buf := []} (6*a.length+3) := by
  have h := go_io_tmp b {s with buf := []} a []
  have g := go_tmp_buf b {s with io := []} a.reverse []
  have t := go_buf_io b {s with tmp := []} a []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h g t
  exact (h.chain (g.chain t)).mono (by omega)

def addSize : Block b := sweep .x (.pop .x fun a =>
  .push .tmp (a.getD none) (.push .buf none .done))

lemma addSize_spec (b : Bank) (s : Mem) (x t : Word) (k : ℕ) :
    Runs (addSize (b := b)) {s with x := x, tmp := t, buf := unary k}
      {s with x := [], tmp := x.reverse ++ t, buf := unary (x.length+k)} (2*x.length+1) := by
  induction x generalizing t k with
  | nil => simp only [List.reverse_nil, List.nil_append, List.length_nil, zero_add]; exact run_stop rfl
  | cons a x ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.succ_add, ← Nat.add_succ]
    refine (run_more (n := 1) (r := .x) (p := Option.isSome) ?_ ?_ (ih (a :: t) (k+1))).mono ?_
    · rfl
    · exact run_atom b _ _
    · omega

def timesBody : Block b := chain (atom (discard .len)) (chain addSize op_tmp_x)

lemma one_times (b : Bank) (s : Mem) (x : Word) (k m : ℕ) :
    Runs (timesBody (b := b)) {s with x := x, len := unary (m+1), buf := unary k, tmp := []}
      {s with x := x, len := unary m, buf := unary (x.length+k), tmp := []} (4*x.length+3) := by
  have h := go_tmp_x b {s with len := unary m, buf := unary (x.length+k)} x.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h
  have g := addSize_spec b {s with len := unary m} x [] k
  rw [List.append_nil] at g
  have t := run_atom b (discard .len) {s with x := x, len := unary (m+1), buf := unary k, tmp := []}
  rw [show (discard .len).exec {s with x := x, len := unary (m+1), buf := unary k, tmp := []} = {s with x := x, len := unary m, buf := unary k, tmp := []}
    from (by simp [discard, Act.exec, Mem.atR, Mem.put, unary])] at t
  exact (t.chain (g.chain h)).mono (by omega)

def timesLoop : Block b := loop .len Option.isSome timesBody

lemma times_spec (b : Bank) (s : Mem) (x : Word) (k m : ℕ) :
    Runs (timesLoop (b := b)) {s with x := x, len := unary m, buf := unary k, tmp := []}
      {s with x := x, len := [], buf := unary (m*x.length+k), tmp := []}
      (m*(4*x.length+4)+1) := by
  induction m generalizing k with
  | zero =>
    simp only [zero_mul, zero_add]
    exact run_stop rfl
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_assoc, Nat.succ_mul]
    refine (run_more ?_ (one_times b s x k m) (ih (x.length+k))).mono ?_
    · simp [Mem.atR, unary, List.replicate_succ]
    · omega

def timesX : Block b := chain timesLoop op_buf_len

lemma timesX_spec (b : Bank) (s : Mem) (x : Word) (m : ℕ) :
    Runs (timesX (b := b)) {s with x := x, len := unary m, buf := [], tmp := []}
      {s with x := x, len := unary (m*x.length), buf := [], tmp := []}
      (m*(6*x.length+4)+2) := by
  have h := times_spec b s x 0 m
  rw [Nat.add_zero] at h
  have g := go_buf_len b {s with x := x, tmp := []} (unary (m*x.length)) []
  simp only [unary, List.reverse_replicate, List.length_replicate, List.append_nil] at g
  exact (h.chain g).mono (by nlinarith)

open Polynomial

def constLen : ℕ → Act
  | 0 => .done
  | a+1 => .push .len none (constLen a)

lemma constLen_spec (s : Mem) (a k : ℕ) :
    (constLen a).exec {s with len := unary k} = {s with len := unary (a+k)} := by
  induction a generalizing k with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add, ← Nat.add_succ, ← ih, constLen, Act.exec]
    simp only [Mem.atR, Mem.put, unary, List.replicate_succ]

def powerProgram (a : ℕ) : ℕ → Block b
  | 0 => atom (constLen a)
  | n+1 => chain (powerProgram a n) timesX

noncomputable def powerTime (a : ℕ) : ℕ → Polynomial ℕ
  | 0 => C 1
  | n+1 => powerTime a n + C a * X^n * (C 6*X+C 4) + C 2

lemma power_spec (b : Bank) (s : Mem) (x : Word) (a n : ℕ) :
    Runs (powerProgram (b := b) a n) {s with x := x, len := [], buf := [], tmp := []}
      {s with x := x, len := unary (a*x.length^n), buf := [], tmp := []}
      ((powerTime a n).eval x.length) := by
  induction n with
  | zero =>
    rw [powerTime, eval_C, pow_zero, mul_one]
    have h := run_atom b (constLen a) {s with x := x, len := unary 0, buf := [], tmp := []}
    rw [constLen_spec {s with x := x, buf := [], tmp := []} a 0, Nat.add_zero] at h
    exact h
  | succ n ih =>
    simp only [powerTime, eval_add, eval_mul, eval_C, eval_X, eval_pow, pow_succ, ← mul_assoc]
    exact (ih.chain (timesX_spec b s x (a*x.length^n))).mono (by nlinarith)

lemma clock_program (b : Bank) (p : Polynomial ℕ) :
    ∃ (P : Block b) (T : Polynomial ℕ), ∀ (s : Mem) (x : Word) (k : ℕ),
      Runs P {s with x := x, len := [], buf := [], tmp := [], m := unary k}
        {s with x := x, len := [], buf := [], tmp := [], m := unary (p.eval x.length + k)}
        (T.eval x.length) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,T,h⟩ := hp
    obtain ⟨Q,U,g⟩ := hq
    refine ⟨chain Q P, U+T, fun s x k => ?_⟩
    rw [eval_add, eval_add, Nat.add_assoc]
    exact (g s x k).chain (h s x _)
  | monomial n a =>
    refine ⟨chain (powerProgram a n) op_len_m, powerTime a n + (C 2 * (C a * X^n) + C 1),
      fun s x k => ?_⟩
    have h := go_len_m b {s with x := x, buf := [], tmp := []} (unary (a*x.length^n)) (unary k)
    simp only [unary, List.reverse_replicate, List.length_replicate, ← List.replicate_add] at h
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_monomial]
    exact (power_spec b {s with m := unary k} x a n).chain h

/-! ## Fixed-width words with implicit zero extension -/

variable {b : Bank}
abbrev pack (xs : List Bool) : Word := xs.map some
abbrev hd0 (xs : List Bool) := xs.head?.getD false

lemma val_step (x : List Bool) : toNat x = Nat.bit (hd0 x) (toNat x.tail) := by
  cases x with
  | nil => rfl
  | cons a x => cases a <;> simp [hd0, toNat, Nat.bit_val]

def popBit (a : Option Sym) : Bool := (a.getD none).getD false
def strip : Block b := loop .rev (fun a => a == some (some false)) (atom (discard .rev))

lemma strip_spec (b : Bank) (s : Mem) (xs : List Bool) :
    Runs (strip (b := b)) {s with rev := pack xs} {s with rev := pack (stripFalse xs)}
      (2*xs.length+1) := by
  unfold strip
  induction xs with
  | nil => exact run_stop rfl
  | cons a xs ih =>
    cases a
    · exact (run_more (r := .rev) (p := fun a => a == some (some false)) rfl
        (run_atom b (discard .rev) {s with rev := pack (false :: xs)}) ih).mono
          (by rw [List.length_cons]; omega)
    · exact (run_stop (s := {s with rev := pack (true :: xs)}) (P := atom (b := b) (discard .rev))
        (r := .rev) (p := fun a => a == some (some false)) rfl).mono (by omega)

def invoke (b : Bank) (i : Port) := chain turn (chain (call b i) turn)

lemma invoke_spec {i : Port} {a d : Word} {n : ℕ} (s : Mem) (h : Works b i a d n) :
    Runs (invoke b i) {s with io := a, tmp := [], buf := []}
      {s with io := d, tmp := [], buf := []} (8*a.length+n+8*d.length+8) := by
  have t := go_turn b s d.reverse
  rw [List.reverse_reverse, List.length_reverse] at t
  exact ((go_turn b s a).chain ((run_call {s with tmp := [], buf := []} h).chain t)).mono (by omega)

def splitField (d : Reg) : Block b :=
  chain (loop .io (fun a => (a.getD none).isSome) (atom (move .io d))) (atom (discard .io))


lemma split_x (b : Bank) (s : Mem) (x : List Bool) (a t : Word) :
    Runs (splitField (b := b) .x) {s with io := pack x ++ none :: t, x := a}
      {s with io := t, x := (pack x).reverse ++ a} (2*x.length+2) := by
  have g : Runs (loop (b := b) .io (fun v => (v.getD none).isSome) (atom (move .io .x)))
      {s with io := pack x ++ none :: t, x := a}
      {s with io := none :: t, x := (pack x).reverse ++ a} (2*x.length+1) := by
    induction x generalizing a with
    | nil => exact run_stop rfl
    | cons h x ih =>
      simp only [pack, List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc,
        List.length_cons]
      exact (run_more (p := fun v => (v.getD none).isSome) (r := .io) rfl
        (run_atom b (move .io .x) {s with io := some h :: (pack x ++ none :: t), x := a})
        (ih (some h :: a))).mono (by omega)
  exact g.chain (run_atom b (discard .io) {s with io := none :: t, x := (pack x).reverse ++ a})

/-! ## The three callable machines and a common cost bound -/

open Polynomial

abbrev width (x : ℕ) : ℕ := (encodeNat x).length

lemma fits (x : ℕ) : x < 2^width x := by
  simpa [toNat_encodeNat] using toNat_lt_two_pow (encodeNat x)

lemma width_mono {x y : ℕ} (h : x ≤ y) : width x ≤ width y :=
  encodeNat_length_le_of_lt_two_pow (lt_of_le_of_lt h (fits y))

lemma pair_width {x y k : ℕ} (hx : width x ≤ k) (hy : width y ≤ k) :
    width (Nat.pair x y) ≤ 2*k := by
  apply encodeNat_length_le_of_lt_two_pow
  rw [Nat.mul_comm, pow_mul]
  apply (Nat.pair_lt_max_add_one_sq _ _).trans_le
  apply Nat.pow_le_pow_left
  exact max_lt ((fits x).trans_le (Nat.pow_le_pow_right (by decide) hx))
    ((fits y).trans_le (Nat.pow_le_pow_right (by decide) hy))

lemma eb_len (x : ℕ) : (ebNat x).length = width x := List.length_map some

lemma pair_len (x y : ℕ) : (ebPair (x,y)).length = width x + 1 + width y := by
  simp only [ebPair, List.length_append, List.length_singleton, eb_len]

noncomputable def U : TM2ComputableInPolyTime ebNat ebPair Nat.unpair := by
  have e : unpairFinishFn ∘ sqrtRemFn = Nat.unpair :=
    funext fun x => (unpair_eq_branch x).symm
  exact e ▸ seqComp sqrtRemTM unpairFinishTM

noncomputable def J : TM2ComputableInPolyTime ebPair ebNat (fun p => Nat.pair p.1 p.2) := by
  have e : mulAddFn ∘ pairBranchFn = fun p : ℕ × ℕ => Nat.pair p.1 p.2 := by
    funext ⟨a,d⟩
    rw [pair_eq_mulAdd]
    simp only [Function.comp_apply, pairBranchFn, mulAddFn]
    split_ifs <;> rfl
  exact e ▸ seqComp pairBranchTM mulAddTM

structure Socket where
  tm : FinTM2
  input : Sym → tm.Γ tm.k₀
  output : tm.Γ tm.k₁ → Sym

def plug {α β γ : Type} {ea : α → Word} {ed : β → List γ} {f : α → β}
    (M : TM2ComputableInPolyTime ea ed f) (g : γ → Sym) : Socket :=
  ⟨M.tm, M.inputAlphabet.symm, g ∘ M.outputAlphabet⟩

variable {V : ℕ → ℕ} {b : Bank}

abbrev Referee (V : ℕ → ℕ) := TM2ComputableInPolyTime ebNat encodeNat V

noncomputable def sockets (M : Referee V) : Port → Socket
  | .split => plug U id
  | .join => plug J id
  | .test => plug M some

noncomputable def banks (M : Referee V) : Bank :=
  ⟨fun i => (sockets M i).tm, fun i => (sockets M i).input, fun i => (sockets M i).output⟩

lemma read_after_write {α γ : Type} (e : α ≃ γ) (x : List γ) (g : γ → Sym) :
    (x.map e.symm).map (g ∘ e) = x.map g := by simp [List.map_map, Function.comp_def]

lemma split_works (M : Referee V) (x y : ℕ) :
    Works (banks M) .split (ebNat (Nat.pair x y)) (ebPair (x,y))
      (U.time.eval (ebNat (Nat.pair x y)).length) := by
  have h := U.outputsFun (Nat.pair x y)
  rw [Nat.unpair_pair] at h
  refine ⟨_, ?_, ⟨h⟩⟩
  exact (read_after_write U.outputAlphabet (ebPair (x,y)) id).trans (List.map_id _)

lemma join_works (M : Referee V) (x y : ℕ) :
    Works (banks M) .join (ebPair (x,y)) (ebNat (Nat.pair x y))
      (J.time.eval (ebPair (x,y)).length) := by
  refine ⟨_, ?_, ⟨J.outputsFun (x,y)⟩⟩
  exact (read_after_write J.outputAlphabet (ebNat (Nat.pair x y)) id).trans (List.map_id _)

lemma test_works (M : Referee V) (x : ℕ) :
    Works (banks M) .test (ebNat x) (ebNat (V x)) (M.time.eval (ebNat x).length) := by
  refine ⟨_, ?_, ⟨M.outputsFun x⟩⟩
  exact read_after_write M.outputAlphabet (encodeNat (V x)) some

def Fast (b : Bank) (i : Port) (a d : Word) (t : ℕ) : Prop :=
  ∀ s : Mem, Runs (invoke b i) {s with io := a, tmp := [], buf := []}
    {s with io := d, tmp := [], buf := []} t

structure Ready (b : Bank) (V : ℕ → ℕ) (B T : ℕ) : Prop where
  split : ∀ x y, width (Nat.pair x y) ≤ B →
    Fast b .split (ebNat (Nat.pair x y)) (ebPair (x,y)) T
  join : ∀ x y, width x ≤ 2*B → width y ≤ 2*B →
    Fast b .join (ebPair (x,y)) (ebNat (Nat.pair x y)) T
  size : ∀ x, width x ≤ 4*B → width (V x) ≤ T
  test : ∀ x, width x ≤ 4*B → Fast b .test (ebNat x) (ebNat (V x)) T

noncomputable def span (M : Referee V) : Polynomial ℕ :=
  let q : Polynomial ℕ := C 4*X + C 1
  q + C (maxPush M.tm) * M.time.comp q

lemma size_bound (M : Referee V) {x B : ℕ} (h : width x ≤ 4*B) :
    width (V x) ≤ (span M).eval B := by
  have g := output_len_le M.tm _ _ _ (M.outputsFun x)
  simp only [List.length_map, eb_len] at g
  simp only [span, eval_add, eval_mul, eval_comp, eval_C, eval_X]
  exact g.trans (Nat.add_le_add (by omega)
    (Nat.mul_le_mul_left _ (poly_eval_mono M.time (by omega))))

noncomputable def fee (M : Referee V) : Polynomial ℕ :=
  let q : Polynomial ℕ := C 4*X + C 1
  U.time.comp q + J.time.comp q + M.time.comp q + C 16*q + C 8 + C 8*span M

lemma ready (M : Referee V) (B : ℕ) : Ready (banks M) V B ((fee M).eval B) := by
  have aux (i : Port) (a d : Word) (p : Polynomial ℕ)
      (h : Works (banks M) i a d (p.eval a.length)) (ha : a.length ≤ 4*B+1)
      (hd : d.length ≤ 4*B+1 + (span M).eval B) (hp : p = U.time ∨ p = J.time ∨ p = M.time) :
      Fast (banks M) i a d ((fee M).eval B) := by
    intro s
    apply (invoke_spec s h).mono
    have e := poly_eval_mono p ha
    simp only [fee, eval_add, eval_mul, eval_comp, eval_C, eval_X]
    rcases hp with rfl | rfl | rfl <;> omega
  constructor
  · intro x y h
    have hx := (width_mono (Nat.left_le_pair x y)).trans h
    have hy := (width_mono (Nat.right_le_pair x y)).trans h
    exact aux _ _ _ _ (split_works M x y) (by rw [eb_len]; omega) (by rw [pair_len]; omega)
      (.inl rfl)
  · intro x y hx hy
    have hp := pair_width hx hy
    exact aux _ _ _ _ (join_works M x y) (by rw [pair_len]; omega) (by rw [eb_len]; omega)
      (.inr (.inl rfl))
  · intro x hx
    have hs := size_bound M hx
    simp only [fee, eval_add, eval_mul, eval_comp, eval_C, eval_X]
    omega
  · intro x hx
    have hs := size_bound M hx
    exact aux _ _ _ _ (test_works M x) (by rw [eb_len]; omega)
      (by rw [eb_len]; omega) (.inr (.inr rfl))
def fill_len : Block b := chain op_m_tmp_len op_tmp_m

lemma fill_len_spec (b : Bank) (s : Mem) (m : ℕ) :
    Runs (fill_len (b := b)) {s with m := unary m, len := [], tmp := []}
      {s with m := unary m, len := unary m, tmp := []} (4*m+2) := by
  have g := go_m_tmp_len b s (unary m) [] []
  have h := go_tmp_m b {s with len := unary m} (unary m) []
  simp only [unary, List.reverse_replicate, List.append_nil, List.length_replicate] at g h
  exact (g.chain h).mono (by omega)

def fill_cnt : Block b := chain op_m_tmp_cnt op_tmp_m

lemma fill_cnt_spec (b : Bank) (s : Mem) (m : ℕ) :
    Runs (fill_cnt (b := b)) {s with m := unary m, cnt := [], tmp := []}
      {s with m := unary m, cnt := unary m, tmp := []} (4*m+2) := by
  have g := go_m_tmp_cnt b s (unary m) [] []
  have h := go_tmp_m b {s with cnt := unary m} (unary m) []
  simp only [unary, List.reverse_replicate, List.append_nil, List.length_replicate] at g h
  exact (g.chain h).mono (by omega)

noncomputable def runProgram (P : Block b) (S : Polynomial ℕ) (f : ℕ → Bool)
    (h : ∀ t, Runs P {io := ebNat t} {io := ebBit (f t)} (S.eval (width t))) :
    TM2ComputableInPolyTime ebNat ebBit f where
  tm := link P
  inputAlphabet := Equiv.refl Sym
  outputAlphabet := Equiv.refl Sym
  time := S + C 1
  outputsFun t := by
    change TM2OutputsInTime (link P) ((ebNat t).map id) (some ((ebBit (f t)).map id)) _
    rw [List.map_id, List.map_id, eval_add, eval_C, eb_len]
    exact Classical.choice (closed_run P _ _ _ (h t))

noncomputable def unliftBit : TM2ComputableInPolyTime ebBit encodeBool id where
  tm := unliftFinTM
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun n := by
    unfold TM2OutputsInTime
    have hinit : initList unliftFinTM ((ebBit n).map (Equiv.refl (Option Bool)).symm) =
        ⟨some .p1, none, mkUnliftStk (ebBit n) [] []⟩ :=
      (congrArg (initList unliftFinTM) (List.map_id (ebBit n))).trans
        (by unfold initList; congr 1; funext k; cases k <;> rfl)
    have hhalt : haltList unliftFinTM ((encodeBool n).map (Equiv.refl Bool).symm) =
        ⟨none, none, mkUnliftStk [] [] (encodeBool n)⟩ :=
      (congrArg (haltList unliftFinTM) (List.map_id (encodeBool n))).trans
        (by unfold haltList; congr 1; funext k; cases k <;> rfl)
    change EvalsToInTime unliftFinTM.step
      (initList unliftFinTM ((ebBit n).map (Equiv.refl (Option Bool)).symm))
      (some (haltList unliftFinTM ((encodeBool n).map (Equiv.refl Bool).symm))) _
    rw [hinit, hhalt]
    have h1 := unlift_p1 (encodeBool n) []
    have h2 := unlift_p2 (encodeBool n).reverse []
    simp only [List.append_nil, List.reverse_reverse] at h1 h2
    have hall := reach_trans h1 h2
    exact reach_to_inTime hall (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        ebBit, encodeBool, List.length_cons, List.length_nil, List.length_reverse,
        show (pure n : List Bool).length = 1 from rfl]
      omega)

/-! ## Reading the play

A pair consists of one move by each player. The first block of each
round uses the first bits, the other uses the second bits. Missing bits
are zero, so normalizing the input number preserves the extracted play.
-/

lemma bits_reverse (xs : List Bool) : bitsVal xs.reverse = toNat xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons, OMA.R_opg_p_vs_pspace_R1_H2_R7.bitsVal_append, ih]
    simp [bitsVal, toNat, add_comm]

def chosen (N m i : ℕ) : Bool :=
  decide (i / 2 / N < 2*m ∧ i % 2 = i / 2 / N % 2)

def selected (N m i : ℕ) (xs : List Bool) : ℕ :=
  toNat (((xs.zipIdx i).filter fun p => chosen N m p.2).map Prod.fst)

lemma selected_empty (N m i : ℕ) : selected N m i [] = 0 := rfl

lemma selected_cons (N m i : ℕ) (a : Bool) (xs : List Bool) :
    selected N m i (a :: xs) = if chosen N m i then
      2 * selected N m (i+1) xs + a.toNat else selected N m (i+1) xs := by
  simp only [selected, List.zipIdx_cons, List.filter_cons]
  cases chosen N m i <;> cases a <;> simp [toNat]

lemma head_val (xs : List Bool) :
    toNat xs = 2 * toNat xs.tail + (hd0 xs).toNat := by
  rw [val_step, Nat.bit_val]

lemma same_digits {xs ys : List Bool} (h : toNat xs = toNat ys) :
    hd0 xs = hd0 ys ∧ toNat xs.tail = toNat ys.tail := by
  rw [head_val xs, head_val ys] at h
  cases hx : hd0 xs <;> cases hy : hd0 ys <;> simp [hx,hy] at h ⊢ <;> omega

lemma selected_step (N m i : ℕ) (xs : List Bool) :
    selected N m i xs = if chosen N m i then
      2 * selected N m (i+1) xs.tail + (hd0 xs).toNat else selected N m (i+1) xs.tail := by
  cases xs with
  | nil => simp [hd0, selected_empty]
  | cons => exact selected_cons ..

lemma selected_congr (N m i : ℕ) (xs ys : List Bool) (h : toNat xs = toNat ys) :
    selected N m i xs = selected N m i ys := by
  by_cases he : xs = [] ∧ ys = []
  · rw [he.1,he.2]
  obtain ⟨h₁,h₂⟩ := same_digits h
  rw [selected_step N m i xs, selected_step N m i ys, h₁,
    selected_congr N m (i+1) xs.tail ys.tail h₂]
termination_by xs.length + ys.length
decreasing_by simp only [List.length_tail]; simp only [← List.length_eq_zero_iff] at he; omega

def lane (second : Bool) : ℕ → List Bool → List Bool
  | 0, _ => []
  | k+1, xs => (if second then hd0 xs.tail else hd0 xs) :: lane second k xs.tail.tail

lemma lane_length (a : Bool) (k : ℕ) (xs : List Bool) : (lane a k xs).length = k := by
  induction k generalizing xs <;> simp [lane, *]

lemma lane_empty (a : Bool) (k : ℕ) : toNat (lane a k []) = 0 := by
  induction k <;> simp [lane, hd0, toNat, *]

lemma pair_step (N m i j : ℕ) (xs : List Bool) (hi : i / N = j) (hj : j < 2*m) :
    selected N m (2*i) xs =
      2 * selected N m (2*(i+1)) xs.tail.tail +
        (if j%2 = 1 then hd0 xs.tail else hd0 xs).toNat := by
  rw [selected_step N m (2*i) xs, selected_step N m (2*i+1) xs.tail,
      show 2*i+1+1 = 2*(i+1) by omega]
  simp only [chosen, show 2*i/2 = i by omega, show (2*i+1)/2 = i by omega,
    show 2*i%2 = 0 by omega, show (2*i+1)%2 = 1 by omega, hi, hj, true_and, decide_eq_true_eq]
  rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with h | h <;> simp [h]

lemma tail_drop (xs : List Bool) : xs.tail = xs.drop 1 := by cases xs <;> rfl

lemma block_step (N m j : ℕ) (hj : j < 2*m) (xs : List Bool) :
    selected N m (2*(N*j)) xs =
      toNat (lane (decide (j%2 = 1)) N xs) +
        2^N * selected N m (2*(N*(j+1))) (xs.drop (2*N)) := by
  suffices ∀ (k i : ℕ) (ys : List Bool), N*j ≤ i → i+k = N*(j+1) →
      selected N m (2*i) ys =
        toNat (lane (decide (j%2 = 1)) k ys) +
          2^k * selected N m (2*(N*(j+1))) (ys.drop (2*k)) from
    this N (N*j) xs le_rfl (by ring)
  intro k
  induction k with
  | zero =>
    intro i ys _ hi
    simp only [Nat.add_zero] at hi
    simp [hi, lane, toNat]
  | succ k ih =>
    intro i ys hlo hhi
    have hp : 0 < N := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at hhi
    have hq : i / N = j := by
      apply Nat.div_eq_of_lt_le
      · rwa [mul_comm]
      · rw [mul_comm]; omega
    have hd : ys.drop (2*(k+1)) = ys.tail.tail.drop (2*k) := by
      rw [tail_drop, tail_drop, List.drop_drop, List.drop_drop,
          show 1+(1+2*k) = 2*(k+1) by omega]
    rw [pair_step N m i j ys hq hj, ih (i+1) ys.tail.tail (by omega) (by omega),
      hd, lane, head_val (_ :: _), pow_succ']
    simp only [hd0, List.head?_cons, Option.getD_some, List.tail_cons, decide_eq_true_eq]
    ring

/-! ## Reading a pair of blocks and overwriting one endpoint

The stack `io` holds the unread play, low bits first. The intermediate
stack `rhs` is reversed, so that transferring it restores this order.
The single cell in `buf` determines which of `w` and `z` is replaced.
-/

abbrev cell (a : Bool) : Word := [some a]

def grab : Act :=
  .pop .len fun _ => .pop .io fun a => .pop .io fun _ =>
    .push .rhs (some (popBit a)) .done

lemma grab_ok (b : Bank) (s : Mem) (k : ℕ) (xs : List Bool) (r : Word) :
    Runs (sweep (b := b) .len grab) {s with len := unary k, io := pack xs, rhs := r}
      {s with len := [], io := pack (xs.drop (2*k)), rhs := pack (lane false k xs).reverse ++ r}
      (2*k+1) := by
  unfold sweep
  induction k generalizing xs r with
  | zero => simp only [Nat.mul_zero,List.drop_zero,lane,List.reverse_nil]; exact run_stop rfl
  | succ k ih =>
    have h := run_atom b grab {s with len := unary (k+1), io := pack xs, rhs := r}
    have e : grab.exec {s with len := unary (k+1), io := pack xs, rhs := r} =
        {s with len := unary k, io := pack xs.tail.tail, rhs := some (hd0 xs) :: r} := by
      rw [unary,List.replicate_succ]
      rcases xs with _ | ⟨_,_ | ⟨_,_⟩⟩ <;> rfl
    rw [e] at h
    rw [show xs.drop (2*(k+1)) = xs.tail.tail.drop (2*k) by
      rw [tail_drop,tail_drop,List.drop_drop,List.drop_drop,
        show 1+(1+2*k) = 2*(k+1) by omega]]
    simp only [lane,Bool.false_eq_true,↓reduceIte,List.reverse_cons,pack,List.map_append,
      List.append_assoc,List.map_cons,List.map_nil,List.singleton_append]
    exact (run_more (r := .len) (p := Option.isSome)
      (by simp [Mem.atR,unary,List.replicate_succ]) h
      (ih xs.tail.tail (some (hd0 xs) :: r))).mono (by omega)

def direction : Act :=
  .pop .len fun _ => .pop .io fun _ => .pop .io fun a => .push .buf (some (popBit a)) .done

def wipe : Act :=
  .pop .len fun _ => .pop .buf fun a => .push .buf (a.getD none)
    (discard (if popBit a then .w else .z))

lemma wipe_ok (b : Bank) (s : Mem) (k : ℕ) (a : Bool) (w z : Word) :
    Runs (sweep (b := b) .len wipe) {s with len := unary k, buf := cell a, w := w, z := z}
      {s with len := [], buf := cell a, w := if a then w.drop k else w, z := if a then z else z.drop k} (2*k+1) := by
  unfold sweep
  induction k generalizing w z with
  | zero => cases a <;> exact run_stop rfl
  | succ k ih =>
    have h := run_atom b wipe {s with len := unary (k+1), buf := cell a, w := w, z := z}
    cases a
    · rw [show z.drop (k+1) = z.tail.drop k by cases z <;> simp]
      exact (run_more (r := .len) (p := Option.isSome)
        (by simp [Mem.atR,unary,List.replicate_succ]) h (ih w z.tail)).mono (by omega)
    · rw [show w.drop (k+1) = w.tail.drop k by cases w <;> simp]
      exact (run_more (r := .len) (p := Option.isSome)
        (by simp [Mem.atR,unary,List.replicate_succ]) h (ih w.tail z)).mono (by omega)

def storeBit : Act :=
  .pop .buf fun a => .push .buf (a.getD none) (move .rhs (if popBit a then .w else .z))

lemma store_ok (b : Bank) (s : Mem) (a : Bool) (w z v : Word) :
    Runs (sweep (b := b) .rhs storeBit)
      {s with buf := cell a, rhs := v.reverse, w := if a then [] else w, z := if a then z else []}
      {s with buf := cell a, rhs := [], w := if a then v else w, z := if a then z else v}
      (2*v.length+1) := by
  cases a
  · have g := run_sweep b .rhs storeBit
      (fun x y _ => {s with buf := cell false, rhs := x, w := w, z := y})
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) v.reverse [] []
    simpa using g
  · have g := run_sweep b .rhs storeBit
      (fun x y _ => {s with buf := cell true, rhs := x, w := y, z := z})
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) v.reverse [] []
    simpa using g

def skipPair : Act := .pop .len fun _ => .pop .io fun _ => discard .io

lemma skip_ok (b : Bank) (s : Mem) (k : ℕ) (xs : List Bool) :
    Runs (sweep (b := b) .len skipPair) {s with io := pack xs, len := unary k}
      {s with io := pack (xs.drop (2*k)), len := []} (2*k+1) := by
  unfold sweep
  induction k generalizing xs with
  | zero => simp only [Nat.mul_zero, List.drop_zero]; exact run_stop rfl
  | succ k ih =>
    have h := run_atom b skipPair {s with io := pack xs, len := unary (k+1)}
    have he : skipPair.exec {s with io := pack xs, len := unary (k+1)} =
        {s with io := pack xs.tail.tail, len := unary k} := by
      rw [unary,List.replicate_succ]
      rcases xs with _ | ⟨_,_ | ⟨_,_⟩⟩ <;> rfl
    rw [he] at h
    rw [show xs.drop (2*(k+1)) = xs.tail.tail.drop (2*k) by
      rw [tail_drop, tail_drop, List.drop_drop, List.drop_drop,
        show 1+(1+2*k) = 2*(k+1) by omega]]
    exact (run_more (r := .len) (p := Option.isSome)
      (by simp [Mem.atR, unary, List.replicate_succ]) h (ih xs.tail.tail)).mono (by omega)

/-! ## Register invariants at block boundaries -/

abbrev live (x N k : ℕ) (r : Bool) (xs w z : List Bool) : Mem :=
  {x := (ebNat x).reverse, m := unary N, cnt := unary k, io := pack xs,
    ans := cell r, w := pack w, z := pack z}

def decodePair : Block b :=
  chain fill_len (chain (sweep .len grab) (chain fill_len
    (chain (atom direction) (sweep .len skipPair))))

abbrev rest (N : ℕ) (xs : List Bool) := (xs.drop (2*N)).drop (2*N)
abbrev dir (N : ℕ) (xs : List Bool) := hd0 (xs.drop (2*N)).tail

lemma decode_ok (b : Bank) (s : Mem) (N : ℕ) (hN : 0 < N) (xs : List Bool) :
    Runs (decodePair (b := b))
      {s with m := unary N, len := [], io := pack xs, tmp := [], buf := [], rhs := []}
      {s with m := unary N, len := [], io := pack (rest N xs), tmp := [], buf := cell (dir N xs), rhs := pack (lane false N xs).reverse} (12*N+6) := by
  let ys := xs.drop (2*N)
  let t := {s with m := unary N, tmp := [], buf := []}
  let v := pack (lane false N xs).reverse
  have h₁ := fill_len_spec b {s with io := pack xs, buf := [], rhs := []} N
  have h₂ := grab_ok b t N xs []
  rw [List.append_nil] at h₂
  have h₃ := fill_len_spec b {s with io := pack ys, buf := [], rhs := v} N
  have h₄ := run_atom b direction {t with io := pack ys, rhs := v, len := unary N}
  have aux (l : List Bool) :
      direction.exec {t with io := pack l, rhs := v, len := unary N} =
        {t with io := pack l.tail.tail, rhs := v, len := unary (N-1), buf := cell (hd0 l.tail)} := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [hm,show m.succ - 1 = m by omega,unary,List.replicate_succ]
    rcases l with _ | ⟨_,_ | ⟨_,_⟩⟩ <;> rfl
  rw [aux] at h₄
  have h₅ := skip_ok b {t with rhs := v, buf := cell (hd0 ys.tail)} (N-1) ys.tail.tail
  have hd : ys.tail.tail.drop (2*(N-1)) = ys.drop (2*N) := by
    rw [tail_drop,tail_drop,List.drop_drop,List.drop_drop,
      show 1+(1+2*(N-1)) = 2*N by omega]
  rw [hd] at h₅
  exact (h₁.chain (h₂.chain (h₃.chain (h₄.chain h₅)))).mono (by omega)

def phase : Block b :=
  chain decodePair (chain fill_len (chain (sweep .len wipe)
    (chain (sweep .rhs storeBit) (atom (discard .buf)))))

lemma phase_ok (b : Bank) (x N k : ℕ) (r : Bool) (xs w z : List Bool)
    (hN : 0 < N) (hw : w.length ≤ N) (hz : z.length = N) :
    let a := dir N xs
    let v := lane false N xs
    Runs (phase (b := b)) (live x N k r xs w z)
      (live x N k r (rest N xs) (if a then v else w) (if a then z else v)) (20*N+11) := by
  intro a v
  let s : Mem := {x := (ebNat x).reverse, cnt := unary k, ans := cell r}
  let t := {s with m := unary N, io := pack (rest N xs)}
  have h₁ := decode_ok b {s with w := pack w, z := pack z} N hN xs
  have h₂ := fill_len_spec b {t with buf := cell a, rhs := pack v.reverse, w := pack w, z := pack z} N
  have h₃ := wipe_ok b {t with rhs := pack v.reverse} N a (pack w) (pack z)
  rw [List.drop_eq_nil_of_le (show (pack w).length ≤ N by simpa [pack] using hw),
      List.drop_eq_nil_of_le (show (pack z).length ≤ N by simp [pack,hz])] at h₃
  have h₄ := store_ok b t a (pack w) (pack z) (pack v)
  simp only [pack,← List.map_reverse,List.length_map, show v.length = N from lane_length ..] at h₄
  have h₅ := run_atom b (discard .buf)
    {t with buf := cell a, w := if a then pack v else pack w, z := if a then pack z else pack v}
  unfold live
  rw [show pack (if a then v else w) = (if a then pack v else pack w) by cases a <;> rfl,
      show pack (if a then z else v) = (if a then pack z else pack v) by cases a <;> rfl]
  exact (h₁.chain (h₂.chain (h₃.chain (h₄.chain h₅)))).mono (by omega)

def resetDir : Act := .pop .buf fun _ => .push .buf (some false) .done
def remember : Act := .pop .buf fun _ => .pop .z fun a =>
  .push .z (a.getD none) (.push .ans (some (popBit a)) .done)

def firstPair : Block b :=
  chain decodePair (chain (atom resetDir) (chain (sweep .rhs storeBit)
    (chain (atom remember) fill_cnt)))

lemma first_ok (b : Bank) (x N : ℕ) (hN : 0 < N) (xs : List Bool) :
    let v := lane false N xs
    Runs (firstPair (b := b)) {x := (ebNat x).reverse, m := unary N, io := pack xs}
      (live x N N (hd0 v) (rest N xs) [] v) (18*N+11) := by
  intro v
  let s : Mem := {x := (ebNat x).reverse, io := pack (rest N xs), m := unary N}
  have hv : v.length = N := lane_length ..
  have h₁ := decode_ok b {x := (ebNat x).reverse} N hN xs
  have h₂ := run_atom b resetDir {s with buf := cell (dir N xs), rhs := pack v.reverse}
  have h₃ := store_ok b s false [] [] (pack v)
  simp only [pack,← List.map_reverse,List.length_map,hv] at h₃
  have h₄ := run_atom b remember {s with buf := cell false, z := pack v}
  have e : remember.exec {s with buf := cell false, z := pack v} =
      {s with z := pack v, ans := cell (hd0 v)} := by
    cases he : v with
    | nil => rw [he,List.length_nil] at hv; omega
    | cons => rfl
  rw [e] at h₄
  have h₅ := fill_cnt_spec b {s with z := pack v, ans := cell (hd0 v)} N
  exact (h₁.chain (h₂.chain (h₃.chain (h₄.chain h₅)))).mono (by omega)

/-! ## Exact numerical meaning of each pair of blocks -/

abbrev Triple := ℕ × ℕ × ℕ

def advance (N : ℕ) (s : Triple) : Triple :=
  (s.1 / 2 ^ (2*N),
    if s.1 / 2 ^ N % 2 = 1 then s.1 % 2 ^ N else s.2.1,
    if s.1 / 2 ^ N % 2 = 1 then s.2.2 else s.1 % 2 ^ N)

def stream (N j : ℕ) (xs : List Bool) := selected N (N+1) (2*(N*(2*j))) xs

def stateAt (N j : ℕ) (xs w z : List Bool) : Triple :=
  (stream N j xs, toNat w, toNat z)

lemma fields (N j : ℕ) (hN : 0 < N) (hj : j ≤ N) (xs : List Bool) :
    let u := stream N j xs
    u / 2^(2*N) = stream N (j+1) (rest N xs) ∧
    u % 2^N = toNat (lane false N xs) ∧
    u / 2^N % 2 = (dir N xs).toNat := by
  let v := lane false N xs
  let ys := xs.drop (2*N)
  let a := hd0 ys.tail
  let R := selected N (N+1) (2*(N*(2*(j+1)))) (ys.drop (2*N))
  let q := lane true N ys
  let t := selected N (N+1) (2*(N*(2*j+1))) ys
  let u := selected N (N+1) (2*(N*(2*j))) xs
  have hu : u = toNat v + 2^N*t := by
    simpa only [show 2*j%2 = 0 by omega, Nat.zero_ne_one, decide_false] using
      block_step N (N+1) (2*j) (by omega) xs
  have ht : t = toNat q + 2^N*R := by
    simpa only [show (2*j+1)%2 = 1 by omega, decide_true, show 2*j+1+1 = 2*(j+1) by omega] using
      block_step N (N+1) (2*j+1) (by omega) ys
  have hv : toNat v < 2^N := by simpa [v,lane_length] using toNat_lt_two_pow v
  have hq : toNat q < 2^N := by simpa [q,lane_length] using toNat_lt_two_pow q
  have hpos : 0 < 2^N := by positivity
  have ud : u / 2^N = t := by rw [hu, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hv, zero_add]
  have um : u % 2^N = toNat v := by rw [hu,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]
  have td : t / 2^N = R := by rw [ht,Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt hq,zero_add]
  have tm : t % 2 = a.toNat := by
    have hpow : 2^N = 2 * 2^(N-1) := by
      conv => lhs; rw [show N = (N-1)+1 by omega, pow_succ']
    rw [ht,hpow,mul_assoc,Nat.add_mul_mod_self_left]
    have hhead : hd0 q = a := by
      unfold q
      cases N with
      | zero => omega
      | succ => rfl
    rw [head_val q, hhead]
    cases a <;> simp
  have ud' : u / 2^(2*N) = R := by
    rw [two_mul,pow_add,← Nat.div_div_eq_div_mul,ud,td]
  exact ⟨ud',um,(congrArg (· % 2) ud).trans tm⟩

lemma advance_ok (N j : ℕ) (hN : 0 < N) (hj : j ≤ N) (xs w z : List Bool) :
    let v := lane false N xs
    let a := dir N xs
    advance N (stateAt N j xs w z) =
      stateAt N (j+1) (rest N xs) (if a then v else w) (if a then z else v) := by
  intro v a
  obtain ⟨h₁,h₂,h₃⟩ := fields N j hN hj xs
  simp only [advance,stateAt,h₁,h₂,h₃]
  unfold a v
  cases dir N xs <;> rfl

def rounds : Block b :=
  loop .cnt Option.isSome (chain (atom (discard .cnt)) phase)

lemma rounds_ok (b : Bank) (x N k j : ℕ) (r : Bool) (xs w z : List Bool)
    (hN : 0 < N) (h : j+k = N+1) (hw : w.length ≤ N) (hz : z.length = N) :
    ∃ ys w' z' : List Bool, ys.length ≤ xs.length ∧ w'.length ≤ N ∧ z'.length = N ∧
      (advance N)^[k] (stateAt N j xs w z) = stateAt N (N+1) ys w' z' ∧
      Runs (rounds (b := b)) (live x N k r xs w z) (live x N 0 r ys w' z')
        (k*(20*N+13)+1) := by
  induction k generalizing j xs w z with
  | zero =>
    rw [Nat.add_zero] at h
    subst j
    refine ⟨xs,w,z,le_rfl,hw,hz,rfl,?_⟩
    rw [zero_mul,zero_add]
    exact run_stop rfl
  | succ k ih =>
    let v := lane false N xs
    let a := dir N xs
    have hv : v.length = N := lane_length ..
    have hw₁ : (if a then v else w).length ≤ N := by split <;> omega
    have hz₁ : (if a then z else v).length = N := by split <;> assumption
    obtain ⟨ys,w',z',hy,hw',hz',he,hr⟩ :=
      ih (j+1) (rest N xs) _ _ (by omega) hw₁ hz₁
    refine ⟨ys,w',z',?_,hw',hz',?_,?_⟩
    · simp only [rest,List.length_drop] at hy
      omega
    · rw [Function.iterate_succ_apply,advance_ok N j hN (by omega)]
      exact he
    · have g := run_atom b (discard .cnt) (live x N (k+1) r xs w z)
      have ge : (discard .cnt).exec (live x N (k+1) r xs w z) = live x N k r xs w z := by
        simp only [live,unary,List.replicate_succ]
        rfl
      rw [ge] at g
      exact (run_more (r := .cnt) (p := Option.isSome)
        (by simp [Mem.atR,unary,List.replicate_succ])
        (g.chain (phase_ok b x N k r xs w z hN hw hz)) hr).mono (by rw [Nat.succ_mul k]; omega)

/-! ## One-step verification using exactly the low N output bits -/

lemma bit_mod (m : ℕ) (x : List Bool) :
    toNat x % 2^(m+1) = Nat.bit (hd0 x) (toNat x.tail % 2^m) := by
  rw [val_step x, Nat.bit_val, Nat.bit_val, pow_succ']
  have hr := Nat.mod_lt (toNat x.tail) (by positivity : 0 < 2^m)
  have hs : 2 * toNat x.tail + (hd0 x).toNat =
      (2 * (toNat x.tail % 2^m) + (hd0 x).toNat) + 2 * 2^m * (toNat x.tail / 2^m) := by
    have h := Nat.mod_add_div (toNat x.tail) (2^m)
    nlinarith
  rw [hs, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  cases hd0 x <;> simp <;> omega

def discardInput : Block b := sweep .io (discard .io)
def sendX : Block b := sweep .x (move .x .io)

lemma discard_ok (b : Bank) (s : Mem) (a : Word) :
    Runs (discardInput (b := b)) {s with io := a} {s with io := []} (2*a.length+1) :=
  run_sweep b .io (discard .io) (fun x _ _ => {s with io := x})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) a [] []

lemma send_ok (b : Bank) (s : Mem) (x y : ℕ) :
    Runs (sendX (b := b)) {s with x := (ebNat x).reverse, io := none :: ebNat y}
      {s with x := [], io := ebPair (x,y)} (2*width x+1) := by
  have h := run_sweep b .x (move .x .io) (fun x y _ => {s with x := x, io := y})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (ebNat x).reverse (none :: ebNat y) []
  rw [List.reverse_reverse, List.length_reverse, eb_len] at h
  simp only [ebPair,List.append_assoc,List.singleton_append]
  exact h

def cmpBit : Act := .pop .z fun a => .pop .io fun c => .pop .ans fun r =>
  .push .ans (some (popBit r && (popBit c == popBit a))) .done

def matchLow (r : Bool) (u z : List Bool) : Bool :=
  decide (r = true ∧ toNat u % 2^z.length = toNat z)

lemma match_step (r c : Bool) (u z : List Bool) :
    matchLow r u (c :: z) = matchLow (r && (hd0 u == c)) u.tail z := by
  unfold matchLow
  apply decide_eq_decide.mpr
  rw [List.length_cons,bit_mod,val_step (c :: z),Nat.bit_val,Nat.bit_val]
  cases r <;> cases c <;> cases e : hd0 u <;> simp [hd0,List.tail_cons] at e ⊢ <;> omega

lemma cmp_ok (b : Bank) (r : Bool) (u z : List Bool) :
    Runs (sweep (b := b) .z cmpBit) {io := pack u, ans := cell r, z := pack z}
      {io := pack (u.drop z.length), ans := cell (matchLow r u z)} (2*z.length+1) := by
  unfold sweep
  induction z generalizing r u with
  | nil =>
    have e : matchLow r u [] = r := by simp [matchLow,toNat,Nat.mod_one]
    rw [e,List.length_nil,List.drop_zero]
    exact run_stop rfl
  | cons c z ih =>
    have g := run_atom b cmpBit {io := pack u, ans := cell r, z := pack (c :: z)}
    have e : cmpBit.exec {io := pack u, ans := cell r, z := pack (c :: z)} =
        {io := pack u.tail, ans := cell (r && (hd0 u == c)), z := pack z} := by
      cases u <;> rfl
    rw [e] at g
    rw [match_step,List.length_cons,show u.drop (z.length+1) = u.tail.drop z.length by
      rw [tail_drop,List.drop_drop,add_comm]]
    exact (run_more (r := .z) (p := Option.isSome) rfl g
      (ih (r && (hd0 u == c)) u.tail)).mono (by omega)

def check : Block b :=
  chain (sweep .z cmpBit) (chain discardInput (atom (move .ans .io)))

lemma check_ok (b : Bank) (r : Bool) (u z : List Bool) :
    Runs (check (b := b)) {io := pack u, ans := cell r, z := pack z}
      {io := ebBit (matchLow r u z)} (2*z.length + 2*u.length + 3) := by
  have g := cmp_ok b r u z
  have h := discard_ok b {ans := cell (matchLow r u z)} (pack (u.drop z.length))
  have l := run_atom b (move .ans .io) {ans := cell (matchLow r u z)}
  apply (g.chain (h.chain l)).mono
  simp only [pack,List.length_map,List.length_drop]
  omega

def reverseLeft : Block b := sweep .w (move .w .rev)

lemma reverse_ok (b : Bank) (s : Mem) (w : List Bool) :
    Runs (reverseLeft (b := b)) {s with w := pack w, rev := []}
      {s with w := [], rev := pack w.reverse} (2*w.length+1) := by
  have h := run_sweep b .w (move .w .rev) (fun x y _ => {s with w := x, rev := y})
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (pack w) [] []
  simpa [pack,reverseLeft] using h

/-! ## Calling the transition machine and disposing of scratch space -/

variable {W : ℕ → ℕ} {B T : ℕ}

def finish (b : Bank) : Block b :=
  chain discardInput (chain op_m (chain reverseLeft (chain strip (chain op_rev_io
    (chain (atom (.push .io none .done)) (chain sendX
      (chain (invoke b .join) (chain (invoke b .test) check))))))))

def verdict (W : ℕ → ℕ) (x N : ℕ) (r : Bool) (q : Triple) :=
  decide (r = true ∧ W (Nat.pair x q.2.1) % 2^N = q.2.2)

lemma finish_ok (h : Ready b W B T) (x N : ℕ) (r : Bool) (xs w z : List Bool)
    (hx : width x ≤ B) (hN : N ≤ B) (hxs : xs.length ≤ B) (hw : w.length ≤ N)
    (hz : z.length = N) :
    Runs (finish b) (live x N 0 r xs w z)
      {io := ebBit (verdict W x N r (stateAt N (N+1) xs w z))} (4*T + 14*B + 12) := by
  let a : Mem := {z := pack z, ans := cell r}
  let t := {a with x := (ebNat x).reverse}
  let y := Nat.pair x (toNat w)
  have h₁ := discard_ok b {t with w := pack w, m := unary N} (pack xs)
  have h₂ := go_m b {t with w := pack w} (unary N)
  have h₃ := reverse_ok b t w
  have h₄ := strip_spec b t w.reverse
  have h₅ := go_rev_io b t (pack (stripFalse w.reverse)) []
  have hl : (stripFalse w.reverse).length ≤ N := by
    obtain ⟨k,hk⟩ := eq_replicate_false_append_stripFalse w.reverse
    have e := congrArg List.length hk
    simp only [List.length_append,List.length_replicate,List.length_reverse] at e
    omega
  have he : (stripFalse w.reverse).reverse = encodeNat (toNat w) := by
    rw [stripFalse_reverse_eq_encodeNat,List.reverse_reverse]
  simp only [pack,List.append_nil,List.length_map,← List.map_reverse,he] at h₅
  have h₆ := run_atom b (.push .io none .done) {t with io := ebNat (toNat w)}
  have h₇ := send_ok b a x (toNat w)
  have hw' : width (toNat w) ≤ B :=
    (encodeNat_length_le_of_lt_two_pow (toNat_lt_two_pow w)).trans (hw.trans hN)
  have hy : width y ≤ 4*B := (pair_width hx hw').trans (by omega)
  have h₈ := h.join x (toNat w) (by omega) (by omega) a
  have h₉ := h.test y hy a
  have h₁₀ := check_ok b r (encodeNat (W y)) z
  have eq : matchLow r (encodeNat (W y)) z =
      verdict W x N r (stateAt N (N+1) xs w z) := by
    unfold matchLow verdict
    apply decide_eq_decide.mpr
    simp only [stateAt,hz,toNat_encodeNat,y]
  rw [eq] at h₁₀
  apply (h₁.chain (h₂.chain (h₃.chain (h₄.chain (h₅.chain (h₆.chain
    (h₇.chain (h₈.chain (h₉.chain h₁₀))))))))).mono
  have hs : (encodeNat (W y)).length ≤ T := h.size y hy
  simp only [pack,unary,List.length_map,List.length_replicate,List.length_reverse]
  omega

def parse (b : Bank) := chain (invoke b .split) (splitField .x)

lemma parse_ok (h : Ready b W B T) (x y : ℕ) (hp : width (Nat.pair x y) ≤ B) :
    Runs (parse b) {io := ebNat (Nat.pair x y)}
      {x := (ebNat x).reverse, io := ebNat y} (T+2*width x+2) := by
  have a := h.split x y hp {}
  simp only [ebPair,List.append_assoc,List.singleton_append] at a
  have g := split_x b {} (encodeNat x) [] (ebNat y)
  rw [List.append_nil] at g
  exact (a.chain g).mono (by unfold width; omega)

/-! ## Polynomial budget and assembly

The input length n bounds the two decoded lengths. With B = n + p(n),
the loop takes at most B iterations of at most 20B+13 steps each. The
cost of copying and clearing the output of the transition machine is
covered by its polynomial output-length bound, even if it exceeds B.
-/

def outcome (W : ℕ → ℕ) (x N u : ℕ) : Bool :=
  verdict W x N (decide (u % 2^N % 2 = 1))
    ((advance N)^[N] (u / 2^(2*N), 0, u % 2^N))

def result (p : Polynomial ℕ) (W : ℕ → ℕ) (t : ℕ) : Bool :=
  let x := t.unpair.1
  let N := p.eval (width x)
  outcome W x N (selected N (N+1) 0 (encodeNat t.unpair.2))

lemma lowFlag (v : List Bool) : decide (toNat v % 2 = 1) = hd0 v := by
  rw [head_val]
  cases hd0 v <;> simp

lemma start_ok (W : ℕ → ℕ) (x N : ℕ) (hN : 0 < N) (xs : List Bool) :
    let v := lane false N xs
    outcome W x N (selected N (N+1) 0 xs) =
      verdict W x N (hd0 v) ((advance N)^[N] (stateAt N 1 (rest N xs) [] v)) := by
  intro v
  obtain ⟨h₁,h₂,_⟩ := fields N 0 hN (by omega) xs
  simp only [stream,Nat.mul_zero] at h₁ h₂
  rw [outcome,h₁,h₂,lowFlag]
  rfl

def program (P : Block b) : Block b :=
  chain (parse b) (chain P (chain firstPair (chain rounds (finish b))))

noncomputable def budget (M : Referee W) (p S : Polynomial ℕ) : Polynomial ℕ :=
  let D := X+p
  S + C 5 * (fee M).comp D + C 34*D + C 26 + D*(C 20*D+C 13)

set_option maxHeartbeats 1000000 in
lemma assembled (M : Referee W) (p : Polynomial ℕ) (hp : ∀ n, 0 < p.eval n) :
    ∃ (P : Block (banks M)) (S : Polynomial ℕ), ∀ t : ℕ,
    Runs P {io := ebNat t} {io := ebBit (result p W t)} (S.eval (width t)) := by
  obtain ⟨P,S,hc⟩ := clock_program (banks M) p
  refine ⟨program P, budget M p S, fun t => ?_⟩
  obtain ⟨x,y,rfl⟩ : ∃ x y, t = Nat.pair x y := ⟨_,_,(Nat.pair_unpair t).symm⟩
  let n := width (Nat.pair x y)
  let d := n + p.eval n
  let N := p.eval (width x)
  let xs := encodeNat y
  let v := lane false N xs
  have hx : width x ≤ n := width_mono (Nat.left_le_pair _ _)
  have hy : xs.length ≤ n := width_mono (Nat.right_le_pair _ _)
  have hn : n ≤ d := Nat.le_add_right ..
  have hm : N ≤ d := (poly_eval_mono p hx).trans (Nat.le_add_left ..)
  have hN : 0 < N := hp _
  have h := ready M d
  have h₁ := parse_ok h x y hn
  have h₂ := hc {io := ebNat y} (ebNat x).reverse 0
  rw [List.length_reverse,eb_len,Nat.add_zero] at h₂
  have h₃ := first_ok (banks M) x N hN xs
  obtain ⟨ys,w,z,hys,hw,hz,he,h₄⟩ :=
    rounds_ok (banks M) x N N 1 (hd0 v) (rest N xs) [] v hN (by omega)
      (Nat.zero_le _) (lane_length ..)
  have hd : ys.length ≤ d := by
    simp only [rest,List.length_drop] at hys
    omega
  have h₅ := finish_ok h x N (hd0 v) ys w z (hx.trans hn) hm hd hw hz
  have e : result p W (Nat.pair x y) =
      verdict W x N (hd0 v) (stateAt N (N+1) ys w z) := by
    rw [← he]
    simp only [result,Nat.unpair_pair]
    exact start_ok W x N hN xs
  rw [e]
  apply (h₁.chain (h₂.chain (h₃.chain (h₄.chain h₅)))).mono
  have hs := poly_eval_mono S hx
  have ht := Nat.mul_le_mul hm (show 20*N+13 ≤ 20*d+13 by omega)
  simp only [budget,eval_add,eval_mul,eval_comp,eval_X,eval_C]
  change _ ≤ S.eval n + 5*(fee M).eval d + 34*d + 26 + d*(20*d+13)
  omega

end MidpointGame

open MidpointGame Polynomial

theorem OMA.solution : OMA.R_opg_p_vs_pspace_R1_H2_R7.H1 := by
  rintro d W ⟨M⟩
  let R : Referee W := seqComp unliftTM M
  let p : Polynomial ℕ := X^d + C d
  have hp (n : ℕ) : 0 < p.eval n := by
    simp only [p,eval_add,eval_pow,eval_X,eval_C]
    cases d with
    | zero => simp
    | succ => omega
  obtain ⟨P,S,h⟩ := assembled R p hp
  refine ⟨result p W, ⟨seqComp (seqComp liftTM (runProgram P S (result p W) h)) unliftBit⟩, ?_⟩
  intro x c
  have he : toNat (encodeNat (bitsVal c)) = toNat c.reverse := by
    rw [toNat_encodeNat,← bits_reverse,List.reverse_reverse]
  simp only [result,Nat.unpair_pair,p,eval_add,eval_pow,eval_X,eval_C]
  rw [selected_congr _ _ _ _ _ he,bits_reverse]
  unfold outcome verdict
  apply decide_eq_decide.mpr
  rw [decide_eq_true_eq]
  rfl
