import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

section Mod_Toolkit


section

section

open ComplexityTheory
open Turing Computability

namespace Erdos78Pair

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

def pushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => pushCount q₁ + pushCount q₂
  | .goto _ => 0
  | .halt => 0

lemma stepAux_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushCount q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      simp only [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne h]
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      simp only [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne h]
  | load a q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushCount]
    cases f v
    · exact (ih₂ v S).trans (by omega)
    · exact (ih₁ v S).trans (by omega)
  | goto f => simp [TM2.stepAux, pushCount]
  | halt => simp [TM2.stepAux, pushCount]

lemma exists_pushBound (M : FinTM2) : ∃ B : ℕ, ∀ l, pushCount (M.m l) ≤ B := by
  let _ : Fintype M.Λ := M.ΛFin
  exact ⟨Finset.univ.sup (fun l => pushCount (M.m l)),
    fun l => Finset.le_sup (f := fun l => pushCount (M.m l)) (Finset.mem_univ l)⟩

lemma step_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B)
    {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : M.step c = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + B := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    exact (stepAux_len (M.m l) v S k).trans (Nat.add_le_add_left (hB l) _)

lemma iterate_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B) (n : ℕ)
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : (flip bind M.step)^[n] (some c) = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + n * B := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      have h1 := ih c₁ h
      have h2 := step_len M hB hs k
      rw [Nat.succ_mul]
      omega

lemma initList_stk_len (M : FinTM2) (s : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M s).stk k).length ≤ s.length := by
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

lemma haltList_stk_self (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk M.k₁ = s := by
  simp [haltList]

lemma haltList_stk_update (M : FinTM2) (s : List (M.Γ M.k₁)) :
    Function.update (haltList M s).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp
  · simp [haltList, h]

lemma out_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B)
    {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) : out.length ≤ s.length + T * B := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  have h1 := iterate_len M hB n (initList M s) (haltList M out) hn M.k₁
  rw [haltList_stk_self] at h1
  have h2 := initList_stk_len M s M.k₁
  have h3 : n * B ≤ T * B := Nat.mul_le_mul_right B hle
  omega

lemma initList_stk (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (initList M s).stk = Function.update (fun _ => []) M.k₀ s := by
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

lemma haltList_stk (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk = Function.update (fun _ => []) M.k₁ s := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp [haltList]
  · simp [haltList, h]

lemma initList_eq (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (⟨some M.main, M.initialState, Function.update (fun _ => []) M.k₀ s⟩ :
      TM2.Cfg M.Γ M.Λ M.σ) = initList M s := by
  have : initList M s = ⟨some M.main, M.initialState, (initList M s).stk⟩ := rfl
  rw [this, initList_stk]

lemma foldl_delimit {Γ : Type} (e : Bool → Γ) (s t : List Bool) :
    s.reverse.foldl (fun acc b => e true :: e b :: acc) (e false :: t.map e) =
      (BitstringEncoding.delimit s ++ t).map e := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [List.foldl_append, BitstringEncoding.delimit, ih]

namespace Pr

inductive Ph
  | a
  | b
  | c
  | d
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{Ph.a, Ph.b, Ph.c, Ph.d}, by intro x; cases x <;> simp⟩

variable (M N : FinTM2) (eMi : M.Γ M.k₀ ≃ Bool) (eMo : M.Γ M.k₁ ≃ Bool)
  (eNi : N.Γ N.k₀ ≃ Bool) (eNo : N.Γ N.k₁ ≃ Bool)

abbrev PK : Type := Bool ⊕ (M.K ⊕ N.K)

abbrev PL : Type := M.Λ ⊕ (N.Λ ⊕ Ph)

abbrev PV : Type := M.σ × N.σ × Option Bool

abbrev PG : PK M N → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool)
    (fun k' => Sum.casesOn (motive := fun _ => Type) k' M.Γ N.Γ)

def pliftM : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (PG M N) (PL M N) (PV M N)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.1) (pliftM q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (f v.1 o, v.2)) (pliftM q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (f v.1 o, v.2)) (pliftM q)
  | .load a q => .load (fun v => (a v.1, v.2)) (pliftM q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (pliftM q₁) (pliftM q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl N.main))

def pliftN : TM2.Stmt N.Γ N.Λ N.σ → TM2.Stmt (PG M N) (PL M N) (PV M N)
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.1) (pliftN q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (pliftN q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (pliftN q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (pliftN q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (pliftN q₁) (pliftN q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr Ph.c))

def pprog : PL M N → TM2.Stmt (PG M N) (PL M N) (PV M N)
  | Sum.inl l => pliftM M N (M.m l)
  | Sum.inr (Sum.inl l) => pliftN M N (N.m l)
  | Sum.inr (Sum.inr Ph.a) =>
    .pop (Sum.inl false) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inl true) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.a))
        (.goto fun _ => Sum.inr (Sum.inr Ph.b))
  | Sum.inr (Sum.inr Ph.b) =>
    .pop (Sum.inl true) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl M.k₀)) (fun v => eMi.symm (v.2.2.getD false)) <|
          .push (Sum.inr (Sum.inr N.k₀)) (fun v => eNi.symm (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.b))
        (.goto fun _ => Sum.inl M.main)
  | Sum.inr (Sum.inr Ph.c) =>
    .pop (Sum.inr (Sum.inl M.k₁)) (fun v (o : Option (M.Γ M.k₁)) => (v.1, v.2.1, o.map eMo)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inl true) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.c))
        (.push (Sum.inr (Sum.inr N.k₁)) (fun _ => eNo.symm false) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.d))
  | Sum.inr (Sum.inr Ph.d) =>
    .pop (Sum.inl true) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr N.k₁)) (fun v => eNo.symm (v.2.2.getD false)) <|
          .push (Sum.inr (Sum.inr N.k₁)) (fun _ => eNo.symm true) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.d))
        .halt

def PM : FinTM2 :=
  letI := M.kFin
  letI := N.kFin
  letI := M.ΛFin
  letI := N.ΛFin
  letI := M.σFin
  letI := N.σFin
  { K := PK M N
    k₀ := Sum.inl false
    k₁ := Sum.inr (Sum.inr N.k₁)
    Γ := PG M N
    Λ := PL M N
    main := Sum.inr (Sum.inr Ph.a)
    σ := PV M N
    initialState := (M.initialState, N.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := pprog M N eMi eMo eNi eNo }

def pmk (i z : List Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    ∀ k : PK M N, List (PG M N k)
  | Sum.inl false => i
  | Sum.inl true => z
  | Sum.inr (Sum.inl k) => SM k
  | Sum.inr (Sum.inr k) => SN k

def pliftCfgM (SN : ∀ k, List (N.Γ k)) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inl N.main)) Sum.inl), (c.var, N.initialState, none),
    pmk M N [] [] c.stk SN⟩

def pliftCfgN (SM : ∀ k, List (M.Γ k)) (c : TM2.Cfg N.Γ N.Λ N.σ) :
    TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr Ph.c)) (fun l => Sum.inr (Sum.inl l))),
    (M.initialState, c.var, none), pmk M N [] [] SM c.stk⟩

def pcfg (p : Ph) (o : Option Bool) (i z : List Bool) (SM : ∀ k, List (M.Γ k))
    (SN : ∀ k, List (N.Γ k)) : TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨some (Sum.inr (Sum.inr p)), (M.initialState, N.initialState, o), pmk M N i z SM SN⟩

def pfin (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨none, (M.initialState, N.initialState, none), pmk M N [] [] SM SN⟩

variable {M N} {eMi eMo eNi eNo}

lemma pupd_I (i z : List Bool) (i' : List (PG M N (Sum.inl false)))
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    Function.update (pmk M N i z SM SN) (Sum.inl false) i' = pmk M N i' z SM SN := by
  funext k
  rcases k with (_ | _) | k | k <;> simp [Function.update, pmk]

lemma pupd_Z (i z : List Bool) (z' : List (PG M N (Sum.inl true)))
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    Function.update (pmk M N i z SM SN) (Sum.inl true) z' = pmk M N i z' SM SN := by
  funext k
  rcases k with (_ | _) | k | k <;> simp [Function.update, pmk]

lemma pupd_M (i z : List Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (k : M.K)
    (v : List (PG M N (Sum.inr (Sum.inl k)))) :
    Function.update (pmk M N i z SM SN) (Sum.inr (Sum.inl k)) v =
      pmk M N i z (Function.update SM k v) SN := by
  funext k'
  rcases k' with (_ | _) | k' | k'
  · simp [Function.update, pmk]
  · simp [Function.update, pmk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, pmk]
    · simp [Function.update, pmk, h]
  · simp [Function.update, pmk]

lemma pupd_N (i z : List Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (k : N.K)
    (v : List (PG M N (Sum.inr (Sum.inr k)))) :
    Function.update (pmk M N i z SM SN) (Sum.inr (Sum.inr k)) v =
      pmk M N i z SM (Function.update SN k v) := by
  funext k'
  rcases k' with (_ | _) | k' | k'
  · simp [Function.update, pmk]
  · simp [Function.update, pmk]
  · simp [Function.update, pmk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, pmk]
    · simp [Function.update, pmk, h]

lemma pstepAux_liftM (SN : ∀ k, List (N.Γ k)) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (pliftM M N q) (v, N.initialState, none) (pmk M N [] [] S SN) =
      pliftCfgM M N SN (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [pliftM, TM2.stepAux]
    rw [pupd_M]
    exact ih _ _
  | peek k f q ih =>
    simp only [pliftM, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [pliftM, TM2.stepAux]
    rw [pupd_M]
    exact ih _ _
  | load a q ih =>
    simp only [pliftM, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [pliftM, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma pstep_liftM (SN : ∀ k, List (N.Γ k)) {c c' : TM2.Cfg M.Γ M.Λ M.σ}
    (h : M.step c = some c') :
    (PM M N eMi eMo eNi eNo).step (pliftCfgM M N SN c) = some (pliftCfgM M N SN c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (pliftM M N (M.m l)) (v, N.initialState, none)
      (pmk M N [] [] S SN)) = _
    exact congrArg some (pstepAux_liftM SN (M.m l) v S)

lemma piterate_liftM (SN : ∀ k, List (N.Γ k)) (n : ℕ) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (flip bind (PM M N eMi eMo eNi eNo).step)^[n] (some (pliftCfgM M N SN c)) =
      some (pliftCfgM M N SN c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    change (flip bind (PM M N eMi eMo eNi eNo).step)^[n]
      ((PM M N eMi eMo eNi eNo).step (pliftCfgM M N SN c)) = _
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [pstep_liftM SN hs]
      exact ih c₁ h

lemma pstepAux_liftN (SM : ∀ k, List (M.Γ k)) (q : TM2.Stmt N.Γ N.Λ N.σ) (v : N.σ)
    (S : ∀ k, List (N.Γ k)) :
    TM2.stepAux (pliftN M N q) (M.initialState, v, none) (pmk M N [] [] SM S) =
      pliftCfgN M N SM (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [pliftN, TM2.stepAux]
    rw [pupd_N]
    exact ih _ _
  | peek k f q ih =>
    simp only [pliftN, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [pliftN, TM2.stepAux]
    rw [pupd_N]
    exact ih _ _
  | load a q ih =>
    simp only [pliftN, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [pliftN, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma pstep_liftN (SM : ∀ k, List (M.Γ k)) {c c' : TM2.Cfg N.Γ N.Λ N.σ}
    (h : N.step c = some c') :
    (PM M N eMi eMo eNi eNo).step (pliftCfgN M N SM c) = some (pliftCfgN M N SM c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (N.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (pliftN M N (N.m l)) (M.initialState, v, none)
      (pmk M N [] [] SM S)) = _
    exact congrArg some (pstepAux_liftN SM (N.m l) v S)

lemma piterate_liftN (SM : ∀ k, List (M.Γ k)) (n : ℕ) (c c' : TM2.Cfg N.Γ N.Λ N.σ)
    (h : (flip bind N.step)^[n] (some c) = some c') :
    (flip bind (PM M N eMi eMo eNi eNo).step)^[n] (some (pliftCfgN M N SM c)) =
      some (pliftCfgN M N SM c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind N.step)^[n] (N.step c) = some c' at h
    change (flip bind (PM M N eMi eMo eNi eNo).step)^[n]
      ((PM M N eMi eMo eNi eNo).step (pliftCfgN M N SM c)) = _
    cases hs : N.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [pstep_liftN SM hs]
      exact ih c₁ h

lemma prun_M (SN : ∀ k, List (N.Γ k)) {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (PM M N eMi eMo eNi eNo).step (pliftCfgM M N SN (initList M s))
      (some (pliftCfgM M N SN (haltList M out))) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  exact ⟨n, hle, piterate_liftM SN n (initList M s) (haltList M out) hn⟩

lemma prun_N (SM : ∀ k, List (M.Γ k)) {s : List (N.Γ N.k₀)} {out : List (N.Γ N.k₁)} {T : ℕ}
    (h : TM2OutputsInTime N s (some out) T) :
    RIn (PM M N eMi eMo eNi eNo).step (pliftCfgN M N SM (initList N s))
      (some (pliftCfgN M N SM (haltList N out))) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  exact ⟨n, hle, piterate_liftN SM n (initList N s) (haltList N out) hn⟩

lemma pstep_a_cons (o : Option Bool) (c : Bool) (i z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.a o (c :: i) z SM SN) =
      some (pcfg M N Ph.a (some c) i (c :: z) SM SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.a)))
    (M.initialState, N.initialState, o) (pmk M N (c :: i) z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_I, pupd_Z, pcfg]

lemma pstep_a_nil (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.a o [] z SM SN) =
      some (pcfg M N Ph.b none [] z SM SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.a)))
    (M.initialState, N.initialState, o) (pmk M N [] z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_I, pupd_Z, pcfg]

lemma pstep_b_cons (o : Option Bool) (c : Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.b o [] (c :: z) SM SN) =
      some (pcfg M N Ph.b (some c) [] z (Function.update SM M.k₀ (eMi.symm c :: SM M.k₀))
        (Function.update SN N.k₀ (eNi.symm c :: SN N.k₀))) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.b)))
    (M.initialState, N.initialState, o) (pmk M N [] (c :: z) SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pcfg]

lemma pstep_b_nil (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.b o [] [] SM SN) =
      some (pliftCfgM M N SN ⟨some M.main, M.initialState, SM⟩) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.b)))
    (M.initialState, N.initialState, o) (pmk M N [] [] SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pliftCfgM]

lemma pstep_c_cons (o : Option Bool) (c : M.Γ M.k₁) (s : List (M.Γ M.k₁)) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (h : SM M.k₁ = c :: s) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.c o [] z SM SN) =
      some (pcfg M N Ph.c (some (eMo c)) [] (eMo c :: z) (Function.update SM M.k₁ s) SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.c)))
    (M.initialState, N.initialState, o) (pmk M N [] z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pcfg, h]

lemma pstep_c_nil (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (h : SM M.k₁ = []) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.c o [] z SM SN) =
      some (pcfg M N Ph.d none [] z (Function.update SM M.k₁ [])
        (Function.update SN N.k₁ (eNo.symm false :: SN N.k₁))) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.c)))
    (M.initialState, N.initialState, o) (pmk M N [] z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pcfg, h]

lemma pstep_d_cons (o : Option Bool) (c : Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.d o [] (c :: z) SM SN) =
      some (pcfg M N Ph.d (some c) [] z SM
        (Function.update SN N.k₁ (eNo.symm true :: eNo.symm c :: SN N.k₁))) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.d)))
    (M.initialState, N.initialState, o) (pmk M N [] (c :: z) SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_N, pcfg]

lemma pstep_d_nil (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.d o [] [] SM SN) =
      some (pfin M N SM SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.d)))
    (M.initialState, N.initialState, o) (pmk M N [] [] SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_N, pfin]

lemma prun_a (i : List Bool) (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.a o i z SM SN)
      (some (pcfg M N Ph.b none [] (i.reverse ++ z) SM SN)) (i.length + 1) := by
  induction i generalizing o z with
  | nil => exact RIn.single (pstep_a_nil o z SM SN)
  | cons c i ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_a_cons o c i z SM SN)
    have := RIn.trans h1 (ih (some c) (c :: z))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma prun_b (z : List Bool) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.b o [] z SM SN)
      (some (pliftCfgM M N
        (Function.update SN N.k₀ ((z.map eNi.symm).reverse ++ SN N.k₀))
        ⟨some M.main, M.initialState,
          Function.update SM M.k₀ ((z.map eMi.symm).reverse ++ SM M.k₀)⟩))
      (z.length + 1) := by
  induction z generalizing o SM SN with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (pstep_b_nil o SM SN)
  | cons c z ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_b_cons o c z SM SN)
    have := RIn.trans h1 (ih (some c) _ _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma prun_c (s : List (M.Γ M.k₁)) (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (h : SM M.k₁ = s) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.c o [] z SM SN)
      (some (pcfg M N Ph.d none [] ((s.map eMo).reverse ++ z) (Function.update SM M.k₁ [])
        (Function.update SN N.k₁ (eNo.symm false :: SN N.k₁)))) (s.length + 1) := by
  induction s generalizing o z SM with
  | nil => exact RIn.single (pstep_c_nil o z SM SN h)
  | cons c s ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_c_cons o c s z SM SN h)
    have h2 := ih (some (eMo c)) (eMo c :: z) (Function.update SM M.k₁ s)
      (Function.update_self _ _ _)
    have := RIn.trans h1 h2
    simp only [Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma prun_d (z : List Bool) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.d o [] z SM SN)
      (some (pfin M N SM (Function.update SN N.k₁
        (z.foldl (fun acc b => eNo.symm true :: eNo.symm b :: acc) (SN N.k₁)))))
      (z.length + 1) := by
  induction z generalizing o SN with
  | nil =>
    simp only [List.foldl_nil, Function.update_eq_self]
    exact RIn.single (pstep_d_nil o SM SN)
  | cons c z ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_d_cons o c z SM SN)
    have := RIn.trans h1 (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [Nat.add_comm] using this

lemma pinitList (x : List Bool) :
    initList (PM M N eMi eMo eNi eNo) x =
      pcfg M N Ph.a none x [] (fun _ => []) (fun _ => []) := by
  simp only [initList, pcfg]
  congr 1
  funext k
  rcases k with (_ | _) | k | k <;> rfl

lemma phaltList (w : List (N.Γ N.k₁)) :
    pfin M N (fun _ => []) (Function.update (fun _ => []) N.k₁ w) =
      haltList (PM M N eMi eMo eNi eNo) w := by
  simp only [pfin, haltList]
  congr 1
  funext k
  rcases k with (_ | _) | k | k
  · rfl
  · rfl
  · rfl
  · by_cases h : k = N.k₁
    · subst h
      simp [pmk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [pmk, h]
      split
      · rename_i heq
        exact absurd (Sum.inr_injective (Sum.inr_injective
          (heq : (Sum.inr (Sum.inr k) : PK M N) = Sum.inr (Sum.inr N.k₁)))) h
      · rfl

lemma pair_run {x s t : List Bool} {T₁ T₂ : ℕ}
    (h₁ : TM2OutputsInTime M (List.map eMi.symm x) (some (List.map eMo.symm s)) T₁)
    (h₂ : TM2OutputsInTime N (List.map eNi.symm x) (some (List.map eNo.symm t)) T₂) :
    RIn (PM M N eMi eMo eNi eNo).step (initList (PM M N eMi eMo eNi eNo) x)
      (some (haltList (PM M N eMi eMo eNi eNo)
        (List.map eNo.symm (BitstringEncoding.delimit s ++ t))))
      ((x.length + 1) + (x.length + 1) + T₁ + T₂ + (s.length + 1) + (s.length + 1)) := by
  rw [pinitList]
  have a1 := prun_a (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) x none []
    (fun _ => []) (fun _ => [])
  have a2 : RIn (PM M N eMi eMo eNi eNo).step
      (pcfg M N Ph.b none [] (x.reverse ++ []) (fun _ => []) (fun _ => []))
      (some (pliftCfgM M N (initList N (List.map eNi.symm x)).stk
        (initList M (List.map eMi.symm x)))) (x.length + 1) := by
    have := prun_b (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) (x.reverse ++ []) none
      (fun _ => []) (fun _ => [])
    have e1 : (List.map eMi.symm (x.reverse ++ [])).reverse ++ [] = List.map eMi.symm x := by
      simp [List.map_reverse]
    have e2 : (List.map eNi.symm (x.reverse ++ [])).reverse ++ [] = List.map eNi.symm x := by
      simp [List.map_reverse]
    have e3 : (x.reverse ++ []).length = x.length := by simp
    rw [e1, e2, e3, initList_eq, ← initList_stk] at this
    exact this
  have a3 := prun_M (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo)
    (initList N (List.map eNi.symm x)).stk h₁
  have a4 : RIn (PM M N eMi eMo eNi eNo).step
      (pliftCfgM M N (initList N (List.map eNi.symm x)).stk (haltList M (List.map eMo.symm s)))
      (some (pcfg M N Ph.c none [] [] (haltList M (List.map eMo.symm s)).stk
        (haltList N (List.map eNo.symm t)).stk)) T₂ :=
    prun_N (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo)
      (haltList M (List.map eMo.symm s)).stk h₂
  have a5 : RIn (PM M N eMi eMo eNi eNo).step
      (pcfg M N Ph.c none [] [] (haltList M (List.map eMo.symm s)).stk
        (haltList N (List.map eNo.symm t)).stk)
      (some (pcfg M N Ph.d none [] s.reverse (fun _ => [])
        (Function.update (fun _ => []) N.k₁ (eNo.symm false :: List.map eNo.symm t))))
      (s.length + 1) := by
    have := prun_c (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) (List.map eMo.symm s)
      none [] (haltList M (List.map eMo.symm s)).stk (haltList N (List.map eNo.symm t)).stk
      (haltList_stk_self M _)
    have e1 : (List.map eMo (List.map eMo.symm s)).reverse ++ [] = s.reverse := by simp
    have e2 : (List.map eMo.symm s).length = s.length := by simp
    rw [e1, e2, haltList_stk_update, haltList_stk_self, haltList_stk N, Function.update_idem]
      at this
    rw [haltList_stk N]
    exact this
  have a6 : RIn (PM M N eMi eMo eNi eNo).step
      (pcfg M N Ph.d none [] s.reverse (fun _ => [])
        (Function.update (fun _ => []) N.k₁ (eNo.symm false :: List.map eNo.symm t)))
      (some (haltList (PM M N eMi eMo eNi eNo)
        (List.map eNo.symm (BitstringEncoding.delimit s ++ t)))) (s.length + 1) := by
    have := prun_d (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) s.reverse none
      (fun _ => [])
      (Function.update (fun _ => []) N.k₁ (eNo.symm false :: List.map eNo.symm t))
    have e1 : s.reverse.length = s.length := by simp
    rw [Function.update_self, Function.update_idem, foldl_delimit, e1, phaltList] at this
    exact this
  exact ((((a1.trans a2).trans a3).trans a4).trans a5).trans a6

end Pr

open Pr in

theorem pair_polyTime {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (g : α → γ) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a : α => (f a, g a)) := by
  obtain ⟨M⟩ := hf
  obtain ⟨N⟩ := hg
  obtain ⟨B, hB⟩ := exists_pushBound M.tm
  refine ⟨{ tm := PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := N.outputAlphabet
            time := Polynomial.C 2 * (Polynomial.X + 1) + M.time + N.time +
              Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1)
            outputsFun := fun a => ?_ }⟩
  have hM := M.outputsFun a
  have hN := N.outputsFun a
  set x := (BitstringEncoding.toEncoding (α := α)).encode a with hx
  set s := (BitstringEncoding.toEncoding (α := β)).encode (f a) with hs
  set t := (BitstringEncoding.toEncoding (α := γ)).encode (g a) with ht
  have henc : (BitstringEncoding.toEncoding (α := β × γ)).encode (f a, g a) =
      BitstringEncoding.delimit s ++ t := rfl
  have hlen : s.length ≤ x.length + M.time.eval x.length * B := by
    have := out_len M.tm hB hM
    simpa using this
  have hrun := pair_run (M := M.tm) (N := N.tm) (eMi := M.inputAlphabet)
    (eMo := M.outputAlphabet) (eNi := N.inputAlphabet) (eNo := N.outputAlphabet)
    (x := x) (s := s) (t := t) hM hN
  have hb : (x.length + 1) + (x.length + 1) + M.time.eval x.length + N.time.eval x.length +
      (s.length + 1) + (s.length + 1) ≤
      (Polynomial.C 2 * (Polynomial.X + 1) + M.time + N.time +
        Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1)).eval x.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    generalize M.time.eval x.length * B = W at *
    omega
  have hin : List.map ((Equiv.refl Bool :
      (PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet).Γ
        (PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet).k₀ ≃
      Bool).invFun) x = x := List.map_id _
  have key : ∀ l : List Bool, l = x →
      TM2OutputsInTime
        (PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet) l
        (some (List.map N.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β × γ)).encode (f a, g a))))
        ((Polynomial.C 2 * (Polynomial.X + 1) + M.time + N.time +
          Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1)).eval x.length) := by
    rintro l rfl
    rw [henc]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := hrun.mono hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin

namespace Cm

variable (M N : FinTM2) (eo : M.Γ M.k₁ ≃ Bool) (ei : N.Γ N.k₀ ≃ Bool)

abbrev KK : Type := M.K ⊕ (N.K ⊕ Unit)

abbrev LL : Type := M.Λ ⊕ (N.Λ ⊕ Bool)

abbrev VV : Type := M.σ × N.σ × Option Bool

abbrev GG : KK M N → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k M.Γ
    (fun k' => Sum.casesOn (motive := fun _ => Type) k' N.Γ (fun _ => Bool))

def liftM : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftM q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftM q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftM q₁) (liftM q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

def liftN : TM2.Stmt N.Γ N.Λ N.σ → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (liftN q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftN q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftN q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (liftN q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftN q₁) (liftN q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .halt

def prog : LL M N → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | Sum.inl l => liftM M N (M.m l)
  | Sum.inr (Sum.inl l) => liftN M N (N.m l)
  | Sum.inr (Sum.inr false) =>
    .pop (Sum.inl M.k₁) (fun v (o : Option (M.Γ M.k₁)) => (v.1, v.2.1, o.map eo)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr false))
        (.goto fun _ => Sum.inr (Sum.inr true))
  | Sum.inr (Sum.inr true) =>
    .pop (Sum.inr (Sum.inr ())) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl N.k₀)) (fun v => ei.symm (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr true))
        (.goto fun _ => Sum.inr (Sum.inl N.main))

def Cmp : FinTM2 :=
  letI := M.kFin
  letI := N.kFin
  letI := M.ΛFin
  letI := N.ΛFin
  letI := M.σFin
  letI := N.σFin
  { K := KK M N
    k₀ := Sum.inl M.k₀
    k₁ := Sum.inr (Sum.inl N.k₁)
    Γ := GG M N
    Λ := LL M N
    main := Sum.inl M.main
    σ := VV M N
    initialState := (M.initialState, N.initialState, none)
    Γk₀Fin := M.Γk₀Fin
    m := prog M N eo ei }

def mk (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) :
    ∀ k : KK M N, List (GG M N k)
  | Sum.inl k => SM k
  | Sum.inr (Sum.inl k) => SN k
  | Sum.inr (Sum.inr _) => a

variable {M N} {eo} {ei}

lemma upd_M (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (k : M.K)
    (v : List (GG M N (Sum.inl k))) :
    Function.update (mk M N SM SN a) (Sum.inl k) v = mk M N (Function.update SM k v) SN a := by
  funext k'
  rcases k' with k' | k' | k'
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]
  · simp [Function.update, mk]
  · simp [Function.update, mk]

lemma upd_N (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (k : N.K)
    (v : List (GG M N (Sum.inr (Sum.inl k)))) :
    Function.update (mk M N SM SN a) (Sum.inr (Sum.inl k)) v =
      mk M N SM (Function.update SN k v) a := by
  funext k'
  rcases k' with k' | k' | k'
  · simp [Function.update, mk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]
  · simp [Function.update, mk]

lemma upd_A (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (v : List (GG M N (Sum.inr (Sum.inr ())))) :
    Function.update (mk M N SM SN a) (Sum.inr (Sum.inr ())) v = mk M N SM SN v := by
  funext k'
  rcases k' with k' | k' | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · simp [Function.update, mk]

lemma mk_nil : mk M N (fun _ => []) (fun _ => []) [] = fun _ => [] := by
  funext k
  rcases k with k | k | k <;> rfl

def liftCfgM (c : TM2.Cfg M.Γ M.Λ M.σ) : (Cmp M N eo ei).Cfg :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl), (c.var, N.initialState, none),
    mk M N c.stk (fun _ => []) []⟩

def liftCfgN (c : TM2.Cfg N.Γ N.Λ N.σ) : (Cmp M N eo ei).Cfg :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (M.initialState, c.var, none),
    mk M N (fun _ => []) c.stk []⟩

def cfg (b : Bool) (o : Option Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k))
    (a : List Bool) : (Cmp M N eo ei).Cfg :=
  ⟨some (Sum.inr (Sum.inr b)), (M.initialState, N.initialState, o), mk M N SM SN a⟩

lemma stepAux_liftM (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftM M N q) (v, N.initialState, none) (mk M N S (fun _ => []) []) =
      liftCfgM (eo := eo) (ei := ei) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | load a q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftM, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftM {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : M.step c = some c') :
    (Cmp M N eo ei).step (liftCfgM c) = some (liftCfgM c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (liftM M N (M.m l)) (v, N.initialState, none)
      (mk M N S (fun _ => []) [])) = _
    exact congrArg some (stepAux_liftM (eo := eo) (ei := ei) (M.m l) v S)

lemma iterate_liftM (n : ℕ) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (flip bind (Cmp M N eo ei).step)^[n] (some (liftCfgM c)) = some (liftCfgM c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    change (flip bind (Cmp M N eo ei).step)^[n] ((Cmp M N eo ei).step (liftCfgM c)) = _
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [step_liftM hs]
      exact ih c₁ h

lemma stepAux_liftN (q : TM2.Stmt N.Γ N.Λ N.σ) (v : N.σ) (S : ∀ k, List (N.Γ k)) :
    TM2.stepAux (liftN M N q) (M.initialState, v, none) (mk M N (fun _ => []) S []) =
      liftCfgN (eo := eo) (ei := ei) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftN, TM2.stepAux]
    rw [upd_N]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftN, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftN, TM2.stepAux]
    rw [upd_N]
    exact ih _ _
  | load a q ih =>
    simp only [liftN, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftN, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftN (c : TM2.Cfg N.Γ N.Λ N.σ) :
    (Cmp M N eo ei).step (liftCfgN c) = (N.step c).map liftCfgN := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (liftN M N (N.m l)) (M.initialState, v, none)
      (mk M N (fun _ => []) S [])) = _
    rw [stepAux_liftN]
    rfl

lemma iterate_liftN (n : ℕ) (o : Option (TM2.Cfg N.Γ N.Λ N.σ)) :
    (flip bind (Cmp M N eo ei).step)^[n] (o.map liftCfgN) =
      ((flip bind N.step)^[n] o).map liftCfgN := by
  have hs : Function.Semiconj (Option.map (liftCfgN (M := M) (N := N) (eo := eo) (ei := ei)))
      (flip bind N.step) (flip bind (Cmp M N eo ei).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (N.step c).map liftCfgN = (Cmp M N eo ei).step (liftCfgN c)
      rw [step_liftN]
  exact ((hs.iterate_right n) o).symm

lemma step_mv1_cons (o : Option Bool) (c : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (h : SM M.k₁ = c :: s) :
    (Cmp M N eo ei).step (cfg false o SM SN a) =
      some (cfg false (some (eo c)) (Function.update SM M.k₁ s) SN (eo c :: a)) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr false)))
    (M.initialState, N.initialState, o) (mk M N SM SN a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv1_nil (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (h : SM M.k₁ = []) :
    (Cmp M N eo ei).step (cfg false o SM SN a) =
      some (cfg true none (Function.update SM M.k₁ []) SN a) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr false)))
    (M.initialState, N.initialState, o) (mk M N SM SN a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv2_cons (o : Option Bool) (c : Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) :
    (Cmp M N eo ei).step (cfg true o SM SN (c :: a)) =
      some (cfg true (some c) SM (Function.update SN N.k₀ (ei.symm c :: SN N.k₀)) a) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr true)))
    (M.initialState, N.initialState, o) (mk M N SM SN (c :: a))) = _
  simp [prog, TM2.stepAux, mk, upd_N, upd_A, cfg]
  rfl

lemma step_mv2_nil (o : Option Bool) (SN : ∀ k, List (N.Γ k)) :
    (Cmp M N eo ei).step (cfg true o (fun _ => []) SN []) =
      some (liftCfgN ⟨some N.main, N.initialState, SN⟩) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr true)))
    (M.initialState, N.initialState, o) (mk M N (fun _ => []) SN [])) = _
  simp [prog, TM2.stepAux, mk, upd_N, upd_A, liftCfgN]
  rfl

lemma mv1_run (s : List (M.Γ M.k₁)) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (h : SM M.k₁ = s) :
    RIn (Cmp M N eo ei).step (cfg false o SM SN a)
      (some (cfg true none (Function.update SM M.k₁ []) SN ((s.map eo).reverse ++ a)))
      (s.length + 1) := by
  induction s generalizing o SM a with
  | nil => exact RIn.single (step_mv1_nil o SM SN a h)
  | cons c s ih =>
    have h1 := RIn.single (step_mv1_cons (eo := eo) (ei := ei) o c s SM SN a h)
    have h2 := ih (some (eo c)) (Function.update SM M.k₁ s) (eo c :: a)
      (Function.update_self _ _ _)
    have := RIn.trans h1 h2
    simp only [Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma mv2_run (a : List Bool) (o : Option Bool) (SN : ∀ k, List (N.Γ k)) :
    RIn (Cmp M N eo ei).step (cfg true o (fun _ => []) SN a)
      (some (liftCfgN ⟨some N.main, N.initialState,
        Function.update SN N.k₀ ((a.map ei.symm).reverse ++ SN N.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o SN with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (step_mv2_nil o SN)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_mv2_cons (eo := eo) (ei := ei) o c (fun _ => []) SN a))
      (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma initList_Cmp (s : List (M.Γ M.k₀)) :
    initList (Cmp M N eo ei) s = liftCfgM (initList M s) := by
  simp only [initList, liftCfgM]
  congr 1
  funext k
  rcases k with k | k | k
  · by_cases h : k = M.k₀
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (heq : (Sum.inl k : KK M N) = Sum.inl M.k₀)) h
      · rfl
  · rfl
  · rfl

lemma initList_N (s : List (N.Γ N.k₀)) :
    liftCfgN (eo := eo) (ei := ei)
      ⟨some N.main, N.initialState, Function.update (fun _ => []) N.k₀ s⟩ =
      liftCfgN (eo := eo) (ei := ei) (initList N s) := by
  have : (initList N s) = ⟨some N.main, N.initialState, (initList N s).stk⟩ := rfl
  rw [this, initList_stk]

lemma haltList_Cmp (s : List (N.Γ N.k₁)) :
    liftCfgN (eo := eo) (ei := ei) (haltList N s) = haltList (Cmp M N eo ei) s := by
  simp only [liftCfgN, haltList]
  congr 1
  funext k
  rcases k with k | k | k
  · rfl
  · by_cases h : k = N.k₁
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (Sum.inr_injective
          (heq : (Sum.inr (Sum.inl k) : KK M N) = Sum.inr (Sum.inl N.k₁)))) h
      · rfl
  · rfl

lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (Cmp M N eo ei).step (initList (Cmp M N eo ei) s)
      (some (cfg false none (haltList M out).stk (fun _ => []) [])) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  rw [initList_Cmp]
  exact iterate_liftM n (initList M s) (haltList M out) hn

lemma run_N {s : List (N.Γ N.k₀)} {out : List (N.Γ N.k₁)} {T : ℕ}
    (h : TM2OutputsInTime N s (some out) T) :
    RIn (Cmp M N eo ei).step (liftCfgN (initList N s))
      (some (haltList (Cmp M N eo ei) out)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  have := iterate_liftN (M := M) (N := N) (eo := eo) (ei := ei) n (some (initList N s))
  change (flip bind (Cmp M N eo ei).step)^[n] (Option.map liftCfgN (some (initList N s))) = _
  rw [this]
  refine (congrArg (Option.map liftCfgN) hn).trans ?_
  show some (liftCfgN (haltList N out)) = _
  rw [haltList_Cmp]

lemma transfer_run (out : List (M.Γ M.k₁)) :
    RIn (Cmp M N eo ei).step (cfg false none (haltList M out).stk (fun _ => []) [])
      (some (liftCfgN (initList N (List.map ei.symm (List.map eo out)))))
      ((out.length + 1) + (out.length + 1)) := by
  have h2 := mv1_run (eo := eo) (ei := ei) out none (haltList M out).stk (fun _ => []) []
    (haltList_stk_self M out)
  rw [haltList_stk_update] at h2
  have h3 := mv2_run (M := M) (eo := eo) (ei := ei) ((out.map eo).reverse ++ []) none
    (fun _ => [])
  have hcfg : (List.map ei.symm ((out.map eo).reverse ++ [])).reverse ++ [] =
      List.map ei.symm (List.map eo out) := by
    simp [List.map_reverse]
  rw [hcfg, initList_N] at h3
  have hlen : ((out.map eo).reverse ++ []).length = out.length := by simp
  rw [hlen] at h3
  exact h2.trans h3

lemma comp_run {s : List (M.Γ M.k₀)} {mid : List Bool} {out : List (N.Γ N.k₁)} {T₁ T₂ : ℕ}
    (h₁ : TM2OutputsInTime M s (some (List.map eo.symm mid)) T₁)
    (h₂ : TM2OutputsInTime N (List.map ei.symm mid) (some out) T₂) :
    RIn (Cmp M N eo ei).step (initList (Cmp M N eo ei) s)
      (some (haltList (Cmp M N eo ei) out))
      (T₁ + ((mid.length + 1) + (mid.length + 1)) + T₂) := by
  have a1 := run_M (N := N) (eo := eo) (ei := ei) h₁
  have a2 := transfer_run (M := M) (N := N) (eo := eo) (ei := ei) (List.map eo.symm mid)
  have a3 := run_N (M := M) (eo := eo) (ei := ei) h₂
  have hmid : List.map eo (List.map eo.symm mid) = mid := by simp
  have hlen : (List.map eo.symm mid).length = mid.length := by simp
  rw [hmid, hlen] at a2
  exact (a1.trans a2).trans a3

end Cm

open Cm in

theorem comp_polyTime {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (g : β → γ) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  obtain ⟨M⟩ := hf
  obtain ⟨N⟩ := hg
  obtain ⟨B, hB⟩ := exists_pushBound M.tm
  refine ⟨{ tm := Cmp M.tm N.tm M.outputAlphabet N.inputAlphabet
            inputAlphabet := M.inputAlphabet
            outputAlphabet := N.outputAlphabet
            time := M.time + Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1) +
              N.time.comp (Polynomial.X + M.time * Polynomial.C B)
            outputsFun := fun a => ?_ }⟩
  have hM := M.outputsFun a
  have hN := N.outputsFun (f a)
  set x := (BitstringEncoding.toEncoding (α := α)).encode a with hx
  set y := (BitstringEncoding.toEncoding (α := β)).encode (f a) with hy
  have hlen : y.length ≤ x.length + M.time.eval x.length * B := by
    have := out_len M.tm hB hM
    simpa using this
  have hrun := comp_run (M := M.tm) (N := N.tm) (eo := M.outputAlphabet)
    (ei := N.inputAlphabet) (mid := y) hM hN
  have hb : M.time.eval x.length + ((y.length + 1) + (y.length + 1)) + N.time.eval y.length ≤
      (M.time + Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1) +
        N.time.comp (Polynomial.X + M.time * Polynomial.C B)).eval x.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    have := eval_mono N.time hlen
    generalize M.time.eval x.length * B = W at *
    omega
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := hrun.mono hb
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

namespace Fs

inductive Ph
  | parse
  | erase
  | move
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{Ph.parse, Ph.erase, Ph.move}, by intro x; cases x <;> simp⟩

variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

abbrev G : Bool ⊕ M.K → Type := fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

def liftStmt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .halt

def prog : M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | Sum.inl l => liftStmt M (M.m l)
  | Sum.inr .parse =>
    .pop (Sum.inl false) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (Sum.inl false) (fun v o => (v.1, o)) <|
          .push (Sum.inl true) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr .parse)
        (.goto fun _ => Sum.inr .erase)
  | Sum.inr .erase =>
    .pop (Sum.inl false) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome) (.goto fun _ => Sum.inr .erase)
        (.goto fun _ => Sum.inr .move)
  | Sum.inr .move =>
    .pop (Sum.inl true) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inr M.k₀) (fun v => e.symm (v.2.getD false)) <|
          .goto fun _ => Sum.inr .move)
        (.goto fun _ => Sum.inl M.main)

def N : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Bool ⊕ M.K
    k₀ := Sum.inl false
    k₁ := Sum.inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := Sum.inr .parse
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog M e }

def mk (i a : List Bool) (S : ∀ k, List (M.Γ k)) : ∀ k : Bool ⊕ M.K, List (G M k)
  | Sum.inl false => i
  | Sum.inl true => a
  | Sum.inr k => S k

variable {M} {e}

lemma upd_inp (i a : List Bool) (i' : List (G M (Sum.inl false))) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i a S) (Sum.inl false) i' = mk M i' a S := by
  funext k
  rcases k with (_ | _) | k <;> simp [Function.update, mk]

lemma upd_aux (i a : List Bool) (a' : List (G M (Sum.inl true))) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i a S) (Sum.inl true) a' = mk M i a' S := by
  funext k
  rcases k with (_ | _) | k <;> simp [Function.update, mk]

lemma upd_inr (i a : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K) (v : List (G M (Sum.inr k))) :
    Function.update (mk M i a S) (Sum.inr k) v = mk M i a (Function.update S k v) := by
  funext k'
  rcases k' with (_ | _) | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]

def liftCfg (c : TM2.Cfg M.Γ M.Λ M.σ) : (N M e).Cfg :=
  ⟨c.l.map Sum.inl, (c.var, none), mk M [] [] c.stk⟩

def cfg (l : Ph) (o : Option Bool) (i a : List Bool) (S : ∀ k, List (M.Γ k)) : (N M e).Cfg :=
  ⟨some (Sum.inr l), (M.initialState, o), mk M i a S⟩

lemma stepAux_lift (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftStmt M q) (v, none) (mk M [] [] S) = liftCfg (e := e) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [upd_inr]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [upd_inr]
    exact ih _ _
  | load a q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_lift (c : TM2.Cfg M.Γ M.Λ M.σ) :
    (N M e).step (liftCfg c) = (M.step c).map liftCfg := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (liftStmt M (M.m l)) (v, none) (mk M [] [] S)) = _
    rw [stepAux_lift]
    rfl

lemma iterate_lift (n : ℕ) (o : Option (TM2.Cfg M.Γ M.Λ M.σ)) :
    (flip bind (N M e).step)^[n] (o.map liftCfg) = ((flip bind M.step)^[n] o).map liftCfg := by
  have hs : Function.Semiconj (Option.map (liftCfg (M := M) (e := e))) (flip bind M.step)
      (flip bind (N M e).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (M.step c).map liftCfg = (N M e).step (liftCfg c)
      rw [step_lift]
  exact ((hs.iterate_right n) o).symm

lemma step_parse_false (o : Option Bool) (rest a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .parse o (false :: rest) a S) = some (cfg .erase (some false) rest a S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .parse)) (M.initialState, o)
    (mk M (false :: rest) a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_parse_true (o : Option Bool) (c : Bool) (rest a : List Bool)
    (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .parse o (true :: c :: rest) a S) =
      some (cfg .parse (some c) rest (c :: a) S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .parse)) (M.initialState, o)
    (mk M (true :: c :: rest) a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_erase_cons (o : Option Bool) (b : Bool) (t a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .erase o (b :: t) a S) = some (cfg .erase (some b) t a S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .erase)) (M.initialState, o)
    (mk M (b :: t) a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_erase_nil (o : Option Bool) (a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .erase o [] a S) = some (cfg .move none [] a S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .erase)) (M.initialState, o) (mk M [] a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_move_cons (o : Option Bool) (c : Bool) (a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .move o [] (c :: a) S) =
      some (cfg .move (some c) [] a
        (Function.update S M.k₀ (e.symm c :: S M.k₀))) := by
  show some (TM2.stepAux (prog M e (Sum.inr .move)) (M.initialState, o) (mk M [] (c :: a) S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_move_nil (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .move o [] [] S) = some (liftCfg ⟨some M.main, M.initialState, S⟩) := by
  show some (TM2.stepAux (prog M e (Sum.inr .move)) (M.initialState, o) (mk M [] [] S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma parse_run (s : List Bool) (rest : List Bool) (a : List Bool) (o : Option Bool)
    (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cfg .parse o (BitstringEncoding.delimit s ++ rest) a S)
      (some (cfg .erase (some false) rest (s.reverse ++ a) S)) (s.length + 1) := by
  induction s generalizing a o with
  | nil => exact RIn.single (step_parse_false o rest a S)
  | cons c s ih =>
    have h1 := RIn.single (step_parse_true (M := M) (e := e) o c (BitstringEncoding.delimit s ++ rest) a S)
    have h2 := ih (c :: a) (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma erase_run (t a : List Bool) (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cfg .erase o t a S) (some (cfg .move none [] a S)) (t.length + 1) := by
  induction t generalizing o with
  | nil => exact RIn.single (step_erase_nil o a S)
  | cons b t ih =>
    have := RIn.trans (RIn.single (step_erase_cons (M := M) (e := e) o b t a S)) (ih (some b))
    simpa [Nat.add_comm] using this

lemma move_run (a : List Bool) (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cfg .move o [] a S)
      (some (liftCfg ⟨some M.main, M.initialState,
        Function.update S M.k₀ ((a.map e.symm).reverse ++ S M.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o S with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (step_move_nil o S)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_move_cons (M := M) (e := e) o c a S)) (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma initList_N (l : List Bool) :
    initList (N M e) l = cfg .parse none l [] (fun _ => []) := by
  simp only [initList, cfg]
  congr 1
  funext k
  rcases k with (_ | _) | k
  · rfl
  · rfl
  · rfl

lemma initList_M (s : List (M.Γ M.k₀)) :
    liftCfg (e := e) ⟨some M.main, M.initialState, Function.update (fun _ => []) M.k₀ s⟩ =
      liftCfg (e := e) (initList M s) := by
  simp only [initList]
  congr 3
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp
  · rw [Function.update_of_ne h, dif_neg h]

lemma haltList_lift (s : List (M.Γ M.k₁)) : liftCfg (e := e) (haltList M s) = haltList (N M e) s := by
  simp only [liftCfg, haltList]
  congr 1
  funext k
  rcases k with (_ | _) | k
  · rfl
  · rfl
  · by_cases h : k = M.k₁
    · subst h
      simp only [mk]
      split
      · split
        · rfl
        · rename_i hne
          exact absurd rfl hne
      · rename_i hne
        exact absurd trivial hne
    · simp only [mk, dif_neg h]
      split
      · rename_i heq
        exact absurd (Sum.inr_injective (heq : (Sum.inr k : Bool ⊕ M.K) = Sum.inr M.k₁)) h
      · rfl

variable (M e) in
lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (N M e).step (liftCfg (e := e) (initList M s)) (some (haltList (N M e) out)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  have := iterate_lift (M := M) (e := e) n (some (initList M s))
  change (flip bind (N M e).step)^[n] (Option.map liftCfg (some (initList M s))) = _
  rw [this]
  refine (congrArg (Option.map liftCfg) hn).trans ?_
  show some (liftCfg (haltList M out)) = _
  rw [haltList_lift]

end Fs

open Fs in

theorem comp_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × γ => f p.1) := by
  obtain ⟨M⟩ := hf
  refine ⟨{ tm := N M.tm M.inputAlphabet
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := M.outputAlphabet
            time := Polynomial.X + 2 + M.time
            outputsFun := fun p => ?_ }⟩
  set s := BitstringEncoding.bitEncode p.1 with hs
  set t := BitstringEncoding.bitEncode p.2 with ht
  have henc : (BitstringEncoding.toEncoding (α := α × γ)).encode p =
      BitstringEncoding.delimit s ++ t := rfl
  have hin : List.map ((Equiv.refl Bool : (N M.tm M.inputAlphabet).Γ (N M.tm M.inputAlphabet).k₀ ≃
      Bool).invFun) ((BitstringEncoding.toEncoding (α := α × γ)).encode p) =
      BitstringEncoding.delimit s ++ t := by
    rw [henc]; exact List.map_id _
  have hrun : RIn (N M.tm M.inputAlphabet).step (initList (N M.tm M.inputAlphabet) (BitstringEncoding.delimit s ++ t))
      (some (haltList (N M.tm M.inputAlphabet) (List.map M.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := β)).encode (f p.1)))))
      ((s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length) := by
    rw [initList_N]
    have h1 := parse_run (M := M.tm) (e := M.inputAlphabet) s t [] none (fun _ => [])
    have h2 := erase_run (M := M.tm) (e := M.inputAlphabet) t (s.reverse ++ []) (some false) (fun _ => [])
    have h3 := move_run (M := M.tm) (e := M.inputAlphabet) (s.reverse ++ []) none (fun _ => [])
    have h4 := run_M M.tm M.inputAlphabet (M.outputsFun p.1)
    have hcfg : (List.map M.inputAlphabet.symm (s.reverse ++ [])).reverse ++ [] =
        List.map M.inputAlphabet.invFun s := by
      simp [List.map_reverse]
    rw [hcfg, initList_M] at h3
    have hlen : (s.reverse ++ []).length = s.length := by simp
    rw [hlen] at h3
    exact ((h1.trans h2).trans h3).trans h4
  have hn : ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length =
      2 * s.length + 1 + t.length := by
    rw [henc]; simp [BitstringEncoding.length_delimit]
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (Polynomial.X + 2 + M.time).eval
        ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length := by
    rw [hn]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    have := eval_mono M.time (show s.length ≤ 2 * s.length + 1 + t.length by omega)
    omega
  have key : ∀ l : List Bool, l = BitstringEncoding.delimit s ++ t →
      TM2OutputsInTime (N M.tm M.inputAlphabet) l
        (some (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1))))
        ((Polynomial.X + 2 + M.time).eval
          ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := hrun.mono hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin

end Erdos78Pair

end

section
open ComplexityTheory
open Turing Computability

namespace Erdos78While

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma enc_pair {α : Type} [BitstringEncoding α] (p : Bool × α) :
    (BitstringEncoding.toEncoding (α := Bool × α)).encode p =
      true :: p.1 :: false :: BitstringEncoding.bitEncode p.2 := rfl

variable (M : FinTM2) (eo : M.Γ M.k₁ ≃ Bool) (ei : M.Γ M.k₀ ≃ Bool)

abbrev KK : Type := M.K ⊕ Unit

abbrev LL : Type := M.Λ ⊕ Option Bool

abbrev VV : Type := M.σ × Option Bool

abbrev GG : KK M → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k M.Γ (fun _ => Bool)

def liftM : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (GG M) (LL M) (VV M)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftM q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftM q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftM q₁) (liftM q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr none)

def prog : LL M → TM2.Stmt (GG M) (LL M) (VV M)
  | Sum.inl l => liftM M (M.m l)
  | Sum.inr none =>
    .pop (Sum.inl M.k₁) (fun v (_ : Option (M.Γ M.k₁)) => v) <|
    .pop (Sum.inl M.k₁) (fun v (o : Option (M.Γ M.k₁)) => (v.1, o.map eo)) <|
    .pop (Sum.inl M.k₁) (fun v (_ : Option (M.Γ M.k₁)) => v) <|
      .branch (fun v => v.2 == some true)
        (.load (fun v => (v.1, none)) .halt)
        (.goto fun _ => Sum.inr (some false))
  | Sum.inr (some false) =>
    .pop (Sum.inl M.k₁) (fun v (o : Option (M.Γ M.k₁)) => (v.1, o.map eo)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inr ()) (fun v => v.2.getD false) <|
          .goto fun _ => Sum.inr (some false))
        (.goto fun _ => Sum.inr (some true))
  | Sum.inr (some true) =>
    .pop (Sum.inr ()) (fun v (o : Option Bool) => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inl M.k₀) (fun v => ei.symm (v.2.getD false)) <|
          .goto fun _ => Sum.inr (some true))
        (.goto fun _ => Sum.inl M.main)

def Wh : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := KK M
    k₀ := Sum.inl M.k₀
    k₁ := Sum.inl M.k₁
    Γ := GG M
    Λ := LL M
    main := Sum.inl M.main
    σ := VV M
    initialState := (M.initialState, none)
    Γk₀Fin := M.Γk₀Fin
    m := prog M eo ei }

def mk (SM : ∀ k, List (M.Γ k)) (a : List Bool) : ∀ k : KK M, List (GG M k)
  | Sum.inl k => SM k
  | Sum.inr _ => a

variable {M} {eo} {ei}

lemma upd_M (SM : ∀ k, List (M.Γ k)) (a : List Bool) (k : M.K)
    (v : List (GG M (Sum.inl k))) :
    Function.update (mk M SM a) (Sum.inl k) v = mk M (Function.update SM k v) a := by
  funext k'
  rcases k' with k' | k'
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]
  · simp [Function.update, mk]

lemma upd_A (SM : ∀ k, List (M.Γ k)) (a : List Bool)
    (v : List (GG M (Sum.inr ()))) :
    Function.update (mk M SM a) (Sum.inr ()) v = mk M SM v := by
  funext k'
  rcases k' with k' | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]

def liftCfgM (c : TM2.Cfg M.Γ M.Λ M.σ) : (Wh M eo ei).Cfg :=
  ⟨some (c.l.elim (Sum.inr none) Sum.inl), (c.var, none), mk M c.stk []⟩

def cfg (b : Bool) (o : Option Bool) (SM : ∀ k, List (M.Γ k)) (a : List Bool) :
    (Wh M eo ei).Cfg :=
  ⟨some (Sum.inr (some b)), (M.initialState, o), mk M SM a⟩

def post (SM : ∀ k, List (M.Γ k)) : (Wh M eo ei).Cfg :=
  ⟨some (Sum.inr none), (M.initialState, none), mk M SM []⟩

def fin (SM : ∀ k, List (M.Γ k)) : (Wh M eo ei).Cfg :=
  ⟨none, (M.initialState, none), mk M SM []⟩

lemma stepAux_liftM (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftM M q) (v, none) (mk M S []) =
      liftCfgM (eo := eo) (ei := ei) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | load a q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftM, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftM {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : M.step c = some c') :
    (Wh M eo ei).step (liftCfgM c) = some (liftCfgM c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (liftM M (M.m l)) (v, none) (mk M S [])) = _
    exact congrArg some (stepAux_liftM (eo := eo) (ei := ei) (M.m l) v S)

lemma iterate_liftM (n : ℕ) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (flip bind (Wh M eo ei).step)^[n] (some (liftCfgM c)) = some (liftCfgM c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    change (flip bind (Wh M eo ei).step)^[n] ((Wh M eo ei).step (liftCfgM c)) = _
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [step_liftM hs]
      exact ih c₁ h

lemma step_post_true (c1 c2 c3 : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (h : SM M.k₁ = c1 :: c2 :: c3 :: s) (hc : eo c2 = true) :
    (Wh M eo ei).step (post SM) = some (fin (Function.update SM M.k₁ s)) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr none)) (M.initialState, none)
    (mk M SM [])) = _
  simp [prog, TM2.stepAux, mk, upd_M, fin, h, hc]
  rfl

lemma step_post_false (c1 c2 c3 : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (h : SM M.k₁ = c1 :: c2 :: c3 :: s) (hc : eo c2 = false) :
    (Wh M eo ei).step (post SM) =
      some (cfg false (some false) (Function.update SM M.k₁ s) []) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr none)) (M.initialState, none)
    (mk M SM [])) = _
  simp [prog, TM2.stepAux, mk, upd_M, cfg, h, hc]
  rfl

lemma step_mv1_cons (o : Option Bool) (c : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (a : List Bool) (h : SM M.k₁ = c :: s) :
    (Wh M eo ei).step (cfg false o SM a) =
      some (cfg false (some (eo c)) (Function.update SM M.k₁ s) (eo c :: a)) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some false)))
    (M.initialState, o) (mk M SM a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv1_nil (o : Option Bool) (SM : ∀ k, List (M.Γ k)) (a : List Bool)
    (h : SM M.k₁ = []) :
    (Wh M eo ei).step (cfg false o SM a) =
      some (cfg true none (Function.update SM M.k₁ []) a) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some false)))
    (M.initialState, o) (mk M SM a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv2_cons (o : Option Bool) (c : Bool) (SM : ∀ k, List (M.Γ k)) (a : List Bool) :
    (Wh M eo ei).step (cfg true o SM (c :: a)) =
      some (cfg true (some c) (Function.update SM M.k₀ (ei.symm c :: SM M.k₀)) a) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some true)))
    (M.initialState, o) (mk M SM (c :: a))) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg]
  rfl

lemma step_mv2_nil (o : Option Bool) (SM : ∀ k, List (M.Γ k)) :
    (Wh M eo ei).step (cfg true o SM []) =
      some (liftCfgM ⟨some M.main, M.initialState, SM⟩) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some true)))
    (M.initialState, o) (mk M SM [])) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, liftCfgM]
  rfl

lemma mv1_run (s : List (M.Γ M.k₁)) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (a : List Bool) (h : SM M.k₁ = s) :
    RIn (Wh M eo ei).step (cfg false o SM a)
      (some (cfg true none (Function.update SM M.k₁ []) ((s.map eo).reverse ++ a)))
      (s.length + 1) := by
  induction s generalizing o SM a with
  | nil => exact RIn.single (step_mv1_nil o SM a h)
  | cons c s ih =>
    have h1 := RIn.single (step_mv1_cons (eo := eo) (ei := ei) o c s SM a h)
    have h2 := ih (some (eo c)) (Function.update SM M.k₁ s) (eo c :: a)
      (Function.update_self _ _ _)
    have := RIn.trans h1 h2
    simp only [Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma mv2_run (a : List Bool) (o : Option Bool) (SM : ∀ k, List (M.Γ k)) :
    RIn (Wh M eo ei).step (cfg true o SM a)
      (some (liftCfgM ⟨some M.main, M.initialState,
        Function.update SM M.k₀ ((a.map ei.symm).reverse ++ SM M.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o SM with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (step_mv2_nil o SM)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_mv2_cons (eo := eo) (ei := ei) o c SM a))
      (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma initList_stk (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (initList M s).stk = Function.update (fun _ => []) M.k₀ s := by
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

lemma haltList_stk_self (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk M.k₁ = s := by
  simp [haltList]

lemma haltList_stk_update (M : FinTM2) (s : List (M.Γ M.k₁)) :
    Function.update (haltList M s).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp
  · simp [haltList, h]

lemma haltList_stk_upd (M : FinTM2) (s t : List (M.Γ M.k₁)) :
    Function.update (haltList M s).stk M.k₁ t = (haltList M t).stk := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp [haltList]
  · simp [haltList, h]

lemma initList_Wh (s : List (M.Γ M.k₀)) :
    initList (Wh M eo ei) s = liftCfgM (initList M s) := by
  simp only [initList, liftCfgM]
  congr 1
  funext k
  rcases k with k | k
  · by_cases h : k = M.k₀
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (heq : (Sum.inl k : KK M) = Sum.inl M.k₀)) h
      · rfl
  · rfl

lemma fin_haltList (s : List (M.Γ M.k₁)) :
    fin (eo := eo) (ei := ei) (haltList M s).stk = haltList (Wh M eo ei) s := by
  simp only [fin, haltList]
  congr 1
  funext k
  rcases k with k | k
  · by_cases h : k = M.k₁
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (heq : (Sum.inl k : KK M) = Sum.inl M.k₁)) h
      · rfl
  · rfl

lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (Wh M eo ei).step (liftCfgM (initList M s))
      (some (post (haltList M out).stk)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  exact ⟨n, hle, iterate_liftM n (initList M s) (haltList M out) hn⟩

lemma round_true {s : List (M.Γ M.k₀)} {r : List Bool} {T : ℕ}
    (h : TM2OutputsInTime M s (some (List.map eo.symm (true :: true :: false :: r))) T) :
    RIn (Wh M eo ei).step (liftCfgM (initList M s))
      (some (haltList (Wh M eo ei) (List.map eo.symm r))) (T + 1) := by
  have a1 := run_M (eo := eo) (ei := ei) h
  have hs : (haltList M (List.map eo.symm (true :: true :: false :: r))).stk M.k₁ =
      eo.symm true :: eo.symm true :: eo.symm false :: List.map eo.symm r := by
    rw [haltList_stk_self]
    rfl
  have a2 := RIn.single (step_post_true (eo := eo) (ei := ei) _ _ _ _ _ hs (by simp))
  rw [haltList_stk_upd, fin_haltList] at a2
  exact a1.trans a2

lemma round_false {s : List (M.Γ M.k₀)} {r : List Bool} {T : ℕ}
    (h : TM2OutputsInTime M s (some (List.map eo.symm (true :: false :: false :: r))) T) :
    RIn (Wh M eo ei).step (liftCfgM (initList M s))
      (some (liftCfgM (initList M (List.map ei.symm r))))
      (T + 1 + ((r.length + 1) + (r.length + 1))) := by
  have a1 := run_M (eo := eo) (ei := ei) h
  have hs : (haltList M (List.map eo.symm (true :: false :: false :: r))).stk M.k₁ =
      eo.symm true :: eo.symm false :: eo.symm false :: List.map eo.symm r := by
    rw [haltList_stk_self]
    rfl
  have a2 := RIn.single (step_post_false (eo := eo) (ei := ei) _ _ _ _ _ hs (by simp))
  rw [haltList_stk_upd] at a2
  have a3 := mv1_run (eo := eo) (ei := ei) (List.map eo.symm r) (some false)
    (haltList M (List.map eo.symm r)).stk [] (haltList_stk_self M _)
  rw [haltList_stk_update] at a3
  have a4 := mv2_run (eo := eo) (ei := ei) ((List.map eo (List.map eo.symm r)).reverse ++ [])
    none (fun _ => [])
  have hcfg : (List.map ei.symm ((List.map eo (List.map eo.symm r)).reverse ++ [])).reverse ++ [] =
      List.map ei.symm r := by
    simp [List.map_reverse]
  have hinit : (⟨some M.main, M.initialState,
      Function.update (fun _ => []) M.k₀ (List.map ei.symm r)⟩ : TM2.Cfg M.Γ M.Λ M.σ) =
      initList M (List.map ei.symm r) := by
    have : initList M (List.map ei.symm r) =
        ⟨some M.main, M.initialState, (initList M (List.map ei.symm r)).stk⟩ := rfl
    rw [this, initList_stk]
  rw [hcfg, hinit] at a4
  have hlen1 : (List.map eo.symm r).length = r.length := by simp
  have hlen2 : ((List.map eo (List.map eo.symm r)).reverse ++ []).length = r.length := by simp
  rw [hlen1] at a3
  rw [hlen2] at a4
  exact (a1.trans a2).trans (a3.trans a4)

lemma loop_run {α : Type} [BitstringEncoding α] (F : α → Bool × α)
    (Mc : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := α)).encode
      (BitstringEncoding.toEncoding (α := Bool × α)).encode F) (L : ℕ) (n : ℕ) :
    ∀ a : α,
      (∀ i ≤ n, (BitstringEncoding.bitEncode ((fun a => (F a).2)^[i] a)).length ≤ L) →
      (∀ i < n, (F ((fun a => (F a).2)^[i] a)).1 = false) →
      (F ((fun a => (F a).2)^[n] a)).1 = true →
      RIn (Wh Mc.tm Mc.outputAlphabet Mc.inputAlphabet).step
        (liftCfgM (initList Mc.tm
          (List.map Mc.inputAlphabet.symm (BitstringEncoding.bitEncode a))))
        (some (haltList (Wh Mc.tm Mc.outputAlphabet Mc.inputAlphabet)
          (List.map Mc.outputAlphabet.symm
            (BitstringEncoding.bitEncode (F ((fun a => (F a).2)^[n] a)).2))))
        ((n + 1) * (Mc.time.eval L + 2 * L + 3)) := by
  induction n with
  | zero =>
    intro a hL _ htrue
    have h0 : (F a).1 = true := htrue
    have hlen : (BitstringEncoding.bitEncode a).length ≤ L := hL 0 le_rfl
    have hM : TM2OutputsInTime Mc.tm
        (List.map Mc.inputAlphabet.symm (BitstringEncoding.bitEncode a))
        (some (List.map Mc.outputAlphabet.symm
          (true :: true :: false :: BitstringEncoding.bitEncode (F a).2)))
        (Mc.time.eval (BitstringEncoding.bitEncode a).length) := by
      have := Mc.outputsFun a
      rw [enc_pair, h0] at this
      exact this
    have hr := round_true (ei := Mc.inputAlphabet) hM
    have ht := eval_mono Mc.time hlen
    exact hr.mono (by omega)
  | succ n ih =>
    intro a hL hfalse htrue
    have h0 : (F a).1 = false := hfalse 0 (by omega)
    have hlen : (BitstringEncoding.bitEncode a).length ≤ L := hL 0 (by omega)
    have hlen' : (BitstringEncoding.bitEncode (F a).2).length ≤ L := hL 1 (by omega)
    have hM : TM2OutputsInTime Mc.tm
        (List.map Mc.inputAlphabet.symm (BitstringEncoding.bitEncode a))
        (some (List.map Mc.outputAlphabet.symm
          (true :: false :: false :: BitstringEncoding.bitEncode (F a).2)))
        (Mc.time.eval (BitstringEncoding.bitEncode a).length) := by
      have := Mc.outputsFun a
      rw [enc_pair, h0] at this
      exact this
    have hr := round_false (ei := Mc.inputAlphabet) hM
    have hi := ih (F a).2 (fun i hi => hL (i + 1) (by omega))
      (fun i hi => hfalse (i + 1) (by omega)) htrue
    have ht := eval_mono Mc.time hlen
    have hmul : (n + 1 + 1) * (Mc.time.eval L + 2 * L + 3) =
        (n + 1) * (Mc.time.eval L + 2 * L + 3) + (Mc.time.eval L + 2 * L + 3) := by ring
    refine (hr.trans hi).mono ?_
    rw [hmul]
    generalize (n + 1) * (Mc.time.eval L + 2 * L + 3) = Y
    omega

end Erdos78While

open Erdos78While

theorem Erdos78While.while_polyTime {α : Type} [BitstringEncoding α] (F : α → Bool × α)
    (hF : IsPolyTime F) (pT pB : Polynomial ℕ) (G : α → α)
    (hG : ∀ x : α, ∃ n : ℕ, n ≤ pT.eval (BitstringEncoding.bitEncode x).length ∧
      (∀ i ≤ n, (BitstringEncoding.bitEncode ((fun a => (F a).2)^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) ∧
      (∀ i < n, (F ((fun a => (F a).2)^[i] x)).1 = false) ∧
      (F ((fun a => (F a).2)^[n] x)).1 = true ∧
      G x = (F ((fun a => (F a).2)^[n] x)).2) :
    IsPolyTime G := by
  obtain ⟨Mc⟩ := hF
  refine ⟨{ tm := Wh Mc.tm Mc.outputAlphabet Mc.inputAlphabet
            inputAlphabet := Mc.inputAlphabet
            outputAlphabet := Mc.outputAlphabet
            time := (pT + 1) * (Mc.time.comp pB + Polynomial.C 2 * pB + Polynomial.C 3)
            outputsFun := fun x => ?_ }⟩
  exact Classical.choice (by
    obtain ⟨n, hn, hB, hfl, htr, hGx⟩ := hG x
    have hrun := loop_run F Mc (pB.eval (BitstringEncoding.bitEncode x).length) n x hB hfl htr
    rw [← initList_Wh, ← hGx] at hrun
    have hb : (n + 1) * (Mc.time.eval (pB.eval (BitstringEncoding.bitEncode x).length) +
        2 * pB.eval (BitstringEncoding.bitEncode x).length + 3) ≤
        ((pT + 1) * (Mc.time.comp pB + Polynomial.C 2 * pB + Polynomial.C 3)).eval
          (BitstringEncoding.bitEncode x).length := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_one, Polynomial.eval_comp]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨m, hle, he⟩ := hrun.mono hb
    exact ⟨⟨⟨m, he⟩, hle⟩⟩)
end

section
open ComplexityTheory
open Turing Computability

namespace Erdos78Prim1

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

def mach (L : Type) [Fintype L] (main : L)
    (prog : L → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)) : FinTM2 :=
  { K := Bool
    k₀ := false
    k₁ := false
    Γ := fun _ => Bool
    Λ := L
    main := main
    σ := Option Bool
    initialState := none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog }

def mk (i a : List Bool) : ∀ k : Bool, List ((fun _ : Bool => Bool) k)
  | false => i
  | true => a

lemma upd_main (i a : List Bool) (i' : List Bool) :
    Function.update (mk i a) false i' = mk i' a := by
  funext k
  cases k <;> simp [Function.update, mk]

lemma upd_aux (i a : List Bool) (a' : List Bool) :
    Function.update (mk i a) true a' = mk i a' := by
  funext k
  cases k <;> simp [Function.update, mk]

def cfg {L : Type} (l : Option L) (o : Option Bool) (i a : List Bool) :
    TM2.Cfg (fun _ : Bool => Bool) L (Option Bool) :=
  ⟨l, o, mk i a⟩

def stp {L : Type} (prog : L → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)) :
    TM2.Cfg (fun _ : Bool => Bool) L (Option Bool) →
      Option (TM2.Cfg (fun _ : Bool => Bool) L (Option Bool)) :=
  TM2.step prog

section generic

variable {L : Type} [Fintype L] (main : L)
  (prog : L → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool))

lemma initList_mach (l : List Bool) :
    initList (mach L main prog) l = cfg (some main) none l [] := by
  simp only [initList, cfg]
  congr 1
  funext k
  cases k <;> rfl

lemma haltList_mach (l : List Bool) :
    haltList (mach L main prog) l = cfg none none l [] := by
  simp only [haltList, cfg]
  congr 1
  funext k
  cases k <;> rfl

lemma polyTime_of_run {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β)
    (p : Polynomial ℕ)
    (h : ∀ x : α, RIn (stp prog)
      (cfg (some main) none (BitstringEncoding.bitEncode x) [])
      (some (cfg none none (BitstringEncoding.bitEncode (f x)) []))
      (p.eval (BitstringEncoding.bitEncode x).length)) :
    IsPolyTime f := by
  refine ⟨{ tm := mach L main prog
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := p
            outputsFun := fun x => ?_ }⟩
  have key : ∀ l l' : List Bool, l = BitstringEncoding.bitEncode x →
      l' = BitstringEncoding.bitEncode (f x) →
      TM2OutputsInTime (mach L main prog) l (some l')
        (p.eval (BitstringEncoding.bitEncode x).length) := by
    rintro l l' rfl rfl
    exact Classical.choice (by
      have h' : RIn (mach L main prog).step
          (initList (mach L main prog) (BitstringEncoding.bitEncode x))
          (some (haltList (mach L main prog) (BitstringEncoding.bitEncode (f x))))
          (p.eval (BitstringEncoding.bitEncode x).length) := by
        rw [initList_mach, haltList_mach]
        exact h x
      obtain ⟨n, hle, he⟩ := h'
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ _ (List.map_id _) (List.map_id _)

end generic

lemma eval_X_add_one (n : ℕ) : (Polynomial.X + 1 : Polynomial ℕ).eval n = n + 1 := by
  simp

def progSnd : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)
  | _ =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop false (fun _ o => o) <| .goto fun _ => ())
        (.load (fun _ => none) <| .halt)

lemma step_snd_true (o : Option Bool) (c : Bool) (rest a : List Bool) :
    (stp progSnd) (cfg (some ()) o (true :: c :: rest) a) =
      some (cfg (some ()) (some c) rest a) := by
  show some (TM2.stepAux (progSnd ()) o (mk (true :: c :: rest) a)) = _
  simp [progSnd, TM2.stepAux, mk, upd_main, cfg]

lemma step_snd_false (o : Option Bool) (rest a : List Bool) :
    (stp progSnd) (cfg (some ()) o (false :: rest) a) =
      some (cfg none none rest a) := by
  show some (TM2.stepAux (progSnd ()) o (mk (false :: rest) a)) = _
  simp [progSnd, TM2.stepAux, mk, upd_main, cfg]

lemma snd_run (s rest a : List Bool) (o : Option Bool) :
    RIn (stp progSnd) (cfg (some ()) o (BitstringEncoding.delimit s ++ rest) a)
      (some (cfg none none rest a)) (s.length + 1) := by
  induction s generalizing o with
  | nil =>
    have := RIn.single (step_snd_false o rest a)
    simpa [BitstringEncoding.delimit] using this
  | cons c s ih =>
    have h1 := RIn.single (step_snd_true o c (BitstringEncoding.delimit s ++ rest) a)
    have h2 := ih (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, Nat.add_comm] using this

theorem snd_polyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine polyTime_of_run () progSnd _ (Polynomial.X + 1) fun x => ?_
  have henc : BitstringEncoding.bitEncode x =
      BitstringEncoding.delimit (BitstringEncoding.bitEncode x.1) ++
        BitstringEncoding.bitEncode x.2 := rfl
  rw [henc, eval_X_add_one]
  refine (snd_run _ _ [] none).mono ?_
  simp only [List.length_append, BitstringEncoding.length_delimit]
  omega

def progSel : Option (Bool × Bool) → TM2.Stmt (fun _ : Bool => Bool) (Option (Bool × Bool))
    (Option Bool)
  | none =>
    .pop false (fun _ o => o) <|
      .pop false (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop false (fun v _ => v) <| .goto fun _ => some (false, true))
          (.pop false (fun v _ => v) <| .goto fun _ => some (false, false))
  | some (false, false) =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop false (fun _ o => o) <| .goto fun _ => some (false, false))
        (.load (fun _ => none) <| .halt)
  | some (false, true) =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop false (fun _ o => o) <|
          .push true (fun v => v.getD false) <| .goto fun _ => some (false, true))
        (.goto fun _ => some (true, false))
  | some (true, false) =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.goto fun _ => some (true, false))
        (.goto fun _ => some (true, true))
  | some (true, true) =>
    .pop true (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push false (fun v => v.getD false) <| .goto fun _ => some (true, true))
        (.load (fun _ => none) <| .halt)

lemma step_sel_hdr_true (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some none) o (true :: true :: false :: rest) a) =
      some (cfg (some (some (false, true))) (some true) rest a) := by
  show some (TM2.stepAux (progSel none) o (mk (true :: true :: false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_hdr_false (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some none) o (true :: false :: false :: rest) a) =
      some (cfg (some (some (false, false))) (some false) rest a) := by
  show some (TM2.stepAux (progSel none) o (mk (true :: false :: false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_skip_true (o : Option Bool) (c : Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, false))) o (true :: c :: rest) a) =
      some (cfg (some (some (false, false))) (some c) rest a) := by
  show some (TM2.stepAux (progSel (some (false, false))) o (mk (true :: c :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_skip_false (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, false))) o (false :: rest) a) =
      some (cfg none none rest a) := by
  show some (TM2.stepAux (progSel (some (false, false))) o (mk (false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_parse_true (o : Option Bool) (c : Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, true))) o (true :: c :: rest) a) =
      some (cfg (some (some (false, true))) (some c) rest (c :: a)) := by
  show some (TM2.stepAux (progSel (some (false, true))) o (mk (true :: c :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma step_sel_parse_false (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, true))) o (false :: rest) a) =
      some (cfg (some (some (true, false))) (some false) rest a) := by
  show some (TM2.stepAux (progSel (some (false, true))) o (mk (false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma step_sel_erase_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (stp progSel) (cfg (some (some (true, false))) o (c :: i) a) =
      some (cfg (some (some (true, false))) (some c) i a) := by
  show some (TM2.stepAux (progSel (some (true, false))) o (mk (c :: i) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_erase_nil (o : Option Bool) (a : List Bool) :
    (stp progSel) (cfg (some (some (true, false))) o [] a) =
      some (cfg (some (some (true, true))) none [] a) := by
  show some (TM2.stepAux (progSel (some (true, false))) o (mk [] a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_pour_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (stp progSel) (cfg (some (some (true, true))) o i (c :: a)) =
      some (cfg (some (some (true, true))) (some c) (c :: i) a) := by
  show some (TM2.stepAux (progSel (some (true, true))) o (mk i (c :: a))) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma step_sel_pour_nil (o : Option Bool) (i : List Bool) :
    (stp progSel) (cfg (some (some (true, true))) o i []) =
      some (cfg none none i []) := by
  show some (TM2.stepAux (progSel (some (true, true))) o (mk i [])) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma sel_skip_run (s rest a : List Bool) (o : Option Bool) :
    RIn (stp progSel)
      (cfg (some (some (false, false))) o (BitstringEncoding.delimit s ++ rest) a)
      (some (cfg none none rest a)) (s.length + 1) := by
  induction s generalizing o with
  | nil =>
    have := RIn.single (step_sel_skip_false o rest a)
    simpa [BitstringEncoding.delimit] using this
  | cons c s ih =>
    have h1 := RIn.single (step_sel_skip_true o c (BitstringEncoding.delimit s ++ rest) a)
    have h2 := ih (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, Nat.add_comm] using this

lemma sel_parse_run (s rest a : List Bool) (o : Option Bool) :
    RIn (stp progSel)
      (cfg (some (some (false, true))) o (BitstringEncoding.delimit s ++ rest) a)
      (some (cfg (some (some (true, false))) (some false) rest (s.reverse ++ a)))
      (s.length + 1) := by
  induction s generalizing a o with
  | nil =>
    have := RIn.single (step_sel_parse_false o rest a)
    simpa [BitstringEncoding.delimit] using this
  | cons c s ih =>
    have h1 := RIn.single (step_sel_parse_true o c (BitstringEncoding.delimit s ++ rest) a)
    have h2 := ih (c :: a) (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc, Nat.add_comm]
      using this

lemma sel_erase_run (i a : List Bool) (o : Option Bool) :
    RIn (stp progSel) (cfg (some (some (true, false))) o i a)
      (some (cfg (some (some (true, true))) none [] a)) (i.length + 1) := by
  induction i generalizing o with
  | nil => exact RIn.single (step_sel_erase_nil o a)
  | cons c i ih =>
    have := RIn.trans (RIn.single (step_sel_erase_cons o c i a)) (ih (some c))
    simpa [Nat.add_comm] using this

lemma sel_pour_run (i a : List Bool) (o : Option Bool) :
    RIn (stp progSel) (cfg (some (some (true, true))) o i a)
      (some (cfg none none (a.reverse ++ i) [])) (a.length + 1) := by
  induction a generalizing o i with
  | nil => exact RIn.single (step_sel_pour_nil o i)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_sel_pour_cons o c i a)) (ih (c :: i) (some c))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma sel_run_true (s t : List Bool) :
    RIn (stp progSel)
      (cfg (some none) none (true :: true :: false :: (BitstringEncoding.delimit s ++ t)) [])
      (some (cfg none none s [])) (2 * s.length + t.length + 4) := by
  have h1 := RIn.single (step_sel_hdr_true none (BitstringEncoding.delimit s ++ t) [])
  have h2 := sel_parse_run s t [] (some true)
  have h3 := sel_erase_run t (s.reverse ++ []) (some false)
  have h4 := sel_pour_run [] (s.reverse ++ []) none
  have h := ((h1.trans h2).trans h3).trans h4
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h
  exact h.mono (by omega)

lemma sel_run_false (s t : List Bool) :
    RIn (stp progSel)
      (cfg (some none) none (true :: false :: false :: (BitstringEncoding.delimit s ++ t)) [])
      (some (cfg none none t [])) (s.length + 2) := by
  have h1 := RIn.single (step_sel_hdr_false none (BitstringEncoding.delimit s ++ t) [])
  have h2 := sel_skip_run s t [] (some false)
  exact (h1.trans h2).mono (by omega)

theorem sel_polyTime {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × β × β => if p.1 then p.2.1 else p.2.2) := by
  refine polyTime_of_run none progSel _ (Polynomial.X + 1) fun x => ?_
  obtain ⟨flag, y, z⟩ := x
  have henc : BitstringEncoding.bitEncode (flag, y, z) =
      true :: flag :: false :: (BitstringEncoding.delimit (BitstringEncoding.bitEncode y) ++
        BitstringEncoding.bitEncode z) := rfl
  rw [henc, eval_X_add_one]
  cases flag
  · refine (sel_run_false _ _).mono ?_
    simp only [List.length_cons, List.length_append, BitstringEncoding.length_delimit]
    omega
  · refine (sel_run_true _ _).mono ?_
    simp only [List.length_cons, List.length_append, BitstringEncoding.length_delimit]
    omega

def pushAll {L : Type} : List Bool → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool) →
    TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)
  | [], q => q
  | b :: l, q => .push false (fun _ => b) (pushAll l q)

lemma stepAux_pushAll {L : Type} (w : List Bool)
    (q : TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)) (v : Option Bool) (i a : List Bool) :
    TM2.stepAux (pushAll w q) v (mk i a) = TM2.stepAux q v (mk (w.reverse ++ i) a) := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    have h : TM2.stepAux (pushAll (b :: w) q) v (mk i a) =
        TM2.stepAux (pushAll w q) v (mk (b :: i) a) := by
      simp [pushAll, TM2.stepAux, mk, upd_main]
    rw [h, ih]
    simp [List.reverse_cons, List.append_assoc]

def progConst (w : List Bool) : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)
  | _ =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.goto fun _ => ())
        (pushAll w (.load (fun _ => none) <| .halt))

lemma step_const_cons (w : List Bool) (o : Option Bool) (c : Bool) (i a : List Bool) :
    (stp (progConst w)) (cfg (some ()) o (c :: i) a) =
      some (cfg (some ()) (some c) i a) := by
  show some (TM2.stepAux (progConst w ()) o (mk (c :: i) a)) = _
  simp [progConst, TM2.stepAux, mk, upd_main, cfg]

lemma step_const_nil (w : List Bool) (o : Option Bool) (a : List Bool) :
    (stp (progConst w)) (cfg (some ()) o [] a) =
      some (cfg none none w.reverse a) := by
  show some (TM2.stepAux (progConst w ()) o (mk [] a)) = _
  have h : TM2.stepAux (progConst w ()) o (mk [] a) =
      TM2.stepAux (pushAll w (.load (fun _ => none) <| .halt)) none (mk [] a) := by
    simp [progConst, TM2.stepAux, mk, upd_main]
  rw [h, stepAux_pushAll]
  simp [TM2.stepAux, cfg]

lemma const_run (w i a : List Bool) (o : Option Bool) :
    RIn (stp (progConst w)) (cfg (some ()) o i a)
      (some (cfg none none w.reverse a)) (i.length + 1) := by
  induction i generalizing o with
  | nil => exact RIn.single (step_const_nil w o a)
  | cons c i ih =>
    have := RIn.trans (RIn.single (step_const_cons w o c i a)) (ih (some c))
    simpa [Nat.add_comm] using this

theorem const_polyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  refine polyTime_of_run () (progConst (BitstringEncoding.bitEncode c).reverse) _
    (Polynomial.X + 1) fun x => ?_
  rw [eval_X_add_one]
  have h := const_run (BitstringEncoding.bitEncode c).reverse (BitstringEncoding.bitEncode x)
    [] none
  rw [List.reverse_reverse] at h
  exact h

end Erdos78Prim1
end

section
open ComplexityTheory
open Turing Computability

namespace Erdos78Prim2

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma encodePosNum_eq_bits (p : PosNum) : encodePosNum p = Nat.bits (p : ℕ) := by
  induction p with
  | one => simp [encodePosNum]
  | bit1 p ih =>
    rw [encodePosNum, ih, PosNum.cast_bit1, ← two_mul, Nat.bit1_bits]
  | bit0 p ih =>
    rw [encodePosNum, ih, PosNum.cast_bit0, ← two_mul,
      Nat.bit0_bits _ (PosNum.to_nat_pos p).ne']

lemma encodeNum_eq_bits (q : Num) : encodeNum q = Nat.bits (q : ℕ) := by
  cases q with
  | zero => simp [encodeNum]
  | pos p => simpa [encodeNum] using encodePosNum_eq_bits p

lemma encodeNat_eq_bits (n : ℕ) : encodeNat n = Nat.bits n := by
  rw [encodeNat, encodeNum_eq_bits, Num.to_of_nat]

lemma bits_eq_nil_iff (n : ℕ) : Nat.bits n = [] ↔ n = 0 := by
  constructor
  · intro h
    have h1 := Nat.size_eq_bits_len n
    rw [h] at h1
    exact Nat.size_eq_zero.mp h1.symm
  · rintro rfl
    simp

abbrev St : Type := TM2.Stmt (fun _ : Bool => Bool) (Option Bool) (Option Bool)

def emit (k : Bool) : List Bool → St → St
  | [], q => q
  | b :: l, q => .push k (fun _ => b) (emit k l q)

def onHead (body : Option Bool → St) : St :=
  .branch (fun v => v == none) (body none)
    (.branch (fun v => v == some true) (body (some true)) (body (some false)))

def prog (hd : Option Bool → List Bool) (keep : Bool) : Option Bool → St
  | none =>
    .pop false (fun _ o => o) <| onHead fun v =>
      cond keep (emit false (hd v).reverse (.load (fun _ => none) .halt))
        (emit true (hd v) (.goto fun _ => some false))
  | some false =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v.isSome) (.goto fun _ => some false)
        (.load (fun _ => none) <| .goto fun _ => some true)
  | some true =>
    .pop true (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push false (fun v => v.getD false) <| .goto fun _ => some true)
        (.load (fun _ => none) <| .halt)

def N (hd : Option Bool → List Bool) (keep : Bool) : FinTM2 :=
  { K := Bool
    k₀ := false
    k₁ := false
    Γ := fun _ => Bool
    Λ := Option Bool
    main := none
    σ := Option Bool
    initialState := none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog hd keep }

def mk (i a : List Bool) : ∀ k : Bool, List ((fun _ : Bool => Bool) k)
  | false => i
  | true => a

lemma upd_main (i a : List Bool) (i' : List Bool) :
    Function.update (mk i a) false i' = mk i' a := by
  funext k
  cases k <;> simp [Function.update, mk]

lemma upd_aux (i a : List Bool) (a' : List Bool) :
    Function.update (mk i a) true a' = mk i a' := by
  funext k
  cases k <;> simp [Function.update, mk]

def cfg {hd : Option Bool → List Bool} {keep : Bool} (l : Option (Option Bool))
    (o : Option Bool) (i a : List Bool) : (N hd keep).Cfg :=
  ⟨l, o, mk i a⟩

lemma stepAux_emit_main (l : List Bool) (q : St) (v : Option Bool) (i a : List Bool) :
    TM2.stepAux (emit false l q) v (mk i a) = TM2.stepAux q v (mk (l.reverse ++ i) a) := by
  induction l generalizing i with
  | nil => rfl
  | cons b l ih =>
    simp only [emit, TM2.stepAux]
    rw [upd_main, ih]
    simp [mk]

lemma stepAux_emit_aux (l : List Bool) (q : St) (v : Option Bool) (i a : List Bool) :
    TM2.stepAux (emit true l q) v (mk i a) = TM2.stepAux q v (mk i (l.reverse ++ a)) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [emit, TM2.stepAux]
    rw [upd_aux, ih]
    simp [mk]

lemma stepAux_onHead (body : Option Bool → St) (v : Option Bool)
    (S : ∀ k : Bool, List ((fun _ : Bool => Bool) k)) :
    TM2.stepAux (onHead body) v S = TM2.stepAux (body v) v S := by
  rcases v with _ | _ | _ <;> simp [onHead, TM2.stepAux]

variable (hd : Option Bool → List Bool) (keep : Bool)

lemma step_start_keep (o : Option Bool) (l a : List Bool) :
    (N hd true).step (cfg (some none) o l a) =
      some (cfg none none (hd l.head? ++ l.tail) a) := by
  show some (TM2.stepAux (prog hd true none) o (mk l a)) = _
  simp only [prog, TM2.stepAux, stepAux_onHead, cond_true]
  rw [upd_main, stepAux_emit_main]
  simp [TM2.stepAux, cfg, mk]
  rfl

lemma step_start_drop (o : Option Bool) (l a : List Bool) :
    (N hd false).step (cfg (some none) o l a) =
      some (cfg (some (some false)) l.head? l.tail ((hd l.head?).reverse ++ a)) := by
  show some (TM2.stepAux (prog hd false none) o (mk l a)) = _
  simp only [prog, TM2.stepAux, stepAux_onHead, cond_false]
  rw [upd_main, stepAux_emit_aux]
  simp [TM2.stepAux, cfg, mk]
  rfl

lemma step_erase_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (N hd keep).step (cfg (some (some false)) o (c :: i) a) =
      some (cfg (some (some false)) (some c) i a) := by
  show some (TM2.stepAux (prog hd keep (some false)) o (mk (c :: i) a)) = _
  simp [prog, TM2.stepAux, mk, upd_main, cfg]
  rfl

lemma step_erase_nil (o : Option Bool) (a : List Bool) :
    (N hd keep).step (cfg (some (some false)) o [] a) =
      some (cfg (some (some true)) none [] a) := by
  show some (TM2.stepAux (prog hd keep (some false)) o (mk [] a)) = _
  simp [prog, TM2.stepAux, mk, upd_main, cfg]
  rfl

lemma step_pour_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (N hd keep).step (cfg (some (some true)) o i (c :: a)) =
      some (cfg (some (some true)) (some c) (c :: i) a) := by
  show some (TM2.stepAux (prog hd keep (some true)) o (mk i (c :: a))) = _
  simp [prog, TM2.stepAux, mk, upd_main, upd_aux, cfg]
  rfl

lemma step_pour_nil (o : Option Bool) (i : List Bool) :
    (N hd keep).step (cfg (some (some true)) o i []) = some (cfg none none i []) := by
  show some (TM2.stepAux (prog hd keep (some true)) o (mk i [])) = _
  simp [prog, TM2.stepAux, mk, upd_main, upd_aux, cfg]
  rfl

lemma erase_run (i a : List Bool) (o : Option Bool) :
    RIn (N hd keep).step (cfg (some (some false)) o i a)
      (some (cfg (some (some true)) none [] a)) (i.length + 1) := by
  induction i generalizing o with
  | nil => exact RIn.single (step_erase_nil hd keep o a)
  | cons c i ih =>
    have := RIn.trans (RIn.single (step_erase_cons hd keep o c i a)) (ih (some c))
    simpa [Nat.add_comm] using this

lemma pour_run (i a : List Bool) (o : Option Bool) :
    RIn (N hd keep).step (cfg (some (some true)) o i a)
      (some (cfg none none (a.reverse ++ i) [])) (a.length + 1) := by
  induction a generalizing o i with
  | nil => exact RIn.single (step_pour_nil hd keep o i)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_pour_cons hd keep o c i a)) (ih (c :: i) (some c))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma initList_N (l : List Bool) :
    initList (N hd keep) l = cfg (some none) none l [] := by
  simp only [initList, cfg]
  congr 1
  funext k
  cases k <;> rfl

lemma haltList_N (l : List Bool) : haltList (N hd keep) l = cfg none none l [] := by
  simp only [haltList, cfg]
  congr 1
  funext k
  cases k <;> rfl

def phi (hd : Option Bool → List Bool) (keep : Bool) (l : List Bool) : List Bool :=
  hd l.head? ++ cond keep l.tail []

lemma full_run (l : List Bool) :
    RIn (N hd keep).step (initList (N hd keep) l)
      (some (haltList (N hd keep) (phi hd keep l)))
      (l.length + (hd l.head?).length + 3) := by
  rw [initList_N, haltList_N]
  cases keep with
  | true =>
    exact (RIn.single (step_start_keep hd none l [])).mono (by omega)
  | false =>
    have h1 := RIn.single (step_start_drop hd none l [])
    have h2 := erase_run hd false l.tail ((hd l.head?).reverse ++ []) l.head?
    have h3 := pour_run hd false [] ((hd l.head?).reverse ++ []) none
    have h := (h1.trans h2).trans h3
    simp only [List.append_nil, List.reverse_reverse] at h
    have h' : RIn (N hd false).step (cfg (some none) none l [])
        (some (cfg none none (phi hd false l) []))
        (1 + (l.tail.length + 1) + ((hd l.head?).reverse.length + 1)) := by
      simpa [phi] using h
    refine h'.mono ?_
    simp only [List.length_reverse, List.length_tail]
    omega

def hdBound (hd : Option Bool → List Bool) : ℕ :=
  (hd none).length + (hd (some true)).length + (hd (some false)).length

lemma hd_le (o : Option Bool) : (hd o).length ≤ hdBound hd := by
  rcases o with _ | _ | _ <;> simp only [hdBound] <;> omega

theorem polyTime_of_phi {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β)
    (hd : Option Bool → List Bool) (keep : Bool)
    (h : ∀ a, (BitstringEncoding.toEncoding (α := β)).encode (f a) =
      phi hd keep ((BitstringEncoding.toEncoding (α := α)).encode a)) :
    IsPolyTime f := by
  refine ⟨{ tm := N hd keep
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + Polynomial.C (hdBound hd + 3)
            outputsFun := fun x => ?_ }⟩
  have hin : List.map ((Equiv.refl Bool : (N hd keep).Γ (N hd keep).k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α)).encode x) =
      (BitstringEncoding.toEncoding (α := α)).encode x := List.map_id _
  have hout : List.map ((Equiv.refl Bool : (N hd keep).Γ (N hd keep).k₁ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := β)).encode (f x)) =
      phi hd keep ((BitstringEncoding.toEncoding (α := α)).encode x) := by
    rw [h]; exact List.map_id _
  have hb : ((BitstringEncoding.toEncoding (α := α)).encode x).length +
      (hd ((BitstringEncoding.toEncoding (α := α)).encode x).head?).length + 3 ≤
      (Polynomial.X + Polynomial.C (hdBound hd + 3) : Polynomial ℕ).eval
        ((BitstringEncoding.toEncoding (α := α)).encode x).length := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have := hd_le hd ((BitstringEncoding.toEncoding (α := α)).encode x).head?
    omega
  have key : ∀ l l' : List Bool, l = (BitstringEncoding.toEncoding (α := α)).encode x →
      l' = phi hd keep ((BitstringEncoding.toEncoding (α := α)).encode x) →
      TM2OutputsInTime (N hd keep) l (some l')
        ((Polynomial.X + Polynomial.C (hdBound hd + 3) : Polynomial ℕ).eval
          ((BitstringEncoding.toEncoding (α := α)).encode x).length) := by
    rintro l l' rfl rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := (full_run hd keep _).mono hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ _ hin hout

theorem double_polyTime : IsPolyTime (fun n : ℕ => 2 * n) := by
  refine polyTime_of_phi _ (fun o => o.elim [] (fun b => [false, b])) true (fun n => ?_)
  show encodeNat (2 * n) = phi _ true (encodeNat n)
  rw [encodeNat_eq_bits, encodeNat_eq_bits]
  by_cases hn : n = 0
  · subst hn
    simp [phi]
  · rw [Nat.bit0_bits n hn]
    cases h : Nat.bits n with
    | nil => exact absurd ((bits_eq_nil_iff n).mp h) hn
    | cons b t => simp [phi]

theorem doubleSucc_polyTime : IsPolyTime (fun n : ℕ => 2 * n + 1) := by
  refine polyTime_of_phi _ (fun o => o.elim [true] (fun b => [true, b])) true (fun n => ?_)
  show encodeNat (2 * n + 1) = phi _ true (encodeNat n)
  rw [encodeNat_eq_bits, encodeNat_eq_bits, Nat.bit1_bits]
  cases Nat.bits n <;> simp [phi]

theorem half_polyTime : IsPolyTime (fun n : ℕ => n / 2) := by
  refine polyTime_of_phi _ (fun _ => []) true (fun n => ?_)
  show encodeNat (n / 2) = phi _ true (encodeNat n)
  rw [encodeNat_eq_bits, encodeNat_eq_bits, ← Nat.div2_val, Nat.div2_bits_eq_tail]
  simp [phi]

theorem odd_polyTime : IsPolyTime (fun n : ℕ => decide (n % 2 = 1)) := by
  refine polyTime_of_phi _ (fun o => [o.getD false]) false (fun n => ?_)
  show [decide (n % 2 = 1)] = phi _ false (encodeNat n)
  rw [encodeNat_eq_bits]
  have h1 : decide (n % 2 = 1) = n.bodd := by
    rw [Nat.mod_two_of_bodd]
    cases n.bodd <;> simp
  have h2 : (Nat.bits n).head?.getD false = n.bodd := by
    rw [Nat.bodd_eq_bits_head]
    cases Nat.bits n <;> rfl
  simp [phi, h1, h2]

theorem isZero_polyTime : IsPolyTime (fun n : ℕ => decide (n = 0)) := by
  refine polyTime_of_phi _ (fun o => [o.isNone]) false (fun n => ?_)
  show [decide (n = 0)] = phi _ false (encodeNat n)
  rw [encodeNat_eq_bits]
  by_cases hn : n = 0
  · subst hn
    simp [phi]
  · cases h : Nat.bits n with
    | nil => exact absurd ((bits_eq_nil_iff n).mp h) hn
    | cons b t => simp [phi, hn]

end Erdos78Prim2
end

section
open ComplexityTheory

namespace PT

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

theorem id' : IsPolyTime (fun a : α => a) := isPolyTime_id

theorem comp {g : β → γ} {f : α → β} (hg : IsPolyTime g) (hf : IsPolyTime f) :
    IsPolyTime (fun a => g (f a)) :=
  Erdos78Pair.comp_polyTime f g hf hg

theorem pair {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => (f a, g a)) :=
  Erdos78Pair.pair_polyTime f g hf hg

theorem fst : IsPolyTime (Prod.fst : α × β → α) :=
  Erdos78Pair.comp_fst (fun a : α => a) isPolyTime_id

theorem snd : IsPolyTime (Prod.snd : α × β → β) := Erdos78Prim1.snd_polyTime

theorem const (c : β) : IsPolyTime (fun _ : α => c) := Erdos78Prim1.const_polyTime c

theorem ite {c : α → Bool} {f g : α → β} (hc : IsPolyTime c) (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun a => if c a then f a else g a) :=
  comp (g := fun p : Bool × β × β => if p.1 then p.2.1 else p.2.2) Erdos78Prim1.sel_polyTime
    (pair hc (pair hf hg))

theorem double : IsPolyTime (fun n : ℕ => 2 * n) := Erdos78Prim2.double_polyTime
theorem doubleSucc : IsPolyTime (fun n : ℕ => 2 * n + 1) := Erdos78Prim2.doubleSucc_polyTime
theorem half : IsPolyTime (fun n : ℕ => n / 2) := Erdos78Prim2.half_polyTime
theorem odd : IsPolyTime (fun n : ℕ => decide (n % 2 = 1)) := Erdos78Prim2.odd_polyTime
theorem isZero : IsPolyTime (fun n : ℕ => decide (n = 0)) := Erdos78Prim2.isZero_polyTime

theorem whileRaw (F : α → Bool × α) (hF : IsPolyTime F) (pT pB : Polynomial ℕ) (G : α → α)
    (hG : ∀ x : α, ∃ n : ℕ, n ≤ pT.eval (BitstringEncoding.bitEncode x).length ∧
      (∀ i ≤ n, (BitstringEncoding.bitEncode ((fun a => (F a).2)^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) ∧
      (∀ i < n, (F ((fun a => (F a).2)^[i] x)).1 = false) ∧
      (F ((fun a => (F a).2)^[n] x)).1 = true ∧
      G x = (F ((fun a => (F a).2)^[n] x)).2) :
    IsPolyTime G :=
  Erdos78While.while_polyTime F hF pT pB G hG

theorem loop (cond : α → Bool) (step : α → α) (hc : IsPolyTime cond) (hs : IsPolyTime step)
    (pT pB : Polynomial ℕ) (G : α → α)
    (hG : ∀ x : α, ∃ n : ℕ, n ≤ pT.eval (BitstringEncoding.bitEncode x).length ∧
      (∀ i ≤ n, (BitstringEncoding.bitEncode (step^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) ∧
      (∀ i < n, cond (step^[i] x) = true) ∧ cond (step^[n] x) = false ∧ G x = step^[n] x) :
    IsPolyTime G := by
  have hF : IsPolyTime (fun a : α => (!cond a, if cond a then step a else a)) :=
    pair (comp (g := fun b : Bool => !b)
      (ite (c := fun b : Bool => b) (f := fun _ => false) (g := fun _ => true) id' (const false)
        (const true) |> fun h => by simpa using h) hc) (ite hc hs id')
  refine whileRaw (fun a : α => (!cond a, if cond a then step a else a)) hF pT pB G ?_
  intro x
  obtain ⟨n, hn, hsz, hct, hcf, hGx⟩ := hG x
  have hit : ∀ i ≤ n, (fun a : α => if cond a then step a else a)^[i] x = step^[i] x := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      simp [hct i (by omega)]
  refine ⟨n, hn, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hit i hi
    simp only at this ⊢
    rw [this]
    exact hsz i hi
  · intro i hi
    have := hit i hi.le
    simp only at this ⊢
    rw [this]
    simp [hct i hi]
  · have := hit n le_rfl
    simp only at this ⊢
    rw [this]
    simp [hcf]
  · have := hit n le_rfl
    simp only at this ⊢
    rw [this]
    simp [hcf, hGx]

structure ArithFacts : Prop where
  add : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
  sub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2)
  mul : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
  div : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
  mod : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2)
  lt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
  eq : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
  testBit : IsPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
  shiftRight : IsPolyTime (fun p : ℕ × ℕ => p.1 / 2 ^ p.2)
  lowBits : IsPolyTime (fun p : ℕ × ℕ => p.1 % 2 ^ p.2)

end PT
end

section
open ComplexityTheory

namespace Erdos78Arith1

open BitstringEncoding

def whileFuel {α : Type} (cond : α → Bool) (step : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => if cond x then whileFuel cond step k (step x) else x

def W {α : Type} (cond : α → Bool) (step : α → α) (μ : α → ℕ) (x : α) : α := whileFuel cond step (μ x) x

section loops

variable {α : Type} {cond : α → Bool} {step : α → α} {μ : α → ℕ}

theorem whileFuel_succ_eq (hμ : ∀ a, cond a = true → μ (step a) < μ a) :
    ∀ k x, μ x ≤ k → whileFuel cond step (k + 1) x = whileFuel cond step k x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have hc : ¬ cond x = true := by
      intro h
      have := hμ x h
      omega
    simp [whileFuel, hc]
  | succ k ih =>
    intro x hx
    by_cases hc : cond x = true
    · have := hμ x hc
      show (if cond x then whileFuel cond step (k + 1) (step x) else x)
        = (if cond x then whileFuel cond step k (step x) else x)
      rw [ih (step x) (by omega)]
    · simp [whileFuel, hc]

theorem whileFuel_eq (hμ : ∀ a, cond a = true → μ (step a) < μ a) :
    ∀ k x, μ x ≤ k → whileFuel cond step k x = whileFuel cond step (μ x) x := by
  intro k x hx
  induction k, hx using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [whileFuel_succ_eq hμ k x hk, ih]

theorem W_unfold (hμ : ∀ a, cond a = true → μ (step a) < μ a) (x : α) :
    W cond step μ x = if cond x then W cond step μ (step x) else x := by
  unfold W
  by_cases hc : cond x = true
  · have h1 := hμ x hc
    obtain ⟨m, hm⟩ : ∃ m, μ x = m + 1 := ⟨μ x - 1, by omega⟩
    rw [hm]
    show (if cond x then whileFuel cond step m (step x) else x) = _
    rw [if_pos hc, if_pos hc, whileFuel_eq hμ m (step x) (by omega)]
  · rw [if_neg hc]
    cases μ x with
    | zero => rfl
    | succ m =>
      show (if cond x then whileFuel cond step m (step x) else x) = x
      rw [if_neg hc]

theorem W_induction (hμ : ∀ a, cond a = true → μ (step a) < μ a) {motive : α → Prop}
    (h : ∀ x, (cond x = true → motive (step x)) → motive x) (x : α) : motive x := by
  induction hn : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    exact h x (fun hc => ih (μ (step x)) (by have := hμ x hc; omega) (step x) rfl)

theorem W_iter (hμ : ∀ a, cond a = true → μ (step a) < μ a) (x : α) :
    ∃ n, n ≤ μ x ∧ (∀ i < n, cond (step^[i] x) = true) ∧ cond (step^[n] x) = false ∧
      W cond step μ x = step^[n] x := by
  refine W_induction (μ := μ) hμ (motive := fun x => ∃ n, n ≤ μ x ∧
    (∀ i < n, cond (step^[i] x) = true) ∧ cond (step^[n] x) = false ∧
      W cond step μ x = step^[n] x) ?_ x
  intro x ih
  by_cases hc : cond x = true
  · obtain ⟨n, hn, h1, h2, h3⟩ := ih hc
    refine ⟨n + 1, by have := hμ x hc; omega, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hc
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact h1 i (by omega)
    · rw [Function.iterate_succ_apply]
      exact h2
    · rw [W_unfold hμ, if_pos hc, Function.iterate_succ_apply]
      exact h3
  · refine ⟨0, Nat.zero_le _, by intro i hi; omega, by simpa using hc, ?_⟩
    rw [W_unfold hμ, if_neg hc]
    rfl

end loops

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

def len (a : α) : ℕ := (bitEncode a).length

theorem len_nat (n : ℕ) : len n = Nat.size n := by
  show (Computability.encodeNat n).length = _
  rw [Erdos78Prim2.encodeNat_eq_bits, Nat.size_eq_bits_len]

theorem len_bool (b : Bool) : len b = 1 := rfl

theorem len_pair (a : α) (b : β) : len (a, b) = 2 * len a + 1 + len b := by
  show (delimit (bitEncode a) ++ bitEncode b).length = _
  simp [len, length_delimit]

theorem size_half {n : ℕ} (h : n ≠ 0) : Nat.size (n / 2) + 1 = Nat.size n := by
  have h1 := Nat.size_bit (b := n.bodd) (n := n.div2) (by rw [Nat.bit_bodd_div2]; exact h)
  rw [Nat.bit_bodd_div2, Nat.div2_val] at h1
  omega

theorem size_half_le (n : ℕ) : Nat.size (n / 2) ≤ Nat.size n :=
  Nat.size_le_size (Nat.div_le_self n 2)

theorem size_le_succ {m n : ℕ} (h : m ≤ 2 * n + 1) : Nat.size m ≤ Nat.size n + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self n
  omega

theorem of_eq {f g : α → β} (hf : IsPolyTime f) (h : ∀ a, f a = g a) : IsPolyTime g := by
  have e : f = g := funext h
  rw [← e]
  exact hf

theorem bool3 (g : Bool → Bool → Bool → Bool) {x y z : α → Bool} (hx : IsPolyTime x)
    (hy : IsPolyTime y) (hz : IsPolyTime z) : IsPolyTime (fun a => g (x a) (y a) (z a)) := by
  refine of_eq (PT.ite hx
    (PT.ite hy
      (PT.ite hz (PT.const (g true true true)) (PT.const (g true true false)))
      (PT.ite hz (PT.const (g true false true)) (PT.const (g true false false))))
    (PT.ite hy
      (PT.ite hz (PT.const (g false true true)) (PT.const (g false true false)))
      (PT.ite hz (PT.const (g false false true)) (PT.const (g false false false))))) ?_
  intro a
  cases x a <;> cases y a <;> cases z a <;> simp

theorem bool2 (g : Bool → Bool → Bool) {x y : α → Bool} (hx : IsPolyTime x)
    (hy : IsPolyTime y) : IsPolyTime (fun a => g (x a) (y a)) :=
  bool3 (fun a b _ => g a b) hx hy (PT.const true)

theorem bool1 (g : Bool → Bool) {x : α → Bool} (hx : IsPolyTime x) :
    IsPolyTime (fun a => g (x a)) :=
  bool3 (fun a _ _ => g a) hx (PT.const true) (PT.const true)

theorem loopW (cond : α → Bool) (step : α → α) (hc : IsPolyTime cond) (hs : IsPolyTime step)
    (μ : α → ℕ) (c : ℕ) (hμ : ∀ a, cond a = true → μ (step a) < μ a)
    (hT : ∀ x, μ x ≤ len x) (hlen : ∀ a, cond a = true → len (step a) ≤ len a + c) :
    IsPolyTime (W cond step μ) := by
  refine PT.loop cond step hc hs Polynomial.X (Polynomial.C (c + 1) * Polynomial.X) _ ?_
  intro x
  obtain ⟨n, hn, h1, h2, h3⟩ := W_iter hμ x
  have hnx : n ≤ len x := hn.trans (hT x)
  refine ⟨n, by simpa [len] using hnx, ?_, h1, h2, h3⟩
  have key : ∀ i ≤ n, len (step^[i] x) ≤ len x + c * i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply']
      have h5 := hlen _ (h1 i (by omega))
      have h6 := ih (by omega)
      rw [Nat.mul_succ]
      omega
  intro i hi
  have h7 := key i hi
  have h4 : c * i ≤ c * len x := Nat.mul_le_mul_left _ (hi.trans hnx)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  show len (step^[i] x) ≤ (c + 1) * len x
  rw [Nat.succ_mul]
  omega

def push (b : Bool) (s : ℕ) : ℕ := if b then 2 * s + 1 else 2 * s

theorem push_pt {b : α → Bool} {s : α → ℕ} (hb : IsPolyTime b) (hs : IsPolyTime s) :
    IsPolyTime (fun a => push (b a) (s a)) :=
  PT.ite hb (PT.comp (g := fun n : ℕ => 2 * n + 1) PT.doubleSucc hs)
    (PT.comp (g := fun n : ℕ => 2 * n) PT.double hs)

theorem push_eq (b : Bool) (s : ℕ) : push b s = 2 * s + b.toNat := by
  cases b <;> simp [push]

theorem push_div (b : Bool) (s : ℕ) : push b s / 2 = s := by
  cases b <;> simp [push]
  omega

theorem push_odd (b : Bool) (s : ℕ) : decide (push b s % 2 = 1) = b := by
  cases b <;> simp [push]

theorem push_ne_zero (b : Bool) {s : ℕ} (h : s ≠ 0) : push b s ≠ 0 := by
  rw [push_eq]
  omega

theorem size_push_le (b : Bool) (s : ℕ) : Nat.size (push b s) ≤ Nat.size s + 1 := by
  apply size_le_succ
  rw [push_eq]
  cases b <;> simp

def pcond (x : ℕ × ℕ) : Bool := !decide (x.2 / 2 = 0)

def pstep (x : ℕ × ℕ) : ℕ × ℕ := (push (decide (x.2 % 2 = 1)) x.1, x.2 / 2)

def pmu (x : ℕ × ℕ) : ℕ := Nat.size x.2

theorem pour_dec : ∀ a, pcond a = true → pmu (pstep a) < pmu a := by
  rintro ⟨r, s⟩ h
  have hs : s ≠ 0 := by
    rintro rfl
    simp [pcond] at h
  have := size_half hs
  show Nat.size (s / 2) < Nat.size s
  omega

def pourW : ℕ × ℕ → ℕ × ℕ := W pcond pstep pmu

theorem pour_pt : IsPolyTime pourW := by
  refine loopW pcond pstep ?_ ?_ pmu 2 pour_dec ?_ ?_
  · exact bool1 (fun b => !b) (PT.comp PT.isZero (PT.comp PT.half PT.snd))
  · exact PT.pair (push_pt (PT.comp PT.odd PT.snd) PT.fst) (PT.comp PT.half PT.snd)
  · rintro ⟨r, s⟩
    rw [len_pair, len_nat, len_nat]
    show Nat.size s ≤ _
    omega
  · rintro ⟨r, s⟩ _
    show len (push (decide (s % 2 = 1)) r, s / 2) ≤ len (r, s) + 2
    rw [len_pair, len_pair, len_nat, len_nat, len_nat, len_nat]
    have h1 := size_push_le (decide (s % 2 = 1)) r
    have h2 := size_half_le s
    omega

def P (r s : ℕ) : ℕ := (pourW (r, s)).1

theorem P_pt {r s : α → ℕ} (hr : IsPolyTime r) (hs : IsPolyTime s) :
    IsPolyTime (fun a => P (r a) (s a)) :=
  PT.comp PT.fst (PT.comp pour_pt (PT.pair hr hs))

theorem P_one (r : ℕ) : P r 1 = r := by
  unfold P pourW
  rw [W_unfold pour_dec]
  simp [pcond]

theorem P_push (r : ℕ) (b : Bool) {s : ℕ} (h : s ≠ 0) : P r (push b s) = P (push b r) s := by
  unfold P pourW
  rw [W_unfold pour_dec]
  have hc : pcond (r, push b s) = true := by simp [pcond, push_div, h]
  rw [if_pos hc]
  simp [pstep, push_div, push_odd]

def scond (x : (ℕ × ℕ) × (Bool × ℕ)) : Bool := !(decide (x.1.1 = 0) && decide (x.1.2 = 0))

def sstep (out next : Bool → Bool → Bool → Bool) (x : (ℕ × ℕ) × (Bool × ℕ)) :
    (ℕ × ℕ) × (Bool × ℕ) :=
  ((x.1.1 / 2, x.1.2 / 2),
    (next (decide (x.1.1 % 2 = 1)) (decide (x.1.2 % 2 = 1)) x.2.1,
      push (out (decide (x.1.1 % 2 = 1)) (decide (x.1.2 % 2 = 1)) x.2.1) x.2.2))

def smu (x : (ℕ × ℕ) × (Bool × ℕ)) : ℕ := Nat.size x.1.1 + Nat.size x.1.2

theorem ser_dec (out next : Bool → Bool → Bool → Bool) :
    ∀ a, scond a = true → smu (sstep out next a) < smu a := by
  rintro ⟨⟨a, b⟩, c, s⟩ h
  show Nat.size (a / 2) + Nat.size (b / 2) < Nat.size a + Nat.size b
  have h1 := size_half_le a
  have h2 := size_half_le b
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      simp [scond, ha] at h
    have := size_half hb
    omega
  · have := size_half ha
    omega

def serW (out next : Bool → Bool → Bool → Bool) : (ℕ × ℕ) × (Bool × ℕ) → (ℕ × ℕ) × (Bool × ℕ) :=
  W scond (sstep out next) smu

theorem ser_pt (out next : Bool → Bool → Bool → Bool) : IsPolyTime (serW out next) := by
  have ha : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.1.1) := PT.comp PT.fst PT.fst
  have hb : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.1.2) := PT.comp PT.snd PT.fst
  have hc : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.2.1) := PT.comp PT.fst PT.snd
  have hs : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.2.2) := PT.comp PT.snd PT.snd
  refine loopW scond (sstep out next) ?_ ?_ smu 1 (ser_dec out next) ?_ ?_
  · exact bool2 (fun p q => !(p && q)) (PT.comp PT.isZero ha) (PT.comp PT.isZero hb)
  · exact PT.pair (PT.pair (PT.comp PT.half ha) (PT.comp PT.half hb))
      (PT.pair (bool3 next (PT.comp PT.odd ha) (PT.comp PT.odd hb) hc)
        (push_pt (bool3 out (PT.comp PT.odd ha) (PT.comp PT.odd hb) hc) hs))
  · rintro ⟨⟨a, b⟩, c, s⟩
    rw [len_pair, len_pair, len_nat, len_nat]
    show Nat.size a + Nat.size b ≤ _
    omega
  · rintro ⟨⟨a, b⟩, c, s⟩ _
    show len ((a / 2, b / 2), (next (decide (a % 2 = 1)) (decide (b % 2 = 1)) c,
      push (out (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s)) ≤ len ((a, b), (c, s)) + 1
    simp only [len_pair, len_nat, len_bool]
    have h1 := size_push_le (out (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s
    have h2 := size_half_le a
    have h3 := size_half_le b
    omega

def bxor3 (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c

def bmaj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def bbor (a b c : Bool) : Bool := (!a && (b || c)) || (b && c)

theorem add_spec : ∀ x : (ℕ × ℕ) × (Bool × ℕ), x.2.2 ≠ 0 →
    (serW bxor3 bmaj x).2.2 ≠ 0 ∧
      P 0 (push (serW bxor3 bmaj x).2.1 (serW bxor3 bmaj x).2.2)
        = P (x.1.1 + x.1.2 + x.2.1.toNat) x.2.2 := by
  intro x
  refine W_induction (ser_dec bxor3 bmaj) (motive := fun x => x.2.2 ≠ 0 →
    (serW bxor3 bmaj x).2.2 ≠ 0 ∧
      P 0 (push (serW bxor3 bmaj x).2.1 (serW bxor3 bmaj x).2.2)
        = P (x.1.1 + x.1.2 + x.2.1.toNat) x.2.2) ?_ x
  rintro ⟨⟨a, b⟩, c, s⟩ ih hs
  have hs' : s ≠ 0 := hs
  unfold serW at ih ⊢
  rw [W_unfold (ser_dec bxor3 bmaj)]
  by_cases hc : scond ((a, b), (c, s)) = true
  · rw [if_pos hc]
    obtain ⟨h1, h2⟩ := ih hc (push_ne_zero _ hs')
    refine ⟨h1, h2.trans ?_⟩
    show P (a / 2 + b / 2 + (bmaj (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat)
      (push (bxor3 (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s) = P (a + b + c.toNat) s
    rw [P_push _ _ hs']
    congr 1
    rw [push_eq]
    have ea := Nat.div_add_mod a 2
    have eb := Nat.div_add_mod b 2
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb, bxor3, bmaj] <;> omega
  · rw [if_neg hc]
    have hab : a = 0 ∧ b = 0 := by simpa [scond] using hc
    obtain ⟨rfl, rfl⟩ := hab
    refine ⟨hs', ?_⟩
    show P 0 (push c s) = P (0 + 0 + c.toNat) s
    rw [P_push _ _ hs', push_eq]

theorem add_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => serW bxor3 bmaj (p, (false, 1))) :=
    PT.comp (ser_pt bxor3 bmaj) (PT.pair PT.id' (PT.const (false, 1)))
  have h2 : IsPolyTime (fun p : ℕ × ℕ => P 0 (push (serW bxor3 bmaj (p, (false, 1))).2.1
      (serW bxor3 bmaj (p, (false, 1))).2.2)) :=
    P_pt (PT.const 0) (push_pt (PT.comp PT.fst (PT.comp PT.snd h1))
      (PT.comp PT.snd (PT.comp PT.snd h1)))
  refine of_eq h2 ?_
  intro p
  have := (add_spec (p, (false, 1)) (by simp)).2
  rw [this, P_one]
  simp

theorem succ_pt : IsPolyTime (fun n : ℕ => n + 1) :=
  PT.comp (g := fun p : ℕ × ℕ => p.1 + p.2) add_polyTime (PT.pair PT.id' (PT.const 1))

theorem lt_spec : ∀ x : (ℕ × ℕ) × (Bool × ℕ),
    (serW bxor3 bbor x).2.1 = decide (x.1.1 < x.1.2 + x.2.1.toNat) := by
  intro x
  refine W_induction (ser_dec bxor3 bbor) (motive := fun x =>
    (serW bxor3 bbor x).2.1 = decide (x.1.1 < x.1.2 + x.2.1.toNat)) ?_ x
  rintro ⟨⟨a, b⟩, c, s⟩ ih
  unfold serW at ih ⊢
  rw [W_unfold (ser_dec bxor3 bbor)]
  by_cases hc : scond ((a, b), (c, s)) = true
  · rw [if_pos hc, ih hc]
    show decide (a / 2 < b / 2 + (bbor (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat)
      = decide (a < b + c.toNat)
    have ea := Nat.div_add_mod a 2
    have eb := Nat.div_add_mod b 2
    rw [decide_eq_decide]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb, bbor] <;> omega
  · rw [if_neg hc]
    have hab : a = 0 ∧ b = 0 := by simpa [scond] using hc
    obtain ⟨rfl, rfl⟩ := hab
    show c = decide (0 < 0 + c.toNat)
    cases c <;> simp

theorem sub_spec : ∀ x : (ℕ × ℕ) × (Bool × ℕ), x.2.2 ≠ 0 → x.1.2 + x.2.1.toNat ≤ x.1.1 →
    (serW bxor3 bbor x).2.2 ≠ 0 ∧
      P 0 (serW bxor3 bbor x).2.2 = P (x.1.1 - x.1.2 - x.2.1.toNat) x.2.2 := by
  intro x
  refine W_induction (ser_dec bxor3 bbor) (motive := fun x => x.2.2 ≠ 0 →
    x.1.2 + x.2.1.toNat ≤ x.1.1 → (serW bxor3 bbor x).2.2 ≠ 0 ∧
      P 0 (serW bxor3 bbor x).2.2 = P (x.1.1 - x.1.2 - x.2.1.toNat) x.2.2) ?_ x
  rintro ⟨⟨a, b⟩, c, s⟩ ih hs hle
  have hs' : s ≠ 0 := hs
  have hle' : b + c.toNat ≤ a := hle
  unfold serW at ih ⊢
  rw [W_unfold (ser_dec bxor3 bbor)]
  have ea := Nat.div_add_mod a 2
  have eb := Nat.div_add_mod b 2
  by_cases hc : scond ((a, b), (c, s)) = true
  · rw [if_pos hc]
    have hle2 : b / 2 + (bbor (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat ≤ a / 2 := by
      revert hle'
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        cases c <;> simp [ha, hb, bbor] <;> omega
    obtain ⟨h1, h2⟩ := ih hc (push_ne_zero _ hs') hle2
    refine ⟨h1, h2.trans ?_⟩
    show P (a / 2 - b / 2 - (bbor (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat)
      (push (bxor3 (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s) = P (a - b - c.toNat) s
    rw [P_push _ _ hs']
    congr 1
    rw [push_eq]
    revert hle' hle2
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb, bxor3, bbor] <;> omega
  · rw [if_neg hc]
    have hab : a = 0 ∧ b = 0 := by simpa [scond] using hc
    obtain ⟨rfl, rfl⟩ := hab
    refine ⟨hs', ?_⟩
    have hc0 : c = false := by
      revert hle'
      cases c <;> simp
    subst hc0
    rfl

theorem lt_polyTime : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => serW bxor3 bbor (p, (false, 1))) :=
    PT.comp (ser_pt bxor3 bbor) (PT.pair PT.id' (PT.const (false, 1)))
  have h2 : IsPolyTime (fun p : ℕ × ℕ => (serW bxor3 bbor (p, (false, 1))).2.1) :=
    PT.comp PT.fst (PT.comp PT.snd h1)
  refine of_eq h2 ?_
  intro p
  rw [lt_spec]
  simp

theorem sub_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => serW bxor3 bbor (p, (false, 1))) :=
    PT.comp (ser_pt bxor3 bbor) (PT.pair PT.id' (PT.const (false, 1)))
  have h2 : IsPolyTime (fun p : ℕ × ℕ => P 0 (serW bxor3 bbor (p, (false, 1))).2.2) :=
    P_pt (PT.const 0) (PT.comp PT.snd (PT.comp PT.snd h1))
  have h3 : IsPolyTime (fun p : ℕ × ℕ => if decide (p.1 < p.2) then 0
      else P 0 (serW bxor3 bbor (p, (false, 1))).2.2) :=
    PT.ite lt_polyTime (PT.const 0) h2
  refine of_eq h3 ?_
  intro p
  by_cases h : p.1 < p.2
  · simp [h]
    omega
  · have := (sub_spec (p, (false, 1)) (by simp) (by simp; omega)).2
    simp only [h, decide_false, Bool.false_eq_true, if_false]
    rw [this, P_one]
    simp

theorem eq_polyTime : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have hswap : IsPolyTime (fun p : ℕ × ℕ => decide (p.2 < p.1)) :=
    PT.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) lt_polyTime (PT.pair PT.snd PT.fst)
  refine of_eq (bool2 (fun x y => !x && !y) lt_polyTime hswap) ?_
  intro p
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · have h2 : ¬ p.2 < p.1 := by omega
    have h3 : p.1 ≠ p.2 := by omega
    simp [h, h3]
  · simp [h]
  · have h2 : ¬ p.1 < p.2 := by omega
    have h3 : p.1 ≠ p.2 := by omega
    simp [h, h3]

theorem pred_pt : IsPolyTime (fun n : ℕ => n - 1) :=
  PT.comp (g := fun p : ℕ × ℕ => p.1 - p.2) sub_polyTime (PT.pair PT.id' (PT.const 1))

def zcond (x : ℕ × ℕ) : Bool := !decide (x.1 = 0)

def zstep (x : ℕ × ℕ) : ℕ × ℕ := (x.1 / 2, x.2 + 1)

def zmu (x : ℕ × ℕ) : ℕ := Nat.size x.1

theorem z_dec : ∀ a, zcond a = true → zmu (zstep a) < zmu a := by
  rintro ⟨n, k⟩ h
  have hn : n ≠ 0 := by simpa [zcond] using h
  have := size_half hn
  show Nat.size (n / 2) < Nat.size n
  omega

theorem z_pt : IsPolyTime (W zcond zstep zmu) := by
  refine loopW zcond zstep ?_ ?_ zmu 1 z_dec ?_ ?_
  · exact bool1 (fun b => !b) (PT.comp PT.isZero PT.fst)
  · exact PT.pair (PT.comp PT.half PT.fst) (PT.comp (g := fun n : ℕ => n + 1) succ_pt PT.snd)
  · rintro ⟨n, k⟩
    rw [len_pair, len_nat, len_nat]
    show Nat.size n ≤ _
    omega
  · rintro ⟨n, k⟩ _
    show len (n / 2, k + 1) ≤ len (n, k) + 1
    simp only [len_pair, len_nat]
    have h1 := size_half_le n
    have h2 : Nat.size (k + 1) ≤ Nat.size k + 1 := size_le_succ (by omega)
    omega

theorem z_spec : ∀ x : ℕ × ℕ, (W zcond zstep zmu x).2 = x.2 + Nat.size x.1 := by
  intro x
  refine W_induction z_dec (motive := fun x =>
    (W zcond zstep zmu x).2 = x.2 + Nat.size x.1) ?_ x
  rintro ⟨n, k⟩ ih
  rw [W_unfold z_dec]
  by_cases hc : zcond (n, k) = true
  · rw [if_pos hc, ih hc]
    have hn : n ≠ 0 := by simpa [zcond] using hc
    have := size_half hn
    show k + 1 + Nat.size (n / 2) = k + Nat.size n
    omega
  · rw [if_neg hc]
    have hn : n = 0 := by simpa [zcond] using hc
    subst hn
    simp

theorem size_pt : IsPolyTime (fun n : ℕ => Nat.size n) := by
  have h : IsPolyTime (fun n : ℕ => (W zcond zstep zmu (n, 0)).2) :=
    PT.comp PT.snd (PT.comp z_pt (PT.pair PT.id' (PT.const 0)))
  refine of_eq h ?_
  intro n
  rw [z_spec]
  simp

def hcond (x : (ℕ × ℕ) × ℕ) : Bool := !(decide (x.1.1 = 0) || decide (x.1.2 = 0))

def hstep (x : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ :=
  ((x.1.1 / 2, x.1.2 - 1), push (decide (x.1.1 % 2 = 1)) x.2)

def hmu (x : (ℕ × ℕ) × ℕ) : ℕ := Nat.size x.1.1

theorem h_dec : ∀ a, hcond a = true → hmu (hstep a) < hmu a := by
  rintro ⟨⟨n, i⟩, s⟩ h
  have hn : n ≠ 0 := by
    rintro rfl
    simp [hcond] at h
  have := size_half hn
  show Nat.size (n / 2) < Nat.size n
  omega

theorem h_pt : IsPolyTime (W hcond hstep hmu) := by
  have hn : IsPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1) := PT.comp PT.fst PT.fst
  have hi : IsPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.2) := PT.comp PT.snd PT.fst
  refine loopW hcond hstep ?_ ?_ hmu 1 h_dec ?_ ?_
  · exact bool2 (fun p q => !(p || q)) (PT.comp PT.isZero hn) (PT.comp PT.isZero hi)
  · exact PT.pair (PT.pair (PT.comp PT.half hn) (PT.comp (g := fun n : ℕ => n - 1) pred_pt hi))
      (push_pt (PT.comp PT.odd hn) PT.snd)
  · rintro ⟨⟨n, i⟩, s⟩
    rw [len_pair, len_pair, len_nat]
    show Nat.size n ≤ _
    omega
  · rintro ⟨⟨n, i⟩, s⟩ _
    show len ((n / 2, i - 1), push (decide (n % 2 = 1)) s) ≤ len ((n, i), s) + 1
    simp only [len_pair, len_nat]
    have h1 := size_half_le n
    have h2 : Nat.size (i - 1) ≤ Nat.size i := Nat.size_le_size (Nat.sub_le i 1)
    have h3 := size_push_le (decide (n % 2 = 1)) s
    omega

theorem h_spec : ∀ x : (ℕ × ℕ) × ℕ, (W hcond hstep hmu x).1.1 = x.1.1 / 2 ^ x.1.2 ∧
    (x.2 ≠ 0 → (W hcond hstep hmu x).2 ≠ 0 ∧
      P 0 (W hcond hstep hmu x).2 = P (x.1.1 % 2 ^ x.1.2) x.2) := by
  intro x
  refine W_induction h_dec (motive := fun x =>
    (W hcond hstep hmu x).1.1 = x.1.1 / 2 ^ x.1.2 ∧
    (x.2 ≠ 0 → (W hcond hstep hmu x).2 ≠ 0 ∧
      P 0 (W hcond hstep hmu x).2 = P (x.1.1 % 2 ^ x.1.2) x.2)) ?_ x
  rintro ⟨⟨n, i⟩, s⟩ ih
  rw [W_unfold h_dec]
  by_cases hc : hcond ((n, i), s) = true
  · rw [if_pos hc]
    obtain ⟨h1, h2⟩ := ih hc
    have hni : n ≠ 0 ∧ i ≠ 0 := by simpa [hcond] using hc
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have e1 : n / 2 / 2 ^ j = n / 2 ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have e2 : push (decide (n % 2 = 1)) (n / 2 % 2 ^ j) = n % 2 ^ (j + 1) := by
      rw [push_eq, pow_succ', Nat.mod_mul]
      have hbit : (decide (n % 2 = 1)).toNat = n % 2 := by
        rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn]
      omega
    refine ⟨h1.trans e1, ?_⟩
    intro hs
    have hs' : s ≠ 0 := hs
    obtain ⟨h3, h4⟩ := h2 (push_ne_zero _ hs')
    refine ⟨h3, h4.trans ?_⟩
    show P (n / 2 % 2 ^ j) (push (decide (n % 2 = 1)) s) = P (n % 2 ^ (j + 1)) s
    rw [P_push _ _ hs', e2]
  · rw [if_neg hc]
    have hni : n = 0 ∨ i = 0 := by
      by_contra hcon
      rw [not_or] at hcon
      exact hc (by simp [hcond, hcon.1, hcon.2])
    rcases hni with rfl | rfl
    · simp
    · simp [Nat.mod_one]

theorem shiftRight_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 / 2 ^ p.2) := by
  have h : IsPolyTime (fun p : ℕ × ℕ => (W hcond hstep hmu (p, 1)).1.1) :=
    PT.comp PT.fst (PT.comp PT.fst (PT.comp h_pt (PT.pair PT.id' (PT.const 1))))
  refine of_eq h ?_
  intro p
  exact (h_spec (p, 1)).1

theorem testBit_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2) := by
  refine of_eq (PT.comp (g := fun n : ℕ => decide (n % 2 = 1)) PT.odd shiftRight_polyTime) ?_
  intro p
  rw [Nat.testBit_eq_decide_div_mod_eq]

theorem lowBits_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 % 2 ^ p.2) := by
  have h : IsPolyTime (fun p : ℕ × ℕ => P 0 (W hcond hstep hmu (p, 1)).2) :=
    P_pt (PT.const 0) (PT.comp PT.snd (PT.comp h_pt (PT.pair PT.id' (PT.const 1))))
  refine of_eq h ?_
  intro p
  have := ((h_spec (p, 1)).2 (by simp)).2
  rw [this, P_one]

end Erdos78Arith1
end

section
open ComplexityTheory

namespace Erdos78Arith2

theorem len_nat (n : ℕ) : (BitstringEncoding.bitEncode n).length = Nat.size n := by
  show (Computability.encodeNat n).length = _
  rw [Erdos78Prim2.encodeNat_eq_bits, Nat.size_eq_bits_len]

theorem len_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (BitstringEncoding.bitEncode (a, b)).length =
      2 * (BitstringEncoding.bitEncode a).length + 1 + (BitstringEncoding.bitEncode b).length := by
  show (BitstringEncoding.delimit (BitstringEncoding.bitEncode a) ++
    BitstringEncoding.bitEncode b).length = _
  simp [BitstringEncoding.length_delimit]

theorem size_mul_pow (a i : ℕ) : Nat.size (a * 2 ^ i) ≤ Nat.size a + i := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity)

theorem size_div_pow (b i : ℕ) : Nat.size (b / 2 ^ i) ≤ Nat.size b :=
  Nat.size_le_size (Nat.div_le_self _ _)

theorem counterLoop {α : Type} [BitstringEncoding α] (step : α → α) (cnt : α → ℕ)
    (hs : IsPolyTime step) (hc : IsPolyTime cnt) (hcnt : ∀ x, cnt (step x) = cnt x / 2)
    (pB : Polynomial ℕ)
    (hT : ∀ x, Nat.size (cnt x) ≤ (BitstringEncoding.bitEncode x).length)
    (hB : ∀ x i, i ≤ Nat.size (cnt x) →
      (BitstringEncoding.bitEncode (step^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) :
    IsPolyTime (fun x => step^[Nat.size (cnt x)] x) := by
  have hiter : ∀ x i, cnt (step^[i] x) = cnt x / 2 ^ i := by
    intro x i
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', hcnt, ih, Nat.div_div_eq_div_mul, pow_succ]
  have hcond : IsPolyTime (fun x : α => if decide (cnt x = 0) then false else true) :=
    PT.ite (PT.comp PT.isZero hc) (PT.const false) (PT.const true)
  refine PT.loop _ step hcond hs Polynomial.X pB _ ?_
  intro x
  refine ⟨Nat.size (cnt x), ?_, hB x, ?_, ?_, rfl⟩
  · simpa using hT x
  · intro i hi
    have h2 : 2 ^ i ≤ cnt x := Nat.lt_size.1 hi
    have h3 : cnt x / 2 ^ i ≠ 0 := (Nat.div_pos h2 (by positivity)).ne'
    simp [hiter, h3]
  · have h3 : cnt x / 2 ^ Nat.size (cnt x) = 0 := Nat.div_eq_of_lt (Nat.lt_size_self _)
    simp [hiter, h3]

def mulStep (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (2 * s.1, s.2.1 / 2, if decide (s.2.1 % 2 = 1) then s.2.2 + s.1 else s.2.2)

theorem mulStep_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime mulStep :=
  PT.pair (PT.comp PT.double PT.fst)
    (PT.pair (PT.comp PT.half (PT.comp PT.fst PT.snd))
      (PT.ite (PT.comp PT.odd (PT.comp PT.fst PT.snd))
        (PT.comp hadd (PT.pair (PT.comp PT.snd PT.snd) PT.fst)) (PT.comp PT.snd PT.snd)))

theorem mulStep_iter (a b acc i : ℕ) :
    mulStep^[i] (a, b, acc) = (a * 2 ^ i, b / 2 ^ i, acc + a * (b % 2 ^ i)) := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    have h1 : 2 * (a * 2 ^ i) = a * 2 ^ (i + 1) := by ring
    have h2 : b / 2 ^ i / 2 = b / 2 ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    have h3 : b % 2 ^ (i + 1) = b % 2 ^ i + 2 ^ i * (b / 2 ^ i % 2) := Nat.mod_pow_succ
    have h4 : b / 2 ^ i % 2 = 0 ∨ b / 2 ^ i % 2 = 1 := by omega
    simp only [mulStep, h1, h2, h3]
    rcases h4 with h | h
    · simp [h]
    · simp [h]; ring

theorem mulLoop_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime (fun s : ℕ × ℕ × ℕ => mulStep^[Nat.size s.2.1] s) := by
  refine counterLoop mulStep (fun s => s.2.1) (mulStep_polyTime hadd) (PT.comp PT.fst PT.snd)
    (fun _ => rfl) (Polynomial.C 5 * Polynomial.X + Polynomial.C 5) ?_ ?_
  · rintro ⟨a, b, acc⟩
    simp only [len_pair, len_nat]
    omega
  · rintro ⟨a, b, acc⟩ i hi
    rw [mulStep_iter]
    simp only [len_pair, len_nat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have h1 := size_mul_pow a i
    have h2 := size_div_pow b i
    have h3 : Nat.size (acc + a * (b % 2 ^ i)) ≤ Nat.size acc + Nat.size a + i + 1 := by
      rw [Nat.size_le]
      have e1 : acc < 2 ^ Nat.size acc := Nat.lt_size_self acc
      have e2 : a * (b % 2 ^ i) < 2 ^ Nat.size a * 2 ^ i :=
        Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.mod_lt _ (by positivity))
      have e3 : 2 ^ Nat.size acc ≤ 2 ^ (Nat.size acc + Nat.size a + i) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have e4 : 2 ^ Nat.size a * 2 ^ i ≤ 2 ^ (Nat.size acc + Nat.size a + i) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have e5 : 2 ^ (Nat.size acc + Nat.size a + i + 1) =
          2 * 2 ^ (Nat.size acc + Nat.size a + i) := by ring
      omega
    simp only at hi
    omega

theorem mulLoop_val (a b : ℕ) :
    mulStep^[Nat.size b] (a, b, 0) = (a * 2 ^ Nat.size b, 0, a * b) := by
  rw [mulStep_iter, Nat.div_eq_of_lt (Nat.lt_size_self b), Nat.mod_eq_of_lt (Nat.lt_size_self b),
    zero_add]

theorem mul_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have h := PT.comp (PT.comp PT.snd PT.snd)
    (PT.comp (mulLoop_polyTime hadd) (PT.pair PT.fst (PT.pair PT.snd (PT.const 0))))
  have e : (fun p : ℕ × ℕ => p.1 * p.2) =
      (fun p : ℕ × ℕ => (mulStep^[Nat.size p.2] (p.1, p.2, 0)).2.2) := by
    funext p
    rw [mulLoop_val]
  rw [e]
  exact h

theorem shiftUp_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime (fun p : ℕ × ℕ => p.2 * 2 ^ Nat.size p.1) := by
  have h := PT.comp PT.fst
    (PT.comp (mulLoop_polyTime hadd) (PT.pair PT.snd (PT.pair PT.fst (PT.const 0))))
  have e : (fun p : ℕ × ℕ => p.2 * 2 ^ Nat.size p.1) =
      (fun p : ℕ × ℕ => (mulStep^[Nat.size p.1] (p.2, p.1, 0)).1) := by
    funext p
    rw [mulLoop_val]
  rw [e]
  exact h

def divStep (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (if decide (s.1 < s.2.1) then s.1 else s.1 - s.2.1, s.2.1 / 2,
    if decide (s.1 < s.2.1) then 2 * s.2.2.1 else 2 * s.2.2.1 + 1, s.2.2.2 / 2)

theorem divStep_polyTime (hsub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2))
    (hlt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))) : IsPolyTime divStep :=
  have hc : IsPolyTime (fun s : ℕ × ℕ × ℕ × ℕ => decide (s.1 < s.2.1)) :=
    PT.comp hlt (PT.pair PT.fst (PT.comp PT.fst PT.snd))
  have hq : IsPolyTime (fun s : ℕ × ℕ × ℕ × ℕ => s.2.2.1) :=
    PT.comp PT.fst (PT.comp PT.snd PT.snd)
  PT.pair (PT.ite hc PT.fst (PT.comp hsub (PT.pair PT.fst (PT.comp PT.fst PT.snd))))
    (PT.pair (PT.comp PT.half (PT.comp PT.fst PT.snd))
      (PT.pair (PT.ite hc (PT.comp (g := fun n : ℕ => 2 * n) PT.double hq)
        (PT.comp (g := fun n : ℕ => 2 * n + 1) PT.doubleSucc hq))
        (PT.comp PT.half (PT.comp PT.snd (PT.comp PT.snd PT.snd)))))

theorem divStep_bound (r d q c i : ℕ) :
    (divStep^[i] (r, d, q, c)).1 ≤ r ∧ (divStep^[i] (r, d, q, c)).2.1 ≤ d ∧
      (divStep^[i] (r, d, q, c)).2.2.1 + 1 ≤ (q + 1) * 2 ^ i ∧
      (divStep^[i] (r, d, q, c)).2.2.2 ≤ c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize divStep^[i] (r, d, q, c) = s at ih
    obtain ⟨r', d', q', c'⟩ := s
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only at h1 h2 h3 h4
    have e : (q + 1) * 2 ^ (i + 1) = 2 * ((q + 1) * 2 ^ i) := by ring
    simp only [divStep, e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · split <;> omega
    · omega
    · split <;> omega
    · omega

theorem divLoop_polyTime (hsub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2))
    (hlt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))) :
    IsPolyTime (fun s : ℕ × ℕ × ℕ × ℕ => divStep^[Nat.size s.2.2.2] s) := by
  refine counterLoop divStep (fun s => s.2.2.2) (divStep_polyTime hsub hlt)
    (PT.comp PT.snd (PT.comp PT.snd PT.snd))
    (fun _ => rfl) (Polynomial.C 5 * Polynomial.X + Polynomial.C 5) ?_ ?_
  · rintro ⟨r, d, q, c⟩
    simp only [len_pair, len_nat]
    omega
  · rintro ⟨r, d, q, c⟩ i hi
    obtain ⟨h1, h2, h3, h4⟩ := divStep_bound r d q c i
    generalize divStep^[i] (r, d, q, c) = s at h1 h2 h3 h4
    obtain ⟨r', d', q', c'⟩ := s
    simp only at h1 h2 h3 h4 hi
    simp only [len_pair, len_nat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have g1 := Nat.size_le_size h1
    have g2 := Nat.size_le_size h2
    have g4 := Nat.size_le_size h4
    have g3 : Nat.size q' ≤ Nat.size q + i := by
      rw [Nat.size_le, pow_add]
      have e1 : q + 1 ≤ 2 ^ Nat.size q := Nat.lt_size_self q
      have e2 : (q + 1) * 2 ^ i ≤ 2 ^ Nat.size q * 2 ^ i := Nat.mul_le_mul_right _ e1
      omega
    omega

theorem divStep_run (b : ℕ) : ∀ j r q c : ℕ, r < b * 2 ^ (j + 1) →
    (divStep^[j + 1] (r, b * 2 ^ j, q, c)).1 < b ∧
      q * (b * 2 ^ (j + 1)) + r =
        (divStep^[j + 1] (r, b * 2 ^ j, q, c)).2.2.1 * b + (divStep^[j + 1] (r, b * 2 ^ j, q, c)).1 := by
  intro j
  induction j with
  | zero =>
    intro r q c hr
    simp only [zero_add, pow_one, pow_zero, mul_one, Function.iterate_one] at hr ⊢
    by_cases h : r < b
    · have e : divStep (r, b, q, c) = (r, b / 2, 2 * q, c / 2) := by simp [divStep, h]
      rw [e]
      exact ⟨h, by ring⟩
    · have e : divStep (r, b, q, c) = (r - b, b / 2, 2 * q + 1, c / 2) := by simp [divStep, h]
      rw [e]
      have e3 : (2 * q + 1) * b = q * (b * 2) + b := by ring
      simp only [e3]
      constructor <;> omega
  | succ j ih =>
    intro r q c hr
    rw [Function.iterate_succ_apply]
    have hd : b * 2 ^ (j + 1) / 2 = b * 2 ^ j := by
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_div_cancel _ (by norm_num)
    have e2 : b * 2 ^ (j + 1 + 1) = 2 * (b * 2 ^ (j + 1)) := by ring
    by_cases h : r < b * 2 ^ (j + 1)
    · have e : divStep (r, b * 2 ^ (j + 1), q, c) = (r, b * 2 ^ j, 2 * q, c / 2) := by
        simp [divStep, h, hd]
      rw [e]
      obtain ⟨h1, h2⟩ := ih r (2 * q) (c / 2) h
      refine ⟨h1, ?_⟩
      rw [← h2]
      ring
    · have e : divStep (r, b * 2 ^ (j + 1), q, c) =
          (r - b * 2 ^ (j + 1), b * 2 ^ j, 2 * q + 1, c / 2) := by
        simp [divStep, h, hd]
      rw [e]
      obtain ⟨h1, h2⟩ := ih (r - b * 2 ^ (j + 1)) (2 * q + 1) (c / 2) (by omega)
      refine ⟨h1, ?_⟩
      rw [← h2]
      have e3 : (2 * q + 1) * (b * 2 ^ (j + 1)) = q * (2 * (b * 2 ^ (j + 1))) + b * 2 ^ (j + 1) := by
        ring
      rw [e2, e3]
      omega

def divInit (p : ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (p.1, p.2 * 2 ^ Nat.size p.1, 0, 1 * 2 ^ Nat.size p.1)

theorem divInit_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) : IsPolyTime divInit :=
  PT.pair PT.fst (PT.pair (shiftUp_polyTime hadd)
    (PT.pair (PT.const 0) (PT.comp (g := fun p : ℕ × ℕ => p.2 * 2 ^ Nat.size p.1)
      (shiftUp_polyTime hadd) (PT.pair PT.fst (PT.const 1)))))

theorem divLoop_val (a b : ℕ) (hb : 0 < b) :
    (divStep^[Nat.size (divInit (a, b)).2.2.2] (divInit (a, b))).2.2.1 = a / b ∧
      (divStep^[Nat.size (divInit (a, b)).2.2.2] (divInit (a, b))).1 = a % b := by
  have hsz : Nat.size (divInit (a, b)).2.2.2 = Nat.size a + 1 := by
    simp only [divInit, one_mul]
    exact Nat.size_pow
  rw [hsz]
  have hr : a < b * 2 ^ (Nat.size a + 1) := by
    have e1 : a < 2 ^ Nat.size a := Nat.lt_size_self a
    have e2 : 2 ^ Nat.size a ≤ b * 2 ^ Nat.size a := Nat.le_mul_of_pos_left _ hb
    have e3 : b * 2 ^ (Nat.size a + 1) = 2 * (b * 2 ^ Nat.size a) := by ring
    omega
  obtain ⟨h1, h2⟩ := divStep_run b (Nat.size a) a 0 (1 * 2 ^ Nat.size a) hr
  simp only [divInit]
  generalize divStep^[Nat.size a + 1] (a, b * 2 ^ Nat.size a, 0, 1 * 2 ^ Nat.size a) = s
    at h1 h2 ⊢
  rw [zero_mul, zero_add] at h2
  have hc := Nat.mul_comm b s.2.2.1
  have key := (Nat.div_mod_unique hb).2 ⟨(by omega : s.1 + b * s.2.2.1 = a), h1⟩
  exact ⟨key.1.symm, key.2.symm⟩

theorem divMod_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2))
    (hsub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2))
    (hlt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))) :
    IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) ∧ IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) := by
  have hrun : IsPolyTime (fun p : ℕ × ℕ => divStep^[Nat.size (divInit p).2.2.2] (divInit p)) :=
    PT.comp (divLoop_polyTime hsub hlt) (divInit_polyTime hadd)
  have hz : IsPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0)) := PT.comp PT.isZero PT.snd
  have hq := PT.ite hz (PT.const 0) (PT.comp (PT.comp PT.fst (PT.comp PT.snd PT.snd)) hrun)
  have hr := PT.ite hz PT.fst (PT.comp PT.fst hrun)
  have eq : (fun p : ℕ × ℕ => p.1 / p.2) = (fun p : ℕ × ℕ => if decide (p.2 = 0) then 0 else
      (divStep^[Nat.size (divInit p).2.2.2] (divInit p)).2.2.1) := by
    funext p
    obtain ⟨a, b⟩ := p
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, decide_false, Bool.false_eq_true, if_false]
      exact (divLoop_val a b (Nat.pos_of_ne_zero hb)).1.symm
  have er : (fun p : ℕ × ℕ => p.1 % p.2) = (fun p : ℕ × ℕ => if decide (p.2 = 0) then p.1 else
      (divStep^[Nat.size (divInit p).2.2.2] (divInit p)).1) := by
    funext p
    obtain ⟨a, b⟩ := p
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, decide_false, Bool.false_eq_true, if_false]
      exact (divLoop_val a b (Nat.pos_of_ne_zero hb)).2.symm
  rw [eq, er]
  exact ⟨hq, hr⟩

end Erdos78Arith2
end
section
open ComplexityTheory

namespace Erdos78Arith

theorem arithFacts : PT.ArithFacts where
  add := Erdos78Arith1.add_polyTime
  sub := Erdos78Arith1.sub_polyTime
  mul := Erdos78Arith2.mul_polyTime Erdos78Arith1.add_polyTime
  div := (Erdos78Arith2.divMod_polyTime Erdos78Arith1.add_polyTime Erdos78Arith1.sub_polyTime
    Erdos78Arith1.lt_polyTime).1
  mod := (Erdos78Arith2.divMod_polyTime Erdos78Arith1.add_polyTime Erdos78Arith1.sub_polyTime
    Erdos78Arith1.lt_polyTime).2
  lt := Erdos78Arith1.lt_polyTime
  eq := Erdos78Arith1.eq_polyTime
  testBit := Erdos78Arith1.testBit_polyTime
  shiftRight := Erdos78Arith1.shiftRight_polyTime
  lowBits := Erdos78Arith1.lowBits_polyTime

end Erdos78Arith
end

open Finset ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith

namespace CohenPT

structure Raw where
  val : List Bool

instance : BitstringEncoding Raw where
  encode w := w.val
  decode v := some ⟨v⟩
  decode_encode _ := rfl

variable {A B C X : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

lemma raw_pt : IsPolyTime (fun x : A => Raw.mk (bitEncode x)) := by
  refine Erdos78Prim2.polyTime_of_phi _ (fun b => b.toList) true ?_
  intro x
  change bitEncode x = Erdos78Prim2.phi _ _ (bitEncode x)
  cases bitEncode x <;> rfl

lemma tail_pt : IsPolyTime (fun x : Raw => Raw.mk x.val.tail) := by
  refine Erdos78Prim2.polyTime_of_phi _ (fun _ => []) true ?_
  intro x
  rfl

lemma nonempty_pt : IsPolyTime (fun x : Raw => !x.val.isEmpty) := by
  refine Erdos78Prim2.polyTime_of_phi _ (fun b => [b.isSome]) false ?_
  rintro ⟨_ | ⟨_,_⟩⟩ <;> rfl

lemma length_pt : IsPolyTime (fun x : A => len x) := by
  let c (z : Raw × ℕ) := !z.1.val.isEmpty
  let d (z : Raw × ℕ) := (Raw.mk z.1.val.tail,z.2+1)
  let m (z : Raw × ℕ) := z.1.val.length
  have hc : IsPolyTime c := PT.comp (g := fun x : Raw => !x.val.isEmpty) nonempty_pt PT.fst
  have hd : IsPolyTime d := PT.pair
    (PT.comp (g := fun x : Raw => Raw.mk x.val.tail) tail_pt PT.fst)
    (PT.comp (g := fun n : ℕ => n + 1) succ_pt PT.snd)
  have hm : ∀ z, c z = true → m (d z) < m z := by
    rintro ⟨⟨_ | ⟨_,_⟩⟩,k⟩ <;> simp [c,m,d]
  have hl (r : Raw) : len r = r.val.length := rfl
  have hp := loopW c d hc hd m 1 hm
    (by rintro ⟨v,k⟩; simp only [m,len_pair,hl]; omega)
    (by
      rintro ⟨v,k⟩ _
      have := size_le_succ (show k+1 ≤ 2*k+1 by omega)
      simp only [d,len_pair,hl,len_nat,List.length_tail]
      omega)
  have spec (z : Raw × ℕ) : (W c d m z).2 = m z + z.2 := by
    refine W_induction hm (motive := fun z => (W c d m z).2 = m z + z.2) ?_ z
    intro a ih
    rw [W_unfold hm]
    by_cases h : c a = true
    · rw [if_pos h,ih h]
      have := hm a h
      simp only [d,m,List.length_tail] at *
      omega
    · rw [if_neg h]
      have e : a.1.val = [] := by simpa [c] using h
      simp [m,e]
  refine of_eq (PT.comp PT.snd (PT.comp hp (PT.pair raw_pt (PT.const 0)))) ?_
  intro x
  exact (spec _).trans (Nat.add_zero _)

def Runs (e : X → A) (f : X → B) : Prop := ∃ g : A → B, IsPolyTime g ∧ ∀ x, g (e x) = f x

variable {e : X → A}

namespace Runs

theorem self (e : X → A) : Runs e e := ⟨_,PT.id',fun _ => rfl⟩

theorem const (c : B) : Runs e (fun _ => c) := ⟨_,PT.const c,fun _ => rfl⟩

theorem comp {f : X → B} (h : Runs e f) {g : B → C} (hg : IsPolyTime g) :
    Runs e (fun x => g (f x)) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,PT.comp hg hp,fun x => congrArg g (he x)⟩

theorem pair {f : X → B} {g : X → C} (h : Runs e f) (k : Runs e g) :
    Runs e (fun x => (f x,g x)) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := k
  exact ⟨_,PT.pair hp hq,fun x => Prod.ext (he x) (hf x)⟩

theorem eqv {f g : X → B} (h : Runs e f) (hg : ∀ x, f x = g x) : Runs e g := by
  rw [← funext hg]; exact h

theorem branch {b : X → Bool} {f g : X → B} (hb : Runs e b) (hf : Runs e f) (hg : Runs e g) :
    Runs e (fun x => if b x then f x else g x) := by
  obtain ⟨p,hp,h₁⟩ := hb
  obtain ⟨q,hq,h₂⟩ := hf
  obtain ⟨r,hr,h₃⟩ := hg
  refine ⟨_,PT.ite hp hq hr,?_⟩
  intro x
  simp only [h₁,h₂,h₃]

variable {f g : X → ℕ}
theorem add (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x + g x) :=
  (hf.pair hg).comp arithFacts.add

theorem sub (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x - g x) :=
  (hf.pair hg).comp arithFacts.sub

theorem mul (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x * g x) :=
  (hf.pair hg).comp arithFacts.mul

theorem div (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x / g x) :=
  (hf.pair hg).comp arithFacts.div

theorem mod (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x % g x) :=
  (hf.pair hg).comp arithFacts.mod

theorem lt (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => decide (f x < g x)) :=
  (hf.pair hg).comp arithFacts.lt

theorem eq (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => decide (f x = g x)) :=
  (hf.pair hg).comp arithFacts.eq

theorem bit (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => (f x).testBit (g x)) :=
  (hf.pair hg).comp arithFacts.testBit

theorem size (hf : Runs e f) : Runs e (fun x => (f x).size) := hf.comp size_pt

theorem bin (g : Bool → Bool → Bool) {u v : X → Bool} (h : Runs e u) (k : Runs e v) :
    Runs e (fun x => g (u x) (v x)) :=
  (h.pair k).comp (bool2 g PT.fst PT.snd)

end Runs

abbrev State (A : Type) := A × ℕ × ℕ
def bound (l : ℕ) := (l+1)^2+2

def step (F : State A → ℕ) (s : State A) : State A :=
  (s.1, s.2.1 + 1, F s % 2 ^ bound (len s.1))

lemma get_bound : IsPolyTime (fun x : A => bound (len x)) := by
  have h : IsPolyTime (fun x : A => len x + 1) := PT.comp succ_pt length_pt
  have h' := PT.comp arithFacts.mul (PT.pair h h)
  have b := PT.comp arithFacts.add (PT.pair h' (PT.const 2))
  simpa only [bound,sq] using b

lemma step_pt {F : State A → ℕ} (hf : IsPolyTime F) : IsPolyTime (step F) :=
  PT.pair PT.fst (PT.pair (PT.comp succ_pt (PT.comp PT.fst PT.snd))
    (PT.comp arithFacts.lowBits (PT.pair hf (PT.comp get_bound PT.fst))))

lemma walk (F : State A → ℕ) (x : State A) (i : ℕ) :
    ((step F)^[i] x).1 = x.1 ∧ ((step F)^[i] x).2.1 = x.2.1 + i ∧
    len ((step F)^[i] x).2.2 ≤ len x.2.2 + bound (len x.1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simp only [step,ih.1,ih.2.1,true_and,Nat.add_assoc]
    apply le_trans _ (Nat.le_add_left ..)
    rw [len_nat,Nat.size_le]
    exact Nat.mod_lt _ (by positivity)

lemma iter_pt (L : A → ℕ) (hL : IsPolyTime L) (F : State A → ℕ) (hf : IsPolyTime F) :
    IsPolyTime (fun s : State A => (step F)^[min (L s.1) (len s.1) - s.2.1] s) := by
  let b x := min (L x) (len x)
  let c (s : State A) := decide (s.2.1 < b s.1)
  have hb : IsPolyTime b := by
    let h := PT.comp arithFacts.lt (PT.pair hL length_pt)
    exact of_eq (PT.ite h hL length_pt) (fun a => by
      simp only [b,decide_eq_true_eq]; split <;> omega)
  have hc : IsPolyTime c :=
    PT.comp arithFacts.lt (PT.pair (PT.comp PT.fst PT.snd) (PT.comp hb PT.fst))
  refine PT.loop c (step F) hc (step_pt hf) Polynomial.X
    (Polynomial.C 8 * (Polynomial.X + 2)^2) _ ?_
  intro x
  have hl : len x.1 ≤ len x := by
    rw [show len x = 2 * len x.1 + 1 + len x.2 from len_pair ..]
    omega
  have h1 : b x.1 ≤ len x.1 := min_le_right ..
  refine ⟨b x.1 - x.2.1, ?_, ?_, ?_, ?_,rfl⟩
  · rw [Polynomial.eval_X]
    exact le_trans (Nat.sub_le _ _) (h1.trans hl)
  · intro i hi
    obtain ⟨hfst,hidx,hval⟩ := walk F x i
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    change len ((step F)^[i] x) ≤ 8 * (len x + 2)^2
    let y := (step F)^[i] x
    have hlen (s : State A) :
        len s = 2 * len s.1 + 1 + (2 * Nat.size s.2.1 + 1 + len s.2.2) := by
      rcases s with ⟨u,v,w⟩
      simp only [len_pair,len_nat]
    have hidx' : Nat.size (x.2.1+i) ≤ Nat.size x.2.1 + i := by
      clear hi hfst hidx hval y
      induction i with
      | zero => simp
      | succ i ih =>
        have he := size_le_succ (show x.2.1+i+1 ≤ 2*(x.2.1+i)+1 by omega)
        change Nat.size (x.2.1+i+1) ≤ Nat.size x.2.1 + i + 1
        omega
    have ha : i ≤ len x := by omega
    have hh := hlen x
    rw [hlen,hfst,hidx]
    have hh' : bound (len x.1) ≤ (len x+1)^2+2 := by unfold bound; gcongr
    have hx : 2*len x.1 + 1 + (2*(x.2.1+i).size + 1 + len ((step F)^[i] x).2.2) ≤
        3*len x + ((len x+1)^2+2) := by omega
    exact hx.trans (by nlinarith)
  · intro i hi
    have h := walk F x i
    simp only [c,h.1,h.2.1,decide_eq_true_eq]
    omega
  · have h := walk F x (b x.1 - x.2.1)
    simp only [c,h.1,h.2.1,decide_eq_false_iff_not]
    omega

abbrev Domain (N : X → ℕ) := Σ x, Fin (N x)
def extend (e : X → A) (N : X → ℕ) (f : X → ℕ → ℕ) (t : Domain N) : State A :=
  (e t.1, t.2.val, f t.1 t.2.val)

variable {N : X → ℕ} {F : X → ℕ → ℕ}

lemma Runs.up {f : X → B} (h : Runs e f) (N : X → ℕ) (F : X → ℕ → ℕ) :
    Runs (extend e N F) (fun t => f t.1) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,PT.comp hp PT.fst,fun t => he _⟩

lemma axis : Runs (extend e N F) (fun t => t.2.val) := ⟨_,PT.comp PT.fst PT.snd,fun _ => rfl⟩
lemma acc : Runs (extend e N F) (fun t => F t.1 t.2.val) := ⟨_,PT.comp PT.snd PT.snd,fun _ => rfl⟩

lemma extlen (e : X → A) (N : X → ℕ) (F : X → ℕ → ℕ) (t : Domain N) :
    len (e t.1) ≤ len (extend e N F t) := by
  simp only [extend,len_pair]
  omega

lemma Runs.loop {f : X → ℕ → ℕ} (hN : Runs e N) (h : ∀ x, N x ≤ len (e x))
    (h0 : Runs e (fun x => f x 0))
    (hs : Runs (extend e N f) (fun t => f t.1 (t.2.val+1)))
    (hb : ∀ x i, i < N x → f x (i+1) < 2^bound (len (e x))) :
    Runs e (fun x => f x (N x)) := by
  obtain ⟨l,hl,hL⟩ := hN
  obtain ⟨a,ha,hh⟩ := h0
  obtain ⟨p,hp,he⟩ := hs
  have hi := PT.comp (iter_pt l hl p hp) (PT.pair PT.id' (PT.pair (PT.const 0) ha))
  refine ⟨_,PT.comp PT.snd (PT.comp PT.snd hi),?_⟩
  intro x
  have key (i : ℕ) (hi : i ≤ N x) :
      (step p)^[i] (e x,0,a (e x)) = (e x,i,f x i) := by
    induction i with
    | zero => simp [hh]
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      have eq : p (e x,i,f x i) = f x (i+1) := he ⟨x,i,hi⟩
      simp only [step,eq,Nat.mod_eq_of_lt (hb x i hi)]
  change ((step p)^[min (l (e x)) (len (e x)) - 0] (e x,0,a (e x))).2.2 = f x (N x)
  rw [hL,min_eq_left (h x),Nat.sub_zero,key _ le_rfl]

def index (e : X → A) (N : X → ℕ) (t : Domain N) := (e t.1,t.2.val)
lemma Runs.weaken {f : X → B} (h : Runs e f) (N : X → ℕ) :
    Runs (index e N) (fun t => f t.1) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,PT.comp hp PT.fst,fun t => he _⟩

lemma ix : Runs (index e N) (fun t => t.2.val) := ⟨_,PT.snd,fun _ => rfl⟩

lemma indlen (e : X → A) (N : X → ℕ) (t : Domain N) :
    len (e t.1) ≤ len (index e N t) := by
  simp only [index,len_pair]
  omega

lemma Runs.extendIndex {f : Domain N → B} (h : Runs (index e N) f) (F : X → ℕ → ℕ) :
    Runs (extend e N F) f := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,PT.comp hp (PT.pair PT.fst (PT.comp PT.fst PT.snd)),fun t => he _⟩

lemma bound_large (n : ℕ) : n^2 + 2*n + 2 ≤ bound n := by unfold bound; nlinarith

lemma bound_two (n : ℕ) : 2^(2*n) < 2^bound n := by
  exact Nat.pow_lt_pow_right (by decide) (by have := bound_large n; omega)

lemma bound_self (n : ℕ) : n < 2^bound n :=
  (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_right (by decide)
    (by have := bound_large n; omega))

lemma Runs.pow {a : X → ℕ} (ha : Runs e a) (hn : Runs e N)
    (h : ∀ x, N x ≤ len (e x)) (h' : ∀ x, a x ≤ 2^len (e x)) :
    Runs e (fun x => a x ^ N x) := by
  apply Runs.loop (f := fun x i => a x ^ i) hn h
  · simp only [pow_zero]; exact const _
  · simp only [pow_succ]
    exact (acc (F := fun x i => a x ^ i)).mul (ha.up _ _)
  · intro x i hi
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (h' x) (i+1))
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    have he := Nat.mul_le_mul_left (len (e x)) (show i+1 ≤ len (e x) by have := h x; omega)
    have := bound_large (len (e x))
    rw [sq] at this
    omega

lemma Runs.two (hn : Runs e N) (h : ∀ x, N x ≤ len (e x)) (hp : ∀ x, 0 < len (e x)) :
    Runs e (fun x => 2^N x) :=
  (Runs.const 2).pow hn h (fun x => Nat.pow_le_pow_right (by decide : 0 < 2) (hp x))

lemma Runs.sum (hn : Runs e N) (h : ∀ x, N x ≤ len (e x))
    {g : X → ℕ → ℕ} (hg : Runs (index e N) (fun t => g t.1 t.2.val))
    (hb : ∀ x i, i < N x → g x i ≤ 2^len (e x)) :
    Runs e (fun x => ∑ i ∈ range (N x), g x i) := by
  let f (x : X) (j : ℕ) := ∑ i ∈ range j, g x i
  apply Runs.loop (f := f) hn h
  · simpa [f] using const (e := e) (0:ℕ)
  · refine ((acc (F := f)).add (hg.extendIndex f)).eqv ?_
    intro t
    exact (sum_range_succ _ _).symm
  · intro x i hi
    have h' := h x
    calc
      _ ≤ ∑ _j ∈ range (i+1), 2^len (e x) :=
        sum_le_sum (fun j hj => hb x j (by have := mem_range.mp hj; omega))
      _ = (i+1) * 2^len (e x) := by simp
      _ ≤ 2^len (e x) * 2^len (e x) :=
        Nat.mul_le_mul_right _ (by have := Nat.lt_two_pow_self (n := len (e x)); omega)
      _ < _ := by rw [← pow_add,← two_mul]; exact bound_two _

lemma Runs.find (hn : Runs e N) (h : ∀ x, N x ≤ len (e x))
    {v : X → ℕ} (hv : ∀ x, v x ≤ N x) {g : X → ℕ → Prop} [∀ x, DecidablePred (g x)]
    (hg : Runs (index e N) (fun t => decide (g t.1 t.2.val)))
    (hmin : ∀ x i, i < N x → i ≤ v x → (g x i ↔ v x = i)) : Runs e v := by
  let f (x : X) (j : ℕ) := min (v x) j
  suffices Runs e (fun x => f x (N x)) from this.eqv (fun x => min_eq_left (hv x))
  apply Runs.loop (f := f) hn h
  · simpa [f] using const (e := e) (0:ℕ)
  · have a := acc (e := e) (N := N) (F := f)
    have b := axis (e := e) (N := N) (F := f)
    refine ((a.lt b).branch a ((hg.extendIndex f).branch a (b.add (const 1)))).eqv ?_
    rintro ⟨x,i⟩
    simp only [f,decide_eq_true_eq]
    by_cases hi : i.val ≤ v x
    · simp only [hmin _ _ i.isLt hi]
      split_ifs <;> omega
    · split_ifs <;> omega
  · intro x i hi
    exact lt_of_le_of_lt ((min_le_left _ _).trans ((hv x).trans (h x))) (bound_self _)

end CohenPT
end


end Mod_Toolkit

section Mod_BinField

section

open scoped BigOperators
open Finset

namespace Erdos78CZ16

structure FinDist (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_eq_one : ∑ x : α, prob x = 1

namespace FinDist

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

noncomputable def uniform [DecidableEq α] (S : Finset α) (hS : S.Nonempty) : FinDist α where
  prob x := if x ∈ S then (1 : ℝ) / S.card else 0
  nonneg x := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
    field_simp [hpos]

noncomputable def univUniform [Nonempty α] : FinDist α where
  prob _ := (1 : ℝ) / Fintype.card α
  nonneg _ := by positivity
  sum_eq_one := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hpos]

noncomputable def map [DecidableEq β] (μ : FinDist α) (f : α → β) : FinDist β where
  prob y := ∑ x : α with f x = y, μ.prob x
  nonneg y := Finset.sum_nonneg (fun x _ => μ.nonneg x)
  sum_eq_one := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (fun _ _ => Finset.mem_univ _) (f := μ.prob)
    rw [h, μ.sum_eq_one]

noncomputable def prod (μ : FinDist α) (ν : FinDist β) : FinDist (α × β) where
  prob p := μ.prob p.1 * ν.prob p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one, μ.sum_eq_one]

noncomputable def event (μ : FinDist α) (E : α → Prop) [DecidablePred E] : ℝ :=
  ∑ x : α with E x, μ.prob x

lemma event_map [DecidableEq β] (μ : FinDist α) (f : α → β)
    (E : β → Prop) [DecidablePred E] :
    (μ.map f).event E = μ.event (fun x => E (f x)) := by
  unfold event map
  rw [Finset.sum_filter, Finset.sum_filter]
  simp_rw [Finset.sum_filter]
  have h1 : ∑ y : β, (if E y then ∑ x : α, if f x = y then μ.prob x else 0 else 0) =
      ∑ y : β, ∑ x : α, if E y ∧ f x = y then μ.prob x else 0 := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs with hEy
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [hEy]
    · simp [hEy]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hEx : E (f x)
  · rw [Finset.sum_eq_single (f x)]
    · simp [hEx]
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hEx, ↓reduceIte]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    split_ifs with h
    · exact absurd (h.2 ▸ h.1) hEx
    · rfl

noncomputable def tvd (μ ν : FinDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |μ.prob x - ν.prob x|

lemma tvd_nonneg (μ ν : FinDist α) : 0 ≤ tvd μ ν := by
  unfold tvd
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun x _ => abs_nonneg _))

lemma tvd_symm (μ ν : FinDist α) : tvd μ ν = tvd ν μ := by
  unfold tvd
  congr 1
  exact Finset.sum_congr rfl (fun x _ => abs_sub_comm _ _)

lemma tvd_triangle (μ ν ρ : FinDist α) : tvd μ ρ ≤ tvd μ ν + tvd ν ρ := by
  unfold tvd
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun x _ => abs_sub_le (μ.prob x) (ν.prob x) (ρ.prob x))

lemma abs_event_sub_le_tvd (μ ν : FinDist α) (E : α → Prop) [DecidablePred E] :
    |μ.event E - ν.event E| ≤ tvd μ ν := by
  classical
  unfold event tvd
  have hsum0 : ∑ x : α, (μ.prob x - ν.prob x) = 0 := by
    rw [Finset.sum_sub_distrib, μ.sum_eq_one, ν.sum_eq_one, sub_self]
  set S : Finset α := Finset.univ.filter E
  have hsplit : ∑ x ∈ S, (μ.prob x - ν.prob x) + ∑ x ∈ Sᶜ, (μ.prob x - ν.prob x) = 0 := by
    rw [Finset.sum_add_sum_compl, hsum0]
  have h1 : |∑ x ∈ S, (μ.prob x - ν.prob x)| ≤ ∑ x ∈ S, |μ.prob x - ν.prob x| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ x ∈ S, (μ.prob x - ν.prob x)| ≤ ∑ x ∈ Sᶜ, |μ.prob x - ν.prob x| := by
    have heq : ∑ x ∈ S, (μ.prob x - ν.prob x) = -(∑ x ∈ Sᶜ, (μ.prob x - ν.prob x)) := by
      linarith
    rw [heq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : ∑ x ∈ S, |μ.prob x - ν.prob x| + ∑ x ∈ Sᶜ, |μ.prob x - ν.prob x| =
      ∑ x : α, |μ.prob x - ν.prob x| := Finset.sum_add_sum_compl S _
  rw [← Finset.sum_sub_distrib]
  linarith

lemma tvd_map_le [DecidableEq β] (μ ν : FinDist α) (f : α → β) :
    tvd (μ.map f) (ν.map f) ≤ tvd μ ν := by
  unfold tvd map
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ∑ y : β, |(∑ x : α with f x = y, μ.prob x) - (∑ x : α with f x = y, ν.prob x)|
      = ∑ y : β, |∑ x : α with f x = y, (μ.prob x - ν.prob x)| := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ y : β, ∑ x : α with f x = y, |μ.prob x - ν.prob x| :=
          Finset.sum_le_sum (fun y _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ x : α, |μ.prob x - ν.prob x| :=
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := f) (fun _ _ => Finset.mem_univ _) (f := fun x => |μ.prob x - ν.prob x|)

lemma tvd_prod_le (μ₁ μ₂ : FinDist α) (ν₁ ν₂ : FinDist β) :
    tvd (μ₁.prod ν₁) (μ₂.prod ν₂) ≤ tvd μ₁ μ₂ + tvd ν₁ ν₂ := by
  unfold tvd prod
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Fintype.sum_prod_type]
  calc
    ∑ x : α, ∑ y : β, |μ₁.prob x * ν₁.prob y - μ₂.prob x * ν₂.prob y|
      ≤ ∑ x : α, ∑ y : β,
          (|μ₁.prob x - μ₂.prob x| * ν₁.prob y + μ₂.prob x * |ν₁.prob y - ν₂.prob y|) := by
        refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
        have hdecomp : μ₁.prob x * ν₁.prob y - μ₂.prob x * ν₂.prob y =
            (μ₁.prob x - μ₂.prob x) * ν₁.prob y + μ₂.prob x * (ν₁.prob y - ν₂.prob y) := by ring
        rw [hdecomp]
        calc
          |(μ₁.prob x - μ₂.prob x) * ν₁.prob y + μ₂.prob x * (ν₁.prob y - ν₂.prob y)|
            ≤ |(μ₁.prob x - μ₂.prob x) * ν₁.prob y| + |μ₂.prob x * (ν₁.prob y - ν₂.prob y)| :=
              abs_add_le _ _
          _ = |μ₁.prob x - μ₂.prob x| * ν₁.prob y + μ₂.prob x * |ν₁.prob y - ν₂.prob y| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (ν₁.nonneg y), abs_of_nonneg (μ₂.nonneg x)]
    _ = (∑ x : α, |μ₁.prob x - μ₂.prob x|) * (∑ y : β, ν₁.prob y) +
        (∑ x : α, μ₂.prob x) * (∑ y : β, |ν₁.prob y - ν₂.prob y|) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ x : α, |μ₁.prob x - μ₂.prob x| + ∑ y : β, |ν₁.prob y - ν₂.prob y| := by
        rw [ν₁.sum_eq_one, μ₂.sum_eq_one, mul_one, one_mul]

def HasMinEntropy (μ : FinDist α) (k : ℝ) : Prop :=
  ∀ x : α, μ.prob x ≤ (2 : ℝ) ^ (-k)

end FinDist
end Erdos78CZ16
end

section

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section LeftoverHash

variable {Seed α β : Type*} [Fintype Seed] [Fintype α] [Fintype β]
variable [Nonempty Seed] [Nonempty β] [DecidableEq Seed] [DecidableEq β]

def IsUniversalHash (h : Seed → α → β) : Prop :=
  ∀ x₁ x₂ : α, x₁ ≠ x₂ →
    ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) / (Fintype.card Seed : ℝ) ≤
      (1 : ℝ) / (Fintype.card β : ℝ)

lemma sum_sq_prob_le_of_minEntropy (μ : FinDist α) (k : ℝ) (hk : μ.HasMinEntropy k) :
    ∑ x : α, (μ.prob x) ^ 2 ≤ (2 : ℝ) ^ (-k) := by
  calc
    ∑ x : α, (μ.prob x) ^ 2
      = ∑ x : α, μ.prob x * μ.prob x := by
          refine Finset.sum_congr rfl (fun x _ => sq (μ.prob x))
    _ ≤ ∑ x : α, μ.prob x * (2 : ℝ) ^ (-k) := by
          refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hk x) (μ.nonneg x))
    _ = (∑ x : α, μ.prob x) * (2 : ℝ) ^ (-k) := by rw [← Finset.sum_mul]
    _ = (2 : ℝ) ^ (-k) := by rw [μ.sum_eq_one, one_mul]

noncomputable def strongExtDist (μ : FinDist α) (h : Seed → α → β) : FinDist (Seed × β) :=
  (FinDist.univUniform (α := Seed)).prod μ |>.map (fun p => (p.1, h p.1 p.2))

omit [Nonempty β] in
lemma strongExtDist_prob (μ : FinDist α) (h : Seed → α → β) (s : Seed) (y : β) :
    (strongExtDist μ h).prob (s, y) =
      ((1 : ℝ) / Fintype.card Seed) * ∑ x : α with h s x = y, μ.prob x := by
  unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform
  dsimp only
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hxy : h s x = y <;> simp [hxy]
  · intro s' _ hs'
    refine Finset.sum_eq_zero (fun x _ => ?_)
    simp [hs']
  · intro hmem; exact absurd (Finset.mem_univ s) hmem

end LeftoverHash

end Erdos78CZ16
end

section

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section AlmostUniversalLHL

variable {Seed α β : Type*} [Fintype Seed] [Fintype α] [Fintype β]
variable [Nonempty Seed] [Nonempty β] [DecidableEq Seed] [DecidableEq β]

def IsAlmostUniversalHash (h : Seed → α → β) (δ : ℝ) : Prop :=
  ∀ x₁ x₂ : α, x₁ ≠ x₂ →
    ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) / (Fintype.card Seed : ℝ) ≤
      (1 : ℝ) / (Fintype.card β : ℝ) + δ

lemma l2_dist_almostUniversal_le (μ : FinDist α) (h : Seed → α → β) (k δ : ℝ)
    (hδ : 0 ≤ δ)
    (huniv : IsAlmostUniversalHash h δ) (hk : μ.HasMinEntropy k) :
    ∑ p : Seed × β,
      ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 ≤
      ((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ) := by
  classical
  set S_card : ℝ := (Fintype.card Seed : ℝ)
  set B_card : ℝ := (Fintype.card β : ℝ)
  have hS_pos : 0 < S_card := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : 0 < B_card := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_val : ∀ p : Seed × β,
      (FinDist.univUniform (α := Seed × β)).prob p = (1 : ℝ) / (S_card * B_card) := by
    intro p
    unfold FinDist.univUniform
    dsimp only
    rw [Fintype.card_prod, Nat.cast_mul]
  have hexpand : ∑ p : Seed × β,
      ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 =
      (∑ p : Seed × β, ((strongExtDist μ h).prob p) ^ 2) - (1 : ℝ) / (S_card * B_card) := by
    have h1 : ∀ p : Seed × β,
        ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 =
        ((strongExtDist μ h).prob p) ^ 2 -
          2 * ((1 : ℝ) / (S_card * B_card)) * (strongExtDist μ h).prob p +
          ((1 : ℝ) / (S_card * B_card)) ^ 2 := by
      intro p; rw [hunif_val p]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (strongExtDist μ h).sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      nsmul_eq_mul, Nat.cast_mul]
    have hSB : S_card * B_card ≠ 0 := (mul_pos hS_pos hB_pos).ne'
    field_simp [hSB]
    ring
  rw [hexpand]
  have hsq : ∑ p : Seed × β, ((strongExtDist μ h).prob p) ^ 2 =
      (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ s : Seed,
        ∑ y : β, ((strongExtDist μ h).prob (s, y)) ^ 2 =
          (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
            if h s x₁ = h s x₂ then μ.prob x₁ * μ.prob x₂ else 0 := by
      intro s
      have hr1 : ∀ y : β, ((strongExtDist μ h).prob (s, y)) ^ 2 =
          (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
            if h s x₁ = y ∧ h s x₂ = y then μ.prob x₁ * μ.prob x₂ else 0 := by
        intro y
        rw [strongExtDist_prob μ h s y, mul_pow, one_div_pow]
        congr 1
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x₁ _ => ?_)
        by_cases h1 : h s x₁ = y
        · simp only [h1, ↓reduceIte, true_and]
        · simp only [h1, ↓reduceIte, false_and, Finset.sum_const_zero]
      simp_rw [hr1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      by_cases h12 : h s x₁ = h s x₂
      · rw [if_pos h12, Finset.sum_eq_single (h s x₁)]
        · simp [h12]
        · intro y _ hy; simp [Ne.symm hy]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg h12]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        split_ifs with hcond
        · exact absurd (hcond.1.trans hcond.2.symm) h12
        · rfl
    simp_rw [hrow, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsq]
  have hbound : ∑ x₁ : α, ∑ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
      S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ) := by
    have hpt : ∀ x₁ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
        (if x₁ = x₂ then S_card * (μ.prob x₁) ^ 2 else 0) +
          (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₂) := by
      intro x₁ x₂
      by_cases heq : x₁ = x₂
      · subst heq
        simp only [↓reduceIte, Finset.filter_true, Finset.card_univ]
        have hnn : 0 ≤ (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₁) :=
          mul_nonneg (add_nonneg (div_nonneg hS_pos.le hB_pos.le) (mul_nonneg hS_pos.le hδ))
            (mul_nonneg (μ.nonneg x₁) (μ.nonneg x₁))
        rw [sq]
        change μ.prob x₁ * μ.prob x₁ * S_card ≤
          S_card * (μ.prob x₁ * μ.prob x₁) + (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₁)
        linarith
      · simp only [heq, ↓reduceIte, zero_add]
        have hu := huniv x₁ x₂ heq
        have hle : ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
            S_card / B_card + S_card * δ := by
          have h1 := (div_le_iff₀ hS_pos).mp hu
          have h2 : (1 / B_card + δ) * S_card = S_card / B_card + S_card * δ := by ring
          linarith
        have hnn : 0 ≤ μ.prob x₁ * μ.prob x₂ := mul_nonneg (μ.nonneg x₁) (μ.nonneg x₂)
        nlinarith
    calc
      ∑ x₁ : α, ∑ x₂ : α,
          μ.prob x₁ * μ.prob x₂ *
            ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ)
        ≤ ∑ x₁ : α, ∑ x₂ : α,
            ((if x₁ = x₂ then S_card * (μ.prob x₁) ^ 2 else 0) +
              (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₂)) :=
          Finset.sum_le_sum (fun x₁ _ => Finset.sum_le_sum (fun x₂ _ => hpt x₁ x₂))
      _ = (∑ x₁ : α, S_card * (μ.prob x₁) ^ 2) +
          (S_card / B_card + S_card * δ) * (∑ x₁ : α, μ.prob x₁) * (∑ x₂ : α, μ.prob x₂) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          congr 1
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      _ = S_card * (∑ x₁ : α, (μ.prob x₁) ^ 2) + (S_card / B_card + S_card * δ) := by
          rw [← Finset.mul_sum, μ.sum_eq_one, mul_one, mul_one]
      _ ≤ S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ) := by
          have := sum_sq_prob_le_of_minEntropy μ k hk
          nlinarith
  have hS_sq_pos : 0 < S_card ^ 2 := sq_pos_of_pos hS_pos
  have hmul := mul_le_mul_of_nonneg_left hbound (div_nonneg zero_le_one hS_sq_pos.le)
  have hsimp : (1 / S_card ^ 2) * (S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ)) -
      1 / (S_card * B_card) = (1 / S_card) * ((2 : ℝ) ^ (-k) + δ) := by
    have hSne : S_card ≠ 0 := hS_pos.ne'
    have hBne : B_card ≠ 0 := hB_pos.ne'
    field_simp [hSne, hBne]
    ring
  linarith

theorem almost_universal_lhl (μ : FinDist α) (h : Seed → α → β) (k δ : ℝ)
    (hδ : 0 ≤ δ) (huniv : IsAlmostUniversalHash h δ) (hk : μ.HasMinEntropy k) :
    FinDist.tvd (strongExtDist μ h) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ)) := by
  unfold FinDist.tvd
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hcs : (∑ p : Seed × β,
      |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|) ^ 2 ≤
      (Fintype.card (Seed × β) : ℝ) * ∑ p : Seed × β,
        ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 := by
    have hsq_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Seed × β))
      (fun _ => (1 : ℝ))
      (fun p => |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hsq_cs
    exact hsq_cs
  have hl2 := l2_dist_almostUniversal_le μ h k δ hδ huniv hk
  have hprod : (Fintype.card (Seed × β) : ℝ) * (((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ)) =
      (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    have hSne : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hSne]
  have hsq_le : (∑ p : Seed × β,
      |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|) ^ 2 ≤
      (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := by
    calc
      _ ≤ (Fintype.card (Seed × β) : ℝ) *
            ∑ p : Seed × β, ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 := hcs
      _ ≤ (Fintype.card (Seed × β) : ℝ) * (((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ)) :=
            mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
      _ = (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := hprod
  exact Real.le_sqrt_of_sq_le hsq_le

end AlmostUniversalLHL

end Erdos78CZ16
end

section

open Polynomial

namespace Erdos78CZ16

section LiftingTheExponentThree

lemma lte_three_step (a : ℕ) (h1 : a % 3 = 1) (h9 : a % 9 ≠ 1) :
    ∀ k : ℕ, ∃ u : ℕ, u % 3 ≠ 0 ∧ a ^ (3 ^ k) = 1 + 3 ^ (k + 1) * u := by
  intro k
  induction k with
  | zero =>
    refine ⟨a / 3, ?_, ?_⟩
    · omega
    · simp only [pow_zero, pow_one]; omega
  | succ m ih =>
    obtain ⟨u, hu3, hpow⟩ := ih
    have hexp : a ^ (3 ^ (m + 1)) = (a ^ (3 ^ m)) ^ 3 := by
      rw [pow_succ, pow_mul]
    rw [hexp, hpow]
    set B : ℕ := 3 ^ (m + 1)
    have hcalc : (1 + B * u) ^ 3 = 1 + (3 * B) * (u + B * u ^ 2 + B ^ 2 * u ^ 3 / 3) := by
      have hB3 : 3 ∣ B := ⟨3 ^ m, by simp only [B, pow_succ']⟩
      obtain ⟨b, hb⟩ := hB3
      have hdiv : B ^ 2 * u ^ 3 / 3 = 3 * b ^ 2 * u ^ 3 := by
        rw [hb]
        have : (3 * b) ^ 2 * u ^ 3 = 3 * (3 * b ^ 2 * u ^ 3) := by ring
        rw [this, Nat.mul_div_right _ (by norm_num)]
      rw [hdiv, hb]
      ring
    refine ⟨u + B * u ^ 2 + B ^ 2 * u ^ 3 / 3, ?_, ?_⟩
    · have hB3 : 3 ∣ B := ⟨3 ^ m, by simp only [B, pow_succ']⟩
      obtain ⟨b, hb⟩ := hB3
      have hdiv : B ^ 2 * u ^ 3 / 3 = 3 * b ^ 2 * u ^ 3 := by
        rw [hb]
        have : (3 * b) ^ 2 * u ^ 3 = 3 * (3 * b ^ 2 * u ^ 3) := by ring
        rw [this, Nat.mul_div_right _ (by norm_num)]
      rw [hdiv, hb]
      have h3m : u + 3 * b * u ^ 2 + 3 * b ^ 2 * u ^ 3 = u + 3 * (b * u ^ 2 + b ^ 2 * u ^ 3) := by ring
      rw [h3m, Nat.add_mul_mod_self_left]
      exact hu3
    · rw [hcalc]
      congr 1
      have : 3 * B = 3 ^ (m + 1 + 1) := by simp only [B, pow_succ']
      rw [this]

lemma two_mul_three_pow_dvd_of_dvd_pow_sub_one (p : ℕ) (hp : p % 9 = 2 ∨ p % 9 = 5)
    (k d : ℕ) (hd : 0 < d) (hdvd : 3 ^ (k + 1) ∣ (p ^ d - 1)) :
    2 * 3 ^ k ∣ d := by
  have hp_pos : 1 ≤ p := by omega
  have hp_mod3 : p % 3 = 2 := by omega
  have hp2_mod3 : p ^ 2 % 3 = 1 := by
    rw [pow_two, Nat.mul_mod, hp_mod3]
  have hp2_mod9 : p ^ 2 % 9 ≠ 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases hp with h | h <;> simp [h]
  have h2dvd : 2 ∣ d := by
    have h3 : 3 ∣ p ^ d - 1 := (pow_dvd_pow 3 (Nat.succ_pos k)).trans hdvd
    have hmod1 : p ^ d % 3 = 1 := by
      have hge1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp_pos
      omega
    have hpow_mod : p ^ d % 3 = (2 ^ d) % 3 := by
      have hcon : p ≡ 2 [MOD 3] := hp_mod3
      exact hcon.pow d
    rw [hpow_mod] at hmod1
    by_contra hodd
    have hd_mod2 : d % 2 = 1 := by omega
    have h2pow : ∀ m : ℕ, 2 ^ (2 * m + 1) % 3 = 2 := by
      intro m
      induction m with
      | zero => rfl
      | succ n ihn =>
        have : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by ring
        rw [this, Nat.mul_mod, ihn]
    have hd_eq : d = 2 * (d / 2) + 1 := by omega
    rw [hd_eq, h2pow] at hmod1
    omega
  obtain ⟨m, rfl⟩ := h2dvd
  have hm_pos : 0 < m := by omega
  suffices h3k : 3 ^ k ∣ m by
    obtain ⟨q, rfl⟩ := h3k
    exact ⟨q, by ring⟩
  have hv_bound : ∀ v r : ℕ, r % 3 ≠ 0 → 3 ^ (k + 1) ∣ ((p ^ 2) ^ (3 ^ v * r) - 1) → k ≤ v := by
    intro v r hr3 hdiv
    by_contra hlt
    push Not at hlt
    obtain ⟨u, hu3, hpow⟩ := lte_three_step (p ^ 2) hp2_mod3 hp2_mod9 v
    have hmod : ∀ n : ℕ, (1 + 3 ^ (v + 1) * u) ^ n % 3 ^ (v + 2) =
        (1 + 3 ^ (v + 1) * (u * n)) % 3 ^ (v + 2) := by
      intro n
      induction n with
      | zero => simp
      | succ j ihj =>
        rw [pow_succ, Nat.mul_mod, ihj, ← Nat.mul_mod]
        have hstep : (1 + 3 ^ (v + 1) * (u * j)) * (1 + 3 ^ (v + 1) * u) =
            (1 + 3 ^ (v + 1) * (u * (j + 1))) + 3 ^ (v + 2) * (3 ^ v * u ^ 2 * j) := by
          have : 3 ^ (v + 1) * 3 ^ (v + 1) = 3 ^ (v + 2) * 3 ^ v := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc
            (1 + 3 ^ (v + 1) * (u * j)) * (1 + 3 ^ (v + 1) * u)
              = 1 + 3 ^ (v + 1) * (u * (j + 1)) + (3 ^ (v + 1) * 3 ^ (v + 1)) * (u ^ 2 * j) := by ring
            _ = 1 + 3 ^ (v + 1) * (u * (j + 1)) + (3 ^ (v + 2) * 3 ^ v) * (u ^ 2 * j) := by rw [this]
            _ = (1 + 3 ^ (v + 1) * (u * (j + 1))) + 3 ^ (v + 2) * (3 ^ v * u ^ 2 * j) := by ring
        rw [hstep, Nat.add_mul_mod_self_left]
    have hdiv2 : 3 ^ (v + 2) ∣ ((p ^ 2) ^ (3 ^ v * r) - 1) :=
      (pow_dvd_pow 3 (by omega : v + 2 ≤ k + 1)).trans hdiv
    have hge1 : 1 ≤ (p ^ 2) ^ (3 ^ v * r) := Nat.one_le_pow _ _ (by positivity)
    have hrem1 : (p ^ 2) ^ (3 ^ v * r) % 3 ^ (v + 2) = 1 := by
      have hgt1 : 1 < 3 ^ (v + 2) := by
        have : 3 ^ 1 ≤ 3 ^ (v + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        omega
      obtain ⟨q, hq⟩ := hdiv2
      have h1 : (p ^ 2) ^ (3 ^ v * r) = 3 ^ (v + 2) * q + 1 := by omega
      rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hgt1]
    rw [pow_mul, hpow, hmod r] at hrem1
    have h3dvd : 3 ^ (v + 2) ∣ 3 ^ (v + 1) * (u * r) := by
      have hgt1 : 1 < 3 ^ (v + 2) := by
        have : 3 ^ 1 ≤ 3 ^ (v + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        omega
      rw [Nat.dvd_iff_mod_eq_zero]
      rw [Nat.add_mod, Nat.mod_eq_of_lt hgt1] at hrem1
      have hlt2 : 3 ^ (v + 1) * (u * r) % 3 ^ (v + 2) < 3 ^ (v + 2) := Nat.mod_lt _ (by positivity)
      by_cases h0 : 3 ^ (v + 1) * (u * r) % 3 ^ (v + 2) = 0
      · exact h0
      · have hle : 1 + 3 ^ (v + 1) * (u * r) % 3 ^ (v + 2) ≤ 3 ^ (v + 2) := by omega
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [Nat.mod_eq_of_lt hlt] at hrem1; omega
        · rw [heq, Nat.mod_self] at hrem1; omega
    have h3_ur : 3 ∣ u * r := by
      have hpow_eq : 3 ^ (v + 2) = 3 ^ (v + 1) * 3 := by rw [pow_succ]
      rw [hpow_eq] at h3dvd
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3 ^ (v + 1))).mp h3dvd
    have hmod_ur : (u * r) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3_ur
    rw [Nat.mul_mod] at hmod_ur
    have : u % 3 = 1 ∨ u % 3 = 2 := by omega
    have : r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases ‹u % 3 = 1 ∨ u % 3 = 2› with hu | hu <;>
    rcases ‹r % 3 = 1 ∨ r % 3 = 2› with hr | hr <;>
    simp [hu, hr] at hmod_ur
  have hfactor : ∀ n : ℕ, 0 < n → ∃ v r : ℕ, r % 3 ≠ 0 ∧ n = 3 ^ v * r := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h3 : n % 3 = 0
      · have hlt : n / 3 < n := Nat.div_lt_self hn (by norm_num)
        have hpos : 0 < n / 3 := by omega
        obtain ⟨v, r, hr3, hEq⟩ := ih (n / 3) hlt hpos
        refine ⟨v + 1, r, hr3, ?_⟩
        rw [pow_succ', mul_assoc, ← hEq]
        omega
      · exact ⟨0, n, h3, by simp⟩
  obtain ⟨v, r, hr3, rfl⟩ := hfactor m hm_pos
  have hdiv' : 3 ^ (k + 1) ∣ (p ^ 2) ^ (3 ^ v * r) - 1 := by
    rw [← pow_mul]
    exact hdvd
  have hkv : k ≤ v := hv_bound v r hr3 hdiv'
  exact (pow_dvd_pow 3 hkv).trans (dvd_mul_right (3 ^ v) r)

end LiftingTheExponentThree

section ExplicitIrreducible

noncomputable def explicitIrredPoly (p k : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ (2 * 3 ^ k) + Polynomial.X ^ (3 ^ k) + 1

lemma explicitIrredPoly_natDegree (p k : ℕ) [Fact p.Prime] :
    (explicitIrredPoly p k).natDegree = 2 * 3 ^ k := by
  unfold explicitIrredPoly
  have h1 : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree < 2 * 3 ^ k := by
    have hle : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree ≤ 3 ^ k := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    have hpos : 0 < 3 ^ k := by positivity
    omega
  have h2 : (Polynomial.X ^ (2 * 3 ^ k) : Polynomial (ZMod p)).natDegree = 2 * 3 ^ k := by simp
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h2]; exact h1), h2]

lemma explicitIrredPoly_monic (p k : ℕ) [Fact p.Prime] :
    (explicitIrredPoly p k).Monic := by
  unfold explicitIrredPoly
  have h1 : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree <
      (Polynomial.X ^ (2 * 3 ^ k) : Polynomial (ZMod p)).natDegree := by
    have hle : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree ≤ 3 ^ k := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    have hpos : 0 < 3 ^ k := by positivity
    simp only [Polynomial.natDegree_X_pow]
    omega
  rw [add_assoc]
  exact (Polynomial.monic_X_pow (2 * 3 ^ k)).add_of_left (Polynomial.degree_lt_degree h1)

theorem explicitIrredPoly_irreducible (p k : ℕ) [Fact p.Prime] (hp : p % 9 = 2 ∨ p % 9 = 5) :
    Irreducible (explicitIrredPoly p k) := by
  classical
  set E := explicitIrredPoly p k
  have hE_monic : E.Monic := explicitIrredPoly_monic p k
  have hE_deg : E.natDegree = 2 * 3 ^ k := explicitIrredPoly_natDegree p k
  have hE_ne0 : E ≠ 0 := hE_monic.ne_zero
  have hE_not_unit : ¬ IsUnit E := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hpos : 0 < 2 * 3 ^ k := by positivity
    omega
  obtain ⟨q, hq_irred, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hE_not_unit hE_ne0
  have hq_ne0 : q ≠ 0 := hq_irred.ne_zero
  have hq_deg_pos : 0 < q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    have hq_unit : IsUnit q := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have hcoeff_ne : q.coeff 0 ≠ 0 := by
        intro hc
        apply hq_ne0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]
      exact (IsUnit.mk0 _ hcoeff_ne).map Polynomial.C
    exact hq_irred.not_isUnit hq_unit
  let I : Ideal (Polynomial (ZMod p)) := Ideal.span {q}
  have hI_max : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq_irred
  let _instFieldK : Field (Polynomial (ZMod p) ⧸ I) := Ideal.Quotient.field I
  let mk : Polynomial (ZMod p) →+* (Polynomial (ZMod p) ⧸ I) := Ideal.Quotient.mk I
  let α : Polynomial (ZMod p) ⧸ I := mk Polynomial.X
  have hmkq : mk q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton q))
  have hmkE : mk E = 0 := by
    obtain ⟨g, hg⟩ := hq_dvd
    rw [hg, map_mul, hmkq, zero_mul]
  have hE_rel : α ^ (2 * 3 ^ k) + α ^ (3 ^ k) + 1 = 0 := by
    have h := hmkE
    simp only [E, explicitIrredPoly, map_add, map_pow, map_one] at h
    exact h
  have hα_pow : α ^ (3 ^ (k + 1)) = 1 := by
    have hmul : (α ^ (3 ^ k) - 1) * (α ^ (2 * 3 ^ k) + α ^ (3 ^ k) + 1) =
        α ^ (3 ^ (k + 1)) - 1 := by
      have h2 : α ^ (2 * 3 ^ k) = (α ^ (3 ^ k)) ^ 2 := by rw [← pow_mul, mul_comm]
      have h3 : α ^ (3 ^ (k + 1)) = (α ^ (3 ^ k)) ^ 3 := by rw [pow_succ, pow_mul]
      rw [h2, h3]; ring
    rw [hE_rel, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hα_ne1 : α ^ (3 ^ k) ≠ 1 := by
    intro h1
    have h2 : α ^ (2 * 3 ^ k) = 1 := by rw [mul_comm, pow_mul, h1, one_pow]
    rw [h2, h1] at hE_rel
    have h3zero : (3 : Polynomial (ZMod p) ⧸ I) = 0 := by
      have : (1 : Polynomial (ZMod p) ⧸ I) + 1 + 1 = 3 := by norm_num
      rw [← this]; exact hE_rel
    have h3zmod : mk (Polynomial.C (3 : ZMod p)) = 0 := by
      simpa only [map_ofNat] using h3zero
    have h3ne : (3 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h0)
      have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
      have hprime : p.Prime := Fact.out
      have h2le : 2 ≤ p := hprime.two_le
      have hp_eq : p = 2 ∨ p = 3 := by omega
      rcases hp_eq with rfl | rfl
      · exact absurd hdvd3 (by decide)
      · rcases hp with h | h <;> norm_num at h
    have hu : IsUnit (Polynomial.C (3 : ZMod p)) := (IsUnit.mk0 _ h3ne).map Polynomial.C
    have huK : IsUnit (mk (Polynomial.C (3 : ZMod p))) := hu.map mk
    rw [h3zmod] at huK
    exact not_isUnit_zero huK
  have hα_ne0 : α ≠ 0 := by
    intro h0
    have h1 : (0 : Polynomial (ZMod p) ⧸ I) ^ (3 ^ (k + 1)) = 0 := zero_pow (by positivity)
    rw [← h0, hα_pow] at h1
    exact one_ne_zero (h1.trans h0)
  have hord : orderOf α = 3 ^ (k + 1) := by
    have hdvd_ord : orderOf α ∣ 3 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hα_pow
    obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd_ord
    by_cases hjk : j ≤ k
    · exfalso
      apply hα_ne1
      have hdj : orderOf α ∣ 3 ^ k := by rw [hjeq]; exact pow_dvd_pow 3 hjk
      exact orderOf_dvd_iff_pow_eq_one.mp hdj
    · have : j = k + 1 := by omega
      rw [hjeq, this]
  have hq_monic_unit : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne0
  let qm : Polynomial (ZMod p) := Polynomial.C (q.leadingCoeff⁻¹) * q
  have hqm_monic : qm.Monic := by
    unfold qm
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hq_monic_unit]
  have hqm_deg : qm.natDegree = q.natDegree := by
    unfold qm
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hq_monic_unit)]
  have hI_eq : I = Ideal.span {qm} := by
    ext x
    simp only [I, Ideal.mem_span_singleton, qm]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨Polynomial.C q.leadingCoeff * g, ?_⟩
      calc
        q * g = 1 * (q * g) := (one_mul _).symm
        _ = Polynomial.C (q.leadingCoeff⁻¹ * q.leadingCoeff) * (q * g) := by
            rw [inv_mul_cancel₀ hq_monic_unit, map_one]
        _ = Polynomial.C q.leadingCoeff⁻¹ * q * (Polynomial.C q.leadingCoeff * g) := by
            rw [map_mul]; ring
    · rintro ⟨g, rfl⟩
      exact ⟨Polynomial.C q.leadingCoeff⁻¹ * g, by ring⟩
  let toQ : (Fin q.natDegree → ZMod p) → (Polynomial (ZMod p) ⧸ I) :=
    fun c => mk (∑ j : Fin q.natDegree, Polynomial.C (c j) * Polynomial.X ^ j.val)
  have htoQ_bij : Function.Bijective toQ := by
    constructor
    · intro c₁ c₂ heq
      let p₁ : Polynomial (ZMod p) := ∑ j : Fin q.natDegree, Polynomial.C (c₁ j) * Polynomial.X ^ j.val
      let p₂ : Polynomial (ZMod p) := ∑ j : Fin q.natDegree, Polynomial.C (c₂ j) * Polynomial.X ^ j.val
      have hsub0 : mk (p₁ - p₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
      have hmem : p₁ - p₂ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hsub0
      rw [Ideal.mem_span_singleton] at hmem
      have hdeg_lt : ∀ c : Fin q.natDegree → ZMod p,
          (∑ j : Fin q.natDegree, Polynomial.C (c j) * Polynomial.X ^ j.val).natDegree < q.natDegree := by
        intro c
        have hle : (∑ j : Fin q.natDegree, Polynomial.C (c j) * Polynomial.X ^ j.val).natDegree ≤
            q.natDegree - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
          calc
            (Polynomial.C (c j) * Polynomial.X ^ j.val).natDegree
              ≤ (Polynomial.C (c j)).natDegree + (Polynomial.X ^ j.val).natDegree :=
                Polynomial.natDegree_mul_le
            _ = 0 + j.val := by simp
            _ ≤ q.natDegree - 1 := by omega
        omega
      have hp_eq : p₁ = p₂ := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hmem (sub_ne_zero.mpr hne)
        have hlt := lt_of_le_of_lt (Polynomial.natDegree_sub_le p₁ p₂)
          (max_lt (hdeg_lt c₁) (hdeg_lt c₂))
        omega
      funext j
      have hc1 : p₁.coeff j.val = c₁ j := by
        unfold p₁
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro i _ hi
          have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      have hc2 : p₂.coeff j.val = c₂ j := by
        unfold p₂
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro i _ hi
          have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      rw [← hc1, ← hc2, hp_eq]
    · intro z
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      let r := f %ₘ qm
      have hr_deg : r.natDegree < q.natDegree := by
        rw [← hqm_deg]
        exact Polynomial.natDegree_modByMonic_lt f hqm_monic
          (fun h1 => by rw [h1, Polynomial.natDegree_one] at hqm_deg; omega)
      refine ⟨fun j => r.coeff j.val, ?_⟩
      have hr_eq : ∑ j : Fin q.natDegree, Polynomial.C (r.coeff j.val) * Polynomial.X ^ j.val = r := by
        ext n
        rw [Polynomial.finsetSum_coeff]
        by_cases hn : n < q.natDegree
        · rw [Finset.sum_eq_single ⟨n, hn⟩]
          · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · intro j _ hj
            have hne : n ≠ j.val := fun h => hj (Fin.ext h.symm)
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_eq_zero]
          · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
          · intro j _
            have hne : n ≠ j.val := by omega
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      dsimp only [toQ]
      rw [hr_eq]
      have hdiff : f - r ∈ I := by
        rw [hI_eq, Ideal.mem_span_singleton]
        have hdiv := Polynomial.modByMonic_add_div f qm
        refine ⟨f /ₘ qm, ?_⟩
        calc
          f - r = (r + qm * (f /ₘ qm)) - r := by rw [hdiv]
          _ = qm * (f /ₘ qm) := by ring
      have hsub0 : mk (f - r) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdiff
      rw [map_sub] at hsub0
      exact (sub_eq_zero.mp hsub0).symm
  let _instFintypeK : Fintype (Polynomial (ZMod p) ⧸ I) := Fintype.ofBijective toQ htoQ_bij
  have hcardK : Fintype.card (Polynomial (ZMod p) ⧸ I) = p ^ q.natDegree := by
    rw [← Fintype.card_of_bijective htoQ_bij]
    simp [ZMod.card]
  have hflt : α ^ (p ^ q.natDegree - 1) = 1 := by
    let u : (Polynomial (ZMod p) ⧸ I)ˣ := Units.mk0 α hα_ne0
    have hu_pow : u ^ (Fintype.card (Polynomial (ZMod p) ⧸ I)ˣ) = 1 := pow_card_eq_one
    have hcard_units : Fintype.card (Polynomial (ZMod p) ⧸ I)ˣ = p ^ q.natDegree - 1 := by
      rw [Fintype.card_units, hcardK]
    rw [hcard_units] at hu_pow
    exact congrArg Units.val hu_pow
  have hdvd_flt : 3 ^ (k + 1) ∣ p ^ q.natDegree - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hflt
  have h23dvd : 2 * 3 ^ k ∣ q.natDegree :=
    two_mul_three_pow_dvd_of_dvd_pow_sub_one p hp k q.natDegree hq_deg_pos hdvd_flt
  have hq_ge : E.natDegree ≤ q.natDegree := by
    rw [hE_deg]
    exact Nat.le_of_dvd hq_deg_pos h23dvd
  obtain ⟨g, hg⟩ := hq_dvd
  have hg_ne0 : g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg; exact hE_ne0 hg
  have hdeg_add : E.natDegree = q.natDegree + g.natDegree := by
    rw [hg, Polynomial.natDegree_mul hq_ne0 hg_ne0]
  have hg_deg0 : g.natDegree = 0 := by omega
  have hg_unit : IsUnit g := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0]
    have hcoeff_ne : g.coeff 0 ≠ 0 := by
      intro hc; apply hg_ne0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0, hc, map_zero]
    exact (IsUnit.mk0 _ hcoeff_ne).map Polynomial.C
  exact (Associated.irreducible ⟨hg_unit.unit, by simp [← hg]⟩ hq_irred)

end ExplicitIrreducible

end Erdos78CZ16
end

section

open scoped BigOperators
open Finset Polynomial

namespace Erdos78CZ16

section FieldTruncPolyAffine

variable {F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype Y] [Nonempty Y] [DecidableEq Y]

def fieldPolyEval {d : ℕ} (x : Fin (d + 1) → F) (r : F) : F :=
  ∑ i : Fin (d + 1), x i * r ^ i.val

noncomputable def fieldCoeffPoly {d : ℕ} (x : Fin (d + 1) → F) : Polynomial F :=
  ∑ i : Fin (d + 1), Polynomial.C (x i) * Polynomial.X ^ i.val

lemma fieldCoeffPoly_eval {d : ℕ} (x : Fin (d + 1) → F) (r : F) :
    (fieldCoeffPoly x).eval r = fieldPolyEval x r := by
  unfold fieldCoeffPoly fieldPolyEval
  simp [Polynomial.eval_finsetSum]

lemma fieldCoeffPoly_natDegree_le {d : ℕ} (x : Fin (d + 1) → F) :
    (fieldCoeffPoly x).natDegree ≤ d := by
  unfold fieldCoeffPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun i _ => ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  omega

lemma fieldCoeffPoly_coeff {d : ℕ} (x : Fin (d + 1) → F) (i : Fin (d + 1)) :
    (fieldCoeffPoly x).coeff i.val = x i := by
  unfold fieldCoeffPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hji
    have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hm; exact absurd (Finset.mem_univ i) hm

theorem fieldPolyEval_collision_card_le {d : ℕ} (x y : Fin (d + 1) → F) (hxy : x ≠ y) :
    (Finset.univ.filter (fun r : F => fieldPolyEval x r = fieldPolyEval y r)).card ≤ d := by
  let P : Polynomial F := fieldCoeffPoly x - fieldCoeffPoly y
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hxy; funext i
    have hc := congrArg (fun q : Polynomial F => q.coeff i.val) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_zero, fieldCoeffPoly_coeff] at hc
    exact sub_eq_zero.mp hc
  have hP_deg : P.natDegree ≤ d :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (fieldCoeffPoly_natDegree_le x) (fieldCoeffPoly_natDegree_le y))
  have hsub : Finset.univ.filter (fun r : F => fieldPolyEval x r = fieldPolyEval y r) ⊆ P.roots.toFinset := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, fieldCoeffPoly_eval, hr.2, sub_self]
  calc
    (Finset.univ.filter (fun r : F => fieldPolyEval x r = fieldPolyEval y r)).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ d := hP_deg

theorem fieldAffineTrunc_isUniversal (proj : F → Y) (m : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card = m) :
    IsUniversalHash (fun (ab : F × F) (u : F) => proj (ab.1 * u + ab.2)) := by
  intro u₁ u₂ hne
  have hF_card : Fintype.card F = Fintype.card Y * m := by
    have h1 : Fintype.card F = ∑ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [h1]
    simp_rw [hfib]
    simp [Finset.sum_const, nsmul_eq_mul]
  let e : F × F ≃ F × F :=
    { toFun := fun ⟨a, b⟩ => (a * u₁ + b, a * u₂ + b)
      invFun := fun ⟨z₁, z₂⟩ => ((z₁ - z₂) * (u₁ - u₂)⁻¹, z₁ - (z₁ - z₂) * (u₁ - u₂)⁻¹ * u₁)
      left_inv := fun ⟨a, b⟩ => by
        have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
        ext <;> dsimp only
        · rw [show a * u₁ + b - (a * u₂ + b) = a * (u₁ - u₂) by ring, mul_assoc,
            mul_inv_cancel₀ hsub, mul_one]
        · rw [show a * u₁ + b - (a * u₂ + b) = a * (u₁ - u₂) by ring,
            show a * (u₁ - u₂) * (u₁ - u₂)⁻¹ * u₁ = a * ((u₁ - u₂) * (u₁ - u₂)⁻¹) * u₁ by ring,
            mul_inv_cancel₀ hsub, mul_one]
          ring
      right_inv := fun ⟨z₁, z₂⟩ => by
        have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
        ext <;> dsimp only
        · ring
        · have h1 : (z₁ - z₂) * (u₁ - u₂)⁻¹ * u₂ + (z₁ - (z₁ - z₂) * (u₁ - u₂)⁻¹ * u₁) =
              z₁ - (z₁ - z₂) * ((u₁ - u₂)⁻¹ * (u₁ - u₂)) := by ring
          rw [h1, inv_mul_cancel₀ hsub, mul_one]; ring }
  have hcoll_card : (Finset.univ.filter (fun ab : F × F =>
      proj (ab.1 * u₁ + ab.2) = proj (ab.1 * u₂ + ab.2))).card = Fintype.card Y * (m * m) := by
    have hbij : (Finset.univ.filter (fun ab : F × F =>
        proj (ab.1 * u₁ + ab.2) = proj (ab.1 * u₂ + ab.2))).card =
        (Finset.univ.filter (fun zz : F × F => proj zz.1 = proj zz.2)).card := by
      refine Finset.card_bij (fun ab _ => e ab) ?_ ?_ ?_
      · intro ab hab
        rw [Finset.mem_filter] at hab ⊢
        exact ⟨Finset.mem_univ _, hab.2⟩
      · intro ab₁ _ ab₂ _ heq; exact e.injective heq
      · intro zz hzz
        rw [Finset.mem_filter] at hzz
        refine ⟨e.symm zz, ?_, e.apply_symm_apply zz⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := congrArg Prod.fst (e.apply_symm_apply zz)
        have h2 := congrArg Prod.snd (e.apply_symm_apply zz)
        dsimp only [e, Equiv.coe_fn_mk] at h1 h2
        rw [h1, h2]; exact hzz.2
    rw [hbij]
    have hpart : (Finset.univ.filter (fun zz : F × F => proj zz.1 = proj zz.2)).card =
        ∑ y : Y, (Finset.univ.filter (fun zz : F × F => proj zz.1 = y ∧ proj zz.2 = y)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := fun zz : F × F => proj zz.1)
        (s := Finset.univ.filter (fun zz : F × F => proj zz.1 = proj zz.2))
        (t := (Finset.univ : Finset Y)) (fun _ _ => Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      congr 1; ext zz; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h12, h1y⟩; exact ⟨h1y, h12.symm.trans h1y⟩
      · rintro ⟨h1y, h2y⟩; exact ⟨h1y.trans h2y.symm, h1y⟩
    rw [hpart]
    have hprod_card : ∀ y : Y,
        (Finset.univ.filter (fun zz : F × F => proj zz.1 = y ∧ proj zz.2 = y)).card = m * m := by
      intro y
      have heq : Finset.univ.filter (fun zz : F × F => proj zz.1 = y ∧ proj zz.2 = y) =
          (Finset.univ.filter (fun z : F => proj z = y)) ×ˢ
          (Finset.univ.filter (fun z : F => proj z = y)) := by
        ext ⟨z₁, z₂⟩; simp
      rw [heq, Finset.card_product, hfib y]
    simp_rw [hprod_card]
    simp [Finset.sum_const, nsmul_eq_mul]
  dsimp only
  rw [hcoll_card, Fintype.card_prod, hF_card]
  have hY_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm_ne : (m : ℝ) ≠ 0 := by
    intro hm0
    have hm0_nat : m = 0 := Nat.cast_eq_zero.mp hm0
    rw [hm0_nat, mul_zero] at hF_card
    exact Fintype.card_ne_zero hF_card
  push_cast
  field_simp [hY_ne, hm_ne]
  exact le_rfl

def fieldTruncPolyAffineExt {d : ℕ} (proj : F → Y)
    (s : F × (F × F)) (x : Fin (d + 1) → F) : Y :=
  proj (s.2.1 * fieldPolyEval x s.1 + s.2.2)

theorem fieldTruncPolyAffineExt_isAlmostUniversal {d : ℕ} (proj : F → Y) (m : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card = m) :
    IsAlmostUniversalHash (fieldTruncPolyAffineExt (d := d) proj)
      ((d : ℝ) / (Fintype.card F : ℝ)) := by
  have huniv := fieldAffineTrunc_isUniversal proj m hfib
  intro x₁ x₂ hne
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : (0 : ℝ) < (Fintype.card (F × F) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlhs_eq :
      ((Finset.univ.filter (fun s : F × (F × F) =>
          fieldTruncPolyAffineExt proj s x₁ = fieldTruncPolyAffineExt proj s x₂)).card : ℝ) /
        (Fintype.card (F × (F × F)) : ℝ) =
      ∑ r : F, ∑ ab : F × F,
        if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
        then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0 := by
    rw [← mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  rw [hlhs_eq]
  have hsplit : ∀ r : F,
      (∑ ab : F × F, if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
        then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0) ≤
      (if fieldPolyEval x₁ r = fieldPolyEval x₂ r then (1 : ℝ) / (Fintype.card F : ℝ)
        else (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) := by
    intro r
    have hcard_prod : (Fintype.card (F × (F × F)) : ℝ) =
        (Fintype.card F : ℝ) * (Fintype.card (F × F) : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
    by_cases hcol : fieldPolyEval x₁ r = fieldPolyEval x₂ r
    · simp only [hcol, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_prod]
      field_simp [hF_pos.ne', hS_pos.ne']
      exact le_rfl
    · simp only [hcol, ↓reduceIte]
      have h2 := huniv (fieldPolyEval x₁ r) (fieldPolyEval x₂ r) hcol
      have h2_sum : (∑ ab : F × F,
          if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
          then (1 : ℝ) / (Fintype.card (F × F) : ℝ) else 0) ≤ (1 : ℝ) / (Fintype.card Y : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        exact h2
      have hfactor : (∑ ab : F × F,
          if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
          then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0) =
          (1 : ℝ) / (Fintype.card F : ℝ) *
          (∑ ab : F × F,
            if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
            then (1 : ℝ) / (Fintype.card (F × F) : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ab _ => ?_)
        split_ifs
        · rw [hcard_prod]; ring
        · ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left h2_sum (by positivity)
  calc
    ∑ r : F, ∑ ab : F × F,
        (if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
         then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0)
      ≤ ∑ r : F, (if fieldPolyEval x₁ r = fieldPolyEval x₂ r then (1 : ℝ) / (Fintype.card F : ℝ)
          else (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) :=
        Finset.sum_le_sum (fun r _ => hsplit r)
    _ ≤ ∑ r : F, ((if fieldPolyEval x₁ r = fieldPolyEval x₂ r then (1 : ℝ) / (Fintype.card F : ℝ) else 0) +
          (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        have hnn : (0 : ℝ) ≤ (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ)) := by positivity
        split_ifs <;> linarith
    _ = ((Finset.univ.filter (fun r : F => fieldPolyEval x₁ r = fieldPolyEval x₂ r)).card : ℝ) /
          (Fintype.card F : ℝ) + (1 : ℝ) / (Fintype.card Y : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h1 : (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) =
            (1 : ℝ) / (Fintype.card Y : ℝ) := by
          field_simp [hF_pos.ne']
        rw [h1, mul_one_div]
    _ ≤ (1 : ℝ) / (Fintype.card Y : ℝ) + (d : ℝ) / (Fintype.card F : ℝ) := by
        have hdeg : ((Finset.univ.filter (fun r : F => fieldPolyEval x₁ r = fieldPolyEval x₂ r)).card : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast fieldPolyEval_collision_card_le x₁ x₂ hne
        have hdiv := div_le_div_of_nonneg_right hdeg hF_pos.le
        linarith

theorem fieldTruncPolyAffineExt_strongExt {d : ℕ} (proj : F → Y) (m : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card = m)
    (μ : FinDist (Fin (d + 1) → F)) (k : ℝ) (hk : μ.HasMinEntropy k) :
    FinDist.tvd (strongExtDist μ (fieldTruncPolyAffineExt (d := d) proj)) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Y : ℝ) * ((2 : ℝ) ^ (-k) + (d : ℝ) / (Fintype.card F : ℝ))) :=
  almost_universal_lhl μ (fieldTruncPolyAffineExt proj) k ((d : ℝ) / (Fintype.card F : ℝ))
    (by positivity) (fieldTruncPolyAffineExt_isAlmostUniversal proj m hfib) hk

end FieldTruncPolyAffine

section DeficientSeedStrongExt

theorem strongExt_deficient_seed_tvd {S X Y : Type*}
    [Fintype S] [Fintype X] [Fintype Y] [Nonempty S] [Nonempty Y]
    [DecidableEq S] [DecidableEq Y]
    (μ_S : FinDist S) (μ_X : FinDist X) (Ext : S → X → Y) (C_def : ℝ)
    (hdef : ∀ s : S, μ_S.prob s ≤ C_def / (Fintype.card S : ℝ)) :
    FinDist.tvd ((μ_S.prod μ_X).map (fun p => (p.1, Ext p.1 p.2)))
      (μ_S.prod (FinDist.univUniform (α := Y))) ≤
    C_def * FinDist.tvd (strongExtDist μ_X Ext) FinDist.univUniform := by
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt_gen : ∀ (ν : FinDist S) (s : S) (y : Y),
      ((ν.prod μ_X).map (fun p => (p.1, Ext p.1 p.2))).prob (s, y) =
      ν.prob s * (μ_X.map (Ext s)).prob y := by
    intro ν s y
    unfold FinDist.map FinDist.prod
    dsimp only
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s]
    · rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : Ext s x = y <;> simp [h]
    · intro s' _ hs'
      refine Finset.sum_eq_zero (fun x _ => by simp [hs'])
    · intro hm; exact absurd (Finset.mem_univ s) hm
  have hpt_def := hpt_gen μ_S
  have hpt_unif : ∀ (s : S) (y : Y),
      (strongExtDist μ_X Ext).prob (s, y) =
      ((1 : ℝ) / (Fintype.card S : ℝ)) * (μ_X.map (Ext s)).prob y := by
    intro s y
    have h := hpt_gen (FinDist.univUniform (α := S)) s y
    unfold strongExtDist
    simpa only [FinDist.univUniform] using h
  unfold FinDist.tvd
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsum_le :
      (∑ s : S, ∑ y : Y, |((μ_S.prod μ_X).map (fun p => (p.1, Ext p.1 p.2))).prob (s, y) -
        (μ_S.prod (FinDist.univUniform (α := Y))).prob (s, y)|) ≤
      C_def * (∑ s : S, ∑ y : Y, |(strongExtDist μ_X Ext).prob (s, y) -
        (FinDist.univUniform (α := S × Y)).prob (s, y)|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun y _ => ?_)
    rw [hpt_def s y, hpt_unif s y]
    have hL : |μ_S.prob s * (μ_X.map (Ext s)).prob y -
        (μ_S.prod (FinDist.univUniform (α := Y))).prob (s, y)| =
        μ_S.prob s * |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)| := by
      unfold FinDist.prod FinDist.univUniform
      dsimp only
      rw [← mul_sub, abs_mul, abs_of_nonneg (μ_S.nonneg s)]
    have hR : |(1 : ℝ) / (Fintype.card S : ℝ) * (μ_X.map (Ext s)).prob y -
        (FinDist.univUniform (α := S × Y)).prob (s, y)| =
        ((1 : ℝ) / (Fintype.card S : ℝ)) * |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)| := by
      unfold FinDist.univUniform
      dsimp only
      rw [Fintype.card_prod, Nat.cast_mul, show (1 : ℝ) / ((Fintype.card S : ℝ) * (Fintype.card Y : ℝ)) =
        (1 : ℝ) / (Fintype.card S : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ)) by ring,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    rw [hL, hR]
    have hC : μ_S.prob s ≤ C_def * ((1 : ℝ) / (Fintype.card S : ℝ)) := by
      have := hdef s
      rwa [div_eq_mul_one_div] at this
    calc
      μ_S.prob s * |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)|
        ≤ (C_def * ((1 : ℝ) / (Fintype.card S : ℝ))) *
            |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)| :=
          mul_le_mul_of_nonneg_right hC (abs_nonneg _)
      _ = C_def * (((1 : ℝ) / (Fintype.card S : ℝ)) *
            |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)|) := by ring
  linarith

end DeficientSeedStrongExt

end Erdos78CZ16
end

section

open scoped BigOperators
open Finset Polynomial

namespace Erdos78CZ16

section ExplicitBinField

abbrev BinField (k : ℕ) :=
  Polynomial (ZMod 2) ⧸ Ideal.span ({explicitIrredPoly 2 k} : Set (Polynomial (ZMod 2)))

lemma explicitIrredPoly_two_irred (k : ℕ) : Irreducible (explicitIrredPoly 2 k) :=
  explicitIrredPoly_irreducible 2 k (Or.inl rfl)

lemma explicitIrredPoly_two_monic (k : ℕ) : (explicitIrredPoly 2 k).Monic :=
  explicitIrredPoly_monic 2 k

lemma explicitIrredPoly_two_natDegree (k : ℕ) : (explicitIrredPoly 2 k).natDegree = 2 * 3 ^ k :=
  explicitIrredPoly_natDegree 2 k

instance binField_isMaximal (k : ℕ) :
    (Ideal.span ({explicitIrredPoly 2 k} : Set (Polynomial (ZMod 2)))).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (explicitIrredPoly_two_irred k)

noncomputable instance binField_field (k : ℕ) : Field (BinField k) :=
  Ideal.Quotient.field _

noncomputable def bitsToPoly (k : ℕ) (v : Fin (2 * 3 ^ k) → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ i : Fin (2 * 3 ^ k), Polynomial.C (v i) * Polynomial.X ^ i.val

lemma bitsToPoly_coeff (k : ℕ) (v : Fin (2 * 3 ^ k) → ZMod 2) (i : Fin (2 * 3 ^ k)) :
    (bitsToPoly k v).coeff i.val = v i := by
  unfold bitsToPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hji
    have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hm; exact absurd (Finset.mem_univ i) hm

lemma bitsToPoly_degree_lt (k : ℕ) (v : Fin (2 * 3 ^ k) → ZMod 2) :
    (bitsToPoly k v).degree < (explicitIrredPoly 2 k).degree := by
  have hdegE : (explicitIrredPoly 2 k).degree = ((2 * 3 ^ k : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (explicitIrredPoly_two_monic k).ne_zero,
      explicitIrredPoly_two_natDegree k]
  rw [hdegE]
  unfold bitsToPoly
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * 3 ^ k))]
  intro i _
  have h1 : (Polynomial.C (v i) * Polynomial.X ^ i.val).degree ≤ (i.val : WithBot ℕ) := by
    calc
      (Polynomial.C (v i) * Polynomial.X ^ i.val).degree
        ≤ (Polynomial.C (v i)).degree + (Polynomial.X ^ i.val).degree := Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + (i.val : WithBot ℕ) := by
          rw [Polynomial.degree_X_pow]
          exact add_le_add (Polynomial.degree_C_le (a := v i)) le_rfl
      _ = (i.val : WithBot ℕ) := zero_add _
  exact h1.trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

noncomputable def bitsToBinFieldEquiv (k : ℕ) :
    (Fin (2 * 3 ^ k) → ZMod 2) ≃ BinField k := by
  classical
  let E := explicitIrredPoly 2 k
  have hE_monic : E.Monic := explicitIrredPoly_two_monic k
  have hE_deg : E.natDegree = 2 * 3 ^ k := explicitIrredPoly_two_natDegree k
  refine
    { toFun := fun v => Ideal.Quotient.mk _ (bitsToPoly k v)
      invFun := fun z =>
        let r := (Quotient.out z) %ₘ E
        fun i => r.coeff i.val
      left_inv := fun v => by
        funext i
        dsimp only
        have hmk : Ideal.Quotient.mk (Ideal.span {E}) (Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v))) =
            Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v) := Quotient.out_eq _
        have hdvd : E ∣ Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) - bitsToPoly k v := by
          have hmem : Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) - bitsToPoly k v ∈
              Ideal.span ({E} : Set (Polynomial (ZMod 2))) :=
            Ideal.Quotient.eq.mp hmk
          exact Ideal.mem_span_singleton.mp hmem
        have hmod_eq : (Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v))) %ₘ E =
            bitsToPoly k v := by
          have hsub : Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) =
              bitsToPoly k v + (Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) - bitsToPoly k v) := by
            ring
          obtain ⟨q, hq⟩ := hdvd
          rw [hsub, hq, Polynomial.add_modByMonic,
            (Polynomial.modByMonic_eq_self_iff hE_monic).mpr (bitsToPoly_degree_lt k v)]
          have hmul : (E * q) %ₘ E = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd hE_monic).mpr (dvd_mul_right E q)
          rw [hmul, add_zero]
        rw [hmod_eq, bitsToPoly_coeff]
      right_inv := fun z => by
        dsimp only
        let r := (Quotient.out z) %ₘ E
        have hr_deg : r.degree < E.degree := Polynomial.degree_modByMonic_lt _ hE_monic
        have hr_eq : bitsToPoly k (fun i => r.coeff i.val) = r := by
          ext n
          by_cases hn : n < 2 * 3 ^ k
          · exact bitsToPoly_coeff k (fun i => r.coeff i.val) ⟨n, hn⟩
          · push Not at hn
            have hL : (bitsToPoly k (fun i => r.coeff i.val)).coeff n = 0 := by
              unfold bitsToPoly
              rw [Polynomial.finsetSum_coeff]
              refine Finset.sum_eq_zero (fun i _ => ?_)
              have hne : n ≠ i.val := by omega
              simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
            have hR : r.coeff n = 0 := by
              apply Polynomial.coeff_eq_zero_of_degree_lt
              have hdegE : E.degree = ((2 * 3 ^ k : ℕ) : WithBot ℕ) := by
                rw [Polynomial.degree_eq_natDegree hE_monic.ne_zero, hE_deg]
              rw [hdegE] at hr_deg
              exact hr_deg.trans_le (WithBot.coe_le_coe.mpr hn)
            rw [hL, hR]
        rw [hr_eq]
        have hdvd : E ∣ (r - Quotient.out z) := by
          have hdiv := Polynomial.modByMonic_add_div (Quotient.out z) E
          refine ⟨-(Quotient.out z /ₘ E), ?_⟩
          linear_combination hdiv
        have hquot_eq : Ideal.Quotient.mk (Ideal.span {E}) r =
            Ideal.Quotient.mk (Ideal.span {E}) (Quotient.out z) :=
          Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hdvd)
        rw [hquot_eq]
        exact Quotient.out_eq z }

noncomputable instance binField_fintype (k : ℕ) : Fintype (BinField k) :=
  Fintype.ofEquiv _ (bitsToBinFieldEquiv k)

noncomputable instance binField_decEq (k : ℕ) : DecidableEq (BinField k) :=
  Classical.decEq _

lemma binField_card (k : ℕ) : Fintype.card (BinField k) = 2 ^ (2 * 3 ^ k) := by
  have h := Fintype.card_congr (bitsToBinFieldEquiv k)
  simpa [Fintype.card_fun, ZMod.card] using h.symm

noncomputable def binFieldTrunc (k b : ℕ) (hb : b ≤ 2 * 3 ^ k) (z : BinField k) : Fin b → ZMod 2 :=
  fun i => (bitsToBinFieldEquiv k).symm z ⟨i.val, lt_of_lt_of_le i.isLt hb⟩

theorem binFieldTrunc_fiber_card (k b : ℕ) (hb : b ≤ 2 * 3 ^ k) (y : Fin b → ZMod 2) :
    (Finset.univ.filter (fun z : BinField k => binFieldTrunc k b hb z = y)).card =
      2 ^ (2 * 3 ^ k - b) := by
  classical
  let e := bitsToBinFieldEquiv k
  have hbij : (Finset.univ.filter (fun z : BinField k => binFieldTrunc k b hb z = y)).card =
      (Finset.univ : Finset (Fin (2 * 3 ^ k - b) → ZMod 2)).card := by
    refine Finset.card_bij
      (fun z _ => fun j : Fin (2 * 3 ^ k - b) => e.symm z ⟨b + j.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro z₁ hz₁ z₂ hz₂ heq
      apply e.symm.injective
      funext m
      by_cases hm : m.val < b
      · have h1 := congrFun (Finset.mem_filter.mp hz₁).2 ⟨m.val, hm⟩
        have h2 := congrFun (Finset.mem_filter.mp hz₂).2 ⟨m.val, hm⟩
        exact h1.trans h2.symm
      · have h3 := congrFun heq ⟨m.val - b, by omega⟩
        dsimp only at h3
        have hm_eq : (⟨b + (m.val - b), by omega⟩ : Fin (2 * 3 ^ k)) = m := Fin.ext (by dsimp only; omega)
        rwa [hm_eq] at h3
    · intro tail _
      let v : Fin (2 * 3 ^ k) → ZMod 2 := fun m =>
        if hm : m.val < b then y ⟨m.val, hm⟩ else tail ⟨m.val - b, by omega⟩
      refine ⟨e v, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        funext i
        unfold binFieldTrunc
        simp only [e, Equiv.symm_apply_apply, v, dif_pos i.isLt]
      · funext j
        simp only [e, Equiv.symm_apply_apply, v]
        have hnot : ¬ (b + j.val < b) := by omega
        simp only [dif_neg hnot]
        congr 1; exact Fin.ext (by dsimp only; omega)
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem binFieldTruncExt_strongExt (k b d : ℕ) (hb : b ≤ 2 * 3 ^ k)
    (μ : FinDist (Fin (d + 1) → BinField k)) (k_ent : ℝ) (hk : μ.HasMinEntropy k_ent) :
    FinDist.tvd
      (strongExtDist μ (fieldTruncPolyAffineExt (d := d) (binFieldTrunc k b hb)))
      FinDist.univUniform ≤
    (1 / 2 : ℝ) * Real.sqrt
      ((2 : ℝ) ^ b * ((2 : ℝ) ^ (-k_ent) + (d : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k))) := by
  classical
  have h := fieldTruncPolyAffineExt_strongExt (d := d) (binFieldTrunc k b hb)
    (2 ^ (2 * 3 ^ k - b)) (binFieldTrunc_fiber_card k b hb) μ k_ent hk
  have hY : (Fintype.card (Fin b → ZMod 2) : ℝ) = (2 : ℝ) ^ b := by
    simp [Fintype.card_fun, ZMod.card]
  have hF : (Fintype.card (BinField k) : ℝ) = (2 : ℝ) ^ (2 * 3 ^ k) := by
    rw [binField_card k]; push_cast; rfl
  rw [hY, hF] at h
  exact h

end ExplicitBinField

end Erdos78CZ16
end

section

open scoped BigOperators
open Finset Polynomial Erdos78CZ16

namespace LeafA

abbrev bfWidth (k : ℕ) : ℕ := 2 * 3 ^ k

lemma bfWidth_pos (k : ℕ) : 0 < bfWidth k := by
  dsimp [bfWidth]; positivity

lemma bfHalf_lt_bfWidth (k : ℕ) : 3 ^ k < bfWidth k := by
  have h : 0 < 3 ^ k := by positivity
  dsimp [bfWidth]
  omega

noncomputable def binFieldOfNat (k u : ℕ) : BinField k :=
  bitsToBinFieldEquiv k (fun i => if u.testBit i.val then 1 else 0)

def natOfBits {b : ℕ} (v : Fin b → ZMod 2) : ℕ :=
  ∑ i : Fin b, (v i).val * 2 ^ i.val

noncomputable def natOfBinField (k : ℕ) (z : BinField k) : ℕ :=
  natOfBits ((bitsToBinFieldEquiv k).symm z)

lemma natOfBits_lt {b : ℕ} (v : Fin b → ZMod 2) : natOfBits v < 2 ^ b := by
  induction b with
  | zero => simp [natOfBits]
  | succ b ih =>
    unfold natOfBits
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) < 2 ^ b := by
      simpa [natOfBits] using ih (fun i : Fin b => v i.castSucc)
    have h2 : (v (Fin.last b)).val ≤ 1 := by
      have := (v (Fin.last b)).val_lt
      omega
    have h3 : (v (Fin.last b)).val * 2 ^ b ≤ 2 ^ b := by
      simpa using Nat.mul_le_mul_right (2 ^ b) h2
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ']
    omega

lemma natOfBits_testBit {b : ℕ} (v : Fin b → ZMod 2) (j : ℕ) :
    (natOfBits v).testBit j = if h : j < b then decide ((v ⟨j, h⟩).val = 1) else false := by
  induction b generalizing j with
  | zero => simp [natOfBits]
  | succ b ih =>
    unfold natOfBits
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlow : (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) < 2 ^ b :=
      natOfBits_lt (fun x : Fin b => v x.castSucc)
    have hbit_eq :
        (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b).testBit j =
        if j < b then (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val).testBit j
        else if j = b then decide ((v (Fin.last b)).val = 1) else false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hjb : j < b
      · rw [if_pos hjb]
        have hdvd : 2 ^ (j + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 hjb
        obtain ⟨q, hq⟩ := hdvd
        have hdiv :
            (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b) / 2 ^ j =
            (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) / 2 ^ j +
              (v (Fin.last b)).val * (2 * q) := by
          have : (v (Fin.last b)).val * 2 ^ b = ((v (Fin.last b)).val * (2 * q)) * 2 ^ j := by
            rw [hq, pow_succ]; ring
          rw [this, Nat.add_mul_div_right _ _ (by positivity)]
        rw [hdiv, Nat.testBit_eq_decide_div_mod_eq]
        have hmod : ((∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) / 2 ^ j +
            (v (Fin.last b)).val * (2 * q)) % 2 =
            ((∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) / 2 ^ j) % 2 := by
          have : (v (Fin.last b)).val * (2 * q) = 2 * ((v (Fin.last b)).val * q) := by ring
          rw [this, Nat.add_mul_mod_self_left]
        rw [hmod]
      · rw [if_neg hjb]
        by_cases hjeq : j = b
        · rw [if_pos hjeq, hjeq]
          have hdiv :
              (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b) / 2 ^ b =
              (v (Fin.last b)).val := by
            rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
          rw [hdiv]
          have hvlt : (v (Fin.last b)).val < 2 := (v (Fin.last b)).val_lt
          interval_cases ((v (Fin.last b)).val) <;> rfl
        · rw [if_neg hjeq]
          have hgt : b + 1 ≤ j := by omega
          have hsum_lt : ∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b < 2 ^ j := by
            have hv1 : (v (Fin.last b)).val ≤ 1 := by have := (v (Fin.last b)).val_lt; omega
            have h1 : ∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b < 2 ^ (b + 1) := by
              rw [pow_succ']
              have : (v (Fin.last b)).val * 2 ^ b ≤ 2 ^ b := by simpa using Nat.mul_le_mul_right (2 ^ b) hv1
              omega
            exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hgt)
          rw [Nat.div_eq_of_lt hsum_lt]
          rfl
    rw [hbit_eq]
    by_cases hjb : j < b
    · rw [if_pos hjb, dif_pos (Nat.lt_succ_of_lt hjb)]
      have hih := ih (fun x : Fin b => v x.castSucc) j
      unfold natOfBits at hih
      rw [hih, dif_pos hjb]
      rfl
    · rw [if_neg hjb]
      by_cases hjeq : j = b
      · subst hjeq
        rw [if_pos rfl, dif_pos (Nat.lt_succ_self j)]
        rfl
      · rw [if_neg hjeq, dif_neg (by omega)]

lemma natOfBinField_lt (k : ℕ) (z : BinField k) : natOfBinField k z < 2 ^ bfWidth k :=
  natOfBits_lt _

lemma natOfBinField_testBit (k : ℕ) (z : BinField k) (j : ℕ) :
    (natOfBinField k z).testBit j =
      if h : j < bfWidth k then decide (((bitsToBinFieldEquiv k).symm z ⟨j, h⟩).val = 1) else false :=
  natOfBits_testBit _ j

lemma binFieldOfNat_natOfBinField (k : ℕ) (z : BinField k) :
    binFieldOfNat k (natOfBinField k z) = z := by
  unfold binFieldOfNat
  have hfun : (fun i : Fin (2 * 3 ^ k) => if (natOfBinField k z).testBit i.val then (1 : ZMod 2) else 0) =
      (bitsToBinFieldEquiv k).symm z := by
    funext i
    rw [natOfBinField_testBit k z i.val, dif_pos i.isLt]
    generalize (bitsToBinFieldEquiv k).symm z i = b
    fin_cases b <;> rfl
  rw [hfun, Equiv.apply_symm_apply]

lemma natOfBinField_binFieldOfNat (k u : ℕ) :
    natOfBinField k (binFieldOfNat k u) = u % 2 ^ bfWidth k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [natOfBinField_testBit, Nat.testBit_mod_two_pow]
  by_cases hj : j < bfWidth k
  · rw [dif_pos hj, decide_eq_true hj, Bool.true_and]
    unfold binFieldOfNat
    simp only [Equiv.symm_apply_apply]
    cases u.testBit j <;> rfl
  · rw [dif_neg hj, decide_eq_false hj, Bool.false_and]

lemma binFieldOfNat_mod (k u : ℕ) : binFieldOfNat k (u % 2 ^ bfWidth k) = binFieldOfNat k u := by
  unfold binFieldOfNat
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]

lemma binFieldOfNat_zero (k : ℕ) : binFieldOfNat k 0 = 0 := by
  unfold binFieldOfNat bitsToBinFieldEquiv
  simp [bitsToPoly]

lemma binFieldOfNat_one (k : ℕ) : binFieldOfNat k 1 = 1 := by
  unfold binFieldOfNat bitsToBinFieldEquiv
  simp only [Equiv.coe_fn_mk]
  have hpoly : bitsToPoly k (fun i : Fin (2 * 3 ^ k) => if (1 : ℕ).testBit i.val then (1 : ZMod 2) else 0) = 1 := by
    unfold bitsToPoly
    rw [Finset.sum_eq_single (⟨0, bfWidth_pos k⟩ : Fin (2 * 3 ^ k))]
    · simp
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have htb : (1 : ℕ).testBit i.val = false := by
        cases hval : i.val with
        | zero => exact absurd hval hne
        | succ m => simp [Nat.testBit_succ]
      simp [htb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hpoly]
  exact map_one _

def gf2Add (L u v : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, if u.testBit i ≠ v.testBit i then 2 ^ i else 0

lemma gf2Add_eq_natOfBits (L u v : ℕ) :
    gf2Add L u v =
      natOfBits (fun i : Fin L =>
        (if u.testBit i.val then (1 : ZMod 2) else 0) +
        (if v.testBit i.val then (1 : ZMod 2) else 0)) := by
  unfold gf2Add natOfBits
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  cases u.testBit i.val <;> cases v.testBit i.val <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]

lemma gf2Add_lt (L u v : ℕ) : gf2Add L u v < 2 ^ L := by
  rw [gf2Add_eq_natOfBits]; exact natOfBits_lt _

lemma gf2Add_testBit (L u v j : ℕ) :
    (gf2Add L u v).testBit j = if j < L then xor (u.testBit j) (v.testBit j) else false := by
  rw [gf2Add_eq_natOfBits, natOfBits_testBit]
  by_cases hj : j < L
  · rw [dif_pos hj, if_pos hj]
    cases u.testBit j <;> cases v.testBit j <;> decide
  · rw [dif_neg hj, if_neg hj]

lemma binFieldOfNat_gf2Add (k u v : ℕ) :
    binFieldOfNat k (gf2Add (bfWidth k) u v) = binFieldOfNat k u + binFieldOfNat k v := by
  unfold binFieldOfNat bitsToBinFieldEquiv
  simp only [Equiv.coe_fn_mk, ← map_add]
  congr 1
  unfold bitsToPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  rw [gf2Add_testBit, if_pos i.isLt]
  cases u.testBit i.val <;> cases v.testBit i.val
  · simp
  · simp
  · simp
  · rw [← add_mul, ← map_add]
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]

def gf2MulX (k u : ℕ) : ℕ :=
  let L := bfWidth k
  let M := 3 ^ k
  let s := (2 * (u % 2 ^ L)) % 2 ^ L
  if u.testBit (L - 1) then gf2Add L s (2 ^ M + 1) else s

lemma gf2MulX_lt (k u : ℕ) : gf2MulX k u < 2 ^ bfWidth k := by
  unfold gf2MulX
  dsimp only
  split_ifs
  · exact gf2Add_lt _ _ _
  · exact Nat.mod_lt _ (by positivity)

lemma binFieldOfNat_gf2MulX (k u : ℕ) :
    binFieldOfNat k (gf2MulX k u) =
      binFieldOfNat k u * Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) Polynomial.X := by
  set L := bfWidth k
  set M := 3 ^ k
  have hL_pos : 0 < L := bfWidth_pos k
  have hML : M < L := bfHalf_lt_bfWidth k
  have hM_pos : 0 < M := by positivity
  let pU : Polynomial (ZMod 2) :=
    bitsToPoly k (fun i : Fin L => if u.testBit i.val then 1 else 0)
  let cTop : ZMod 2 := if u.testBit (L - 1) then 1 else 0
  let pRes : Polynomial (ZMod 2) :=
    bitsToPoly k (fun i : Fin L => if (gf2MulX k u).testBit i.val then 1 else 0)
  have hpoly_eq : pRes = pU * Polynomial.X - Polynomial.C cTop * explicitIrredPoly 2 k := by
    ext j
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hpUX_c : (pU * Polynomial.X).coeff j = if j = 0 then 0 else pU.coeff (j - 1) := by
      cases j with
      | zero => simp
      | succ m => simp [Polynomial.coeff_mul_X]
    rw [hpUX_c]
    have hpU_c : ∀ n, pU.coeff n = if h : n < L then (if u.testBit n then 1 else 0) else 0 := by
      intro n
      by_cases hn : n < L
      · rw [dif_pos hn]; exact bitsToPoly_coeff k _ ⟨n, hn⟩
      · rw [dif_neg hn]
        unfold pU bitsToPoly
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hi : i.val < L := i.isLt
        have hne : n ≠ i.val := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
    have hpRes_c : ∀ n, pRes.coeff n = if n < L then (if (gf2MulX k u).testBit n then 1 else 0) else 0 := by
      intro n
      by_cases hn : n < L
      · rw [if_pos hn]; exact bitsToPoly_coeff k _ ⟨n, hn⟩
      · rw [if_neg hn]
        unfold pRes bitsToPoly
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hi : i.val < L := i.isLt
        have hne : n ≠ i.val := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
    have hE_c : ∀ n, (explicitIrredPoly 2 k).coeff n =
        (if n = L then (1 : ZMod 2) else 0) + (if n = M then 1 else 0) + (if n = 0 then 1 else 0) := by
      intro n
      unfold explicitIrredPoly
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, L, bfWidth, M]
    have hs_tb : ∀ n, ((2 * (u % 2 ^ L)) % 2 ^ L).testBit n =
        if n < L then (if n = 0 then false else u.testBit (n - 1)) else false := by
      intro n
      rw [Nat.testBit_mod_two_pow]
      by_cases hn : n < L
      · rw [decide_eq_true hn, Bool.true_and, if_pos hn]
        cases n with
        | zero => simp [Nat.testBit_zero]
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (2 * (u % 2 ^ L)) / 2 ^ (m + 1) = (u % 2 ^ L) / 2 ^ m := by
            rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide)]
          rw [hdiv]
          have hm : m < L := by omega
          have htb : (u % 2 ^ L).testBit m = u.testBit m := by
            rw [Nat.testBit_mod_two_pow, decide_eq_true hm, Bool.true_and]
          simpa [Nat.testBit_eq_decide_div_mod_eq] using htb
      · rw [decide_eq_false hn, Bool.false_and, if_neg hn]
    have h2M1_tb : ∀ n, (2 ^ M + 1).testBit n = (decide (n = M) || decide (n = 0)) := by
      intro n
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases n with
      | zero =>
        simp only [pow_zero, Nat.div_one, decide_true, Bool.or_true]
        have heven : 2 ∣ 2 ^ M := dvd_pow_self 2 (Nat.ne_of_gt hM_pos)
        obtain ⟨q, hq⟩ := heven
        rw [hq]; simp
      | succ m =>
        simp only [Nat.succ_ne_zero, decide_false, Bool.or_false]
        by_cases hlt : m + 1 < M
        · have hne : m + 1 ≠ M := by omega
          rw [decide_eq_false hne]
          have hdvd : 2 ^ (m + 2) ∣ 2 ^ M := Nat.pow_dvd_pow 2 hlt
          obtain ⟨q, hq⟩ := hdvd
          have hdiv : (2 ^ M + 1) / 2 ^ (m + 1) = 2 * q := by
            have h1 : 2 ^ M + 1 = 1 + (2 * q) * 2 ^ (m + 1) := by rw [hq, pow_succ]; ring
            rw [h1, Nat.add_mul_div_right _ _ (by positivity)]
            have hlt1 : 1 < 2 ^ (m + 1) := by
              have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) 2
              omega
            rw [Nat.div_eq_of_lt hlt1, zero_add]
          rw [hdiv]; simp
        · by_cases heq : m + 1 = M
          · rw [heq]; simp only [decide_true]
            have h1 : 2 ^ M + 1 = 1 + 1 * 2 ^ M := by ring
            rw [h1, Nat.add_mul_div_right _ _ (by positivity)]
            have hlt1 : 1 < 2 ^ M := by
              have : 2 ≤ 2 ^ M := Nat.le_self_pow (Nat.ne_of_gt hM_pos) 2
              omega
            rw [Nat.div_eq_of_lt hlt1, zero_add]; decide
          · rw [decide_eq_false heq]
            have hgt : M + 1 ≤ m + 1 := by omega
            have hlt2 : 2 ^ M + 1 < 2 ^ (m + 1) := by
              have h2M : 2 ^ M + 1 < 2 ^ (M + 1) := by
                rw [pow_succ']
                have : 2 ≤ 2 ^ M := Nat.le_self_pow (Nat.ne_of_gt hM_pos) 2
                omega
              exact lt_of_lt_of_le h2M (Nat.pow_le_pow_right (by decide) hgt)
            rw [Nat.div_eq_of_lt hlt2]; decide
    rw [hpRes_c, hE_c]
    by_cases hjL : j < L
    · rw [if_pos hjL]
      have hj_ne_L : j ≠ L := by omega
      rw [if_neg hj_ne_L, zero_add]
      unfold gf2MulX
      change (if (if u.testBit (L - 1) then gf2Add L ((2 * (u % 2 ^ L)) % 2 ^ L) (2 ^ M + 1)
          else (2 * (u % 2 ^ L)) % 2 ^ L).testBit j then (1 : ZMod 2) else 0) = _
      cases ht : u.testBit (L - 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, hs_tb, hjL, cTop, ht, zero_mul, sub_zero]
        cases j with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hpU_c]
          have hm : m < L := by omega
          rw [dif_pos hm]
      · simp only [↓reduceIte, gf2Add_testBit, hjL, hs_tb, h2M1_tb, cTop, ht, one_mul]
        cases j with
        | zero =>
          have h0neM : (0 : ℕ) ≠ M := by omega
          simp [h0neM]
        | succ m =>
          have hm : m < L := by omega
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, decide_false, Bool.or_false,
            hpU_c, dif_pos hm]
          by_cases hmM : m + 1 = M
          · simp [hmM]
            cases u.testBit m <;> decide
          · simp [hmM]
    · rw [if_neg hjL]
      by_cases hj_eq : j = L
      · subst hj_eq
        have hj0 : L ≠ 0 := by omega
        have hjM : L ≠ M := by omega
        have hprev : L - 1 < L := by omega
        simp only [hj0, hjM, ↓reduceIte, add_zero, hpU_c, dif_pos hprev, cTop]
        cases u.testBit (L - 1) <;> decide
      · have hjgt : L < j := by omega
        have hj0 : j ≠ 0 := by omega
        have hjM : j ≠ M := by omega
        have hprev_ge : ¬ (j - 1 < L) := by omega
        simp [hpU_c, hprev_ge, hj_eq, hjM, hj0]
  change Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) pRes =
    Ideal.Quotient.mk _ pU * Ideal.Quotient.mk _ Polynomial.X
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-Polynomial.C cTop, ?_⟩
  rw [hpoly_eq]
  ring

def gf2MulStep (k v : ℕ) (i state : ℕ) : ℕ :=
  let L := bfWidth k
  let acc := state % 2 ^ L
  let cur := state / 2 ^ L
  let acc' := if v.testBit i then gf2Add L acc cur else acc
  let cur' := gf2MulX k cur
  acc' + 2 ^ L * cur'

def gf2MulLoop (k u v : ℕ) : ℕ → ℕ
  | 0 => 0 + 2 ^ bfWidth k * (u % 2 ^ bfWidth k)
  | i + 1 => gf2MulStep k v i (gf2MulLoop k u v i)

def gf2Mul (k u v : ℕ) : ℕ :=
  (gf2MulLoop k u v (bfWidth k)) % 2 ^ bfWidth k

lemma gf2Mul_lt (k u v : ℕ) : gf2Mul k u v < 2 ^ bfWidth k :=
  Nat.mod_lt _ (by positivity)

lemma gf2MulLoop_spec (k u v : ℕ) :
    ∀ n ≤ bfWidth k,
      let st := gf2MulLoop k u v n
      let acc := st % 2 ^ bfWidth k
      let cur := st / 2 ^ bfWidth k
      cur < 2 ^ bfWidth k ∧
      binFieldOfNat k cur =
        binFieldOfNat k u * (Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) Polynomial.X) ^ n ∧
      binFieldOfNat k acc =
        binFieldOfNat k u *
          Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _))
            (∑ i ∈ Finset.range n, Polynomial.C (if v.testBit i then (1 : ZMod 2) else 0) * Polynomial.X ^ i) := by
  intro n hn
  set L := bfWidth k
  set Xbar : BinField k := Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) Polynomial.X
  induction n with
  | zero =>
    dsimp only [gf2MulLoop]
    rw [zero_add, Nat.mul_mod_right, Nat.mul_div_right _ (by positivity)]
    refine ⟨Nat.mod_lt _ (by positivity), ?_, ?_⟩
    · rw [pow_zero, mul_one, binFieldOfNat_mod]
    · simp [binFieldOfNat_zero]
  | succ n ih =>
    obtain ⟨hcur_lt, hcur_eq, hacc_eq⟩ := ih (Nat.le_of_succ_le hn)
    dsimp only [gf2MulLoop, gf2MulStep]
    set st := gf2MulLoop k u v n
    set acc := st % 2 ^ L
    set cur := st / 2 ^ L
    set acc' := if v.testBit n then gf2Add L acc cur else acc
    set cur' := gf2MulX k cur
    have hacc'_lt : acc' < 2 ^ L := by
      dsimp only [acc']
      split_ifs
      · exact gf2Add_lt _ _ _
      · exact Nat.mod_lt _ (by positivity)
    have hmod : (acc' + 2 ^ L * cur') % 2 ^ L = acc' := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hacc'_lt]
    have hdiv : (acc' + 2 ^ L * cur') / 2 ^ L = cur' := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hacc'_lt, zero_add]
    rw [hmod, hdiv]
    refine ⟨gf2MulX_lt k cur, ?_, ?_⟩
    · rw [binFieldOfNat_gf2MulX, hcur_eq, pow_succ, mul_assoc]
    · rw [Finset.sum_range_succ, map_add, mul_add, ← hacc_eq]
      dsimp only [acc']
      cases ht : v.testBit n
      · simp
      · simp only [↓reduceIte, map_one, one_mul, map_pow]
        rw [binFieldOfNat_gf2Add, hcur_eq]

lemma binFieldOfNat_gf2Mul (k u v : ℕ) :
    binFieldOfNat k (gf2Mul k u v) = binFieldOfNat k u * binFieldOfNat k v := by
  have ⟨_, _, hacc⟩ := gf2MulLoop_spec k u v (bfWidth k) le_rfl
  unfold gf2Mul
  rw [hacc]
  congr 1
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ (bitsToPoly k _)
  congr 1
  unfold bitsToPoly
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (if v.testBit i then (1 : ZMod 2) else 0) * Polynomial.X ^ i)]

def gf2PolyEvalLoop (k d x r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let L := bfWidth k
    let acc := gf2PolyEvalLoop k d x r j
    let coeff := (x / 2 ^ ((d - j) * L)) % 2 ^ L
    gf2Add L (gf2Mul k acc r) coeff

def gf2PolyEval (k d x r : ℕ) : ℕ :=
  gf2PolyEvalLoop k d x r (d + 1)

lemma gf2PolyEval_lt (k d x r : ℕ) : gf2PolyEval k d x r < 2 ^ bfWidth k :=
  gf2Add_lt _ _ _

lemma binFieldOfNat_gf2PolyEval (k d x r : ℕ) :
    binFieldOfNat k (gf2PolyEval k d x r) =
      fieldPolyEval (fun i : Fin (d + 1) => binFieldOfNat k ((x / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k))
        (binFieldOfNat k r) := by
  set L := bfWidth k
  set c : ℕ → BinField k := fun i => binFieldOfNat k ((x / 2 ^ (i * L)) % 2 ^ L)
  set R : BinField k := binFieldOfNat k r
  have hloop : ∀ j ≤ d + 1,
      binFieldOfNat k (gf2PolyEvalLoop k d x r j) =
        ∑ t ∈ Finset.range j, c (d + 1 - j + t) * R ^ t := by
    intro j hj
    induction j with
    | zero => simp [gf2PolyEvalLoop, binFieldOfNat_zero]
    | succ j ih =>
      dsimp only [gf2PolyEvalLoop]
      rw [binFieldOfNat_gf2Add, binFieldOfNat_gf2Mul, ih (Nat.le_of_succ_le hj)]
      rw [Finset.sum_mul, Finset.sum_range_succ']
      have h0 : d + 1 - (j + 1) + 0 = d - j := by omega
      rw [h0, pow_zero, mul_one]
      refine congrArg (· + c (d - j)) (Finset.sum_congr rfl (fun t _ => ?_))
      have ht : d + 1 - j + t = d + 1 - (j + 1) + (t + 1) := by omega
      rw [ht, pow_succ, mul_assoc]
  unfold gf2PolyEval fieldPolyEval
  rw [hloop (d + 1) le_rfl]
  simp only [Nat.sub_self, zero_add]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => c i * R ^ i) (d + 1)).symm

def gf2TruncExt (k d m_out r a b y : ℕ) : ℕ :=
  (gf2Add (bfWidth k) (gf2Mul k a (gf2PolyEval k d y r)) b) % 2 ^ m_out

lemma gf2TruncExt_lt (k d m_out r a b y : ℕ) : gf2TruncExt k d m_out r a b y < 2 ^ m_out :=
  Nat.mod_lt _ (by positivity)

lemma gf2TruncExt_eq_natOfBits (k d m_out : ℕ) (hm : m_out ≤ bfWidth k) (r a b y : ℕ) :
    gf2TruncExt k d m_out r a b y =
      natOfBits (fieldTruncPolyAffineExt (d := d) (binFieldTrunc k m_out hm)
        (binFieldOfNat k r, (binFieldOfNat k a, binFieldOfNat k b))
        (fun i => binFieldOfNat k ((y / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k))) := by
  unfold gf2TruncExt fieldTruncPolyAffineExt binFieldTrunc
  set z := gf2Add (bfWidth k) (gf2Mul k a (gf2PolyEval k d y r)) b
  have hz_eq : binFieldOfNat k a *
      fieldPolyEval (fun i : Fin (d + 1) => binFieldOfNat k ((y / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k))
        (binFieldOfNat k r) + binFieldOfNat k b = binFieldOfNat k z := by
    rw [← binFieldOfNat_gf2PolyEval, ← binFieldOfNat_gf2Mul, ← binFieldOfNat_gf2Add]
  rw [hz_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, natOfBits_testBit]
  by_cases hj : j < m_out
  · rw [decide_eq_true hj, Bool.true_and, dif_pos hj]
    unfold binFieldOfNat
    simp only [Equiv.symm_apply_apply]
    cases z.testBit j <;> rfl
  · rw [decide_eq_false hj, Bool.false_and, dif_neg hj]

lemma binField_add_self (k : ℕ) (z : BinField k) : z + z = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_add]
  have hp : p + p = 0 := by
    ext i
    rw [Polynomial.coeff_add, Polynomial.coeff_zero]
    generalize p.coeff i = c
    fin_cases c <;> decide
  rw [hp, map_zero]

noncomputable def bfChar (k : ℕ) (z : BinField k) : ℝ :=
  if (bitsToBinFieldEquiv k).symm z ⟨0, bfWidth_pos k⟩ = 0 then 1 else -1

lemma bfChar_zero (k : ℕ) : bfChar k 0 = 1 := by
  unfold bfChar
  have h0 : (bitsToBinFieldEquiv k).symm 0 = 0 := by
    have : bitsToBinFieldEquiv k 0 = 0 := by
      unfold bitsToBinFieldEquiv bitsToPoly
      simp
    rw [← this, Equiv.symm_apply_apply]
  simp [h0]

lemma bfChar_add (k : ℕ) (u v : BinField k) :
    bfChar k (u + v) = bfChar k u * bfChar k v := by
  have hlin : (bitsToBinFieldEquiv k).symm (u + v) ⟨0, bfWidth_pos k⟩ =
      (bitsToBinFieldEquiv k).symm u ⟨0, bfWidth_pos k⟩ +
      (bitsToBinFieldEquiv k).symm v ⟨0, bfWidth_pos k⟩ := by
    have hadd : bitsToBinFieldEquiv k
        ((bitsToBinFieldEquiv k).symm u + (bitsToBinFieldEquiv k).symm v) = u + v := by
      have hpoly : bitsToPoly k ((bitsToBinFieldEquiv k).symm u + (bitsToBinFieldEquiv k).symm v) =
          bitsToPoly k ((bitsToBinFieldEquiv k).symm u) + bitsToPoly k ((bitsToBinFieldEquiv k).symm v) := by
        unfold bitsToPoly
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [Pi.add_apply, add_mul]
      change Ideal.Quotient.mk _ (bitsToPoly k _) = u + v
      rw [hpoly, map_add]
      exact congrArg₂ (· + ·) ((bitsToBinFieldEquiv k).apply_symm_apply u)
        ((bitsToBinFieldEquiv k).apply_symm_apply v)
    have heq := (bitsToBinFieldEquiv k).symm_apply_eq.mpr hadd.symm
    exact congrFun heq ⟨0, bfWidth_pos k⟩
  unfold bfChar
  rw [hlin]
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  set a := (bitsToBinFieldEquiv k).symm u ⟨0, bfWidth_pos k⟩
  set b := (bitsToBinFieldEquiv k).symm v ⟨0, bfWidth_pos k⟩
  rcases hz2 a with ha | ha <;> rcases hz2 b with hb | hb <;>
    rw [ha, hb] <;> simp [h11, h10]

lemma bfChar_sq (k : ℕ) (z : BinField k) : bfChar k z * bfChar k z = 1 := by
  unfold bfChar; split_ifs <;> norm_num

lemma bfChar_sum_mul (k : ℕ) (a : BinField k) :
    ∑ z : BinField k, bfChar k (a * z) = if a = 0 then (Fintype.card (BinField k) : ℝ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [bfChar_zero]
  · rw [if_neg ha]
    let z₀ : BinField k := a⁻¹
    have h1 : (bitsToBinFieldEquiv k).symm 1 ⟨0, bfWidth_pos k⟩ = 1 := by
      rw [← binFieldOfNat_one k]
      unfold binFieldOfNat
      simp
    have hneg : bfChar k (a * z₀) = -1 := by
      unfold bfChar
      rw [mul_inv_cancel₀ ha, h1]
      simp [show (1 : ZMod 2) ≠ 0 from by decide]
    have hshift : ∑ z : BinField k, bfChar k (a * z) =
        ∑ z : BinField k, bfChar k (a * (z + z₀)) :=
      (Equiv.sum_comp (Equiv.addRight z₀) (fun z => bfChar k (a * z))).symm
    have hmul : ∑ z : BinField k, bfChar k (a * (z + z₀)) =
        -(∑ z : BinField k, bfChar k (a * z)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [mul_add, bfChar_add, hneg]; ring
    linarith

lemma bfChar_sum_vec (k m : ℕ) (v : Fin m → BinField k) :
    ∑ x : Fin m → BinField k, bfChar k (∑ i : Fin m, x i * v i) =
      if v = 0 then ((Fintype.card (BinField k)) ^ m : ℝ) else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [bfChar_zero]
  · rw [if_neg hv]
    have hex : ∃ i₀ : Fin m, v i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    let δ : Fin m → BinField k := fun i => if i = i₀ then (v i₀)⁻¹ else 0
    have hdot : ∑ i : Fin m, δ i * v i = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [δ, inv_mul_cancel₀ hi₀]
      · intro i _ hi; simp [δ, hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h1 : (bitsToBinFieldEquiv k).symm 1 ⟨0, bfWidth_pos k⟩ = 1 := by
      rw [← binFieldOfNat_one k]; unfold binFieldOfNat; simp
    have hneg : bfChar k (∑ i : Fin m, δ i * v i) = -1 := by
      rw [hdot]; unfold bfChar; rw [h1]; simp
    have hshift : ∑ x : Fin m → BinField k, bfChar k (∑ i : Fin m, x i * v i) =
        ∑ x : Fin m → BinField k, bfChar k (∑ i : Fin m, (x + δ) i * v i) :=
      (Equiv.sum_comp (Equiv.addRight δ) _).symm
    have hmul : ∑ x : Fin m → BinField k, bfChar k (∑ i : Fin m, (x + δ) i * v i) =
        -(∑ x : Fin m → BinField k, bfChar k (∑ i : Fin m, x i * v i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hsplit : ∑ i : Fin m, (x + δ) i * v i =
          (∑ i : Fin m, x i * v i) + (∑ i : Fin m, δ i * v i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [Pi.add_apply, add_mul]
      rw [hsplit, bfChar_add, hneg]; ring
    linarith

lemma bf_parseval (k : ℕ) (f : BinField k → ℝ) (hsum : ∑ z : BinField k, f z = 1) :
    ∑ z : BinField k, (f z - 1 / (Fintype.card (BinField k) : ℝ)) ^ 2 =
      (1 / (Fintype.card (BinField k) : ℝ)) *
        ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0),
          (∑ z : BinField k, f z * bfChar k (a * z)) ^ 2 := by
  set Q : ℝ := (Fintype.card (BinField k) : ℝ)
  have hQ_pos : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  have hall : ∑ a : BinField k, (∑ z : BinField k, f z * bfChar k (a * z)) ^ 2 =
      Q * ∑ z : BinField k, f z ^ 2 := by
    have h1 : ∀ a : BinField k, (∑ z : BinField k, f z * bfChar k (a * z)) ^ 2 =
        ∑ z : BinField k, ∑ w : BinField k, f z * f w * bfChar k (a * (z + w)) := by
      intro a
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [mul_add, bfChar_add]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ z : BinField k, ∑ a : BinField k, ∑ w : BinField k, f z * f w * bfChar k (a * (z + w)) =
        ∑ w : BinField k, f z * f w * (∑ a : BinField k, bfChar k ((z + w) * a)) := by
      intro z
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [← Finset.mul_sum]
      refine congrArg (f z * f w * ·) (Finset.sum_congr rfl (fun a _ => by rw [mul_comm]))
    simp_rw [h2, bfChar_sum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hchar2 : ∀ w : BinField k, (z + w = 0) ↔ w = z := by
      intro w
      constructor
      · intro h
        have hzz : z + z = 0 := binField_add_self k z
        calc w = 0 + w := (zero_add w).symm
          _ = (z + z) + w := by rw [hzz]
          _ = z + (z + w) := add_assoc _ _ _
          _ = z + 0 := by rw [h]
          _ = z := add_zero z
      · intro h; subst h; exact binField_add_self k w
    rw [Finset.sum_eq_single z]
    · simp only [(hchar2 z).mpr rfl, ↓reduceIte]; ring
    · intro w _ hw
      have hne : z + w ≠ 0 := fun h => hw ((hchar2 w).mp h)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsplit : ∑ a : BinField k, (∑ z : BinField k, f z * bfChar k (a * z)) ^ 2 =
      1 + ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0),
            (∑ z : BinField k, f z * bfChar k (a * z)) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : BinField k))]
    have hzero : (∑ z : BinField k, f z * bfChar k (0 * z)) ^ 2 = 1 := by
      simp [bfChar_zero, hsum]
    have herase : (Finset.univ : Finset (BinField k)).erase 0 =
        Finset.univ.filter (fun a : BinField k => a ≠ 0) := by
      ext a; simp
    rw [hzero, herase]
  have hlhs : ∑ z : BinField k, (f z - 1 / Q) ^ 2 = (∑ z : BinField k, f z ^ 2) - 1 / Q := by
    have hexp : ∀ z : BinField k, (f z - 1 / Q) ^ 2 = f z ^ 2 - 2 / Q * f z + 1 / Q ^ 2 := by
      intro z; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ z : BinField k, f z ^ 2) - 2 / Q * 1 + Q * (1 / Q ^ 2) = _
    field_simp [hQ_pos.ne']; ring
  rw [hlhs]
  have hnz : ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0),
      (∑ z : BinField k, f z * bfChar k (a * z)) ^ 2 = Q * (∑ z : BinField k, f z ^ 2) - 1 := by
    linarith
  rw [hnz]
  field_simp [hQ_pos.ne']

theorem binFieldIP_strongExt_left (k m : ℕ)
    (μ ν : FinDist (Fin m → BinField k)) (k₁ k₂ : ℝ)
    (hμ : μ.HasMinEntropy k₁) (hν : ν.HasMinEntropy k₂) :
    FinDist.tvd
      ((μ.prod ν).map (fun p => (p.1, ∑ i : Fin m, p.1 i * p.2 i)))
      (μ.prod FinDist.univUniform) ≤
    (1 / 2 : ℝ) * Real.sqrt
      (((Fintype.card (BinField k) : ℝ) ^ (m + 1)) * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂)) := by
  classical
  set Q : ℝ := (Fintype.card (BinField k) : ℝ)
  have hQ_pos : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  let ip (x y : Fin m → BinField k) : BinField k := ∑ i : Fin m, x i * y i
  let condP (x : Fin m → BinField k) (z : BinField k) : ℝ :=
    ∑ y : Fin m → BinField k, if ip x y = z then ν.prob y else 0
  have hcond_sum : ∀ x, ∑ z : BinField k, condP x z = 1 := by
    intro x
    dsimp only [condP]
    rw [Finset.sum_comm]
    have h1 : ∀ y, ∑ z : BinField k, (if ip x y = z then ν.prob y else 0) = ν.prob y := by
      intro y; simp
    simp_rw [h1]; exact ν.sum_eq_one
  have hmap_prob : ∀ x z,
      ((μ.prod ν).map (fun p => (p.1, ip p.1 p.2))).prob (x, z) = μ.prob x * condP x z := by
    intro x z
    simp only [FinDist.map, FinDist.prod, condP, Finset.mul_sum]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : ip x y = z <;> simp [h]
    · intro x' _ hx'
      refine Finset.sum_eq_zero (fun y _ => ?_)
      have : (x', ip x' y) ≠ (x, z) := fun h => hx' (congrArg Prod.fst h)
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hl2 : ∑ x : Fin m → BinField k, μ.prob x * ∑ z : BinField k, (condP x z - 1 / Q) ^ 2 ≤
      Q ^ m * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂) := by
    have hrew : ∀ x, ∑ z : BinField k, (condP x z - 1 / Q) ^ 2 =
        (1 / Q) * ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0),
          (∑ y : Fin m → BinField k, ν.prob y * bfChar k (a * ip x y)) ^ 2 := by
      intro x
      rw [bf_parseval k (condP x) (hcond_sum x)]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      congr 1
      dsimp only [condP]
      have h1 : ∑ z : BinField k, (∑ y : Fin m → BinField k, if ip x y = z then ν.prob y else 0) * bfChar k (a * z) =
          ∑ y : Fin m → BinField k, ∑ z : BinField k, (if ip x y = z then ν.prob y * bfChar k (a * z) else 0) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => by split_ifs <;> ring))
      rw [h1]
      refine Finset.sum_congr rfl (fun y _ => by simp)
    simp_rw [hrew]
    calc
      ∑ x : Fin m → BinField k, μ.prob x *
          ((1 / Q) * ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0),
            (∑ y : Fin m → BinField k, ν.prob y * bfChar k (a * ip x y)) ^ 2)
        ≤ ∑ x : Fin m → BinField k, (2 : ℝ) ^ (-k₁) *
          ((1 / Q) * ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0),
            (∑ y : Fin m → BinField k, ν.prob y * bfChar k (a * ip x y)) ^ 2) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          exact mul_le_mul_of_nonneg_right (hμ x)
            (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      _ = (2 : ℝ) ^ (-k₁) * (1 / Q) *
          ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0),
            ∑ x : Fin m → BinField k, (∑ y : Fin m → BinField k, ν.prob y * bfChar k (a * ip x y)) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, mul_assoc]
      _ ≤ (2 : ℝ) ^ (-k₁) * (1 / Q) *
          ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0), (Q ^ m * (2 : ℝ) ^ (-k₂)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a ha => ?_)) (by positivity)
          have ha_ne : a ≠ 0 := (Finset.mem_filter.mp ha).2
          have hexp : ∑ x : Fin m → BinField k, (∑ y : Fin m → BinField k, ν.prob y * bfChar k (a * ip x y)) ^ 2 =
              ∑ y : Fin m → BinField k, ∑ y' : Fin m → BinField k,
                ν.prob y * ν.prob y' * ∑ x : Fin m → BinField k, bfChar k (∑ i : Fin m, x i * (a * (y i + y' i))) := by
            have hsq : ∀ x, (∑ y : Fin m → BinField k, ν.prob y * bfChar k (a * ip x y)) ^ 2 =
                ∑ y : Fin m → BinField k, ∑ y' : Fin m → BinField k,
                  ν.prob y * ν.prob y' * bfChar k (∑ i : Fin m, x i * (a * (y i + y' i))) := by
              intro x
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun y' _ => ?_)
              have hip : a * ip x y + a * ip x y' = ∑ i : Fin m, x i * (a * (y i + y' i)) := by
                dsimp only [ip]
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun i _ => by ring)
              rw [← hip, bfChar_add]; ring
            simp_rw [hsq]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y' _ => ?_)
            rw [← Finset.mul_sum]
          rw [hexp]
          simp_rw [bfChar_sum_vec]
          have hcollapse : ∀ y : Fin m → BinField k,
              ∑ y' : Fin m → BinField k,
                ν.prob y * ν.prob y' * (if (fun i => a * (y i + y' i)) = 0 then ((Fintype.card (BinField k)) ^ m : ℝ) else 0) =
              ν.prob y * ν.prob y * Q ^ m := by
            intro y
            have hchar2 : ∀ y' : Fin m → BinField k, (fun i => a * (y i + y' i)) = 0 ↔ y' = y := by
              intro y'
              constructor
              · intro h
                funext i
                have hi := mul_eq_zero.mp (congrFun h i)
                have hsum0 : y i + y' i = 0 := hi.resolve_left ha_ne
                have hyy : y i + y i = 0 := binField_add_self k (y i)
                calc y' i = 0 + y' i := (zero_add _).symm
                  _ = (y i + y i) + y' i := by rw [hyy]
                  _ = y i + (y i + y' i) := add_assoc _ _ _
                  _ = y i + 0 := by rw [hsum0]
                  _ = y i := add_zero _
              · intro h; subst h; funext i; simp [binField_add_self]
            rw [Finset.sum_eq_single y]
            · simp only [(hchar2 y).mpr rfl, ↓reduceIte]; rfl
            · intro y' _ hy'
              have hne : (fun i => a * (y i + y' i)) ≠ 0 := fun h => hy' ((hchar2 y').mp h)
              simp only [hne, ↓reduceIte, mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp_rw [hcollapse]
          rw [← Finset.sum_mul]
          have hsq_le : ∑ y : Fin m → BinField k, ν.prob y * ν.prob y ≤ (2 : ℝ) ^ (-k₂) := by
            calc ∑ y, ν.prob y * ν.prob y
                ≤ ∑ y, ν.prob y * (2 : ℝ) ^ (-k₂) :=
                  Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hν y) (ν.nonneg y))
              _ = (∑ y, ν.prob y) * (2 : ℝ) ^ (-k₂) := (Finset.sum_mul _ _ _).symm
              _ = (2 : ℝ) ^ (-k₂) := by rw [ν.sum_eq_one, one_mul]
          have := mul_le_mul_of_nonneg_right hsq_le (show 0 ≤ Q ^ m by positivity)
          linarith
      _ ≤ Q ^ m * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.filter (fun a : BinField k => a ≠ 0)).card : ℝ) ≤ Q := by
            exact Nat.cast_le.mpr (Finset.card_le_univ _)
          have h1 : (2 : ℝ) ^ (-k₁) * (1 / Q) *
              (((Finset.univ.filter (fun a : BinField k => a ≠ 0)).card : ℝ) * (Q ^ m * (2 : ℝ) ^ (-k₂))) ≤
              (2 : ℝ) ^ (-k₁) * (1 / Q) * (Q * (Q ^ m * (2 : ℝ) ^ (-k₂))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (show 0 ≤ Q ^ m * (2 : ℝ) ^ (-k₂) by positivity))
              (show 0 ≤ (2 : ℝ) ^ (-k₁) * (1 / Q) by positivity)
          have h2 : (2 : ℝ) ^ (-k₁) * (1 / Q) * (Q * (Q ^ m * (2 : ℝ) ^ (-k₂))) =
              Q ^ m * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂) := by
            field_simp [hQ_pos.ne']
          linarith
  unfold FinDist.tvd
  rw [Fintype.sum_prod_type]
  have hsum_eq : ∑ x : Fin m → BinField k, ∑ z : BinField k,
      |((μ.prod ν).map (fun p => (p.1, ip p.1 p.2))).prob (x, z) -
       (μ.prod FinDist.univUniform).prob (x, z)| =
      ∑ x : Fin m → BinField k, ∑ z : BinField k,
        Real.sqrt (μ.prob x) * (Real.sqrt (μ.prob x) * |condP x z - 1 / Q|) := by
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => ?_))
    rw [hmap_prob]
    change |μ.prob x * condP x z - μ.prob x * (1 / Q)| = _
    rw [← mul_sub, abs_mul, abs_of_nonneg (μ.nonneg x), ← mul_assoc, Real.mul_self_sqrt (μ.nonneg x)]
  rw [hsum_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin m → BinField k) × BinField k))
    (fun p => Real.sqrt (μ.prob p.1))
    (fun p => Real.sqrt (μ.prob p.1) * |condP p.1 p.2 - 1 / Q|)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
  have hA : ∑ x : Fin m → BinField k, ∑ _z : BinField k, (Real.sqrt (μ.prob x)) ^ 2 = Q := by
    have h1 : ∀ x, ∑ _z : BinField k, (Real.sqrt (μ.prob x)) ^ 2 = Q * μ.prob x := by
      intro x
      rw [Real.sq_sqrt (μ.nonneg x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [h1, ← Finset.mul_sum, μ.sum_eq_one, mul_one]
  have hB : ∑ x : Fin m → BinField k, ∑ z : BinField k,
      (Real.sqrt (μ.prob x) * |condP x z - 1 / Q|) ^ 2 =
      ∑ x : Fin m → BinField k, μ.prob x * ∑ z : BinField k, (condP x z - 1 / Q) ^ 2 := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [mul_pow, Real.sq_sqrt (μ.nonneg x), sq_abs]
  rw [hA, hB] at hcs
  have hsq_bound :
      (∑ x : Fin m → BinField k, ∑ z : BinField k,
        Real.sqrt (μ.prob x) * (Real.sqrt (μ.prob x) * |condP x z - 1 / Q|)) ^ 2 ≤
      Q ^ (m + 1) * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂) := by
    calc _ ≤ Q * (∑ x, μ.prob x * ∑ z, (condP x z - 1 / Q) ^ 2) := hcs
      _ ≤ Q * (Q ^ m * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂)) :=
          mul_le_mul_of_nonneg_left hl2 hQ_pos.le
      _ = Q ^ (m + 1) * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂) := by rw [pow_succ']; ring
  have hroot := Real.le_sqrt_of_sq_le hsq_bound
  linarith

theorem binFieldIP_strongExt_right (k m : ℕ)
    (μ ν : FinDist (Fin m → BinField k)) (k₁ k₂ : ℝ)
    (hμ : μ.HasMinEntropy k₁) (hν : ν.HasMinEntropy k₂) :
    FinDist.tvd
      ((μ.prod ν).map (fun p => (p.2, ∑ i : Fin m, p.1 i * p.2 i)))
      (ν.prod FinDist.univUniform) ≤
    (1 / 2 : ℝ) * Real.sqrt
      (((Fintype.card (BinField k) : ℝ) ^ (m + 1)) * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂)) := by
  classical
  have h := binFieldIP_strongExt_left k m ν μ k₂ k₁ hν hμ
  have hprob : ∀ p,
      ((μ.prod ν).map (fun p => (p.2, ∑ i : Fin m, p.1 i * p.2 i))).prob p =
      ((ν.prod μ).map (fun p => (p.1, ∑ i : Fin m, p.1 i * p.2 i))).prob p := by
    rintro ⟨y, z⟩
    simp only [FinDist.map, FinDist.prod]
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y' _ => Finset.sum_congr rfl (fun x' _ => ?_))
    have hcomm : (∑ i : Fin m, x' i * y' i) = ∑ i : Fin m, y' i * x' i :=
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [hcomm, mul_comm]
  have heq : ((μ.prod ν).map (fun p => (p.2, ∑ i : Fin m, p.1 i * p.2 i))) =
      ((ν.prod μ).map (fun p => (p.1, ∑ i : Fin m, p.1 i * p.2 i))) := by
    cases h1 : ((μ.prod ν).map (fun p => (p.2, ∑ i : Fin m, p.1 i * p.2 i)))
    cases h2 : ((ν.prod μ).map (fun p => (p.1, ∑ i : Fin m, p.1 i * p.2 i)))
    congr 1
    funext p
    have := hprob p
    rwa [h1, h2] at this
  rw [heq]
  have hmul : ((Fintype.card (BinField k) : ℝ) ^ (m + 1)) * (2 : ℝ) ^ (-k₂) * (2 : ℝ) ^ (-k₁) =
      ((Fintype.card (BinField k) : ℝ) ^ (m + 1)) * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂) := by ring
  rwa [hmul] at h

end LeafA
end

section

open scoped BigOperators
open Finset Erdos78CZ16

namespace LeafA

def gf2IPLoop (k x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let L := bfWidth k
    let xi := (x / 2 ^ (i * L)) % 2 ^ L
    let yi := (y / 2 ^ (i * L)) % 2 ^ L
    gf2Add L (gf2IPLoop k x y i) (gf2Mul k xi yi)

def gf2IP (k m x y : ℕ) : ℕ := gf2IPLoop k x y m

lemma gf2IPLoop_lt (k x y i : ℕ) : gf2IPLoop k x y i < 2 ^ bfWidth k := by
  cases i with
  | zero => simp only [gf2IPLoop]; positivity
  | succ i => exact gf2Add_lt _ _ _

lemma gf2IP_lt (k m x y : ℕ) : gf2IP k m x y < 2 ^ bfWidth k :=
  gf2IPLoop_lt k x y m

lemma binFieldOfNat_gf2IPLoop (k x y : ℕ) : ∀ m : ℕ,
    binFieldOfNat k (gf2IPLoop k x y m) =
      ∑ i ∈ range m,
        binFieldOfNat k ((x / 2 ^ (i * bfWidth k)) % 2 ^ bfWidth k) *
        binFieldOfNat k ((y / 2 ^ (i * bfWidth k)) % 2 ^ bfWidth k)
  | 0 => by simp [gf2IPLoop, binFieldOfNat_zero]
  | m + 1 => by
    simp only [gf2IPLoop, binFieldOfNat_gf2Add, binFieldOfNat_gf2Mul,
      binFieldOfNat_gf2IPLoop k x y m, Finset.sum_range_succ]

lemma binFieldOfNat_gf2IP (k m x y : ℕ) :
    binFieldOfNat k (gf2IP k m x y) =
      ∑ i : Fin m,
        binFieldOfNat k ((x / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k) *
        binFieldOfNat k ((y / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k) := by
  unfold gf2IP
  rw [binFieldOfNat_gf2IPLoop, ← Fin.sum_univ_eq_sum_range]

end LeafA
end

section

open scoped BigOperators
open Finset ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16

namespace LeafA

section GenericRuns

variable {X A : Type} [BitstringEncoding A] {e : X → A}

lemma runs_pow3 {k : X → ℕ} (hk : Runs e k)
    (hle : ∀ x, k x ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => 3 ^ k x) :=
  (Runs.const 3).pow hk hle (fun x => by
    have h1 : 2 ^ 2 ≤ 2 ^ len (e x) := Nat.pow_le_pow_right (by decide) (hlen2 x)
    omega)

lemma runs_bfWidth {k : X → ℕ} (hk : Runs e k)
    (hle : ∀ x, k x ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => bfWidth (k x)) :=
  (Runs.const 2).mul (runs_pow3 hk hle hlen2)

lemma runs_natLog3 {m : X → ℕ} (hm : Runs e m)
    (hle : ∀ x, m x + 1 ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => Nat.log 3 (m x)) := by
  let N : X → ℕ := fun x => m x + 1
  have hN : Runs e N := hm.add (Runs.const 1)
  have hv : ∀ x, Nat.log 3 (m x) ≤ N x := by
    intro x
    have h1 : Nat.log 3 (m x) ≤ m x := Nat.log_le_self 3 (m x)
    dsimp only [N]; omega
  have hpow : Runs (index e N) (fun t => 3 ^ (t.2.val + 1)) := by
    refine runs_pow3 (ix.add (Runs.const 1)) ?_ ?_
    · intro t
      have h1 : t.2.val < m t.1 + 1 := t.2.isLt
      have h2 := hle t.1
      have h3 := indlen e N t
      omega
    · intro t
      exact (hlen2 t.1).trans (indlen e N t)
  have hg : Runs (index e N) (fun t => decide (m t.1 < 3 ^ (t.2.val + 1))) :=
    (hm.weaken N).lt hpow
  refine Runs.find (g := fun x i => m x < 3 ^ (i + 1)) hN hle hv hg ?_
  intro x i _ hi
  constructor
  · intro hlt
    by_contra hne
    have hlt' : i + 1 ≤ Nat.log 3 (m x) := by omega
    have hm_pos : m x ≠ 0 := by
      intro hz; rw [hz, Nat.log_zero_right] at hlt'; omega
    have h1 : 3 ^ (i + 1) ≤ 3 ^ Nat.log 3 (m x) := Nat.pow_le_pow_right (by decide) hlt'
    have h2 : 3 ^ Nat.log 3 (m x) ≤ m x := Nat.pow_log_le_self 3 hm_pos
    omega
  · intro heq
    rw [← heq]
    by_cases hm0 : m x = 0
    · rw [hm0, Nat.log_zero_right]; decide
    · exact Nat.lt_pow_succ_log_self (by decide : 1 < 3) (m x)

lemma runs_gf2Add {L u v : X → ℕ}
    (hL : Runs e L) (hu : Runs e u) (hv : Runs e v)
    (hL_le : ∀ x, L x ≤ len (e x)) (hlen1 : ∀ x, 0 < len (e x)) :
    Runs e (fun x => gf2Add (L x) (u x) (v x)) := by
  unfold gf2Add
  have hbitU : Runs (index e L) (fun t => (u t.1).testBit t.2.val) := (hu.weaken L).bit ix
  have hbitV : Runs (index e L) (fun t => (v t.1).testBit t.2.val) := (hv.weaken L).bit ix
  have hneq : Runs (index e L) (fun t => decide ((u t.1).testBit t.2.val ≠ (v t.1).testBit t.2.val)) :=
    (hbitU.bin (fun a b => xor a b) hbitV).eqv (fun t => by
      cases (u t.1).testBit t.2.val <;> cases (v t.1).testBit t.2.val <;> decide)
  have hpow2 : Runs (index e L) (fun t => 2 ^ t.2.val) :=
    Runs.two ix
      (fun t => le_trans (le_of_lt t.2.isLt) ((hL_le t.1).trans (indlen e L t)))
      (fun t => lt_of_lt_of_le (hlen1 t.1) (indlen e L t))
  have hterm : Runs (index e L) (fun t => if (u t.1).testBit t.2.val ≠ (v t.1).testBit t.2.val then 2 ^ t.2.val else 0) :=
    (hneq.branch hpow2 (Runs.const 0)).eqv (fun t => by simp only [decide_eq_true_eq])
  refine Runs.sum hL hL_le hterm ?_
  intro x i hi
  split_ifs
  · exact Nat.pow_le_pow_right (by decide) (le_trans (le_of_lt hi) (hL_le x))
  · exact Nat.zero_le _

lemma runs_gf2MulX {k u : X → ℕ}
    (hk : Runs e k) (hu : Runs e u)
    (hL_le : ∀ x, bfWidth (k x) ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => gf2MulX (k x) (u x)) := by
  have hk_le : ∀ x, k x ≤ len (e x) := fun x => by
    have h1 : k x < 3 ^ k x := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k x < bfWidth (k x) := bfHalf_lt_bfWidth (k x)
    have h3 := hL_le x
    omega
  have hM_le : ∀ x, 3 ^ k x ≤ len (e x) := fun x =>
    le_trans (le_of_lt (bfHalf_lt_bfWidth (k x))) (hL_le x)
  have hlen1 : ∀ x, 0 < len (e x) := fun x => by have := hlen2 x; omega
  have hL : Runs e (fun x => bfWidth (k x)) := runs_bfWidth hk hk_le hlen2
  have hM : Runs e (fun x => 3 ^ k x) := runs_pow3 hk hk_le hlen2
  have h2L : Runs e (fun x => 2 ^ bfWidth (k x)) := Runs.two hL hL_le hlen1
  have h2M : Runs e (fun x => 2 ^ (3 ^ k x)) := Runs.two hM hM_le hlen1
  have hs : Runs e (fun x => (2 * (u x % 2 ^ bfWidth (k x))) % 2 ^ bfWidth (k x)) :=
    ((Runs.const 2).mul (hu.mod h2L)).mod h2L
  have hcond : Runs e (fun x => (u x).testBit (bfWidth (k x) - 1)) :=
    hu.bit (hL.sub (Runs.const 1))
  have hadd : Runs e (fun x => gf2Add (bfWidth (k x)) ((2 * (u x % 2 ^ bfWidth (k x))) % 2 ^ bfWidth (k x)) (2 ^ (3 ^ k x) + 1)) :=
    runs_gf2Add hL hs (h2M.add (Runs.const 1)) hL_le hlen1
  exact (hcond.branch hadd hs).eqv (fun x => by rfl)

lemma runs_gf2Mul {k u v : X → ℕ}
    (hk : Runs e k) (hu : Runs e u) (hv : Runs e v)
    (hL_le : ∀ x, bfWidth (k x) ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => gf2Mul (k x) (u x) (v x)) := by
  have hk_le : ∀ x, k x ≤ len (e x) := fun x => by
    have h1 : k x < 3 ^ k x := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k x < bfWidth (k x) := bfHalf_lt_bfWidth (k x)
    have h3 := hL_le x
    omega
  have hlen1 : ∀ x, 0 < len (e x) := fun x => by have := hlen2 x; omega
  have hL : Runs e (fun x => bfWidth (k x)) := runs_bfWidth hk hk_le hlen2
  have h2L : Runs e (fun x => 2 ^ bfWidth (k x)) := Runs.two hL hL_le hlen1
  let Lfn : X → ℕ := fun x => bfWidth (k x)
  let f : X → ℕ → ℕ := fun x i => gf2MulLoop (k x) (u x) (v x) i
  have hloop : Runs e (fun x => f x (Lfn x)) := by
    refine Runs.loop (f := f) hL hL_le ?_ ?_ ?_
    · exact ((Runs.const 0).add (h2L.mul (hu.mod h2L))).eqv (fun x => by rfl)
    · have hkU : Runs (extend e Lfn f) (fun t => k t.1) := hk.up Lfn f
      have hvU : Runs (extend e Lfn f) (fun t => v t.1) := hv.up Lfn f
      have hLU : Runs (extend e Lfn f) (fun t => bfWidth (k t.1)) := hL.up Lfn f
      have h2LU : Runs (extend e Lfn f) (fun t => 2 ^ bfWidth (k t.1)) := h2L.up Lfn f
      have hL_leU : ∀ t : Domain Lfn, bfWidth (k t.1) ≤ len (extend e Lfn f t) :=
        fun t => (hL_le t.1).trans (extlen e Lfn f t)
      have hlen1U : ∀ t : Domain Lfn, 0 < len (extend e Lfn f t) :=
        fun t => lt_of_lt_of_le (hlen1 t.1) (extlen e Lfn f t)
      have hlen2U : ∀ t : Domain Lfn, 2 ≤ len (extend e Lfn f t) :=
        fun t => (hlen2 t.1).trans (extlen e Lfn f t)
      have hst : Runs (extend e Lfn f) (fun t => f t.1 t.2.val) := acc
      have hacc : Runs (extend e Lfn f) (fun t => f t.1 t.2.val % 2 ^ bfWidth (k t.1)) := hst.mod h2LU
      have hcur : Runs (extend e Lfn f) (fun t => f t.1 t.2.val / 2 ^ bfWidth (k t.1)) := hst.div h2LU
      have hbit : Runs (extend e Lfn f) (fun t => (v t.1).testBit t.2.val) := hvU.bit axis
      have hacc' : Runs (extend e Lfn f) (fun t =>
          if (v t.1).testBit t.2.val then gf2Add (bfWidth (k t.1)) (f t.1 t.2.val % 2 ^ bfWidth (k t.1))
            (f t.1 t.2.val / 2 ^ bfWidth (k t.1))
          else f t.1 t.2.val % 2 ^ bfWidth (k t.1)) :=
        hbit.branch (runs_gf2Add hLU hacc hcur hL_leU hlen1U) hacc
      have hcur' : Runs (extend e Lfn f) (fun t => gf2MulX (k t.1) (f t.1 t.2.val / 2 ^ bfWidth (k t.1))) :=
        runs_gf2MulX hkU hcur hL_leU hlen2U
      exact (hacc'.add (h2LU.mul hcur')).eqv (fun t => by rfl)
    · intro x i hi
      dsimp only [f, gf2MulLoop, gf2MulStep]
      set L := bfWidth (k x)
      set st := gf2MulLoop (k x) (u x) (v x) i
      set acc' := if (v x).testBit i then gf2Add L (st % 2 ^ L) (st / 2 ^ L) else st % 2 ^ L
      set cur' := gf2MulX (k x) (st / 2 ^ L)
      have hacc'_lt : acc' < 2 ^ L := by
        dsimp only [acc']
        split_ifs
        · exact gf2Add_lt _ _ _
        · exact Nat.mod_lt _ (by positivity)
      have hcur'_lt : cur' < 2 ^ L := gf2MulX_lt (k x) _
      have h1 : acc' + 2 ^ L * cur' < 2 ^ (2 * L) := by
        have hmul : 2 ^ L * (cur' + 1) ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_left _ hcur'_lt
        rw [mul_add, mul_one, ← pow_add, ← two_mul] at hmul
        omega
      have h2 : 2 ^ (2 * L) ≤ 2 ^ (2 * len (e x)) :=
        Nat.pow_le_pow_right (by decide) (by have := hL_le x; omega)
      exact lt_of_lt_of_le h1 (h2.trans_lt (bound_two (len (e x))) |>.le)
  exact (hloop.mod h2L).eqv (fun x => by rfl)

lemma runs_gf2PolyEval {k d x r : X → ℕ}
    (hk : Runs e k) (hd : Runs e d) (hx : Runs e x) (hr : Runs e r)
    (hd_le : ∀ s, d s + 1 ≤ len (e s))
    (hL_le : ∀ s, bfWidth (k s) ≤ len (e s))
    (hdL_le : ∀ s, d s * bfWidth (k s) ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => gf2PolyEval (k s) (d s) (x s) (r s)) := by
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s
    omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL : Runs e (fun s => bfWidth (k s)) := runs_bfWidth hk hk_le hlen2
  have h2L : Runs e (fun s => 2 ^ bfWidth (k s)) := Runs.two hL hL_le hlen1
  let N : X → ℕ := fun s => d s + 1
  let f : X → ℕ → ℕ := fun s j => gf2PolyEvalLoop (k s) (d s) (x s) (r s) j
  have hN : Runs e N := hd.add (Runs.const 1)
  refine (Runs.loop (f := f) hN hd_le ?_ ?_ ?_).eqv (fun s => by rfl)
  · exact (Runs.const 0).eqv (fun s => by rfl)
  · have hkU : Runs (extend e N f) (fun t => k t.1) := hk.up N f
    have hdU : Runs (extend e N f) (fun t => d t.1) := hd.up N f
    have hxU : Runs (extend e N f) (fun t => x t.1) := hx.up N f
    have hrU : Runs (extend e N f) (fun t => r t.1) := hr.up N f
    have hLU : Runs (extend e N f) (fun t => bfWidth (k t.1)) := hL.up N f
    have h2LU : Runs (extend e N f) (fun t => 2 ^ bfWidth (k t.1)) := h2L.up N f
    have hL_leU : ∀ t : Domain N, bfWidth (k t.1) ≤ len (extend e N f t) :=
      fun t => (hL_le t.1).trans (extlen e N f t)
    have hlen1U : ∀ t : Domain N, 0 < len (extend e N f t) :=
      fun t => lt_of_lt_of_le (hlen1 t.1) (extlen e N f t)
    have hlen2U : ∀ t : Domain N, 2 ≤ len (extend e N f t) :=
      fun t => (hlen2 t.1).trans (extlen e N f t)
    have hexp : Runs (extend e N f) (fun t => (d t.1 - t.2.val) * bfWidth (k t.1)) :=
      (hdU.sub axis).mul hLU
    have hexp_le : ∀ t : Domain N, (d t.1 - t.2.val) * bfWidth (k t.1) ≤ len (extend e N f t) := by
      intro t
      have h1 : (d t.1 - t.2.val) * bfWidth (k t.1) ≤ d t.1 * bfWidth (k t.1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      exact (h1.trans (hdL_le t.1)).trans (extlen e N f t)
    have h2exp : Runs (extend e N f) (fun t => 2 ^ ((d t.1 - t.2.val) * bfWidth (k t.1))) :=
      Runs.two hexp hexp_le hlen1U
    have hcoeff : Runs (extend e N f) (fun t => (x t.1 / 2 ^ ((d t.1 - t.2.val) * bfWidth (k t.1))) % 2 ^ bfWidth (k t.1)) :=
      (hxU.div h2exp).mod h2LU
    have hmul : Runs (extend e N f) (fun t => gf2Mul (k t.1) (f t.1 t.2.val) (r t.1)) :=
      runs_gf2Mul hkU acc hrU hL_leU hlen2U
    exact (runs_gf2Add hLU hmul hcoeff hL_leU hlen1U).eqv (fun t => by rfl)
  · intro s j _
    have h1 : f s (j + 1) < 2 ^ bfWidth (k s) := gf2Add_lt _ _ _
    have h2 : 2 ^ bfWidth (k s) ≤ 2 ^ (2 * len (e s)) :=
      Nat.pow_le_pow_right (by decide) (by have := hL_le s; omega)
    exact lt_of_lt_of_le h1 (le_of_lt (lt_of_le_of_lt h2 (bound_two (len (e s)))))

lemma runs_gf2TruncExt {k d m r a b y : X → ℕ}
    (hk : Runs e k) (hd : Runs e d) (hm : Runs e m)
    (hr : Runs e r) (ha : Runs e a) (hb : Runs e b) (hy : Runs e y)
    (hd_le : ∀ s, d s + 1 ≤ len (e s))
    (hL_le : ∀ s, bfWidth (k s) ≤ len (e s))
    (hdL_le : ∀ s, d s * bfWidth (k s) ≤ len (e s))
    (hm_le : ∀ s, m s ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => gf2TruncExt (k s) (d s) (m s) (r s) (a s) (b s) (y s)) := by
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s
    omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL : Runs e (fun s => bfWidth (k s)) := runs_bfWidth hk hk_le hlen2
  have hpe := runs_gf2PolyEval hk hd hy hr hd_le hL_le hdL_le hlen2
  have hmul := runs_gf2Mul hk ha hpe hL_le hlen2
  have hadd := runs_gf2Add hL hmul hb hL_le hlen1
  have h2m : Runs e (fun s => 2 ^ m s) := Runs.two hm hm_le hlen1
  exact (hadd.mod h2m).eqv (fun s => by rfl)

end GenericRuns

end LeafA
end

section GenericRunsIP

open scoped BigOperators
open Finset ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16

namespace LeafA

variable {X A : Type} [BitstringEncoding A] {e : X → A}

lemma runs_gf2IP {k m x y : X → ℕ}
    (hk : Runs e k) (hm : Runs e m) (hx : Runs e x) (hy : Runs e y)
    (hm_le : ∀ s, m s ≤ len (e s))
    (hL_le : ∀ s, bfWidth (k s) ≤ len (e s))
    (hmL_le : ∀ s, m s * bfWidth (k s) ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => gf2IP (k s) (m s) (x s) (y s)) := by
  let f (s : X) (i : ℕ) : ℕ := gf2IPLoop (k s) (x s) (y s) i
  change Runs e (fun s => f s (m s))
  apply Runs.loop (f := f) hm hm_le
  · exact (Runs.const 0).eqv (fun _ => rfl)
  · have hkU : Runs (extend e m f) (fun t => k t.1) := hk.up m f
    have hxU : Runs (extend e m f) (fun t => x t.1) := hx.up m f
    have hyU : Runs (extend e m f) (fun t => y t.1) := hy.up m f
    have hL_leU : ∀ t : Domain m, bfWidth (k t.1) ≤ len (extend e m f t) := fun t =>
      (hL_le t.1).trans (extlen e m f t)
    have hlen2U : ∀ t : Domain m, 2 ≤ len (extend e m f t) := fun t =>
      (hlen2 t.1).trans (extlen e m f t)
    have hlen1U : ∀ t : Domain m, 0 < len (extend e m f t) := fun t => by
      have := hlen2U t; omega
    have hk_leU : ∀ t : Domain m, k t.1 ≤ len (extend e m f t) := fun t => by
      have h1 : k t.1 < 3 ^ k t.1 := Nat.lt_pow_self (by decide : 1 < 3)
      have h2 : 3 ^ k t.1 < bfWidth (k t.1) := bfHalf_lt_bfWidth (k t.1)
      have h3 := hL_leU t
      omega
    have hLU : Runs (extend e m f) (fun t => bfWidth (k t.1)) := runs_bfWidth hkU hk_leU hlen2U
    have h2LU : Runs (extend e m f) (fun t => 2 ^ bfWidth (k t.1)) := Runs.two hLU hL_leU hlen1U
    have hiLU : Runs (extend e m f) (fun t => t.2.val * bfWidth (k t.1)) := axis.mul hLU
    have hiL_leU : ∀ t : Domain m, t.2.val * bfWidth (k t.1) ≤ len (extend e m f t) := fun t => by
      have h1 : t.2.val ≤ m t.1 := le_of_lt t.2.isLt
      have h2 : t.2.val * bfWidth (k t.1) ≤ m t.1 * bfWidth (k t.1) := Nat.mul_le_mul_right _ h1
      exact h2.trans ((hmL_le t.1).trans (extlen e m f t))
    have h2iLU : Runs (extend e m f) (fun t => 2 ^ (t.2.val * bfWidth (k t.1))) :=
      Runs.two hiLU hiL_leU hlen1U
    have hxi : Runs (extend e m f) (fun t => (x t.1 / 2 ^ (t.2.val * bfWidth (k t.1))) % 2 ^ bfWidth (k t.1)) :=
      (hxU.div h2iLU).mod h2LU
    have hyi : Runs (extend e m f) (fun t => (y t.1 / 2 ^ (t.2.val * bfWidth (k t.1))) % 2 ^ bfWidth (k t.1)) :=
      (hyU.div h2iLU).mod h2LU
    have hmul : Runs (extend e m f) (fun t =>
        gf2Mul (k t.1) ((x t.1 / 2 ^ (t.2.val * bfWidth (k t.1))) % 2 ^ bfWidth (k t.1))
          ((y t.1 / 2 ^ (t.2.val * bfWidth (k t.1))) % 2 ^ bfWidth (k t.1))) :=
      runs_gf2Mul hkU hxi hyi hL_leU hlen2U
    exact (runs_gf2Add hLU acc hmul hL_leU hlen1U).eqv (fun _ => rfl)
  · intro s i _
    have h1 : f s (i + 1) < 2 ^ bfWidth (k s) := gf2IPLoop_lt _ _ _ _
    have h2 : 2 ^ bfWidth (k s) ≤ 2 ^ (2 * len (e s)) :=
      Nat.pow_le_pow_right (by decide) (by have := hL_le s; omega)
    exact lt_of_lt_of_le h1 (le_of_lt (lt_of_le_of_lt h2 (bound_two (len (e s)))))

end LeafA
end GenericRunsIP

end Mod_BinField

section Mod_Alg2


namespace LeafDAlg2

open scoped BigOperators
open Filter Finset ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith
open CohenPT Erdos78CZ16 LeafA

section DistUtils

private lemma finDist_ext {α : Type*} [Fintype α] {μ ν : FinDist α}
    (h : ∀ x, μ.prob x = ν.prob x) : μ = ν := by
  cases μ; cases ν; congr 1; exact funext h

noncomputable def distToUnif {Ω Γ Δ : Type*} [Fintype Ω] [Fintype Γ] [Fintype Δ]
    [Nonempty Δ] [DecidableEq Γ] [DecidableEq Δ]
    (μ : FinDist Ω) (g : Ω → Γ × Δ) : ℝ :=
  FinDist.tvd (μ.map g) ((μ.map (Prod.fst ∘ g)).prod FinDist.univUniform)

private lemma distToUnif_le_one {Ω Γ Δ : Type*} [Fintype Ω] [Fintype Γ] [Fintype Δ]
    [Nonempty Δ] [DecidableEq Γ] [DecidableEq Δ]
    (μ : FinDist Ω) (g : Ω → Γ × Δ) : distToUnif μ g ≤ 1 := by
  unfold distToUnif FinDist.tvd
  set P := μ.map g
  set Q := (μ.map (Prod.fst ∘ g)).prod (FinDist.univUniform (α := Δ))
  have hle : ∑ x : Γ × Δ, |P.prob x - Q.prob x| ≤ ∑ x : Γ × Δ, (P.prob x + Q.prob x) := by
    refine sum_le_sum (fun x _ => ?_)
    have hp := P.nonneg x; have hq := Q.nonneg x
    rw [abs_le]; constructor <;> linarith
  rw [sum_add_distrib, P.sum_eq_one, Q.sum_eq_one] at hle
  linarith

private lemma distToUnif_triangle {Ω Γ Δ : Type*} [Fintype Ω] [Fintype Γ] [Fintype Δ]
    [Nonempty Δ] [DecidableEq Γ] [DecidableEq Δ]
    (μ ν : FinDist Ω) (g : Ω → Γ × Δ) :
    distToUnif μ g ≤ distToUnif ν g + 2 * FinDist.tvd μ ν := by
  unfold distToUnif
  have h1 : FinDist.tvd (μ.map g) (ν.map g) ≤ FinDist.tvd μ ν :=
    FinDist.tvd_map_le μ ν g
  have h2 : FinDist.tvd ((ν.map (Prod.fst ∘ g)).prod (FinDist.univUniform (α := Δ)))
      ((μ.map (Prod.fst ∘ g)).prod (FinDist.univUniform (α := Δ))) ≤ FinDist.tvd μ ν := by
    calc FinDist.tvd ((ν.map (Prod.fst ∘ g)).prod (FinDist.univUniform (α := Δ)))
          ((μ.map (Prod.fst ∘ g)).prod (FinDist.univUniform (α := Δ)))
        ≤ FinDist.tvd (ν.map (Prod.fst ∘ g)) (μ.map (Prod.fst ∘ g)) +
          FinDist.tvd (FinDist.univUniform (α := Δ)) FinDist.univUniform :=
          FinDist.tvd_prod_le _ _ _ _
      _ = FinDist.tvd (ν.map (Prod.fst ∘ g)) (μ.map (Prod.fst ∘ g)) := by
          simp [FinDist.tvd]
      _ ≤ FinDist.tvd ν μ := FinDist.tvd_map_le ν μ (Prod.fst ∘ g)
      _ = FinDist.tvd μ ν := FinDist.tvd_symm ν μ
  have ht1 := FinDist.tvd_triangle (μ.map g) (ν.map g)
    ((ν.map (Prod.fst ∘ g)).prod FinDist.univUniform)
  have ht2 := FinDist.tvd_triangle (μ.map g)
    ((ν.map (Prod.fst ∘ g)).prod FinDist.univUniform)
    ((μ.map (Prod.fst ∘ g)).prod FinDist.univUniform)
  linarith

private lemma distToUnif_convex_le {ι Ω Γ Δ : Type*}
    [Fintype Ω] [Fintype Γ] [Fintype Δ] [Nonempty Δ] [DecidableEq Γ] [DecidableEq Δ]
    (S : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (P : FinDist Ω) (μ : ι → FinDist Ω)
    (hP : ∀ ω, P.prob ω = ∑ i ∈ S, w i * (μ i).prob ω)
    (g : Ω → Γ × Δ) :
    distToUnif P g ≤ ∑ i ∈ S, w i * distToUnif (μ i) g := by
  unfold distToUnif FinDist.tvd
  have hmap : ∀ (x : Γ × Δ),
      (P.map g).prob x = ∑ i ∈ S, w i * ((μ i).map g).prob x := by
    intro x
    simp only [FinDist.map, hP]
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    rw [mul_sum]
  have hprod : ∀ (x : Γ × Δ),
      ((P.map (Prod.fst ∘ g)).prod FinDist.univUniform).prob x =
      ∑ i ∈ S, w i * (((μ i).map (Prod.fst ∘ g)).prod FinDist.univUniform).prob x := by
    intro x
    simp only [FinDist.prod, FinDist.map, hP]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← mul_sum, mul_assoc]
  have hpt : ∀ x : Γ × Δ,
      |(P.map g).prob x - ((P.map (Prod.fst ∘ g)).prod FinDist.univUniform).prob x| ≤
      ∑ i ∈ S, w i * |((μ i).map g).prob x -
        (((μ i).map (Prod.fst ∘ g)).prod FinDist.univUniform).prob x| := by
    intro x
    rw [hmap x, hprod x, ← Finset.sum_sub_distrib]
    calc |∑ i ∈ S, (w i * ((μ i).map g).prob x -
            w i * (((μ i).map (Prod.fst ∘ g)).prod FinDist.univUniform).prob x)|
        ≤ ∑ i ∈ S, |w i * ((μ i).map g).prob x -
            w i * (((μ i).map (Prod.fst ∘ g)).prod FinDist.univUniform).prob x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S, w i * |((μ i).map g).prob x -
            (((μ i).map (Prod.fst ∘ g)).prod FinDist.univUniform).prob x| := by
          refine sum_congr rfl (fun i hi => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
  calc (1 / 2 : ℝ) * ∑ x : Γ × Δ,
        |(P.map g).prob x - ((P.map (Prod.fst ∘ g)).prod FinDist.univUniform).prob x|
      ≤ (1 / 2 : ℝ) * ∑ x : Γ × Δ, ∑ i ∈ S, w i * |((μ i).map g).prob x -
          (((μ i).map (Prod.fst ∘ g)).prod FinDist.univUniform).prob x| :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => hpt x)) (by norm_num)
    _ = ∑ i ∈ S, w i * ((1 / 2 : ℝ) * ∑ x : Γ × Δ, |((μ i).map g).prob x -
          (((μ i).map (Prod.fst ∘ g)).prod FinDist.univUniform).prob x|) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl (fun i _ => ?_)
        rw [← mul_sum]; ring

noncomputable def bindDist {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (K : α → FinDist β) : FinDist (α × β) where
  prob p := μ.prob p.1 * (K p.1).prob p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) ((K p.1).nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have h : ∀ a : α, ∑ b : β, μ.prob a * (K a).prob b = μ.prob a := fun a => by
      rw [← mul_sum, (K a).sum_eq_one, mul_one]
    simp_rw [h, μ.sum_eq_one]

private lemma tvd_bindDist_left {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ μ₂ : FinDist α) (K : α → FinDist β) :
    FinDist.tvd (bindDist μ₁ K) (bindDist μ₂ K) = FinDist.tvd μ₁ μ₂ := by
  unfold FinDist.tvd bindDist
  dsimp only
  rw [Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl (fun a _ => ?_)
  have h : ∀ b : β, |μ₁.prob a * (K a).prob b - μ₂.prob a * (K a).prob b| =
      |μ₁.prob a - μ₂.prob a| * (K a).prob b := fun b => by
    rw [← sub_mul, abs_mul, abs_of_nonneg ((K a).nonneg b)]
  simp_rw [h, ← mul_sum, (K a).sum_eq_one, mul_one]

private lemma markov_kernel_convex_eval {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    (K : U → FinDist V) (u₀ : U) (h : V → ℝ) :
    ∑ f : U → V, (∏ u : U, (K u).prob (f u)) * h (f u₀) =
      ∑ v : V, (K u₀).prob v * h v := by
  classical
  let g : U → V → ℝ := fun u v => (K u).prob v * (if u = u₀ then h v else 1)
  have h1 : ∀ f : U → V, ∏ u : U, g u (f u) = (∏ u : U, (K u).prob (f u)) * h (f u₀) := by
    intro f
    simp only [g, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single u₀]
    · simp
    · intro u _ hu; simp [hu]
    · intro hm; exact absurd (mem_univ u₀) hm
  simp_rw [← h1, ← Fintype.prod_sum]
  rw [Finset.prod_eq_single u₀]
  · simp [g]
  · intro u _ hu
    simp only [g, hu, ↓reduceIte, mul_one, (K u).sum_eq_one]
  · intro hm; exact absurd (mem_univ u₀) hm

private lemma markov_kernel_weights_nonneg {U V : Type*} [Fintype U] [Fintype V]
    (K : U → FinDist V) (f : U → V) :
    0 ≤ ∏ u : U, (K u).prob (f u) :=
  Finset.prod_nonneg (fun u _ => (K u).nonneg (f u))

private lemma markov_kernel_weights_sum {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    (K : U → FinDist V) :
    ∑ f : U → V, ∏ u : U, (K u).prob (f u) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one (fun u _ => (K u).sum_eq_one)

private lemma div_mul_one_div_self {a b : ℝ} (ha : a ≠ 0) : a / b * (1 / a) = 1 / b := by
  field_simp [ha]

private lemma nat_mod_mul_pow2 (u p q : ℕ) :
    u % (2 ^ p * 2 ^ q) = u % 2 ^ p + ((u / 2 ^ p) % 2 ^ q) * 2 ^ p := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [← pow_add, Nat.testBit_mod_two_pow]
  have hdisj : ∀ k, (u % 2 ^ p + ((u / 2 ^ p) % 2 ^ q) * 2 ^ p).testBit k =
      if k < p then u.testBit k else if k < p + q then u.testBit k else false := by
    intro k
    by_cases hk : k < p
    · rw [if_pos hk]
      have hmod_lt : u % 2 ^ p < 2 ^ p := Nat.mod_lt u (by positivity)
      have hdiv_eq : (u % 2 ^ p + ((u / 2 ^ p) % 2 ^ q) * 2 ^ p) % 2 ^ p = u % 2 ^ p := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmod_lt]
      have htb := congrArg (fun n => n.testBit k) hdiv_eq
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at htb
      simpa [hk] using htb
    · rw [if_neg hk]
      have hmod_lt : u % 2 ^ p < 2 ^ p := Nat.mod_lt u (by positivity)
      have hdiv_eq : (u % 2 ^ p + ((u / 2 ^ p) % 2 ^ q) * 2 ^ p) / 2 ^ p = (u / 2 ^ p) % 2 ^ q := by
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hmod_lt, zero_add]
      have htb := congrArg (fun n => n.testBit (k - p)) hdiv_eq
      rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
        Nat.sub_add_cancel (by omega : p ≤ k)] at htb
      by_cases hk2 : k < p + q
      · have hkp : k - p < q := by omega
        simpa [hk2, hkp] using htb
      · have hkp : ¬ (k - p < q) := by omega
        simpa [hk2, hkp] using htb
  rw [hdisj j]
  by_cases h1 : j < p
  · have h2 : j < p + q := by omega
    simp [h1, h2]
  · by_cases h2 : j < p + q
    · simp [h1, h2]
    · simp [h1, h2]

private lemma finDist_map_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (μ : FinDist α) (f : α → β) (g : β → γ) : (μ.map f).map g = μ.map (g ∘ f) := by
  apply finDist_ext; intro c
  simp only [FinDist.map, sum_filter, Function.comp_apply]
  have hpush : ∀ b : β, (if g b = c then ∑ a : α, if f a = b then μ.prob a else 0 else 0) =
      ∑ a : α, if g b = c ∧ f a = b then μ.prob a else 0 := fun b => by
    by_cases hb : g b = c <;> simp [hb]
  simp_rw [hpush]; rw [sum_comm]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_eq_single (f a)]
  · simp
  · intro b _ hb; exact if_neg (fun h => hb h.2.symm)
  · intro hm; exact absurd (mem_univ (f a)) hm

noncomputable def diracDist {α : Type*} [Fintype α] [DecidableEq α] (a : α) : FinDist α where
  prob x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp

noncomputable def condKernel {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (μ : FinDist Ω) (φ : Ω → α) (h : Ω → β) (fallback : FinDist β) (a : α) : FinDist β :=
  if hp : (μ.map φ).prob a = 0 then fallback
  else
    { prob := fun b =>
        (∑ ω : Ω, if φ ω = a ∧ h ω = b then μ.prob ω else 0) / (μ.map φ).prob a
      nonneg := fun b => div_nonneg
        (Finset.sum_nonneg (fun ω _ => by split_ifs; exact μ.nonneg ω; exact le_rfl))
        ((μ.map φ).nonneg a)
      sum_eq_one := by
        rw [← sum_div, sum_comm]
        have hinner : ∀ ω : Ω,
            (∑ b : β, if φ ω = a ∧ h ω = b then μ.prob ω else 0) =
            if φ ω = a then μ.prob ω else 0 := by
          intro ω
          by_cases hφ : φ ω = a
          · simp only [hφ, true_and]
            rw [sum_eq_single (h ω)]
            · simp
            · intro b _ hb; simp [hb.symm]
            · intro hm; exact absurd (mem_univ (h ω)) hm
          · simp [hφ]
        simp_rw [hinner]
        have hnum : (∑ ω : Ω, if φ ω = a then μ.prob ω else 0) = (μ.map φ).prob a := by
          simp [FinDist.map, sum_filter]
        rw [hnum, div_self hp] }

private lemma bindDist_condKernel_eq_map {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (μ : FinDist Ω) (φ : Ω → α) (h : Ω → β) (fallback : FinDist β) :
    bindDist (μ.map φ) (condKernel μ φ h fallback) = μ.map (fun ω => (φ ω, h ω)) := by
  apply finDist_ext
  rintro ⟨a, b⟩
  simp only [bindDist, condKernel, FinDist.map, sum_filter]
  split_ifs with hp
  · rw [hp, zero_mul]
    symm
    have hsum0 : ∑ ω : Ω, (if φ ω = a then μ.prob ω else 0) = 0 := by
      simpa [FinDist.map, sum_filter] using hp
    have hall0 : ∀ ω : Ω, φ ω = a → μ.prob ω = 0 := by
      intro ω hφ
      have hle : (if φ ω = a then μ.prob ω else 0) ≤
          ∑ ω' : Ω, if φ ω' = a then μ.prob ω' else 0 :=
        Finset.single_le_sum (f := fun ω' => if φ ω' = a then μ.prob ω' else 0)
          (fun ω' _ => by split_ifs; exact μ.nonneg ω'; exact le_rfl)
          (mem_univ ω)
      rw [if_pos hφ, hsum0] at hle
      exact le_antisymm hle (μ.nonneg ω)
    refine sum_eq_zero (fun ω _ => ?_)
    split_ifs with heq
    · exact hall0 ω (congrArg Prod.fst heq)
    · rfl
  · rw [mul_div_cancel₀ _ hp]
    refine sum_congr rfl (fun ω _ => ?_)
    by_cases h1 : φ ω = a ∧ h ω = b
    · rw [if_pos h1, if_pos (Prod.ext h1.1 h1.2)]
    · rw [if_neg h1, if_neg (fun heq => h1 ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)]

private lemma tvd_fiber_collapse {U S Y W : Type*}
    [Fintype U] [Fintype S] [Fintype Y] [Fintype W] [Nonempty W]
    [DecidableEq U] [DecidableEq S] [DecidableEq W]
    (μU : FinDist U) (μY : FinDist Y) (seed : U → S) (E : S → Y → W) :
    FinDist.tvd ((μU.prod μY).map (fun p => (p.1, E (seed p.1) p.2)))
      (μU.prod FinDist.univUniform) =
    FinDist.tvd (((μU.map seed).prod μY).map (fun p => (p.1, E p.1 p.2)))
      ((μU.map seed).prod FinDist.univUniform) := by
  classical
  have hL : ∀ (u : U) (w : W),
      ((μU.prod μY).map (fun p => (p.1, E (seed p.1) p.2))).prob (u, w) =
      μU.prob u * (μY.map (E (seed u))).prob w := by
    intro u w
    simp only [FinDist.map, FinDist.prod, sum_filter, Fintype.sum_prod_type]
    rw [sum_eq_single u]
    · rw [mul_sum]
      refine sum_congr rfl (fun y _ => ?_)
      by_cases hw : E (seed u) y = w <;> simp [hw]
    · intro u' _ hu'
      refine sum_eq_zero (fun y _ => if_neg (fun h => hu' (congrArg Prod.fst h)))
    · intro hm; exact absurd (mem_univ u) hm
  have hR : ∀ (s : S) (w : W),
      (((μU.map seed).prod μY).map (fun p => (p.1, E p.1 p.2))).prob (s, w) =
      (μU.map seed).prob s * (μY.map (E s)).prob w := by
    intro s w
    simp only [FinDist.map, FinDist.prod, sum_filter, Fintype.sum_prod_type]
    rw [sum_eq_single s]
    · rw [mul_sum]
      refine sum_congr rfl (fun y _ => ?_)
      by_cases hw : E s y = w <;> simp [hw]
    · intro s' _ hs'
      refine sum_eq_zero (fun y _ => if_neg (fun h => hs' (congrArg Prod.fst h)))
    · intro hm; exact absurd (mem_univ s) hm
  unfold FinDist.tvd
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hLHS : ∑ u : U, ∑ w : W,
      |((μU.prod μY).map (fun p => (p.1, E (seed p.1) p.2))).prob (u, w) -
        (μU.prod (FinDist.univUniform (α := W))).prob (u, w)| =
      ∑ u : U, μU.prob u * ∑ w : W, |(μY.map (E (seed u))).prob w -
        (FinDist.univUniform (α := W)).prob w| := by
    refine sum_congr rfl (fun u _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun w _ => ?_)
    rw [hL u w]; simp only [FinDist.prod]
    rw [← mul_sub, abs_mul, abs_of_nonneg (μU.nonneg u)]
  have hRHS : ∑ s : S, ∑ w : W,
      |(((μU.map seed).prod μY).map (fun p => (p.1, E p.1 p.2))).prob (s, w) -
        ((μU.map seed).prod (FinDist.univUniform (α := W))).prob (s, w)| =
      ∑ s : S, (μU.map seed).prob s * ∑ w : W, |(μY.map (E s)).prob w -
        (FinDist.univUniform (α := W)).prob w| := by
    refine sum_congr rfl (fun s _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun w _ => ?_)
    rw [hR s w]; simp only [FinDist.prod]
    rw [← mul_sub, abs_mul, abs_of_nonneg ((μU.map seed).nonneg s)]
  rw [hLHS, hRHS]
  simp only [FinDist.map, sum_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  rw [sum_eq_single (seed u)]
  · simp
  · intro s _ hs; simp [hs.symm]
  · intro hm; exact absurd (mem_univ (seed u)) hm

noncomputable def unifSub {A : Finset ℕ} (hA : A.Nonempty) : FinDist {x // x ∈ A} :=
  haveI : Nonempty {x // x ∈ A} := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  FinDist.univUniform

private lemma unifSub_prob {A : Finset ℕ} (hA : A.Nonempty) (x : {x // x ∈ A}) :
    (unifSub hA).prob x = 1 / (A.card : ℝ) := by
  simp [unifSub, FinDist.univUniform, Fintype.card_coe]

private lemma card_filter_subtype {S : Finset ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : {x // x ∈ S} => P x.val).card = (S.filter P).card :=
  card_bij (fun x _ => x.val)
    (fun x hx => mem_filter.mpr ⟨x.2, (mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, (mem_filter.mp hx).1⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩)

private lemma map_unifSub_prob {A : Finset ℕ} (hA : A.Nonempty)
    {α : Type*} [Fintype α] [DecidableEq α] (φ : ℕ → α) (v : α) :
    ((unifSub hA).map (fun x => φ x.val)).prob v =
    ((A.filter fun x => φ x = v).card : ℝ) / (A.card : ℝ) := by
  simp only [FinDist.map, unifSub_prob, sum_const, nsmul_eq_mul, one_div]
  rw [div_eq_mul_inv]; congr 1
  exact_mod_cast card_filter_subtype (fun x => φ x = v)

private lemma gf2IP_mod_right (k_ip m_ip x y : ℕ) :
    gf2IP k_ip m_ip x y = gf2IP k_ip m_ip x (y % 2 ^ (m_ip * bfWidth k_ip)) := by
  have hbf : binFieldOfNat k_ip (gf2IP k_ip m_ip x y) =
      binFieldOfNat k_ip (gf2IP k_ip m_ip x (y % 2 ^ (m_ip * bfWidth k_ip))) := by
    rw [binFieldOfNat_gf2IP, binFieldOfNat_gf2IP]
    refine sum_congr rfl (fun i _ => ?_)
    congr 2
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hj : j < bfWidth k_ip
    · simp only [hj, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
      have hlt : j + i.val * bfWidth k_ip < m_ip * bfWidth k_ip := by
        have h1 : (i.val + 1) * bfWidth k_ip ≤ m_ip * bfWidth k_ip := Nat.mul_le_mul_right _ i.isLt
        rw [Nat.add_mul, one_mul] at h1; omega
      simp [hlt]
    · simp [hj]
  have hnat := congrArg (natOfBinField k_ip) hbf
  rwa [natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat,
    Nat.mod_eq_of_lt (gf2IP_lt k_ip m_ip _ _), Nat.mod_eq_of_lt (gf2IP_lt k_ip m_ip _ _)] at hnat

private lemma sum_fiber_weight {B : Finset ℕ} (key : ℕ → ℕ) (M : ℕ)
    (hkey : ∀ y ∈ B, key y < M) (g : ℕ → ℝ) (hval : ℕ → ℝ)
    (heq : ∀ y ∈ B, g (key y) = hval y) :
    ∑ k ∈ range M, (((B.filter fun y => key y = k).card : ℝ) / (B.card : ℝ)) * g k =
    ∑ y ∈ B, (1 / (B.card : ℝ)) * hval y := by
  have hpt : ∀ k ∈ range M,
      (((B.filter fun y => key y = k).card : ℝ) / (B.card : ℝ)) * g k =
      ∑ y ∈ B.filter (fun y => key y = k), (1 / (B.card : ℝ)) * hval y := by
    intro k _
    have hcongr : ∑ y ∈ B.filter (fun y => key y = k), (1 / (B.card : ℝ)) * hval y =
        ∑ _y ∈ B.filter (fun y => key y = k), (1 / (B.card : ℝ)) * g k :=
      sum_congr rfl (fun y hy => by rw [← heq y (mem_filter.mp hy).1, (mem_filter.mp hy).2])
    rw [hcongr, sum_const, nsmul_eq_mul]; ring
  rw [sum_congr rfl hpt, ← Finset.sum_biUnion]
  · congr 1; ext y; simp only [mem_biUnion, mem_filter, mem_range]
    exact ⟨fun ⟨_, _, hyB, _⟩ => hyB, fun hyB => ⟨key y, hkey y hyB, hyB, rfl⟩⟩
  · intro k₁ _ k₂ _ hne; rw [Function.onFun, disjoint_left]; intro y hy1 hy2
    exact hne ((mem_filter.mp hy1).2.symm.trans (mem_filter.mp hy2).2)

private lemma pair_pack_lt {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a + b * 2 ^ k < 2 ^ (2 * k) := by
  rw [two_mul, pow_add]
  have hmul : (b + 1) * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hb
  rw [Nat.add_mul, one_mul] at hmul; omega

private lemma div_le_two_pow_neg {a b k : ℕ} (hb : 0 < b) (h : 2 ^ k * a ≤ b) :
    (a : ℝ) / (b : ℝ) ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_eq_one_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr hb) (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), one_mul]
  have hc : ((2 ^ k * a : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  push_cast at hc; linarith

private lemma gf2Add_comm (L u v : ℕ) : gf2Add L u v = gf2Add L v u := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [gf2Add_testBit]
  by_cases hj : j < L
  · simp [hj, Bool.xor_comm]
  · simp [hj]

private lemma gf2Add_assoc (L u v w : ℕ) :
    gf2Add L (gf2Add L u v) w = gf2Add L u (gf2Add L v w) := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [gf2Add_testBit]
  by_cases hj : j < L
  · simp [hj]
  · simp [hj]

private lemma gf2Add_zero (L u : ℕ) (hu : u < 2 ^ L) : gf2Add L u 0 = u := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [gf2Add_testBit, Nat.zero_testBit, Bool.xor_false]
  by_cases hj : j < L
  · simp [hj]
  · simp only [hj]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))

private lemma gf2Add_self (L u : ℕ) : gf2Add L u u = 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  simp [gf2Add_testBit]

private lemma gf2Add_cancel_right (L u c : ℕ) (hu : u < 2 ^ L) :
    gf2Add L (gf2Add L u c) c = u := by
  rw [gf2Add_assoc, gf2Add_self, gf2Add_zero L u hu]

private lemma pushforward_trunc_xor_uniform (m_cb m_f : ℕ) (hm : m_f ≤ m_cb) (c : ℕ) :
    (FinDist.univUniform (α := Fin (2 ^ m_cb))).map
      (fun z : Fin (2 ^ m_cb) => (⟨gf2Add m_f (z.val % 2 ^ m_f) c, gf2Add_lt m_f _ _⟩ : Fin (2 ^ m_f))) =
    FinDist.univUniform := by
  apply finDist_ext
  intro w
  simp only [FinDist.map, FinDist.univUniform, Fintype.card_fin, sum_const, nsmul_eq_mul]
  let u₀ : ℕ := gf2Add m_f w.val c
  have hu₀_lt : u₀ < 2 ^ m_f := gf2Add_lt m_f _ _
  have hiff : ∀ z : Fin (2 ^ m_cb),
      (⟨gf2Add m_f (z.val % 2 ^ m_f) c, gf2Add_lt m_f _ _⟩ : Fin (2 ^ m_f)) = w ↔
      z.val % 2 ^ m_f = u₀ := by
    intro z
    constructor
    · intro h
      have hval : gf2Add m_f (z.val % 2 ^ m_f) c = w.val := congrArg Fin.val h
      calc z.val % 2 ^ m_f = gf2Add m_f (gf2Add m_f (z.val % 2 ^ m_f) c) c :=
            (gf2Add_cancel_right m_f _ c (Nat.mod_lt _ (by positivity))).symm
        _ = u₀ := by rw [hval]
    · intro hmod
      apply Fin.ext; dsimp only
      rw [hmod]
      exact gf2Add_cancel_right m_f w.val c w.isLt
  have hcard : (Finset.univ.filter (fun z : Fin (2 ^ m_cb) =>
      (⟨gf2Add m_f (z.val % 2 ^ m_f) c, gf2Add_lt m_f _ _⟩ : Fin (2 ^ m_f)) = w)).card =
      2 ^ (m_cb - m_f) := by
    rw [show (Finset.univ.filter (fun z : Fin (2 ^ m_cb) =>
        (⟨gf2Add m_f (z.val % 2 ^ m_f) c, gf2Add_lt m_f _ _⟩ : Fin (2 ^ m_f)) = w)) =
        Finset.univ.filter (fun z : Fin (2 ^ m_cb) => z.val % 2 ^ m_f = u₀) by
      ext z; simp [hiff]]
    have hbij : (Finset.univ.filter (fun z : Fin (2 ^ m_cb) => z.val % 2 ^ m_f = u₀)).card =
        (Finset.univ : Finset (Fin (2 ^ (m_cb - m_f)))).card := by
      refine card_bij
        (fun z _ => (⟨z.val / 2 ^ m_f, by
          have hpow : 2 ^ m_cb = 2 ^ m_f * 2 ^ (m_cb - m_f) := by
            rw [← pow_add, Nat.add_sub_of_le hm]
          have hz : z.val < 2 ^ m_f * 2 ^ (m_cb - m_f) := hpow ▸ z.isLt
          exact Nat.div_lt_of_lt_mul hz⟩ : Fin (2 ^ (m_cb - m_f))))
        (fun _ _ => mem_univ _) ?_ ?_
      · intro z₁ hz₁ z₂ hz₂ hdiv
        have h1 : z₁.val % 2 ^ m_f = u₀ := (mem_filter.mp hz₁).2
        have h2 : z₂.val % 2 ^ m_f = u₀ := (mem_filter.mp hz₂).2
        have hd : z₁.val / 2 ^ m_f = z₂.val / 2 ^ m_f := congrArg Fin.val hdiv
        apply Fin.ext
        have e1 := Nat.div_add_mod z₁.val (2 ^ m_f)
        have e2 := Nat.div_add_mod z₂.val (2 ^ m_f)
        rw [← e1, ← e2, hd, h1, h2]
      · intro q _
        have hlt : q.val * 2 ^ m_f + u₀ < 2 ^ m_cb := by
          have hpow : 2 ^ m_cb = 2 ^ (m_cb - m_f) * 2 ^ m_f := by
            rw [← pow_add, Nat.sub_add_cancel hm]
          rw [hpow]
          have hq : q.val + 1 ≤ 2 ^ (m_cb - m_f) := q.isLt
          have hmul : (q.val + 1) * 2 ^ m_f ≤ 2 ^ (m_cb - m_f) * 2 ^ m_f :=
            Nat.mul_le_mul_right _ hq
          rw [Nat.add_mul, one_mul] at hmul
          omega
        refine ⟨⟨q.val * 2 ^ m_f + u₀, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu₀_lt]
        · apply Fin.ext; dsimp only
          rw [mul_comm q.val, Nat.mul_add_div (by positivity : 0 < 2 ^ m_f), Nat.div_eq_of_lt hu₀_lt, add_zero]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  have hpow : (2 : ℝ) ^ m_cb = (2 : ℝ) ^ (m_cb - m_f) * (2 : ℝ) ^ m_f := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (m_cb - m_f) := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ m_f := by positivity
  push_cast
  rw [hpow]
  field_simp [hpos1.ne', hpos2.ne']

private lemma distToUnif_map_trunc_xor {Γ₁ Γ₂ : Type*}
    [Fintype Γ₁] [Fintype Γ₂] [DecidableEq Γ₁] [DecidableEq Γ₂]
    {m_cb m_f : ℕ} (hm : m_f ≤ m_cb)
    (P : FinDist (Γ₁ × Fin (2 ^ m_cb)))
    (h₁ : Γ₁ → Γ₂) (h₂ : Γ₁ → ℕ) :
    distToUnif P (fun p => (h₁ p.1, (⟨gf2Add m_f (p.2.val % 2 ^ m_f) (h₂ p.1), gf2Add_lt m_f _ _⟩ : Fin (2 ^ m_f)))) ≤
    FinDist.tvd P ((P.map Prod.fst).prod FinDist.univUniform) := by
  classical
  let φ : Γ₁ × Fin (2 ^ m_cb) → Γ₂ × Fin (2 ^ m_f) := fun p =>
    (h₁ p.1, ⟨gf2Add m_f (p.2.val % 2 ^ m_f) (h₂ p.1), gf2Add_lt m_f _ _⟩)
  have hpush : ((P.map Prod.fst).prod (FinDist.univUniform (α := Fin (2 ^ m_cb)))).map φ =
      (P.map (Prod.fst ∘ φ)).prod (FinDist.univUniform (α := Fin (2 ^ m_f))) := by
    apply finDist_ext
    rintro ⟨g₂, w⟩
    have hL : (((P.map Prod.fst).prod (FinDist.univUniform (α := Fin (2 ^ m_cb)))).map φ).prob (g₂, w) =
        ∑ g₁ : Γ₁, ∑ z : Fin (2 ^ m_cb),
          if φ (g₁, z) = (g₂, w) then
            (P.map Prod.fst).prob g₁ * (FinDist.univUniform (α := Fin (2 ^ m_cb))).prob z
          else 0 := by
      simp only [FinDist.map, FinDist.prod, sum_filter]
      exact Fintype.sum_prod_type _
    rw [hL]
    change _ = (P.map (Prod.fst ∘ φ)).prob g₂ * (FinDist.univUniform (α := Fin (2 ^ m_f))).prob w
    have hinner : ∀ g₁ : Γ₁,
        (∑ z : Fin (2 ^ m_cb),
          if φ (g₁, z) = (g₂, w) then
            (P.map Prod.fst).prob g₁ * (FinDist.univUniform (α := Fin (2 ^ m_cb))).prob z
          else 0) =
        (if h₁ g₁ = g₂ then (P.map Prod.fst).prob g₁ else 0) *
          (FinDist.univUniform (α := Fin (2 ^ m_f))).prob w := by
      intro g₁
      by_cases hg : h₁ g₁ = g₂
      · rw [if_pos hg]
        have heq : ∀ z : Fin (2 ^ m_cb),
            (if φ (g₁, z) = (g₂, w) then
              (P.map Prod.fst).prob g₁ * (FinDist.univUniform (α := Fin (2 ^ m_cb))).prob z
            else 0) =
            (P.map Prod.fst).prob g₁ *
            (if (⟨gf2Add m_f (z.val % 2 ^ m_f) (h₂ g₁), gf2Add_lt m_f _ _⟩ : Fin (2 ^ m_f)) = w
              then (FinDist.univUniform (α := Fin (2 ^ m_cb))).prob z else 0) := by
          intro z; dsimp only [φ]
          by_cases hw : (⟨gf2Add m_f (z.val % 2 ^ m_f) (h₂ g₁), gf2Add_lt m_f _ _⟩ : Fin (2 ^ m_f)) = w
          · rw [if_pos (Prod.ext hg hw), if_pos hw]
          · rw [if_neg (fun h => hw (congrArg Prod.snd h)), if_neg hw, mul_zero]
        simp_rw [heq, ← mul_sum]
        congr 1
        have hp := congrArg (fun μ : FinDist (Fin (2 ^ m_f)) => μ.prob w)
          (pushforward_trunc_xor_uniform m_cb m_f hm (h₂ g₁))
        simpa [FinDist.map, sum_filter] using hp
      · rw [if_neg hg, zero_mul]
        refine sum_eq_zero (fun z _ => if_neg (fun h => hg (congrArg Prod.fst h)))
    simp_rw [hinner]
    rw [← sum_mul]
    congr 1
    simp only [FinDist.map, sum_filter, Fintype.sum_prod_type, Function.comp_apply, φ]
    have hsimpl : ∀ g₁ : Γ₁,
        (if h₁ g₁ = g₂ then ∑ a : Γ₁, ∑ b : Fin (2 ^ m_cb), if a = g₁ then P.prob (a, b) else 0 else 0) =
        ∑ b : Fin (2 ^ m_cb), if h₁ g₁ = g₂ then P.prob (g₁, b) else 0 := by
      intro g₁
      have h1 : (∑ a : Γ₁, ∑ b : Fin (2 ^ m_cb), if a = g₁ then P.prob (a, b) else 0) =
          ∑ b : Fin (2 ^ m_cb), P.prob (g₁, b) := by
        rw [sum_eq_single g₁]
        · simp
        · intro a _ ha; exact sum_eq_zero (fun b _ => if_neg ha)
        · intro hm; exact absurd (mem_univ g₁) hm
      rw [h1]
      by_cases hg : h₁ g₁ = g₂ <;> simp [hg]
    simp_rw [hsimpl]
  unfold distToUnif
  rw [← hpush]
  exact FinDist.tvd_map_le P ((P.map Prod.fst).prod FinDist.univUniform) φ

private lemma slice_bad_card_le (S : Finset ℕ) (φ : ℕ → ℕ) (M δ : ℕ)
    (hφ : ∀ x ∈ S, φ x < 2 ^ M) :
    2 ^ δ * (S.filter fun x => 2 ^ (M + δ) * (S.filter fun y => φ y = φ x).card < S.card).card ≤
      S.card := by
  let badVals : Finset ℕ := (range (2 ^ M)).filter (fun v => 2 ^ (M + δ) * (S.filter fun y => φ y = v).card < S.card)
  have hsub : (S.filter fun x => 2 ^ (M + δ) * (S.filter fun y => φ y = φ x).card < S.card) ⊆
      badVals.biUnion (fun v => S.filter fun y => φ y = v) := by
    intro x hx
    obtain ⟨hxS, hlt⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨φ x,
      mem_filter.mpr ⟨mem_range.mpr (hφ x hxS), hlt⟩,
      mem_filter.mpr ⟨hxS, rfl⟩⟩
  have hcard1 : (S.filter fun x => 2 ^ (M + δ) * (S.filter fun y => φ y = φ x).card < S.card).card ≤
      ∑ v ∈ badVals, (S.filter fun y => φ y = v).card :=
    (card_le_card hsub).trans Finset.card_biUnion_le
  have hmul : 2 ^ (M + δ) * (S.filter fun x => 2 ^ (M + δ) * (S.filter fun y => φ y = φ x).card < S.card).card ≤
      ∑ v ∈ badVals, S.card := by
    calc 2 ^ (M + δ) * _ ≤ 2 ^ (M + δ) * ∑ v ∈ badVals, (S.filter fun y => φ y = v).card :=
          Nat.mul_le_mul_left _ hcard1
      _ = ∑ v ∈ badVals, 2 ^ (M + δ) * (S.filter fun y => φ y = v).card := mul_sum _ _ _
      _ ≤ ∑ v ∈ badVals, S.card := sum_le_sum (fun v hv => le_of_lt (mem_filter.mp hv).2)
  have hbad_le : badVals.card ≤ 2 ^ M :=
    (card_filter_le _ _).trans (by simp)
  have hsum_le : ∑ _v ∈ badVals, S.card ≤ 2 ^ M * S.card := by
    rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hbad_le
  have htot : 2 ^ M * (2 ^ δ * (S.filter fun x => 2 ^ (M + δ) * (S.filter fun y => φ y = φ x).card < S.card).card) ≤
      2 ^ M * S.card := by
    rw [← Nat.mul_assoc, ← pow_add]
    exact hmul.trans hsum_le
  exact Nat.le_of_mul_le_mul_left htot (by positivity : 0 < 2 ^ M)

private def IsCglCB (N a_cb d m_w c_out c_e3 : ℕ) (cb : ℕ × ℕ × ℕ × ℕ → ℕ) : Prop :=
  ∀ (μ : ℕ → ℝ),
    (∀ x < 2 ^ d, 0 ≤ μ x ∧ (2 : ℝ) ^ (82 * d / 100) * μ x ≤ 1) →
    ∑ x ∈ range (2 ^ d), μ x = 1 →
    ∀ (adv₀ : ℕ) (adv : Fin (2 * (N - 1)) → ℕ), adv₀ < 2 ^ a_cb → (∀ j, adv j < 2 ^ a_cb ∧ adv j ≠ adv₀) →
    ∀ (g : Fin (2 * (N - 1)) → ℕ → ℕ) (f : Fin (2 * (N - 1)) → ℕ → ℕ),
      (∀ j x, x < 2 ^ d → g j x < 2 ^ d) →
      (∀ j w, w < 2 ^ m_w → f j w < 2 ^ m_w) →
      ∑ w ∈ range (2 ^ m_w), ∑ zT : Fin (2 * (N - 1)) → Fin (2 ^ (d / c_out)), ∑ z ∈ range (2 ^ (d / c_out)),
        |(∑ x ∈ (range (2 ^ d)).filter (fun x =>
            cb (2 ^ d, x, w, adv₀) = z ∧ ∀ j, cb (2 ^ d, g j x, f j w, adv j) = (zT j).val), μ x) -
         (∑ x ∈ (range (2 ^ d)).filter (fun x =>
            ∀ j, cb (2 ^ d, g j x, f j w, adv j) = (zT j).val), μ x) / (2 : ℝ) ^ (d / c_out)|
      ≤ 2 * (2 : ℝ) ^ m_w / (2 : ℝ) ^ (d / c_e3)

private lemma filter_minEntropy_drop {S T : Finset ℕ} (hsub : T ⊆ S) {φ : ℕ → ℕ} {k₁ k₂ k : ℕ}
    (hS : ∀ u, 2 ^ k * (S.filter fun x => φ x = u).card ≤ S.card)
    (hT : S.card ≤ 2 ^ k₁ * T.card) (hexp : k₂ + k₁ ≤ k) :
    ∀ u, 2 ^ k₂ * (T.filter fun x => φ x = u).card ≤ T.card := by
  intro u
  have h1 : (T.filter fun x => φ x = u).card ≤ (S.filter fun x => φ x = u).card :=
    card_le_card (fun x hx => mem_filter.mpr ⟨hsub (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
  have h2 := (Nat.mul_le_mul_left _ h1).trans (hS u)
  have h3 : 2 ^ k₁ * (2 ^ k₂ * (T.filter fun x => φ x = u).card) ≤ 2 ^ k₁ * T.card := by
    rw [← Nat.mul_assoc, ← pow_add, add_comm]
    exact ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp)).trans h2).trans hT
  exact Nat.le_of_mul_le_mul_left h3 (by positivity : 0 < 2 ^ k₁)

private lemma filter_frac_sum_le_one {S : Finset ℕ} (hS : S.Nonempty) (φ : ℕ → ℕ) (I : Finset ℕ) :
    ∑ k ∈ I, ((S.filter fun x => φ x = k).card : ℝ) / (S.card : ℝ) ≤ 1 := by
  have hSp : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [← sum_div, div_le_one hSp]
  have hnat : ∑ k ∈ I, (S.filter fun x => φ x = k).card ≤ S.card := by
    rw [← card_biUnion]
    · exact card_le_card (fun x hx => (mem_filter.mp (mem_biUnion.mp hx).choose_spec.2).1)
    · intro k₁ _ k₂ _ hne; rw [Function.onFun, disjoint_left]; intro x hx1 hx2
      exact hne ((mem_filter.mp hx1).2.symm.trans (mem_filter.mp hx2).2)
  exact_mod_cast hnat

private lemma slice_bad_frac_le {S : Finset ℕ} (hS : S.Nonempty) (φ : ℕ → ℕ) (M δ K : ℕ)
    (hφ : ∀ x ∈ S, φ x < 2 ^ M) (hMK : M + δ ≤ K) :
    ∑ k ∈ (range (2 ^ M)).filter (fun k => 2 ^ K * (S.filter fun x => φ x = k).card < S.card),
      ((S.filter fun x => φ x = k).card : ℝ) / (S.card : ℝ) ≤ (2 : ℝ) ^ (-(δ : ℝ)) := by
  have hSp : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsl := slice_bad_card_le S φ M δ hφ
  have hsum_nat : ∑ k ∈ (range (2 ^ M)).filter (fun k => 2 ^ K * (S.filter fun x => φ x = k).card < S.card),
      (S.filter fun x => φ x = k).card ≤
      (S.filter fun x => 2 ^ (M + δ) * (S.filter fun y => φ y = φ x).card < S.card).card := by
    rw [← card_biUnion]
    · refine card_le_card (fun x hx => ?_)
      obtain ⟨k, hk, hx'⟩ := mem_biUnion.mp hx
      obtain ⟨hxS, hxk⟩ := mem_filter.mp hx'
      refine mem_filter.mpr ⟨hxS, ?_⟩
      rw [hxk]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hMK)) (mem_filter.mp hk).2
    · intro k₁ _ k₂ _ hne; rw [Function.onFun, disjoint_left]; intro x hx1 hx2
      exact hne ((mem_filter.mp hx1).2.symm.trans (mem_filter.mp hx2).2)
  have hnat_tot : 2 ^ δ *
      ∑ k ∈ (range (2 ^ M)).filter (fun k => 2 ^ K * (S.filter fun x => φ x = k).card < S.card),
        (S.filter fun x => φ x = k).card ≤ S.card :=
    (Nat.mul_le_mul_left _ hsum_nat).trans hsl
  rw [← sum_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_eq_one_div,
    div_le_div_iff₀ hSp (by positivity : (0 : ℝ) < (2 : ℝ) ^ δ), one_mul]
  have hc : ((2 ^ δ * ∑ k ∈ (range (2 ^ M)).filter (fun k => 2 ^ K * (S.filter fun x => φ x = k).card < S.card),
      (S.filter fun x => φ x = k).card : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hnat_tot
  push_cast at hc; linarith

private lemma distToUnif_map_comp {α β γ Δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype Δ] [Nonempty Δ]
    [DecidableEq β] [DecidableEq γ] [DecidableEq Δ]
    (μ : FinDist α) (emb : α → β) (G : β → γ × Δ) (H : α → γ × Δ) (hpt : ∀ a, G (emb a) = H a) :
    distToUnif (μ.map emb) G = distToUnif μ H := by
  unfold distToUnif
  rw [finDist_map_comp, finDist_map_comp]
  have h1 : G ∘ emb = H := funext hpt
  have h2 : (Prod.fst ∘ G) ∘ emb = Prod.fst ∘ H := funext (fun a => congrArg Prod.fst (hpt a))
  rw [h1, h2]

end DistUtils

section Alg2Def

def acbRowVal (D c_w c_out : ℕ)
    (condLen : ℕ → ℕ) (cond : ℕ × ℕ × ℕ × ℕ → ℕ)
    (cb : ℕ × ℕ × ℕ × ℕ → ℕ)
    (N x y α k : ℕ) : ℕ :=
  let d := N.size - 1
  let k_ip := Nat.log 3 (d / 120)
  let L_ip := bfWidth k_ip
  let m_ip := (35 * d / 100) / L_ip
  let v := gf2IP k_ip m_ip x y
  let m_s := min ((condLen (2 ^ L_ip)).size - 1) L_ip
  let k_w := Nat.log 3 (m_s / 6)
  let L_w := bfWidth k_w
  let d_w := d / L_w
  let m_w := d / c_w
  let m_f := d / (c_out + 100)
  let s := cond (2 ^ L_ip, v, α, k)
  let twoLw := 2 ^ L_w
  let w := gf2TruncExt k_w d_w m_w (s % twoLw) ((s / twoLw) % twoLw) ((s / (twoLw * twoLw)) % twoLw) y
  cb (N, x, w, k) % 2 ^ m_f

def acbRowOfV (D c_w c_out : ℕ)
    (condLen : ℕ → ℕ) (cond : ℕ × ℕ × ℕ × ℕ → ℕ)
    (cb : ℕ × ℕ × ℕ × ℕ → ℕ)
    (N x y α v k : ℕ) : ℕ :=
  let d := N.size - 1
  let k_ip := Nat.log 3 (d / 120)
  let L_ip := bfWidth k_ip
  let m_s := min ((condLen (2 ^ L_ip)).size - 1) L_ip
  let k_w := Nat.log 3 (m_s / 6)
  let L_w := bfWidth k_w
  let d_w := d / L_w
  let m_w := d / c_w
  let m_f := d / (c_out + 100)
  let s := cond (2 ^ L_ip, v, α, k)
  let twoLw := 2 ^ L_w
  let w := gf2TruncExt k_w d_w m_w (s % twoLw) ((s / twoLw) % twoLw) ((s / (twoLw * twoLw)) % twoLw) y
  cb (N, x, w, k) % 2 ^ m_f

def xorFold (m_f : ℕ) (term : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => gf2Add m_f (xorFold m_f term k) (term k)

private lemma xorFold_lt (m_f : ℕ) (term : ℕ → ℕ) : ∀ K : ℕ, xorFold m_f term K < 2 ^ m_f
  | 0 => by simp [xorFold]
  | k + 1 => gf2Add_lt m_f _ _

def xorFoldSkip (m_f : ℕ) (term : ℕ → ℕ) (idx : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if k = idx then xorFoldSkip m_f term idx k
    else gf2Add m_f (xorFoldSkip m_f term idx k) (term k)

private lemma xorFoldSkip_eq_of_le (m_f : ℕ) (term : ℕ → ℕ) (idx : ℕ) :
    ∀ K : ℕ, K ≤ idx → xorFoldSkip m_f term idx K = xorFold m_f term K
  | 0, _ => rfl
  | k + 1, hk => by
    have hne : k ≠ idx := by omega
    simp only [xorFoldSkip, xorFold, hne, ↓reduceIte, xorFoldSkip_eq_of_le m_f term idx k (by omega)]

private lemma xorFold_split (m_f : ℕ) (term : ℕ → ℕ) (idx : ℕ) :
    ∀ K : ℕ, idx < K →
      xorFold m_f term K = gf2Add m_f (term idx) (xorFoldSkip m_f term idx K)
  | 0, h => by omega
  | k + 1, hk => by
    by_cases hki : k = idx
    · subst hki
      simp only [xorFold, xorFoldSkip, ↓reduceIte, xorFoldSkip_eq_of_le m_f term k k le_rfl]
      exact gf2Add_comm m_f _ _
    · have hlt : idx < k := by omega
      simp only [xorFold, xorFoldSkip, hki, ↓reduceIte]
      rw [xorFold_split m_f term idx k hlt]
      rw [gf2Add_assoc]

def acbFn (D c_w c_out : ℕ)
    (condLen : ℕ → ℕ) (cond : ℕ × ℕ × ℕ × ℕ → ℕ)
    (cb : ℕ × ℕ × ℕ × ℕ → ℕ)
    (p : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let d := p.1.size - 1
  let m_f := d / (c_out + 100)
  xorFold m_f (acbRowVal D c_w c_out condLen cond cb p.1 p.2.1 p.2.2.1 p.2.2.2) D

def acbOfV (D c_w c_out : ℕ)
    (condLen : ℕ → ℕ) (cond : ℕ × ℕ × ℕ × ℕ → ℕ)
    (cb : ℕ × ℕ × ℕ × ℕ → ℕ)
    (N x y α v : ℕ) : ℕ :=
  let d := N.size - 1
  let m_f := d / (c_out + 100)
  xorFold m_f (acbRowOfV D c_w c_out condLen cond cb N x y α v) D

private lemma acbFn_eq_acbOfV (D c_w c_out : ℕ)
    (condLen : ℕ → ℕ) (cond : ℕ × ℕ × ℕ × ℕ → ℕ)
    (cb : ℕ × ℕ × ℕ × ℕ → ℕ)
    (N x y α : ℕ) :
    acbFn D c_w c_out condLen cond cb (N, x, y, α) =
      let d := N.size - 1
      let k_ip := Nat.log 3 (d / 120)
      let L_ip := bfWidth k_ip
      let m_ip := (35 * d / 100) / L_ip
      acbOfV D c_w c_out condLen cond cb N x y α (gf2IP k_ip m_ip x y) := rfl

private lemma acbFn_lt (D c_w c_out : ℕ)
    (condLen : ℕ → ℕ) (cond : ℕ × ℕ × ℕ × ℕ → ℕ)
    (cb : ℕ × ℕ × ℕ × ℕ → ℕ)
    (d x y α : ℕ) :
    acbFn D c_w c_out condLen cond cb (2 ^ d, x, y, α) < 2 ^ (d / (c_out + 100)) := by
  have hsz : (2 ^ d).size - 1 = d := by rw [Nat.size_pow]; omega
  unfold acbFn; dsimp only; rw [hsz]; exact xorFold_lt _ _ _

private lemma acbOfV_lt (D c_w c_out : ℕ)
    (condLen : ℕ → ℕ) (cond : ℕ × ℕ × ℕ × ℕ → ℕ)
    (cb : ℕ × ℕ × ℕ × ℕ → ℕ)
    (d x y α v : ℕ) :
    acbOfV D c_w c_out condLen cond cb (2 ^ d) x y α v < 2 ^ (d / (c_out + 100)) := by
  have hsz : (2 ^ d).size - 1 = d := by rw [Nat.size_pow]; omega
  unfold acbOfV; dsimp only; rw [hsz]; exact xorFold_lt _ _ _

theorem acbFn_isPolyTime (D c_w c_out : ℕ)
    (condLen : ℕ → ℕ) (cond : ℕ × ℕ × ℕ × ℕ → ℕ)
    (cb : ℕ × ℕ × ℕ × ℕ → ℕ)
    (hcondL : IsPolyTime condLen) (hcond : IsPolyTime cond)
    (hcb : IsPolyTime cb) :
    IsPolyTime (acbFn D c_w c_out condLen cond cb) := by
  let e : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) := id
  have hlen_ge : ∀ p : ℕ × ℕ × ℕ × ℕ, 2 * p.1.size + 3 ≤ len (e p) := fun p => by
    change 2 * p.1.size + 3 ≤ len (p.1, p.2.1, p.2.2.1, p.2.2.2)
    rw [len_pair, len_pair, len_pair, len_nat, len_nat, len_nat, len_nat]
    omega
  have hlen2 : ∀ p : ℕ × ℕ × ℕ × ℕ, 2 ≤ len (e p) := fun p => by have := hlen_ge p; omega
  have hlen1 : ∀ p : ℕ × ℕ × ℕ × ℕ, 0 < len (e p) := fun p => by have := hlen_ge p; omega
  have hN : Runs e (fun p : ℕ × ℕ × ℕ × ℕ => p.1) := (Runs.self e).comp PT.fst
  have hx : Runs e (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) := ((Runs.self e).comp PT.snd).comp PT.fst
  have hy : Runs e (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) := (((Runs.self e).comp PT.snd).comp PT.snd).comp PT.fst
  have hα : Runs e (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2) := (((Runs.self e).comp PT.snd).comp PT.snd).comp PT.snd
  let dF (p : ℕ × ℕ × ℕ × ℕ) : ℕ := p.1.size - 1
  have hd : Runs e dF := hN.size.sub (Runs.const 1)
  have hd_le : ∀ p, dF p ≤ p.1.size := fun p => Nat.sub_le _ _
  let k_ipF (p : ℕ × ℕ × ℕ × ℕ) : ℕ := Nat.log 3 (dF p / 120)
  have hk_ip : Runs e k_ipF := runs_natLog3 (hd.div (Runs.const 120))
    (fun p => by have := hlen_ge p; have := hd_le p; have : dF p / 120 ≤ dF p := Nat.div_le_self _ _; omega) hlen2
  have hL_ip_le : ∀ p, bfWidth (k_ipF p) ≤ len (e p) := fun p => by
    have hge := hlen_ge p; have hdl := hd_le p
    dsimp only [bfWidth, k_ipF]
    by_cases h0 : dF p / 120 = 0
    · rw [h0, Nat.log_zero_right]; norm_num; omega
    · have hpow : 3 ^ Nat.log 3 (dF p / 120) ≤ dF p / 120 := Nat.pow_log_le_self 3 h0
      have hdiv : dF p / 120 ≤ dF p := Nat.div_le_self _ _
      omega
  have hk_ip_le : ∀ p, k_ipF p ≤ len (e p) := fun p => by
    have h1 : k_ipF p < 3 ^ k_ipF p := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k_ipF p < bfWidth (k_ipF p) := bfHalf_lt_bfWidth (k_ipF p)
    have h3 := hL_ip_le p; omega
  let L_ipF (p : ℕ × ℕ × ℕ × ℕ) : ℕ := bfWidth (k_ipF p)
  have hL_ip : Runs e L_ipF := runs_bfWidth hk_ip hk_ip_le hlen2
  let m_ipF (p : ℕ × ℕ × ℕ × ℕ) : ℕ := (35 * dF p / 100) / L_ipF p
  have hm_ip : Runs e m_ipF := (((Runs.const 35).mul hd).div (Runs.const 100)).div hL_ip
  let vF (p : ℕ × ℕ × ℕ × ℕ) : ℕ := gf2IP (k_ipF p) (m_ipF p) p.2.1 p.2.2.1
  have hv : Runs e vF := runs_gf2IP hk_ip hm_ip hx hy
    (fun p => by have hge := hlen_ge p; have hdl := hd_le p; have h1 : m_ipF p ≤ 35 * dF p / 100 := Nat.div_le_self _ _; omega)
    hL_ip_le
    (fun p => by have hge := hlen_ge p; have hdl := hd_le p; have h1 : m_ipF p * L_ipF p ≤ 35 * dF p / 100 := Nat.div_mul_le_self _ _; dsimp only [m_ipF, L_ipF] at h1 ⊢; omega)
    hlen2
  have h2Lip : Runs e (fun p => 2 ^ L_ipF p) := Runs.two hL_ip hL_ip_le hlen1
  let m_sRaw (p : ℕ × ℕ × ℕ × ℕ) : ℕ := (condLen (2 ^ L_ipF p)).size - 1
  have hm_sRaw : Runs e m_sRaw := ((h2Lip.comp hcondL).size).sub (Runs.const 1)
  let m_sF (p : ℕ × ℕ × ℕ × ℕ) : ℕ := min (m_sRaw p) (L_ipF p)
  have hm_s : Runs e m_sF :=
    ((hm_sRaw.lt hL_ip).branch hm_sRaw hL_ip).eqv (fun p => by
      dsimp only [m_sF]; simp only [decide_eq_true_eq, min_def]; split_ifs <;> omega)
  have hm_s_le : ∀ p, m_sF p ≤ len (e p) := fun p => (min_le_right _ _).trans (hL_ip_le p)
  let k_wF (p : ℕ × ℕ × ℕ × ℕ) : ℕ := Nat.log 3 (m_sF p / 6)
  have hk_w : Runs e k_wF := runs_natLog3 (hm_s.div (Runs.const 6))
    (fun p => by
      have hge := hlen_ge p; have hms := hm_s_le p
      have h1 : m_sF p / 6 ≤ m_sF p := Nat.div_le_self _ _
      by_cases hm0 : m_sF p = 0
      · rw [hm0]; omega
      · omega) hlen2
  have hL_w_le : ∀ p, bfWidth (k_wF p) ≤ len (e p) := fun p => by
    have hge := hlen_ge p; have hms := hm_s_le p
    dsimp only [bfWidth, k_wF]
    by_cases h0 : m_sF p / 6 = 0
    · rw [h0, Nat.log_zero_right]; norm_num; omega
    · have hpow : 3 ^ Nat.log 3 (m_sF p / 6) ≤ m_sF p / 6 := Nat.pow_log_le_self 3 h0
      omega
  have hk_w_le : ∀ p, k_wF p ≤ len (e p) := fun p => by
    have h1 : k_wF p < 3 ^ k_wF p := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k_wF p < bfWidth (k_wF p) := bfHalf_lt_bfWidth (k_wF p)
    have h3 := hL_w_le p; omega
  let L_wF (p : ℕ × ℕ × ℕ × ℕ) : ℕ := bfWidth (k_wF p)
  have hL_w : Runs e L_wF := runs_bfWidth hk_w hk_w_le hlen2
  have h2Lw : Runs e (fun p => 2 ^ L_wF p) := Runs.two hL_w hL_w_le hlen1
  have h2LwSq : Runs e (fun p => 2 ^ L_wF p * 2 ^ L_wF p) := h2Lw.mul h2Lw
  let d_wF (p : ℕ × ℕ × ℕ × ℕ) : ℕ := dF p / L_wF p
  have hd_w : Runs e d_wF := hd.div hL_w
  let m_wF (p : ℕ × ℕ × ℕ × ℕ) : ℕ := dF p / c_w
  have hm_w : Runs e m_wF := hd.div (Runs.const c_w)
  let m_fF (p : ℕ × ℕ × ℕ × ℕ) : ℕ := dF p / (c_out + 100)
  have hm_f : Runs e m_fF := hd.div (Runs.const (c_out + 100))
  have hm_f_le : ∀ p, m_fF p ≤ len (e p) := fun p => by
    have hge := hlen_ge p; have hdl := hd_le p
    have h1 : dF p / (c_out + 100) ≤ dF p := Nat.div_le_self _ _
    dsimp only [m_fF]; omega
  have h2mf : Runs e (fun p => 2 ^ m_fF p) := Runs.two hm_f hm_f_le hlen1
  have hrow : ∀ k : ℕ, Runs e (fun p =>
      acbRowVal D c_w c_out condLen cond cb p.1 p.2.1 p.2.2.1 p.2.2.2 k) := by
    intro k
    have hs : Runs e (fun p => cond (2 ^ L_ipF p, vF p, p.2.2.2, k)) :=
      (h2Lip.pair (hv.pair (hα.pair (Runs.const k)))).comp hcond
    have hw : Runs e (fun p =>
        let s := cond (2 ^ L_ipF p, vF p, p.2.2.2, k)
        let twoLw := 2 ^ L_wF p
        gf2TruncExt (k_wF p) (d_wF p) (m_wF p) (s % twoLw) ((s / twoLw) % twoLw)
          ((s / (twoLw * twoLw)) % twoLw) p.2.2.1) :=
      runs_gf2TruncExt hk_w hd_w hm_w
        (hs.mod h2Lw) ((hs.div h2Lw).mod h2Lw) ((hs.div h2LwSq).mod h2Lw) hy
        (fun p => by have hge := hlen_ge p; have hdl := hd_le p; have h1 : d_wF p ≤ dF p := Nat.div_le_self _ _; omega)
        hL_w_le
        (fun p => by have hge := hlen_ge p; have hdl := hd_le p; have h1 : d_wF p * L_wF p ≤ dF p := Nat.div_mul_le_self _ _; dsimp only [d_wF, L_wF] at h1 ⊢; omega)
        (fun p => by have hge := hlen_ge p; have hdl := hd_le p; have h1 : m_wF p ≤ dF p := Nat.div_le_self _ _; omega)
        hlen2
    have hcbR : Runs e (fun p =>
        let s := cond (2 ^ L_ipF p, vF p, p.2.2.2, k)
        let twoLw := 2 ^ L_wF p
        let w := gf2TruncExt (k_wF p) (d_wF p) (m_wF p) (s % twoLw) ((s / twoLw) % twoLw)
          ((s / (twoLw * twoLw)) % twoLw) p.2.2.1
        cb (p.1, p.2.1, w, k) % 2 ^ m_fF p) :=
      ((hN.pair (hx.pair (hw.pair (Runs.const k)))).comp hcb).mod h2mf
    exact hcbR.eqv (fun p => rfl)
  have hfold : ∀ K : ℕ, Runs e (fun p =>
      xorFold (m_fF p) (acbRowVal D c_w c_out condLen cond cb p.1 p.2.1 p.2.2.1 p.2.2.2) K) := by
    intro K
    induction K with
    | zero => exact Runs.const 0
    | succ k ih => exact runs_gf2Add hm_f ih (hrow k) hm_f_le hlen1
  obtain ⟨g, hg, hge⟩ := hfold D
  have hfun : g = acbFn D c_w c_out condLen cond cb := funext hge
  rwa [hfun] at hg

end Alg2Def

section StepBounds

private noncomputable def splitBinVec (k m u : ℕ) : Fin m → BinField k :=
  fun i => binFieldOfNat k ((u / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k)

private lemma splitBinVec_eq_iff (k m u₁ u₂ : ℕ) :
    splitBinVec k m u₁ = splitBinVec k m u₂ ↔ u₁ % 2 ^ (m * bfWidth k) = u₂ % 2 ^ (m * bfWidth k) := by
  set L := bfWidth k
  have hL_pos : 0 < L := bfWidth_pos k
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hj : j < m * L
    · simp only [hj, decide_true, Bool.true_and]
      have hq : j / L < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr : j % L < L := Nat.mod_lt j hL_pos
      have hi := congrFun h ⟨j / L, hq⟩
      have hnat := congrArg (natOfBinField k) hi
      simp only [splitBinVec, natOfBinField_binFieldOfNat] at hnat
      have htb := congrArg (fun n => n.testBit (j % L)) hnat
      have hr' : j % L < bfWidth k := hr
      simp only [Nat.testBit_mod_two_pow, hr', decide_true, Bool.true_and,
        Nat.testBit_div_two_pow] at htb
      have hjeq : j % L + j / L * bfWidth k = j := by
        have := Nat.div_add_mod j L; dsimp only [L] at this ⊢; rw [mul_comm] at this; omega
      rwa [hjeq] at htb
    · simp [hj]
  · intro hmod
    funext i
    simp only [splitBinVec]
    congr 1
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hj : j < bfWidth k
    · simp only [hj, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
      have hlt : j + i.val * bfWidth k < m * bfWidth k := by
        have h1 : (i.val + 1) * bfWidth k ≤ m * bfWidth k := Nat.mul_le_mul_right _ i.isLt
        rw [Nat.add_mul, one_mul] at h1; omega
      have htb := congrArg (fun n => n.testBit (j + i.val * bfWidth k)) hmod
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at htb
      dsimp only [L] at htb
      simpa [hlt] using htb
    · simp [hj]

private lemma card_mod_fiber_le (d M r : ℕ) (hM : M ≤ d) :
    ((range (2 ^ d)).filter fun u => u % 2 ^ M = r).card ≤ 2 ^ (d - M) := by
  have h1 : ((range (2 ^ d)).filter fun u => u % 2 ^ M = r).card ≤ (range (2 ^ (d - M))).card := by
    refine Finset.card_le_card_of_injOn (fun u => u / 2 ^ M) ?_ ?_
    · intro u hu
      have hlt : u < 2 ^ d := mem_range.mp (mem_filter.mp hu).1
      simp only [Finset.mem_coe, mem_range]
      have hpow : 2 ^ d = 2 ^ M * 2 ^ (d - M) := by rw [← pow_add, Nat.add_sub_of_le hM]
      rw [hpow] at hlt
      exact Nat.div_lt_of_lt_mul hlt
    · intro u₁ hu₁ u₂ hu₂ hdiv
      have hm1 : u₁ % 2 ^ M = r := (mem_filter.mp hu₁).2
      have hm2 : u₂ % 2 ^ M = r := (mem_filter.mp hu₂).2
      have e1 := Nat.div_add_mod u₁ (2 ^ M)
      have e2 := Nat.div_add_mod u₂ (2 ^ M)
      have hdiv' : u₁ / 2 ^ M = u₂ / 2 ^ M := hdiv
      rw [← e1, ← e2, hdiv', hm1, hm2]
  simpa using h1

private lemma splitBinVec_hasMinEntropy {A : Finset ℕ} (hA : A.Nonempty)
    (p₁ : ℕ → ℕ) (d k₀ k m : ℕ) (hM : m * bfWidth k ≤ d)
    (hp : ∀ x ∈ A, p₁ x < 2 ^ d)
    (hent : ∀ u, 2 ^ k₀ * (A.filter fun x => p₁ x = u).card ≤ A.card) :
    ((unifSub hA).map (fun x => splitBinVec k m (p₁ x.val))).HasMinEntropy
      ((m * bfWidth k : ℝ) - ((d - k₀ : ℕ) : ℝ)) := by
  classical
  intro v_vec
  set M := m * bfWidth k
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hprob : ((unifSub hA).map (fun x => splitBinVec k m (p₁ x.val))).prob v_vec =
      ((A.filter fun x => splitBinVec k m (p₁ x) = v_vec).card : ℝ) / (A.card : ℝ) :=
    map_unifSub_prob hA (fun x => splitBinVec k m (p₁ x)) v_vec
  rw [hprob]
  by_cases hempty : (A.filter fun x => splitBinVec k m (p₁ x) = v_vec).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hempty
    have hv₀ : splitBinVec k m (p₁ x₀) = v_vec := (mem_filter.mp hx₀).2
    let r₀ := p₁ x₀ % 2 ^ M
    let U_fib := (range (2 ^ d)).filter (fun u => u % 2 ^ M = r₀)
    have hsub : (A.filter fun x => splitBinVec k m (p₁ x) = v_vec) ⊆
        U_fib.biUnion (fun u => A.filter fun x => p₁ x = u) := by
      intro x hx
      obtain ⟨hxA, hxv⟩ := mem_filter.mp hx
      have hmod : p₁ x % 2 ^ M = r₀ := (splitBinVec_eq_iff k m (p₁ x) (p₁ x₀)).mp (hxv.trans hv₀.symm)
      exact mem_biUnion.mpr ⟨p₁ x,
        mem_filter.mpr ⟨mem_range.mpr (hp x hxA), hmod⟩,
        mem_filter.mpr ⟨hxA, rfl⟩⟩
    have hcard_le : 2 ^ k₀ * (A.filter fun x => splitBinVec k m (p₁ x) = v_vec).card ≤
        2 ^ (d - M) * A.card := by
      calc 2 ^ k₀ * (A.filter fun x => splitBinVec k m (p₁ x) = v_vec).card
          ≤ 2 ^ k₀ * ∑ u ∈ U_fib, (A.filter fun x => p₁ x = u).card :=
            Nat.mul_le_mul_left _ ((card_le_card hsub).trans Finset.card_biUnion_le)
        _ = ∑ u ∈ U_fib, 2 ^ k₀ * (A.filter fun x => p₁ x = u).card := mul_sum _ _ _
        _ ≤ ∑ _u ∈ U_fib, A.card := sum_le_sum (fun u _ => hent u)
        _ = U_fib.card * A.card := by simp
        _ ≤ 2 ^ (d - M) * A.card := Nat.mul_le_mul_right _ (card_mod_fiber_le d M r₀ hM)
    have hreal : ((A.filter fun x => splitBinVec k m (p₁ x) = v_vec).card : ℝ) / (A.card : ℝ) ≤
        (2 : ℝ) ^ (d - M) / (2 : ℝ) ^ k₀ := by
      rw [div_le_div_iff₀ hA_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k₀)]
      have hc : ((2 ^ k₀ * (A.filter fun x => splitBinVec k m (p₁ x) = v_vec).card : ℕ) : ℝ) ≤
          ((2 ^ (d - M) * A.card : ℕ) : ℝ) := by exact_mod_cast hcard_le
      push_cast at hc; linarith
    refine hreal.trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have h1 : ((d - M : ℕ) : ℝ) = (d : ℝ) - (M : ℝ) := Nat.cast_sub hM
    have hM_cast : (M : ℝ) = (m : ℝ) * (bfWidth k : ℝ) := by dsimp only [M]; push_cast; rfl
    rw [h1, hM_cast]
    by_cases hkd : k₀ ≤ d
    · have h2 : ((d - k₀ : ℕ) : ℝ) = (d : ℝ) - (k₀ : ℝ) := Nat.cast_sub hkd
      rw [h2]; linarith
    · have h2 : d - k₀ = 0 := by omega
      have h3 : (d : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : d ≤ k₀)
      rw [h2, Nat.cast_zero]; linarith
  · simp only [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    exact Real.rpow_nonneg (by norm_num) _

private lemma bip_step_bound {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty)
    (p₁ q₁ : ℕ → ℕ) (d : ℕ) (hd : 10000 ≤ d)
    (hp : ∀ x ∈ A, p₁ x < 2 ^ d) (hq : ∀ y ∈ B, q₁ y < 2 ^ d)
    (hA_ent : ∀ u, 2 ^ (9 * d / 10) * (A.filter fun x => p₁ x = u).card ≤ A.card)
    (hB_ent : ∀ v, 2 ^ (9 * d / 10) * (B.filter fun y => q₁ y = v).card ≤ B.card) :
    let k_ip := Nat.log 3 (d / 120)
    let L_ip := bfWidth k_ip
    let m_ip := (35 * d / 100) / L_ip
    FinDist.tvd
      (((unifSub hA).prod (unifSub hB)).map (fun xy =>
        ((⟨q₁ xy.2.val % 2 ^ (m_ip * L_ip), Nat.mod_lt _ (by positivity)⟩,
          ⟨gf2IP k_ip m_ip (p₁ xy.1.val) (q₁ xy.2.val), gf2IP_lt k_ip m_ip _ _⟩) :
          Fin (2 ^ (m_ip * L_ip)) × Fin (2 ^ L_ip))))
      (((unifSub hB).map (fun y => (⟨q₁ y.val % 2 ^ (m_ip * L_ip), Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (m_ip * L_ip))))).prod
        FinDist.univUniform) ≤
      (2 : ℝ) ^ (-((d / 20 : ℕ) : ℝ)) := by
  classical
  intro k_ip L_ip m_ip
  have hd120 : 1 ≤ d / 120 := by omega
  have hLip_ub : L_ip ≤ d / 60 := by
    have h1 : 3 ^ k_ip ≤ d / 120 := Nat.pow_log_le_self 3 (by omega)
    dsimp only [L_ip, bfWidth]; omega
  have hM_le : m_ip * L_ip ≤ 35 * d / 100 := Nat.div_mul_le_self _ _
  have hM_ge : 33 * d / 100 ≤ m_ip * L_ip := by
    have h1 := Nat.div_add_mod (35 * d / 100) L_ip
    have h2 : (35 * d / 100) % L_ip < L_ip := Nat.mod_lt _ (bfWidth_pos k_ip)
    dsimp only [m_ip]; rw [mul_comm] at h1; omega
  have hM_le_d : m_ip * L_ip ≤ d := by omega
  let μX := (unifSub hA).map (fun x => splitBinVec k_ip m_ip (p₁ x.val))
  let μY := (unifSub hB).map (fun y => splitBinVec k_ip m_ip (q₁ y.val))
  have hμX : μX.HasMinEntropy ((m_ip * L_ip : ℝ) - ((d - 9 * d / 10 : ℕ) : ℝ)) :=
    splitBinVec_hasMinEntropy hA p₁ d (9 * d / 10) k_ip m_ip hM_le_d hp hA_ent
  have hμY : μY.HasMinEntropy ((m_ip * L_ip : ℝ) - ((d - 9 * d / 10 : ℕ) : ℝ)) :=
    splitBinVec_hasMinEntropy hB q₁ d (9 * d / 10) k_ip m_ip hM_le_d hq hB_ent
  have hip := binFieldIP_strongExt_right k_ip m_ip μX μY _ _ hμX hμY
  let vecToNat : (Fin m_ip → BinField k_ip) → Fin (2 ^ (m_ip * L_ip)) := fun v =>
    ⟨∑ i : Fin m_ip, natOfBinField k_ip (v i) * 2 ^ (i.val * L_ip), by
      have hlt : ∀ m : ℕ, ∀ f : Fin m → ℕ, (∀ i, f i < 2 ^ L_ip) →
          ∑ i : Fin m, f i * 2 ^ (i.val * L_ip) < 2 ^ (m * L_ip) := by
        intro m; induction m with
        | zero => intro f _; simp
        | succ m ih =>
          intro f hf
          rw [Fin.sum_univ_castSucc]
          have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
          have h2 : f (Fin.last m) + 1 ≤ 2 ^ L_ip := hf (Fin.last m)
          have hpow : 2 ^ ((m + 1) * L_ip) = 2 ^ L_ip * 2 ^ (m * L_ip) := by
            rw [← pow_add]; congr 1; ring
          rw [hpow]
          have hmul : (f (Fin.last m) + 1) * 2 ^ (m * L_ip) ≤ 2 ^ L_ip * 2 ^ (m * L_ip) :=
            Nat.mul_le_mul_right _ h2
          simp only [Fin.val_castSucc, Fin.val_last] at h1 ⊢
          rw [Nat.add_mul, one_mul] at hmul; omega
      exact hlt m_ip (fun i => natOfBinField k_ip (v i)) (fun i => natOfBinField_lt k_ip (v i))⟩
  have hvec_split : ∀ u : ℕ, (vecToNat (splitBinVec k_ip m_ip u)).val = u % 2 ^ (m_ip * L_ip) := by
    intro u
    have hL_pos : 0 < L_ip := bfWidth_pos k_ip
    have haux : ∀ m : ℕ, (∑ i : Fin m, ((u / 2 ^ (i.val * L_ip)) % 2 ^ L_ip) * 2 ^ (i.val * L_ip)) =
        u % 2 ^ (m * L_ip) := by
      intro m; induction m with
      | zero => simp [Nat.mod_one]
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, ih]
        have hpow : 2 ^ ((m + 1) * L_ip) = 2 ^ (m * L_ip) * 2 ^ L_ip := by
          rw [← pow_add]; congr 1; ring
        rw [hpow, nat_mod_mul_pow2]
    dsimp only [vecToNat, splitBinVec]
    simp_rw [natOfBinField_binFieldOfNat, Nat.mod_mod]
    exact haux m_ip
  let toFin : (Fin m_ip → BinField k_ip) × BinField k_ip → Fin (2 ^ (m_ip * L_ip)) × Fin (2 ^ L_ip) :=
    fun p => (vecToNat p.1, ⟨natOfBinField k_ip p.2, natOfBinField_lt k_ip p.2⟩)
  have hdpi := FinDist.tvd_map_le
    ((μX.prod μY).map (fun p => (p.2, ∑ i : Fin m_ip, p.1 i * p.2 i)))
    (μY.prod FinDist.univUniform) toFin
  have hleft : (((μX.prod μY).map (fun p => (p.2, ∑ i : Fin m_ip, p.1 i * p.2 i))).map toFin) =
      ((unifSub hA).prod (unifSub hB)).map (fun xy =>
        ((⟨q₁ xy.2.val % 2 ^ (m_ip * L_ip), Nat.mod_lt _ (by positivity)⟩,
          ⟨gf2IP k_ip m_ip (p₁ xy.1.val) (q₁ xy.2.val), gf2IP_lt k_ip m_ip _ _⟩) :
          Fin (2 ^ (m_ip * L_ip)) × Fin (2 ^ L_ip))) := by
    have hprod_map : μX.prod μY = ((unifSub hA).prod (unifSub hB)).map
        (fun xy => (splitBinVec k_ip m_ip (p₁ xy.1.val), splitBinVec k_ip m_ip (q₁ xy.2.val))) := by
      apply finDist_ext; rintro ⟨vx, vy⟩
      simp only [μX, μY, FinDist.prod, FinDist.map, sum_filter, Fintype.sum_prod_type]
      rw [sum_mul]
      refine sum_congr rfl (fun x _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun y _ => ?_)
      by_cases h1 : splitBinVec k_ip m_ip (p₁ x.val) = vx
      · by_cases h2 : splitBinVec k_ip m_ip (q₁ y.val) = vy
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    rw [hprod_map, finDist_map_comp, finDist_map_comp]
    congr 1; funext xy
    apply Prod.ext
    · apply Fin.ext; exact hvec_split (q₁ xy.2.val)
    · apply Fin.ext; dsimp only [toFin, Function.comp_apply, splitBinVec]
      rw [← binFieldOfNat_gf2IP, natOfBinField_binFieldOfNat,
        Nat.mod_eq_of_lt (gf2IP_lt k_ip m_ip _ _)]
  have hright : (μY.prod (FinDist.univUniform (α := BinField k_ip))).map toFin =
      ((unifSub hB).map (fun y => (⟨q₁ y.val % 2 ^ (m_ip * L_ip), Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (m_ip * L_ip))))).prod
        FinDist.univUniform := by
    apply finDist_ext; rintro ⟨y1, z1⟩
    simp only [FinDist.map, FinDist.prod, FinDist.univUniform, sum_filter, Fintype.sum_prod_type]
    have hbij_z : ∀ z : BinField k_ip,
        (⟨natOfBinField k_ip z, natOfBinField_lt k_ip z⟩ : Fin (2 ^ L_ip)) = z1 ↔
        z = binFieldOfNat k_ip z1.val := by
      intro z; constructor
      · intro h
        have hv : natOfBinField k_ip z = z1.val := congrArg Fin.val h
        rw [← hv, binFieldOfNat_natOfBinField]
      · intro h; subst h; apply Fin.ext
        change natOfBinField k_ip (binFieldOfNat k_ip z1.val) = z1.val
        rw [natOfBinField_binFieldOfNat, Nat.mod_eq_of_lt z1.isLt]
    have hcardBF : (Fintype.card (BinField k_ip) : ℝ) = (2 : ℝ) ^ L_ip := by
      rw [binField_card k_ip]; push_cast; rfl
    have hinner : ∀ vy : Fin m_ip → BinField k_ip,
        (∑ z : BinField k_ip,
          if toFin (vy, z) = (y1, z1) then μY.prob vy * (1 / (Fintype.card (BinField k_ip) : ℝ)) else 0) =
        (if vecToNat vy = y1 then μY.prob vy else 0) * (1 / (Fintype.card (Fin (2 ^ L_ip)) : ℝ)) := by
      intro vy
      rw [sum_eq_single (binFieldOfNat k_ip z1.val)]
      · simp only [toFin, Prod.mk.injEq, hbij_z, and_true, hcardBF, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        split_ifs <;> ring
      · intro z _ hz
        refine if_neg (fun h => hz ((hbij_z z).mp (congrArg Prod.snd h)))
      · intro hm; exact absurd (mem_univ _) hm
    simp_rw [hinner]
    rw [← sum_mul]
    congr 1
    simp only [μY, FinDist.map, sum_filter]
    have hpush_vy : ∀ vy : Fin m_ip → BinField k_ip,
        (if vecToNat vy = y1 then ∑ a : {y // y ∈ B}, if splitBinVec k_ip m_ip (q₁ a.val) = vy then (unifSub hB).prob a else 0 else 0) =
        ∑ a : {y // y ∈ B}, if vecToNat vy = y1 ∧ splitBinVec k_ip m_ip (q₁ a.val) = vy then (unifSub hB).prob a else 0 := fun vy => by
      by_cases h : vecToNat vy = y1 <;> simp [h]
    simp_rw [hpush_vy]
    rw [sum_comm]
    refine sum_congr rfl (fun y _ => ?_)
    rw [sum_eq_single (splitBinVec k_ip m_ip (q₁ y.val))]
    · simp only [and_true]
      have hiff : vecToNat (splitBinVec k_ip m_ip (q₁ y.val)) = y1 ↔
          (⟨q₁ y.val % 2 ^ (m_ip * L_ip), Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (m_ip * L_ip))) = y1 := by
        constructor <;> intro h <;> apply Fin.ext
        · have := congrArg Fin.val h; rwa [hvec_split] at this
        · rw [hvec_split]; exact congrArg Fin.val h
      by_cases h : vecToNat (splitBinVec k_ip m_ip (q₁ y.val)) = y1
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    · intro vy _ hvy; exact if_neg (fun h => hvy h.2.symm)
    · intro hm; exact absurd (mem_univ _) hm
  rw [hleft, hright] at hdpi
  refine hdpi.trans (hip.trans ?_)
  have hcardBF : (Fintype.card (BinField k_ip) : ℝ) = (2 : ℝ) ^ L_ip := by
    rw [binField_card k_ip]; push_cast; rfl
  rw [hcardBF]
  set k1 : ℝ := (m_ip * L_ip : ℝ) - ((d - 9 * d / 10 : ℕ) : ℝ)
  have hprod_eq : ((2 : ℝ) ^ L_ip) ^ (m_ip + 1) * (2 : ℝ) ^ (-k1) * (2 : ℝ) ^ (-k1) =
      (2 : ℝ) ^ (((m_ip + 1) * L_ip : ℝ) - 2 * k1) := by
    rw [← pow_mul, mul_comm L_ip (m_ip + 1), ← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  rw [hprod_eq]
  have hexp : ((m_ip + 1) * L_ip : ℝ) - 2 * k1 ≤ -2 * ((d / 20 : ℕ) : ℝ) := by
    have h1 : (L_ip : ℝ) ≤ (d / 60 : ℕ) := by exact_mod_cast hLip_ub
    have h2 : ((33 * d / 100 : ℕ) : ℝ) ≤ (m_ip * L_ip : ℝ) := by exact_mod_cast hM_ge
    have h3 : (d - 9 * d / 10 : ℕ) ≤ d / 10 + 1 := by omega
    have h3r : ((d - 9 * d / 10 : ℕ) : ℝ) ≤ ((d / 10 + 1 : ℕ) : ℝ) := by exact_mod_cast h3
    have h4 : 2 * (d / 20) + (d / 60) + 2 * (d / 10 + 1) ≤ 33 * d / 100 := by omega
    have h4r : ((2 * (d / 20) + (d / 60) + 2 * (d / 10 + 1) : ℕ) : ℝ) ≤ ((33 * d / 100 : ℕ) : ℝ) := by
      exact_mod_cast h4
    push_cast at h3r h4r ⊢
    have hmul : (((m_ip : ℝ) + 1) * (L_ip : ℝ)) = (m_ip : ℝ) * (L_ip : ℝ) + (L_ip : ℝ) := by ring
    dsimp only [k1]; linarith
  have hle1 : (2 : ℝ) ^ (((m_ip + 1) * L_ip : ℝ) - 2 * k1) ≤ (2 : ℝ) ^ (-2 * ((d / 20 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hsq : Real.sqrt ((2 : ℝ) ^ (-2 * ((d / 20 : ℕ) : ℝ))) = (2 : ℝ) ^ (-((d / 20 : ℕ) : ℝ)) := by
    rw [show (-2 * ((d / 20 : ℕ) : ℝ)) = (-((d / 20 : ℕ) : ℝ)) + (-((d / 20 : ℕ) : ℝ)) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.sqrt_mul_self (Real.rpow_nonneg (by norm_num) _)]
  have hrt : Real.sqrt ((2 : ℝ) ^ (((m_ip + 1) * L_ip : ℝ) - 2 * k1)) ≤ (2 : ℝ) ^ (-((d / 20 : ℕ) : ℝ)) := by
    calc Real.sqrt _ ≤ Real.sqrt ((2 : ℝ) ^ (-2 * ((d / 20 : ℕ) : ℝ))) := Real.sqrt_le_sqrt hle1
      _ = _ := hsq
  have hpos : 0 ≤ (2 : ℝ) ^ (-((d / 20 : ℕ) : ℝ)) := Real.rpow_nonneg (by norm_num) _
  linarith

private lemma raz_step_bound {G B'' : Finset ℕ} (hG : G.Nonempty) (hB : B''.Nonempty)
    (S_fn q₁ : ℕ → ℕ) (d m_s m_w : ℕ)
    (hm_s : 1000 ≤ m_s) (hm_s_le : 3 * m_s ≤ d)
    (hS_lt : ∀ u ∈ G, S_fn u < 2 ^ m_s)
    (hS_ent : ∀ s, 2 ^ (98 * m_s / 100) * (G.filter fun u => S_fn u = s).card ≤ G.card)
    (hq : ∀ y ∈ B'', q₁ y < 2 ^ d)
    (hB_ent : ∀ v, 2 ^ (13 * d / 100) * (B''.filter fun y => q₁ y = v).card ≤ B''.card)
    (hm_w_le : 5 * m_w ≤ bfWidth (Nat.log 3 (m_s / 6)))
    (hd_small : d + 1 ≤ 2 ^ (bfWidth (Nat.log 3 (m_s / 6)) / 10)) :
    let k_w := Nat.log 3 (m_s / 6)
    let L_w := bfWidth k_w
    let d_w := d / L_w
    FinDist.tvd
      (((unifSub hG).prod (unifSub hB)).map (fun uy =>
        let s := S_fn uy.1.val
        let twoLw := 2 ^ L_w
        ((uy.1,
          ⟨gf2TruncExt k_w d_w m_w (s % twoLw) ((s / twoLw) % twoLw) ((s / (twoLw * twoLw)) % twoLw) (q₁ uy.2.val),
           gf2TruncExt_lt k_w d_w m_w _ _ _ _⟩) :
          {u // u ∈ G} × Fin (2 ^ m_w))))
      ((unifSub hG).prod FinDist.univUniform) ≤
      (2 : ℝ) ^ (-((bfWidth (Nat.log 3 (m_s / 6)) / 10 : ℕ) : ℝ)) := by
  classical
  intro k_w L_w d_w
  have hL_w_pos : 0 < L_w := bfWidth_pos k_w
  have h3Lw_le : 3 * L_w ≤ m_s := by
    have h1 : 3 ^ k_w ≤ m_s / 6 := Nat.pow_log_le_self 3 (by omega)
    dsimp only [L_w, bfWidth]; omega
  have hms_lt_9Lw : m_s < 9 * L_w + 6 := by
    have h1 : m_s / 6 < 3 ^ (k_w + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (m_s / 6)
    rw [pow_succ'] at h1
    dsimp only [L_w, bfWidth]; omega
  have hLw_ge : 100 ≤ L_w := by omega
  have hmw_le_Lw : m_w ≤ L_w := by dsimp only [L_w, k_w] at *; omega
  let seedFn : {u // u ∈ G} → BinField k_w × (BinField k_w × BinField k_w) := fun u =>
    let s := S_fn u.val
    let twoLw := 2 ^ L_w
    (binFieldOfNat k_w (s % twoLw),
      (binFieldOfNat k_w ((s / twoLw) % twoLw),
       binFieldOfNat k_w ((s / (twoLw * twoLw)) % twoLw)))
  let yVec : {y // y ∈ B''} → (Fin (d_w + 1) → BinField k_w) := fun y =>
    splitBinVec k_w (d_w + 1) (q₁ y.val)
  let ExtBit : (BinField k_w × (BinField k_w × BinField k_w)) → (Fin (d_w + 1) → BinField k_w) →
      (Fin m_w → ZMod 2) :=
    fieldTruncPolyAffineExt (d := d_w) (binFieldTrunc k_w m_w hmw_le_Lw)
  let ExtFin : (BinField k_w × (BinField k_w × BinField k_w)) → {y // y ∈ B''} → Fin (2 ^ m_w) :=
    fun sd y => ⟨natOfBits (ExtBit sd (yVec y)), natOfBits_lt _⟩
  have hExt_eq : ∀ (u : {u // u ∈ G}) (y : {y // y ∈ B''}),
      (⟨gf2TruncExt k_w d_w m_w (S_fn u.val % 2 ^ L_w) ((S_fn u.val / 2 ^ L_w) % 2 ^ L_w)
        ((S_fn u.val / (2 ^ L_w * 2 ^ L_w)) % 2 ^ L_w) (q₁ y.val),
        gf2TruncExt_lt k_w d_w m_w _ _ _ _⟩ : Fin (2 ^ m_w)) = ExtFin (seedFn u) y := by
    intro u y; apply Fin.ext; dsimp only [ExtFin, ExtBit, seedFn, yVec, splitBinVec]
    exact gf2TruncExt_eq_natOfBits k_w d_w m_w hmw_le_Lw _ _ _ _
  have hstepA :
      FinDist.tvd
        (((unifSub hG).prod (unifSub hB)).map (fun uy =>
          ((uy.1,
            ⟨gf2TruncExt k_w d_w m_w (S_fn uy.1.val % 2 ^ L_w) ((S_fn uy.1.val / 2 ^ L_w) % 2 ^ L_w)
             ((S_fn uy.1.val / (2 ^ L_w * 2 ^ L_w)) % 2 ^ L_w) (q₁ uy.2.val),
             gf2TruncExt_lt k_w d_w m_w _ _ _ _⟩) :
            {u // u ∈ G} × Fin (2 ^ m_w))))
        ((unifSub hG).prod FinDist.univUniform) =
      FinDist.tvd
        ((((unifSub hG).map seedFn).prod (unifSub hB)).map (fun p => (p.1, ExtFin p.1 p.2)))
        (((unifSub hG).map seedFn).prod FinDist.univUniform) := by
    have h1 : (((unifSub hG).prod (unifSub hB)).map (fun uy =>
          ((uy.1,
            ⟨gf2TruncExt k_w d_w m_w (S_fn uy.1.val % 2 ^ L_w) ((S_fn uy.1.val / 2 ^ L_w) % 2 ^ L_w)
             ((S_fn uy.1.val / (2 ^ L_w * 2 ^ L_w)) % 2 ^ L_w) (q₁ uy.2.val),
             gf2TruncExt_lt k_w d_w m_w _ _ _ _⟩) :
            {u // u ∈ G} × Fin (2 ^ m_w)))) =
        (((unifSub hG).prod (unifSub hB)).map (fun uy => (uy.1, ExtFin (seedFn uy.1) uy.2))) := by
      congr 1; funext uy; exact Prod.ext rfl (hExt_eq uy.1 uy.2)
    rw [h1]
    exact tvd_fiber_collapse (unifSub hG) (unifSub hB) seedFn ExtFin
  rw [hstepA]
  let μS := (unifSub hG).map seedFn
  let μY := (unifSub hB).map yVec
  have hpush_bit :
      FinDist.tvd ((μS.prod (unifSub hB)).map (fun p => (p.1, ExtFin p.1 p.2)))
        (μS.prod FinDist.univUniform) ≤
      FinDist.tvd ((μS.prod μY).map (fun p => (p.1, ExtBit p.1 p.2)))
        (μS.prod FinDist.univUniform) := by
    let ψ : (BinField k_w × (BinField k_w × BinField k_w)) × (Fin m_w → ZMod 2) →
        (BinField k_w × (BinField k_w × BinField k_w)) × Fin (2 ^ m_w) :=
      fun p => (p.1, ⟨natOfBits p.2, natOfBits_lt p.2⟩)
    have hdpi := FinDist.tvd_map_le
      ((μS.prod μY).map (fun p => (p.1, ExtBit p.1 p.2)))
      (μS.prod (FinDist.univUniform (α := Fin m_w → ZMod 2))) ψ
    have hL : (((μS.prod μY).map (fun p => (p.1, ExtBit p.1 p.2))).map ψ) =
        (μS.prod (unifSub hB)).map (fun p => (p.1, ExtFin p.1 p.2)) := by
      apply finDist_ext; rintro ⟨sd, w⟩
      have hRHS_start : ((μS.prod (unifSub hB)).map (fun p => (p.1, ExtFin p.1 p.2))).prob (sd, w) =
          ∑ y : {y // y ∈ B''}, if ExtFin sd y = w then μS.prob sd * (unifSub hB).prob y else 0 := by
        simp only [FinDist.map, FinDist.prod, sum_filter]
        rw [Fintype.sum_prod_type, sum_comm]
        refine sum_congr rfl (fun y _ => ?_)
        rw [sum_eq_single sd]
        · by_cases h : ExtFin sd y = w <;> simp [h]
        · intro a _ ha; exact if_neg (fun h => ha (congrArg Prod.fst h))
        · intro hm; exact absurd (mem_univ sd) hm
      rw [hRHS_start]
      have hLHS_start : (((μS.prod μY).map (fun p => (p.1, ExtBit p.1 p.2))).map ψ).prob (sd, w) =
          ∑ p : (BinField k_w × (BinField k_w × BinField k_w)) × (Fin m_w → ZMod 2),
            if ψ p = (sd, w) then ∑ a : BinField k_w × (BinField k_w × BinField k_w),
              ∑ b : Fin (d_w + 1) → BinField k_w,
                if (a, ExtBit a b) = p then μS.prob a * ∑ y : {y // y ∈ B''},
                  if yVec y = b then (unifSub hB).prob y else 0 else 0 else 0 := by
        simp only [μY, FinDist.map, FinDist.prod, sum_filter]
        refine sum_congr rfl (fun p _ => ?_)
        by_cases hψ : ψ p = (sd, w)
        · rw [if_pos hψ, if_pos hψ, Fintype.sum_prod_type]
        · rw [if_neg hψ, if_neg hψ]
      rw [hLHS_start]
      have h2 : ∑ p : (BinField k_w × (BinField k_w × BinField k_w)) × (Fin m_w → ZMod 2),
          (if ψ p = (sd, w) then ∑ a : BinField k_w × (BinField k_w × BinField k_w),
            ∑ b : Fin (d_w + 1) → BinField k_w,
              if (a, ExtBit a b) = p then μS.prob a * ∑ y : {y // y ∈ B''},
                if yVec y = b then (unifSub hB).prob y else 0 else 0 else 0) =
          ∑ y : {y // y ∈ B''}, if ExtFin sd y = w then μS.prob sd * (unifSub hB).prob y else 0 := by
        have hstep1 : ∀ p : (BinField k_w × (BinField k_w × BinField k_w)) × (Fin m_w → ZMod 2),
            (∑ a : BinField k_w × (BinField k_w × BinField k_w),
              ∑ b : Fin (d_w + 1) → BinField k_w,
                if (a, ExtBit a b) = p then μS.prob a * ∑ y : {y // y ∈ B''},
                  if yVec y = b then (unifSub hB).prob y else 0 else 0) =
            ∑ y : {y // y ∈ B''}, if (p.1, ExtBit p.1 (yVec y)) = p then μS.prob p.1 * (unifSub hB).prob y else 0 := by
          intro p
          rw [sum_eq_single p.1]
          · simp_rw [mul_sum]
            have hswap : (∑ b : Fin (d_w + 1) → BinField k_w,
                if (p.1, ExtBit p.1 b) = p then ∑ y : {y // y ∈ B''},
                  μS.prob p.1 * (if yVec y = b then (unifSub hB).prob y else 0) else 0) =
                ∑ y : {y // y ∈ B''}, ∑ b : Fin (d_w + 1) → BinField k_w,
                  if (p.1, ExtBit p.1 b) = p ∧ yVec y = b then μS.prob p.1 * (unifSub hB).prob y else 0 := by
              rw [sum_comm]
              refine sum_congr rfl (fun b _ => ?_)
              by_cases hp : (p.1, ExtBit p.1 b) = p
              · rw [if_pos hp]; refine sum_congr rfl (fun y _ => ?_)
                by_cases hy : yVec y = b <;> simp [hp, hy]
              · rw [if_neg hp]; symm; exact sum_eq_zero (fun y _ => if_neg (fun h => hp h.1))
            rw [hswap]
            refine sum_congr rfl (fun y _ => ?_)
            rw [sum_eq_single (yVec y)]
            · simp
            · intro b _ hb; simp [hb.symm]
            · intro hm; exact absurd (mem_univ _) hm
          · intro a _ ha
            exact sum_eq_zero (fun b _ => if_neg (fun h => ha (congrArg Prod.fst h)))
          · intro hm; exact absurd (mem_univ _) hm
        simp_rw [hstep1]
        have hpush : (∑ p : (BinField k_w × (BinField k_w × BinField k_w)) × (Fin m_w → ZMod 2),
            if ψ p = (sd, w) then ∑ y : {y // y ∈ B''},
              if (p.1, ExtBit p.1 (yVec y)) = p then μS.prob p.1 * (unifSub hB).prob y else 0 else 0) =
            ∑ y : {y // y ∈ B''}, ∑ p : (BinField k_w × (BinField k_w × BinField k_w)) × (Fin m_w → ZMod 2),
              if ψ p = (sd, w) ∧ (p.1, ExtBit p.1 (yVec y)) = p then μS.prob p.1 * (unifSub hB).prob y else 0 := by
          rw [sum_comm]
          refine sum_congr rfl (fun p _ => ?_)
          by_cases hψ : ψ p = (sd, w)
          · rw [if_pos hψ]; refine sum_congr rfl (fun y _ => by simp [hψ])
          · rw [if_neg hψ]; symm; exact sum_eq_zero (fun y _ => if_neg (fun h => hψ h.1))
        rw [hpush]
        refine sum_congr rfl (fun y _ => ?_)
        rw [sum_eq_single (sd, ExtBit sd (yVec y))]
        · dsimp only [ψ, ExtFin]
          by_cases hw : (⟨natOfBits (ExtBit sd (yVec y)), natOfBits_lt _⟩ : Fin (2 ^ m_w)) = w
          · simp [hw]
          · simp [hw]
        · intro p _ hp
          refine if_neg (fun ⟨hψ, hpeq⟩ => hp ?_)
          have hp1 : p.1 = sd := congrArg Prod.fst hψ
          have hp2 : ExtBit sd (yVec y) = p.2 := by rw [← hp1]; exact congrArg Prod.snd hpeq
          exact Prod.ext hp1 hp2.symm
        · intro hm; exact absurd (mem_univ _) hm
      exact h2
    have hR : (μS.prod (FinDist.univUniform (α := Fin m_w → ZMod 2))).map ψ =
        μS.prod (FinDist.univUniform (α := Fin (2 ^ m_w))) := by
      apply finDist_ext; rintro ⟨sd, w⟩
      simp only [FinDist.map, FinDist.prod, FinDist.univUniform, sum_filter]
      rw [Fintype.sum_prod_type]
      rw [sum_eq_single sd]
      ·
        let bitsOfW : Fin m_w → ZMod 2 := fun i => if w.val.testBit i.val then 1 else 0
        have hbits_iff : ∀ bits : Fin m_w → ZMod 2,
            (⟨natOfBits bits, natOfBits_lt bits⟩ : Fin (2 ^ m_w)) = w ↔ bits = bitsOfW := by
          intro bits; constructor
          · intro h
            have hval : natOfBits bits = w.val := congrArg Fin.val h
            funext i
            have htb := congrArg (fun n => n.testBit i.val) hval
            rw [natOfBits_testBit, dif_pos i.isLt] at htb
            dsimp only [bitsOfW]; rw [← htb]
            have h01 : bits i = 0 ∨ bits i = 1 := by
              match hbi : bits i with
              | ⟨0, _⟩ => left; rfl
              | ⟨1, _⟩ => right; rfl
            rcases h01 with h0 | h1
            · rw [h0]; decide
            · rw [h1]; decide
          · intro h; subst h; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
            rw [natOfBits_testBit]
            by_cases hj : j < m_w
            · rw [dif_pos hj]; dsimp only [bitsOfW]
              by_cases hb : w.val.testBit j = true
              · simp only [hb, ↓reduceIte]; decide
              · have hbf : w.val.testBit j = false := Bool.eq_false_iff.mpr hb
                simp only [hbf, Bool.false_eq_true, ↓reduceIte]; decide
            · rw [dif_neg hj]; symm
              exact Nat.testBit_lt_two_pow (lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [sum_eq_single bitsOfW]
        · simp only [ψ, Prod.mk.injEq, true_and, (hbits_iff bitsOfW).mpr rfl, ↓reduceIte,
            Fintype.card_fun, Fintype.card_fin, ZMod.card]
        · intro b _ hb
          refine if_neg (fun h => hb ((hbits_iff b).mp (congrArg Prod.snd h)))
        · intro hm; exact absurd (mem_univ _) hm
      · intro a _ ha; exact sum_eq_zero (fun b _ => if_neg (fun h => ha (congrArg Prod.fst h)))
      · intro hm; exact absurd (mem_univ _) hm
    rwa [hL, hR] at hdpi
  refine hpush_bit.trans ?_
  have hdef : ∀ sd : BinField k_w × (BinField k_w × BinField k_w),
      μS.prob sd ≤ ((2 : ℝ) ^ (m_s - 98 * m_s / 100)) /
        (Fintype.card (BinField k_w × (BinField k_w × BinField k_w)) : ℝ) := by
    intro sd
    have hcardS : (Fintype.card (BinField k_w × (BinField k_w × BinField k_w)) : ℝ) = (2 : ℝ) ^ (3 * L_w) := by
      simp only [Fintype.card_prod, binField_card k_w]
      push_cast; rw [show 3 * L_w = L_w + (L_w + L_w) by ring, pow_add, pow_add]
    rw [hcardS]
    have hG_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG.card_pos
    have hprob : μS.prob sd =
        ((G.filter fun u =>
          (binFieldOfNat k_w (S_fn u % 2 ^ L_w),
            (binFieldOfNat k_w ((S_fn u / 2 ^ L_w) % 2 ^ L_w),
             binFieldOfNat k_w ((S_fn u / (2 ^ L_w * 2 ^ L_w)) % 2 ^ L_w))) = sd).card : ℝ) / (G.card : ℝ) :=
      map_unifSub_prob hG (fun u => (binFieldOfNat k_w (S_fn u % 2 ^ L_w),
        (binFieldOfNat k_w ((S_fn u / 2 ^ L_w) % 2 ^ L_w),
         binFieldOfNat k_w ((S_fn u / (2 ^ L_w * 2 ^ L_w)) % 2 ^ L_w)))) sd
    rw [hprob]
    let r_sd : ℕ := natOfBinField k_w sd.1 + natOfBinField k_w sd.2.1 * 2 ^ L_w +
      natOfBinField k_w sd.2.2 * (2 ^ L_w * 2 ^ L_w)
    have hmod_sd : ∀ s : ℕ,
        (binFieldOfNat k_w (s % 2 ^ L_w),
          (binFieldOfNat k_w ((s / 2 ^ L_w) % 2 ^ L_w),
           binFieldOfNat k_w ((s / (2 ^ L_w * 2 ^ L_w)) % 2 ^ L_w))) = sd →
        s % 2 ^ (3 * L_w) = r_sd := by
      intro s hs
      have h0 : s % 2 ^ L_w = natOfBinField k_w sd.1 := by
        have := congrArg (natOfBinField k_w ∘ Prod.fst) hs
        dsimp only [L_w] at *; simpa [natOfBinField_binFieldOfNat, Nat.mod_mod] using this
      have h1 : (s / 2 ^ L_w) % 2 ^ L_w = natOfBinField k_w sd.2.1 := by
        have := congrArg (natOfBinField k_w ∘ Prod.fst ∘ Prod.snd) hs
        dsimp only [L_w] at *; simpa [natOfBinField_binFieldOfNat, Nat.mod_mod] using this
      have h2 : (s / (2 ^ L_w * 2 ^ L_w)) % 2 ^ L_w = natOfBinField k_w sd.2.2 := by
        have := congrArg (natOfBinField k_w ∘ Prod.snd ∘ Prod.snd) hs
        dsimp only [L_w] at *; simpa [natOfBinField_binFieldOfNat, Nat.mod_mod] using this
      have hpow1 : 2 ^ (3 * L_w) = 2 ^ L_w * 2 ^ (2 * L_w) := by
        rw [← pow_add]; congr 1; ring
      have hpow2 : 2 ^ (2 * L_w) = 2 ^ L_w * 2 ^ L_w := by rw [two_mul, pow_add]
      rw [hpow1, nat_mod_mul_pow2 s L_w (2 * L_w), hpow2, nat_mod_mul_pow2 (s / 2 ^ L_w) L_w L_w,
        Nat.div_div_eq_div_mul]
      dsimp only [r_sd]; rw [h0, h1, h2]; ring
    let S_fib := (range (2 ^ m_s)).filter (fun s => s % 2 ^ (3 * L_w) = r_sd)
    have hsub : (G.filter fun u =>
        (binFieldOfNat k_w (S_fn u % 2 ^ L_w),
          (binFieldOfNat k_w ((S_fn u / 2 ^ L_w) % 2 ^ L_w),
           binFieldOfNat k_w ((S_fn u / (2 ^ L_w * 2 ^ L_w)) % 2 ^ L_w))) = sd) ⊆
        S_fib.biUnion (fun s => G.filter fun u => S_fn u = s) := by
      intro u hu
      obtain ⟨huG, hsd⟩ := mem_filter.mp hu
      exact mem_biUnion.mpr ⟨S_fn u,
        mem_filter.mpr ⟨mem_range.mpr (hS_lt u huG), hmod_sd (S_fn u) hsd⟩,
        mem_filter.mpr ⟨huG, rfl⟩⟩
    have hcard_le : 2 ^ (98 * m_s / 100) *
        (G.filter fun u =>
          (binFieldOfNat k_w (S_fn u % 2 ^ L_w),
            (binFieldOfNat k_w ((S_fn u / 2 ^ L_w) % 2 ^ L_w),
             binFieldOfNat k_w ((S_fn u / (2 ^ L_w * 2 ^ L_w)) % 2 ^ L_w))) = sd).card ≤
        2 ^ (m_s - 3 * L_w) * G.card := by
      calc 2 ^ (98 * m_s / 100) * _
          ≤ 2 ^ (98 * m_s / 100) * ∑ s ∈ S_fib, (G.filter fun u => S_fn u = s).card :=
            Nat.mul_le_mul_left _ ((card_le_card hsub).trans Finset.card_biUnion_le)
        _ = ∑ s ∈ S_fib, 2 ^ (98 * m_s / 100) * (G.filter fun u => S_fn u = s).card :=
            mul_sum _ _ _
        _ ≤ ∑ _s ∈ S_fib, G.card := sum_le_sum (fun s _ => hS_ent s)
        _ = S_fib.card * G.card := by simp
        _ ≤ 2 ^ (m_s - 3 * L_w) * G.card :=
            Nat.mul_le_mul_right _ (card_mod_fiber_le m_s (3 * L_w) r_sd h3Lw_le)
    rw [div_le_div_iff₀ hG_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * L_w))]
    have hc : ((2 ^ (98 * m_s / 100) * (G.filter fun u =>
          (binFieldOfNat k_w (S_fn u % 2 ^ L_w),
            (binFieldOfNat k_w ((S_fn u / 2 ^ L_w) % 2 ^ L_w),
             binFieldOfNat k_w ((S_fn u / (2 ^ L_w * 2 ^ L_w)) % 2 ^ L_w))) = sd).card : ℕ) : ℝ) ≤
        ((2 ^ (m_s - 3 * L_w) * G.card : ℕ) : ℝ) := by exact_mod_cast hcard_le
    push_cast at hc
    have hpow_eq : (2 : ℝ) ^ (98 * m_s / 100) * (2 : ℝ) ^ (m_s - 98 * m_s / 100) =
        (2 : ℝ) ^ (m_s - 3 * L_w) * (2 : ℝ) ^ (3 * L_w) := by
      rw [← pow_add, ← pow_add, Nat.add_sub_of_le (by omega : 98 * m_s / 100 ≤ m_s),
        Nat.sub_add_cancel h3Lw_le]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (98 * m_s / 100) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * L_w))]
  have hμY_ent : μY.HasMinEntropy ((13 * d / 100 : ℕ) : ℝ) := by
    intro v
    have hB_pos : (0 : ℝ) < (B''.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have hprob : μY.prob v = ((B''.filter fun y => splitBinVec k_w (d_w + 1) (q₁ y) = v).card : ℝ) / (B''.card : ℝ) :=
      map_unifSub_prob hB (fun y => splitBinVec k_w (d_w + 1) (q₁ y)) v
    rw [hprob]
    by_cases hne : (B''.filter fun y => splitBinVec k_w (d_w + 1) (q₁ y) = v).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      have hv₀ : splitBinVec k_w (d_w + 1) (q₁ y₀) = v := (mem_filter.mp hy₀).2
      have hdl : d < (d_w + 1) * L_w := by
        have h1 := Nat.div_add_mod d L_w
        have h2 : d % L_w < L_w := Nat.mod_lt d hL_w_pos
        dsimp only [d_w]; rw [Nat.add_mul, one_mul]; rw [mul_comm L_w] at h1; omega
      have hsub : (B''.filter fun y => splitBinVec k_w (d_w + 1) (q₁ y) = v) ⊆
          B''.filter fun y => q₁ y = q₁ y₀ := by
        intro y hy
        obtain ⟨hyB, hyv⟩ := mem_filter.mp hy
        have hmod := (splitBinVec_eq_iff k_w (d_w + 1) (q₁ y) (q₁ y₀)).mp (hyv.trans hv₀.symm)
        have hlt1 : q₁ y < 2 ^ ((d_w + 1) * L_w) :=
          lt_of_lt_of_le (hq y hyB) (Nat.pow_le_pow_right (by decide) (le_of_lt hdl))
        have hlt2 : q₁ y₀ < 2 ^ ((d_w + 1) * L_w) :=
          lt_of_lt_of_le (hq y₀ (mem_filter.mp hy₀).1) (Nat.pow_le_pow_right (by decide) (le_of_lt hdl))
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
        exact mem_filter.mpr ⟨hyB, hmod⟩
      have hcard_le : 2 ^ (13 * d / 100) * (B''.filter fun y => splitBinVec k_w (d_w + 1) (q₁ y) = v).card ≤ B''.card :=
        (Nat.mul_le_mul_left _ (card_le_card hsub)).trans (hB_ent (q₁ y₀))
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_eq_one_div,
        div_le_div_iff₀ hB_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (13 * d / 100)), one_mul]
      have hc : ((2 ^ (13 * d / 100) * (B''.filter fun y => splitBinVec k_w (d_w + 1) (q₁ y) = v).card : ℕ) : ℝ) ≤
          (B''.card : ℝ) := by exact_mod_cast hcard_le
      push_cast at hc; linarith
    · simp only [not_nonempty_iff_eq_empty] at hne
      rw [hne, card_empty, Nat.cast_zero, zero_div]
      exact Real.rpow_nonneg (by norm_num) _
  have h1 := strongExt_deficient_seed_tvd μS μY ExtBit ((2 : ℝ) ^ (m_s - 98 * m_s / 100)) hdef
  have h2 := binFieldTruncExt_strongExt k_w m_w d_w hmw_le_Lw μY ((13 * d / 100 : ℕ) : ℝ) hμY_ent
  have h3 : FinDist.tvd ((μS.prod μY).map (fun p => (p.1, ExtBit p.1 p.2)))
      (μS.prod FinDist.univUniform) ≤
      (2 : ℝ) ^ (m_s - 98 * m_s / 100) *
      ((1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ m_w * ((2 : ℝ) ^ (-((13 * d / 100 : ℕ) : ℝ)) + (d_w : ℝ) / (2 : ℝ) ^ L_w))) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine h3.trans ?_
  have hLw_le_ent : L_w ≤ 13 * d / 100 := by
    have : 9 * L_w ≤ d := by omega
    omega
  have h2Lw_pos : (0 : ℝ) < (2 : ℝ) ^ L_w := by positivity
  have hterm1 : (2 : ℝ) ^ (-((13 * d / 100 : ℕ) : ℝ)) ≤ (1 : ℝ) / (2 : ℝ) ^ L_w := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (L_w : ℝ) ≤ ((13 * d / 100 : ℕ) : ℝ) := by exact_mod_cast hLw_le_ent
    linarith
  have hdw_le_d : (d_w : ℝ) ≤ (d : ℝ) := by
    have : d_w ≤ d := Nat.div_le_self d L_w
    exact_mod_cast this
  have hsum_le : (2 : ℝ) ^ (-((13 * d / 100 : ℕ) : ℝ)) + (d_w : ℝ) / (2 : ℝ) ^ L_w ≤
      ((2 : ℝ) ^ (L_w / 10)) / (2 : ℝ) ^ L_w := by
    have h1 : (2 : ℝ) ^ (-((13 * d / 100 : ℕ) : ℝ)) + (d_w : ℝ) / (2 : ℝ) ^ L_w ≤
        ((d : ℝ) + 1) / (2 : ℝ) ^ L_w := by
      rw [add_div]; linarith [div_le_div_of_nonneg_right hdw_le_d h2Lw_pos.le]
    have h2 : (d : ℝ) + 1 ≤ (2 : ℝ) ^ (L_w / 10) := by
      have : ((d + 1 : ℕ) : ℝ) ≤ ((2 ^ (L_w / 10) : ℕ) : ℝ) := by exact_mod_cast hd_small
      simpa using this
    exact h1.trans (div_le_div_of_nonneg_right h2 h2Lw_pos.le)
  have hinside : (2 : ℝ) ^ m_w * ((2 : ℝ) ^ (-((13 * d / 100 : ℕ) : ℝ)) + (d_w : ℝ) / (2 : ℝ) ^ L_w) ≤
      (2 : ℝ) ^ (-((70 * L_w / 100 : ℕ) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m_w)
    refine h1.trans ?_
    rw [mul_div_assoc', ← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnat : m_w + L_w / 10 + 70 * L_w / 100 ≤ L_w := by dsimp only [L_w, k_w] at *; omega
    have hr : ((m_w + L_w / 10 + 70 * L_w / 100 : ℕ) : ℝ) ≤ (L_w : ℝ) := by exact_mod_cast hnat
    push_cast at hr ⊢
    linarith
  have hsqrt_le : Real.sqrt ((2 : ℝ) ^ m_w * ((2 : ℝ) ^ (-((13 * d / 100 : ℕ) : ℝ)) + (d_w : ℝ) / (2 : ℝ) ^ L_w)) ≤
      (2 : ℝ) ^ (-((35 * L_w / 100 : ℕ) : ℝ)) := by
    have h70 : (2 : ℝ) ^ (-((70 * L_w / 100 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-2 * ((35 * L_w / 100 : ℕ) : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hnat : 2 * (35 * L_w / 100) ≤ 70 * L_w / 100 := by omega
      have hr : ((2 * (35 * L_w / 100) : ℕ) : ℝ) ≤ ((70 * L_w / 100 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hr; linarith
    calc Real.sqrt _ ≤ Real.sqrt ((2 : ℝ) ^ (-2 * ((35 * L_w / 100 : ℕ) : ℝ))) :=
          Real.sqrt_le_sqrt (hinside.trans h70)
      _ = (2 : ℝ) ^ (-((35 * L_w / 100 : ℕ) : ℝ)) := by
          rw [show -2 * ((35 * L_w / 100 : ℕ) : ℝ) =
                -((35 * L_w / 100 : ℕ) : ℝ) + -((35 * L_w / 100 : ℕ) : ℝ) by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            Real.sqrt_mul_self (Real.rpow_nonneg (by norm_num) _)]
  have hfin : (2 : ℝ) ^ (m_s - 98 * m_s / 100) *
      ((1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ m_w * ((2 : ℝ) ^ (-((13 * d / 100 : ℕ) : ℝ)) + (d_w : ℝ) / (2 : ℝ) ^ L_w))) ≤
      (2 : ℝ) ^ (m_s - 98 * m_s / 100) * (2 : ℝ) ^ (-((35 * L_w / 100 : ℕ) : ℝ)) := by
    have hnn : 0 ≤ (2 : ℝ) ^ (m_s - 98 * m_s / 100) := by positivity
    have hhalf : (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ m_w * ((2 : ℝ) ^ (-((13 * d / 100 : ℕ) : ℝ)) + (d_w : ℝ) / (2 : ℝ) ^ L_w)) ≤
        (2 : ℝ) ^ (-((35 * L_w / 100 : ℕ) : ℝ)) := by
      have hp : 0 ≤ (2 : ℝ) ^ (-((35 * L_w / 100 : ℕ) : ℝ)) := Real.rpow_nonneg (by norm_num) _
      linarith
    exact mul_le_mul_of_nonneg_left hhalf hnn
  refine hfin.trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hdef_nat : m_s - 98 * m_s / 100 + L_w / 10 ≤ 35 * L_w / 100 := by omega
  have hr : ((m_s - 98 * m_s / 100 + L_w / 10 : ℕ) : ℝ) ≤ ((35 * L_w / 100 : ℕ) : ℝ) := by
    exact_mod_cast hdef_nat
  push_cast at hr; linarith

private def skipIdx (idx k : ℕ) : ℕ := if k < idx then k else k + 1

private lemma skipIdx_lt {N idx k : ℕ} (hk : k < N - 1) : skipIdx idx k < N := by
  dsimp only [skipIdx]; split_ifs <;> omega

private lemma skipIdx_ne (idx k : ℕ) : skipIdx idx k ≠ idx := by
  dsimp only [skipIdx]; split_ifs <;> omega

private lemma xorFoldSkip_eq_xorFold_skipIdx (m_f : ℕ) (term : ℕ → ℕ) (idx : ℕ) :
    ∀ N : ℕ, idx < N →
      xorFoldSkip m_f term idx N = xorFold m_f (fun k => term (skipIdx idx k)) (N - 1)
  | 0, h => by omega
  | N + 1, h => by
    by_cases hNi : N = idx
    · subst hNi
      simp only [xorFoldSkip, ↓reduceIte, Nat.add_sub_cancel, xorFoldSkip_eq_of_le m_f term N N le_rfl]
      have hcongr : ∀ M : ℕ, M ≤ N →
          xorFold m_f term M = xorFold m_f (fun k => term (skipIdx N k)) M := by
        intro M; induction M with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          simp only [xorFold, ih (by omega), skipIdx, show m < N by omega, ↓reduceIte]
      exact hcongr N le_rfl
    · have hlt : idx < N := by omega
      have h1 : N + 1 - 1 = (N - 1) + 1 := by omega
      rw [h1]
      simp only [xorFoldSkip, hNi, ↓reduceIte, xorFold, xorFoldSkip_eq_xorFold_skipIdx m_f term idx N hlt]
      have hskip : skipIdx idx (N - 1) = N := by
        dsimp only [skipIdx]; split_ifs <;> omega
      rw [hskip]

private lemma cgl_xor_step_bound
    {A'' B'' : Finset ℕ} (hA : A''.Nonempty) (hB : B''.Nonempty)
    (N a_cb d c_out c_e3 m_w : ℕ) (hN : 1 ≤ N) (hN_lt : N < 2 ^ a_cb)
    (hm_cb_ge : d / (c_out + 100) ≤ d / c_out)
    (p₁ p₂ : ℕ → ℕ)
    (hp : ∀ x ∈ A'', p₁ x < 2 ^ d ∧ p₂ x < 2 ^ d)
    (hA_ent : ∀ u, 2 ^ (82 * d / 100) * (A''.filter fun x => p₁ x = u).card ≤ A''.card)
    (cb : ℕ × ℕ × ℕ × ℕ → ℕ)
    (hcb_lt : ∀ x < 2 ^ d, ∀ w < 2 ^ m_w, ∀ adv < 2 ^ a_cb, cb (2 ^ d, x, w, adv) < 2 ^ (d / c_out))
    (hcb_sec : IsCglCB N a_cb d m_w c_out c_e3 cb)
    (w_row w'_row : ℕ → ℕ → ℕ)
    (hw_lt : ∀ k < N, ∀ y ∈ B'', w_row k y < 2 ^ m_w)
    (hw'_lt : ∀ k < N, ∀ y ∈ B'', w'_row k y < 2 ^ m_w)
    (idx z₀' : ℕ) (hidx : idx < N)
    (hz₀' : ∀ x ∈ A'', ∀ y ∈ B'', cb (2 ^ d, p₂ x, w'_row idx y, idx) % 2 ^ (d / (c_out + 100)) = z₀') :
    let m_f := d / (c_out + 100)
    let Z : ℕ → ℕ → ℕ := fun x y => xorFold m_f (fun k => cb (2 ^ d, p₁ x, w_row k y, k) % 2 ^ m_f) N
    let Z' : ℕ → ℕ → ℕ := fun x y => xorFold m_f (fun k => cb (2 ^ d, p₂ x, w'_row k y, k) % 2 ^ m_f) N
    let W_star : {y // y ∈ B''} → Fin (2 ^ m_w) := fun y => ⟨w_row idx y.val, hw_lt idx hidx y.val y.2⟩
    distToUnif ((unifSub hA).prod (unifSub hB))
      (fun xy => ((xy.2, (⟨Z' xy.1.val xy.2.val, xorFold_lt m_f _ N⟩ : Fin (2 ^ m_f))),
                  (⟨Z xy.1.val xy.2.val, xorFold_lt m_f _ N⟩ : Fin (2 ^ m_f)))) ≤
      2 * FinDist.tvd ((unifSub hB).map W_star) FinDist.univUniform +
      (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) := by
  classical
  intro m_f Z Z' W_star
  set m_cb := d / c_out
  set t := 2 * (N - 1)
  let Z_of : Fin (2 ^ d) → Fin (2 ^ m_w) → {y // y ∈ B''} → Fin (2 ^ m_f) := fun a w y =>
    ⟨gf2Add m_f (cb (2 ^ d, a.val, w.val, idx) % 2 ^ m_f)
      (xorFoldSkip m_f (fun k => cb (2 ^ d, a.val, w_row k y.val, k) % 2 ^ m_f) idx N),
      gf2Add_lt m_f _ _⟩
  let Z'_of : Fin (2 ^ d) → {y // y ∈ B''} → Fin (2 ^ m_f) := fun a' y =>
    ⟨gf2Add m_f z₀'
      (xorFoldSkip m_f (fun k => cb (2 ^ d, a'.val, w'_row k y.val, k) % 2 ^ m_f) idx N),
      gf2Add_lt m_f _ _⟩
  let G_out : (Fin (2 ^ d) × Fin (2 ^ d)) × (Fin (2 ^ m_w) × {y // y ∈ B''}) →
      ({y // y ∈ B''} × Fin (2 ^ m_f)) × Fin (2 ^ m_f) :=
    fun p => ((p.2.2, Z'_of p.1.2 p.2.2), Z_of p.1.1 p.2.1 p.2.2)
  let p₁F : {x // x ∈ A''} → Fin (2 ^ d) := fun x => ⟨p₁ x.val, (hp x.val x.2).1⟩
  let p₂F : {x // x ∈ A''} → Fin (2 ^ d) := fun x => ⟨p₂ x.val, (hp x.val x.2).2⟩
  let μX : FinDist (Fin (2 ^ d)) := (unifSub hA).map p₁F
  let KX' : Fin (2 ^ d) → FinDist (Fin (2 ^ d)) :=
    condKernel (unifSub hA) p₁F p₂F (diracDist ⟨0, by positivity⟩)
  let μW : FinDist (Fin (2 ^ m_w)) := (unifSub hB).map W_star
  let KY : Fin (2 ^ m_w) → FinDist {y // y ∈ B''} :=
    condKernel (unifSub hB) W_star id (unifSub hB)
  let P_true := (bindDist μX KX').prod (bindDist μW KY)
  let P_unif := (bindDist μX KX').prod (bindDist (FinDist.univUniform (α := Fin (2 ^ m_w))) KY)
  have hstep1 :
      distToUnif ((unifSub hA).prod (unifSub hB))
        (fun xy => ((xy.2, (⟨Z' xy.1.val xy.2.val, xorFold_lt m_f _ N⟩ : Fin (2 ^ m_f))),
                    (⟨Z xy.1.val xy.2.val, xorFold_lt m_f _ N⟩ : Fin (2 ^ m_f)))) =
      distToUnif P_true G_out := by
    have hXeq : bindDist μX KX' = (unifSub hA).map (fun x => (p₁F x, p₂F x)) :=
      bindDist_condKernel_eq_map (unifSub hA) p₁F p₂F _
    have hYeq : bindDist μW KY = (unifSub hB).map (fun y => (W_star y, y)) :=
      bindDist_condKernel_eq_map (unifSub hB) W_star id _
    have hPtrue_eq : P_true = ((unifSub hA).prod (unifSub hB)).map
        (fun xy => ((p₁F xy.1, p₂F xy.1), (W_star xy.2, xy.2))) := by
      dsimp only [P_true]; rw [hXeq, hYeq]
      apply finDist_ext; rintro ⟨⟨a, a'⟩, ⟨w, y⟩⟩
      simp only [FinDist.prod, FinDist.map, sum_filter, Fintype.sum_prod_type]
      rw [sum_mul]
      refine sum_congr rfl (fun x _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun y' _ => ?_)
      by_cases h1 : (p₁F x, p₂F x) = (a, a')
      · by_cases h2 : (W_star y', y') = (w, y)
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    have hG_match : ∀ xy : {x // x ∈ A''} × {y // y ∈ B''},
        G_out ((p₁F xy.1, p₂F xy.1), (W_star xy.2, xy.2)) =
        ((xy.2, (⟨Z' xy.1.val xy.2.val, xorFold_lt m_f _ N⟩ : Fin (2 ^ m_f))),
         (⟨Z xy.1.val xy.2.val, xorFold_lt m_f _ N⟩ : Fin (2 ^ m_f))) := by
      rintro ⟨x, y⟩
      dsimp only [G_out]
      refine Prod.ext (Prod.ext rfl ?_) ?_
      · apply Fin.ext; dsimp only [Z'_of, Z', p₂F]
        rw [xorFold_split m_f _ idx N hidx, hz₀' x.val x.2 y.val y.2]
      · apply Fin.ext; dsimp only [Z_of, Z, p₁F, W_star]
        rw [xorFold_split m_f _ idx N hidx]
    unfold distToUnif
    rw [hPtrue_eq, finDist_map_comp, finDist_map_comp]
    have hfn1 : (G_out ∘ fun xy : {x // x ∈ A''} × {y // y ∈ B''} => ((p₁F xy.1, p₂F xy.1), (W_star xy.2, xy.2))) =
        (fun xy => ((xy.2, (⟨Z' xy.1.val xy.2.val, xorFold_lt m_f _ N⟩ : Fin (2 ^ m_f))),
                    (⟨Z xy.1.val xy.2.val, xorFold_lt m_f _ N⟩ : Fin (2 ^ m_f)))) :=
      funext hG_match
    have hfn2 : ((Prod.fst ∘ G_out) ∘ fun xy : {x // x ∈ A''} × {y // y ∈ B''} => ((p₁F xy.1, p₂F xy.1), (W_star xy.2, xy.2))) =
        (Prod.fst ∘ fun xy => ((xy.2, (⟨Z' xy.1.val xy.2.val, xorFold_lt m_f _ N⟩ : Fin (2 ^ m_f))),
                    (⟨Z xy.1.val xy.2.val, xorFold_lt m_f _ N⟩ : Fin (2 ^ m_f)))) :=
      funext (fun xy => congrArg Prod.fst (hG_match xy))
    rw [hfn1, hfn2]
  rw [hstep1]
  have htvd_swap : FinDist.tvd P_true P_unif ≤ FinDist.tvd μW FinDist.univUniform := by
    calc FinDist.tvd P_true P_unif
        ≤ FinDist.tvd (bindDist μX KX') (bindDist μX KX') +
          FinDist.tvd (bindDist μW KY) (bindDist FinDist.univUniform KY) :=
          FinDist.tvd_prod_le _ _ _ _
      _ = FinDist.tvd (bindDist μW KY) (bindDist FinDist.univUniform KY) := by simp [FinDist.tvd]
      _ = FinDist.tvd μW FinDist.univUniform := tvd_bindDist_left μW FinDist.univUniform KY
  have htri := distToUnif_triangle P_true P_unif G_out
  let weight : (Fin (2 ^ d) → Fin (2 ^ d)) × (Fin (2 ^ m_w) → {y // y ∈ B''}) → ℝ :=
    fun fg => (∏ a : Fin (2 ^ d), (KX' a).prob (fg.1 a)) *
              (∏ w : Fin (2 ^ m_w), (KY w).prob (fg.2 w))
  let Q_det : (Fin (2 ^ d) → Fin (2 ^ d)) × (Fin (2 ^ m_w) → {y // y ∈ B''}) →
      FinDist ((Fin (2 ^ d) × Fin (2 ^ d)) × (Fin (2 ^ m_w) × {y // y ∈ B''})) :=
    fun fg => (μX.prod (FinDist.univUniform (α := Fin (2 ^ m_w)))).map
      (fun aw => ((aw.1, fg.1 aw.1), (aw.2, fg.2 aw.2)))
  have hP_decomp : ∀ p, P_unif.prob p = ∑ fg, weight fg * (Q_det fg).prob p := by
    rintro ⟨⟨a, a'⟩, ⟨w, y⟩⟩
    have hQprob : ∀ fg, (Q_det fg).prob ((a, a'), (w, y)) =
        μX.prob a * (FinDist.univUniform (α := Fin (2 ^ m_w))).prob w *
        (if fg.1 a = a' then (1 : ℝ) else 0) * (if fg.2 w = y then (1 : ℝ) else 0) := by
      intro fg
      simp only [Q_det, FinDist.map, FinDist.prod, sum_filter, Fintype.sum_prod_type]
      rw [sum_eq_single a]
      · rw [sum_eq_single w]
        · by_cases h1 : fg.1 a = a' <;> by_cases h2 : fg.2 w = y <;> simp [h1, h2]
        · intro w' _ hw'
          exact if_neg (fun h => hw' (congrArg (fun p : (Fin (2 ^ d) × Fin (2 ^ d)) × (Fin (2 ^ m_w) × {y // y ∈ B''}) => p.2.1) h))
        · intro hm; exact absurd (mem_univ w) hm
      · intro a₁ _ ha₁
        exact sum_eq_zero (fun w' _ => if_neg (fun h => ha₁ (congrArg (fun p : (Fin (2 ^ d) × Fin (2 ^ d)) × (Fin (2 ^ m_w) × {y // y ∈ B''}) => p.1.1) h)))
      · intro hm; exact absurd (mem_univ a) hm
    simp_rw [hQprob, weight]
    rw [Fintype.sum_prod_type]
    have hfactor : ∑ g₀ : Fin (2 ^ d) → Fin (2 ^ d), ∑ ψ : Fin (2 ^ m_w) → {y // y ∈ B''},
        (∏ a₁, (KX' a₁).prob (g₀ a₁)) * (∏ w₁, (KY w₁).prob (ψ w₁)) *
          (μX.prob a * (FinDist.univUniform (α := Fin (2 ^ m_w))).prob w *
            (if g₀ a = a' then 1 else 0) * (if ψ w = y then 1 else 0)) =
        (μX.prob a * (FinDist.univUniform (α := Fin (2 ^ m_w))).prob w) *
        (∑ g₀ : Fin (2 ^ d) → Fin (2 ^ d), (∏ a₁, (KX' a₁).prob (g₀ a₁)) * (if g₀ a = a' then (1 : ℝ) else 0)) *
        (∑ ψ : Fin (2 ^ m_w) → {y // y ∈ B''}, (∏ w₁, (KY w₁).prob (ψ w₁)) * (if ψ w = y then (1 : ℝ) else 0)) := by
      have hA : (μX.prob a * (FinDist.univUniform (α := Fin (2 ^ m_w))).prob w) *
          (∑ g₀ : Fin (2 ^ d) → Fin (2 ^ d), (∏ a₁, (KX' a₁).prob (g₀ a₁)) * (if g₀ a = a' then (1 : ℝ) else 0)) =
          ∑ g₀ : Fin (2 ^ d) → Fin (2 ^ d),
            (μX.prob a * (FinDist.univUniform (α := Fin (2 ^ m_w))).prob w) *
              ((∏ a₁, (KX' a₁).prob (g₀ a₁)) * (if g₀ a = a' then (1 : ℝ) else 0)) :=
        mul_sum _ _ _
      rw [hA, sum_mul]
      refine sum_congr rfl (fun g₀ _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun ψ _ => by ring)
    rw [hfactor, markov_kernel_convex_eval KX' a (fun v => if v = a' then 1 else 0),
      markov_kernel_convex_eval KY w (fun v => if v = y then 1 else 0)]
    have hS1 : ∑ v : Fin (2 ^ d), (KX' a).prob v * (if v = a' then (1 : ℝ) else 0) = (KX' a).prob a' := by
      rw [sum_eq_single a']
      · simp
      · intro v _ hv; simp [hv]
      · intro hm; exact absurd (mem_univ a') hm
    have hS2 : ∑ v : {y // y ∈ B''}, (KY w).prob v * (if v = y then (1 : ℝ) else 0) = (KY w).prob y := by
      rw [sum_eq_single y]
      · simp
      · intro v _ hv; simp [hv]
      · intro hm; exact absurd (mem_univ y) hm
    rw [hS1, hS2]
    dsimp only [P_unif, FinDist.prod, bindDist]; ring
  have hw_nonneg : ∀ fg ∈ (Finset.univ : Finset _), 0 ≤ weight fg := fun fg _ =>
    mul_nonneg (markov_kernel_weights_nonneg KX' fg.1) (markov_kernel_weights_nonneg KY fg.2)
  have hw_sum : ∑ fg, weight fg = 1 := by
    rw [Fintype.sum_prod_type]
    have : ∑ g₀ : Fin (2 ^ d) → Fin (2 ^ d), ∑ ψ : Fin (2 ^ m_w) → {y // y ∈ B''},
        (∏ a₁, (KX' a₁).prob (g₀ a₁)) * (∏ w₁, (KY w₁).prob (ψ w₁)) =
        (∑ g₀ : Fin (2 ^ d) → Fin (2 ^ d), ∏ a₁, (KX' a₁).prob (g₀ a₁)) *
        (∑ ψ : Fin (2 ^ m_w) → {y // y ∈ B''}, ∏ w₁, (KY w₁).prob (ψ w₁)) := by
      rw [sum_mul]; refine sum_congr rfl (fun g₀ _ => by rw [mul_sum])
    rw [this, markov_kernel_weights_sum KX', markov_kernel_weights_sum KY, mul_one]
  have hdet_bound : ∀ fg : (Fin (2 ^ d) → Fin (2 ^ d)) × (Fin (2 ^ m_w) → {y // y ∈ B''}),
      distToUnif (Q_det fg) G_out ≤ (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) := by
    rintro ⟨g₀, ψ⟩
    let μ : ℕ → ℝ := fun x => if hx : x < 2 ^ d then μX.prob ⟨x, hx⟩ else 0
    have hμ_cond : ∀ x < 2 ^ d, 0 ≤ μ x ∧ (2 : ℝ) ^ (82 * d / 100) * μ x ≤ 1 := by
      intro x hx
      have hprob : μ x = ((A''.filter fun a => p₁ a = x).card : ℝ) / (A''.card : ℝ) := by
        simp only [μ, dif_pos hx, μX, FinDist.map, unifSub_prob, sum_const, nsmul_eq_mul, one_div]
        rw [div_eq_mul_inv]; congr 1
        have hcard : (Finset.univ.filter fun a : {a // a ∈ A''} => p₁F a = ⟨x, hx⟩).card =
            (A''.filter fun a => p₁ a = x).card := by
          simpa [p₁F, Fin.ext_iff] using card_filter_subtype (S := A'') (fun a => p₁ a = x)
        exact_mod_cast hcard
      rw [hprob]
      have hA_pos : (0 : ℝ) < (A''.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
      refine ⟨div_nonneg (Nat.cast_nonneg _) hA_pos.le, ?_⟩
      rw [mul_div_assoc', div_le_one hA_pos]
      have hc : ((2 ^ (82 * d / 100) * (A''.filter fun a => p₁ a = x).card : ℕ) : ℝ) ≤ (A''.card : ℝ) := by
        exact_mod_cast hA_ent x
      push_cast at hc; linarith
    have hμ_sum : ∑ x ∈ range (2 ^ d), μ x = 1 := by
      have h1 : ∑ x ∈ range (2 ^ d), μ x = ∑ x : Fin (2 ^ d), μX.prob x := by
        rw [← Fin.sum_univ_eq_sum_range (fun x => μ x)]
        refine sum_congr rfl (fun x _ => ?_)
        simp [μ, x.isLt]
      rw [h1, μX.sum_eq_one]
    let adv : Fin t → ℕ := fun j =>
      if j.val < N - 1 then skipIdx idx j.val else skipIdx idx (j.val - (N - 1))
    let g_cb : Fin t → ℕ → ℕ := fun j x =>
      if j.val < N - 1 then x else if hx : x < 2 ^ d then (g₀ ⟨x, hx⟩).val else 0
    let f_cb : Fin t → ℕ → ℕ := fun j w =>
      if hw : w < 2 ^ m_w then
        if j.val < N - 1 then w_row (skipIdx idx j.val) (ψ ⟨w, hw⟩).val
        else w'_row (skipIdx idx (j.val - (N - 1))) (ψ ⟨w, hw⟩).val
      else 0
    have hadv_ok : ∀ j : Fin t, adv j < 2 ^ a_cb ∧ adv j ≠ idx := by
      intro j; dsimp only [adv]; split_ifs with hj
      · exact ⟨(skipIdx_lt hj).trans hN_lt, skipIdx_ne idx j.val⟩
      · have hj' : j.val - (N - 1) < N - 1 := by omega
        exact ⟨(skipIdx_lt hj').trans hN_lt, skipIdx_ne idx _⟩
    have hg_ok : ∀ j x, x < 2 ^ d → g_cb j x < 2 ^ d := by
      intro j x hx; dsimp only [g_cb]; by_cases hj : j.val < N - 1
      · simp [hj, hx]
      · simp [hj, hx]
    have hf_ok : ∀ j w, w < 2 ^ m_w → f_cb j w < 2 ^ m_w := by
      intro j w hw; dsimp only [f_cb]; rw [dif_pos hw]; split_ifs with hj
      · exact hw_lt _ (skipIdx_lt hj) _ (ψ ⟨w, hw⟩).2
      · have hj' : j.val - (N - 1) < N - 1 := by omega
        exact hw'_lt _ (skipIdx_lt hj') _ (ψ ⟨w, hw⟩).2
    have hcgl := hcb_sec μ hμ_cond hμ_sum idx adv (hidx.trans hN_lt) hadv_ok g_cb f_cb hg_ok hf_ok
    let toCB : Fin (2 ^ d) × Fin (2 ^ m_w) →
        (Fin (2 ^ m_w) × (Fin t → Fin (2 ^ m_cb))) × Fin (2 ^ m_cb) := fun aw =>
      ((aw.2, fun j => ⟨cb (2 ^ d, g_cb j aw.1.val, f_cb j aw.2.val, adv j),
          hcb_lt _ (hg_ok j _ aw.1.isLt) _ (hf_ok j _ aw.2.isLt) _ (hadv_ok j).1⟩),
       ⟨cb (2 ^ d, aw.1.val, aw.2.val, idx),
          hcb_lt _ aw.1.isLt _ aw.2.isLt _ (hidx.trans hN_lt)⟩)
    let P_cb := (μX.prod (FinDist.univUniform (α := Fin (2 ^ m_w)))).map toCB
    have hPcb_tvd : FinDist.tvd P_cb ((P_cb.map Prod.fst).prod FinDist.univUniform) ≤
        (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) := by
      have h2mw_pos : (0 : ℝ) < (2 : ℝ) ^ m_w := by positivity
      have hsum_eq : ∑ w : Fin (2 ^ m_w), ∑ zT : Fin t → Fin (2 ^ m_cb), ∑ z : Fin (2 ^ m_cb),
          |P_cb.prob ((w, zT), z) - ((P_cb.map Prod.fst).prod FinDist.univUniform).prob ((w, zT), z)| =
          (1 / (2 : ℝ) ^ m_w) *
          ∑ w ∈ range (2 ^ m_w), ∑ zT : Fin t → Fin (2 ^ m_cb), ∑ z ∈ range (2 ^ m_cb),
            |(∑ x ∈ (range (2 ^ d)).filter (fun x =>
                cb (2 ^ d, x, w, idx) = z ∧ ∀ j, cb (2 ^ d, g_cb j x, f_cb j w, adv j) = (zT j).val), μ x) -
             (∑ x ∈ (range (2 ^ d)).filter (fun x =>
                ∀ j, cb (2 ^ d, g_cb j x, f_cb j w, adv j) = (zT j).val), μ x) / (2 : ℝ) ^ m_cb| := by
        rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl (fun w _ => ?_)
        rw [mul_sum]
        refine sum_congr rfl (fun zT _ => ?_)
        rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl (fun z _ => ?_)
        have hp1 : P_cb.prob ((w, zT), z) =
            (1 / (2 : ℝ) ^ m_w) * ∑ x ∈ (range (2 ^ d)).filter (fun x =>
              cb (2 ^ d, x, w.val, idx) = z.val ∧ ∀ j, cb (2 ^ d, g_cb j x, f_cb j w.val, adv j) = (zT j).val), μ x := by
          simp only [P_cb, FinDist.map, FinDist.prod, FinDist.univUniform, Fintype.card_fin,
            Nat.cast_pow, Nat.cast_ofNat, sum_filter, Fintype.sum_prod_type]
          rw [← Fin.sum_univ_eq_sum_range, mul_sum]
          refine sum_congr rfl (fun x _ => ?_)
          rw [sum_eq_single w]
          · simp only [μ, dif_pos x.isLt]
            have hiff : toCB (x, w) = ((w, zT), z) ↔
                (cb (2 ^ d, x.val, w.val, idx) = z.val ∧ ∀ j, cb (2 ^ d, g_cb j x.val, f_cb j w.val, adv j) = (zT j).val) := by
              constructor
              · intro h
                have hz := congrArg (Fin.val ∘ Prod.snd) h
                have hzT := congrArg (Prod.snd ∘ Prod.fst) h
                refine ⟨hz, fun j => congrArg Fin.val (congrFun hzT j)⟩
              · rintro ⟨hz, hzT⟩
                refine Prod.ext (Prod.ext rfl (funext (fun j => Fin.ext (hzT j)))) (Fin.ext hz)
            by_cases hc : cb (2 ^ d, x.val, w.val, idx) = z.val ∧
                ∀ j, cb (2 ^ d, g_cb j x.val, f_cb j w.val, adv j) = (zT j).val
            · rw [if_pos (hiff.mpr hc), if_pos hc]; ring
            · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, mul_zero]
          · intro w' _ hw'
            exact if_neg (fun h => hw' (congrArg (fun p : (Fin (2 ^ m_w) × (Fin t → Fin (2 ^ m_cb))) × Fin (2 ^ m_cb) => p.1.1) h))
          · intro hm; exact absurd (mem_univ w) hm
        have hp2 : ((P_cb.map Prod.fst).prod FinDist.univUniform).prob ((w, zT), z) =
            (1 / (2 : ℝ) ^ m_w) * ((∑ x ∈ (range (2 ^ d)).filter (fun x =>
              ∀ j, cb (2 ^ d, g_cb j x, f_cb j w.val, adv j) = (zT j).val), μ x) / (2 : ℝ) ^ m_cb) := by
          have hmarg : (P_cb.map Prod.fst).prob (w, zT) =
              (1 / (2 : ℝ) ^ m_w) * ∑ x ∈ (range (2 ^ d)).filter (fun x =>
                ∀ j, cb (2 ^ d, g_cb j x, f_cb j w.val, adv j) = (zT j).val), μ x := by
            have hcomp : P_cb.map Prod.fst =
                (μX.prod (FinDist.univUniform (α := Fin (2 ^ m_w)))).map (Prod.fst ∘ toCB) :=
              finDist_map_comp _ toCB Prod.fst
            rw [hcomp]
            simp only [FinDist.map, FinDist.prod, FinDist.univUniform, Fintype.card_fin,
              Nat.cast_pow, Nat.cast_ofNat, sum_filter, Fintype.sum_prod_type]
            rw [← Fin.sum_univ_eq_sum_range, mul_sum]
            refine sum_congr rfl (fun x _ => ?_)
            rw [sum_eq_single w]
            · simp only [μ, dif_pos x.isLt, Function.comp_apply]
              have hiff : (toCB (x, w)).1 = (w, zT) ↔
                  ∀ j, cb (2 ^ d, g_cb j x.val, f_cb j w.val, adv j) = (zT j).val := by
                constructor
                · intro h j; exact congrArg Fin.val (congrFun (congrArg Prod.snd h) j)
                · intro h; exact Prod.ext rfl (funext (fun j => Fin.ext (h j)))
              by_cases hc : ∀ j, cb (2 ^ d, g_cb j x.val, f_cb j w.val, adv j) = (zT j).val
              · rw [if_pos (hiff.mpr hc), if_pos hc]; ring
              · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, mul_zero]
            · intro w' _ hw'
              exact if_neg (fun h => hw' (congrArg Prod.fst h))
            · intro hm; exact absurd (mem_univ w) hm
          simp only [FinDist.prod, FinDist.univUniform, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
          rw [hmarg]; ring
        rw [hp1, hp2, ← mul_sub, abs_mul, abs_of_pos (div_pos one_pos h2mw_pos)]
      unfold FinDist.tvd
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, hsum_eq]
      have hle : (1 / 2 : ℝ) * ((1 / (2 : ℝ) ^ m_w) * (2 * (2 : ℝ) ^ m_w / (2 : ℝ) ^ (d / c_e3))) =
          (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_eq_one_div]
        have hpos3 : (0 : ℝ) < (2 : ℝ) ^ (d / c_e3) := by positivity
        field_simp [h2mw_pos.ne', hpos3.ne']
      calc (1 / 2 : ℝ) * ((1 / (2 : ℝ) ^ m_w) * _)
          ≤ (1 / 2 : ℝ) * ((1 / (2 : ℝ) ^ m_w) * (2 * (2 : ℝ) ^ m_w / (2 : ℝ) ^ (d / c_e3))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcgl (div_nonneg zero_le_one h2mw_pos.le)) (by norm_num)
        _ = _ := hle
    let h₁ : Fin (2 ^ m_w) × (Fin t → Fin (2 ^ m_cb)) → {y // y ∈ B''} × Fin (2 ^ m_f) := fun wz =>
      (ψ wz.1,
       ⟨gf2Add m_f z₀' (xorFold m_f (fun k =>
          if hk : k < N - 1 then (wz.2 ⟨(N - 1) + k, by omega⟩).val % 2 ^ m_f else 0) (N - 1)),
        gf2Add_lt m_f _ _⟩)
    let h₂ : Fin (2 ^ m_w) × (Fin t → Fin (2 ^ m_cb)) → ℕ := fun wz =>
      xorFold m_f (fun k => if hk : k < N - 1 then (wz.2 ⟨k, by omega⟩).val % 2 ^ m_f else 0) (N - 1)
    have hdpi := distToUnif_map_trunc_xor hm_cb_ge P_cb h₁ h₂
    have heq_dist :
        distToUnif (Q_det (g₀, ψ)) G_out =
        distToUnif P_cb (fun p => (h₁ p.1, (⟨gf2Add m_f (p.2.val % 2 ^ m_f) (h₂ p.1), gf2Add_lt m_f _ _⟩ : Fin (2 ^ m_f)))) := by
      have hxor_eq : ∀ {M : ℕ} (f₁ f₂ : ℕ → ℕ), (∀ k < M, f₁ k = f₂ k) →
          xorFold m_f f₁ M = xorFold m_f f₂ M := by
        intro M; induction M with
        | zero => intro _ _ _; rfl
        | succ m ih =>
          intro f₁ f₂ h
          simp only [xorFold, ih f₁ f₂ (fun k hk => h k (by omega)), h m (by omega)]
      have hpoint : ∀ aw : Fin (2 ^ d) × Fin (2 ^ m_w),
          G_out ((aw.1, g₀ aw.1), (aw.2, ψ aw.2)) =
          (h₁ (toCB aw).1, ⟨gf2Add m_f ((toCB aw).2.val % 2 ^ m_f) (h₂ (toCB aw).1), gf2Add_lt m_f _ _⟩) := by
        rintro ⟨a, w⟩
        dsimp only [G_out]
        refine Prod.ext (Prod.ext rfl ?_) ?_
        · apply Fin.ext; dsimp only [Z'_of, h₁, toCB]
          rw [xorFoldSkip_eq_xorFold_skipIdx m_f _ idx N hidx]
          congr 1
          refine hxor_eq _ _ (fun k hk => ?_)
          simp only [dif_pos hk]
          have hge : ¬ ((N - 1) + k < N - 1) := by omega
          have hsub : (N - 1) + k - (N - 1) = k := by omega
          simp only [g_cb, f_cb, adv, hge, ↓reduceIte, dif_pos a.isLt, dif_pos w.isLt, hsub]
        · apply Fin.ext; dsimp only [Z_of, h₂, toCB]
          rw [xorFoldSkip_eq_xorFold_skipIdx m_f _ idx N hidx]
          congr 1
          refine hxor_eq _ _ (fun k hk => ?_)
          simp only [dif_pos hk]
          simp only [g_cb, f_cb, adv, hk, ↓reduceIte, dif_pos w.isLt]
      unfold distToUnif
      dsimp only [Q_det, P_cb]
      rw [finDist_map_comp, finDist_map_comp, finDist_map_comp, finDist_map_comp]
      have h1 : (G_out ∘ fun aw : Fin (2 ^ d) × Fin (2 ^ m_w) => ((aw.1, g₀ aw.1), (aw.2, ψ aw.2))) =
          ((fun p => (h₁ p.1, (⟨gf2Add m_f (p.2.val % 2 ^ m_f) (h₂ p.1), gf2Add_lt m_f _ _⟩ : Fin (2 ^ m_f)))) ∘ toCB) :=
        funext hpoint
      have h2 : ((Prod.fst ∘ G_out) ∘ fun aw : Fin (2 ^ d) × Fin (2 ^ m_w) => ((aw.1, g₀ aw.1), (aw.2, ψ aw.2))) =
          ((Prod.fst ∘ fun p => (h₁ p.1, (⟨gf2Add m_f (p.2.val % 2 ^ m_f) (h₂ p.1), gf2Add_lt m_f _ _⟩ : Fin (2 ^ m_f)))) ∘ toCB) :=
        funext (fun aw => congrArg Prod.fst (hpoint aw))
      rw [h1, h2]
    rw [heq_dist]
    exact hdpi.trans hPcb_tvd
  have hconv := distToUnif_convex_le Finset.univ weight hw_nonneg P_unif Q_det hP_decomp G_out
  have hsum_bd : ∑ fg, weight fg * distToUnif (Q_det fg) G_out ≤ (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) := by
    calc ∑ fg, weight fg * distToUnif (Q_det fg) G_out
        ≤ ∑ fg, weight fg * (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) :=
          sum_le_sum (fun fg hfg => mul_le_mul_of_nonneg_left (hdet_bound fg) (hw_nonneg fg hfg))
      _ = (∑ fg, weight fg) * (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) := by rw [← sum_mul]
      _ = (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) := by rw [hw_sum, one_mul]
  linarith

end StepBounds

section Assembly

private lemma distToUnif_unifProd_eq {A S : Finset ℕ} (hA : A.Nonempty) (hS : S.Nonempty)
    {Δ : Type*} [Fintype Δ] [Nonempty Δ] [DecidableEq Δ] (Z' Z : ℕ → ℕ → Δ) :
    distToUnif ((unifSub hA).prod (unifSub hS))
      (fun xy => ((xy.2, Z' xy.1.val xy.2.val), Z xy.1.val xy.2.val)) =
    (1 / (S.card : ℝ)) * ∑ y ∈ S, (1 / 2 : ℝ) * ∑ w' : Δ, ∑ w : Δ,
      |(((A.filter fun x => Z' x y = w' ∧ Z x y = w).card : ℝ) / (A.card : ℝ)) -
       (((A.filter fun x => Z' x y = w').card : ℝ) / (A.card : ℝ)) * (1 / (Fintype.card Δ : ℝ))| := by
  classical
  unfold distToUnif FinDist.tvd
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hterm : ∀ (y : {y // y ∈ S}) (w' w : Δ),
      |(((unifSub hA).prod (unifSub hS)).map (fun xy => ((xy.2, Z' xy.1.val xy.2.val), Z xy.1.val xy.2.val))).prob ((y, w'), w) -
       ((((unifSub hA).prod (unifSub hS)).map (Prod.fst ∘ fun xy => ((xy.2, Z' xy.1.val xy.2.val), Z xy.1.val xy.2.val))).prod
         FinDist.univUniform).prob ((y, w'), w)| =
      (1 / (S.card : ℝ)) *
        |(((A.filter fun x => Z' x y.val = w' ∧ Z x y.val = w).card : ℝ) / (A.card : ℝ)) -
         (((A.filter fun x => Z' x y.val = w').card : ℝ) / (A.card : ℝ)) * (1 / (Fintype.card Δ : ℝ))| := by
    intro y w' w
    have hp1 : (((unifSub hA).prod (unifSub hS)).map
        (fun xy => ((xy.2, Z' xy.1.val xy.2.val), Z xy.1.val xy.2.val))).prob ((y, w'), w) =
        (1 / (S.card : ℝ)) * (((A.filter fun x => Z' x y.val = w' ∧ Z x y.val = w).card : ℝ) / (A.card : ℝ)) := by
      simp only [FinDist.map, FinDist.prod, unifSub_prob, sum_filter, Fintype.sum_prod_type]
      have hinner : ∀ x : {x // x ∈ A},
          (∑ y' : {y' // y' ∈ S},
            if ((y', Z' x.val y'.val), Z x.val y'.val) = ((y, w'), w) then (1 / (A.card : ℝ)) * (1 / (S.card : ℝ)) else 0) =
          if Z' x.val y.val = w' ∧ Z x.val y.val = w then (1 / (S.card : ℝ)) * (1 / (A.card : ℝ)) else 0 := fun x => by
        rw [sum_eq_single y]
        · by_cases h : Z' x.val y.val = w' ∧ Z x.val y.val = w <;> simp [h] <;> ring
        · intro y' _ hy'; exact if_neg (fun heq => hy' (congrArg (fun p : ({y // y ∈ S} × Δ) × Δ => p.1.1) heq))
        · intro hm; exact absurd (mem_univ y) hm
      simp_rw [hinner, ← sum_filter, sum_const, nsmul_eq_mul]
      rw [card_filter_subtype (fun x => Z' x y.val = w' ∧ Z x y.val = w)]; ring
    have hp2 : ((((unifSub hA).prod (unifSub hS)).map
        (Prod.fst ∘ fun xy => ((xy.2, Z' xy.1.val xy.2.val), Z xy.1.val xy.2.val))).prod
          FinDist.univUniform).prob ((y, w'), w) =
        (1 / (S.card : ℝ)) * ((((A.filter fun x => Z' x y.val = w').card : ℝ) / (A.card : ℝ)) *
          (1 / (Fintype.card Δ : ℝ))) := by
      simp only [FinDist.prod, FinDist.map, FinDist.univUniform, unifSub_prob, sum_filter,
        Fintype.sum_prod_type, Function.comp_apply]
      have hinner : ∀ x : {x // x ∈ A},
          (∑ y' : {y' // y' ∈ S},
            if (y', Z' x.val y'.val) = (y, w') then (1 / (A.card : ℝ)) * (1 / (S.card : ℝ)) else 0) =
          if Z' x.val y.val = w' then (1 / (S.card : ℝ)) * (1 / (A.card : ℝ)) else 0 := fun x => by
        rw [sum_eq_single y]
        · by_cases h : Z' x.val y.val = w' <;> simp [h] <;> ring
        · intro y' _ hy'; exact if_neg (fun heq => hy' (congrArg Prod.fst heq))
        · intro hm; exact absurd (mem_univ y) hm
      simp_rw [hinner, ← sum_filter, sum_const, nsmul_eq_mul]
      rw [card_filter_subtype (fun x => Z' x y.val = w')]; ring
    rw [hp1, hp2, ← mul_sub, abs_mul, abs_of_pos (div_pos one_pos (Nat.cast_pos.mpr hS.card_pos))]
  have h1 : ∀ y : {y // y ∈ S},
      ∑ w' : Δ, ∑ w : Δ,
        |(((unifSub hA).prod (unifSub hS)).map (fun xy => ((xy.2, Z' xy.1.val xy.2.val), Z xy.1.val xy.2.val))).prob ((y, w'), w) -
         ((((unifSub hA).prod (unifSub hS)).map (Prod.fst ∘ fun xy => ((xy.2, Z' xy.1.val xy.2.val), Z xy.1.val xy.2.val))).prod
           FinDist.univUniform).prob ((y, w'), w)| =
      (1 / (S.card : ℝ)) * ∑ w' : Δ, ∑ w : Δ,
        |(((A.filter fun x => Z' x y.val = w' ∧ Z x y.val = w).card : ℝ) / (A.card : ℝ)) -
         (((A.filter fun x => Z' x y.val = w').card : ℝ) / (A.card : ℝ)) * (1 / (Fintype.card Δ : ℝ))| := fun y => by
    simp_rw [hterm y, ← mul_sum]
  simp_rw [h1, ← mul_sum]
  rw [sum_coe_sort S (fun y => ∑ w' : Δ, ∑ w : Δ,
    |(((A.filter fun x => Z' x y = w' ∧ Z x y = w).card : ℝ) / (A.card : ℝ)) -
     (((A.filter fun x => Z' x y = w').card : ℝ) / (A.card : ℝ)) * (1 / (Fintype.card Δ : ℝ))|)]
  rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, mul_sum]

private lemma distToUnif_partition_right {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty)
    {Δ : Type*} [Fintype Δ] [Nonempty Δ] [DecidableEq Δ]
    (key : ℕ → ℕ) (K : Finset ℕ) (hkey : ∀ y ∈ B, key y ∈ K)
    (Z' : ℕ → ℕ → Δ) (Z : ℕ → ℕ → Δ) :
    distToUnif ((unifSub hA).prod (unifSub hB))
      (fun xy => ((xy.2, Z' xy.1.val xy.2.val), Z xy.1.val xy.2.val)) ≤
    ∑ k ∈ K,
      if hk : (B.filter fun y => key y = k).Nonempty then
        (((B.filter fun y => key y = k).card : ℝ) / (B.card : ℝ)) *
          distToUnif ((unifSub hA).prod (unifSub hk))
            (fun xy => ((xy.2, Z' xy.1.val xy.2.val), Z xy.1.val xy.2.val))
      else 0 := by
  classical
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  rw [distToUnif_unifProd_eq hA hB Z' Z]
  let termY : ℕ → ℝ := fun y => (1 / 2 : ℝ) * ∑ w' : Δ, ∑ w : Δ,
    |(((A.filter fun x => Z' x y = w' ∧ Z x y = w).card : ℝ) / (A.card : ℝ)) -
     (((A.filter fun x => Z' x y = w').card : ℝ) / (A.card : ℝ)) * (1 / (Fintype.card Δ : ℝ))|
  have hRHS : ∑ k ∈ K,
      (if hk : (B.filter fun y => key y = k).Nonempty then
        (((B.filter fun y => key y = k).card : ℝ) / (B.card : ℝ)) *
          distToUnif ((unifSub hA).prod (unifSub hk)) (fun xy => ((xy.2, Z' xy.1.val xy.2.val), Z xy.1.val xy.2.val))
      else 0) = (1 / (B.card : ℝ)) * ∑ k ∈ K, ∑ y ∈ B.filter (fun y => key y = k), termY y := by
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [distToUnif_unifProd_eq hA hk Z' Z]
      have hpos : (0 : ℝ) < ((B.filter fun y => key y = k).card : ℝ) := Nat.cast_pos.mpr hk.card_pos
      rw [← mul_assoc, div_mul_one_div_self hpos.ne']
    · simp only [not_nonempty_iff_eq_empty] at hk; rw [hk, Finset.sum_empty, mul_zero]
  rw [hRHS]
  have hpart : ∑ k ∈ K, ∑ y ∈ B.filter (fun y => key y = k), termY y = ∑ y ∈ B, termY y := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext y; simp only [mem_biUnion, mem_filter]
      exact ⟨fun ⟨_, _, hyB, _⟩ => hyB, fun hyB => ⟨key y, hkey y hyB, hyB, rfl⟩⟩
    · intro k₁ _ k₂ _ hne; rw [Function.onFun, disjoint_left]; intro y hy1 hy2
      exact hne ((mem_filter.mp hy1).2.symm.trans (mem_filter.mp hy2).2)
  exact le_of_eq (by rw [hpart])

private lemma distToUnif_partition_left {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty)
    {Δ : Type*} [Fintype Δ] [Nonempty Δ] [DecidableEq Δ]
    (key : ℕ → ℕ) (K : Finset ℕ) (hkey : ∀ x ∈ A, key x ∈ K)
    (Z' : ℕ → ℕ → Δ) (Z : ℕ → ℕ → Δ) :
    distToUnif ((unifSub hA).prod (unifSub hB))
      (fun xy => ((xy.2, Z' xy.1.val xy.2.val), Z xy.1.val xy.2.val)) ≤
    ∑ k ∈ K,
      if hk : (A.filter fun x => key x = k).Nonempty then
        (((A.filter fun x => key x = k).card : ℝ) / (A.card : ℝ)) *
          distToUnif ((unifSub hk).prod (unifSub hB))
            (fun xy => ((xy.2, Z' xy.1.val xy.2.val), Z xy.1.val xy.2.val))
      else 0 := by
  classical
  let w : ℕ → ℝ := fun k => ((A.filter fun x => key x = k).card : ℝ) / (A.card : ℝ)
  let μk : ℕ → FinDist ({x // x ∈ A} × {y // y ∈ B}) := fun k =>
    if hk : (A.filter fun x => key x = k).Nonempty then
      ((unifSub hk).map (fun x => (⟨x.val, (mem_filter.mp x.2).1⟩ : {x // x ∈ A}))).prod (unifSub hB)
    else (unifSub hA).prod (unifSub hB)
  have hP : ∀ xy : {x // x ∈ A} × {y // y ∈ B},
      ((unifSub hA).prod (unifSub hB)).prob xy = ∑ k ∈ K, w k * (μk k).prob xy := by
    rintro ⟨x, y⟩
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    rw [sum_eq_single (key x.val)]
    · have hk : (A.filter fun a => key a = key x.val).Nonempty :=
        ⟨x.val, mem_filter.mpr ⟨x.2, rfl⟩⟩
      simp only [μk, dif_pos hk, FinDist.prod, FinDist.map, unifSub_prob, sum_filter]
      rw [sum_eq_single ⟨x.val, mem_filter.mpr ⟨x.2, rfl⟩⟩]
      · simp only [↓reduceIte, w]
        have hpos : (0 : ℝ) < ((A.filter fun a => key a = key x.val).card : ℝ) :=
          Nat.cast_pos.mpr hk.card_pos
        field_simp [hpos.ne', hA_pos.ne']
      · intro a _ ha
        exact if_neg (fun heq => ha (Subtype.ext (by simpa using congrArg Subtype.val heq)))
      · intro hm; exact absurd (mem_univ _) hm
    · intro k _ hk_ne
      by_cases hk : (A.filter fun a => key a = k).Nonempty
      · simp only [μk, dif_pos hk, FinDist.prod, FinDist.map, sum_filter]
        have hz : ∑ a : {a // a ∈ A.filter fun a => key a = k},
            (if (⟨a.val, (mem_filter.mp a.2).1⟩ : {x // x ∈ A}) = x then (unifSub hk).prob a else 0) = 0 := by
          refine sum_eq_zero (fun a _ => if_neg (fun heq => ?_))
          have hval : a.val = x.val := congrArg Subtype.val heq
          have ha_key : key a.val = k := (mem_filter.mp a.2).2
          rw [hval] at ha_key; exact hk_ne ha_key.symm
        rw [hz, zero_mul, mul_zero]
      · simp only [not_nonempty_iff_eq_empty] at hk
        simp [w, hk]
    · intro hm; exact absurd (hkey x.val x.2) hm
  have hconv := distToUnif_convex_le K w
    (fun k _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ((unifSub hA).prod (unifSub hB)) μk hP
    (fun xy => ((xy.2, Z' xy.1.val xy.2.val), Z xy.1.val xy.2.val))
  refine hconv.trans (sum_le_sum (fun k _ => ?_))
  by_cases hk : (A.filter fun a => key a = k).Nonempty
  · rw [dif_pos hk]
    refine le_of_eq (congrArg (w k * ·) ?_)
    have hμeq : μk k = ((unifSub hk).prod (unifSub hB)).map
        (fun xy => ((⟨xy.1.val, (mem_filter.mp xy.1.2).1⟩ : {x // x ∈ A}), xy.2)) := by
      simp only [μk, dif_pos hk]
      apply finDist_ext; rintro ⟨x, y⟩
      simp only [FinDist.prod, FinDist.map, sum_filter, Fintype.sum_prod_type]
      rw [sum_mul]
      refine sum_congr rfl (fun a _ => ?_)
      rw [sum_eq_single y]
      · by_cases ha : (⟨a.val, (mem_filter.mp a.2).1⟩ : {x // x ∈ A}) = x <;> simp [ha]
      · intro y' _ hy'; exact if_neg (fun heq => hy' (congrArg Prod.snd heq))
      · intro hm; exact absurd (mem_univ y) hm
    unfold distToUnif
    rw [hμeq, finDist_map_comp, finDist_map_comp]
    rfl
  · rw [dif_neg hk]
    simp only [not_nonempty_iff_eq_empty] at hk
    simp [w, hk]

private lemma target_H1_of_distToUnif {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty)
    (d m c_e : ℕ) (acb : ℕ × ℕ × ℕ × ℕ → ℕ) (p₁ p₂ q₁ q₂ : ℕ → ℕ) (α α' : ℕ)
    (hZ_lt : ∀ x ∈ A, ∀ y ∈ B, acb (2 ^ d, p₁ x, q₁ y, α) < 2 ^ m)
    (hZ'_lt : ∀ x ∈ A, ∀ y ∈ B, acb (2 ^ d, p₂ x, q₂ y, α') < 2 ^ m)
    (hdist : distToUnif ((unifSub hA).prod (unifSub hB))
      (fun xy => ((xy.2, (⟨acb (2 ^ d, p₂ xy.1.val, q₂ xy.2.val, α'), hZ'_lt _ xy.1.2 _ xy.2.2⟩ : Fin (2 ^ m))),
                  (⟨acb (2 ^ d, p₁ xy.1.val, q₁ xy.2.val, α), hZ_lt _ xy.1.2 _ xy.2.2⟩ : Fin (2 ^ m)))) ≤
      (2 : ℝ) ^ (-((d / c_e : ℕ) : ℝ))) :
    2 ^ (d / c_e) * ∑ y ∈ B, ∑ w' ∈ range (2 ^ m), ∑ w ∈ range (2 ^ m),
      Int.natAbs
        (((2 ^ m : ℤ) * ((A.filter fun x =>
            acb (2 ^ d, p₁ x, q₁ y, α) = w ∧
            acb (2 ^ d, p₂ x, q₂ y, α') = w').card : ℤ)) -
         ((A.filter fun x => acb (2 ^ d, p₂ x, q₂ y, α') = w').card : ℤ))
      ≤ 2 * A.card * B.card * 2 ^ m := by
  classical
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ (d / c_e) := by positivity
  let Z' : ℕ → ℕ → Fin (2 ^ m) := fun x y => ⟨acb (2 ^ d, p₂ x, q₂ y, α') % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
  let Z : ℕ → ℕ → Fin (2 ^ m) := fun x y => ⟨acb (2 ^ d, p₁ x, q₁ y, α) % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
  have hfeq : (fun xy : {x // x ∈ A} × {y // y ∈ B} =>
      ((xy.2, (⟨acb (2 ^ d, p₂ xy.1.val, q₂ xy.2.val, α'), hZ'_lt _ xy.1.2 _ xy.2.2⟩ : Fin (2 ^ m))),
       (⟨acb (2 ^ d, p₁ xy.1.val, q₁ xy.2.val, α), hZ_lt _ xy.1.2 _ xy.2.2⟩ : Fin (2 ^ m)))) =
      (fun xy => ((xy.2, Z' xy.1.val xy.2.val), Z xy.1.val xy.2.val)) := funext fun ⟨x, y⟩ => by
    refine Prod.ext (Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt (hZ'_lt _ x.2 _ y.2)).symm))
      (Fin.ext (Nat.mod_eq_of_lt (hZ_lt _ x.2 _ y.2)).symm)
  rw [hfeq, distToUnif_unifProd_eq hA hB Z' Z] at hdist
  have hsum_eq :
      2 * (A.card : ℝ) * (B.card : ℝ) * (2 : ℝ) ^ m *
      ((1 / (B.card : ℝ)) * ∑ y ∈ B, (1 / 2 : ℝ) * ∑ w' : Fin (2 ^ m), ∑ w : Fin (2 ^ m),
        |(((A.filter fun x => Z' x y = w' ∧ Z x y = w).card : ℝ) / (A.card : ℝ)) -
         (((A.filter fun x => Z' x y = w').card : ℝ) / (A.card : ℝ)) * (1 / (Fintype.card (Fin (2 ^ m)) : ℝ))|) =
      ∑ y ∈ B, ∑ w' ∈ range (2 ^ m), ∑ w ∈ range (2 ^ m),
        ((Int.natAbs (((2 ^ m : ℤ) * ((A.filter fun x =>
            acb (2 ^ d, p₁ x, q₁ y, α) = w ∧
            acb (2 ^ d, p₂ x, q₂ y, α') = w').card : ℤ)) -
         ((A.filter fun x => acb (2 ^ d, p₂ x, q₂ y, α') = w').card : ℤ)) : ℕ) : ℝ) := by
    have hcoeff : 2 * (A.card : ℝ) * (B.card : ℝ) * (2 : ℝ) ^ m * (1 / (B.card : ℝ)) =
        2 * ((A.card : ℝ) * (2 : ℝ) ^ m) := by field_simp [hB_pos.ne']
    rw [← mul_assoc, hcoeff, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [← mul_assoc, show 2 * ((A.card : ℝ) * (2 : ℝ) ^ m) * (1 / 2 : ℝ) = (A.card : ℝ) * (2 : ℝ) ^ m by ring,
      mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun w' _ => ?_
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun w _ => ?_
    have hfil1 : (A.filter fun x => Z' x y = w' ∧ Z x y = w) =
        (A.filter fun x => acb (2 ^ d, p₁ x, q₁ y, α) = w.val ∧ acb (2 ^ d, p₂ x, q₂ y, α') = w'.val) := by
      ext x; simp only [mem_filter, Z', Z, Fin.ext_iff]
      constructor
      · rintro ⟨hx, h1, h2⟩; rw [Nat.mod_eq_of_lt (hZ'_lt x hx y hy)] at h1
        rw [Nat.mod_eq_of_lt (hZ_lt x hx y hy)] at h2; exact ⟨hx, h2, h1⟩
      · rintro ⟨hx, h1, h2⟩; exact ⟨hx, by rw [Nat.mod_eq_of_lt (hZ'_lt x hx y hy)]; exact h2,
          by rw [Nat.mod_eq_of_lt (hZ_lt x hx y hy)]; exact h1⟩
    have hfil2 : (A.filter fun x => Z' x y = w') = (A.filter fun x => acb (2 ^ d, p₂ x, q₂ y, α') = w'.val) := by
      ext x; simp only [mem_filter, Z', Fin.ext_iff]
      constructor
      · rintro ⟨hx, h1⟩; rw [Nat.mod_eq_of_lt (hZ'_lt x hx y hy)] at h1; exact ⟨hx, h1⟩
      · rintro ⟨hx, h1⟩; exact ⟨hx, by rw [Nat.mod_eq_of_lt (hZ'_lt x hx y hy)]; exact h1⟩
    rw [hfil1, hfil2, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have hpos_all : (0 : ℝ) < (A.card : ℝ) * (2 : ℝ) ^ m := by positivity
    have hmul_abs : ∀ z : ℝ, (A.card : ℝ) * (2 : ℝ) ^ m * |z| = |((A.card : ℝ) * (2 : ℝ) ^ m) * z| :=
      fun z => by rw [abs_mul, abs_of_pos hpos_all]
    rw [hmul_abs]
    have hcast : ∀ z : ℤ, ((Int.natAbs z : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hcast]
    refine congrArg abs ?_; push_cast; field_simp [hA_pos.ne', h2m_pos.ne']; try ring
  have hreal : ((2 ^ (d / c_e) * ∑ y ∈ B, ∑ w' ∈ range (2 ^ m), ∑ w ∈ range (2 ^ m),
      Int.natAbs
        (((2 ^ m : ℤ) * ((A.filter fun x =>
            acb (2 ^ d, p₁ x, q₁ y, α) = w ∧
            acb (2 ^ d, p₂ x, q₂ y, α') = w').card : ℤ)) -
         ((A.filter fun x => acb (2 ^ d, p₂ x, q₂ y, α') = w').card : ℤ)) : ℕ) : ℝ) ≤
      ((2 * A.card * B.card * 2 ^ m : ℕ) : ℝ) := by
    push_cast; rw [← hsum_eq]
    have h1 := mul_le_mul_of_nonneg_left hdist (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d / c_e) * (2 * (A.card : ℝ) * (B.card : ℝ) * (2 : ℝ) ^ m))
    have hcancel : (2 : ℝ) ^ (d / c_e) * (2 * (A.card : ℝ) * (B.card : ℝ) * (2 : ℝ) ^ m) *
        (2 : ℝ) ^ (-((d / c_e : ℕ) : ℝ)) = 2 * (A.card : ℝ) * (B.card : ℝ) * (2 : ℝ) ^ m := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]; field_simp [h2e_pos.ne']
    linarith
  exact_mod_cast hreal

private lemma fixed_G_bound
    {A B' G : Finset ℕ} (hA : A.Nonempty) (hB' : B'.Nonempty) (hG : G.Nonempty)
    (D c_w c_out c_e3 a_cb d L_ip m_s : ℕ)
    (hD : 1 ≤ D) (hN_lt : D < 2 ^ a_cb)
    (hm_cb_ge : d / (c_out + 100) ≤ d / c_out)
    (hd : 10000 ≤ d) (hm_s : 1000 ≤ m_s) (hm_s_le : 3 * m_s ≤ d)
    (hm_w_le : 5 * (d / c_w) ≤ bfWidth (Nat.log 3 (m_s / 6)))
    (hm_w_small : d / c_w + d / 100 ≤ 2 * d / 100)
    (hd_small : d + 1 ≤ 2 ^ (bfWidth (Nat.log 3 (m_s / 6)) / 10))
    (condLen : ℕ → ℕ) (cond : ℕ × ℕ × ℕ × ℕ → ℕ)
    (cb : ℕ × ℕ × ℕ × ℕ → ℕ)
    (hsz_Lip : (2 ^ d).size - 1 = d)
    (hk_ip_eq : bfWidth (Nat.log 3 (d / 120)) = L_ip)
    (hm_s_eq : min ((condLen (2 ^ L_ip)).size - 1) L_ip = m_s)
    (hcb_lt : ∀ x < 2 ^ d, ∀ w < 2 ^ (d / c_w), ∀ adv < 2 ^ a_cb, cb (2 ^ d, x, w, adv) < 2 ^ (d / c_out))
    (hcb_sec : IsCglCB D a_cb d (d / c_w) c_out c_e3 cb)
    (p₁ p₂ q₁ q₂ : ℕ → ℕ) (α α' : ℕ)
    (hp : ∀ x ∈ A, p₁ x < 2 ^ d ∧ p₂ x < 2 ^ d)
    (hq : ∀ y ∈ B', q₁ y < 2 ^ d ∧ q₂ y < 2 ^ d)
    (hB'_ent : ∀ v, 2 ^ (15 * d / 100) * (B'.filter fun y => q₁ y = v).card ≤ B'.card)
    (f : ℕ → ℕ) (idx_star : Fin D) (s'_star : ℕ)
    (hG_s' : ∀ u ∈ G, cond (2 ^ L_ip, f u, α', idx_star.val) = s'_star)
    (hS_lt : ∀ u ∈ G, cond (2 ^ L_ip, u, α, idx_star.val) < 2 ^ m_s)
    (hS_ent : ∀ s, 2 ^ (98 * m_s / 100) *
      (G.filter fun u => cond (2 ^ L_ip, u, α, idx_star.val) = s).card ≤ G.card)
    (A_of : ℕ → Finset ℕ) (G_good : Finset ℕ) (hGg_sub : G_good ⊆ G)
    (KX : ℕ → FinDist {x // x ∈ A})
    (hA_of_sub : ∀ u ∈ G_good, A_of u ⊆ A)
    (hA_of_ne : ∀ u ∈ G_good, (A_of u).Nonempty)
    (hA_of_ent : ∀ u ∈ G_good, ∀ a₀, 2 ^ (85 * d / 100) * ((A_of u).filter fun x => p₁ x = a₀).card ≤ (A_of u).card)
    (hKX_eq : ∀ u (hu : u ∈ G_good),
      KX u = (unifSub (hA_of_ne u hu)).map (fun x => (⟨x.val, hA_of_sub u hu x.2⟩ : {x // x ∈ A}))) :
    let m_f := d / (c_out + 100)
    distToUnif ((bindDist (unifSub hG) (fun u => KX u.val)).prod (unifSub hB'))
      (fun uxy =>
        ((uxy.2,
          (⟨acbOfV D c_w c_out condLen cond cb (2 ^ d) (p₂ uxy.1.2.val) (q₂ uxy.2.val) α' (f uxy.1.1.val),
            acbOfV_lt D c_w c_out condLen cond cb d _ _ _ _⟩ : Fin (2 ^ m_f))),
         (⟨acbOfV D c_w c_out condLen cond cb (2 ^ d) (p₁ uxy.1.2.val) (q₁ uxy.2.val) α uxy.1.1.val,
            acbOfV_lt D c_w c_out condLen cond cb d _ _ _ _⟩ : Fin (2 ^ m_f)))) ≤
    ((G \ G_good).card : ℝ) / (G.card : ℝ) +
    (2 : ℝ) ^ (-((d / 100 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) +
    2 * (2 : ℝ) ^ (-((bfWidth (Nat.log 3 (m_s / 6)) / 10 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) := by
  classical
  intro m_f
  set k_w := Nat.log 3 (m_s / 6)
  set L_w := bfWidth k_w
  set d_w := d / L_w
  set m_w := d / c_w
  set idx := idx_star.val
  have hidx_lt : idx < D := idx_star.isLt
  let twoLw := 2 ^ L_w
  let w'_star : ℕ → ℕ := fun y =>
    gf2TruncExt k_w d_w m_w (s'_star % twoLw) ((s'_star / twoLw) % twoLw) ((s'_star / (twoLw * twoLw)) % twoLw) (q₂ y)
  have hw'_star_lt : ∀ y ∈ B', w'_star y < 2 ^ m_w := fun _ _ => gf2TruncExt_lt _ _ _ _ _ _ _
  let wB' : ℕ → ℝ := fun w₀' => ((B'.filter fun y => w'_star y = w₀').card : ℝ) / (B'.card : ℝ)
  let μB' : ℕ → FinDist (({u // u ∈ G} × {x // x ∈ A}) × {y // y ∈ B'}) := fun w₀' =>
    if hw : (B'.filter fun y => w'_star y = w₀').Nonempty then
      (bindDist (unifSub hG) (fun u => KX u.val)).prod
        ((unifSub hw).map (fun y => (⟨y.val, (mem_filter.mp y.2).1⟩ : {y // y ∈ B'})))
    else (bindDist (unifSub hG) (fun u => KX u.val)).prod (unifSub hB')
  have hB'_decomp : ∀ p,
      ((bindDist (unifSub hG) (fun u => KX u.val)).prod (unifSub hB')).prob p =
      ∑ w₀' ∈ range (2 ^ m_w), wB' w₀' * (μB' w₀').prob p := by
    rintro ⟨ux, y⟩
    have hB'_pos : (0 : ℝ) < (B'.card : ℝ) := Nat.cast_pos.mpr hB'.card_pos
    rw [sum_eq_single (w'_star y.val)]
    · have hw : (B'.filter fun b => w'_star b = w'_star y.val).Nonempty :=
        ⟨y.val, mem_filter.mpr ⟨y.2, rfl⟩⟩
      simp only [μB', dif_pos hw, FinDist.prod, FinDist.map, unifSub_prob, sum_filter]
      rw [sum_eq_single ⟨y.val, mem_filter.mpr ⟨y.2, rfl⟩⟩]
      · simp only [↓reduceIte, wB']
        have hpos : (0 : ℝ) < ((B'.filter fun b => w'_star b = w'_star y.val).card : ℝ) :=
          Nat.cast_pos.mpr hw.card_pos
        field_simp [hpos.ne', hB'_pos.ne']
      · intro b _ hb; exact if_neg (fun heq => hb (Subtype.ext (by simpa using congrArg Subtype.val heq)))
      · intro hm; exact absurd (mem_univ _) hm
    · intro w₀' _ hne
      by_cases hw : (B'.filter fun b => w'_star b = w₀').Nonempty
      · simp only [μB', dif_pos hw, FinDist.prod, FinDist.map, sum_filter]
        have hz : ∑ b : {b // b ∈ B'.filter fun b => w'_star b = w₀'},
            (if (⟨b.val, (mem_filter.mp b.2).1⟩ : {y // y ∈ B'}) = y then (unifSub hw).prob b else 0) = 0 := by
          refine sum_eq_zero (fun b _ => if_neg (fun heq => ?_))
          have hval : b.val = y.val := congrArg Subtype.val heq
          have hb_w : w'_star b.val = w₀' := (mem_filter.mp b.2).2
          rw [hval] at hb_w; exact hne hb_w.symm
        rw [hz, mul_zero, mul_zero]
      · simp only [not_nonempty_iff_eq_empty] at hw; simp [wB', hw]
    · intro hm; exact absurd (mem_range.mpr (hw'_star_lt y.val y.2)) hm
  let G_map : (({u // u ∈ G} × {x // x ∈ A}) × {y // y ∈ B'}) →
      ({y // y ∈ B'} × Fin (2 ^ m_f)) × Fin (2 ^ m_f) := fun uxy =>
    ((uxy.2,
      (⟨acbOfV D c_w c_out condLen cond cb (2 ^ d) (p₂ uxy.1.2.val) (q₂ uxy.2.val) α' (f uxy.1.1.val),
        acbOfV_lt D c_w c_out condLen cond cb d _ _ _ _⟩ : Fin (2 ^ m_f))),
     (⟨acbOfV D c_w c_out condLen cond cb (2 ^ d) (p₁ uxy.1.2.val) (q₁ uxy.2.val) α uxy.1.1.val,
        acbOfV_lt D c_w c_out condLen cond cb d _ _ _ _⟩ : Fin (2 ^ m_f)))
  have hconv_w : distToUnif ((bindDist (unifSub hG) (fun u => KX u.val)).prod (unifSub hB')) G_map ≤
      ∑ w₀' ∈ range (2 ^ m_w), wB' w₀' * distToUnif (μB' w₀') G_map :=
    distToUnif_convex_le _ wB' (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ μB' hB'_decomp G_map
  have hgood_w : ∀ w₀' ∈ range (2 ^ m_w),
      B'.card ≤ 2 ^ (2 * d / 100) * (B'.filter fun y => w'_star y = w₀').card →
      distToUnif (μB' w₀') G_map ≤
        ((G \ G_good).card : ℝ) / (G.card : ℝ) +
        (2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) +
        2 * (2 : ℝ) ^ (-((L_w / 10 : ℕ) : ℝ)) +
        (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) := by
    intro w₀' _ hcard_ge
    set B'' := B'.filter fun y => w'_star y = w₀'
    have hB''_ne : B''.Nonempty := by
      rw [nonempty_iff_ne_empty]; intro he
      rw [he, card_empty, mul_zero] at hcard_ge
      have := hB'.card_pos; omega
    have hB''_ent := filter_minEntropy_drop (filter_subset _ _) hB'_ent hcard_ge (by omega : 13 * d / 100 + 2 * d / 100 ≤ 15 * d / 100)
    let S_fn : ℕ → ℕ := fun u => cond (2 ^ L_ip, u, α, idx_star.val)
    have hraz := raz_step_bound hG hB''_ne S_fn q₁ d m_s m_w hm_s hm_s_le hS_lt hS_ent
      (fun y hy => (hq y (mem_filter.mp hy).1).1) hB''_ent hm_w_le hd_small
    let W_of_u : ℕ → {y // y ∈ B''} → Fin (2 ^ m_w) := fun u y =>
      let s := S_fn u
      ⟨gf2TruncExt k_w d_w m_w (s % twoLw) ((s / twoLw) % twoLw) ((s / (twoLw * twoLw)) % twoLw) (q₁ y.val),
        gf2TruncExt_lt _ _ _ _ _ _ _⟩
    have hraz_avg : (1 / (G.card : ℝ)) * ∑ u : {u // u ∈ G},
        FinDist.tvd ((unifSub hB''_ne).map (W_of_u u.val)) FinDist.univUniform ≤
        (2 : ℝ) ^ (-((L_w / 10 : ℕ) : ℝ)) := by
      refine le_trans (le_of_eq ?_) hraz
      unfold FinDist.tvd
      rw [Fintype.sum_prod_type, mul_sum, mul_sum]
      have hG_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG.card_pos
      refine sum_congr rfl (fun u _ => ?_)
      have hpt : ∀ w : Fin (2 ^ m_w),
          |(((unifSub hG).prod (unifSub hB''_ne)).map (fun uy => (uy.1, W_of_u uy.1.val uy.2))).prob (u, w) -
            ((unifSub hG).prod FinDist.univUniform).prob (u, w)| =
          (1 / (G.card : ℝ)) * |((unifSub hB''_ne).map (W_of_u u.val)).prob w -
            (FinDist.univUniform (α := Fin (2 ^ m_w))).prob w| := by
        intro w
        have hp1 : (((unifSub hG).prod (unifSub hB''_ne)).map (fun uy => (uy.1, W_of_u uy.1.val uy.2))).prob (u, w) =
            (1 / (G.card : ℝ)) * ((unifSub hB''_ne).map (W_of_u u.val)).prob w := by
          simp only [FinDist.map, FinDist.prod, unifSub_prob, sum_filter, Fintype.sum_prod_type]
          rw [sum_eq_single u]
          · rw [mul_sum]
            refine sum_congr rfl (fun y _ => ?_)
            by_cases hw : W_of_u u.val y = w <;> simp [hw]
          · intro u' _ hu'; exact sum_eq_zero (fun y _ => if_neg (fun h => hu' (congrArg Prod.fst h)))
          · intro hm; exact absurd (mem_univ u) hm
        have hp2 : ((unifSub hG).prod (FinDist.univUniform (α := Fin (2 ^ m_w)))).prob (u, w) =
            (1 / (G.card : ℝ)) * (FinDist.univUniform (α := Fin (2 ^ m_w))).prob w := by
          simp [FinDist.prod, unifSub_prob]
        rw [hp1, hp2, ← mul_sub, abs_mul, abs_of_pos (div_pos one_pos hG_pos)]
      have hsame : ∑ w : Fin (2 ^ m_w),
          |(((unifSub hG).prod (unifSub hB''_ne)).map (fun uy =>
            ((uy.1, ⟨gf2TruncExt k_w d_w m_w (S_fn uy.1.val % twoLw) ((S_fn uy.1.val / twoLw) % twoLw)
              ((S_fn uy.1.val / (twoLw * twoLw)) % twoLw) (q₁ uy.2.val),
              gf2TruncExt_lt _ _ _ _ _ _ _⟩) : {u // u ∈ G} × Fin (2 ^ m_w)))).prob (u, w) -
            ((unifSub hG).prod FinDist.univUniform).prob (u, w)| =
          (1 / (G.card : ℝ)) * ∑ w : Fin (2 ^ m_w),
            |((unifSub hB''_ne).map (W_of_u u.val)).prob w -
              (FinDist.univUniform (α := Fin (2 ^ m_w))).prob w| := by
        rw [mul_sum]; exact sum_congr rfl (fun w _ => hpt w)
      rw [hsame]; ring
    let wU : {u // u ∈ G} → ℝ := fun _ => 1 / (G.card : ℝ)
    let μU : {u // u ∈ G} → FinDist (({u // u ∈ G} × {x // x ∈ A}) × {y // y ∈ B'}) := fun u =>
      ((diracDist u).prod (KX u.val)).prod
        ((unifSub hB''_ne).map (fun y => (⟨y.val, (mem_filter.mp y.2).1⟩ : {y // y ∈ B'})))
    have hμB'_decomp : ∀ p, (μB' w₀').prob p = ∑ u : {u // u ∈ G}, wU u * (μU u).prob p := by
      rintro ⟨⟨u₀, x⟩, y⟩
      have hB''_ne' : (B'.filter fun y => w'_star y = w₀').Nonempty := hB''_ne
      simp only [μB', dif_pos hB''_ne']
      rw [sum_eq_single u₀]
      · simp only [wU, μU, FinDist.prod, bindDist, diracDist, unifSub_prob, ↓reduceIte, one_mul]; ring
      · intro u _ hu; simp [μU, FinDist.prod, diracDist, hu.symm]
      · intro hm; exact absurd (mem_univ u₀) hm
    have hconv_u := distToUnif_convex_le Finset.univ wU
      (fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
      (μB' w₀') μU hμB'_decomp G_map
    have hu_bound : ∀ u : {u // u ∈ G},
        distToUnif (μU u) G_map ≤
        if u.val ∈ G_good then
          (2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) +
          2 * FinDist.tvd ((unifSub hB''_ne).map (W_of_u u.val)) FinDist.univUniform +
          (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ))
        else 1 := by
      intro u
      split_ifs with hug
      ·
        let A_u := A_of u.val
        have hAu_ne : A_u.Nonempty := hA_of_ne u.val hug
        have hAu_sub : A_u ⊆ A := hA_of_sub u.val hug
        have hAu_ent := hA_of_ent u.val hug
        let w_row : ℕ → ℕ → ℕ := fun k y =>
          let s := cond (2 ^ L_ip, u.val, α, k)
          gf2TruncExt k_w d_w m_w (s % twoLw) ((s / twoLw) % twoLw) ((s / (twoLw * twoLw)) % twoLw) (q₁ y)
        let w'_row : ℕ → ℕ → ℕ := fun k y =>
          let s := cond (2 ^ L_ip, f u.val, α', k)
          gf2TruncExt k_w d_w m_w (s % twoLw) ((s / twoLw) % twoLw) ((s / (twoLw * twoLw)) % twoLw) (q₂ y)
        have hw'_idx_eq : ∀ y ∈ B'', w'_row idx y = w₀' := by
          intro y hy
          have h1 : w'_star y = w₀' := (mem_filter.mp hy).2
          dsimp only [w'_row, w'_star] at h1 ⊢
          rw [hG_s' u.val u.2]
          exact h1
        have hw_idx_eq : ∀ y : {y // y ∈ B''}, w_row idx y.val = (W_of_u u.val y).val := by
          intro y; rfl
        let Z_u : ℕ → ℕ → Fin (2 ^ m_f) := fun x y =>
          ⟨xorFold m_f (fun k => cb (2 ^ d, p₁ x, w_row k y, k) % 2 ^ m_f) D, xorFold_lt _ _ _⟩
        let Z'_u : ℕ → ℕ → Fin (2 ^ m_f) := fun x y =>
          ⟨xorFold m_f (fun k => cb (2 ^ d, p₂ x, w'_row k y, k) % 2 ^ m_f) D, xorFold_lt _ _ _⟩
        have hμU_eq : distToUnif (μU u) G_map =
            distToUnif ((unifSub hAu_ne).prod (unifSub hB''_ne))
              (fun xy => ((xy.2, Z'_u xy.1.val xy.2.val), Z_u xy.1.val xy.2.val)) := by
          let emb : {x // x ∈ A_u} × {y // y ∈ B''} → (({u // u ∈ G} × {x // x ∈ A}) × {y // y ∈ B'}) :=
            fun xy => ((u, ⟨xy.1.val, hAu_sub xy.1.2⟩), ⟨xy.2.val, (mem_filter.mp xy.2.2).1⟩)
          have hμ_map : μU u = ((unifSub hAu_ne).prod (unifSub hB''_ne)).map emb := by
            dsimp only [μU]; rw [hKX_eq u.val hug]
            apply finDist_ext; rintro ⟨⟨u', x⟩, y⟩
            simp only [FinDist.prod, FinDist.map, diracDist, sum_filter, Fintype.sum_prod_type]
            by_cases hu' : u' = u
            · subst hu'; simp only [↓reduceIte, one_mul]
              rw [sum_mul]
              refine sum_congr rfl (fun a _ => ?_)
              rw [mul_sum]
              refine sum_congr rfl (fun b _ => ?_)
              by_cases ha : (⟨a.val, hAu_sub a.2⟩ : {x // x ∈ A}) = x
              · by_cases hb : (⟨b.val, (mem_filter.mp b.2).1⟩ : {y // y ∈ B'}) = y
                · simp [emb, ha, hb]
                · simp [emb, ha, hb]
              · simp [emb, ha]
            · simp only [hu', ↓reduceIte, zero_mul]
              symm; refine sum_eq_zero (fun a _ => sum_eq_zero (fun b _ =>
                if_neg (fun heq => hu' (congrArg (fun p : ({u // u ∈ G} × {x // x ∈ A}) × {y // y ∈ B'} => p.1.1) heq).symm)))
          have hG_emb : ∀ xy : {x // x ∈ A_u} × {y // y ∈ B''},
              G_map (emb xy) =
              (((⟨xy.2.val, (mem_filter.mp xy.2.2).1⟩ : {y // y ∈ B'}), Z'_u xy.1.val xy.2.val),
               Z_u xy.1.val xy.2.val) := by
            rintro ⟨x, y⟩
            dsimp only [G_map, emb]
            refine Prod.ext (Prod.ext rfl ?_) ?_
            · apply Fin.ext; dsimp only [Z'_u, acbOfV]
              rw [hsz_Lip]
              refine congrArg (fun t => xorFold m_f t D) (funext fun k => ?_)
              dsimp only [acbRowOfV, w'_row, k_w, L_w, d_w, m_w, m_f, twoLw]
              simp only [hsz_Lip, hk_ip_eq, hm_s_eq]
            · apply Fin.ext; dsimp only [Z_u, acbOfV]
              rw [hsz_Lip]
              refine congrArg (fun t => xorFold m_f t D) (funext fun k => ?_)
              dsimp only [acbRowOfV, w_row, k_w, L_w, d_w, m_w, m_f, twoLw]
              simp only [hsz_Lip, hk_ip_eq, hm_s_eq]
          let liftY : ({y // y ∈ B''} × Fin (2 ^ m_f)) × Fin (2 ^ m_f) →
              ({y // y ∈ B'} × Fin (2 ^ m_f)) × Fin (2 ^ m_f) :=
            fun p => ((⟨p.1.1.val, (mem_filter.mp p.1.1.2).1⟩, p.1.2), p.2)
          have hlift_inj : Function.Injective liftY := by
            rintro ⟨⟨⟨y₁, hy₁⟩, w₁'⟩, w₁⟩ ⟨⟨⟨y₂, hy₂⟩, w₂'⟩, w₂⟩ h
            dsimp only [liftY] at h
            cases h; rfl
          have htvd_inj : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
              (μ ν : FinDist α) (φ : α → β), Function.Injective φ →
              FinDist.tvd (μ.map φ) (ν.map φ) = FinDist.tvd μ ν := by
            intro α β _ _ _ μ ν φ hinj
            unfold FinDist.tvd; congr 1
            have hprob : ∀ (ρ : FinDist α) (b : β), (ρ.map φ).prob b =
                ∑ a : α, if φ a = b then ρ.prob a else 0 := fun ρ b => by
              simp [FinDist.map, sum_filter]
            have hpt : ∀ b : β, |(μ.map φ).prob b - (ν.map φ).prob b| =
                ∑ a : α, if φ a = b then |μ.prob a - ν.prob a| else 0 := by
              intro b; rw [hprob, hprob]
              by_cases hex : ∃ a : α, φ a = b
              · obtain ⟨a₀, ha₀⟩ := hex
                rw [sum_eq_single a₀, sum_eq_single a₀, sum_eq_single a₀]
                · simp [ha₀]
                · intro a _ ha; exact if_neg (fun h => ha (hinj (h.trans ha₀.symm)))
                · intro hm; exact absurd (mem_univ a₀) hm
                · intro a _ ha; exact if_neg (fun h => ha (hinj (h.trans ha₀.symm)))
                · intro hm; exact absurd (mem_univ a₀) hm
                · intro a _ ha; exact if_neg (fun h => ha (hinj (h.trans ha₀.symm)))
                · intro hm; exact absurd (mem_univ a₀) hm
              · push_neg at hex
                have h0 : ∀ (g : α → ℝ), (∑ a : α, if φ a = b then g a else 0) = 0 := fun g =>
                  sum_eq_zero (fun a _ => if_neg (hex a))
                rw [h0, h0, h0, sub_self, abs_zero]
            simp_rw [hpt]; rw [sum_comm]
            refine sum_congr rfl (fun a _ => ?_)
            rw [sum_eq_single (φ a)]
            · simp
            · intro b _ hb; simp [hb.symm]
            · intro hm; exact absurd (mem_univ (φ a)) hm
          unfold distToUnif
          rw [hμ_map, finDist_map_comp, finDist_map_comp]
          have heq1 : ((unifSub hAu_ne).prod (unifSub hB''_ne)).map (G_map ∘ emb) =
              (((unifSub hAu_ne).prod (unifSub hB''_ne)).map
                (fun xy => ((xy.2, Z'_u xy.1.val xy.2.val), Z_u xy.1.val xy.2.val))).map liftY := by
            rw [finDist_map_comp]; congr 1; funext xy; exact hG_emb xy
          have heq2 : (((unifSub hAu_ne).prod (unifSub hB''_ne)).map ((Prod.fst ∘ G_map) ∘ emb)).prod
                (FinDist.univUniform (α := Fin (2 ^ m_f))) =
              ((((unifSub hAu_ne).prod (unifSub hB''_ne)).map
                (Prod.fst ∘ fun xy => ((xy.2, Z'_u xy.1.val xy.2.val), Z_u xy.1.val xy.2.val))).prod
                (FinDist.univUniform (α := Fin (2 ^ m_f)))).map liftY := by
            let liftF : {y // y ∈ B''} × Fin (2 ^ m_f) → {y // y ∈ B'} × Fin (2 ^ m_f) :=
              fun p => (⟨p.1.val, (mem_filter.mp p.1.2).1⟩, p.2)
            have hcompF : ((Prod.fst ∘ G_map) ∘ emb) = liftF ∘ (Prod.fst ∘ fun xy : {x // x ∈ A_u} × {y // y ∈ B''} =>
                ((xy.2, Z'_u xy.1.val xy.2.val), Z_u xy.1.val xy.2.val)) :=
              funext fun xy => congrArg Prod.fst (hG_emb xy)
            rw [hcompF, ← finDist_map_comp]
            set ν := ((unifSub hAu_ne).prod (unifSub hB''_ne)).map
              (Prod.fst ∘ fun xy : {x // x ∈ A_u} × {y // y ∈ B''} => ((xy.2, Z'_u xy.1.val xy.2.val), Z_u xy.1.val xy.2.val))
            apply finDist_ext; rintro ⟨⟨y', w'⟩, w⟩
            simp only [FinDist.prod, FinDist.map, sum_filter]
            conv_rhs => rw [Fintype.sum_prod_type]
            rw [sum_mul]
            refine sum_congr rfl fun a _ => ?_
            rw [sum_eq_single w]
            · by_cases ha : liftF a = (y', w')
              · have : liftY (a, w) = ((y', w'), w) := Prod.ext ha rfl
                simp [ha, this]
              · have : liftY (a, w) ≠ ((y', w'), w) := fun h => ha (congrArg Prod.fst h)
                simp [ha, this]
            · intro c _ hc; exact if_neg fun h => hc (congrArg Prod.snd h)
            · intro hm; exact absurd (mem_univ w) hm
          rw [heq1, heq2]
          exact htvd_inj _ _ liftY hlift_inj
        rw [hμU_eq]
        let z'_star : ℕ → ℕ := fun x => cb (2 ^ d, p₂ x, w₀', idx) % 2 ^ m_f
        have hpart_A := distToUnif_partition_left hAu_ne hB''_ne z'_star (range (2 ^ m_f))
          (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))) Z'_u Z_u
        refine hpart_A.trans ?_
        let isBadZ (z₀' : ℕ) : Prop := 2 ^ (3 * d / 100) * (A_u.filter fun x => z'_star x = z₀').card < A_u.card
        have hsplit_z :
            ∑ z₀' ∈ range (2 ^ m_f),
              (if hz : (A_u.filter fun x => z'_star x = z₀').Nonempty then
                (((A_u.filter fun x => z'_star x = z₀').card : ℝ) / (A_u.card : ℝ)) *
                  distToUnif ((unifSub hz).prod (unifSub hB''_ne))
                    (fun xy => ((xy.2, Z'_u xy.1.val xy.2.val), Z_u xy.1.val xy.2.val))
              else 0) ≤
            (∑ z₀' ∈ (range (2 ^ m_f)).filter isBadZ,
              ((A_u.filter fun x => z'_star x = z₀').card : ℝ) / (A_u.card : ℝ)) +
            (∑ z₀' ∈ (range (2 ^ m_f)).filter (fun z₀' => ¬ isBadZ z₀'),
              (((A_u.filter fun x => z'_star x = z₀').card : ℝ) / (A_u.card : ℝ)) *
                (2 * FinDist.tvd ((unifSub hB''_ne).map (W_of_u u.val)) FinDist.univUniform +
                  (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)))) := by
          rw [← sum_filter_add_sum_filter_not (range (2 ^ m_f)) isBadZ]
          refine add_le_add ?_ ?_
          · refine sum_le_sum (fun z₀' _ => ?_)
            split_ifs with hz
            · have hle1 := distToUnif_le_one ((unifSub hz).prod (unifSub hB''_ne))
                (fun xy => ((xy.2, Z'_u xy.1.val xy.2.val), Z_u xy.1.val xy.2.val))
              have hnn : 0 ≤ ((A_u.filter fun x => z'_star x = z₀').card : ℝ) / (A_u.card : ℝ) :=
                div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              nlinarith
            · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          · refine sum_le_sum (fun z₀' hz₀' => ?_)
            have hgood_z : A_u.card ≤ 2 ^ (3 * d / 100) * (A_u.filter fun x => z'_star x = z₀').card :=
              not_lt.mp (mem_filter.mp hz₀').2
            split_ifs with hz
            · refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              set A'' := A_u.filter fun x => z'_star x = z₀'
              have hA''_ent := filter_minEntropy_drop (filter_subset _ _) hAu_ent hgood_z (by omega : 82 * d / 100 + 3 * d / 100 ≤ 85 * d / 100)
              have hcgl := cgl_xor_step_bound hz hB''_ne D a_cb d c_out c_e3 m_w
                hD hN_lt hm_cb_ge p₁ p₂
                (fun x hx => hp x (hAu_sub (mem_filter.mp hx).1)) hA''_ent cb hcb_lt hcb_sec
                w_row w'_row
                (fun _ _ _ _ => gf2TruncExt_lt _ _ _ _ _ _ _)
                (fun _ _ _ _ => gf2TruncExt_lt _ _ _ _ _ _ _)
                idx z₀' hidx_lt
                (fun x hx y hy => by
                  rw [hw'_idx_eq y hy]
                  exact (mem_filter.mp hx).2)
              have hW_eq : (fun y : {y // y ∈ B''} => (⟨w_row idx y.val, gf2TruncExt_lt _ _ _ _ _ _ _⟩ : Fin (2 ^ m_w))) =
                  W_of_u u.val := funext (fun y => Fin.ext (hw_idx_eq y))
              rw [hW_eq] at hcgl
              exact hcgl
            · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (add_nonneg (mul_nonneg (by norm_num) (FinDist.tvd_nonneg _ _)) (Real.rpow_nonneg (by norm_num) _))
        refine hsplit_z.trans ?_
        have hbad_z : ∑ z₀' ∈ (range (2 ^ m_f)).filter isBadZ,
            ((A_u.filter fun x => z'_star x = z₀').card : ℝ) / (A_u.card : ℝ) ≤
            (2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) :=
          slice_bad_frac_le hAu_ne z'_star m_f (2 * d / 100) (3 * d / 100) (fun _ _ => Nat.mod_lt _ (by positivity))
            (by have : d / (c_out + 100) ≤ d / 100 := Nat.div_le_div_left (by omega) (by omega); dsimp only [m_f]; omega)
        have hgood_sum_le := filter_frac_sum_le_one hAu_ne z'_star ((range (2 ^ m_f)).filter (fun z₀' => ¬ isBadZ z₀'))
        rw [← sum_mul]
        have hnn_rhs : 0 ≤ 2 * FinDist.tvd ((unifSub hB''_ne).map (W_of_u u.val)) FinDist.univUniform +
            (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) :=
          add_nonneg (mul_nonneg (by norm_num) (FinDist.tvd_nonneg _ _)) (Real.rpow_nonneg (by norm_num) _)
        nlinarith
      · exact distToUnif_le_one (μU u) G_map
    have hsum_u : ∑ u : {u // u ∈ G}, wU u * distToUnif (μU u) G_map ≤
        ((G \ G_good).card : ℝ) / (G.card : ℝ) +
        (2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) +
        2 * (2 : ℝ) ^ (-((L_w / 10 : ℕ) : ℝ)) +
        (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) := by
      have hG_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG.card_pos
      have hstep1 : ∑ u : {u // u ∈ G}, wU u * distToUnif (μU u) G_map ≤
          ∑ u : {u // u ∈ G}, wU u *
            ((if u.val ∈ G_good then (0 : ℝ) else 1) +
             ((2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) +
              2 * FinDist.tvd ((unifSub hB''_ne).map (W_of_u u.val)) FinDist.univUniform +
              (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)))) := by
        refine sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hG_pos.le))
        refine (hu_bound u).trans ?_
        split_ifs
        · linarith
        · have h2 := FinDist.tvd_nonneg ((unifSub hB''_ne).map (W_of_u u.val)) FinDist.univUniform; linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((2 * d / 100 : ℕ) : ℝ)), Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((d / c_e3 : ℕ) : ℝ))]
      refine hstep1.trans ?_
      simp_rw [mul_add, sum_add_distrib]
      have hbad_u : ∑ u : {u // u ∈ G}, wU u * (if u.val ∈ G_good then (0 : ℝ) else 1) =
          ((G \ G_good).card : ℝ) / (G.card : ℝ) := by
        have h1 : ∀ u : {u // u ∈ G}, wU u * (if u.val ∈ G_good then (0 : ℝ) else 1) =
            if u.val ∉ G_good then 1 / (G.card : ℝ) else 0 := fun u => by
          dsimp only [wU]; by_cases h : u.val ∈ G_good <;> simp [h]
        simp_rw [h1, ← sum_filter, sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter fun u : {u // u ∈ G} => u.val ∉ G_good).card = (G \ G_good).card :=
          (card_filter_subtype (fun u => u ∉ G_good)).trans (by congr 1; ext u; simp [mem_sdiff, mem_filter])
        rw [hcard]; ring
      have hconst_sum : ∀ c : ℝ, ∑ _u : {u // u ∈ G}, wU _u * c = c := fun c => by
        simp only [wU, sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        field_simp [hG_pos.ne']
      have htvd_sum : ∑ u : {u // u ∈ G}, wU u * (2 * FinDist.tvd ((unifSub hB''_ne).map (W_of_u u.val)) FinDist.univUniform) =
          2 * ((1 / (G.card : ℝ)) * ∑ u : {u // u ∈ G}, FinDist.tvd ((unifSub hB''_ne).map (W_of_u u.val)) FinDist.univUniform) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl (fun u _ => by dsimp only [wU]; ring)
      rw [hbad_u, hconst_sum, hconst_sum, htvd_sum]
      linarith
    exact hconv_u.trans hsum_u
  let isBadW (w₀' : ℕ) : Prop := 2 ^ (2 * d / 100) * (B'.filter fun y => w'_star y = w₀').card < B'.card
  refine hconv_w.trans ?_
  rw [← sum_filter_add_sum_filter_not (range (2 ^ m_w)) isBadW]
  have hbad_w : ∑ w₀' ∈ (range (2 ^ m_w)).filter isBadW, wB' w₀' * distToUnif (μB' w₀') G_map ≤
      (2 : ℝ) ^ (-((d / 100 : ℕ) : ℝ)) :=
    (sum_le_sum fun w₀' _ => by
      have hle1 := distToUnif_le_one (μB' w₀') G_map
      have hnn : 0 ≤ wB' w₀' := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith).trans (slice_bad_frac_le hB' w'_star m_w (d / 100) (2 * d / 100) hw'_star_lt hm_w_small)
  have hgood_w_tot : ∑ w₀' ∈ (range (2 ^ m_w)).filter (fun w₀' => ¬ isBadW w₀'), wB' w₀' * distToUnif (μB' w₀') G_map ≤
      ((G \ G_good).card : ℝ) / (G.card : ℝ) +
      (2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) +
      2 * (2 : ℝ) ^ (-((L_w / 10 : ℕ) : ℝ)) +
      (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) := by
    set C_rhs := ((G \ G_good).card : ℝ) / (G.card : ℝ) +
      (2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) +
      2 * (2 : ℝ) ^ (-((L_w / 10 : ℕ) : ℝ)) +
      (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ))
    have hC_nn : 0 ≤ C_rhs := by dsimp only [C_rhs]; positivity
    have h1 : ∑ w₀' ∈ (range (2 ^ m_w)).filter (fun w₀' => ¬ isBadW w₀'), wB' w₀' * distToUnif (μB' w₀') G_map ≤
        (∑ w₀' ∈ (range (2 ^ m_w)).filter (fun w₀' => ¬ isBadW w₀'), wB' w₀') * C_rhs := by
      rw [sum_mul]
      refine sum_le_sum (fun w₀' hw₀' => mul_le_mul_of_nonneg_left
        (hgood_w w₀' (mem_filter.mp hw₀').1 (not_lt.mp (mem_filter.mp hw₀').2))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hsum_le1 : ∑ w₀' ∈ (range (2 ^ m_w)).filter (fun w₀' => ¬ isBadW w₀'), wB' w₀' ≤ 1 := filter_frac_sum_le_one hB' w'_star _
    nlinarith
  linarith

private lemma fixed_f_bound
    {A B' : Finset ℕ} (hA : A.Nonempty) (hB' : B'.Nonempty)
    (D c_w c_out c_e1 c_e3 a_cb d L_ip m_ip m_s : ℕ)
    (hD : 1 ≤ D) (hN_lt : D < 2 ^ a_cb)
    (hm_cb_ge : d / (c_out + 100) ≤ d / c_out)
    (hd : 10000 ≤ d) (hm_s : 1000 ≤ m_s) (hm_s_le : 3 * m_s ≤ d)
    (hm_w_le : 5 * (d / c_w) ≤ bfWidth (Nat.log 3 (m_s / 6)))
    (hm_w_small : d / c_w + d / 100 ≤ 2 * d / 100)
    (hd_small : d + 1 ≤ 2 ^ (bfWidth (Nat.log 3 (m_s / 6)) / 10))
    (condLen : ℕ → ℕ) (cond : ℕ × ℕ × ℕ × ℕ → ℕ)
    (cb : ℕ × ℕ × ℕ × ℕ → ℕ)
    (hsz_Lip : (2 ^ d).size - 1 = d)
    (hk_ip_eq : bfWidth (Nat.log 3 (d / 120)) = L_ip)
    (hm_s_eq : min ((condLen (2 ^ L_ip)).size - 1) L_ip = m_s)
    (p₁ p₂ q₁ q₂ : ℕ → ℕ) (α α' y₁ y₁' : ℕ)
    (hcond_lt : ∀ x < 2 ^ L_ip, ∀ j < D, cond (2 ^ L_ip, x, α, j) < 2 ^ m_s)
    (hcond_sec : ∀ (f : ℕ → ℕ), (∀ x < 2 ^ L_ip, f x < 2 ^ L_ip) →
      ∃ (Q : Finset ℕ) (S : ℕ → Finset ℕ) (r : ℕ → Fin D) (s' : ℕ → ℕ),
        (∀ q ∈ Q, S q ⊆ range (2 ^ L_ip)) ∧
        (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Disjoint (S a) (S b)) ∧
        2 ^ (L_ip / c_e1) * (range (2 ^ L_ip) \ Q.biUnion S).card ≤ 2 ^ L_ip ∧
        ∀ q ∈ Q,
          (∀ x ∈ S q, cond (2 ^ L_ip, f x, α', (r q).val) = s' q) ∧
          ∀ s, 2 ^ (98 * m_s / 100) * ((S q).filter fun x => cond (2 ^ L_ip, x, α, (r q).val) = s).card ≤ (S q).card)
    (hcb_lt : ∀ x < 2 ^ d, ∀ w < 2 ^ (d / c_w), ∀ adv < 2 ^ a_cb, cb (2 ^ d, x, w, adv) < 2 ^ (d / c_out))
    (hcb_sec : IsCglCB D a_cb d (d / c_w) c_out c_e3 cb)
    (hp : ∀ x ∈ A, p₁ x < 2 ^ d ∧ p₂ x < 2 ^ d)
    (hA_ent : ∀ a₀, 2 ^ (9 * d / 10) * (A.filter fun x => p₁ x = a₀).card ≤ A.card)
    (hq : ∀ y ∈ B', q₁ y < 2 ^ d ∧ q₂ y < 2 ^ d)
    (hB'_ent : ∀ v, 2 ^ (15 * d / 100) * (B'.filter fun y => q₁ y = v).card ≤ B'.card)
    (f : Fin (2 ^ L_ip) → Fin (2 ^ L_ip)) :
    let m_f := d / (c_out + 100)
    let k_ip := Nat.log 3 (d / 120)
    let V_fn : {x // x ∈ A} → Fin (2 ^ L_ip) := fun x =>
      ⟨gf2IP k_ip m_ip (p₁ x.val) y₁, by rw [← hk_ip_eq]; exact gf2IP_lt k_ip m_ip _ _⟩
    let V'_fn : {x // x ∈ A} → Fin (2 ^ L_ip) := fun x =>
      ⟨gf2IP k_ip m_ip (p₂ x.val) y₁', by rw [← hk_ip_eq]; exact gf2IP_lt k_ip m_ip _ _⟩
    let KX : Fin (2 ^ L_ip) → Fin (2 ^ L_ip) → FinDist {x // x ∈ A} := fun u u' =>
      condKernel (unifSub hA) (fun x => (V_fn x, V'_fn x)) id (unifSub hA) (u, u')
    let Q_f : FinDist ((Fin (2 ^ L_ip) × (Fin (2 ^ L_ip) × {x // x ∈ A})) × {y // y ∈ B'}) :=
      (bindDist (FinDist.univUniform (α := Fin (2 ^ L_ip)))
        (fun u => (diracDist (f u)).prod (KX u (f u)))).prod (unifSub hB')
    let G_out : (Fin (2 ^ L_ip) × (Fin (2 ^ L_ip) × {x // x ∈ A})) × {y // y ∈ B'} →
        ({y // y ∈ B'} × Fin (2 ^ m_f)) × Fin (2 ^ m_f) := fun p =>
      ((p.2,
        (⟨acbOfV D c_w c_out condLen cond cb (2 ^ d) (p₂ p.1.2.2.val) (q₂ p.2.val) α' p.1.2.1.val,
          acbOfV_lt D c_w c_out condLen cond cb d _ _ _ _⟩ : Fin (2 ^ m_f))),
       (⟨acbOfV D c_w c_out condLen cond cb (2 ^ d) (p₁ p.1.2.2.val) (q₁ p.2.val) α p.1.1.val,
          acbOfV_lt D c_w c_out condLen cond cb d _ _ _ _⟩ : Fin (2 ^ m_f)))
    let A_pair : ℕ → ℕ → Finset ℕ := fun u u' =>
      A.filter fun x => gf2IP k_ip m_ip (p₁ x) y₁ = u ∧ gf2IP k_ip m_ip (p₂ x) y₁' = u'
    let isGoodPair (u u' : ℕ) : Prop := A.card ≤ 2 ^ (5 * d / 100) * (A_pair u u').card
    distToUnif Q_f G_out ≤
      (((range (2 ^ L_ip)).filter fun u => ∀ hu : u < 2 ^ L_ip, ¬ isGoodPair u (f ⟨u, hu⟩).val).card : ℝ) /
        (2 : ℝ) ^ L_ip +
      (2 : ℝ) ^ (-((L_ip / c_e1 : ℕ) : ℝ)) +
      (2 : ℝ) ^ (-((d / 100 : ℕ) : ℝ)) +
      (2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) +
      2 * (2 : ℝ) ^ (-((bfWidth (Nat.log 3 (m_s / 6)) / 10 : ℕ) : ℝ)) +
      (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) := by
  classical
  intro m_f k_ip V_fn V'_fn KX Q_f G_out A_pair isGoodPair
  let fNat : ℕ → ℕ := fun u => if hu : u < 2 ^ L_ip then (f ⟨u, hu⟩).val else 0
  have hfNat_lt : ∀ u < 2 ^ L_ip, fNat u < 2 ^ L_ip := fun u hu => by
    simp only [fNat, dif_pos hu]; exact (f ⟨u, hu⟩).isLt
  obtain ⟨Q, piece, row, s'_of, hpiece_sub, hP_disj, hBad_cond, hS_spec⟩ := hcond_sec fNat hfNat_lt
  have hpiece_disj : Set.PairwiseDisjoint (Q : Set ℕ) piece := fun a ha b hb hne => hP_disj a ha b hb hne
  let U_good : Finset ℕ := Q.biUnion piece
  let U_bad : Finset ℕ := range (2 ^ L_ip) \ U_good
  have hUbad_le : (U_bad.card : ℝ) / (2 : ℝ) ^ L_ip ≤ (2 : ℝ) ^ (-((L_ip / c_e1 : ℕ) : ℝ)) := by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using div_le_two_pow_neg (by positivity : 0 < 2 ^ L_ip) hBad_cond
  let piecesIdx : Finset (Option ℕ) := insert none (Q.image some)
  let pieceOf : Option ℕ → Finset ℕ := fun o =>
    match o with
    | none => U_bad
    | some q => piece q
  let wP : Option ℕ → ℝ := fun o => ((pieceOf o).card : ℝ) / (2 : ℝ) ^ L_ip
  let μP : Option ℕ →
      FinDist ((Fin (2 ^ L_ip) × (Fin (2 ^ L_ip) × {x // x ∈ A})) × {y // y ∈ B'}) := fun o =>
    if ho : (pieceOf o).Nonempty then
      if hsub : pieceOf o ⊆ range (2 ^ L_ip) then
        (bindDist ((unifSub ho).map (fun u => (⟨u.val, mem_range.mp (hsub u.2)⟩ : Fin (2 ^ L_ip))))
          (fun u => (diracDist (f u)).prod (KX u (f u)))).prod (unifSub hB')
      else Q_f
    else Q_f
  have hQf_decomp : ∀ p, Q_f.prob p = ∑ o ∈ piecesIdx, wP o * (μP o).prob p := by
    rintro ⟨⟨u, ⟨u', x⟩⟩, y⟩
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L_ip := by positivity
    have hex_uniq : ∃ o ∈ piecesIdx, u.val ∈ pieceOf o ∧ ∀ o' ∈ piecesIdx, u.val ∈ pieceOf o' → o' = o := by
      by_cases huG : u.val ∈ U_good
      · obtain ⟨q, hq, hup⟩ := mem_biUnion.mp huG
        refine ⟨some q, mem_insert_of_mem (mem_image_of_mem some hq), hup, ?_⟩
        intro o' ho' hup'
        rcases mem_insert.mp ho' with rfl | him
        · exact absurd huG (mem_sdiff.mp hup').2
        · obtain ⟨q', hq', rfl⟩ := mem_image.mp him
          congr 1; by_contra hne
          exact disjoint_left.mp (hpiece_disj hq' hq hne) hup' hup
      · refine ⟨none, mem_insert_self _ _, mem_sdiff.mpr ⟨mem_range.mpr u.isLt, huG⟩, ?_⟩
        intro o' ho' hup'
        rcases mem_insert.mp ho' with rfl | him
        · rfl
        · obtain ⟨q', hq', rfl⟩ := mem_image.mp him
          exact absurd (mem_biUnion.mpr ⟨q', hq', hup'⟩) huG
    obtain ⟨o₀, ho₀, huo₀, huniq⟩ := hex_uniq
    have hsub_all : ∀ o ∈ piecesIdx, pieceOf o ⊆ range (2 ^ L_ip) := by
      intro o ho
      rcases mem_insert.mp ho with rfl | him
      · exact sdiff_subset
      · obtain ⟨q, hq, rfl⟩ := mem_image.mp him; exact hpiece_sub q hq
    rw [sum_eq_single o₀]
    · have ho_ne : (pieceOf o₀).Nonempty := ⟨u.val, huo₀⟩
      have ho_sub : pieceOf o₀ ⊆ range (2 ^ L_ip) := hsub_all o₀ ho₀
      simp only [μP, dif_pos ho_ne, dif_pos ho_sub, FinDist.prod, bindDist, FinDist.map,
        unifSub_prob, sum_filter, Q_f, FinDist.univUniform, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, wP]
      rw [sum_eq_single ⟨u.val, huo₀⟩]
      · simp only [↓reduceIte]
        have hpos : ((pieceOf o₀).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr ho_ne.card_pos).ne'
        have hc := div_mul_one_div_self (b := (2 : ℝ) ^ L_ip) hpos
        have hr : ((pieceOf o₀).card : ℝ) / (2 : ℝ) ^ L_ip *
            (1 / ((pieceOf o₀).card : ℝ) * ((diracDist (f u)).prob u' * (KX u (f u)).prob x) * (1 / (B'.card : ℝ))) =
            ((pieceOf o₀).card : ℝ) / (2 : ℝ) ^ L_ip * (1 / ((pieceOf o₀).card : ℝ)) *
            ((diracDist (f u)).prob u' * (KX u (f u)).prob x * (1 / (B'.card : ℝ))) := by ring
        rw [hr, hc]; ring
      · intro a _ ha; exact if_neg (fun heq => ha (Subtype.ext (congrArg Fin.val heq)))
      · intro hm; exact absurd (mem_univ _) hm
    · intro o ho hne
      by_cases hone : (pieceOf o).Nonempty
      · have hosub := hsub_all o ho
        simp only [μP, dif_pos hone, dif_pos hosub, FinDist.prod, bindDist, FinDist.map, sum_filter]
        have hz : ∑ a : {a // a ∈ pieceOf o},
            (if (⟨a.val, mem_range.mp (hosub a.2)⟩ : Fin (2 ^ L_ip)) = u then (unifSub hone).prob a else 0) = 0 := by
          refine sum_eq_zero (fun a _ => if_neg (fun heq => ?_))
          have hval : a.val = u.val := congrArg Fin.val heq
          exact hne (huniq o ho (hval ▸ a.2))
        rw [hz, zero_mul, zero_mul, mul_zero]
      · simp only [not_nonempty_iff_eq_empty] at hone; simp [wP, hone]
    · intro hm; exact absurd ho₀ hm
  have hconv_p := distToUnif_convex_le piecesIdx wP
    (fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
    Q_f μP hQf_decomp G_out
  refine hconv_p.trans ?_
  rw [sum_insert (by simp)]
  have hnone_le : wP none * distToUnif (μP none) G_out ≤ (2 : ℝ) ^ (-((L_ip / c_e1 : ℕ) : ℝ)) := by
    have h1 := distToUnif_le_one (μP none) G_out
    have hnn : 0 ≤ wP none := div_nonneg (Nat.cast_nonneg _) (by positivity)
    exact (by nlinarith only [h1, hnn] : wP none * distToUnif (μP none) G_out ≤ wP none).trans hUbad_le
  have hsome_le : ∀ q ∈ Q,
      wP (some q) * distToUnif (μP (some q)) G_out ≤
      (((piece q \ (piece q).filter (fun u => isGoodPair u (fNat u))).card : ℝ) / (2 : ℝ) ^ L_ip) +
      wP (some q) *
        ((2 : ℝ) ^ (-((d / 100 : ℕ) : ℝ)) +
         (2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) +
         2 * (2 : ℝ) ^ (-((bfWidth (Nat.log 3 (m_s / 6)) / 10 : ℕ) : ℝ)) +
         (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ))) := by
    intro q hqQ
    set G := piece q
    by_cases hG : G.Nonempty
    · have hG_sub : G ⊆ range (2 ^ L_ip) := hpiece_sub q hqQ
      let G_good := G.filter fun u => isGoodPair u (fNat u)
      let KX_nat : ℕ → FinDist {x // x ∈ A} := fun u =>
        if hu : u < 2 ^ L_ip then KX ⟨u, hu⟩ (f ⟨u, hu⟩) else unifSub hA
      have hA_of_ne : ∀ u ∈ G_good, (A_pair u (fNat u)).Nonempty := by
        intro u hu
        have hge : A.card ≤ 2 ^ (5 * d / 100) * (A_pair u (fNat u)).card := (mem_filter.mp hu).2
        rw [nonempty_iff_ne_empty]; intro he
        rw [he, card_empty, mul_zero] at hge; have := hA.card_pos; omega
      have hA_of_ent : ∀ u ∈ G_good, ∀ a₀, 2 ^ (85 * d / 100) * ((A_pair u (fNat u)).filter fun x => p₁ x = a₀).card ≤ (A_pair u (fNat u)).card := fun u hu => filter_minEntropy_drop (filter_subset _ _) hA_ent (mem_filter.mp hu).2 (by omega)
      have hKX_match : ∀ u (hu : u ∈ G_good),
          KX_nat u = (unifSub (hA_of_ne u hu)).map (fun x => (⟨x.val, (mem_filter.mp x.2).1⟩ : {x // x ∈ A})) := by
        intro u hu
        have huR : u < 2 ^ L_ip := mem_range.mp (hG_sub (mem_filter.mp hu).1)
        have hne := hA_of_ne u hu
        apply finDist_ext; intro x
        simp only [KX_nat, dif_pos huR, KX, condKernel]
        have hprob_ne : ((unifSub hA).map (fun a => (V_fn a, V'_fn a))).prob (⟨u, huR⟩, f ⟨u, huR⟩) =
            ((A_pair u (fNat u)).card : ℝ) / (A.card : ℝ) := by
          simp only [FinDist.map, unifSub_prob, sum_const, nsmul_eq_mul, one_div]
          rw [div_eq_mul_inv]; congr 1
          have hcard : (Finset.univ.filter fun a : {a // a ∈ A} => (V_fn a, V'_fn a) = (⟨u, huR⟩, f ⟨u, huR⟩)).card =
              (A_pair u (fNat u)).card := by
            simpa [V_fn, V'_fn, A_pair, fNat, dif_pos huR, Prod.mk.injEq, Fin.ext_iff] using
              card_filter_subtype (S := A) (fun a => gf2IP k_ip m_ip (p₁ a) y₁ = u ∧ gf2IP k_ip m_ip (p₂ a) y₁' = (f ⟨u, huR⟩).val)
          exact_mod_cast hcard
        have hpos_p : ((unifSub hA).map (fun a => (V_fn a, V'_fn a))).prob (⟨u, huR⟩, f ⟨u, huR⟩) ≠ 0 := by
          rw [hprob_ne]; exact (div_pos (Nat.cast_pos.mpr hne.card_pos) (Nat.cast_pos.mpr hA.card_pos)).ne'
        rw [dif_neg hpos_p]; dsimp only; rw [hprob_ne]
        simp only [FinDist.map, unifSub_prob, sum_filter, id_eq]
        rw [sum_eq_single x]
        · by_cases hxP : x.val ∈ A_pair u (fNat u)
          · have hmatch : (V_fn x, V'_fn x) = (⟨u, huR⟩, f ⟨u, huR⟩) := by
              obtain ⟨_, h1, h2⟩ := mem_filter.mp hxP
              simp only [fNat, dif_pos huR] at h2
              exact Prod.ext (Fin.ext h1) (Fin.ext h2)
            rw [if_pos ⟨hmatch, rfl⟩]
            symm; rw [sum_eq_single ⟨x.val, hxP⟩]
            · simp only [↓reduceIte]
              have hAp : (A.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA.card_pos).ne'
              rw [div_div_div_cancel_right₀ hAp]
            · intro a _ ha; exact if_neg (fun heq => ha (Subtype.ext (by simpa using congrArg Subtype.val heq)))
            · intro hm; exact absurd (mem_univ _) hm
          · have hnomatch : ¬ ((V_fn x, V'_fn x) = (⟨u, huR⟩, f ⟨u, huR⟩) ∧ x = x) := by
              rintro ⟨hm, _⟩
              apply hxP; refine mem_filter.mpr ⟨x.2, congrArg (fun p : Fin (2 ^ L_ip) × Fin (2 ^ L_ip) => p.1.val) hm, ?_⟩
              simp only [fNat, dif_pos huR]; exact congrArg (fun p : Fin (2 ^ L_ip) × Fin (2 ^ L_ip) => p.2.val) hm
            rw [if_neg hnomatch, zero_div]
            symm; refine sum_eq_zero (fun a _ => if_neg (fun heq => ?_))
            have hval : a.val = x.val := congrArg Subtype.val heq
            exact hxP (hval ▸ a.2)
        · intro a _ ha; exact if_neg (fun h => ha h.2)
        · intro hm; exact absurd (mem_univ x) hm
      have hfg := fixed_G_bound hA hB' hG D c_w c_out c_e3 a_cb d L_ip m_s
        hD hN_lt hm_cb_ge hd hm_s hm_s_le hm_w_le hm_w_small hd_small
        condLen cond cb hsz_Lip hk_ip_eq hm_s_eq hcb_lt hcb_sec
        p₁ p₂ q₁ q₂ α α' hp hq hB'_ent fNat (row q) (s'_of q)
        (hS_spec q hqQ).1
        (fun u hu => hcond_lt u (mem_range.mp (hG_sub hu)) (row q).val (row q).isLt)
        (hS_spec q hqQ).2
        (fun u => A_pair u (fNat u)) G_good (filter_subset _ _) KX_nat
        (fun _ _ => filter_subset _ _) hA_of_ne hA_of_ent hKX_match
      have hμP_eq : distToUnif (μP (some q)) G_out =
          distToUnif ((bindDist (unifSub hG) (fun u => KX_nat u.val)).prod (unifSub hB'))
            (fun uxy =>
              ((uxy.2,
                (⟨acbOfV D c_w c_out condLen cond cb (2 ^ d) (p₂ uxy.1.2.val) (q₂ uxy.2.val) α' (fNat uxy.1.1.val),
                  acbOfV_lt D c_w c_out condLen cond cb d _ _ _ _⟩ : Fin (2 ^ m_f))),
               (⟨acbOfV D c_w c_out condLen cond cb (2 ^ d) (p₁ uxy.1.2.val) (q₁ uxy.2.val) α uxy.1.1.val,
                  acbOfV_lt D c_w c_out condLen cond cb d _ _ _ _⟩ : Fin (2 ^ m_f)))) := by
        let embU : ({u // u ∈ G} × {x // x ∈ A}) × {y // y ∈ B'} →
            (Fin (2 ^ L_ip) × (Fin (2 ^ L_ip) × {x // x ∈ A})) × {y // y ∈ B'} := fun uxy =>
          let uF : Fin (2 ^ L_ip) := ⟨uxy.1.1.val, mem_range.mp (hG_sub uxy.1.1.2)⟩
          ((uF, (f uF, uxy.1.2)), uxy.2)
        have hmap_eq : μP (some q) =
            ((bindDist (unifSub hG) (fun u => KX_nat u.val)).prod (unifSub hB')).map embU := by
          dsimp only [μP, pieceOf]
          rw [dif_pos hG, dif_pos hG_sub]
          apply finDist_ext; rintro ⟨⟨u, ⟨u', x⟩⟩, y⟩
          simp only [FinDist.prod, bindDist, FinDist.map, diracDist, sum_filter, Fintype.sum_prod_type]
          by_cases huG : u.val ∈ G
          · rw [sum_eq_single ⟨u.val, huG⟩]
            · simp only [↓reduceIte]
              symm; rw [sum_eq_single ⟨u.val, huG⟩]
              · rw [sum_eq_single x]
                · rw [sum_eq_single y]
                  · simp only [embU, KX_nat, dif_pos u.isLt]
                    by_cases hu' : u' = f u
                    · subst hu'; simp
                    · simp [hu', Ne.symm hu']
                  · intro y' _ hy'; exact if_neg (fun h => hy' (congrArg Prod.snd h))
                  · intro hm; exact absurd (mem_univ y) hm
                · intro x' _ hx'; exact sum_eq_zero (fun y' _ => if_neg (fun h => hx' (congrArg (fun p : (Fin (2 ^ L_ip) × (Fin (2 ^ L_ip) × {x // x ∈ A})) × {y // y ∈ B'} => p.1.2.2) h)))
                · intro hm; exact absurd (mem_univ x) hm
              · intro a _ ha; exact sum_eq_zero (fun x' _ => sum_eq_zero (fun y' _ =>
                  if_neg (fun h => ha (Subtype.ext (congrArg (fun p : (Fin (2 ^ L_ip) × (Fin (2 ^ L_ip) × {x // x ∈ A})) × {y // y ∈ B'} => p.1.1.val) h)))))
              · intro hm; exact absurd (mem_univ _) hm
            · intro a _ ha; exact if_neg (fun h => ha (Subtype.ext (by simpa using congrArg Fin.val h)))
            · intro hm; exact absurd (mem_univ _) hm
          · have hz1 : ∑ a : {a // a ∈ G}, (if (⟨a.val, mem_range.mp (hG_sub a.2)⟩ : Fin (2 ^ L_ip)) = u then (unifSub hG).prob a else 0) = 0 :=
              sum_eq_zero (fun a _ => if_neg (fun h => huG (by have hv : a.val = u.val := congrArg Fin.val h; exact hv ▸ a.2)))
            rw [hz1, zero_mul, zero_mul]
            symm; exact sum_eq_zero (fun a _ => sum_eq_zero (fun x' _ => sum_eq_zero (fun y' _ =>
              if_neg (fun h => huG (by have hv : a.val = u.val := congrArg (fun p : (Fin (2 ^ L_ip) × (Fin (2 ^ L_ip) × {x // x ∈ A})) × {y // y ∈ B'} => p.1.1.val) h; exact hv ▸ a.2)))))
        have hpt : ∀ uxy : ({u // u ∈ G} × {x // x ∈ A}) × {y // y ∈ B'},
            G_out (embU uxy) =
            ((uxy.2,
              (⟨acbOfV D c_w c_out condLen cond cb (2 ^ d) (p₂ uxy.1.2.val) (q₂ uxy.2.val) α' (fNat uxy.1.1.val),
                acbOfV_lt D c_w c_out condLen cond cb d _ _ _ _⟩ : Fin (2 ^ m_f))),
             (⟨acbOfV D c_w c_out condLen cond cb (2 ^ d) (p₁ uxy.1.2.val) (q₁ uxy.2.val) α uxy.1.1.val,
                acbOfV_lt D c_w c_out condLen cond cb d _ _ _ _⟩ : Fin (2 ^ m_f))) := by
          rintro ⟨⟨u, x⟩, y⟩
          have huR : u.val < 2 ^ L_ip := mem_range.mp (hG_sub u.2)
          dsimp only [G_out, embU]
          refine Prod.ext (Prod.ext rfl ?_) ?_
          · apply Fin.ext; simp only [fNat, dif_pos huR]
          · apply Fin.ext; rfl
        rw [hmap_eq]; exact distToUnif_map_comp _ embU G_out _ hpt
      rw [hμP_eq]
      have hmul := mul_le_mul_of_nonneg_left hfg (div_nonneg (Nat.cast_nonneg _) (by positivity) : 0 ≤ wP (some q))
      have hcancel : wP (some q) * (((G \ G_good).card : ℝ) / (G.card : ℝ)) =
          ((G \ G_good).card : ℝ) / (2 : ℝ) ^ L_ip := by
        dsimp only [wP, pieceOf]
        have hGp : (G.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hG.card_pos).ne'
        have h1 : (G.card : ℝ) / (2 : ℝ) ^ L_ip * (((G \ G_good).card : ℝ) / (G.card : ℝ)) =
            ((G \ G_good).card : ℝ) * ((G.card : ℝ) / (2 : ℝ) ^ L_ip * (1 / (G.card : ℝ))) := by ring
        rw [h1, div_mul_one_div_self hGp]; ring
      linarith
    · simp only [not_nonempty_iff_eq_empty] at hG
      have hGe : piece q = ∅ := hG
      simp only [wP, pieceOf, hGe, card_empty, Nat.cast_zero, zero_div, zero_mul]
      exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) le_rfl
  have him_sum : ∑ o ∈ Q.image some, wP o * distToUnif (μP o) G_out =
      ∑ q ∈ Q, wP (some q) * distToUnif (μP (some q)) G_out :=
    sum_image (fun _ _ _ _ h => Option.some.inj h)
  rw [him_sum]
  set C_tail := (2 : ℝ) ^ (-((d / 100 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) +
    2 * (2 : ℝ) ^ (-((bfWidth (Nat.log 3 (m_s / 6)) / 10 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ))
  have hsum_good : ∑ q ∈ Q, wP (some q) * distToUnif (μP (some q)) G_out ≤
      (((range (2 ^ L_ip)).filter fun u => ∀ hu : u < 2 ^ L_ip, ¬ isGoodPair u (f ⟨u, hu⟩).val).card : ℝ) /
        (2 : ℝ) ^ L_ip + C_tail := by
    have h1 : ∑ q ∈ Q, wP (some q) * distToUnif (μP (some q)) G_out ≤
        (∑ q ∈ Q, ((piece q \ (piece q).filter (fun u => isGoodPair u (fNat u))).card : ℝ) / (2 : ℝ) ^ L_ip) +
        (∑ q ∈ Q, wP (some q)) * C_tail := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_le_sum hsome_le
    have hbad_sum : ∑ q ∈ Q,
        ((piece q \ (piece q).filter (fun u => isGoodPair u (fNat u))).card : ℝ) / (2 : ℝ) ^ L_ip ≤
        (((range (2 ^ L_ip)).filter fun u => ∀ hu : u < 2 ^ L_ip, ¬ isGoodPair u (f ⟨u, hu⟩).val).card : ℝ) /
          (2 : ℝ) ^ L_ip := by
      rw [← sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnat : ∑ q ∈ Q, (piece q \ (piece q).filter (fun u => isGoodPair u (fNat u))).card ≤
          ((range (2 ^ L_ip)).filter fun u => ∀ hu : u < 2 ^ L_ip, ¬ isGoodPair u (f ⟨u, hu⟩).val).card := by
        have hdisj2 : Set.PairwiseDisjoint (Q : Set ℕ)
            (fun q => piece q \ (piece q).filter (fun u => isGoodPair u (fNat u))) :=
          fun a ha b hb hne => (hpiece_disj ha hb hne).mono sdiff_subset sdiff_subset
        rw [← card_biUnion hdisj2]
        refine card_le_card (fun u hu => ?_)
        obtain ⟨q, hq, hu'⟩ := mem_biUnion.mp hu
        obtain ⟨hup, hunot⟩ := mem_sdiff.mp hu'
        have huR : u < 2 ^ L_ip := mem_range.mp (hpiece_sub q hq hup)
        refine mem_filter.mpr ⟨mem_range.mpr huR, fun hu' => ?_⟩
        intro hgood; apply hunot
        refine mem_filter.mpr ⟨hup, ?_⟩
        simpa [fNat, dif_pos huR] using hgood
      exact_mod_cast hnat
    have hw_sum_le : ∑ q ∈ Q, wP (some q) ≤ 1 := by
      dsimp only [wP, pieceOf]
      rw [← sum_div, div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ L_ip)]
      have hnat : ∑ q ∈ Q, (piece q).card ≤ 2 ^ L_ip := by
        rw [← card_biUnion hpiece_disj]
        exact (card_le_card (fun u hu => by
          obtain ⟨q, hq, hup⟩ := mem_biUnion.mp hu
          exact hpiece_sub q hq hup)).trans (by simp)
      exact_mod_cast hnat
    have hC_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
    nlinarith only [h1, hbad_sum, hw_sum_le, hC_nn]
  linarith

set_option maxHeartbeats 800000 in
private lemma fixed_y1_bound
    {A B' : Finset ℕ} (hA : A.Nonempty) (hB' : B'.Nonempty)
    (D c_w c_out c_e1 c_e3 a_cb d L_ip m_ip m_s : ℕ)
    (hD : 1 ≤ D) (hN_lt : D < 2 ^ a_cb)
    (hm_cb_ge : d / (c_out + 100) ≤ d / c_out)
    (hd : 10000 ≤ d) (hLip_ub : L_ip ≤ d / 60) (hm_s : 1000 ≤ m_s) (hm_s_le : 3 * m_s ≤ d)
    (hm_w_le : 5 * (d / c_w) ≤ bfWidth (Nat.log 3 (m_s / 6)))
    (hm_w_small : d / c_w + d / 100 ≤ 2 * d / 100)
    (hd_small : d + 1 ≤ 2 ^ (bfWidth (Nat.log 3 (m_s / 6)) / 10))
    (condLen : ℕ → ℕ) (cond : ℕ × ℕ × ℕ × ℕ → ℕ)
    (cb : ℕ × ℕ × ℕ × ℕ → ℕ)
    (hsz_Lip : (2 ^ d).size - 1 = d)
    (hk_ip_eq : bfWidth (Nat.log 3 (d / 120)) = L_ip)
    (hm_ip_eq : (35 * d / 100) / L_ip = m_ip)
    (hm_s_eq : min ((condLen (2 ^ L_ip)).size - 1) L_ip = m_s)
    (p₁ p₂ q₁ q₂ : ℕ → ℕ) (α α' y₁ y₁' : ℕ)
    (hcond_lt : ∀ x < 2 ^ L_ip, ∀ j < D, cond (2 ^ L_ip, x, α, j) < 2 ^ m_s)
    (hcond_sec : ∀ (f : ℕ → ℕ), (∀ x < 2 ^ L_ip, f x < 2 ^ L_ip) →
      ∃ (Q : Finset ℕ) (S : ℕ → Finset ℕ) (r : ℕ → Fin D) (s' : ℕ → ℕ),
        (∀ q ∈ Q, S q ⊆ range (2 ^ L_ip)) ∧
        (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Disjoint (S a) (S b)) ∧
        2 ^ (L_ip / c_e1) * (range (2 ^ L_ip) \ Q.biUnion S).card ≤ 2 ^ L_ip ∧
        ∀ q ∈ Q,
          (∀ x ∈ S q, cond (2 ^ L_ip, f x, α', (r q).val) = s' q) ∧
          ∀ s, 2 ^ (98 * m_s / 100) * ((S q).filter fun x => cond (2 ^ L_ip, x, α, (r q).val) = s).card ≤ (S q).card)
    (hcb_lt : ∀ x < 2 ^ d, ∀ w < 2 ^ (d / c_w), ∀ adv < 2 ^ a_cb, cb (2 ^ d, x, w, adv) < 2 ^ (d / c_out))
    (hcb_sec : IsCglCB D a_cb d (d / c_w) c_out c_e3 cb)
    (hp : ∀ x ∈ A, p₁ x < 2 ^ d ∧ p₂ x < 2 ^ d)
    (hA_ent : ∀ a₀, 2 ^ (9 * d / 10) * (A.filter fun x => p₁ x = a₀).card ≤ A.card)
    (hq : ∀ y ∈ B', q₁ y < 2 ^ d ∧ q₂ y < 2 ^ d)
    (hB'_ent : ∀ v, 2 ^ (15 * d / 100) * (B'.filter fun y => q₁ y = v).card ≤ B'.card)
    (hB'_y1 : ∀ y ∈ B', q₁ y % 2 ^ (m_ip * L_ip) = y₁ ∧ q₂ y % 2 ^ (m_ip * L_ip) = y₁') :
    let m_f := d / (c_out + 100)
    let k_ip := Nat.log 3 (d / 120)
    let V_fn : {x // x ∈ A} → Fin (2 ^ L_ip) := fun x =>
      ⟨gf2IP k_ip m_ip (p₁ x.val) y₁, by rw [← hk_ip_eq]; exact gf2IP_lt k_ip m_ip _ _⟩
    distToUnif ((unifSub hA).prod (unifSub hB'))
      (fun xy =>
        ((xy.2,
          (⟨acbFn D c_w c_out condLen cond cb (2 ^ d, p₂ xy.1.val, q₂ xy.2.val, α'),
            acbFn_lt D c_w c_out condLen cond cb d _ _ _⟩ : Fin (2 ^ m_f))),
         (⟨acbFn D c_w c_out condLen cond cb (2 ^ d, p₁ xy.1.val, q₁ xy.2.val, α),
            acbFn_lt D c_w c_out condLen cond cb d _ _ _⟩ : Fin (2 ^ m_f)))) ≤
    3 * FinDist.tvd ((unifSub hA).map V_fn) FinDist.univUniform +
    (2 : ℝ) ^ (-((d / 60 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((L_ip / c_e1 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((d / 100 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) +
    2 * (2 : ℝ) ^ (-((bfWidth (Nat.log 3 (m_s / 6)) / 10 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) := by
  classical
  intro m_f k_ip V_fn
  have hgf2IP_mod : ∀ x y : ℕ, gf2IP k_ip m_ip x y = gf2IP k_ip m_ip x (y % 2 ^ (m_ip * L_ip)) :=
    fun x y => by rw [← hk_ip_eq]; exact gf2IP_mod_right k_ip m_ip x y
  let V'_fn : {x // x ∈ A} → Fin (2 ^ L_ip) := fun x =>
    ⟨gf2IP k_ip m_ip (p₂ x.val) y₁', by rw [← hk_ip_eq]; exact gf2IP_lt k_ip m_ip _ _⟩
  let μV := (unifSub hA).map V_fn
  let KV' : Fin (2 ^ L_ip) → FinDist (Fin (2 ^ L_ip)) :=
    condKernel (unifSub hA) V_fn V'_fn (diracDist ⟨0, by positivity⟩)
  let KX : Fin (2 ^ L_ip) → Fin (2 ^ L_ip) → FinDist {x // x ∈ A} := fun u u' =>
    condKernel (unifSub hA) (fun x => (V_fn x, V'_fn x)) id (unifSub hA) (u, u')
  let K_V'X : Fin (2 ^ L_ip) → FinDist (Fin (2 ^ L_ip) × {x // x ∈ A}) := fun u =>
    bindDist (KV' u) (KX u)
  let P_true := (bindDist μV K_V'X).prod (unifSub hB')
  let Q_unif := (bindDist (FinDist.univUniform (α := Fin (2 ^ L_ip))) K_V'X).prod (unifSub hB')
  let G_out : (Fin (2 ^ L_ip) × (Fin (2 ^ L_ip) × {x // x ∈ A})) × {y // y ∈ B'} →
      ({y // y ∈ B'} × Fin (2 ^ m_f)) × Fin (2 ^ m_f) := fun p =>
    ((p.2,
      (⟨acbOfV D c_w c_out condLen cond cb (2 ^ d) (p₂ p.1.2.2.val) (q₂ p.2.val) α' p.1.2.1.val,
        acbOfV_lt D c_w c_out condLen cond cb d _ _ _ _⟩ : Fin (2 ^ m_f))),
     (⟨acbOfV D c_w c_out condLen cond cb (2 ^ d) (p₁ p.1.2.2.val) (q₁ p.2.val) α p.1.1.val,
        acbOfV_lt D c_w c_out condLen cond cb d _ _ _ _⟩ : Fin (2 ^ m_f)))
  have hbind_eq : bindDist μV K_V'X = (unifSub hA).map (fun x => (V_fn x, (V'_fn x, x))) := by
    apply finDist_ext; rintro ⟨u, ⟨u', x⟩⟩
    have h1 : bindDist μV KV' = (unifSub hA).map (fun x => (V_fn x, V'_fn x)) :=
      bindDist_condKernel_eq_map (unifSub hA) V_fn V'_fn _
    have h2 : bindDist ((unifSub hA).map (fun x => (V_fn x, V'_fn x)))
        (condKernel (unifSub hA) (fun x => (V_fn x, V'_fn x)) id (unifSub hA)) =
        (unifSub hA).map (fun x => ((V_fn x, V'_fn x), x)) :=
      bindDist_condKernel_eq_map (unifSub hA) (fun x => (V_fn x, V'_fn x)) id _
    have hp1 := congrArg (fun ρ : FinDist _ => ρ.prob (u, u')) h1
    have hp2 := congrArg (fun ρ : FinDist _ => ρ.prob ((u, u'), x)) h2
    dsimp only [bindDist, K_V'X, KX] at hp1 hp2 ⊢
    rw [← mul_assoc, hp1]
    rw [hp2]
    simp only [FinDist.map, sum_filter]
    refine sum_congr rfl (fun a _ => ?_)
    have hiff : ((V_fn a, V'_fn a), a) = ((u, u'), x) ↔ (V_fn a, (V'_fn a, a)) = (u, (u', x)) := by
      constructor <;> intro h <;> cases h <;> rfl
    by_cases hc : ((V_fn a, V'_fn a), a) = ((u, u'), x)
    · rw [if_pos hc, if_pos (hiff.mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
  have hstep1 :
      distToUnif ((unifSub hA).prod (unifSub hB'))
        (fun xy =>
          ((xy.2,
            (⟨acbFn D c_w c_out condLen cond cb (2 ^ d, p₂ xy.1.val, q₂ xy.2.val, α'),
              acbFn_lt D c_w c_out condLen cond cb d _ _ _⟩ : Fin (2 ^ m_f))),
           (⟨acbFn D c_w c_out condLen cond cb (2 ^ d, p₁ xy.1.val, q₁ xy.2.val, α),
              acbFn_lt D c_w c_out condLen cond cb d _ _ _⟩ : Fin (2 ^ m_f)))) =
      distToUnif P_true G_out := by
    have hPtrue : P_true = ((unifSub hA).prod (unifSub hB')).map
        (fun xy => ((V_fn xy.1, (V'_fn xy.1, xy.1)), xy.2)) := by
      dsimp only [P_true]; rw [hbind_eq]
      apply finDist_ext; rintro ⟨⟨u, ⟨u', x⟩⟩, y⟩
      simp only [FinDist.prod, FinDist.map, sum_filter, Fintype.sum_prod_type]
      rw [sum_mul]
      refine sum_congr rfl (fun a _ => ?_)
      rw [sum_eq_single y]
      · by_cases ha : (V_fn a, (V'_fn a, a)) = (u, (u', x)) <;> simp [ha]
      · intro y' _ hy'; exact if_neg (fun heq => hy' (congrArg Prod.snd heq))
      · intro hm; exact absurd (mem_univ y) hm
    have hpt : ∀ xy : {x // x ∈ A} × {y // y ∈ B'},
        G_out ((V_fn xy.1, (V'_fn xy.1, xy.1)), xy.2) =
        ((xy.2,
          (⟨acbFn D c_w c_out condLen cond cb (2 ^ d, p₂ xy.1.val, q₂ xy.2.val, α'),
            acbFn_lt D c_w c_out condLen cond cb d _ _ _⟩ : Fin (2 ^ m_f))),
         (⟨acbFn D c_w c_out condLen cond cb (2 ^ d, p₁ xy.1.val, q₁ xy.2.val, α),
            acbFn_lt D c_w c_out condLen cond cb d _ _ _⟩ : Fin (2 ^ m_f))) := by
      rintro ⟨x, y⟩
      dsimp only [G_out]
      refine Prod.ext (Prod.ext rfl ?_) ?_
      · apply Fin.ext; dsimp only [V'_fn]
        rw [acbFn_eq_acbOfV]; dsimp only
        rw [hsz_Lip, hk_ip_eq, hm_ip_eq, hgf2IP_mod (p₂ x.val) (q₂ y.val), (hB'_y1 y.val y.2).2]
      · apply Fin.ext; dsimp only [V_fn]
        rw [acbFn_eq_acbOfV]; dsimp only
        rw [hsz_Lip, hk_ip_eq, hm_ip_eq, hgf2IP_mod (p₁ x.val) (q₁ y.val), (hB'_y1 y.val y.2).1]
    rw [hPtrue]; exact (distToUnif_map_comp _ _ G_out _ hpt).symm
  rw [hstep1]
  have htvd_PQ : FinDist.tvd P_true Q_unif ≤ FinDist.tvd μV FinDist.univUniform := by
    calc FinDist.tvd P_true Q_unif
        ≤ FinDist.tvd (bindDist μV K_V'X) (bindDist FinDist.univUniform K_V'X) +
          FinDist.tvd (unifSub hB') (unifSub hB') := FinDist.tvd_prod_le _ _ _ _
      _ = FinDist.tvd (bindDist μV K_V'X) (bindDist FinDist.univUniform K_V'X) := by simp [FinDist.tvd]
      _ = FinDist.tvd μV FinDist.univUniform := tvd_bindDist_left μV FinDist.univUniform K_V'X
  have htri := distToUnif_triangle P_true Q_unif G_out
  let A_pair : ℕ → ℕ → Finset ℕ := fun u u' =>
    A.filter fun x => gf2IP k_ip m_ip (p₁ x) y₁ = u ∧ gf2IP k_ip m_ip (p₂ x) y₁' = u'
  let isGoodPair (u u' : ℕ) : Prop := A.card ≤ 2 ^ (5 * d / 100) * (A_pair u u').card
  have hBadX_P :
      (bindDist μV KV').event (fun p => ¬ isGoodPair p.1.val p.2.val) ≤ (2 : ℝ) ^ (-((d / 60 : ℕ) : ℝ)) := by
    have h1 : bindDist μV KV' = (unifSub hA).map (fun x => (V_fn x, V'_fn x)) :=
      bindDist_condKernel_eq_map (unifSub hA) V_fn V'_fn _
    rw [h1, FinDist.event_map]
    let pairKey : ℕ → ℕ := fun x => gf2IP k_ip m_ip (p₁ x) y₁ + gf2IP k_ip m_ip (p₂ x) y₁' * 2 ^ L_ip
    have hpair_lt : ∀ x ∈ A, pairKey x < 2 ^ (2 * L_ip) := fun x _ =>
      pair_pack_lt (by rw [← hk_ip_eq]; exact gf2IP_lt _ _ _ _) (by rw [← hk_ip_eq]; exact gf2IP_lt _ _ _ _)
    have hpair_eq : ∀ x y : ℕ, pairKey x = pairKey y ↔
        (gf2IP k_ip m_ip (p₁ x) y₁ = gf2IP k_ip m_ip (p₁ y) y₁ ∧
         gf2IP k_ip m_ip (p₂ x) y₁' = gf2IP k_ip m_ip (p₂ y) y₁') := by
      intro x y
      have hx1 : gf2IP k_ip m_ip (p₁ x) y₁ < 2 ^ L_ip := by rw [← hk_ip_eq]; exact gf2IP_lt _ _ _ _
      have hy1 : gf2IP k_ip m_ip (p₁ y) y₁ < 2 ^ L_ip := by rw [← hk_ip_eq]; exact gf2IP_lt _ _ _ _
      constructor
      · intro h
        have hm := congrArg (· % 2 ^ L_ip) h
        have hd' := congrArg (· / 2 ^ L_ip) h
        dsimp only [pairKey] at hm hd'
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hm
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt hx1, Nat.div_eq_of_lt hy1, zero_add, zero_add] at hd'
        exact ⟨hm, hd'⟩
      · rintro ⟨h1, h2⟩; dsimp only [pairKey]; rw [h1, h2]
    have h2Lip_le : 2 * L_ip + d / 60 ≤ 5 * d / 100 := by omega
    have hsl := slice_bad_card_le A pairKey (2 * L_ip) (d / 60) hpair_lt
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hev_eq : (unifSub hA).event (fun x => ¬ isGoodPair (V_fn x).val (V'_fn x).val) =
        ((A.filter fun x => ¬ isGoodPair (gf2IP k_ip m_ip (p₁ x) y₁) (gf2IP k_ip m_ip (p₂ x) y₁')).card : ℝ) /
          (A.card : ℝ) := by
      simp only [FinDist.event, unifSub_prob, sum_const, nsmul_eq_mul, one_div]
      rw [div_eq_mul_inv]; congr 1
      have hcard : (Finset.univ.filter fun x : {x // x ∈ A} => ¬ isGoodPair (V_fn x).val (V'_fn x).val).card =
          (A.filter fun x => ¬ isGoodPair (gf2IP k_ip m_ip (p₁ x) y₁) (gf2IP k_ip m_ip (p₂ x) y₁')).card := by
        exact card_filter_subtype (fun x => ¬ isGoodPair (gf2IP k_ip m_ip (p₁ x) y₁) (gf2IP k_ip m_ip (p₂ x) y₁'))
      exact_mod_cast hcard
    rw [hev_eq]
    have hsub : (A.filter fun x => ¬ isGoodPair (gf2IP k_ip m_ip (p₁ x) y₁) (gf2IP k_ip m_ip (p₂ x) y₁')) ⊆
        A.filter fun x => 2 ^ (2 * L_ip + d / 60) * (A.filter fun a => pairKey a = pairKey x).card < A.card := by
      intro x hx
      obtain ⟨hxA, hbad⟩ := mem_filter.mp hx
      have hlt : 2 ^ (5 * d / 100) * (A_pair (gf2IP k_ip m_ip (p₁ x) y₁) (gf2IP k_ip m_ip (p₂ x) y₁')).card < A.card :=
        lt_of_not_ge hbad
      have hfeq : (A.filter fun a => pairKey a = pairKey x) =
          A_pair (gf2IP k_ip m_ip (p₁ x) y₁) (gf2IP k_ip m_ip (p₂ x) y₁') := by
        ext a; simp only [mem_filter, A_pair, hpair_eq]
      refine mem_filter.mpr ⟨hxA, ?_⟩
      rw [hfeq]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h2Lip_le)) hlt
    exact div_le_two_pow_neg hA.card_pos ((Nat.mul_le_mul_left _ (card_le_card hsub)).trans hsl)
  have hBadX_Q :
      (bindDist (FinDist.univUniform (α := Fin (2 ^ L_ip))) KV').event (fun p => ¬ isGoodPair p.1.val p.2.val) ≤
      (2 : ℝ) ^ (-((d / 60 : ℕ) : ℝ)) + FinDist.tvd μV FinDist.univUniform := by
    have habs := FinDist.abs_event_sub_le_tvd
      (bindDist (FinDist.univUniform (α := Fin (2 ^ L_ip))) KV')
      (bindDist μV KV')
      (fun p => ¬ isGoodPair p.1.val p.2.val)
    rw [tvd_bindDist_left, FinDist.tvd_symm] at habs
    have hle := (le_abs_self _).trans habs
    linarith
  let wF : (Fin (2 ^ L_ip) → Fin (2 ^ L_ip)) → ℝ := fun f => ∏ u : Fin (2 ^ L_ip), (KV' u).prob (f u)
  let Q_f : (Fin (2 ^ L_ip) → Fin (2 ^ L_ip)) →
      FinDist ((Fin (2 ^ L_ip) × (Fin (2 ^ L_ip) × {x // x ∈ A})) × {y // y ∈ B'}) := fun f =>
    (bindDist (FinDist.univUniform (α := Fin (2 ^ L_ip)))
      (fun u => (diracDist (f u)).prod (KX u (f u)))).prod (unifSub hB')
  have hQ_decomp : ∀ p, Q_unif.prob p = ∑ f, wF f * (Q_f f).prob p := by
    rintro ⟨⟨u, ⟨u', x⟩⟩, y⟩
    have hQf : ∀ f, (Q_f f).prob ((u, (u', x)), y) =
        ((FinDist.univUniform (α := Fin (2 ^ L_ip))).prob u * (unifSub hB').prob y) *
        ((if u' = f u then (1 : ℝ) else 0) * (KX u (f u)).prob x) := fun f => by
      simp only [Q_f, FinDist.prod, bindDist, diracDist]; ring
    simp_rw [hQf]
    have hpull : ∑ f : Fin (2 ^ L_ip) → Fin (2 ^ L_ip),
        wF f * (((FinDist.univUniform (α := Fin (2 ^ L_ip))).prob u * (unifSub hB').prob y) *
          ((if u' = f u then (1 : ℝ) else 0) * (KX u (f u)).prob x)) =
        ((FinDist.univUniform (α := Fin (2 ^ L_ip))).prob u * (unifSub hB').prob y) *
        ∑ f : Fin (2 ^ L_ip) → Fin (2 ^ L_ip),
          wF f * ((if u' = f u then (1 : ℝ) else 0) * (KX u (f u)).prob x) := by
      rw [mul_sum]; refine sum_congr rfl (fun f _ => by ring)
    rw [hpull, markov_kernel_convex_eval KV' u (fun v => (if u' = v then (1 : ℝ) else 0) * (KX u v).prob x)]
    rw [sum_eq_single u']
    · simp only [↓reduceIte, one_mul]; dsimp only [Q_unif, FinDist.prod, bindDist, K_V'X]; ring
    · intro v _ hv; simp [hv.symm]
    · intro hm; exact absurd (mem_univ u') hm
  have hwF_nn : ∀ f ∈ (Finset.univ : Finset _), 0 ≤ wF f := fun f _ => markov_kernel_weights_nonneg KV' f
  have hwF_sum : ∑ f, wF f = 1 := markov_kernel_weights_sum KV'
  let badCnt (f : Fin (2 ^ L_ip) → Fin (2 ^ L_ip)) : ℝ :=
    (((range (2 ^ L_ip)).filter fun u => ∀ hu : u < 2 ^ L_ip, ¬ isGoodPair u (f ⟨u, hu⟩).val).card : ℝ) /
      (2 : ℝ) ^ L_ip
  have hbad_avg : ∑ f, wF f * badCnt f =
      (bindDist (FinDist.univUniform (α := Fin (2 ^ L_ip))) KV').event (fun p => ¬ isGoodPair p.1.val p.2.val) := by
    have hbad_eq : ∀ f, badCnt f =
        ∑ u : Fin (2 ^ L_ip), (FinDist.univUniform (α := Fin (2 ^ L_ip))).prob u *
          (if ¬ isGoodPair u.val (f u).val then (1 : ℝ) else 0) := by
      intro f
      simp only [FinDist.univUniform, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_ite, mul_one, mul_zero, badCnt]
      rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv, one_div]
      congr 1
      have hcard : (Finset.univ.filter fun u : Fin (2 ^ L_ip) => ¬ isGoodPair u.val (f u).val).card =
          ((range (2 ^ L_ip)).filter fun u => ∀ hu : u < 2 ^ L_ip, ¬ isGoodPair u (f ⟨u, hu⟩).val).card := by
        refine card_bij (fun u _ => u.val)
          (fun u hu => mem_filter.mpr ⟨mem_range.mpr u.isLt, fun _ => (mem_filter.mp hu).2⟩)
          (fun u₁ _ u₂ _ h => Fin.ext h)
          (fun u hu => ⟨⟨u, mem_range.mp (mem_filter.mp hu).1⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2 _⟩, rfl⟩)
      exact_mod_cast hcard.symm
    simp_rw [hbad_eq, mul_sum]
    rw [sum_comm]
    have hinner : ∀ u : Fin (2 ^ L_ip),
        ∑ f : Fin (2 ^ L_ip) → Fin (2 ^ L_ip),
          wF f * ((FinDist.univUniform (α := Fin (2 ^ L_ip))).prob u * (if ¬ isGoodPair u.val (f u).val then (1 : ℝ) else 0)) =
        ∑ u' : Fin (2 ^ L_ip),
          if ¬ isGoodPair u.val u'.val then (FinDist.univUniform (α := Fin (2 ^ L_ip))).prob u * (KV' u).prob u' else 0 := by
      intro u
      have hpull : ∑ f : Fin (2 ^ L_ip) → Fin (2 ^ L_ip),
          wF f * ((FinDist.univUniform (α := Fin (2 ^ L_ip))).prob u * (if ¬ isGoodPair u.val (f u).val then (1 : ℝ) else 0)) =
          (FinDist.univUniform (α := Fin (2 ^ L_ip))).prob u *
          ∑ f : Fin (2 ^ L_ip) → Fin (2 ^ L_ip), wF f * (if ¬ isGoodPair u.val (f u).val then (1 : ℝ) else 0) := by
        rw [mul_sum]; refine sum_congr rfl (fun f _ => by ring)
      rw [hpull, markov_kernel_convex_eval KV' u (fun u' => if ¬ isGoodPair u.val u'.val then 1 else 0),
        mul_sum]
      refine sum_congr rfl (fun u' _ => by split_ifs <;> ring)
    simp_rw [hinner]
    simp only [FinDist.event, bindDist, sum_filter, Fintype.sum_prod_type]
  have hf_bound : ∀ f : Fin (2 ^ L_ip) → Fin (2 ^ L_ip),
      distToUnif (Q_f f) G_out ≤
      badCnt f +
      (2 : ℝ) ^ (-((L_ip / c_e1 : ℕ) : ℝ)) +
        (2 : ℝ) ^ (-((d / 100 : ℕ) : ℝ)) +
      (2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) +
      2 * (2 : ℝ) ^ (-((bfWidth (Nat.log 3 (m_s / 6)) / 10 : ℕ) : ℝ)) +
      (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ)) := fun f =>
    fixed_f_bound hA hB' D c_w c_out c_e1 c_e3 a_cb d L_ip m_ip m_s
      hD hN_lt hm_cb_ge hd hm_s hm_s_le hm_w_le hm_w_small hd_small
      condLen cond cb hsz_Lip hk_ip_eq hm_s_eq
      p₁ p₂ q₁ q₂ α α' y₁ y₁' hcond_lt hcond_sec hcb_lt hcb_sec
      hp hA_ent hq hB'_ent f
  have hconv_f := distToUnif_convex_le Finset.univ wF hwF_nn Q_unif Q_f hQ_decomp G_out
  set C_rem := (2 : ℝ) ^ (-((L_ip / c_e1 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((d / 100 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) +
    2 * (2 : ℝ) ^ (-((bfWidth (Nat.log 3 (m_s / 6)) / 10 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ))
  have hQ_bound : distToUnif Q_unif G_out ≤
      (2 : ℝ) ^ (-((d / 60 : ℕ) : ℝ)) + FinDist.tvd μV FinDist.univUniform + C_rem := by
    have h1 : ∑ f, wF f * distToUnif (Q_f f) G_out ≤ ∑ f, wF f * (badCnt f + C_rem) :=
      sum_le_sum (fun f hf => mul_le_mul_of_nonneg_left (by have := hf_bound f; dsimp only [C_rem]; linarith) (hwF_nn f hf))
    simp_rw [mul_add, sum_add_distrib, ← sum_mul] at h1
    rw [hbad_avg, hwF_sum, one_mul] at h1
    linarith
  linarith

private lemma eventually_add_one_le_pow_div (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ d : ℕ in atTop, d + 1 ≤ 2 ^ (d / K) := by
  rw [Filter.eventually_atTop]
  refine ⟨16 * K ^ 2 + 100 * K, fun d hd => ?_⟩
  set q := d / K
  have hq : 16 * K + 100 ≤ q := by
    have := Nat.div_le_div_right (c := K) hd
    have hmul : (16 * K ^ 2 + 100 * K) / K = 16 * K + 100 := by
      rw [show 16 * K ^ 2 + 100 * K = (16 * K + 100) * K by ring, Nat.mul_div_cancel _ (by omega)]
    omega
  have hd_le : d + 1 ≤ (q + 1) * K := by
    have h1 := Nat.div_add_mod d K
    have h2 : d % K < K := Nat.mod_lt d (by omega)
    dsimp only [q] at *
    rw [Nat.add_mul, one_mul, mul_comm K] at *; omega
  have hquad : ∀ m : ℕ, 16 ≤ m → m ^ 2 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith only [hk]
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ']
  have hq1_le : (q + 1) * K ≤ q ^ 2 := by nlinarith
  exact hd_le.trans (hq1_le.trans (hquad q (by omega)))

private lemma bip_avg_epsV_le {A B : Finset ℕ} (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (p₁ q₁ q₂ : ℕ → ℕ) (d : ℕ) (hd_10000 : 10000 ≤ d)
    (hp : ∀ x ∈ A, p₁ x < 2 ^ d) (hq : ∀ y ∈ B, q₁ y < 2 ^ d)
    (hA_ent : ∀ u, 2 ^ (9 * d / 10) * (A.filter fun x => p₁ x = u).card ≤ A.card)
    (hB_ent : ∀ v, 2 ^ (9 * d / 10) * (B.filter fun y => q₁ y = v).card ≤ B.card)
    (S : Finset ℕ) (hS_sub : S ⊆ range (2 ^ (2 * (((35 * d / 100) / bfWidth (Nat.log 3 (d / 120))) * bfWidth (Nat.log 3 (d / 120)))))) :
    let k_ip := Nat.log 3 (d / 120)
    let L_ip := bfWidth k_ip
    let m_ip := (35 * d / 100) / L_ip
    let M := m_ip * L_ip
    let yKey : ℕ → ℕ := fun y => (q₁ y % 2 ^ M) + (q₂ y % 2 ^ M) * 2 ^ M
    ∑ k ∈ S,
      (((B.filter fun y => yKey y = k).card : ℝ) / (B.card : ℝ)) *
        FinDist.tvd ((unifSub hA_ne).map (fun x => (⟨gf2IP k_ip m_ip (p₁ x.val) (k % 2 ^ M), gf2IP_lt k_ip m_ip _ _⟩ : Fin (2 ^ L_ip))))
          FinDist.univUniform ≤
      (2 : ℝ) ^ (-((d / 20 : ℕ) : ℝ)) := by
  classical
  intro k_ip L_ip m_ip M yKey
  let epsV : ℕ → ℝ := fun y₁ =>
    FinDist.tvd ((unifSub hA_ne).map (fun x => (⟨gf2IP k_ip m_ip (p₁ x.val) y₁, gf2IP_lt k_ip m_ip _ _⟩ : Fin (2 ^ L_ip))))
      FinDist.univUniform
  have hyKey_lt : ∀ y ∈ B, yKey y < 2 ^ (2 * M) := fun _ _ =>
    pair_pack_lt (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
  have hbip := bip_step_bound hA_ne hB_ne p₁ q₁ d hd_10000 hp hq hA_ent hB_ent
  have h1 : ∑ k ∈ S, (((B.filter fun y => yKey y = k).card : ℝ) / (B.card : ℝ)) * epsV (k % 2 ^ M) ≤
      ∑ k ∈ range (2 ^ (2 * M)),
        (((B.filter fun y => yKey y = k).card : ℝ) / (B.card : ℝ)) * epsV (k % 2 ^ M) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub
      (fun k _ _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (FinDist.tvd_nonneg _ _))
  refine h1.trans (le_trans (le_of_eq ?_) hbip)
  have hgroup : ∑ k ∈ range (2 ^ (2 * M)),
      (((B.filter fun y => yKey y = k).card : ℝ) / (B.card : ℝ)) * epsV (k % 2 ^ M) =
      ∑ y₁ : Fin (2 ^ M),
        (((B.filter fun y => q₁ y % 2 ^ M = y₁.val).card : ℝ) / (B.card : ℝ)) * epsV y₁.val := by
    have hLHS := sum_fiber_weight yKey (2 ^ (2 * M)) hyKey_lt (fun k => epsV (k % 2 ^ M))
      (fun y => epsV (q₁ y % 2 ^ M))
      (fun y _ => by dsimp only [yKey]; rw [Nat.add_mul_mod_self_right, Nat.mod_mod])
    have hRHS : ∑ y₁ : Fin (2 ^ M),
        (((B.filter fun y => q₁ y % 2 ^ M = y₁.val).card : ℝ) / (B.card : ℝ)) * epsV y₁.val =
        ∑ y ∈ B, (1 / (B.card : ℝ)) * epsV (q₁ y % 2 ^ M) := by
      rw [Fin.sum_univ_eq_sum_range (fun y₁ => (((B.filter fun y => q₁ y % 2 ^ M = y₁).card : ℝ) / (B.card : ℝ)) * epsV y₁)]
      exact sum_fiber_weight (fun y => q₁ y % 2 ^ M) (2 ^ M)
        (fun _ _ => Nat.mod_lt _ (by positivity)) epsV (fun y => epsV (q₁ y % 2 ^ M)) (fun _ _ => rfl)
    rw [hLHS, hRHS]
  rw [hgroup]
  unfold FinDist.tvd
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl (fun y₁ _ => ?_)
  have hy1_prob : ((unifSub hB_ne).map (fun y => (⟨q₁ y.val % 2 ^ M, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ M)))).prob y₁ =
      ((B.filter fun y => q₁ y % 2 ^ M = y₁.val).card : ℝ) / (B.card : ℝ) := by
    rw [map_unifSub_prob hB_ne (fun y => (⟨q₁ y % 2 ^ M, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ M))) y₁]
    congr 1; exact_mod_cast congrArg Finset.card (by ext y; simp [Fin.ext_iff] : (B.filter fun y => (⟨q₁ y % 2 ^ M, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ M)) = y₁) = B.filter fun y => q₁ y % 2 ^ M = y₁.val)
  have hgf2IP_mod' : ∀ x y : ℕ, gf2IP k_ip m_ip x y = gf2IP k_ip m_ip x (y % 2 ^ M) :=
    fun x y => gf2IP_mod_right k_ip m_ip x y
  let μJ := ((unifSub hA_ne).prod (unifSub hB_ne)).map (fun xy =>
    ((⟨q₁ xy.2.val % 2 ^ M, Nat.mod_lt _ (by positivity)⟩,
      ⟨gf2IP k_ip m_ip (p₁ xy.1.val) (q₁ xy.2.val), gf2IP_lt k_ip m_ip _ _⟩) : Fin (2 ^ M) × Fin (2 ^ L_ip)))
  let μM := ((unifSub hB_ne).map (fun y => (⟨q₁ y.val % 2 ^ M, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ M)))).prod
    (FinDist.univUniform (α := Fin (2 ^ L_ip)))
  let μA := (unifSub hA_ne).map (fun x => (⟨gf2IP k_ip m_ip (p₁ x.val) y₁.val, gf2IP_lt k_ip m_ip _ _⟩ : Fin (2 ^ L_ip)))
  have hpt : ∀ z : Fin (2 ^ L_ip),
      |μJ.prob (y₁, z) - μM.prob (y₁, z)| =
      (((B.filter fun y => q₁ y % 2 ^ M = y₁.val).card : ℝ) / (B.card : ℝ)) *
      |μA.prob z - (FinDist.univUniform (α := Fin (2 ^ L_ip))).prob z| := by
    intro z
    have hp1 : μJ.prob (y₁, z) = (((B.filter fun y => q₁ y % 2 ^ M = y₁.val).card : ℝ) / (B.card : ℝ)) * μA.prob z := by
      rw [← hy1_prob]
      simp only [μJ, μA, FinDist.map, FinDist.prod, sum_filter, Fintype.sum_prod_type]
      rw [sum_mul, sum_comm]
      refine sum_congr rfl (fun y _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun x _ => ?_)
      by_cases hy : (⟨q₁ y.val % 2 ^ M, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ M)) = y₁
      · have hyval : q₁ y.val % 2 ^ M = y₁.val := congrArg Fin.val hy
        have hip_eq : gf2IP k_ip m_ip (p₁ x.val) (q₁ y.val) = gf2IP k_ip m_ip (p₁ x.val) y₁.val := by
          rw [hgf2IP_mod', hyval]
        by_cases hx : (⟨gf2IP k_ip m_ip (p₁ x.val) y₁.val, gf2IP_lt k_ip m_ip _ _⟩ : Fin (2 ^ L_ip)) = z
        · rw [if_pos hy, if_pos hx, if_pos (Prod.ext hy (Fin.ext (hip_eq.trans (congrArg Fin.val hx))))]; ring
        · rw [if_pos hy, if_neg hx, mul_zero,
            if_neg (fun heq => hx (Fin.ext (hip_eq.symm.trans (congrArg (fun p : Fin (2 ^ M) × Fin (2 ^ L_ip) => p.2.val) heq))))]
      · rw [if_neg hy, zero_mul, if_neg (fun heq => hy (congrArg Prod.fst heq))]
    have hp2 : μM.prob (y₁, z) =
        (((B.filter fun y => q₁ y % 2 ^ M = y₁.val).card : ℝ) / (B.card : ℝ)) *
        (FinDist.univUniform (α := Fin (2 ^ L_ip))).prob z := by
      simp only [μM, FinDist.prod, hy1_prob]
    rw [hp1, hp2, ← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hsum_z : ∑ z : Fin (2 ^ L_ip), |μJ.prob (y₁, z) - μM.prob (y₁, z)| =
      (((B.filter fun y => q₁ y % 2 ^ M = y₁.val).card : ℝ) / (B.card : ℝ)) *
      ∑ z : Fin (2 ^ L_ip), |μA.prob z - (FinDist.univUniform (α := Fin (2 ^ L_ip))).prob z| := by
    rw [mul_sum]; exact sum_congr rfl (fun z _ => hpt z)
  change _ = (1 / 2 : ℝ) * ∑ z : Fin (2 ^ L_ip), |μJ.prob (y₁, z) - μM.prob (y₁, z)|
  rw [hsum_z]; dsimp only [μA, epsV, FinDist.tvd]; ring

theorem alg2_from_components
    (hCond :
      ∃ D c_a c_m c_e : ℕ, 1 ≤ D ∧ 1 ≤ c_a ∧ 1 ≤ c_m ∧ 1 ≤ c_e ∧
        ∃ (condLen : ℕ → ℕ) (cond : ℕ × ℕ × ℕ × ℕ → ℕ),
          IsPolyTime condLen ∧ IsPolyTime cond ∧
          ∀ᶠ n : ℕ in atTop,
            let m := (condLen (2 ^ n)).size - 1
            (n / c_m ≤ m ∧ m ≤ n) ∧
            (∀ x < 2 ^ n, ∀ α < 2 ^ (n / c_a), ∀ j < D, cond (2 ^ n, x, α, j) < 2 ^ m) ∧
            ∀ (α α' : ℕ), α < 2 ^ (n / c_a) → α' < 2 ^ (n / c_a) → α ≠ α' →
              ∀ (f : ℕ → ℕ), (∀ x < 2 ^ n, f x < 2 ^ n) →
                ∃ (Q : Finset ℕ) (S : ℕ → Finset ℕ) (r : ℕ → Fin D) (s' : ℕ → ℕ),
                  (∀ q ∈ Q, S q ⊆ range (2 ^ n)) ∧
                  (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Disjoint (S a) (S b)) ∧
                  2 ^ (n / c_e) * (range (2 ^ n) \ Q.biUnion S).card ≤ 2 ^ n ∧
                  ∀ q ∈ Q,
                    (∀ x ∈ S q, cond (2 ^ n, f x, α', (r q).val) = s' q) ∧
                    ∀ s, 2 ^ (98 * m / 100) * ((S q).filter fun x => cond (2 ^ n, x, α, (r q).val) = s).card ≤ (S q).card)
    (hCGL : ∀ (t a c_y : ℕ), 1 ≤ a → 1 ≤ c_y →
      ∃ c_out c_e : ℕ, 1 ≤ c_out ∧ 1 ≤ c_e ∧
        ∃ cb : ℕ × ℕ × ℕ × ℕ → ℕ, IsPolyTime cb ∧
          ∀ᶠ d : ℕ in atTop,
            let m := d / c_out
            let m_y := d / c_y
            (∀ x < 2 ^ d, ∀ y < 2 ^ m_y, ∀ adv < 2 ^ a, cb (2 ^ d, x, y, adv) < 2 ^ m) ∧
            ∀ (μ : ℕ → ℝ),
              (∀ x < 2 ^ d, 0 ≤ μ x ∧ (2 : ℝ) ^ (82 * d / 100) * μ x ≤ 1) →
              ∑ x ∈ range (2 ^ d), μ x = 1 →
              ∀ (adv₀ : ℕ) (adv : Fin t → ℕ), adv₀ < 2 ^ a → (∀ j, adv j < 2 ^ a ∧ adv j ≠ adv₀) →
              ∀ (g : Fin t → ℕ → ℕ) (f : Fin t → ℕ → ℕ),
                (∀ j x, x < 2 ^ d → g j x < 2 ^ d) →
                (∀ j y, y < 2 ^ m_y → f j y < 2 ^ m_y) →
                ∑ y ∈ range (2 ^ m_y), ∑ zT : Fin t → Fin (2 ^ m), ∑ z ∈ range (2 ^ m),
                  |(∑ x ∈ (range (2 ^ d)).filter (fun x =>
                      cb (2 ^ d, x, y, adv₀) = z ∧ ∀ j, cb (2 ^ d, g j x, f j y, adv j) = (zT j).val), μ x) -
                   (∑ x ∈ (range (2 ^ d)).filter (fun x =>
                      ∀ j, cb (2 ^ d, g j x, f j y, adv j) = (zT j).val), μ x) / (2 : ℝ) ^ m|
                ≤ 2 * (2 : ℝ) ^ m_y / (2 : ℝ) ^ (d / c_e)) :
    ∃ c_a c_m c_e : ℕ, 1 ≤ c_a ∧ 1 ≤ c_m ∧ 1 ≤ c_e ∧
      ∃ acb : ℕ × ℕ × ℕ × ℕ → ℕ, IsPolyTime acb ∧
        ∀ᶠ d : ℕ in atTop,
          let a := d / c_a
          let m := d / c_m
          (∀ x < 2 ^ d, ∀ y < 2 ^ d, ∀ α < 2 ^ a, acb (2 ^ d, x, y, α) < 2 ^ m) ∧
          ∀ (α α' : ℕ), α < 2 ^ a → α' < 2 ^ a → α ≠ α' →
            ∀ (A B : Finset ℕ) (p₁ p₂ q₁ q₂ : ℕ → ℕ),
              (∀ x ∈ A, p₁ x < 2 ^ d ∧ p₂ x < 2 ^ d) →
              (∀ y ∈ B, q₁ y < 2 ^ d ∧ q₂ y < 2 ^ d) →
              (∀ u, 2 ^ (9 * d / 10) * (A.filter fun x => p₁ x = u).card ≤ A.card) →
              (∀ v, 2 ^ (9 * d / 10) * (B.filter fun y => q₁ y = v).card ≤ B.card) →
              2 ^ (d / c_e) * ∑ y ∈ B, ∑ w' ∈ range (2 ^ m), ∑ w ∈ range (2 ^ m),
                Int.natAbs
                  (((2 ^ m : ℤ) * ((A.filter fun x =>
                      acb (2 ^ d, p₁ x, q₁ y, α) = w ∧
                      acb (2 ^ d, p₂ x, q₂ y, α') = w').card : ℤ)) -
                   ((A.filter fun x => acb (2 ^ d, p₂ x, q₂ y, α') = w').card : ℤ))
                ≤ 2 * A.card * B.card * 2 ^ m := by
  classical
  obtain ⟨D, c_a1, c_m1, c_e1, hD, hca1, hcm1, hce1, condLen, cond, hcondL_pt, hcond_pt, hev_cond⟩ := hCond
  let c_w : ℕ := 10000 * c_m1
  have hcw : 1 ≤ c_w := by dsimp only [c_w]; nlinarith
  let a_cb : ℕ := Nat.clog 2 D + 1
  have ha_cb : 1 ≤ a_cb := by omega
  have h7D_lt : D < 2 ^ a_cb := by
    have h1 : D ≤ 2 ^ Nat.clog 2 D := Nat.le_pow_clog (by decide : 1 < 2) D
    dsimp only [a_cb]; rw [pow_succ]; omega
  obtain ⟨c_out, c_e3, hcout, hce3, cb, hcb_pt, hev_cb⟩ := hCGL (2 * (D - 1)) a_cb c_w ha_cb hcw
  let c_a : ℕ := 200 * c_a1
  let c_m : ℕ := c_out + 100
  let C_base : ℕ := 200 * c_e1 + 20000 * c_m1 + 2 * c_e3 + 200
  let c_e : ℕ := 2 * C_base
  refine ⟨c_a, c_m, c_e, by dsimp only [c_a]; nlinarith, by omega, by dsimp only [c_e, C_base]; omega,
    acbFn D c_w c_out condLen cond cb,
    acbFn_isPolyTime D c_w c_out condLen cond cb hcondL_pt hcond_pt hcb_pt, ?_⟩
  rw [Filter.eventually_atTop] at hev_cond hev_cb
  obtain ⟨N_adv, hN_adv⟩ := hev_cond
  obtain ⟨N_cb, hN_cb⟩ := hev_cb
  have hev_pow := eventually_add_one_le_pow_div (20000 * c_m1) (by nlinarith)
  rw [Filter.eventually_atTop] at hev_pow
  obtain ⟨N_pow, hN_pow⟩ := hev_pow
  rw [Filter.eventually_atTop]
  refine ⟨max (max N_cb N_pow) (200 * (N_adv + 1) + 200000 * c_m1 + 20 * C_base + 100000),
    fun d hd => ?_⟩
  have hd_cb : N_cb ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have hd_pow : N_pow ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  have hd_big : 200 * (N_adv + 1) + 200000 * c_m1 + 20 * C_base + 100000 ≤ d :=
    (le_max_right _ _).trans hd
  have hd_10000 : 10000 ≤ d := by omega
  set k_ip := Nat.log 3 (d / 120)
  set L_ip := bfWidth k_ip
  set m_ip := (35 * d / 100) / L_ip
  have hLip_ub : L_ip ≤ d / 60 := by
    have h1 : 3 ^ k_ip ≤ d / 120 := Nat.pow_log_le_self 3 (by omega)
    dsimp only [L_ip, bfWidth]; omega
  have hLip_lb : d / 190 ≤ L_ip := by
    have h1 : d / 120 < 3 ^ (k_ip + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (d / 120)
    rw [pow_succ'] at h1
    dsimp only [L_ip, bfWidth]; omega
  have hLip_adv : N_adv ≤ L_ip := by
    have h1 : 200 * (N_adv + 1) ≤ d := by omega
    have h2 : N_adv + 1 ≤ d / 190 := by omega
    omega
  obtain ⟨⟨hm_s_lb, hm_s_ub⟩, hcond_bd, hcond_sec_full⟩ := hN_adv L_ip hLip_adv
  set m_s := (condLen (2 ^ L_ip)).size - 1
  have hm_s_min : min m_s L_ip = m_s := min_eq_left hm_s_ub
  have hm_s_lb_d : d / (200 * c_m1) ≤ m_s := by
    have h1 : d / 190 / c_m1 ≤ m_s := (Nat.div_le_div_right hLip_lb).trans hm_s_lb
    rw [Nat.div_div_eq_div_mul] at h1
    have h2 : d / (200 * c_m1) ≤ d / (190 * c_m1) :=
      Nat.div_le_div_left (by nlinarith only [hcm1]) (by nlinarith only [hcm1])
    exact h2.trans h1
  have hm_s_1000 : 1000 ≤ m_s := by
    have h1 : 200000 * c_m1 ≤ d := by omega
    have hpos200 : 0 < 200 * c_m1 := Nat.mul_pos (by omega) hcm1
    have h2 : 1000 ≤ d / (200 * c_m1) := by
      rw [Nat.le_div_iff_mul_le hpos200]; linarith
    omega
  have hm_s_le_d3 : 3 * m_s ≤ d := by
    have : m_s ≤ d / 60 := hm_s_ub.trans hLip_ub
    omega
  set k_w := Nat.log 3 (m_s / 6)
  set L_w := bfWidth k_w
  have hLw_lb_ms : m_s / 10 ≤ L_w := by
    have h1 : m_s / 6 < 3 ^ (k_w + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (m_s / 6)
    rw [pow_succ'] at h1; dsimp only [L_w, bfWidth]; omega
  have hLw_lb_d : d / (2000 * c_m1) ≤ L_w := by
    have h1 : d / (200 * c_m1) / 10 ≤ L_w := (Nat.div_le_div_right hm_s_lb_d).trans hLw_lb_ms
    rw [Nat.div_div_eq_div_mul] at h1
    have heq : 200 * c_m1 * 10 = 2000 * c_m1 := by ring
    rwa [heq] at h1
  have hLw10_lb : d / (20000 * c_m1) ≤ L_w / 10 := by
    have h1 := Nat.div_le_div_right (c := 10) hLw_lb_d
    rw [Nat.div_div_eq_div_mul] at h1
    have heq : 2000 * c_m1 * 10 = 20000 * c_m1 := by ring
    rwa [heq] at h1
  have hm_w_le : 5 * (d / c_w) ≤ L_w := by
    have h1 : 5 * (d / (10000 * c_m1)) ≤ d / (2000 * c_m1) := by
      have hmul : 5 * (d / (10000 * c_m1)) * (2000 * c_m1) ≤ d := by
        calc 5 * (d / (10000 * c_m1)) * (2000 * c_m1)
            = (d / (10000 * c_m1)) * (10000 * c_m1) := by ring
          _ ≤ d := Nat.div_mul_le_self d _
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) hcm1)).mpr hmul
    exact h1.trans hLw_lb_d
  have hm_w_small : d / c_w + d / 100 ≤ 2 * d / 100 := by
    have h1 : d / c_w ≤ d / 10000 :=
      Nat.div_le_div_left (by dsimp only [c_w]; nlinarith only [hcm1]) (by omega)
    omega
  have hd_small : d + 1 ≤ 2 ^ (L_w / 10) :=
    (hN_pow d hd_pow).trans (Nat.pow_le_pow_right (by decide) hLw10_lb)
  obtain ⟨hcb_bd, hcb_sec_full⟩ := hN_cb d hd_cb
  have hsz_d : (2 ^ d).size - 1 = d := by rw [Nat.size_pow]; omega
  refine ⟨fun x _ y _ α _ => acbFn_lt D c_w c_out condLen cond cb d x y α, ?_⟩
  intro α α' hα hα' hne A B p₁ p₂ q₁ q₂ hp hq hA_ent hB_ent
  by_cases hA_ne : A.Nonempty
  swap
  · simp only [not_nonempty_iff_eq_empty] at hA_ne; subst hA_ne; simp
  by_cases hB_ne : B.Nonempty
  swap
  · simp only [not_nonempty_iff_eq_empty] at hB_ne; subst hB_ne; simp
  have ha_le : d / c_a ≤ L_ip / c_a1 := by
    have h1 : d / (200 * c_a1) ≤ d / (190 * c_a1) :=
      Nat.div_le_div_left (by nlinarith only [hca1]) (Nat.mul_pos (by omega) hca1)
    have h2 : d / (190 * c_a1) = (d / 190) / c_a1 := (Nat.div_div_eq_div_mul d 190 c_a1).symm
    exact h1.trans (h2 ▸ Nat.div_le_div_right hLip_lb)
  have hα1 : α < 2 ^ (L_ip / c_a1) := lt_of_lt_of_le hα (Nat.pow_le_pow_right (by decide) ha_le)
  have hα'1 : α' < 2 ^ (L_ip / c_a1) := lt_of_lt_of_le hα' (Nat.pow_le_pow_right (by decide) ha_le)
  apply target_H1_of_distToUnif hA_ne hB_ne d (d / c_m) c_e
    (acbFn D c_w c_out condLen cond cb) p₁ p₂ q₁ q₂ α α'
    (fun x _ y _ => acbFn_lt D c_w c_out condLen cond cb d _ _ _)
    (fun x _ y _ => acbFn_lt D c_w c_out condLen cond cb d _ _ _)
  set M := m_ip * L_ip
  have hM_le : M ≤ 35 * d / 100 := Nat.div_mul_le_self _ _
  let yKey : ℕ → ℕ := fun y => (q₁ y % 2 ^ M) + (q₂ y % 2 ^ M) * 2 ^ M
  have hyKey_lt : ∀ y ∈ B, yKey y < 2 ^ (2 * M) := fun _ _ =>
    pair_pack_lt (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
  let Z_f : ℕ → ℕ → Fin (2 ^ (d / c_m)) := fun x y =>
    ⟨acbFn D c_w c_out condLen cond cb (2 ^ d, p₁ x, q₁ y, α),
      acbFn_lt D c_w c_out condLen cond cb d _ _ _⟩
  let Z'_f : ℕ → ℕ → Fin (2 ^ (d / c_m)) := fun x y =>
    ⟨acbFn D c_w c_out condLen cond cb (2 ^ d, p₂ x, q₂ y, α'),
      acbFn_lt D c_w c_out condLen cond cb d _ _ _⟩
  have hpart_B := distToUnif_partition_right hA_ne hB_ne yKey (range (2 ^ (2 * M)))
    (fun y hy => mem_range.mpr (hyKey_lt y hy)) Z'_f Z_f
  refine hpart_B.trans ?_
  let isBadK (k : ℕ) : Prop := 2 ^ (75 * d / 100) * (B.filter fun y => yKey y = k).card < B.card
  rw [← sum_filter_add_sum_filter_not (range (2 ^ (2 * M))) isBadK]
  have hbad_B : ∑ k ∈ (range (2 ^ (2 * M))).filter isBadK,
      (if hk : (B.filter fun y => yKey y = k).Nonempty then
        (((B.filter fun y => yKey y = k).card : ℝ) / (B.card : ℝ)) *
          distToUnif ((unifSub hA_ne).prod (unifSub hk))
            (fun xy => ((xy.2, Z'_f xy.1.val xy.2.val), Z_f xy.1.val xy.2.val))
      else 0) ≤ (2 : ℝ) ^ (-((5 * d / 100 : ℕ) : ℝ)) := by
    refine (sum_le_sum fun k _ => ?_).trans (slice_bad_frac_le hB_ne yKey (2 * M) (5 * d / 100) (75 * d / 100) hyKey_lt (by omega))
    have hnn : 0 ≤ ((B.filter fun y => yKey y = k).card : ℝ) / (B.card : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    split_ifs with hk
    · nlinarith only [distToUnif_le_one ((unifSub hA_ne).prod (unifSub hk)) (fun xy => ((xy.2, Z'_f xy.1.val xy.2.val), Z_f xy.1.val xy.2.val)), hnn]
    · exact hnn
  let epsV : ℕ → ℝ := fun y₁ =>
    FinDist.tvd ((unifSub hA_ne).map (fun x => (⟨gf2IP k_ip m_ip (p₁ x.val) y₁, gf2IP_lt k_ip m_ip _ _⟩ : Fin (2 ^ L_ip))))
      FinDist.univUniform
  set C_y1 := (2 : ℝ) ^ (-((d / 60 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((L_ip / c_e1 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((d / 100 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((2 * d / 100 : ℕ) : ℝ)) +
    2 * (2 : ℝ) ^ (-((L_w / 10 : ℕ) : ℝ)) +
    (2 : ℝ) ^ (-((d / c_e3 : ℕ) : ℝ))
  have hgood_k_each : ∀ k ∈ (range (2 ^ (2 * M))).filter (fun k => ¬ isBadK k),
      (if hk : (B.filter fun y => yKey y = k).Nonempty then
        (((B.filter fun y => yKey y = k).card : ℝ) / (B.card : ℝ)) *
          distToUnif ((unifSub hA_ne).prod (unifSub hk))
            (fun xy => ((xy.2, Z'_f xy.1.val xy.2.val), Z_f xy.1.val xy.2.val))
      else 0) ≤
      (((B.filter fun y => yKey y = k).card : ℝ) / (B.card : ℝ)) * (3 * epsV (k % 2 ^ M) + C_y1) := by
    intro k hk_mem
    have hgood_k : B.card ≤ 2 ^ (75 * d / 100) * (B.filter fun y => yKey y = k).card :=
      not_lt.mp (mem_filter.mp hk_mem).2
    split_ifs with hk
    · refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      set B' := B.filter fun y => yKey y = k
      have hB'_ent := filter_minEntropy_drop (filter_subset _ _) hB_ent hgood_k (by omega : 15 * d / 100 + 75 * d / 100 ≤ 9 * d / 10)
      have hB'_y1 : ∀ y ∈ B', q₁ y % 2 ^ M = k % 2 ^ M ∧ q₂ y % 2 ^ M = k / 2 ^ M := by
        intro y hy
        have hky : yKey y = k := (mem_filter.mp hy).2
        have h1 := congrArg (· % 2 ^ M) hky
        have h2 := congrArg (· / 2 ^ M) hky
        dsimp only [yKey] at h1 h2
        rw [Nat.add_mul_mod_self_right, Nat.mod_mod] at h1
        rw [Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add] at h2
        exact ⟨h1, h2⟩
      have hfy := fixed_y1_bound hA_ne hk D c_w c_out c_e1 c_e3 a_cb d L_ip m_ip m_s
        hD h7D_lt (Nat.div_le_div_left (by omega) hcout) hd_10000 hLip_ub hm_s_1000 hm_s_le_d3
        hm_w_le hm_w_small hd_small
        condLen cond cb hsz_d rfl rfl hm_s_min
        p₁ p₂ q₁ q₂ α α' (k % 2 ^ M) (k / 2 ^ M)
        (fun x hx j hj => hcond_bd x hx α hα1 j hj)
        (hcond_sec_full α α' hα1 hα'1 hne) hcb_bd hcb_sec_full
        hp hA_ent (fun y hy => hq y (mem_filter.mp hy).1) hB'_ent hB'_y1
      dsimp only [Z_f, Z'_f, epsV, C_y1, L_w, k_w] at hfy ⊢
      linarith
    · refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (add_nonneg ?_ ?_)
      · exact mul_nonneg (by norm_num) (FinDist.tvd_nonneg _ _)
      · dsimp only [C_y1]; positivity
  have hepsV_avg : ∑ k ∈ (range (2 ^ (2 * M))).filter (fun k => ¬ isBadK k),
      (((B.filter fun y => yKey y = k).card : ℝ) / (B.card : ℝ)) * epsV (k % 2 ^ M) ≤
      (2 : ℝ) ^ (-((d / 20 : ℕ) : ℝ)) :=
    bip_avg_epsV_le hA_ne hB_ne p₁ q₁ q₂ d hd_10000
      (fun x hx => (hp x hx).1) (fun y hy => (hq y hy).1) hA_ent hB_ent
      ((range (2 ^ (2 * M))).filter (fun k => ¬ isBadK k)) (filter_subset _ _)
  have hgood_B : ∑ k ∈ (range (2 ^ (2 * M))).filter (fun k => ¬ isBadK k),
      (if hk : (B.filter fun y => yKey y = k).Nonempty then
        (((B.filter fun y => yKey y = k).card : ℝ) / (B.card : ℝ)) *
          distToUnif ((unifSub hA_ne).prod (unifSub hk))
            (fun xy => ((xy.2, Z'_f xy.1.val xy.2.val), Z_f xy.1.val xy.2.val))
      else 0) ≤ 3 * (2 : ℝ) ^ (-((d / 20 : ℕ) : ℝ)) + C_y1 := by
    have h1 := sum_le_sum hgood_k_each
    simp_rw [mul_add, sum_add_distrib] at h1
    have h2 : ∑ k ∈ (range (2 ^ (2 * M))).filter (fun k => ¬ isBadK k),
        (((B.filter fun y => yKey y = k).card : ℝ) / (B.card : ℝ)) * (3 * epsV (k % 2 ^ M)) =
        3 * ∑ k ∈ (range (2 ^ (2 * M))).filter (fun k => ¬ isBadK k),
          (((B.filter fun y => yKey y = k).card : ℝ) / (B.card : ℝ)) * epsV (k % 2 ^ M) := by
      rw [mul_sum]; refine sum_congr rfl (fun k _ => by ring)
    have h3 := filter_frac_sum_le_one hB_ne yKey ((range (2 ^ (2 * M))).filter (fun k => ¬ isBadK k))
    have hCy1_nn : 0 ≤ C_y1 := by dsimp only [C_y1]; positivity
    rw [h2, ← sum_mul] at h1
    nlinarith only [h1, h3, hCy1_nn, hepsV_avg]
  have hdom : ∀ E : ℕ, d / C_base ≤ E → (2 : ℝ) ^ (-(E : ℝ)) ≤ (2 : ℝ) ^ (-((d / C_base : ℕ) : ℝ)) := by
    intro E hE
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hr : ((d / C_base : ℕ) : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
    linarith
  have hCB_pos : 0 < C_base := by dsimp only [C_base]; omega
  have hdiv : ∀ k, 0 < k → k ≤ C_base → d / C_base ≤ d / k := fun k hk hle => Nat.div_le_div_left hle hk
  have hE2 : d / C_base ≤ d / 20 := hdiv 20 (by omega) (by dsimp only [C_base]; omega)
  have hE1 : d / C_base ≤ 5 * d / 100 := by omega
  have hE3 : d / C_base ≤ d / 60 := hdiv 60 (by omega) (by dsimp only [C_base]; omega)
  have hE4 : d / C_base ≤ L_ip / c_e1 := by
    have h1 : d / C_base ≤ d / (190 * c_e1) := hdiv _ (Nat.mul_pos (by omega) hce1) (by dsimp only [C_base]; omega)
    rw [← Nat.div_div_eq_div_mul] at h1; exact h1.trans (Nat.div_le_div_right hLip_lb)
  have hE6 : d / C_base ≤ d / 100 := hdiv 100 (by omega) (by dsimp only [C_base]; omega)
  have hE7 : d / C_base ≤ 2 * d / 100 := by omega
  have hE8 : d / C_base ≤ L_w / 10 := (hdiv _ (Nat.mul_pos (by omega) hcm1) (by dsimp only [C_base]; omega)).trans hLw10_lb
  have hE9 : d / C_base ≤ d / c_e3 := hdiv c_e3 (by omega) (by dsimp only [C_base]; omega)
  have htot12 : (2 : ℝ) ^ (-((5 * d / 100 : ℕ) : ℝ)) + (3 * (2 : ℝ) ^ (-((d / 20 : ℕ) : ℝ)) + C_y1) ≤
      12 * (2 : ℝ) ^ (-((d / C_base : ℕ) : ℝ)) := by
    dsimp only [C_y1]
    have t1 := hdom _ hE1; have t2 := hdom _ hE2; have t3 := hdom _ hE3
    have t4 := hdom _ hE4; have t6 := hdom _ hE6
    have t7 := hdom _ hE7; have t8 := hdom _ hE8; have t9 := hdom _ hE9
    have hnn := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((d / C_base : ℕ) : ℝ))
    linarith
  have h12_le : 12 * (2 : ℝ) ^ (-((d / C_base : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-((d / c_e : ℕ) : ℝ)) := by
    have h12 : (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
    have hstep : 12 * (2 : ℝ) ^ (-((d / C_base : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ ((4 : ℝ) + -((d / C_base : ℕ) : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg (by norm_num) _)
    refine hstep.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hdiff : d / c_e + 4 ≤ d / C_base := by
      have h1 : 20 * C_base ≤ d := by omega
      have h2 : 20 ≤ d / C_base := (Nat.le_div_iff_mul_le hCB_pos).mpr (by linarith)
      have h3 : d / c_e = (d / C_base) / 2 := by
        dsimp only [c_e]; rw [mul_comm, ← Nat.div_div_eq_div_mul]
      omega
    have hr : ((d / c_e + 4 : ℕ) : ℝ) ≤ ((d / C_base : ℕ) : ℝ) := by exact_mod_cast hdiff
    push_cast at hr; linarith
  linarith

end Assembly

end LeafDAlg2

end Mod_Alg2

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 :=
  fun h1 h2 => LeafDAlg2.alg2_from_components h1 h2
