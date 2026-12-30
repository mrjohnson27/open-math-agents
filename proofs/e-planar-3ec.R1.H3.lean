import OMAReductions.R_e_planar_3ec_R1
import Mathlib

-- Step e-planar-3ec.R1.H3
-- Credit: @Qwert-ly
-- Adapted for a one-bit decider from the following upstream proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/e-telephone-broadcast-approx.R1.H3.lean
-- Original credits and sources for e-telephone-broadcast-approx.R1.H3 follow.
-- Credit: @charlesbreeze
-- Credit: @nlhoahiep for the statement, @csjune for model checks.
-- Credit: @thatoneguy006 for the split and the transducer formulation.
-- Source: https://lefttosolve.com/r/187180#reductions/e-telephone-broadcast-approx.R1.lean
-- Source: https://lefttosolve.com/p/e-telephone-broadcast-approx
-- Source: M. Elkin and G. Kortsarz, Sublogarithmic approximation for telephone multicast,
-- J. Comput. System Sci. 72 (2006). TCS500 catalogue https://vaclavrozhon.github.io/TCS500/
-- Source: https://doi.org/10.4230/LIPIcs.ICALP.2025.10
-- Credit: Pim Spelier and Daan van Gent for Mathlib's bundled machine interface.
-- Source: https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Computability/TuringMachine/Computable.lean
-- Credit: GPT-6 for the shared-stack construction, simulation proof and cost analysis.

namespace OMA.Planar3ECCompose

open Turing Turing.TM2 StateTransition
open Function (update)

noncomputable section
open Classical

/- A single output stack of the first computation becomes the input stack of
the second computation. The encodings need not agree on the names of letters.
Both simulations store an idle register at its own machine's initial value. -/

structure Port (A : FinTM2) {I : Type} (G : I → Type) (L V : Type) where
  addr : A.K → I
  inj : Function.Injective addr
  letters : ∀ k, A.Γ k ≃ G (addr k)
  lab : A.Λ → L
  done : Option L
  put : A.σ → V
  get : V → A.σ
  read_put : ∀ v, get (put v) = v

section
variable {A : FinTM2} {I L V : Type} {G : I → Type} [DecidableEq I]
variable (p : Port A G L V)

def Port.tapes (s : ∀ k, List (A.Γ k)) (j : I) : List (G j) := by
  classical
  exact if h : ∃ k, p.addr k = j then
    h.choose_spec ▸ (s h.choose).map (p.letters h.choose)
  else []

omit [DecidableEq I] in
theorem Port.at_addr (s : ∀ k, List (A.Γ k)) (k : A.K) :
    p.tapes s (p.addr k) = (s k).map (p.letters k) := by
  let h : ∃ i, p.addr i = p.addr k := ⟨k,rfl⟩
  unfold tapes
  rw [dif_pos h]
  have aux (i : A.K) (e : p.addr i = p.addr k) :
      (e ▸ (s i).map (p.letters i) : List (G (p.addr k))) = (s k).map (p.letters k) := by
    have hi := p.inj e
    subst i
    rfl
  exact aux h.choose h.choose_spec

omit [DecidableEq I] in
theorem Port.blank (s : ∀ k, List (A.Γ k)) (j : I)
    (h : ¬ ∃ k, p.addr k = j) : p.tapes s j = [] := by
  simp [tapes, h]

theorem Port.write (s : ∀ k, List (A.Γ k)) (k : A.K) (w : List (A.Γ k)) :
    p.tapes (update s k w) = update (p.tapes s) (p.addr k) (w.map (p.letters k)) := by
  funext j
  by_cases h : ∃ i, p.addr i = j
  · obtain ⟨i,rfl⟩ := h
    by_cases e : i = k
    · subst i
      simp only [at_addr, Function.update_self]
    · rw [Function.update_of_ne (p.inj.ne e), at_addr, at_addr, Function.update_of_ne e]
  · have e : j ≠ p.addr k := fun he => h ⟨k,he.symm⟩
    rw [Function.update_of_ne e, blank _ _ _ h, blank _ _ _ h]

def single {K : Type} (D : K → Type) [DecidableEq K]
    (k : K) (x : List (D k)) : ∀ i, List (D i) :=
  update (fun _ => []) k x

theorem Port.solo (k : A.K) (w : List (A.Γ k)) :
    p.tapes (single A.Γ k w) = single G (p.addr k) (w.map (p.letters k)) := by
  unfold single
  rw [p.write]
  have h : p.tapes (fun _ => []) = fun _ => [] := by
    funext j
    by_cases hj : ∃ i, p.addr i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [at_addr]
      rfl
    · exact p.blank _ _ hj
  rw [h]

def Port.lab' : Option A.Λ → Option L
  | none => p.done
  | some l => some (p.lab l)

def Port.cfg (c : A.Cfg) : Cfg G L V :=
  ⟨p.lab' c.l, p.put c.var, p.tapes c.stk⟩

def Port.lift (p : Port A G L V) : Stmt A.Γ A.Λ A.σ → Stmt G L V
  | .push k f q => .push (p.addr k) (fun v => p.letters k (f (p.get v))) (p.lift q)
  | .peek k f q => .peek (p.addr k)
      (fun v w => p.put (f (p.get v) (w.map (p.letters k).symm))) (p.lift q)
  | .pop k f q => .pop (p.addr k)
      (fun v w => p.put (f (p.get v) (w.map (p.letters k).symm))) (p.lift q)
  | .load f q => .load (fun v => p.put (f (p.get v))) (p.lift q)
  | .branch f q r => .branch (fun v => f (p.get v)) (p.lift q) (p.lift r)
  | .goto f => .goto (fun v => p.lab (f (p.get v)))
  | .halt => match p.done with
    | none => .halt
    | some l => .goto (fun _ => l)

theorem unmapHead {X Y : Type} (e : X ≃ Y) (xs : List X) :
    (xs.map e).head?.map e.symm = xs.head? := by
  cases xs <;> simp

theorem Port.sim (q : Stmt A.Γ A.Λ A.σ) (v : A.σ) (s : ∀ k, List (A.Γ k)) :
    stepAux (p.lift q) (p.put v) (p.tapes s) = p.cfg (stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
    simp only [lift, stepAux, read_put, at_addr]
    rw [← ih, p.write, List.map_cons]
  | peek k f q ih =>
    simp only [lift, stepAux, read_put, at_addr, unmapHead, ih]
  | pop k f q ih =>
    simp only [lift, stepAux, read_put, at_addr, unmapHead]
    rw [← ih, p.write, List.map_tail]
  | load f q ih => simp only [lift, stepAux, read_put, ih]
  | branch f q r ih ir =>
    simp only [lift, stepAux, read_put]
    cases f v <;> simp only [cond_false, cond_true, ih, ir]
  | goto f => simp [lift, cfg, lab', read_put]
  | halt =>
    cases h : p.done <;> simp [lift, h, cfg, lab']

def run {X : Type} (F : X → Option X) (n : ℕ) (x : X) : Option X :=
  (fun a : Option X => a.bind F)^[n] (some x)

theorem succ_run {X : Type} (F : X → Option X) (n : ℕ) (x : X) :
    run F (n+1) x = (run F n x).bind F := by
  unfold run
  rw [Function.iterate_succ_apply']

theorem Port.simRun (P : L → Stmt G L V)
    (hP : ∀ l, P (p.lab l) = p.lift (A.m l)) (n : ℕ) (c d : A.Cfg)
    (h : run A.step n c = some d) :
    run (step P) n (p.cfg c) = some (p.cfg d) := by
  induction n generalizing d with
  | zero =>
    change some c = some d at h
    rw [← Option.some.inj h]
    rfl
  | succ n ih =>
    rw [succ_run] at h ⊢
    cases ha : run A.step n c with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h
      rw [ih a ha]
      rcases a with ⟨_ | l,v,s⟩
      · cases h
      · change some (stepAux (A.m l) v s) = some d at h
        rw [← Option.some.inj h]
        change some (stepAux (P (p.lab l)) (p.put v) (p.tapes s)) = _
        rw [hP, p.sim]

end

/- A TM2 instruction may contain several pushes in one step. Count all
pushes on the longest branch, then maximize over the finite program. -/

section
variable {A : FinTM2} {I L V : Type} {G : I → Type} [DecidableEq I]

def cap : Stmt G L V → ℕ
  | .push _ _ q => cap q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => cap q
  | .branch _ q r => max (cap q) (cap r)
  | .goto _ | .halt => 0

theorem cap_bound (q : Stmt G L V) (v : V) (s : ∀ k, List (G k)) (k : I) :
    ((stepAux q v s).stk k).length ≤ (s k).length + cap q := by
  induction q generalizing v s with
  | push j f q ih =>
    rw [stepAux, cap]
    apply (ih v (update s j (f v :: s j))).trans
    by_cases e : k = j
    · subst k
      rw [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne e]
      omega
  | peek j f q ih => exact ih _ _
  | pop j f q ih =>
    rw [stepAux, cap]
    apply (ih _ (update s j (s j).tail)).trans
    by_cases e : k = j
    · subst k
      rw [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne e]
  | load f q ih => exact ih _ _
  | branch f q r ih ir =>
    rw [stepAux, cap]
    cases f v
    · exact (ir v s).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih v s).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => exact le_rfl
  | halt => exact le_rfl

def width (M : FinTM2) : ℕ :=
  letI := M.ΛFin
  Finset.univ.sup fun i => cap (M.m i)

theorem bound_run (n : ℕ) (c d : A.Cfg) (k : A.K) (h : run A.step n c = some d) :
    (d.stk k).length ≤ (c.stk k).length + width A * n := by
  induction n generalizing d with
  | zero =>
    change some c = some d at h
    rw [← Option.some.inj h, Nat.mul_zero, Nat.add_zero]
  | succ n ih =>
    rw [succ_run] at h
    cases ha : run A.step n c with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h
      have prev := ih a ha
      rcases a with ⟨_ | l,v,s⟩
      · cases h
      · change some (stepAux (A.m l) v s) = some d at h
        change (s k).length ≤ _ at prev
        have hw : cap (A.m l) ≤ width A := by
          let _ := A.ΛFin
          exact Finset.le_sup (f := fun i => cap (A.m i)) (Finset.mem_univ l)
        rw [← Option.some.inj h, Nat.mul_succ, ← Nat.add_assoc]
        exact (cap_bound (A.m l) v s k).trans (Nat.add_le_add prev hw)

theorem init_eq (M : FinTM2) (xs : List (M.Γ M.k₀)) :
    initList M xs = (⟨some M.main, M.initialState, single M.Γ M.k₀ xs⟩ : M.Cfg) := by
  unfold initList
  congr 1
  funext j
  by_cases h : j = M.k₀
  · subst j
    simp [single]
  · simp [single, h]

theorem halt_eq (M : FinTM2) (xs : List (M.Γ M.k₁)) :
    haltList M xs = (⟨none, M.initialState, single M.Γ M.k₁ xs⟩ : M.Cfg) := by
  unfold haltList
  congr 1
  funext j
  by_cases h : j = M.k₁
  · subst j
    simp [single]
  · simp [single, h]

theorem bound_io (M : FinTM2) (x : List (M.Γ M.k₀)) (y : List (M.Γ M.k₁))
    (n : ℕ) (h : run M.step n (initList M x) = some (haltList M y)) :
    y.length ≤ x.length + width M * n := by
  have p := bound_run n _ _ M.k₁ h
  rw [halt_eq, init_eq] at p
  change (single M.Γ M.k₁ y M.k₁).length ≤ (single M.Γ M.k₀ x M.k₁).length + _ at p
  unfold single at p
  rw [Function.update_self] at p
  apply p.trans
  apply Nat.add_le_add_right
  generalize M.k₁ = j
  by_cases hj : j = M.k₀
  · subst j
    rw [Function.update_self]
  · rw [Function.update_of_ne hj]
    exact Nat.zero_le _

theorem polyMono (P : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) :
    P.eval x ≤ P.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end

section Link
variable (A B : FinTM2)

abbrev Cells : A.K ⊕ B.K → Type := Sum.elim A.Γ B.Γ
abbrev Labels := A.Λ ⊕ B.Λ
abbrev Reg := A.σ × B.σ

def first : Port A (Cells A B) (Labels A B) (Reg A B) where
  addr := Sum.inl
  inj := fun _ _ h => Sum.inl.inj h
  letters _ := Equiv.refl _
  lab := Sum.inl
  done := some (.inr B.main)
  put v := (v,B.initialState)
  get := Prod.fst
  read_put _ := rfl

variable (e : B.Γ B.k₀ ≃ A.Γ A.k₁)

def place (j : B.K) : Σ i, B.Γ j ≃ Cells A B i :=
  if h : j = B.k₀ then
    ⟨Sum.inl A.k₁, (Equiv.cast (congrArg B.Γ h)).trans e⟩
  else ⟨Sum.inr j, Equiv.refl _⟩

def slot (j : B.K) : A.K ⊕ B.K := (place A B e j).1

theorem slot_inj : Function.Injective (slot A B e) := by
  intro j k eq
  by_cases hj : j = B.k₀ <;> by_cases hk : k = B.k₀ <;>
    simp_all [slot, place]

def slotEquiv (j : B.K) : B.Γ j ≃ Cells A B (slot A B e j) :=
  (place A B e j).2

def second : Port B (Cells A B) (Labels A B) (Reg A B) where
  addr := slot A B e
  inj := slot_inj A B e
  letters := slotEquiv A B e
  lab := Sum.inr
  done := none
  put v := (A.initialState,v)
  get := Prod.snd
  read_put _ := rfl

def code : Labels A B → Stmt (Cells A B) (Labels A B) (Reg A B)
  | .inl l => (first A B).lift (A.m l)
  | .inr l => (second A B e).lift (B.m l)

def joint : FinTM2 where
  K := A.K ⊕ B.K
  kFin := by letI := A.kFin; letI := B.kFin; infer_instance
  k₀ := .inl A.k₀
  k₁ := slot A B e B.k₁
  Γ := Cells A B
  Λ := Labels A B
  main := .inl A.main
  ΛFin := by letI := A.ΛFin; letI := B.ΛFin; exact inferInstanceAs (Fintype (A.Λ ⊕ B.Λ))
  σ := Reg A B
  initialState := (A.initialState,B.initialState)
  σFin := by letI := A.σFin; letI := B.σFin; exact inferInstanceAs (Fintype (A.σ × B.σ))
  Γk₀Fin := A.Γk₀Fin
  m := code A B e

theorem jointFinite (a : ∀ k, Finite (A.Γ k)) (b : ∀ k, Finite (B.Γ k)) :
    ∀ k, Finite ((joint A B e).Γ k) := by
  rintro (i|j)
  · exact a i
  · exact b j

theorem enter (x : List (A.Γ A.k₀)) :
    (first A B).cfg (initList A x) = initList (joint A B e) x := by
  rw [init_eq (joint A B e) x, init_eq A x]
  unfold Port.cfg
  dsimp only
  rw [Port.solo]
  have he : x.map ((first A B).letters A.k₀) = x := by
    change x.map id = x
    exact List.map_id _
  rw [he]
  rfl

theorem leave (z : List (B.Γ B.k₁)) :
    (second A B e).cfg (haltList B z) =
      haltList (joint A B e) (z.map (slotEquiv A B e B.k₁)) := by
  rw [halt_eq, halt_eq]
  unfold Port.cfg
  dsimp only
  rw [Port.solo]
  rfl

theorem slot_init (x : List (B.Γ B.k₀)) :
    single (Cells A B) (slot A B e B.k₀) (x.map (slotEquiv A B e B.k₀)) =
    single (Cells A B) (.inl A.k₁) (x.map e) := by
  unfold slotEquiv slot place
  rw [dif_pos (rfl : B.k₀ = B.k₀)]
  rfl

theorem link (x : List (B.Γ B.k₀)) :
    (second A B e).cfg (initList B x) =
    (first A B).cfg (haltList A (x.map e)) := by
  rw [init_eq, halt_eq]
  unfold Port.cfg
  dsimp only
  rw [Port.solo, Port.solo]
  have he : (x.map e).map ((first A B).letters A.k₁) = x.map e := by
    change (x.map e).map id = x.map e
    exact List.map_id _
  rw [he]
  exact congrArg (fun s => (⟨some (.inr B.main), (A.initialState,B.initialState), s⟩ :
    Cfg (Cells A B) (Labels A B) (Reg A B))) (slot_init A B e x)

theorem combined_run (x : List (A.Γ A.k₀)) (y : List (B.Γ B.k₀))
    (z : List (B.Γ B.k₁)) (n m : ℕ)
    (h : run A.step n (initList A x) = some (haltList A (y.map e)))
    (g : run B.step m (initList B y) = some (haltList B z)) :
    run (joint A B e).step (m+n) (initList (joint A B e) x) =
      some (haltList (joint A B e) (z.map (slotEquiv A B e B.k₁))) := by
  have h1 := (first A B).simRun (code A B e) (fun _ => rfl) n _ _ h
  have h2 := (second A B e).simRun (code A B e) (fun _ => rfl) m _ _ g
  rw [enter A B e, ← link A B e] at h1
  rw [leave A B e] at h2
  change run (step (code A B e)) _ _ = _
  unfold run at h1 h2 ⊢
  rw [Function.iterate_add_apply, h1, h2]
  rfl

end Link

open Polynomial

def budget (A : FinTM2) (P Q : Polynomial ℕ) : Polynomial ℕ :=
  Q.comp (X + C (width A) * P) + P

theorem budget_bound (A : FinTM2) (P Q : Polynomial ℕ) (a b n m : ℕ)
    (h : b ≤ a + width A * n) (hn : n ≤ P.eval a) (hm : m ≤ Q.eval b) :
    m + n ≤ (budget A P Q).eval a := by
  simp only [budget, eval_add, eval_mul, eval_C, eval_X, eval_comp]
  exact Nat.add_le_add (hm.trans (polyMono Q (h.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left (width A) hn) a)))) hn

abbrev Trans (f : List Bool → List Bool) :=
  TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f

abbrev Decider (g : List Bool → Bool) :=
  TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) g

def compose {f : List Bool → List Bool} {g : List Bool → Bool}
    (p : Trans f) (q : Decider g) : Decider (g ∘ f) :=
  let e := q.inputAlphabet.trans p.outputAlphabet.symm
  let u := slotEquiv p.tm q.tm e q.tm.k₁
  { tm := joint p.tm q.tm e
    inputAlphabet := p.inputAlphabet
    outputAlphabet := u.symm.trans q.outputAlphabet
    time := budget p.tm p.time q.time
    outputsFun := fun x => by
      let hp := p.outputsFun x
      let hq := q.outputsFun (f x)
      let a := x.map p.inputAlphabet.invFun
      let b := (f x).map q.inputAlphabet.invFun
      let c := [g (f x)].map q.outputAlphabet.invFun
      have h₁ : run p.tm.step hp.steps (initList p.tm a) =
          some (haltList p.tm (b.map e)) := by
        have he : b.map e = (f x).map p.outputAlphabet.invFun := by
          change ((f x).map q.inputAlphabet.symm).map e = (f x).map p.outputAlphabet.symm
          rw [List.map_map]
          apply List.map_congr_left
          intro i _
          simp [e]
        rw [he]
        exact hp.evals_in_steps
      have h₂ : run q.tm.step hq.steps (initList q.tm b) = some (haltList q.tm c) :=
        hq.evals_in_steps
      have hout := combined_run p.tm q.tm e a b c hp.steps hq.steps h₁ h₂
      have hsize := bound_io p.tm a (b.map e) hp.steps h₁
      simp only [a, b, List.length_map] at hsize
      refine { steps := hq.steps + hp.steps
               evals_in_steps := ?_
               steps_le_m := budget_bound _ _ _ x.length (f x).length _ _ hsize
                 hp.steps_le_m hq.steps_le_m }
      unfold c at hout
      have hmap : ([g (f x)].map q.outputAlphabet.invFun).map u =
          [g (f x)].map (u.symm.trans q.outputAlphabet).invFun := List.map_map
      exact hout.trans (congrArg (fun out => some (haltList (joint p.tm q.tm e) out)) hmap) }

end
end OMA.Planar3ECCompose

open OMA.Planar3ECCompose in
theorem OMA.solution : OMA.R_e_planar_3ec_R1.H3 := by
  rintro f g ⟨p,hp⟩ ⟨q,hq⟩
  exact ⟨compose p q, jointFinite p.tm q.tm (q.inputAlphabet.trans p.outputAlphabet.symm) hp hq⟩
