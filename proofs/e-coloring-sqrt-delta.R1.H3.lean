import OMAReductions.R_e_coloring_sqrt_delta_R1
import Mathlib

-- Credit: @Qwert-ly

open OMA.S_e_coloring_sqrt_delta

namespace EColorH3

noncomputable section
open Classical

/- Computing the synchronized cutoff. -/

lemma prPow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

lemma prLog : Primrec Nat.log2 := by
  have hp : PrimrecRel (fun n k : ℕ => 2 ^ k ≤ n) :=
    Primrec.nat_le.comp (prPow.comp (Primrec.const 2) Primrec.snd) Primrec.fst
  refine (Primrec.nat_findGreatest Primrec.id hp).of_eq ?_
  intro n
  change Nat.findGreatest (fun k => 2 ^ k ≤ n) n = n.log2
  by_cases hn : n = 0
  · subst n
    rfl
  refine Nat.findGreatest_eq_iff.mpr ⟨Nat.log2_le_self n, fun _ => Nat.log2_self_le hn, ?_⟩
  intro k hk _ h
  exact (not_le_of_gt hk) ((Nat.le_log2 hn).mpr h)

def logStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 ≤ 1 then p else ((p.1 - 1).log2 + 1, p.2 + 1)

lemma logStep_spec (f m a : ℕ) :
    (logStep^[f] (m, a)).2 = a + logSteps f m := by
  induction f generalizing m a with
  | zero => simp [logSteps]
  | succ f ih =>
    rw [Function.iterate_succ_apply, logSteps]
    by_cases h : m ≤ 1
    · have hz : logSteps f m = 0 := by cases f <;> simp [logSteps, h]
      rw [show logStep (m, a) = (m, a) by simp [logStep, h], ih, hz, if_pos h]
    · rw [show logStep (m, a) = ((m - 1).log2 + 1, a + 1) by simp [logStep, h],
          ih, if_neg h, Nat.add_assoc]

lemma prStar : Primrec logStar := by
  have h : Primrec logStep :=
    Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.const 1)) Primrec.id
      ((Primrec.succ.comp (prLog.comp
        (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)))).pair
          (Primrec.succ.comp Primrec.snd))
  have hi : Primrec fun n : ℕ => logStep^[n] (n, 0) :=
    Primrec.nat_iterate (h := fun _ => logStep) Primrec.id
      (Primrec.id.pair (Primrec.const 0)) (h.comp₂ Primrec₂.right)
  exact (Primrec.snd.comp hi).of_eq fun n => by
    simp only [logStep_spec, Nat.zero_add, logStar]

lemma clock_test (C n Δ q k : ℕ) (hq : 5 ≤ q) :
    deadline C n Δ (1 / (q : ℝ)) ≤ k ↔
      C * logStar n ≤ k ∧ C ^ (2 * q) * Δ ^ (q - 2) ≤ (k - C * logStar n) ^ (2 * q) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have he : ((1 : ℝ) / 2 - 1 / (q : ℝ)) * ((2 * q : ℕ) : ℝ) = ((q - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 2 ≤ q by omega)]
    push_cast
    field_simp
  have hp : 0 ≤ (C : ℝ) * (Δ : ℝ) ^ ((1 : ℝ) / 2 - 1 / (q : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [deadline, Nat.ceil_le, mul_add]
  by_cases h : C * logStar n ≤ k
  · have hs : (k : ℝ) - C * (logStar n : ℝ) = ((k - C * logStar n : ℕ) : ℝ) := by
      rw [Nat.cast_sub h, Nat.cast_mul]
    rw [and_iff_right h, ← le_sub_iff_add_le, hs,
        ← pow_le_pow_iff_left₀ hp (Nat.cast_nonneg (k - C * logStar n)) (show 2 * q ≠ 0 by omega),
        mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg Δ), he, Real.rpow_natCast]
    norm_cast
  · refine ⟨fun hk => False.elim (h ?_), fun ht => False.elim (h ht.1)⟩
    have hl : (C : ℝ) * (logStar n : ℝ) ≤ k := (le_add_of_nonneg_left hp).trans hk
    exact_mod_cast hl

lemma search {α : Type} [Primcodable α] {f : α → ℕ}
    (h : PrimrecRel fun a k => f a ≤ k) : Computable f := by
  refine (Partrec.rfind h.decide.to_comp.partrec₂).of_eq_tot ?_
  intro a
  apply Nat.mem_rfind.mpr
  refine ⟨⟨trivial, decide_eq_true (le_refl (f a))⟩, ?_⟩
  intro m hm
  exact ⟨trivial, decide_eq_false (not_le_of_gt hm)⟩

def clock (C q : ℕ) (p : ℕ × ℕ) := deadline C p.1 p.2 (1 / (q : ℝ))

lemma compClock (C q : ℕ) (hq : 5 ≤ q) : Computable (clock C q) := by
  have ha : Primrec fun z : (ℕ × ℕ) × ℕ => C * logStar z.1.1 :=
    Primrec.nat_mul.comp (Primrec.const C) (prStar.comp (Primrec.fst.comp Primrec.fst))
  have ht : PrimrecRel fun (p : ℕ × ℕ) (k : ℕ) =>
      C * logStar p.1 ≤ k ∧
        C ^ (2 * q) * p.2 ^ (q - 2) ≤ (k - C * logStar p.1) ^ (2 * q) :=
    PrimrecPred.and (Primrec.nat_le.comp ha Primrec.snd)
      (Primrec.nat_le.comp
        (Primrec.nat_mul.comp (Primrec.const (C ^ (2 * q)))
          (prPow.comp (Primrec.snd.comp Primrec.fst) (Primrec.const (q - 2))))
        (prPow.comp (Primrec.nat_sub.comp Primrec.snd ha) (Primrec.const (2 * q))))
  exact search (ht.of_eq fun p k => (clock_test C p.1 p.2 q k hq).symm)

/- Local data operations. A frame contains the original input, a counter
   (later the saved color), and the entire simulated reply. -/

abbrev Frame := List ℕ × ℕ × Reply
abbrev Args := List ℕ × List ℕ
abbrev DataIn := Frame × List ℕ

def readFrame (l : List ℕ) : Frame :=
  (Encodable.decode (α := Frame) (l.getD 0 0)).getD default

lemma read_write (p : Frame) (l : List ℕ) :
    readFrame (Encodable.encode p :: l) = p := by
  unfold readFrame
  rw [List.getD_cons_zero]
  rw [Encodable.encodek]
  rfl

lemma read_write_pair (u : List ℕ) (x : ℕ) (r : Reply) (l : List ℕ) :
    readFrame (Nat.pair (Encodable.encode u) (Nat.pair x (Encodable.encode r)) :: l) =
      (u, x, r) := by
  have h := read_write (u, x, r) l
  simpa [Encodable.encode_prod_val] using h

def limit (u : List ℕ) := u.getD 3 0 + 1

def palette (d : ℕ) (m : List ℕ) : List ℕ :=
  (List.range d).filter fun c => decide (c ∉ m)

def augment (u : List ℕ) (x : ℕ) (m : List ℕ) : List ℕ :=
  u ++ [if x = limit u then 1 else 0] ++ palette (limit u) m

def answer (r : Reply) := r.2.2.getD 0

def saveA (p : Frame) : Reply :=
  ([Encodable.encode p],
   if p.2.1 = 0 then List.replicate (p.1.getD 2 0) (answer p.2.2) else p.2.2.2.1,
   none)

def saveB (p : Frame) : Reply :=
  if p.2.2.2.2 = none then ([Encodable.encode p, 0], p.2.2.2.1, none)
  else ([], p.2.2.2.1, some (if p.2.1 = limit p.1 then answer p.2.2 else p.2.1))

def advance (A : Rule) (r : Reply) (m : List ℕ) : Reply :=
  if r.2.2 = none then A (r.1, m) else ([], [], r.2.2)

def fromA (A B : Rule) (z : DataIn) : Reply :=
  if z.1.2.1 = 0 then
    saveB (z.1.1, answer z.1.2.2, B (augment z.1.1 (answer z.1.2.2) z.2, []))
  else
    saveA (z.1.1, z.1.2.1 - 1, advance A z.1.2.2 z.2)

def fromB (B : Rule) (z : DataIn) : Reply :=
  saveB (z.1.1, z.1.2.1, B (z.1.2.2.1, z.2))

def start (A : Rule) (C q : ℕ) (u : List ℕ) : Reply :=
  saveA (u, clock C q (u.getD 0 0, u.getD 3 0), A (u, []))

-- The external input has length four. The two internal tags are lengths one and two.
def machine (A B : Rule) (C q : ℕ) : Rule := fun z =>
  if z.1.length = 4 then start A C q z.1
  else if z.1.length = 1 then fromA A B (readFrame z.1, z.2)
  else fromB B (readFrame z.1, z.2)

/- Computability of the local transitions. -/

lemma prRead : Primrec readFrame :=
  Primrec.option_getD.comp
    (Primrec.decode.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.const 0)))
    (Primrec.const (default : Frame))

lemma prLimit : Primrec limit :=
  Primrec.succ.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.const 3))

lemma prAnswer : Primrec answer :=
  Primrec.option_getD.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)

lemma prPalette : Primrec₂ palette := by
  have he : PrimrecRel (fun m : List ℕ => fun c : ℕ => ∃ a ∈ m, a = c) :=
    PrimrecRel.exists_mem_list Primrec.eq
  have hm : PrimrecRel (fun (c : ℕ) (m : List ℕ) => c ∉ m) :=
    (he.swap.not).of_eq fun c m => by simp [Function.swap]
  exact hm.listFilter.comp₂ (Primrec.list_range.comp₂ Primrec₂.left) Primrec₂.right

lemma prRepeat : Primrec₂ (fun n x : ℕ => List.replicate n x) := by
  have h : Primrec fun p : ℕ × ℕ => (List.range p.1).map (fun _ => p.2) :=
    Primrec.list_map (g := fun (p : ℕ × ℕ) (_ : ℕ) => p.2) (Primrec.list_range.comp Primrec.fst)
      (Primrec.snd.comp₂ Primrec₂.left)
  exact h.to₂.of_eq fun n x => by simp

lemma prAugment : Primrec fun z : DataIn => augment z.1.1 (answer z.1.2.2) z.2 := by
  have hu : Primrec fun z : DataIn => z.1.1 := Primrec.fst.comp Primrec.fst
  have hx : Primrec fun z : DataIn => answer z.1.2.2 :=
    prAnswer.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hb : Primrec fun z : DataIn => if answer z.1.2.2 = limit z.1.1 then 1 else (0 : ℕ) :=
    Primrec.ite (Primrec.eq.comp hx (prLimit.comp hu)) (Primrec.const 1) (Primrec.const 0)
  exact Primrec.list_append.comp (Primrec.list_concat.comp hu hb)
    (prPalette.comp (prLimit.comp hu) Primrec.snd)

lemma prSaveA : Primrec saveA := by
  have hr : Primrec fun p : Frame => p.2.2 := Primrec.snd.comp Primrec.snd
  have hm : Primrec fun p : Frame => p.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp hr)
  have hd : Primrec fun p : Frame => p.1.getD 2 0 :=
    (Primrec.list_getD 0).comp Primrec.fst (Primrec.const 2)
  have hk : Primrec fun p : Frame => p.2.1 := Primrec.fst.comp Primrec.snd
  exact (Primrec.list_cons.comp Primrec.encode (Primrec.const [])).pair
    ((Primrec.ite (Primrec.eq.comp hk (Primrec.const 0))
      (prRepeat.comp hd (prAnswer.comp hr)) hm).pair (Primrec.const (none : Option ℕ)))

lemma prSaveB : Primrec saveB := by
  have hr : Primrec fun p : Frame => p.2.2 := Primrec.snd.comp Primrec.snd
  have hm : Primrec fun p : Frame => p.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp hr)
  have hx : Primrec fun p : Frame => p.2.1 := Primrec.fst.comp Primrec.snd
  have ho : Primrec fun p : Frame => p.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp hr)
  have hy : Primrec fun p : Frame =>
      if p.2.1 = limit p.1 then answer p.2.2 else p.2.1 :=
    Primrec.ite (Primrec.eq.comp hx (prLimit.comp Primrec.fst)) (prAnswer.comp hr) hx
  unfold saveB
  exact Primrec.ite (Primrec.eq.comp ho (Primrec.const none))
    ((Primrec.list_cons.comp Primrec.encode (Primrec.const [0])).pair
      (hm.pair (Primrec.const none)))
    ((Primrec.const ([] : List ℕ)).pair (hm.pair (Primrec.option_some.comp hy)))

lemma compIf {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PrimrecPred p) (hf : Computable f) (hg : Computable g) :
    Computable fun a => if p a then f a else g a :=
  (Computable.cond hp.decide.to_comp hf hg).of_eq fun a => by simp [Bool.cond_decide]

lemma compAdvance {A : Rule} (hA : Computable A) : Computable₂ (advance A) := by
  have ho : Primrec fun z : Reply × List ℕ => z.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  unfold Computable₂ advance
  exact compIf (Primrec.eq.comp ho (Primrec.const none))
    (hA.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
    ((Computable.const ([] : List ℕ)).pair
      ((Computable.const ([] : List ℕ)).pair ho.to_comp))

lemma compFromA {A B : Rule} (hA : Computable A) (hB : Computable B) :
    Computable (fromA A B) := by
  have hu : Primrec fun z : DataIn => z.1.1 := Primrec.fst.comp Primrec.fst
  have hk : Primrec fun z : DataIn => z.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hr : Primrec fun z : DataIn => z.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hb : Computable fun z : DataIn => B (augment z.1.1 (answer z.1.2.2) z.2, []) :=
    hB.comp (prAugment.to_comp.pair (Computable.const []))
  have ha : Computable fun z : DataIn => advance A z.1.2.2 z.2 :=
    (compAdvance hA).comp hr.to_comp Computable.snd
  unfold fromA
  exact compIf (Primrec.eq.comp hk (Primrec.const 0))
    (prSaveB.to_comp.comp (hu.to_comp.pair ((prAnswer.comp hr).to_comp.pair hb)))
    (prSaveA.to_comp.comp (hu.to_comp.pair
      ((Primrec.nat_sub.comp hk (Primrec.const 1)).to_comp.pair ha)))

lemma compFromB {B : Rule} (hB : Computable B) : Computable (fromB B) := by
  have hu : Computable fun z : DataIn => z.1.1 := Computable.fst.comp Computable.fst
  have hx : Computable fun z : DataIn => z.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hs : Computable fun z : DataIn => z.1.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  exact prSaveB.to_comp.comp (hu.pair (hx.pair (hB.comp (hs.pair Computable.snd))))

lemma compStart {A : Rule} (C q : ℕ) (hq : 5 ≤ q) (hA : Computable A) :
    Computable (start A C q) := by
  have hg (i : ℕ) : Computable fun u : List ℕ => u.getD i 0 :=
    ((Primrec.list_getD 0).comp Primrec.id (Primrec.const i)).to_comp
  have ht := (compClock C q hq).comp ((hg 0).pair (hg 3))
  exact prSaveA.to_comp.comp (Computable.id.pair
    (ht.pair (hA.comp (Computable.id.pair (Computable.const [])))))

lemma compMachine {A B : Rule} (C q : ℕ) (hq : 5 ≤ q)
    (hA : Computable A) (hB : Computable B) : Computable (machine A B C q) := by
  have hl : Primrec fun z : Args => z.1.length := Primrec.list_length.comp Primrec.fst
  have hd : Computable fun z : Args => (readFrame z.1, z.2) :=
    (prRead.to_comp.comp Computable.fst).pair Computable.snd
  unfold machine
  exact compIf (Primrec.eq.comp hl (Primrec.const 4))
    ((compStart C q hq hA).comp Computable.fst)
    (compIf (Primrec.eq.comp hl (Primrec.const 1))
      ((compFromA hA hB).comp hd) ((compFromB hB).comp hd))

/- Execution invariants. -/

variable {n : ℕ}

lemma runStep (A : Rule) (P : Ports n) (u : Fin n → List ℕ) (k : ℕ) (i : Fin n) :
    run A P u (k + 1) i =
      advance A (run A P u k i) (inbox P (run A P u k) i) := by
  cases h : (run A P u k i).2.2 <;> simp [run, advance, h]

lemma sameInbox (P : Ports n) (f g : Fin n → Reply)
    (h : ∀ j, (f j).2.1 = (g j).2.1) (i : Fin n) :
    inbox P f i = inbox P g i := by
  unfold inbox
  apply List.map_congr_left
  intro j _
  rw [h j]

lemma stepA (A B : Rule) (C q : ℕ) (p : Frame) (m : List ℕ) :
    advance (machine A B C q) (saveA p) m = fromA A B (p, m) := by
  simp [advance, saveA, machine, read_write]

lemma stepB (A B : Rule) (C q : ℕ) (u : List ℕ) (x : ℕ) (r : Reply) (m : List ℕ) :
    advance (machine A B C q) (saveB (u, x, r)) m =
      saveB (u, x, advance B r m) := by
  cases h : r.2.2 with
  | none => simp [advance, saveB, h, machine, read_write_pair, fromB]
  | some a => simp [advance, saveB, h, answer]

lemma outB (p : Frame) : (saveB p).2.1 = p.2.2.2.1 := by
  unfold saveB
  split <;> rfl

lemma phaseA (A B : Rule) (C q Δ : ℕ) (P : Ports n) (uid : Fin n → ℕ)
    (t : ℕ) (ht : t = deadline C n Δ (1 / (q : ℝ))) (k : ℕ) (hk : k ≤ t) :
    run (machine A B C q) P (initial P uid Δ) k =
      fun i => saveA (initial P uid Δ i, t - k, run A P (initial P uid Δ) k i) := by
  induction k with
  | zero =>
    subst t
    funext i
    rw [run, run]
    rfl
  | succ k ih =>
    have hne : t - k ≠ 0 := by omega
    have hm := sameInbox P
      (fun j => saveA (initial P uid Δ j, t - k, run A P (initial P uid Δ) k j))
      (run A P (initial P uid Δ) k) (fun j => by simp [saveA, hne])
    funext i
    rw [runStep, ih (by omega), stepA, hm, runStep]
    simp only [fromA, if_neg hne, Nat.sub_sub]

lemma broadcast (P : Ports n) (uid : Fin n → ℕ) (Δ : ℕ) (hv : Valid P uid)
    (r : Fin n → Reply) (x : Fin n → ℕ) (hx : ∀ i, (r i).2.2 = some (x i))
    (i : Fin n) :
    inbox P (fun j => saveA (initial P uid Δ j, 0, r j)) i = (P i).map x := by
  unfold inbox
  apply List.map_congr_left
  intro j hj
  have hij : i ∈ P j := ((hv.2 i).2.2.2.2 j).mp hj
  have ha : answer (r j) = x j := by simp [answer, hx j]
  change (List.replicate (P j).length (answer (r j))).getD ((P j).idxOf i) 0 = x j
  rw [ha]
  exact List.getD_replicate (x j) (List.idxOf_lt_length_of_mem hij)

def secondInput (P : Ports n) (uid : Fin n → ℕ) (Δ : ℕ) (x : Fin n → ℕ)
    (i : Fin n) := augment (initial P uid Δ i) (x i) ((P i).map x)

lemma handoff (A B : Rule) (C q Δ : ℕ) (P : Ports n) (uid : Fin n → ℕ)
    (hv : Valid P uid) (t : ℕ) (ht : t = deadline C n Δ (1 / (q : ℝ)))
    (x : Fin n → ℕ) (hx : ∀ i, (run A P (initial P uid Δ) t i).2.2 = some (x i)) :
    run (machine A B C q) P (initial P uid Δ) (t + 1) =
      fun i => saveB (initial P uid Δ i, x i, run B P (secondInput P uid Δ x) 0 i) := by
  have h := phaseA A B C q Δ P uid t ht t le_rfl
  rw [Nat.sub_self] at h
  funext i
  have ha : answer (run A P (initial P uid Δ) t i) = x i := by simp [answer, hx i]
  rw [runStep, h, stepA, broadcast P uid Δ hv (run A P (initial P uid Δ) t) x hx i]
  simp [fromA, ha, run, secondInput]

lemma phaseB (A B : Rule) (C q Δ : ℕ) (P : Ports n) (uid : Fin n → ℕ)
    (hv : Valid P uid) (t : ℕ) (ht : t = deadline C n Δ (1 / (q : ℝ)))
    (x : Fin n → ℕ) (hx : ∀ i, (run A P (initial P uid Δ) t i).2.2 = some (x i))
    (s : ℕ) :
    run (machine A B C q) P (initial P uid Δ) (t + 1 + s) =
      fun i => saveB (initial P uid Δ i, x i, run B P (secondInput P uid Δ x) s i) := by
  induction s with
  | zero => exact handoff A B C q Δ P uid hv t ht x hx
  | succ s ih =>
    have hm := sameInbox P
      (fun j => saveB (initial P uid Δ j, x j, run B P (secondInput P uid Δ x) s j))
      (run B P (secondInput P uid Δ x) s) (fun _ => outB _)
    funext i
    rw [Nat.add_succ, runStep, ih, stepB, hm, runStep]

lemma palette_spec (d : ℕ) (P : Ports n) (x : Fin n → ℕ) (i : Fin n) (c : ℕ) :
    c ∈ palette d ((P i).map x) ↔ c < d ∧ ∀ j ∈ P i, x j ≠ c := by
  simp [palette, List.mem_map]

lemma simulation : OMA.R_e_coloring_sqrt_delta_R1.H3 := by
  intro A B C q hA hB hq
  refine ⟨machine A B C q, compMachine C q hq hA hB, ?_⟩
  intro n Δ P uid _ _ hv _ t x hx
  refine ⟨fun i => palette (Δ + 1) ((P i).map x), palette_spec (Δ + 1) P x, ?_⟩
  intro s y hy i
  have hi : (run B P (secondInput P uid Δ x) s i).2.2 = some (y i) := hy i
  rw [phaseB A B C q Δ P uid hv t rfl x hx s]
  have hl : limit (initial P uid Δ i) = Δ + 1 := rfl
  simp [saveB, hi, answer, hl]

end
end EColorH3

theorem OMA.solution : OMA.R_e_coloring_sqrt_delta_R1.H3 := by
  exact EColorH3.simulation
