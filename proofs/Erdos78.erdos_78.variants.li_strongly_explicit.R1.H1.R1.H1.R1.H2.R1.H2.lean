import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H2_R1
import Mathlib

section Mod_LeafD_PTShim

/-!
# Leaf C `H2`: Explicit Polynomial-Time Strong Parvaresh–Vardy Condenser
-/

section
class CohenPTToolkit : Prop where
  tk : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H2_R1.H1
namespace PT
open ComplexityTheory BitstringEncoding
variable [CohenPTToolkit] {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
theorem id' : IsPolyTime (fun a : α => a) := (CohenPTToolkit.tk.1 (A := α) (B := α) (C := α)).1
theorem const (c : β) : IsPolyTime (fun _ : α => c) := (CohenPTToolkit.tk.1 (A := α) (B := β) (C := β)).2.1 c
theorem fst : IsPolyTime (Prod.fst : α × β → α) := (CohenPTToolkit.tk.1 (A := α) (B := β) (C := β)).2.2.1
theorem snd : IsPolyTime (Prod.snd : α × β → β) := (CohenPTToolkit.tk.1 (A := α) (B := β) (C := β)).2.2.2.1
theorem comp {g : β → γ} {f : α → β} (hg : IsPolyTime g) (hf : IsPolyTime f) :
    IsPolyTime (fun a => g (f a)) := (CohenPTToolkit.tk.1 (A := α) (B := β) (C := γ)).2.2.2.2.1 hg hf
theorem pair {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => (f a, g a)) := (CohenPTToolkit.tk.1 (A := α) (B := β) (C := γ)).2.2.2.2.2.1 hf hg
theorem ite {c : α → Bool} {f g : α → β} (hc : IsPolyTime c) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => if c a then f a else g a) := (CohenPTToolkit.tk.1 (A := α) (B := β) (C := β)).2.2.2.2.2.2.1 hc hf hg
end PT
namespace Erdos78Arith1
open ComplexityTheory BitstringEncoding
theorem size_pt [CohenPTToolkit] : IsPolyTime (fun n : ℕ => Nat.size n) := by
  have h0 : IsPolyTime (fun p : ℕ × ℕ => (p.1 + p.2, p.1 - p.2, p.1 * p.2, p.1 / p.2, p.1 % p.2, p.1.size, decide (p.1 < p.2), decide (p.1 = p.2), p.1.testBit p.2)) := CohenPTToolkit.tk.2
  have h1 := PT.comp PT.snd h0
  have h2 := PT.comp PT.snd h1
  have h3 := PT.comp PT.snd h2
  have h4 := PT.comp PT.snd h3
  have h5 := PT.comp PT.snd h4
  have hs := PT.comp PT.fst h5
  have hfin := PT.comp hs (PT.pair (PT.id' (α := ℕ)) (PT.const (α := ℕ) (0 : ℕ)))
  exact hfin
end Erdos78Arith1
namespace Erdos78Arith
open ComplexityTheory BitstringEncoding
structure ArithFacts where
  add : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
  sub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2)
  mul : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
  div : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
  mod : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2)
  lt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
  eq : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
  testBit : IsPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
theorem arithFacts [CohenPTToolkit] : ArithFacts := by
  have h0 : IsPolyTime (fun p : ℕ × ℕ => (p.1 + p.2, p.1 - p.2, p.1 * p.2, p.1 / p.2, p.1 % p.2, p.1.size, decide (p.1 < p.2), decide (p.1 = p.2), p.1.testBit p.2)) := CohenPTToolkit.tk.2
  have h1 := PT.comp PT.snd h0
  have h2 := PT.comp PT.snd h1
  have h3 := PT.comp PT.snd h2
  have h4 := PT.comp PT.snd h3
  have h5 := PT.comp PT.snd h4
  have h6 := PT.comp PT.snd h5
  have h7 := PT.comp PT.snd h6
  have ha := PT.comp PT.fst h0
  have hb := PT.comp PT.fst h1
  have hc := PT.comp PT.fst h2
  have hd := PT.comp PT.fst h3
  have he := PT.comp PT.fst h4
  have hf := PT.comp PT.fst h6
  have hg := PT.comp PT.fst h7
  have hh := PT.comp PT.snd h7
  exact ⟨ha, hb, hc, hd, he, hf, hg, hh⟩
end Erdos78Arith
namespace CohenPT
open Finset ComplexityTheory BitstringEncoding Computability Erdos78Arith1 Erdos78Arith
private lemma encodePosNum_eq_bits (p : PosNum) : encodePosNum p = Nat.bits (p : ℕ) := by
  induction p with
  | one => simp [encodePosNum]
  | bit1 p ih => rw [encodePosNum, ih, PosNum.cast_bit1, ← two_mul, Nat.bit1_bits]
  | bit0 p ih => rw [encodePosNum, ih, PosNum.cast_bit0, ← two_mul, Nat.bit0_bits _ (PosNum.to_nat_pos p).ne']
private lemma encodeNat_eq_bits (n : ℕ) : encodeNat n = Nat.bits n := by
  rw [encodeNat, ← Num.to_of_nat n]
  cases h : (n : Num) with
  | zero => simp [encodeNum]
  | pos p => simpa [encodeNum] using encodePosNum_eq_bits p
def len {α : Type} [BitstringEncoding α] (a : α) : ℕ := (bitEncode a).length
theorem len_nat (n : ℕ) : len n = Nat.size n := by
  show (Computability.encodeNat n).length = _
  rw [encodeNat_eq_bits, Nat.size_eq_bits_len]
theorem len_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    len (a, b) = 2 * len a + 1 + len b := by
  show (delimit (bitEncode a) ++ bitEncode b).length = _
  simp [len, length_delimit]
variable {X A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
def Runs (e : X → A) (f : X → B) : Prop := ∃ g : A → B, IsPolyTime g ∧ ∀ x, g (e x) = f x
abbrev State (A : Type) := A × ℕ × ℕ
def bound (l : ℕ) := (l + 1) ^ 2 + 2
def step (F : State A → ℕ) (s : State A) : State A := (s.1, s.2.1 + 1, F s % 2 ^ bound (len s.1))
abbrev Domain (N : X → ℕ) := Σ x, Fin (N x)
def extend (e : X → A) (N : X → ℕ) (f : X → ℕ → ℕ) (t : Domain N) : State A := (e t.1, t.2.val, f t.1 t.2.val)
def index (e : X → A) (N : X → ℕ) (t : Domain N) := (e t.1, t.2.val)
lemma extlen (e : X → A) (N : X → ℕ) (F : X → ℕ → ℕ) (t : Domain N) : len (e t.1) ≤ len (extend e N F t) := by
  simp only [extend, len_pair]; omega
lemma indlen (e : X → A) (N : X → ℕ) (t : Domain N) : len (e t.1) ≤ len (index e N t) := by
  simp only [index, len_pair]; omega
lemma bound_large (n : ℕ) : n ^ 2 + 2 * n + 2 ≤ bound n := by unfold bound; nlinarith
lemma bound_two (n : ℕ) : 2 ^ (2 * n) < 2 ^ bound n :=
  Nat.pow_lt_pow_right (by decide) (by have := bound_large n; omega)
lemma bound_self (n : ℕ) : n < 2 ^ bound n :=
  (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_right (by decide) (by have := bound_large n; omega))
section RunsTK
variable [CohenPTToolkit] {e : X → A}
theorem bool2 {α : Type} [BitstringEncoding α] (g : Bool → Bool → Bool) {x y : α → Bool} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun a => g (x a) (y a)) := by
  have h := PT.ite hx (PT.ite hy (PT.const (g true true)) (PT.const (g true false))) (PT.ite hy (PT.const (g false true)) (PT.const (g false false)))
  convert h using 1; funext a; cases x a <;> cases y a <;> rfl
namespace Runs
theorem self (e : X → A) : Runs e e := ⟨_, PT.id', fun _ => rfl⟩
theorem const (c : B) : Runs e (fun _ => c) := ⟨_, PT.const c, fun _ => rfl⟩
theorem comp {f : X → B} (h : Runs e f) {g : B → C} (hg : IsPolyTime g) : Runs e (fun x => g (f x)) := by
  obtain ⟨p, hp, he⟩ := h; exact ⟨_, PT.comp hg hp, fun x => congrArg g (he x)⟩
theorem pair {f : X → B} {g : X → C} (h : Runs e f) (k : Runs e g) : Runs e (fun x => (f x, g x)) := by
  obtain ⟨p, hp, he⟩ := h; obtain ⟨q, hq, hf⟩ := k; exact ⟨_, PT.pair hp hq, fun x => Prod.ext (he x) (hf x)⟩
theorem eqv {f g : X → B} (h : Runs e f) (hg : ∀ x, f x = g x) : Runs e g := by rw [← funext hg]; exact h
theorem branch {b : X → Bool} {f g : X → B} (hb : Runs e b) (hf : Runs e f) (hg : Runs e g) :
    Runs e (fun x => if b x then f x else g x) := by
  obtain ⟨p, hp, h₁⟩ := hb; obtain ⟨q, hq, h₂⟩ := hf; obtain ⟨r, hr, h₃⟩ := hg
  exact ⟨_, PT.ite hp hq hr, fun x => by simp only [h₁, h₂, h₃]⟩
variable {f g : X → ℕ}
theorem add (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x + g x) := (hf.pair hg).comp arithFacts.add
theorem sub (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x - g x) := (hf.pair hg).comp arithFacts.sub
theorem mul (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x * g x) := (hf.pair hg).comp arithFacts.mul
theorem div (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x / g x) := (hf.pair hg).comp arithFacts.div
theorem mod (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x % g x) := (hf.pair hg).comp arithFacts.mod
theorem lt (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => decide (f x < g x)) := (hf.pair hg).comp arithFacts.lt
theorem eq (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => decide (f x = g x)) := (hf.pair hg).comp arithFacts.eq
theorem bit (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => (f x).testBit (g x)) := (hf.pair hg).comp arithFacts.testBit
theorem size (hf : Runs e f) : Runs e (fun x => (f x).size) := hf.comp size_pt
theorem bin (g : Bool → Bool → Bool) {u v : X → Bool} (h : Runs e u) (k : Runs e v) : Runs e (fun x => g (u x) (v x)) :=
  (h.pair k).comp (bool2 g PT.fst PT.snd)
theorem num {b : X → Bool} (h : Runs e b) : Runs e (fun x => (b x).toNat) :=
  (h.branch (const 1) (const 0)).eqv (fun x => by cases b x <;> rfl)
end Runs
lemma iter_pt (L : A → ℕ) (hL : IsPolyTime L) (F : State A → ℕ) (hf : IsPolyTime F) :
    IsPolyTime (fun s : State A => (step F)^[min (L s.1) (len s.1) - s.2.1] s) :=
  (CohenPTToolkit.tk.1 (A := A) (B := A) (C := A)).2.2.2.2.2.2.2 L F hL hf
variable {N : X → ℕ} {F : X → ℕ → ℕ}
lemma Runs.up {f : X → B} (h : Runs e f) (N : X → ℕ) (F : X → ℕ → ℕ) : Runs (extend e N F) (fun t => f t.1) := by
  obtain ⟨p, hp, he⟩ := h; exact ⟨_, PT.comp hp PT.fst, fun t => he _⟩
lemma axis : Runs (extend e N F) (fun t => t.2.val) := ⟨_, PT.comp PT.fst PT.snd, fun _ => rfl⟩
lemma acc : Runs (extend e N F) (fun t => F t.1 t.2.val) := ⟨_, PT.comp PT.snd PT.snd, fun _ => rfl⟩
lemma Runs.loop {f : X → ℕ → ℕ} (hN : Runs e N) (h : ∀ x, N x ≤ len (e x))
    (h0 : Runs e (fun x => f x 0)) (hs : Runs (extend e N f) (fun t => f t.1 (t.2.val + 1)))
    (hb : ∀ x i, i < N x → f x (i + 1) < 2 ^ bound (len (e x))) : Runs e (fun x => f x (N x)) := by
  obtain ⟨l, hl, hL⟩ := hN; obtain ⟨a, ha, hh⟩ := h0; obtain ⟨p, hp, he⟩ := hs
  refine ⟨_, PT.comp PT.snd (PT.comp PT.snd (PT.comp (iter_pt l hl p hp) (PT.pair PT.id' (PT.pair (PT.const 0) ha)))), ?_⟩
  intro x
  have key (i : ℕ) (hi : i ≤ N x) : (step p)^[i] (e x, 0, a (e x)) = (e x, i, f x i) := by
    induction i with
    | zero => simp [hh]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have eq : p (e x, i, f x i) = f x (i + 1) := he ⟨x, i, hi⟩
      simp only [step, eq, Nat.mod_eq_of_lt (hb x i hi)]
  change ((step p)^[min (l (e x)) (len (e x)) - 0] (e x, 0, a (e x))).2.2 = f x (N x)
  rw [hL, min_eq_left (h x), Nat.sub_zero, key _ le_rfl]
lemma Runs.weaken {f : X → B} (h : Runs e f) (N : X → ℕ) : Runs (index e N) (fun t => f t.1) := by
  obtain ⟨p, hp, he⟩ := h; exact ⟨_, PT.comp hp PT.fst, fun t => he _⟩
lemma ix : Runs (index e N) (fun t => t.2.val) := ⟨_, PT.snd, fun _ => rfl⟩
lemma Runs.extendIndex {f : Domain N → B} (h : Runs (index e N) f) (F : X → ℕ → ℕ) : Runs (extend e N F) f := by
  obtain ⟨p, hp, he⟩ := h; exact ⟨_, PT.comp hp (PT.pair PT.fst (PT.comp PT.fst PT.snd)), fun t => he _⟩
lemma Runs.pow {a : X → ℕ} (ha : Runs e a) (hn : Runs e N) (h : ∀ x, N x ≤ len (e x)) (h' : ∀ x, a x ≤ 2 ^ len (e x)) :
    Runs e (fun x => a x ^ N x) := by
  apply Runs.loop (f := fun x i => a x ^ i) hn h
  · simp only [pow_zero]; exact const _
  · simp only [pow_succ]; exact (acc (F := fun x i => a x ^ i)).mul (ha.up _ _)
  · intro x i hi
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (h' x) (i + 1))
    rw [← pow_mul]; apply Nat.pow_lt_pow_right (by decide)
    have he := Nat.mul_le_mul_left (len (e x)) (show i + 1 ≤ len (e x) by have := h x; omega)
    have := bound_large (len (e x)); rw [sq] at this; omega
lemma Runs.two (hn : Runs e N) (h : ∀ x, N x ≤ len (e x)) (hp : ∀ x, 0 < len (e x)) : Runs e (fun x => 2 ^ N x) :=
  (Runs.const 2).pow hn h (fun x => Nat.pow_le_pow_right (by decide : 0 < 2) (hp x))
lemma Runs.sum (hn : Runs e N) (h : ∀ x, N x ≤ len (e x)) {g : X → ℕ → ℕ} (hg : Runs (index e N) (fun t => g t.1 t.2.val))
    (hb : ∀ x i, i < N x → g x i ≤ 2 ^ len (e x)) : Runs e (fun x => ∑ i ∈ range (N x), g x i) := by
  let f (x : X) (j : ℕ) := ∑ i ∈ range j, g x i
  apply Runs.loop (f := f) hn h
  · simpa [f] using const (e := e) (0 : ℕ)
  · exact ((acc (F := f)).add (hg.extendIndex f)).eqv (fun t => (sum_range_succ _ _).symm)
  · intro x i hi
    have h' := h x
    calc _ ≤ ∑ _j ∈ range (i + 1), 2 ^ len (e x) := sum_le_sum (fun j hj => hb x j (by have := mem_range.mp hj; omega))
      _ = (i + 1) * 2 ^ len (e x) := by simp
      _ ≤ 2 ^ len (e x) * 2 ^ len (e x) := Nat.mul_le_mul_right _ (by have := Nat.lt_two_pow_self (n := len (e x)); omega)
      _ < _ := by rw [← pow_add, ← two_mul]; exact bound_two _
lemma Runs.find (hn : Runs e N) (h : ∀ x, N x ≤ len (e x)) {v : X → ℕ} (hv : ∀ x, v x ≤ N x) {g : X → ℕ → Prop} [∀ x, DecidablePred (g x)]
    (hg : Runs (index e N) (fun t => decide (g t.1 t.2.val))) (hmin : ∀ x i, i < N x → i ≤ v x → (g x i ↔ v x = i)) : Runs e v := by
  let f (x : X) (j : ℕ) := min (v x) j
  suffices Runs e (fun x => f x (N x)) from this.eqv (fun x => min_eq_left (hv x))
  apply Runs.loop (f := f) hn h
  · simpa [f] using const (e := e) (0 : ℕ)
  · have a := acc (e := e) (N := N) (F := f); have b := axis (e := e) (N := N) (F := f)
    refine ((a.lt b).branch a ((hg.extendIndex f).branch a (b.add (const 1)))).eqv ?_
    rintro ⟨x, i⟩; simp only [f, decide_eq_true_eq]
    by_cases hi : i.val ≤ v x
    · simp only [hmin _ _ i.isLt hi]; split_ifs <;> omega
    · split_ifs <;> omega
  · intro x i hi; exact lt_of_le_of_lt ((min_le_left _ _).trans ((hv x).trans (h x))) (bound_self _)
end RunsTK
end CohenPT

end

end Mod_LeafD_PTShim

section Mod_LeafD_Experiment

open scoped BigOperators Pointwise
open Polynomial Finset

namespace LeafDExp

/-- `X ^ p - X - 1` over `ZMod p` is monic of degree `p`. -/
lemma artinSchreier_monic (p : ℕ) [Fact p.Prime] :
    (X ^ p - X - 1 : (ZMod p)[X]).Monic := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 : (X + 1 : (ZMod p)[X]).degree < (X ^ p : (ZMod p)[X]).degree := by
    rw [degree_X_pow]
    have hX1 : (X + 1 : (ZMod p)[X]).degree ≤ 1 := by
      calc (X + 1 : (ZMod p)[X]).degree
          ≤ max (X : (ZMod p)[X]).degree (1 : (ZMod p)[X]).degree := degree_add_le _ _
        _ ≤ 1 := by simp [degree_X]
    exact lt_of_le_of_lt hX1 (by exact_mod_cast hp)
  have heq : (X ^ p - X - 1 : (ZMod p)[X]) = X ^ p - (X + 1) := by ring
  rw [heq]
  exact (monic_X_pow p).sub_of_left h1

lemma artinSchreier_natDegree (p : ℕ) [Fact p.Prime] :
    (X ^ p - X - 1 : (ZMod p)[X]).natDegree = p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have heq : (X ^ p - X - 1 : (ZMod p)[X]) = X ^ p - (X + 1) := by ring
  rw [heq, natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow p
  · rw [natDegree_X_pow]
    have hX1 : (X + 1 : (ZMod p)[X]).natDegree ≤ 1 := by
      calc (X + 1 : (ZMod p)[X]).natDegree
          ≤ max (X : (ZMod p)[X]).natDegree (1 : (ZMod p)[X]).natDegree := natDegree_add_le _ _
        _ ≤ 1 := by simp
    exact lt_of_le_of_lt hX1 hp

/-- `X ^ p - X - 1` is irreducible over `ZMod p` for every prime `p`. -/
theorem artinSchreier_irreducible (p : ℕ) [Fact p.Prime] :
    Irreducible (X ^ p - X - 1 : (ZMod p)[X]) := by
  set f : (ZMod p)[X] := X ^ p - X - 1
  have hp : p.Prime := Fact.out
  have hmon : f.Monic := artinSchreier_monic p
  have hdeg : f.natDegree = p := artinSchreier_natDegree p
  have hne0 : f ≠ 0 := hmon.ne_zero
  have hnu : ¬ IsUnit f := by
    intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    have hp1 : 1 < p := hp.one_lt
    omega
  obtain ⟨g, hgirr, hgdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne0
  let _ : Fact (Irreducible g) := ⟨hgirr⟩
  let K := AdjoinRoot g
  let α : K := AdjoinRoot.root g
  have hcharK : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hα_f : aeval α f = 0 := by
    obtain ⟨q, hq⟩ := hgdvd
    rw [hq, map_mul]
    have h0 : aeval α g = 0 := by
      rw [aeval_def, ← AdjoinRoot.eval₂_root g]; rfl
    simp [h0]
  have hα_pow : α ^ p = α + 1 := by
    have h1 : α ^ p - α - 1 = 0 := by
      simpa [f] using hα_f
    exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact h1)
  have hα_iter : ∀ k : ℕ, α ^ (p ^ k) = α + (k : K) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, add_pow_char, hα_pow]
      have hchar : ((k : K) ^ p) = (k : K) := by
        have : ((k : ZMod p) ^ p) = (k : ZMod p) := ZMod.pow_card (k : ZMod p)
        have hmap := congrArg (algebraMap (ZMod p) K) this
        simpa only [map_pow, map_natCast] using hmap
      rw [hchar]
      push_cast
      ring
  have hfd : FiniteDimensional (ZMod p) K := (AdjoinRoot.powerBasis hgirr.ne_zero).finite
  have hfin : Finite K := Module.finite_of_finite (ZMod p)
  let _ : Fintype K := Fintype.ofFinite K
  set d := g.natDegree
  have hd_pos : 0 < d := hgirr.natDegree_pos
  have hd_le : d ≤ p := by
    rw [← hdeg]
    exact natDegree_le_of_dvd hgdvd hne0
  have hcard : Fintype.card K = p ^ d := by
    let hpb := AdjoinRoot.powerBasis hgirr.ne_zero
    have hfr : Module.finrank (ZMod p) K = d := by
      rw [Module.finrank_eq_card_basis hpb.basis, Fintype.card_fin]
      exact AdjoinRoot.powerBasis_dim hgirr.ne_zero
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card, hfr]
  have hpow_card : α ^ (p ^ d) = α := by
    rw [← hcard]
    exact FiniteField.pow_card α
  have hd_zero : (d : K) = 0 := by
    have := hα_iter d
    rw [hpow_card] at this
    have h1 : α + (d : K) = α + 0 := by simpa using this.symm
    exact add_left_cancel h1
  have hd_zmod : (d : ZMod p) = 0 := by
    apply (algebraMap (ZMod p) K).injective
    simpa using hd_zero
  have hpdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hd_zmod
  have hdp : d = p := Nat.le_antisymm hd_le (Nat.le_of_dvd hd_pos hpdvd)
  have hassoc : Associated g f := by
    obtain ⟨q, hq⟩ := hgdvd
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hne0 hq
    have hqdeg : q.natDegree = 0 := by
      have := congrArg natDegree hq
      rw [natDegree_mul hgirr.ne_zero hq0, hdeg] at this
      omega
    have hqu : IsUnit q := by
      rw [eq_C_of_natDegree_eq_zero hqdeg]
      exact isUnit_C.mpr (Ne.isUnit (by intro h; apply hq0; rw [eq_C_of_natDegree_eq_zero hqdeg, h, map_zero]))
    exact ⟨hqu.unit, hq.symm⟩
  exact hassoc.irreducible hgirr

instance instFactArtinSchreier (p : ℕ) [Fact p.Prime] :
    Fact (Irreducible (X ^ p - X - 1 : (ZMod p)[X])) := ⟨artinSchreier_irreducible p⟩

/-- Any proper subfield of `F = AdjoinRoot (X^p - X - 1)` has cardinality `p`. -/
theorem artinSchreier_proper_subfield_card (p : ℕ) [Fact p.Prime]
    (S : Subfield (AdjoinRoot (X ^ p - X - 1 : (ZMod p)[X]))) (hS : S ≠ ⊤) :
    Nat.card S = p := by
  set F := AdjoinRoot (X ^ p - X - 1 : (ZMod p)[X])
  have hp : p.Prime := Fact.out
  have hfd : FiniteDimensional (ZMod p) F := (AdjoinRoot.powerBasis (artinSchreier_monic p).ne_zero).finite
  have hfinF : Finite F := Module.finite_of_finite (ZMod p)
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ p := by
    let hpb := AdjoinRoot.powerBasis (artinSchreier_monic p).ne_zero
    have hfrF : Module.finrank (ZMod p) F = p := by
      rw [Module.finrank_eq_card_basis hpb.basis, Fintype.card_fin]
      exact (AdjoinRoot.powerBasis_dim (artinSchreier_monic p).ne_zero).trans (artinSchreier_natDegree p)
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := F), ZMod.card, hfrF]
  have hcharF : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hcharS : CharP S p := by
    rw [charP_iff]
    intro n
    rw [← S.subtype.injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff F p]
  let _ : Fintype S := Fintype.ofFinite S
  obtain ⟨d, hd_pos, hcardS⟩ := FiniteField.card S p
  have hcardF_S : Fintype.card F = Fintype.card S ^ Module.finrank S F :=
    Module.card_eq_pow_finrank (K := S) (V := F)
  rw [hcardF, hcardS, ← pow_mul] at hcardF_S
  have hmul : p = d * Module.finrank S F := Nat.pow_right_injective hp.two_le hcardF_S
  rcases (Nat.dvd_prime hp).mp ⟨Module.finrank S F, hmul⟩ with hd1 | hdp
  · rw [Nat.card_eq_fintype_card, hcardS, hd1, pow_one]
  · exfalso
    apply hS
    have hcard_eq : Fintype.card S = Fintype.card F := by
      rw [hcardF, hcardS, hdp]
    have hsurj : Function.Surjective S.subtype :=
      (Fintype.bijective_iff_injective_and_card S.subtype).mpr ⟨Subtype.val_injective, hcard_eq⟩ |>.2
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨y, hy⟩, rfl⟩ := hsurj x
    exact hy

private lemma char_zero_and_neg {F : Type*} [Field F] (χ : F → ℂ)
    (hχ_add : ∀ x y, χ (x + y) = χ x * χ y) (hχ_norm : ∀ x, ‖χ x‖ = 1) :
    χ 0 = 1 ∧ ∀ x, χ (-x) = starRingEnd ℂ (χ x) := by
  have hχ0 : χ 0 = 1 := by
    have h1 := hχ_add 0 0
    simp only [add_zero] at h1
    have hne : χ 0 ≠ 0 := by intro h; have := hχ_norm 0; simp [h] at this
    exact mul_left_cancel₀ hne (by simpa using h1.symm)
  refine ⟨hχ0, fun x => ?_⟩
  have h1 : χ x * χ (-x) = 1 := by rw [← hχ_add, add_neg_cancel, hχ0]
  have h2 : χ x * starRingEnd ℂ (χ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ_norm]; norm_num
  have hne : χ x ≠ 0 := by intro h; have := hχ_norm x; simp [h] at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma hadamard_E_both {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : F → ℂ)
    (hχ_add : ∀ x y, χ (x + y) = χ x * χ y)
    (hχ_neg : ∀ x, χ (-x) = starRingEnd ℂ (χ x))
    (hχ_orth : ∀ a : F, ∑ x : F, χ (a * x) = if a = 0 then (Fintype.card F : ℂ) else 0)
    (B : Finset (F × F)) (r s : F) (hr : r ≠ 0) (hs : s ≠ 0) :
    ‖∑ p ∈ B, ∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ≤
      (Fintype.card F : ℝ) * B.card := by
  set q := Fintype.card F
  have hsq : ‖∑ p ∈ B, ∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2 ≤
      (q : ℝ) ^ 2 * (B.card : ℝ) ^ 2 := by
    have hcs : ‖∑ p ∈ B, (∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2)))‖ ^ 2
        ≤ (B.card : ℝ) * ∑ p ∈ B, ‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2 := by
      calc ‖∑ p ∈ B, ∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2
          ≤ (∑ p ∈ B, ‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖) ^ 2 := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (B.card : ℝ) * ∑ p ∈ B, ‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2 := by
            simpa using sq_sum_le_card_mul_sum_sq (s := B)
              (f := fun p => ‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖)
    have huniv :
        (∑ p : F × F, ‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2 : ℝ) =
        (q : ℝ) ^ 2 * (B.card : ℝ) := by
      have hC : (∑ p : F × F, (‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2 : ℂ)) =
          (q : ℂ) ^ 2 * (B.card : ℂ) := by
        have hns : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := by
          intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        have hexp : ∀ x : F × F, (‖∑ p' ∈ B, χ (r * (x.1 * p'.1) + s * (x.2 * p'.2))‖ ^ 2 : ℂ) =
            ∑ p' ∈ B, ∑ p'' ∈ B, χ (r * (p'.1 - p''.1) * x.1) * χ (s * (p'.2 - p''.2) * x.2) := by
          intro x
          rw [hns, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p'' _ => ?_
          rw [← hχ_neg, ← hχ_add, ← hχ_add]; congr 1; ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        have h1 : ∀ p' ∈ B, ∑ x : F × F, ∑ p'' ∈ B,
            χ (r * (p'.1 - p''.1) * x.1) * χ (s * (p'.2 - p''.2) * x.2) = (q : ℂ) ^ 2 := by
          intro p' hp'
          rw [Finset.sum_comm]
          have h2 : ∀ p'' ∈ B, ∑ x : F × F,
              χ (r * (p'.1 - p''.1) * x.1) * χ (s * (p'.2 - p''.2) * x.2) =
              if p'' = p' then (q : ℂ) ^ 2 else 0 := by
            intro p'' _
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hχ_orth]
            by_cases h : p'' = p'
            · subst h; simp [sq]
            · by_cases h1' : p'.1 = p''.1
              · have h2' : p'.2 ≠ p''.2 := fun h2' => h (Prod.ext h1'.symm h2'.symm)
                have hne : s * (p'.2 - p''.2) ≠ 0 := mul_ne_zero hs (sub_ne_zero.mpr h2')
                simp [h, hne]
              · have hne : r * (p'.1 - p''.1) ≠ 0 := mul_ne_zero hr (sub_ne_zero.mpr h1')
                simp [h, hne]
          rw [Finset.sum_congr rfl h2]
          simp [hp']
        rw [Finset.sum_congr rfl h1]
        simp [mul_comm]
      exact_mod_cast hC
    calc ‖∑ p ∈ B, ∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2
        ≤ (B.card : ℝ) * ∑ p ∈ B, ‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2 := hcs
      _ ≤ (B.card : ℝ) * ∑ p : F × F, ‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)) (Nat.cast_nonneg _)
      _ = (q : ℝ) ^ 2 * (B.card : ℝ) ^ 2 := by rw [huniv]; ring
  nlinarith [norm_nonneg (∑ p ∈ B, ∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) B.card)]

private lemma hadamard_E_axis {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : F → ℂ)
    (hχ_add : ∀ x y, χ (x + y) = χ x * χ y)
    (hχ_neg : ∀ x, χ (-x) = starRingEnd ℂ (χ x))
    (hχ_orth : ∀ a : F, ∑ x : F, χ (a * x) = if a = 0 then (Fintype.card F : ℂ) else 0)
    (B : Finset (F × F)) (proj : F × F → F) (r : F) (hr : r ≠ 0)
    (hproj_le : ∀ a : F, (B.filter fun p => proj p = a).card ≤ Fintype.card F) :
    ‖∑ p ∈ B, ∑ p' ∈ B, χ (r * (proj p * proj p'))‖ ^ 2 ≤
      (Fintype.card F : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by
  set q := Fintype.card F
  let w : F → ℕ := fun a => (B.filter fun p => proj p = a).card
  have hw_sum : ∑ a : F, w a = B.card := by
    simp_rw [w, Finset.card_filter]; rw [Finset.sum_comm]; simp
  have hw_sq : ∑ a : F, ((w a : ℝ) ^ 2) ≤ (q : ℝ) * (B.card : ℝ) := by
    calc ∑ a : F, ((w a : ℝ) ^ 2)
        ≤ ∑ a : F, (q : ℝ) * (w a : ℝ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hle : (w a : ℝ) ≤ q := by exact_mod_cast hproj_le a
          have hnn : (0 : ℝ) ≤ (w a : ℝ) := Nat.cast_nonneg (w a)
          nlinarith
      _ = (q : ℝ) * (B.card : ℝ) := by
          rw [← Finset.mul_sum]; norm_cast; rw [hw_sum]
  have hE_rw : ∑ p ∈ B, ∑ p' ∈ B, χ (r * (proj p * proj p')) =
      ∑ a : F, (w a : ℂ) * ∑ b : F, (w b : ℂ) * χ (r * (a * b)) := by
    have hgroup : ∀ f : F → ℂ, ∑ p ∈ B, f (proj p) = ∑ a : F, (w a : ℂ) * f a := by
      intro f
      trans ∑ a : F, ∑ p ∈ B.filter (fun p => proj p = a), f (proj p)
      · rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ => Finset.mem_univ _)]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const, nsmul_eq_mul]
    rw [hgroup (fun a => ∑ p' ∈ B, χ (r * (a * proj p')))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hgroup (fun b => χ (r * (a * b)))]
  rw [hE_rw]
  have hcs :
      ‖∑ a : F, (w a : ℂ) * ∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2
      ≤ (∑ a : F, (w a : ℝ) ^ 2) * ∑ a : F, ‖∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2 := by
    calc ‖∑ a : F, (w a : ℂ) * ∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2
        ≤ (∑ a : F, (w a : ℝ) * ‖∑ b : F, (w b : ℂ) * χ (r * (a * b))‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_mul, Complex.norm_natCast]
      _ ≤ (∑ a : F, (w a : ℝ) ^ 2) * ∑ a : F, ‖∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hparseval :
      (∑ a : F, ‖∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2 : ℝ) = (q : ℝ) * ∑ b : F, (w b : ℝ) ^ 2 := by
    have hC : (∑ a : F, (‖∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2 : ℂ)) =
        (q : ℂ) * ∑ b : F, (w b : ℂ) ^ 2 := by
      have hns : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := by
        intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hexp : ∀ a : F, (‖∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2 : ℂ) =
          ∑ b : F, ∑ b' : F, ((w b : ℂ) * (w b' : ℂ)) * χ (r * (b - b') * a) := by
        intro a
        rw [hns, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [map_mul, Complex.conj_natCast, ← hχ_neg]
        calc ((w b : ℂ) * χ (r * (a * b))) * ((w b' : ℂ) * χ (-(r * (a * b'))))
            = ((w b : ℂ) * (w b' : ℂ)) * (χ (r * (a * b)) * χ (-(r * (a * b')))) := by ring
          _ = ((w b : ℂ) * (w b' : ℂ)) * χ (r * (b - b') * a) := by
              rw [← hχ_add]; congr 2; ring
      simp_rw [hexp]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ b' : F, ∑ a : F, ((w b : ℂ) * (w b' : ℂ)) * χ (r * (b - b') * a) =
          if b' = b then (q : ℂ) * (w b : ℂ) ^ 2 else 0 := by
        intro b'
        rw [← Finset.mul_sum, hχ_orth]
        by_cases h : b' = b
        · subst h; simp [sq, mul_comm]
        · have hne : r * (b - b') ≠ 0 := mul_ne_zero hr (sub_ne_zero.mpr (Ne.symm h))
          simp [h, hne]
      rw [Finset.sum_congr rfl fun b' _ => hinner b', Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_univ b)]
    exact_mod_cast hC
  calc ‖∑ a : F, (w a : ℂ) * ∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2
      ≤ (∑ a : F, (w a : ℝ) ^ 2) * ((q : ℝ) * ∑ b : F, (w b : ℝ) ^ 2) := by
        rw [← hparseval]; exact hcs
    _ = (q : ℝ) * (∑ a : F, (w a : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (q : ℝ) * ((q : ℝ) * (B.card : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hw_sq 2)
          (Nat.cast_nonneg (α := ℝ) q)
    _ = (q : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by ring

/-- 6-line Cauchy-Schwarz character bound: for ANY finite field `F` of cardinality `q`
and any `B : Finset (F × F)` with `3^2 * q^11 < B.card^6`, every `(u, v) : F × F`
lies in `3 (B ⊙ B)`. -/
theorem three_hadamard_sq_eq_univ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : F → ℂ)
    (hχ_add : ∀ x y, χ (x + y) = χ x * χ y)
    (hχ_norm : ∀ x, ‖χ x‖ = 1)
    (hχ_orth : ∀ a : F, ∑ x : F, χ (a * x) = if a = 0 then (Fintype.card F : ℂ) else 0)
    (B : Finset (F × F))
    (hB : 3 ^ 2 * (Fintype.card F) ^ 11 < B.card ^ 6)
    (u v : F) :
    ∃ p₁ ∈ B, ∃ q₁ ∈ B, ∃ p₂ ∈ B, ∃ q₂ ∈ B, ∃ p₃ ∈ B, ∃ q₃ ∈ B,
      p₁.1 * q₁.1 + p₂.1 * q₂.1 + p₃.1 * q₃.1 = u ∧
      p₁.2 * q₁.2 + p₂.2 * q₂.2 + p₃.2 * q₃.2 = v := by
  set q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  obtain ⟨hχ0, hχ_neg⟩ := char_zero_and_neg χ hχ_add hχ_norm
  let E : F × F → ℂ := fun rs =>
    ∑ p ∈ B, ∑ p' ∈ B, χ (rs.1 * (p.1 * p'.1) + rs.2 * (p.2 * p'.2))
  let cnt : ℕ :=
    ∑ p₁ ∈ B, ∑ q₁ ∈ B, ∑ p₂ ∈ B, ∑ q₂ ∈ B, ∑ p₃ ∈ B, ∑ q₃ ∈ B,
      if p₁.1 * q₁.1 + p₂.1 * q₂.1 + p₃.1 * q₃.1 = u ∧
         p₁.2 * q₁.2 + p₂.2 * q₂.2 + p₃.2 * q₃.2 = v then 1 else 0
  have hcount :
      ∑ rs : F × F, E rs ^ 3 * χ (-(rs.1 * u) + -(rs.2 * v)) = (q : ℂ) ^ 2 * (cnt : ℂ) := by
    have hE3 : ∀ rs : F × F, E rs ^ 3 * χ (-(rs.1 * u) + -(rs.2 * v)) =
        ∑ p₁ ∈ B, ∑ q₁ ∈ B, ∑ p₂ ∈ B, ∑ q₂ ∈ B, ∑ p₃ ∈ B, ∑ q₃ ∈ B,
          χ (rs.1 * (p₁.1 * q₁.1 + p₂.1 * q₂.1 + p₃.1 * q₃.1 - u)) *
          χ (rs.2 * (p₁.2 * q₁.2 + p₂.2 * q₂.2 + p₃.2 * q₃.2 - v)) := by
      intro ⟨r, s⟩
      simp only [E, pow_three, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ =>
        Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ =>
        Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun q₃ _ => ?_
      simp only [← hχ_add]
      congr 1; ring
    have hinner :
        ∑ rs : F × F, E rs ^ 3 * χ (-(rs.1 * u) + -(rs.2 * v)) =
        ∑ p₁ ∈ B, ∑ q₁ ∈ B, ∑ p₂ ∈ B, ∑ q₂ ∈ B, ∑ p₃ ∈ B, ∑ q₃ ∈ B,
          (if p₁.1 * q₁.1 + p₂.1 * q₂.1 + p₃.1 * q₃.1 = u then (q : ℂ) else 0) *
          (if p₁.2 * q₁.2 + p₂.2 * q₂.2 + p₃.2 * q₃.2 = v then (q : ℂ) else 0) := by
      simp_rw [hE3]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₃ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₃ _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have horth' : ∀ a : F, ∑ r : F, χ (r * a) = if a = 0 then (q : ℂ) else 0 :=
        fun a => by simpa [mul_comm] using hχ_orth a
      simp only [horth', sub_eq_zero]
    rw [hinner]
    simp only [cnt, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ =>
      Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ =>
      Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun q₃ _ => ?_
    by_cases h1 : p₁.1 * q₁.1 + p₂.1 * q₂.1 + p₃.1 * q₃.1 = u <;>
      by_cases h2 : p₁.2 * q₁.2 + p₂.2 * q₂.2 + p₃.2 * q₃.2 = v <;>
      simp [h1, h2, sq]
  have hE_fst : ∀ r : F, r ≠ 0 → ‖E (r, 0)‖ ^ 2 ≤ (q : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by
    intro r hr
    have hle : ∀ a : F, (B.filter fun p => p.1 = a).card ≤ q := fun a =>
      (Finset.card_le_card (s := B.filter fun p => p.1 = a)
        (t := Finset.univ.image fun b : F => (a, b))
        (fun p hp => Finset.mem_image.mpr
          ⟨p.2, Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp hp).2.symm rfl⟩)).trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ]))
    have heq : E (r, 0) = ∑ p ∈ B, ∑ p' ∈ B, χ (r * (p.1 * p'.1)) := by
      simp only [E, zero_mul, add_zero]
    rw [heq]; exact hadamard_E_axis χ hχ_add hχ_neg hχ_orth B Prod.fst r hr hle
  have hE_snd : ∀ s : F, s ≠ 0 → ‖E (0, s)‖ ^ 2 ≤ (q : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by
    intro s hs
    have hle : ∀ a : F, (B.filter fun p => p.2 = a).card ≤ q := fun a =>
      (Finset.card_le_card (s := B.filter fun p => p.2 = a)
        (t := Finset.univ.image fun b : F => (b, a))
        (fun p hp => Finset.mem_image.mpr
          ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2.symm⟩)).trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ]))
    have heq : E (0, s) = ∑ p ∈ B, ∑ p' ∈ B, χ (s * (p.2 * p'.2)) := by
      simp only [E, zero_mul, zero_add]
    rw [heq]; exact hadamard_E_axis χ hχ_add hχ_neg hχ_orth B Prod.snd s hs hle
  have hE00 : E (0, 0) = (B.card : ℂ) ^ 2 := by simp [E, hχ0, sq]
  have hmain : E (0, 0) ^ 3 * χ (-(0 * u) + -(0 * v)) = (B.card : ℂ) ^ 6 := by
    rw [hE00]; simp [hχ0]; ring
  have herr :
      ‖∑ rs ∈ Finset.univ.erase (0, 0), E rs ^ 3 * χ (-(rs.1 * u) + -(rs.2 * v))‖
      < (B.card : ℝ) ^ 6 := by
    have h1 : ‖∑ rs ∈ Finset.univ.erase (0, 0), E rs ^ 3 * χ (-(rs.1 * u) + -(rs.2 * v))‖
        ≤ ∑ rs ∈ Finset.univ.erase (0, 0), ‖E rs‖ ^ 3 := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun rs _ => ?_
      rw [norm_mul, norm_pow, hχ_norm, mul_one]
    have h2 : ∑ rs ∈ Finset.univ.erase (0, 0), ‖E rs‖ ^ 3
        ≤ 3 * Real.sqrt (q : ℝ) ^ 11 * (B.card : ℝ) ^ 3 := by
      have hqR : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have hBR : (0 : ℝ) ≤ B.card := Nat.cast_nonneg B.card
      have hsq_q : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hqR
      have hbound_each : ∀ rs : F × F,
          (if ¬(rs.1 = 0 ∧ rs.2 = 0) then ‖E rs‖ ^ 3 else (0 : ℝ)) ≤
          (if rs.1 ≠ 0 ∧ rs.2 = 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0) +
          (if rs.1 = 0 ∧ rs.2 ≠ 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0) +
          (if rs.1 ≠ 0 ∧ rs.2 ≠ 0 then (q : ℝ) ^ 3 * (B.card : ℝ) ^ 3 else 0) := by
        intro ⟨r, s⟩
        by_cases hr : r = 0 <;> by_cases hs : s = 0
        · simp [hr, hs]
        · subst hr
          simp only [ne_eq, not_true_eq_false, false_and, ite_false, true_and, hs, not_false_eq_true,
            ite_true, zero_add, add_zero]
          have hle := hE_snd s hs
          have hle1 : ‖E (0, s)‖ ≤ Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ) := by
            have hsq2 : (Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ)) ^ 2 = (q : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by
              calc (Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ)) ^ 2
                  = (Real.sqrt (q : ℝ) ^ 2) ^ 3 * (B.card : ℝ) ^ 2 := by ring
                _ = (q : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by rw [hsq_q]
            exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq2.symm ▸ hle)
          calc ‖E (0, s)‖ ^ 3 ≤ (Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ)) ^ 3 := by gcongr
            _ = Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 := by ring
        · subst hs
          simp only [ne_eq, hr, not_false_eq_true, and_true, and_false, not_true_eq_false,
            ite_true, ite_false, add_zero]
          have hle := hE_fst r hr
          have hle1 : ‖E (r, 0)‖ ≤ Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ) := by
            have hsq2 : (Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ)) ^ 2 = (q : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by
              calc (Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ)) ^ 2
                  = (Real.sqrt (q : ℝ) ^ 2) ^ 3 * (B.card : ℝ) ^ 2 := by ring
                _ = (q : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by rw [hsq_q]
            exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq2.symm ▸ hle)
          calc ‖E (r, 0)‖ ^ 3 ≤ (Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ)) ^ 3 := by gcongr
            _ = Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 := by ring
        · simp only [ne_eq, hr, hs, not_false_eq_true, and_self, and_false, false_and,
            ite_true, ite_false, zero_add]
          have hle := hadamard_E_both χ hχ_add hχ_neg hχ_orth B r s hr hs
          calc ‖E (r, s)‖ ^ 3 ≤ ((q : ℝ) * (B.card : ℝ)) ^ 3 := by gcongr
            _ = (q : ℝ) ^ 3 * (B.card : ℝ) ^ 3 := by ring
      have hsum_er : ∑ rs ∈ Finset.univ.erase (0, 0), ‖E rs‖ ^ 3 =
          ∑ rs : F × F, (if ¬(rs.1 = 0 ∧ rs.2 = 0) then ‖E rs‖ ^ 3 else (0 : ℝ)) := by
        rw [← Finset.sum_filter]
        have : Finset.univ.filter (fun rs : F × F => ¬(rs.1 = 0 ∧ rs.2 = 0)) = Finset.univ.erase (0, 0) := by
          ext ⟨r, s⟩; simp [Prod.ext_iff]
        rw [this]
      rw [hsum_er]
      calc ∑ rs : F × F, (if ¬(rs.1 = 0 ∧ rs.2 = 0) then ‖E rs‖ ^ 3 else (0 : ℝ))
          ≤ ∑ rs : F × F, ((if rs.1 ≠ 0 ∧ rs.2 = 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0) +
              (if rs.1 = 0 ∧ rs.2 ≠ 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0) +
              (if rs.1 ≠ 0 ∧ rs.2 ≠ 0 then (q : ℝ) ^ 3 * (B.card : ℝ) ^ 3 else 0)) :=
            Finset.sum_le_sum fun rs _ => hbound_each rs
        _ ≤ (q : ℝ) * (Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3) +
            (q : ℝ) * (Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3) +
            (q : ℝ) ^ 2 * ((q : ℝ) ^ 3 * (B.card : ℝ) ^ 3) := by
            simp only [Finset.sum_add_distrib]
            have hA : ∑ rs : F × F, (if rs.1 ≠ 0 ∧ rs.2 = 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0)
                ≤ (q : ℝ) * (Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3) := by
              rw [Fintype.sum_prod_type]
              calc ∑ r : F, ∑ s : F, (if r ≠ 0 ∧ s = 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0)
                  ≤ ∑ _r : F, Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 := by
                    refine Finset.sum_le_sum fun r _ => ?_
                    by_cases hr : r = 0
                    · simp [hr]; positivity
                    · simp [hr]
                _ = (q : ℝ) * (Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3) := by simp [q]
            have hB' : ∑ rs : F × F, (if rs.1 = 0 ∧ rs.2 ≠ 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0)
                ≤ (q : ℝ) * (Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3) := by
              rw [Fintype.sum_prod_type]
              calc ∑ r : F, ∑ s : F, (if r = 0 ∧ s ≠ 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0)
                  ≤ ∑ _s : F, Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_le_sum fun s _ => ?_
                    by_cases hs : s = 0
                    · simp [hs]; positivity
                    · simp [hs]
                _ = (q : ℝ) * (Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3) := by simp [q]
            have hC' : ∑ rs : F × F, (if rs.1 ≠ 0 ∧ rs.2 ≠ 0 then (q : ℝ) ^ 3 * (B.card : ℝ) ^ 3 else 0)
                ≤ (q : ℝ) ^ 2 * ((q : ℝ) ^ 3 * (B.card : ℝ) ^ 3) := by
              calc ∑ rs : F × F, (if rs.1 ≠ 0 ∧ rs.2 ≠ 0 then (q : ℝ) ^ 3 * (B.card : ℝ) ^ 3 else 0)
                  ≤ ∑ _rs : F × F, (q : ℝ) ^ 3 * (B.card : ℝ) ^ 3 := by
                    refine Finset.sum_le_sum fun rs _ => ?_
                    split_ifs
                    · exact le_rfl
                    · positivity
                _ = (q : ℝ) ^ 2 * ((q : ℝ) ^ 3 * (B.card : ℝ) ^ 3) := by simp [q, sq]
            linarith
        _ ≤ 3 * Real.sqrt (q : ℝ) ^ 11 * (B.card : ℝ) ^ 3 := by
            have h11 : (q : ℝ) * Real.sqrt (q : ℝ) ^ 9 = Real.sqrt (q : ℝ) ^ 11 := by
              calc (q : ℝ) * Real.sqrt (q : ℝ) ^ 9
                  = Real.sqrt (q : ℝ) ^ 2 * Real.sqrt (q : ℝ) ^ 9 := by rw [hsq_q]
                _ = Real.sqrt (q : ℝ) ^ 11 := by ring
            have h10 : (q : ℝ) ^ 2 * (q : ℝ) ^ 3 ≤ Real.sqrt (q : ℝ) ^ 11 := by
              have hq1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
                rw [Real.one_le_sqrt]; exact_mod_cast hq_pos
              calc (q : ℝ) ^ 2 * (q : ℝ) ^ 3
                  = (Real.sqrt (q : ℝ) ^ 2) ^ 5 := by rw [hsq_q]; ring
                _ = Real.sqrt (q : ℝ) ^ 10 * 1 := by ring
                _ ≤ Real.sqrt (q : ℝ) ^ 10 * Real.sqrt (q : ℝ) := by gcongr
                _ = Real.sqrt (q : ℝ) ^ 11 := by ring
            nlinarith [pow_nonneg hBR 3]
    have hstrict : 3 * Real.sqrt (q : ℝ) ^ 11 * (B.card : ℝ) ^ 3 < (B.card : ℝ) ^ 6 := by
      have hB_pos : 0 < (B.card : ℝ) := by
        have hpos : 0 < B.card ^ 6 := lt_of_le_of_lt (Nat.zero_le _) hB
        exact_mod_cast (Nat.pos_of_ne_zero (by intro h; simp [h] at hpos))
      have hB_lt : (3 * Real.sqrt (q : ℝ) ^ 11) ^ 2 < ((B.card : ℝ) ^ 3) ^ 2 := by
        have hsq11 : (3 * Real.sqrt (q : ℝ) ^ 11) ^ 2 = (3 ^ 2 : ℝ) * (q : ℝ) ^ 11 := by
          calc (3 * Real.sqrt (q : ℝ) ^ 11) ^ 2
              = 3 ^ 2 * (Real.sqrt (q : ℝ) ^ 2) ^ 11 := by ring
            _ = 3 ^ 2 * (q : ℝ) ^ 11 := by rw [Real.sq_sqrt (Nat.cast_nonneg q)]
        rw [hsq11]
        have hBr : ((3 ^ 2 * q ^ 11 : ℕ) : ℝ) < ((B.card ^ 6 : ℕ) : ℝ) := by exact_mod_cast hB
        push_cast at hBr
        linarith [show ((B.card : ℝ) ^ 3) ^ 2 = (B.card : ℝ) ^ 6 by ring]
      have h3lt : 3 * Real.sqrt (q : ℝ) ^ 11 < (B.card : ℝ) ^ 3 := by
        nlinarith [pow_nonneg (Real.sqrt_nonneg (q : ℝ)) 11, pow_pos hB_pos 3]
      nlinarith [pow_pos hB_pos 3]
    exact lt_of_le_of_lt (h1.trans h2) hstrict
  have hne0 : cnt ≠ 0 := by
    intro hzero
    rw [hzero, Nat.cast_zero, mul_zero] at hcount
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun rs : F × F => E rs ^ 3 * χ (-(rs.1 * u) + -(rs.2 * v))) (Finset.mem_univ (0, 0))
    rw [hmain, hcount] at hsplit
    have heq : (B.card : ℂ) ^ 6 = -(∑ rs ∈ Finset.univ.erase (0, 0), E rs ^ 3 * χ (-(rs.1 * u) + -(rs.2 * v))) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hnorm := congrArg norm heq
    rw [norm_neg, norm_pow, Complex.norm_natCast] at hnorm
    linarith
  obtain ⟨p₁, hp₁, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  obtain ⟨q₁, hq₁, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨p₂, hp₂, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  obtain ⟨q₂, hq₂, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
  obtain ⟨p₃, hp₃, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero h4
  obtain ⟨q₃, hq₃, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5
  by_contra hnone
  push Not at hnone
  exact h6 (if_neg fun ⟨ha, hb⟩ => hnone p₁ hp₁ q₁ hq₁ p₂ hp₂ q₂ hq₂ p₃ hp₃ q₃ hq₃ ha hb)

end LeafDExp


end Mod_LeafD_Experiment

section Mod_LeafD_BSG

open scoped BigOperators Pointwise
open Finset

namespace LeafDBSG

/-! ### Part 1: Elementary Bipartite 3-Path Lemma (Sudakov–Szemerédi–Vu / Lovett) -/

/-- Given a bipartite graph `E ⊆ A ×ˢ B` with `#E ≥ δ * #A * #B` (`0 < δ ≤ 1`),
there exist `A' ⊆ A` and `B' ⊆ B` with `#A' ≥ (δ / 8) * #A`, `#B' ≥ (δ / 4) * #B`,
such that EVERY `(a, b) ∈ A' ×ˢ B'` has at least `(δ ^ 5 / 4096) * #A * #B`
3-paths `(a, b₁), (a₁, b₁), (a₁, b) ∈ E`. -/
theorem bipartite_three_paths {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (E : Finset (α × β))
    (hEsub : E ⊆ A ×ˢ B) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hEcard : δ * (#A : ℝ) * (#B : ℝ) ≤ (#E : ℝ)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (δ / 8) * (#A : ℝ) ≤ (#A' : ℝ) ∧
      (δ / 4) * (#B : ℝ) ≤ (#B' : ℝ) ∧
      (∀ a ∈ A', (δ / 2) * (#B : ℝ) ≤ ((B.filter fun b => (a, b) ∈ E).card : ℝ)) ∧
      ∀ a ∈ A', ∀ b ∈ B',
        (δ ^ 5 / 4096) * (#A : ℝ) * (#B : ℝ) ≤
          ((((A ×ˢ B).filter fun p => (a, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, b) ∈ E).card : ℕ) : ℝ) := by
  by_cases hAB0 : #A = 0 ∨ #B = 0
  · rcases hAB0 with hA0 | hB0
    · refine ⟨∅, empty_subset _, B, Subset.rfl, ?_, ?_, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
      · simp [hA0]
      · nlinarith [Nat.cast_nonneg (α := ℝ) #B]
    · refine ⟨A, Subset.rfl, ∅, empty_subset _, ?_, ?_, fun a _ => by simp [Finset.card_eq_zero.mp hB0], fun _ _ _ h => (notMem_empty _ h).elim⟩
      · nlinarith [Nat.cast_nonneg (α := ℝ) #A]
      · simp [hB0]
  push Not at hAB0
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB0.1)
  have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB0.2)
  have hBne : B.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hAB0.2)
  let degA : α → ℕ := fun a => (B.filter fun b => (a, b) ∈ E).card
  let A₁ : Finset α := A.filter fun a => (δ / 2) * (#B : ℝ) ≤ (degA a : ℝ)
  have hA₁_sub : A₁ ⊆ A := Finset.filter_subset _ _
  have hE_eq_sum : (#E : ℝ) = ∑ a ∈ A, (degA a : ℝ) := by
    have hnat : #E = ∑ a ∈ A, degA a := by
      have h1 : E = (A ×ˢ B).filter (· ∈ E) := by
        ext p; simp only [Finset.mem_filter]
        exact ⟨fun hp => ⟨hEsub hp, hp⟩, fun ⟨_, hp⟩ => hp⟩
      rw [h1, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [degA, Finset.card_filter]
    exact_mod_cast hnat
  let N : β → Finset α := fun b => A₁.filter fun a => (a, b) ∈ E
  have hsum_N : (δ / 2) * (#A : ℝ) * (#B : ℝ) ≤ ∑ b ∈ B, (#(N b) : ℝ) := by
    have hswap : ∑ b ∈ B, #(N b) = ∑ a ∈ A₁, degA a := by
      simp only [N, degA, Finset.card_filter]
      rw [Finset.sum_comm]
    have hswapR : ∑ b ∈ B, (#(N b) : ℝ) = ∑ a ∈ A₁, (degA a : ℝ) := by exact_mod_cast hswap
    rw [hswapR]
    have hsplit : ∑ a ∈ A, (degA a : ℝ) = ∑ a ∈ A₁, (degA a : ℝ) + ∑ a ∈ A \ A₁, (degA a : ℝ) := by
      rw [← Finset.sum_sdiff hA₁_sub, add_comm]
    have hrest : ∑ a ∈ A \ A₁, (degA a : ℝ) ≤ (#A : ℝ) * ((δ / 2) * (#B : ℝ)) := by
      calc ∑ a ∈ A \ A₁, (degA a : ℝ)
          ≤ ∑ _a ∈ A \ A₁, ((δ / 2) * (#B : ℝ)) := Finset.sum_le_sum fun a ha => by
            have hnot : ¬ ((δ / 2) * (#B : ℝ) ≤ (degA a : ℝ)) := fun hge =>
              (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hge⟩)
            linarith
        _ = (#(A \ A₁) : ℝ) * ((δ / 2) * (#B : ℝ)) := by simp
        _ ≤ (#A : ℝ) * ((δ / 2) * (#B : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
              (mul_nonneg (by linarith) hBpos.le)
    linarith
  let common : α → α → ℕ := fun a a' => (B.filter fun b => (a, b) ∈ E ∧ (a', b) ∈ E).card
  let Bad : Finset (α × α) := (A₁ ×ˢ A₁).filter fun p => (common p.1 p.2 : ℝ) < (δ ^ 3 / 128) * (#B : ℝ)
  let Y : β → ℕ := fun b => ((N b ×ˢ N b).filter fun p => p ∈ Bad).card
  have hsum_Nsq : (δ ^ 2 / 4) * (#A : ℝ) ^ 2 * (#B : ℝ) ≤ ∑ b ∈ B, (#(N b) : ℝ) ^ 2 := by
    have hcs : (∑ b ∈ B, (#(N b) : ℝ)) ^ 2 ≤ (#B : ℝ) * ∑ b ∈ B, (#(N b) : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsq : ((δ / 2) * (#A : ℝ) * (#B : ℝ)) ^ 2 ≤ (#B : ℝ) * ∑ b ∈ B, (#(N b) : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by linarith) hApos.le) hBpos.le) hsum_N 2).trans hcs
    have hmul : (#B : ℝ) * ((δ ^ 2 / 4) * (#A : ℝ) ^ 2 * (#B : ℝ)) ≤ (#B : ℝ) * ∑ b ∈ B, (#(N b) : ℝ) ^ 2 := by
      linarith [show ((δ / 2) * (#A : ℝ) * (#B : ℝ)) ^ 2 = (#B : ℝ) * ((δ ^ 2 / 4) * (#A : ℝ) ^ 2 * (#B : ℝ)) by ring]
    exact le_of_mul_le_mul_left hmul hBpos
  have hsum_Y : ∑ b ∈ B, (Y b : ℝ) ≤ (δ ^ 3 / 128) * (#A : ℝ) ^ 2 * (#B : ℝ) := by
    have hY_eq : ∑ b ∈ B, Y b = ∑ p ∈ Bad, common p.1 p.2 := by
      have h1 : ∀ b ∈ B, Y b = ∑ p ∈ Bad, if p.1 ∈ N b ∧ p.2 ∈ N b then 1 else 0 := by
        intro b _
        simp only [Y, Finset.card_filter]
        have hsub : Bad ⊆ A₁ ×ˢ A₁ := Finset.filter_subset _ _
        have hNb_sub : N b ×ˢ N b ⊆ A₁ ×ˢ A₁ :=
          Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hsum1 : ∑ x ∈ N b ×ˢ N b, (if x ∈ Bad then 1 else 0) =
            ((A₁ ×ˢ A₁).filter fun x => x ∈ Bad ∧ x ∈ N b ×ˢ N b).card := by
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
          congr 1; ext x; simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨hNb_sub h1, h2, h1⟩, fun ⟨_, h2, h1⟩ => ⟨h1, h2⟩⟩
        have hsum2 : ∑ p ∈ Bad, (if p.1 ∈ N b ∧ p.2 ∈ N b then 1 else 0) =
            ((A₁ ×ˢ A₁).filter fun x => x ∈ Bad ∧ x ∈ N b ×ˢ N b).card := by
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
          congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨fun ⟨h1, h2⟩ => ⟨Finset.mem_product.mp (hsub h1), h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
        exact hsum1.trans hsum2.symm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpA : p.1 ∈ A₁ ∧ p.2 ∈ A₁ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      simp only [common, Finset.card_filter, N, Finset.mem_filter, hpA.1, hpA.2, true_and]
    have hY_eqR : ∑ b ∈ B, (Y b : ℝ) = ∑ p ∈ Bad, (common p.1 p.2 : ℝ) := by exact_mod_cast hY_eq
    rw [hY_eqR]
    calc ∑ p ∈ Bad, (common p.1 p.2 : ℝ)
        ≤ ∑ _p ∈ Bad, ((δ ^ 3 / 128) * (#B : ℝ)) := Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.le
      _ = (#Bad : ℝ) * ((δ ^ 3 / 128) * (#B : ℝ)) := by simp
      _ ≤ (#A : ℝ) ^ 2 * ((δ ^ 3 / 128) * (#B : ℝ)) := by
          have hcard : #Bad ≤ #A ^ 2 := by
            calc #Bad ≤ #(A₁ ×ˢ A₁) := Finset.card_le_card (Finset.filter_subset _ _)
              _ = #A₁ * #A₁ := Finset.card_product _ _
              _ ≤ #A * #A := Nat.mul_le_mul (Finset.card_le_card hA₁_sub) (Finset.card_le_card hA₁_sub)
              _ = #A ^ 2 := (sq _).symm
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (div_nonneg (pow_nonneg hδ0.le 3) (by norm_num)) hBpos.le)
      _ = (δ ^ 3 / 128) * (#A : ℝ) ^ 2 * (#B : ℝ) := by ring
  let score : β → ℝ := fun b => (#(N b) : ℝ) ^ 2 - (16 / δ) * (Y b : ℝ)
  have hsum_score : (δ ^ 2 / 8) * (#A : ℝ) ^ 2 * (#B : ℝ) ≤ ∑ b ∈ B, score b := by
    simp only [score, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h16Y : (16 / δ) * ∑ b ∈ B, (Y b : ℝ) ≤ (δ ^ 2 / 8) * (#A : ℝ) ^ 2 * (#B : ℝ) := by
      calc (16 / δ) * ∑ b ∈ B, (Y b : ℝ)
          ≤ (16 / δ) * ((δ ^ 3 / 128) * (#A : ℝ) ^ 2 * (#B : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_Y (div_nonneg (by norm_num) hδ0.le)
        _ = (δ ^ 2 / 8) * (#A : ℝ) ^ 2 * (#B : ℝ) := by field_simp [hδ0.ne']; ring
    linarith
  obtain ⟨b₀, hb₀, hb₀max⟩ := Finset.exists_max_image B score hBne
  have hscore_b₀ : (δ ^ 2 / 8) * (#A : ℝ) ^ 2 ≤ score b₀ := by
    have hle : ∑ b ∈ B, score b ≤ (#B : ℝ) * score b₀ := by
      calc ∑ b ∈ B, score b ≤ ∑ _b ∈ B, score b₀ := Finset.sum_le_sum fun b hb => hb₀max b hb
        _ = (#B : ℝ) * score b₀ := by simp
    have hmul : (#B : ℝ) * ((δ ^ 2 / 8) * (#A : ℝ) ^ 2) ≤ (#B : ℝ) * score b₀ := by linarith
    exact le_of_mul_le_mul_left hmul hBpos
  set N₀ := N b₀
  have hN₀_sub : N₀ ⊆ A₁ := Finset.filter_subset _ _
  have hN₀_card : (δ / 4) * (#A : ℝ) ≤ (#N₀ : ℝ) := by
    have hsq : ((δ / 4) * (#A : ℝ)) ^ 2 ≤ (#N₀ : ℝ) ^ 2 := by
      have hYnn : (0 : ℝ) ≤ (16 / δ) * (Y b₀ : ℝ) := mul_nonneg (div_nonneg (by norm_num) hδ0.le) (Nat.cast_nonneg _)
      have h1 : (δ ^ 2 / 8) * (#A : ℝ) ^ 2 ≤ (#N₀ : ℝ) ^ 2 - (16 / δ) * (Y b₀ : ℝ) := hscore_b₀
      have h2 : (0 : ℝ) ≤ (δ ^ 2 / 16) * (#A : ℝ) ^ 2 := mul_nonneg (div_nonneg (pow_nonneg hδ0.le 2) (by norm_num)) (pow_nonneg hApos.le 2)
      linarith [show ((δ / 4) * (#A : ℝ)) ^ 2 = (δ ^ 2 / 16) * (#A : ℝ) ^ 2 by ring]
    exact (sq_le_sq₀ (mul_nonneg (by linarith) hApos.le) (Nat.cast_nonneg _)).mp hsq
  have hN₀_pos : (0 : ℝ) < (#N₀ : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) hApos) hN₀_card
  have hY₀_le : (16 / δ) * (Y b₀ : ℝ) ≤ (#N₀ : ℝ) ^ 2 := by
    have h1 : (0 : ℝ) ≤ (δ ^ 2 / 8) * (#A : ℝ) ^ 2 := mul_nonneg (div_nonneg (pow_nonneg hδ0.le 2) (by norm_num)) (pow_nonneg hApos.le 2)
    have h2 : (δ ^ 2 / 8) * (#A : ℝ) ^ 2 ≤ (#N₀ : ℝ) ^ 2 - (16 / δ) * (Y b₀ : ℝ) := hscore_b₀
    linarith
  let badDeg : α → ℕ := fun a => (N₀.filter fun a' => (a, a') ∈ Bad).card
  let A' : Finset α := N₀.filter fun a => (badDeg a : ℝ) ≤ (δ / 8) * (#N₀ : ℝ)
  let B' : Finset β := B.filter fun b => (δ / 4) * (#N₀ : ℝ) ≤ (#(N b ∩ N₀) : ℝ)
  have hA'_sub : A' ⊆ A := (Finset.filter_subset _ _).trans (hN₀_sub.trans hA₁_sub)
  have hB'_sub : B' ⊆ B := Finset.filter_subset _ _
  have hA'_card : (δ / 8) * (#A : ℝ) ≤ (#A' : ℝ) := by
    have hbad_sum : ∑ a ∈ N₀, badDeg a = Y b₀ := by
      simp only [badDeg, Y, Finset.card_filter, Finset.sum_product]; rfl
    have hbad_sumR : ∑ a ∈ N₀, (badDeg a : ℝ) = (Y b₀ : ℝ) := by exact_mod_cast hbad_sum
    have hmarkov : (#(N₀ \ A') : ℝ) * ((δ / 8) * (#N₀ : ℝ)) ≤ (Y b₀ : ℝ) := by
      calc (#(N₀ \ A') : ℝ) * ((δ / 8) * (#N₀ : ℝ))
          = ∑ _a ∈ N₀ \ A', ((δ / 8) * (#N₀ : ℝ)) := by simp
        _ ≤ ∑ a ∈ N₀ \ A', (badDeg a : ℝ) := Finset.sum_le_sum fun a ha => by
            have hnot : ¬ ((badDeg a : ℝ) ≤ (δ / 8) * (#N₀ : ℝ)) := fun hle =>
              (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hle⟩)
            linarith
        _ ≤ ∑ a ∈ N₀, (badDeg a : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
        _ = (Y b₀ : ℝ) := hbad_sumR
    have hY_half : (Y b₀ : ℝ) ≤ (δ / 16) * (#N₀ : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hY₀_le (show (0 : ℝ) ≤ δ / 16 by linarith)
      have hcancel : (δ / 16) * ((16 / δ) * (Y b₀ : ℝ)) = (Y b₀ : ℝ) := by field_simp [hδ0.ne']
      linarith
    have hdiff_le : (#(N₀ \ A') : ℝ) ≤ (1 / 2) * (#N₀ : ℝ) := by
      have h1 : (#(N₀ \ A') : ℝ) * ((δ / 8) * (#N₀ : ℝ)) ≤ ((1 / 2) * (#N₀ : ℝ)) * ((δ / 8) * (#N₀ : ℝ)) := by
        linarith [show ((1 / 2) * (#N₀ : ℝ)) * ((δ / 8) * (#N₀ : ℝ)) = (δ / 16) * (#N₀ : ℝ) ^ 2 by ring]
      exact le_of_mul_le_mul_right h1 (mul_pos (by linarith) hN₀_pos)
    have hcard_sdiff : (#(N₀ \ A') : ℝ) + (#A' : ℝ) = (#N₀ : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ N₀)
    linarith
  have hB'_card : (δ / 4) * (#B : ℝ) ≤ (#B' : ℝ) := by
    have hsum_inter : ∑ b ∈ B, #(N b ∩ N₀) = ∑ a ∈ N₀, degA a := by
      have h1 : ∀ b ∈ B, #(N b ∩ N₀) = ∑ a ∈ N₀, if (a, b) ∈ E then 1 else 0 := by
        intro b _
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        congr 1; ext a; simp only [Finset.mem_inter, Finset.mem_filter, N]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h3, h2⟩ => ⟨⟨hN₀_sub h3, h2⟩, h3⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [degA, Finset.card_filter]
    have hsum_low : (δ / 2) * (#N₀ : ℝ) * (#B : ℝ) ≤ ∑ b ∈ B, (#(N b ∩ N₀) : ℝ) := by
      have heq : ∑ b ∈ B, (#(N b ∩ N₀) : ℝ) = ∑ a ∈ N₀, (degA a : ℝ) := by exact_mod_cast hsum_inter
      rw [heq]
      calc (δ / 2) * (#N₀ : ℝ) * (#B : ℝ)
          = ∑ _a ∈ N₀, ((δ / 2) * (#B : ℝ)) := by simp; ring
        _ ≤ ∑ a ∈ N₀, (degA a : ℝ) := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (hN₀_sub ha)).2
    have hsplit : ∑ b ∈ B, (#(N b ∩ N₀) : ℝ) ≤ (#B' : ℝ) * (#N₀ : ℝ) + (#B : ℝ) * ((δ / 4) * (#N₀ : ℝ)) := by
      have h1 : ∑ b ∈ B, (#(N b ∩ N₀) : ℝ) =
          ∑ b ∈ B', (#(N b ∩ N₀) : ℝ) + ∑ b ∈ B \ B', (#(N b ∩ N₀) : ℝ) := by
        rw [← Finset.sum_sdiff hB'_sub, add_comm]
      rw [h1]
      have hl : ∑ b ∈ B', (#(N b ∩ N₀) : ℝ) ≤ (#B' : ℝ) * (#N₀ : ℝ) := by
        calc ∑ b ∈ B', (#(N b ∩ N₀) : ℝ)
            ≤ ∑ _b ∈ B', (#N₀ : ℝ) := Finset.sum_le_sum fun b _ => Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
          _ = (#B' : ℝ) * (#N₀ : ℝ) := by simp
      have hr : ∑ b ∈ B \ B', (#(N b ∩ N₀) : ℝ) ≤ (#B : ℝ) * ((δ / 4) * (#N₀ : ℝ)) := by
        calc ∑ b ∈ B \ B', (#(N b ∩ N₀) : ℝ)
            ≤ ∑ _b ∈ B \ B', ((δ / 4) * (#N₀ : ℝ)) := Finset.sum_le_sum fun b hb => by
              have hnot : ¬ ((δ / 4) * (#N₀ : ℝ) ≤ (#(N b ∩ N₀) : ℝ)) := fun hge =>
                (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hge⟩)
              linarith
          _ = (#(B \ B') : ℝ) * ((δ / 4) * (#N₀ : ℝ)) := by simp
          _ ≤ (#B : ℝ) * ((δ / 4) * (#N₀ : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
                (mul_nonneg (by linarith) hN₀_pos.le)
      linarith
    have hmul : ((δ / 4) * (#B : ℝ)) * (#N₀ : ℝ) ≤ (#B' : ℝ) * (#N₀ : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hN₀_pos
  -- Step 5: Every (a, b) ∈ A' × B' has ≥ (δ^5 / 4096) * #A * #B 3-paths!
  refine ⟨A', hA'_sub, B', hB'_sub, hA'_card, hB'_card,
    fun a ha => (Finset.mem_filter.mp (hN₀_sub (Finset.mem_filter.mp ha).1)).2,
    fun a ha b hb => ?_⟩
  have haN₀ : a ∈ N₀ := (Finset.mem_filter.mp ha).1
  have haBad : (badDeg a : ℝ) ≤ (δ / 8) * (#N₀ : ℝ) := (Finset.mem_filter.mp ha).2
  have hbInter : (δ / 4) * (#N₀ : ℝ) ≤ (#(N b ∩ N₀) : ℝ) := (Finset.mem_filter.mp hb).2
  let Good : Finset α := (N b ∩ N₀).filter fun a' => (a, a') ∉ Bad
  have hGood_card : (δ / 8) * (#N₀ : ℝ) ≤ (#Good : ℝ) := by
    have hbad_sub : (N b ∩ N₀) \ Good ⊆ N₀.filter fun a' => (a, a') ∈ Bad := by
      intro a' ha'
      have h1 := (Finset.mem_sdiff.mp ha').1
      have h2 := (Finset.mem_sdiff.mp ha').2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h1).2, ?_⟩
      by_contra hnot
      exact h2 (Finset.mem_filter.mpr ⟨h1, hnot⟩)
    have hbad_le : (#((N b ∩ N₀) \ Good) : ℝ) ≤ (badDeg a : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hbad_sub)
    have hsdiff : (#((N b ∩ N₀) \ Good) : ℝ) + (#Good : ℝ) = (#(N b ∩ N₀) : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    linarith
  have hGood_A : Good ⊆ A := (Finset.filter_subset _ _).trans (Finset.inter_subset_right.trans (hN₀_sub.trans hA₁_sub))
  have hpaths_ge :
      ∑ a' ∈ Good, (common a a' : ℝ) ≤
      ((((A ×ˢ B).filter fun p => (a, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, b) ∈ E).card : ℕ) : ℝ) := by
    have hnat : ∑ a' ∈ Good, common a a' ≤
        ((A ×ˢ B).filter fun p => (a, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, b) ∈ E).card := by
      rw [Finset.card_filter, Finset.sum_product]
      calc ∑ a' ∈ Good, common a a'
          = ∑ a' ∈ Good, ∑ b' ∈ B, if (a, b') ∈ E ∧ (a', b') ∈ E ∧ (a', b) ∈ E then 1 else 0 := by
            refine Finset.sum_congr rfl fun a' ha' => ?_
            have ha'Nb : a' ∈ N b := (Finset.mem_inter.mp (Finset.mem_filter.mp ha').1).1
            have ha'bE : (a', b) ∈ E := (Finset.mem_filter.mp ha'Nb).2
            simp only [common, Finset.card_filter, ha'bE, and_true]
        _ ≤ ∑ a' ∈ A, ∑ b' ∈ B, if (a, b') ∈ E ∧ (a', b') ∈ E ∧ (a', b) ∈ E then 1 else 0 :=
            Finset.sum_le_sum_of_subset hGood_A
    exact_mod_cast hnat
  have hGood_common : ∀ a' ∈ Good, (δ ^ 3 / 128) * (#B : ℝ) ≤ (common a a' : ℝ) := by
    intro a' ha'
    have hnotBad : (a, a') ∉ Bad := (Finset.mem_filter.mp ha').2
    have ha'A₁ : a' ∈ A₁ := hN₀_sub (Finset.mem_inter.mp (Finset.mem_filter.mp ha').1).2
    have hpair : (a, a') ∈ A₁ ×ˢ A₁ := Finset.mem_product.mpr ⟨hN₀_sub haN₀, ha'A₁⟩
    by_contra hlt
    push Not at hlt
    exact hnotBad (Finset.mem_filter.mpr ⟨hpair, hlt⟩)
  calc (δ ^ 5 / 4096) * (#A : ℝ) * (#B : ℝ)
      = ((δ / 8) * ((δ / 4) * (#A : ℝ))) * ((δ ^ 3 / 128) * (#B : ℝ)) := by ring
    _ ≤ ((δ / 8) * (#N₀ : ℝ)) * ((δ ^ 3 / 128) * (#B : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN₀_card (by linarith))
          (mul_nonneg (div_nonneg (pow_nonneg hδ0.le 3) (by norm_num)) hBpos.le)
    _ ≤ (#Good : ℝ) * ((δ ^ 3 / 128) * (#B : ℝ)) :=
        mul_le_mul_of_nonneg_right hGood_card
          (mul_nonneg (div_nonneg (pow_nonneg hδ0.le 3) (by norm_num)) hBpos.le)
    _ = ∑ _a' ∈ Good, ((δ ^ 3 / 128) * (#B : ℝ)) := by simp
    _ ≤ ∑ a' ∈ Good, (common a a' : ℝ) := Finset.sum_le_sum hGood_common
    _ ≤ _ := hpaths_ge

/-! ### Part 2: Balog–Szemerédi–Gowers (Both Multiplicative & Additive via `@[to_additive]`) -/

/-- **Balog–Szemerédi–Gowers (multiplicative 3-path & product-set version)** in any `CommGroup G`:
If `Eₘ[A, B] ≥ (#A)^2 * (#B) / K` (with `K ≥ 1`, `#A, #B ≥ 1`), then there exist subsets
`A' ⊆ A`, `B' ⊆ B` such that:
1. `#A' ≥ #A / (16 * K)`, `#B' ≥ #B / (8 * K)`;
2. Every `(a, b) ∈ A' ×ˢ B'` has at least `(#A * #B) / (2^17 * K^5)` 3-paths in the popular-product
   graph `P = {z ∈ A * B : r(z) ≥ #A / (2 K)}` (with `#P ≤ 2 * K * #B`);
3. `#(A' * B') ≤ 2^20 * K^8 * (#B)^2 / #A` (when `#A = #B`, `#(A' * B') ≤ 2^20 * K^8 * #A`!). -/
theorem bsg_mul {G : Type*} [CommGroup G] [DecidableEq G]
    (A B : Finset G) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (K : ℝ) (hK : 1 ≤ K)
    (hE : (#A : ℝ) ^ 2 * (#B : ℝ) / K ≤
      ((∑ z ∈ A * B, (((A ×ˢ B).filter fun p => p.1 * p.2 = z).card) ^ 2 : ℕ) : ℝ)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (#A : ℝ) / (16 * K) ≤ (#A' : ℝ) ∧
      (#B : ℝ) / (8 * K) ≤ (#B' : ℝ) ∧
      (#(A' * B') : ℝ) * (#A : ℝ) ≤ 2 ^ 20 * K ^ 8 * (#B : ℝ) ^ 2 ∧
      ∀ a ∈ A', ∀ b ∈ B',
        (#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5) ≤
          ((((A ×ˢ B).filter fun p =>
            (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 * q.2 = a * p.2).card : ℝ) ∧
            (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 * q.2 = p.1 * p.2).card : ℝ) ∧
            (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 * q.2 = p.1 * b).card : ℝ)).card : ℕ) : ℝ) := by
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hKpos : 0 < K := by linarith
  let r : G → ℕ := fun z => ((A ×ˢ B).filter fun p => p.1 * p.2 = z).card
  let P : Finset G := (A * B).filter fun z => (#A : ℝ) / (2 * K) ≤ (r z : ℝ)
  let E : Finset (G × G) := (A ×ˢ B).filter fun p => p.1 * p.2 ∈ P
  have hr_sum : ∑ z ∈ A * B, r z = #A * #B := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ B) (A * B) (fun p => p.1 * p.2)
    have hfilt : (A ×ˢ B).filter (fun p => p.1 * p.2 ∈ A * B) = A ×ˢ B :=
      Finset.filter_true_of_mem fun ⟨a, b⟩ hp =>
        Finset.mul_mem_mul (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
    rw [hfilt, Finset.card_product] at hfib
    exact hfib
  have hP_card : (#P : ℝ) ≤ 2 * K * (#B : ℝ) := by
    have h1 : (#P : ℝ) * ((#A : ℝ) / (2 * K)) ≤ (#A : ℝ) * (#B : ℝ) := by
      calc (#P : ℝ) * ((#A : ℝ) / (2 * K))
          = ∑ _z ∈ P, ((#A : ℝ) / (2 * K)) := by simp
        _ ≤ ∑ z ∈ P, (r z : ℝ) := Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2
        _ ≤ ∑ z ∈ A * B, (r z : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
        _ = (#A : ℝ) * (#B : ℝ) := by exact_mod_cast hr_sum
    have hmul : (#A : ℝ) * (#P : ℝ) ≤ (#A : ℝ) * (2 * K * (#B : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * K by linarith)
      have hcancel : (#P : ℝ) * ((#A : ℝ) / (2 * K)) * (2 * K) = (#A : ℝ) * (#P : ℝ) := by
        field_simp [hKpos.ne']
      linarith
    exact le_of_mul_le_mul_left hmul hApos
  have hr_le_A : ∀ z : G, r z ≤ #A := by
    intro z
    calc r z ≤ (A.image fun a => (a, a⁻¹ * z)).card := by
          apply Finset.card_le_card
          intro ⟨a, b⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          exact Finset.mem_image.mpr ⟨a, hp.1.1, Prod.ext rfl (by rw [← hp.2]; group)⟩
      _ ≤ #A := Finset.card_image_le
  have hE_card : (1 / (2 * K)) * (#A : ℝ) * (#B : ℝ) ≤ (#E : ℝ) := by
    have hE_eq : #E = ∑ z ∈ P, r z := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ B) P (fun p => p.1 * p.2)
      exact hfib.symm
    have hE_eqR : (#E : ℝ) = ∑ z ∈ P, (r z : ℝ) := by exact_mod_cast hE_eq
    have hsplit : ∑ z ∈ A * B, (r z : ℝ) ^ 2 = ∑ z ∈ P, (r z : ℝ) ^ 2 + ∑ z ∈ (A * B) \ P, (r z : ℝ) ^ 2 := by
      have hPsub : P ⊆ A * B := Finset.filter_subset _ _
      rw [← Finset.sum_sdiff hPsub, add_comm]
    have hP_sq : ∑ z ∈ P, (r z : ℝ) ^ 2 ≤ (#A : ℝ) * (#E : ℝ) := by
      rw [hE_eqR, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have hle : (r z : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hr_le_A z
      nlinarith [Nat.cast_nonneg (α := ℝ) (r z)]
    have hrest_sq : ∑ z ∈ (A * B) \ P, (r z : ℝ) ^ 2 ≤ ((#A : ℝ) / (2 * K)) * ((#A : ℝ) * (#B : ℝ)) := by
      calc ∑ z ∈ (A * B) \ P, (r z : ℝ) ^ 2
          ≤ ∑ z ∈ (A * B) \ P, ((#A : ℝ) / (2 * K)) * (r z : ℝ) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hnot : ¬ ((#A : ℝ) / (2 * K) ≤ (r z : ℝ)) := fun hge =>
              (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, hge⟩)
            nlinarith [Nat.cast_nonneg (α := ℝ) (r z)]
        _ = ((#A : ℝ) / (2 * K)) * ∑ z ∈ (A * B) \ P, (r z : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((#A : ℝ) / (2 * K)) * ∑ z ∈ A * B, (r z : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _))
              (div_nonneg hApos.le (by linarith))
        _ = ((#A : ℝ) / (2 * K)) * ((#A : ℝ) * (#B : ℝ)) := by rw [show ∑ z ∈ A * B, (r z : ℝ) = (#A : ℝ) * (#B : ℝ) by exact_mod_cast hr_sum]
    have hER : (#A : ℝ) ^ 2 * (#B : ℝ) / K ≤ ∑ z ∈ A * B, (r z : ℝ) ^ 2 := by
      simpa only [Nat.cast_sum, Nat.cast_pow] using hE
    have hmul : (#A : ℝ) * ((1 / (2 * K)) * (#A : ℝ) * (#B : ℝ)) ≤ (#A : ℝ) * (#E : ℝ) := by
      have hid1 : (#A : ℝ) ^ 2 * (#B : ℝ) / K - ((#A : ℝ) / (2 * K)) * ((#A : ℝ) * (#B : ℝ)) =
          (#A : ℝ) * ((1 / (2 * K)) * (#A : ℝ) * (#B : ℝ)) := by field_simp [hKpos.ne']; ring
      linarith
    exact le_of_mul_le_mul_left hmul hApos
  -- Apply bipartite_three_paths with δ = 1 / (2 * K)!
  have hδ0 : 0 < 1 / (2 * K) := by positivity
  have hδ1 : 1 / (2 * K) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  obtain ⟨A', hA'sub, B', hB'sub, hA'card, hB'card, _, hpaths⟩ :=
    bipartite_three_paths A B E (Finset.filter_subset _ _) (1 / (2 * K)) hδ0 hδ1 hE_card
  have hA'c : (#A : ℝ) / (16 * K) ≤ (#A' : ℝ) := by
    have : 1 / (2 * K) / 8 * (#A : ℝ) = (#A : ℝ) / (16 * K) := by field_simp [hKpos.ne']; ring
    linarith
  have hB'c : (#B : ℝ) / (8 * K) ≤ (#B' : ℝ) := by
    have : 1 / (2 * K) / 4 * (#B : ℝ) = (#B : ℝ) / (8 * K) := by field_simp [hKpos.ne']; ring
    linarith
  have hpaths' : ∀ a ∈ A', ∀ b ∈ B',
      (#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5) ≤
        ((((A ×ˢ B).filter fun p => (a, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, b) ∈ E).card : ℕ) : ℝ) := by
    intro a ha b hb
    have h1 := hpaths a ha b hb
    have heq : (1 / (2 * K)) ^ 5 / 4096 * (#A : ℝ) * (#B : ℝ) = (#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5) := by
      field_simp [hKpos.ne']; ring
    linarith
  -- Deduce #(A' * B') * #A ≤ 2^20 * K^8 * #B^2 from 3-paths into P^3!
  have hprod_le : (#(A' * B') : ℝ) * (#A : ℝ) ≤ 2 ^ 20 * K ^ 8 * (#B : ℝ) ^ 2 := by
    -- Pick a witness (a_z, b_z) ∈ A' × B' for each z ∈ A' * B'
    have hwit : ∀ z ∈ A' * B', ∃ ab : G × G, ab.1 ∈ A' ∧ ab.2 ∈ B' ∧ ab.1 * ab.2 = z := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hz
      exact ⟨(a, b), ha, hb, rfl⟩
    choose wit hwit_a hwit_b hwit_mul using hwit
    -- Each z ∈ A' * B' and 3-path (a₁, b₁) maps injectively to (a_z * b₁, a₁ * b₁, a₁ * b_z) ∈ P ×ˢ P ×ˢ P!
    let S := (A' * B').sigma fun z =>
      (A ×ˢ B).filter fun p =>
        (if hz : z ∈ A' * B' then ((wit z hz).1, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, (wit z hz).2) ∈ E else False)
    have hS_inj : Set.InjOn
        (fun x : Σ z : G, G × G =>
          if hz : x.1 ∈ A' * B' then ((wit x.1 hz).1 * x.2.2, x.2.1 * x.2.2, x.2.1 * (wit x.1 hz).2) else (1, 1, 1))
        (S : Set (Σ z : G, G × G)) := by
      intro ⟨z₁, ⟨a₁, b₁⟩⟩ h1 ⟨z₂, ⟨a₂, b₂⟩⟩ h2 heq
      simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_filter] at h1 h2
      have hz1 : z₁ ∈ A' * B' := h1.1
      have hz2 : z₂ ∈ A' * B' := h2.1
      simp only [hz1, hz2, dif_pos, Prod.mk.injEq] at heq
      have hz_eq : z₁ = z₂ := by
        calc z₁ = (wit z₁ hz1).1 * (wit z₁ hz1).2 := (hwit_mul z₁ hz1).symm
          _ = ((wit z₁ hz1).1 * b₁) * (a₁ * b₁)⁻¹ * (a₁ * (wit z₁ hz1).2) := by group
          _ = ((wit z₂ hz2).1 * b₂) * (a₂ * b₂)⁻¹ * (a₂ * (wit z₂ hz2).2) := by rw [heq.1, heq.2.1, heq.2.2]
          _ = (wit z₂ hz2).1 * (wit z₂ hz2).2 := by group
          _ = z₂ := hwit_mul z₂ hz2
      subst hz_eq
      have hb_eq : b₁ = b₂ := mul_left_cancel heq.1
      subst hb_eq
      have ha_eq : a₁ = a₂ := mul_right_cancel heq.2.1
      subst ha_eq
      rfl
    have hS_maps : Set.MapsTo
        (fun x : Σ z : G, G × G =>
          if hz : x.1 ∈ A' * B' then ((wit x.1 hz).1 * x.2.2, x.2.1 * x.2.2, x.2.1 * (wit x.1 hz).2) else (1, 1, 1))
        (S : Set (Σ z : G, G × G)) ((P ×ˢ P ×ˢ P : Finset (G × G × G)) : Set (G × G × G)) := by
      intro ⟨z, ⟨a₁, b₁⟩⟩ h1
      simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_filter] at h1
      have hz : z ∈ A' * B' := h1.1
      have hcond := h1.2.2
      simp only [hz, dif_pos] at hcond ⊢
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hcond.1).2,
        Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hcond.2.1).2, (Finset.mem_filter.mp hcond.2.2).2⟩⟩
    have hS_le : #S ≤ #P ^ 3 := by
      have h1 := Finset.card_le_card_of_injOn _ hS_maps hS_inj
      simpa [Finset.card_product, pow_three] using h1
    have hS_ge : (#(A' * B') : ℝ) * ((#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5)) ≤ (#S : ℝ) := by
      have hcard_eq : #S = ∑ z ∈ A' * B',
          ((A ×ˢ B).filter fun p =>
            if hz : z ∈ A' * B' then ((wit z hz).1, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, (wit z hz).2) ∈ E else False).card :=
        Finset.card_sigma _ _
      have hcardR : (#S : ℝ) = ∑ z ∈ A' * B',
          ((((A ×ˢ B).filter fun p =>
            if hz : z ∈ A' * B' then ((wit z hz).1, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, (wit z hz).2) ∈ E else False).card : ℕ) : ℝ) := by
        exact_mod_cast hcard_eq
      rw [hcardR]
      calc (#(A' * B') : ℝ) * ((#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5))
          = ∑ _z ∈ A' * B', ((#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5)) := by simp
        _ ≤ _ := Finset.sum_le_sum fun z hz => by
            simpa only [hz, dif_pos] using hpaths' (wit z hz).1 (hwit_a z hz) (wit z hz).2 (hwit_b z hz)
    have hP3 : (#P : ℝ) ^ 3 ≤ (2 * K * (#B : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP_card 3
    have hSR : (#S : ℝ) ≤ (#P : ℝ) ^ 3 := by exact_mod_cast hS_le
    have hcomb : (#(A' * B') : ℝ) * ((#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5)) ≤ 8 * K ^ 3 * (#B : ℝ) ^ 3 := by
      linarith [show (2 * K * (#B : ℝ)) ^ 3 = 8 * K ^ 3 * (#B : ℝ) ^ 3 by ring]
    have hmul := mul_le_mul_of_nonneg_right hcomb (show (0 : ℝ) ≤ 2 ^ 17 * K ^ 5 by positivity)
    have hcancel : (#(A' * B') : ℝ) * ((#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5)) * (2 ^ 17 * K ^ 5) =
        (#B : ℝ) * ((#(A' * B') : ℝ) * (#A : ℝ)) := by field_simp [hKpos.ne']
    have hrhs : 8 * K ^ 3 * (#B : ℝ) ^ 3 * (2 ^ 17 * K ^ 5) = (#B : ℝ) * (2 ^ 20 * K ^ 8 * (#B : ℝ) ^ 2) := by ring
    exact le_of_mul_le_mul_left (by linarith) hBpos
  refine ⟨A', hA'sub, B', hB'sub, hA'c, hB'c, hprod_le, fun a ha b hb => ?_⟩
  have h1 := hpaths' a ha b hb
  refine h1.trans ?_
  have hsub : ((A ×ˢ B).filter fun p => (a, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, b) ∈ E) ⊆
      ((A ×ˢ B).filter fun p =>
        (#A : ℝ) / (2 * K) ≤ (r (a * p.2) : ℝ) ∧
        (#A : ℝ) / (2 * K) ≤ (r (p.1 * p.2) : ℝ) ∧
        (#A : ℝ) / (2 * K) ≤ (r (p.1 * b) : ℝ)) := by
    intro p hp
    simp only [Finset.mem_filter, E, P] at hp ⊢
    exact ⟨hp.1, hp.2.1.2.2, hp.2.2.1.2.2, hp.2.2.2.2.2⟩
  exact Nat.cast_le.mpr (Finset.card_le_card hsub)

theorem bsg_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (K : ℝ) (hK : 1 ≤ K)
    (hE : (#A : ℝ) ^ 2 * (#B : ℝ) / K ≤
      ((∑ z ∈ A + B, (((A ×ˢ B).filter fun p => p.1 + p.2 = z).card) ^ 2 : ℕ) : ℝ)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (#A : ℝ) / (16 * K) ≤ (#A' : ℝ) ∧
      (#B : ℝ) / (8 * K) ≤ (#B' : ℝ) ∧
      (#(A' + B') : ℝ) * (#A : ℝ) ≤ 2 ^ 20 * K ^ 8 * (#B : ℝ) ^ 2 ∧
      ∀ a ∈ A', ∀ b ∈ B',
        (#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5) ≤
          ((((A ×ˢ B).filter fun p =>
            (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 + q.2 = a + p.2).card : ℝ) ∧
            (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 + q.2 = p.1 + p.2).card : ℝ) ∧
            (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 + q.2 = p.1 + b).card : ℝ)).card : ℕ) : ℝ) := by
  let e : G ≃ Multiplicative G := Multiplicative.ofAdd
  let Am : Finset (Multiplicative G) := A.map e.toEmbedding
  let Bm : Finset (Multiplicative G) := B.map e.toEmbedding
  have hAm_card : #Am = #A := Finset.card_map _
  have hBm_card : #Bm = #B := Finset.card_map _
  have hmul_eq : ∀ S T : Finset G, (S.map e.toEmbedding) * (T.map e.toEmbedding) = (S + T).map e.toEmbedding := by
    intro S T; ext z; simp only [Finset.mem_mul, Finset.mem_map, Finset.mem_add, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, rfl⟩
  have hrep : ∀ z : G, ((Am ×ˢ Bm).filter fun p => p.1 * p.2 = e z).card =
      ((A ×ˢ B).filter fun p => p.1 + p.2 = z).card := by
    intro z
    refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Am, Bm, Finset.mem_map, Equiv.toEmbedding_apply] at hp ⊢
      rcases hp with ⟨⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩, hmul⟩
      refine ⟨⟨by simpa [← hae] using ha, by simpa [← hbe] using hb⟩, ?_⟩
      apply e.injective
      rw [show e (e.symm p.1 + e.symm p.2) = e (e.symm p.1) * e (e.symm p.2) from ofAdd_add _ _]
      simpa [← hae, ← hbe] using hmul
    · intro p₁ _ p₂ _ h
      exact Prod.ext (e.symm.injective (congrArg Prod.fst h)) (e.symm.injective (congrArg Prod.snd h))
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product] at h
      refine ⟨(e a, e b), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Am, Bm, Finset.mem_map, Equiv.toEmbedding_apply]
      exact ⟨⟨⟨a, h.1.1, rfl⟩, ⟨b, h.1.2, rfl⟩⟩, (ofAdd_add a b).symm.trans (congrArg e h.2)⟩
  have hEm : (#Am : ℝ) ^ 2 * (#Bm : ℝ) / K ≤
      ((∑ z ∈ Am * Bm, (((Am ×ˢ Bm).filter fun p => p.1 * p.2 = z).card) ^ 2 : ℕ) : ℝ) := by
    rw [hAm_card, hBm_card, hmul_eq, Finset.sum_map]
    simpa [Equiv.toEmbedding_apply, hrep] using hE
  obtain ⟨Am', hAm'sub, Bm', hBm'sub, hA'c, hB'c, hprod, hpaths⟩ :=
    bsg_mul Am Bm hAne.map hBne.map K hK hEm
  let A' : Finset G := Am'.map e.symm.toEmbedding
  let B' : Finset G := Bm'.map e.symm.toEmbedding
  have hA'm : A'.map e.toEmbedding = Am' := by ext x; simp [A']
  have hB'm : B'.map e.toEmbedding = Bm' := by ext x; simp [B']
  refine ⟨A', ?_, B', ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨a', ha', hae⟩ := Finset.mem_map.mp (hAm'sub hx)
    simpa [← hae] using ha'
  · intro b hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨b', hb', hbe⟩ := Finset.mem_map.mp (hBm'sub hy)
    simpa [← hbe] using hb'
  · simpa [A', hAm_card] using hA'c
  · simpa [B', hBm_card] using hB'c
  · have hc : #(Am' * Bm') = #(A' + B') := by rw [← hA'm, ← hB'm, hmul_eq, Finset.card_map]
    simpa [hc, hAm_card, hBm_card] using hprod
  · intro a ha b hb
    have hea : e a ∈ Am' := by rw [← hA'm]; exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
    have heb : e b ∈ Bm' := by rw [← hB'm]; exact Finset.mem_map.mpr ⟨b, hb, rfl⟩
    have hp := hpaths (e a) hea (e b) heb
    rw [hAm_card, hBm_card] at hp
    have hcard_eq :
        ((Am ×ˢ Bm).filter fun p =>
          (#A : ℝ) / (2 * K) ≤ (((Am ×ˢ Bm).filter fun q => q.1 * q.2 = e a * p.2).card : ℝ) ∧
          (#A : ℝ) / (2 * K) ≤ (((Am ×ˢ Bm).filter fun q => q.1 * q.2 = p.1 * p.2).card : ℝ) ∧
          (#A : ℝ) / (2 * K) ≤ (((Am ×ˢ Bm).filter fun q => q.1 * q.2 = p.1 * e b).card : ℝ)).card =
        ((A ×ˢ B).filter fun p =>
          (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 + q.2 = a + p.2).card : ℝ) ∧
          (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 + q.2 = p.1 + p.2).card : ℝ) ∧
          (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 + q.2 = p.1 + b).card : ℝ)).card := by
      refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
      · rintro ⟨p1, p2⟩ hp'
        simp only [Finset.mem_filter, Finset.mem_product] at hp' ⊢
        obtain ⟨⟨hp1, hp2⟩, h1, h2, h3⟩ := hp'
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp1
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hp2
        simp only [Equiv.toEmbedding_apply] at h1 h2 h3 ⊢
        have hr1 := hrep (a + y); rw [show e (a + y) = e a * e y from ofAdd_add a y] at hr1
        have hr2 := hrep (x + y); rw [show e (x + y) = e x * e y from ofAdd_add x y] at hr2
        have hr3 := hrep (x + b); rw [show e (x + b) = e x * e b from ofAdd_add x b] at hr3
        refine ⟨⟨by simpa using hx, by simpa using hy⟩, ?_, ?_, ?_⟩
        · simpa [hr1] using h1
        · simpa [hr2] using h2
        · simpa [hr3] using h3
      · intro p₁ _ p₂ _ h
        exact Prod.ext (e.symm.injective (congrArg Prod.fst h)) (e.symm.injective (congrArg Prod.snd h))
      · rintro ⟨x, y⟩ hxy
        simp only [Finset.mem_filter, Finset.mem_product] at hxy
        refine ⟨(e x, e y), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        have hr1 := hrep (a + y); rw [show e (a + y) = e a * e y from ofAdd_add a y] at hr1
        have hr2 := hrep (x + y); rw [show e (x + y) = e x * e y from ofAdd_add x y] at hr2
        have hr3 := hrep (x + b); rw [show e (x + b) = e x * e b from ofAdd_add x b] at hr3
        exact ⟨⟨Finset.mem_map.mpr ⟨x, hxy.1.1, rfl⟩, Finset.mem_map.mpr ⟨y, hxy.1.2, rfl⟩⟩,
          by simpa [hr1] using hxy.2.1,
          by simpa [hr2] using hxy.2.2.1,
          by simpa [hr3] using hxy.2.2.2⟩
    simpa [hcard_eq] using hp

end LeafDBSG

end Mod_LeafD_BSG

section Mod_LeafD_KatzShen

open scoped BigOperators Pointwise
open Finset

namespace LeafDKatzShen

/-! ### Part 1: Katz–Shen Additive-Combinatorics Helpers (via Mathlib Plünnecke–Ruzsa) -/

/-- `k`-set Plünnecke–Ruzsa bound via union: if `U = ⋃ i, B i`, then
`#(k • U) * #X ^ (k - 1) ≤ (∑ i, #(X + B i)) ^ k`. -/
lemma card_nsmul_biUnion_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (hk : 1 ≤ k) (X : Finset G) (hX : X.Nonempty) (B : Fin k → Finset G) :
    ((#(k • (Finset.univ.biUnion B)) : ℝ) * (#X : ℝ) ^ (k - 1)) ≤
      (∑ i : Fin k, (#(X + B i) : ℝ)) ^ k := by
  set U := Finset.univ.biUnion B
  have hXU : #(X + U) ≤ ∑ i : Fin k, #(X + B i) := by
    have hsub : X + U ⊆ Finset.univ.biUnion (fun i => X + B i) := by
      intro z hz
      obtain ⟨x, hx, u, hu, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.add_mem_add hx hui⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_add hX U k
  have hprR : (#(k • U) : ℝ) ≤ ((#(X + U) : ℝ) / (#X : ℝ)) ^ k * (#X : ℝ) := by
    have hq := (NNRat.cast_le (K := ℝ)).mpr hpr
    simpa only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div] using hq
  have hXpos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hXpow : (#X : ℝ) ^ k = (#X : ℝ) * (#X : ℝ) ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ']
  have h1 : (#(k • U) : ℝ) * (#X : ℝ) ^ (k - 1) ≤ (#(X + U) : ℝ) ^ k := by
    have hmul := mul_le_mul_of_nonneg_right hprR (pow_nonneg hXpos.le (k - 1))
    have hrhs : ((#(X + U) : ℝ) / (#X : ℝ)) ^ k * (#X : ℝ) * (#X : ℝ) ^ (k - 1) =
        (#(X + U) : ℝ) ^ k := by
      rw [div_pow, mul_assoc, ← hXpow, div_mul_cancel₀ _ (pow_ne_zero k hXpos.ne')]
    exact hmul.trans_eq hrhs
  have hXU_R : (#(X + U) : ℝ) ≤ ∑ i : Fin k, (#(X + B i) : ℝ) := by exact_mod_cast hXU
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hXU_R k)

private lemma succ_nsmul_finset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (n : ℕ) (U : Finset G) : (n + 1) • U = n • U + U := by
  simpa only [one_nsmul] using add_nsmul U n 1

lemma card_add_two_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X B₀ B₁ : Finset G) (hX : X.Nonempty) :
    (#(B₀ + B₁) : ℝ) * (#X : ℝ) ≤ (#(X + B₀) + #(X + B₁) : ℝ) ^ 2 := by
  let B : Fin 2 → Finset G := ![B₀, B₁]
  set U := Finset.univ.biUnion B
  have hsub : B₀ + B₁ ⊆ 2 • U := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    rw [two_nsmul]
    exact Finset.add_mem_add
      (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ha⟩)
      (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, hb⟩)
  have h1 := card_nsmul_biUnion_le (k := 2) (by decide) X hX B
  have hsum : ∑ i : Fin 2, (#(X + B i) : ℝ) = #(X + B₀) + #(X + B₁) := by
    simp [Fin.sum_univ_two, B]
  rw [hsum] at h1
  have h1' : (#(2 • U) : ℝ) * (#X : ℝ) ≤ (#(X + B₀) + #(X + B₁) : ℝ) ^ 2 := by
    simpa [U] using h1
  have hcard : (#(B₀ + B₁) : ℝ) ≤ (#(2 • U) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α := ℝ) #X)).trans h1'

lemma card_add_three_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X B₀ B₁ B₂ : Finset G) (hX : X.Nonempty) :
    (#(B₀ + B₁ + B₂) : ℝ) * (#X : ℝ) ^ 2 ≤ (#(X + B₀) + #(X + B₁) + #(X + B₂) : ℝ) ^ 3 := by
  let B : Fin 3 → Finset G := ![B₀, B₁, B₂]
  set U := Finset.univ.biUnion B
  have hsub : B₀ + B₁ + B₂ ⊆ 3 • U := by
    have h3 : (3 : ℕ) • U = U + U + U := by rw [succ_nsmul_finset 2 U, two_nsmul]
    rw [h3]
    have hm : ∀ i : Fin 3, B i ⊆ U := fun i _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
    exact Finset.add_subset_add (Finset.add_subset_add (hm 0) (hm 1)) (hm 2)
  have h1 := card_nsmul_biUnion_le (k := 3) (by decide) X hX B
  have hsum : ∑ i : Fin 3, (#(X + B i) : ℝ) = #(X + B₀) + #(X + B₁) + #(X + B₂) := by
    simp [Fin.sum_univ_three, B]
  rw [hsum] at h1
  have h1' : (#(3 • U) : ℝ) * (#X : ℝ) ^ 2 ≤ (#(X + B₀) + #(X + B₁) + #(X + B₂) : ℝ) ^ 3 := by
    simpa [U] using h1
  have hcard : (#(B₀ + B₁ + B₂) : ℝ) ≤ (#(3 • U) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact (mul_le_mul_of_nonneg_right hcard (pow_nonneg (Nat.cast_nonneg (α := ℝ) #X) 2)).trans h1'

lemma card_add_four_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X B₀ B₁ B₂ B₃ : Finset G) (hX : X.Nonempty) :
    (#(B₀ + B₁ + B₂ + B₃) : ℝ) * (#X : ℝ) ^ 3 ≤
      (#(X + B₀) + #(X + B₁) + #(X + B₂) + #(X + B₃) : ℝ) ^ 4 := by
  let B : Fin 4 → Finset G := ![B₀, B₁, B₂, B₃]
  set U := Finset.univ.biUnion B
  have hsub : B₀ + B₁ + B₂ + B₃ ⊆ 4 • U := by
    have h4 : (4 : ℕ) • U = U + U + U + U := by
      rw [succ_nsmul_finset 3 U, succ_nsmul_finset 2 U, two_nsmul]
    rw [h4]
    have hm : ∀ i : Fin 4, B i ⊆ U := fun i _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
    exact Finset.add_subset_add (Finset.add_subset_add (Finset.add_subset_add (hm 0) (hm 1)) (hm 2)) (hm 3)
  have h1 := card_nsmul_biUnion_le (k := 4) (by decide) X hX B
  have hsum : ∑ i : Fin 4, (#(X + B i) : ℝ) = #(X + B₀) + #(X + B₁) + #(X + B₂) + #(X + B₃) := by
    simp [Fin.sum_univ_four, B]
  rw [hsum] at h1
  have h1' : (#(4 • U) : ℝ) * (#X : ℝ) ^ 3 ≤ (#(X + B₀) + #(X + B₁) + #(X + B₂) + #(X + B₃) : ℝ) ^ 4 := by
    simpa [U] using h1
  have hcard : (#(B₀ + B₁ + B₂ + B₃) : ℝ) ≤ (#(4 • U) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact (mul_le_mul_of_nonneg_right hcard (pow_nonneg (Nat.cast_nonneg (α := ℝ) #X) 3)).trans h1'

lemma card_add_eight_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (hX : X.Nonempty) (B : Fin 8 → Finset G) :
    (#(B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7) : ℝ) * (#X : ℝ) ^ 7 ≤
      (∑ i : Fin 8, (#(X + B i) : ℝ)) ^ 8 := by
  set U := Finset.univ.biUnion B
  have hsub : B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7 ⊆ 8 • U := by
    have h8 : (8 : ℕ) • U = U + U + U + U + U + U + U + U := by
      rw [succ_nsmul_finset 7 U, succ_nsmul_finset 6 U, succ_nsmul_finset 5 U,
          succ_nsmul_finset 4 U, succ_nsmul_finset 3 U, succ_nsmul_finset 2 U, two_nsmul]
    rw [h8]
    have hm : ∀ i : Fin 8, B i ⊆ U := fun i _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
    exact Finset.add_subset_add (Finset.add_subset_add (Finset.add_subset_add
      (Finset.add_subset_add (Finset.add_subset_add (Finset.add_subset_add
        (Finset.add_subset_add (hm 0) (hm 1)) (hm 2)) (hm 3)) (hm 4)) (hm 5)) (hm 6)) (hm 7)
  have h1 := card_nsmul_biUnion_le (k := 8) (by decide) X hX B
  have h1' : (#(8 • U) : ℝ) * (#X : ℝ) ^ 7 ≤ (∑ i : Fin 8, (#(X + B i) : ℝ)) ^ 8 := by
    simpa [U] using h1
  have hcard : (#(B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7) : ℝ) ≤ (#(8 • U) : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact (mul_le_mul_of_nonneg_right hcard (pow_nonneg (Nat.cast_nonneg (α := ℝ) #X) 7)).trans h1'

/-- Scaling a finset in a field by a nonzero scalar preserves cardinality. -/
lemma card_smul_field {F : Type*} [Field F] [DecidableEq F] (c : F) (hc : c ≠ 0) (A : Finset F) :
    #(c • A) = #A :=
  Finset.card_image_of_injective A (mul_right_injective₀ hc)

lemma smul_add_distrib_finset {F : Type*} [Field F] [DecidableEq F] (c : F) (A B : Finset F) :
    c • (A + B) = c • A + c • B := by
  ext z
  simp only [Finset.mem_smul_finset, Finset.mem_add, smul_eq_mul]
  constructor
  · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨c * a, ⟨a, ha, rfl⟩, c * b, ⟨b, hb, rfl⟩, (mul_add c a b).symm⟩
  · rintro ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, mul_add c a b⟩

lemma neg_smul_finset {F : Type*} [Field F] [DecidableEq F] (c : F) (A : Finset F) :
    (-c) • A = -(c • A) := by
  ext z
  simp only [Finset.mem_smul_finset, Finset.mem_neg, smul_eq_mul]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨c * a, ⟨a, ha, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by ring⟩

/-- Katz–Shen Corollary 1.7 (subtractive & additive versions). -/
lemma katzShen_cor17_sub {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    (#(a • A - b • A) : ℝ) * (#((a • A) ∩ (b • A)) : ℝ) ≤ (#(A + A) : ℝ) ^ 2 := by
  set I := (a • A) ∩ (b • A)
  have hrt := Finset.ruzsa_triangle_inequality_sub_add_add (a • A) I (b • A)
  have h1 : #(a • A + I) ≤ #(A + A) := by
    calc #(a • A + I) ≤ #(a • A + a • A) := Finset.card_le_card (Finset.add_subset_add_left Finset.inter_subset_left)
      _ = #(a • (A + A)) := by rw [smul_add_distrib_finset]
      _ = #(A + A) := card_smul_field a ha _
  have h2 : #(b • A + I) ≤ #(A + A) := by
    calc #(b • A + I) ≤ #(b • A + b • A) := Finset.card_le_card (Finset.add_subset_add_left Finset.inter_subset_right)
      _ = #(b • (A + A)) := by rw [smul_add_distrib_finset]
      _ = #(A + A) := card_smul_field b hb _
  have hnat : #(a • A - b • A) * #I ≤ #(A + A) * #(A + A) := hrt.trans (Nat.mul_le_mul h1 h2)
  exact_mod_cast (by simpa [sq] using hnat)

lemma katzShen_cor17_add {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    (#(a • A + b • A) : ℝ) * (#((a • A) ∩ (b • A)) : ℝ) ≤ 4 * (#(A + A) : ℝ) ^ 2 := by
  set I := (a • A) ∩ (b • A)
  by_cases hI : I.Nonempty
  · have h1 := card_add_two_le I (a • A) (b • A) hI
    have ha' : #(I + a • A) ≤ #(A + A) := by
      calc #(I + a • A) ≤ #(a • A + a • A) := Finset.card_le_card (Finset.add_subset_add_right Finset.inter_subset_left)
        _ = #(a • (A + A)) := by rw [smul_add_distrib_finset]
        _ = #(A + A) := card_smul_field a ha _
    have hb' : #(I + b • A) ≤ #(A + A) := by
      calc #(I + b • A) ≤ #(b • A + b • A) := Finset.card_le_card (Finset.add_subset_add_right Finset.inter_subset_right)
        _ = #(b • (A + A)) := by rw [smul_add_distrib_finset]
        _ = #(A + A) := card_smul_field b hb _
    have hsum : (#(I + a • A) + #(I + b • A) : ℝ) ≤ 2 * (#(A + A) : ℝ) := by
      have haR : (#(I + a • A) : ℝ) ≤ #(A + A) := by exact_mod_cast ha'
      have hbR : (#(I + b • A) : ℝ) ≤ #(A + A) := by exact_mod_cast hb'
      linarith
    have hsq : (#(I + a • A) + #(I + b • A) : ℝ) ^ 2 ≤ (2 * (#(A + A) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum 2
    exact h1.trans (hsq.trans_eq (by ring))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; simp

/-- Katz–Shen Corollary 1.8 (tight constants: `4` for `+`, `16` for `-`). -/
lemma katzShen_cor18 {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (a₁ a₂ b : F) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb : b ≠ 0) :
    (#((a₁ * a₂) • A + (b * b) • A) : ℝ) * (#A : ℝ) *
      (#((a₁ • A) ∩ (b • A)) : ℝ) * (#((a₂ • A) ∩ (b • A)) : ℝ) ≤ 4 * (#(A + A) : ℝ) ^ 4 ∧
    (#((a₁ * a₂) • A - (b * b) • A) : ℝ) * (#A : ℝ) *
      (#((a₁ • A) ∩ (b • A)) : ℝ) * (#((a₂ • A) ∩ (b • A)) : ℝ) ≤ 16 * (#(A + A) : ℝ) ^ 4 := by
  set X := (a₁ * b) • A
  have hXcard : #X = #A := card_smul_field (a₁ * b) (mul_ne_zero ha₁ hb) A
  have hX1 : #(X + (a₁ * a₂) • A) = #(a₂ • A + b • A) := by
    have heq : X + (a₁ * a₂) • A = a₁ • (a₂ • A + b • A) := by
      simp only [X, smul_add_distrib_finset, mul_smul, add_comm]
    rw [heq, card_smul_field a₁ ha₁]
  have hX2 : #(X + (b * b) • A) = #(a₁ • A + b • A) := by
    have heq : X + (b * b) • A = b • (a₁ • A + b • A) := by
      simp only [X, smul_add_distrib_finset, mul_smul]
      rw [smul_comm a₁ b A]
    rw [heq, card_smul_field b hb]
  have h1 := katzShen_cor17_add A a₁ b ha₁ hb
  have h2 := katzShen_cor17_add A a₂ b ha₂ hb
  have hI1 : (0 : ℝ) ≤ #((a₁ • A) ∩ (b • A)) := Nat.cast_nonneg _
  have hI2 : (0 : ℝ) ≤ #((a₂ • A) ∩ (b • A)) := Nat.cast_nonneg _
  constructor
  · have hrt := Finset.ruzsa_triangle_inequality_add_sub_add ((a₁ * a₂) • A) X ((b * b) • A)
    have hsub1 : #(X - (a₁ * a₂) • A) = #(b • A - a₂ • A) := by
      have heq : X - (a₁ * a₂) • A = a₁ • (b • A - a₂ • A) := by
        simp only [X, sub_eq_add_neg, smul_add_distrib_finset, ← neg_smul_finset]
        rw [mul_smul, ← mul_smul a₁ (-a₂) A, mul_neg]
      rw [heq, card_smul_field a₁ ha₁]
    have hsub1_le : (#(b • A - a₂ • A) : ℝ) * (#((a₂ • A) ∩ (b • A)) : ℝ) ≤ (#(A + A) : ℝ) ^ 2 := by
      simpa [Finset.inter_comm] using katzShen_cor17_sub A b a₂ hb ha₂
    have hrtR : (#X : ℝ) * (#((a₁ * a₂) • A + (b * b) • A) : ℝ) ≤
        (#(X - (a₁ * a₂) • A) : ℝ) * (#(X + (b * b) • A) : ℝ) := by exact_mod_cast hrt
    rw [hXcard, hsub1, hX2] at hrtR
    calc (#((a₁ * a₂) • A + (b * b) • A) : ℝ) * (#A : ℝ) *
            (#((a₁ • A) ∩ (b • A)) : ℝ) * (#((a₂ • A) ∩ (b • A)) : ℝ)
        = ((#A : ℝ) * (#((a₁ * a₂) • A + (b * b) • A) : ℝ)) *
            ((#((a₁ • A) ∩ (b • A)) : ℝ) * (#((a₂ • A) ∩ (b • A)) : ℝ)) := by ring
      _ ≤ ((#(b • A - a₂ • A) : ℝ) * (#(a₁ • A + b • A) : ℝ)) *
            ((#((a₁ • A) ∩ (b • A)) : ℝ) * (#((a₂ • A) ∩ (b • A)) : ℝ)) :=
          mul_le_mul_of_nonneg_right hrtR (mul_nonneg hI1 hI2)
      _ = ((#(b • A - a₂ • A) : ℝ) * (#((a₂ • A) ∩ (b • A)) : ℝ)) *
            ((#(a₁ • A + b • A) : ℝ) * (#((a₁ • A) ∩ (b • A)) : ℝ)) := by ring
      _ ≤ (#(A + A) : ℝ) ^ 2 * (4 * (#(A + A) : ℝ) ^ 2) :=
          mul_le_mul hsub1_le h1 (by positivity) (by positivity)
      _ = 4 * (#(A + A) : ℝ) ^ 4 := by ring
  · have hrt := Finset.ruzsa_triangle_inequality_sub_add_add ((a₁ * a₂) • A) X ((b * b) • A)
    have hrtR : (#((a₁ * a₂) • A - (b * b) • A) : ℝ) * (#X : ℝ) ≤
        (#((a₁ * a₂) • A + X) : ℝ) * (#((b * b) • A + X) : ℝ) := by exact_mod_cast hrt
    rw [hXcard, add_comm ((a₁ * a₂) • A) X, add_comm ((b * b) • A) X, hX1, hX2] at hrtR
    calc (#((a₁ * a₂) • A - (b * b) • A) : ℝ) * (#A : ℝ) *
            (#((a₁ • A) ∩ (b • A)) : ℝ) * (#((a₂ • A) ∩ (b • A)) : ℝ)
        = ((#((a₁ * a₂) • A - (b * b) • A) : ℝ) * (#A : ℝ)) *
            ((#((a₁ • A) ∩ (b • A)) : ℝ) * (#((a₂ • A) ∩ (b • A)) : ℝ)) := by ring
      _ ≤ ((#(a₂ • A + b • A) : ℝ) * (#(a₁ • A + b • A) : ℝ)) *
            ((#((a₁ • A) ∩ (b • A)) : ℝ) * (#((a₂ • A) ∩ (b • A)) : ℝ)) :=
          mul_le_mul_of_nonneg_right hrtR (mul_nonneg hI1 hI2)
      _ = ((#(a₂ • A + b • A) : ℝ) * (#((a₂ • A) ∩ (b • A)) : ℝ)) *
            ((#(a₁ • A + b • A) : ℝ) * (#((a₁ • A) ∩ (b • A)) : ℝ)) := by ring
      _ ≤ (4 * (#(A + A) : ℝ) ^ 2) * (4 * (#(A + A) : ℝ) ^ 2) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 16 * (#(A + A) : ℝ) ^ 4 := by ring

/-- Katz–Shen Lemma 1.3: if `(A - A) / (A - A) ⊆ G` for a subfield `G`, then `#A ≤ Nat.card G`. -/
lemma katzShen_lemma13 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (hA : 2 ≤ #A) (G : Subfield F)
    (hQ : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ A, ∀ b₂ ∈ A, b₁ ≠ b₂ → (a₁ - a₂) / (b₁ - b₂) ∈ G) :
    #A ≤ Nat.card G := by
  obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hA)
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  have hsub : ∀ a ∈ A, (a - b₂) / (b₁ - b₂) ∈ G := fun a ha => hQ a ha b₂ hb₂ b₁ hb₁ b₂ hb₂ hne
  let f : A → G := fun ⟨a, ha⟩ => ⟨(a - b₂) / (b₁ - b₂), hsub a ha⟩
  have hfinj : Function.Injective f := by
    intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
    have hv : (a₁ - b₂) / (b₁ - b₂) = (a₂ - b₂) / (b₁ - b₂) := congrArg Subtype.val heq
    have hmul := congrArg (· * (b₁ - b₂)) hv
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne), div_mul_cancel₀ _ (sub_ne_zero.mpr hne)] at hmul
    exact Subtype.ext (sub_left_injective hmul)
  simpa using Fintype.card_le_of_injective f hfinj

/-- Katz–Shen Lemma 1.2: if `x ∉ (A - A) / (A - A)`, then `#(A + x • A) = #A ^ 2`. -/
lemma katzShen_lemma12 {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (x : F)
    (hx : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ A, ∀ b₂ ∈ A, b₁ ≠ b₂ → (a₁ - a₂) / (b₁ - b₂) ≠ x) :
    #(A + x • A) = #A ^ 2 := by
  have hinj : Set.InjOn (fun p : F × F => p.1 + x * p.2) (A ×ˢ A : Finset (F × F)) := by
    intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
    by_cases hb : b₁ = b₂
    · subst hb; exact Prod.ext (add_right_cancel heq) rfl
    · exfalso
      have hsub : a₁ - a₂ = x * (b₂ - b₁) := by linear_combination heq
      have hdiv : (a₁ - a₂) / (b₂ - b₁) = x := by
        rw [hsub, mul_div_cancel_right₀ x (sub_ne_zero.mpr (Ne.symm hb))]
      exact hx a₁ h1.1 a₂ h2.1 b₂ h2.2 b₁ h1.2 (Ne.symm hb) hdiv
  have himg : (A ×ˢ A).image (fun p : F × F => p.1 + x * p.2) = A + x • A := by
    ext z
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_add, Finset.mem_smul_finset, smul_eq_mul]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, x * b, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product, sq]

/-- Katz–Shen Lemma 1.1 (unified for any `Q` size): there exists `x ∈ Q = (A-A)/(A-A)`
such that `2 * #(A + x • A) ≥ min (#A ^ 2) #Q`. -/
lemma katzShen_lemma11 {F : Type*} [Field F] [DecidableEq F]
    (A Q : Finset F) (hA : 2 ≤ #A)
    (hQdef : ∀ x, x ∈ Q ↔ ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ b₁ ∈ A, ∃ b₂ ∈ A, b₁ ≠ b₂ ∧ (a₁ - a₂) / (b₁ - b₂) = x) :
    ∃ x ∈ Q, (min (#A ^ 2) #Q : ℝ) ≤ 2 * (#(A + x • A) : ℝ) := by
  have hQne : Q.Nonempty := by
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hA)
    exact ⟨0, (hQdef 0).mpr ⟨b₁, hb₁, b₁, hb₁, b₁, hb₁, b₂, hb₂, hne, by simp⟩⟩
  let NT : F → ℕ := fun x =>
    ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ b₁ ∈ A, ∑ b₂ ∈ A, if b₁ ≠ b₂ ∧ (a₁ - a₂) / (b₂ - b₁) = x then 1 else 0
  have hsumNT : ∑ x ∈ Q, NT x ≤ #A ^ 4 := by
    have h1 : ∑ x ∈ Q, NT x =
        ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ b₁ ∈ A, ∑ b₂ ∈ A,
          ∑ x ∈ Q, if b₁ ≠ b₂ ∧ (a₁ - a₂) / (b₂ - b₁) = x then 1 else 0 := by
      simp_rw [NT]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
    rw [h1]
    calc ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ b₁ ∈ A, ∑ b₂ ∈ A,
            ∑ x ∈ Q, (if b₁ ≠ b₂ ∧ (a₁ - a₂) / (b₂ - b₁) = x then 1 else 0)
        ≤ ∑ _a₁ ∈ A, ∑ _a₂ ∈ A, ∑ _b₁ ∈ A, ∑ _b₂ ∈ A, (1 : ℕ) := by
          refine Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun a₂ _ =>
            Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ _ => ?_
          by_cases hb : b₁ = b₂
          · simp [hb]
          · simp only [hb, ne_eq, not_false_eq_true, true_and]
            rw [Finset.sum_ite_eq]
            split_ifs <;> omega
      _ = #A ^ 4 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]; ring
  obtain ⟨x, hxQ, hxmin⟩ := Finset.exists_min_image Q NT hQne
  have hNTx : #Q * NT x ≤ #A ^ 4 := by
    calc #Q * NT x = ∑ _y ∈ Q, NT x := by simp
      _ ≤ ∑ y ∈ Q, NT y := Finset.sum_le_sum fun y hy => hxmin y hy
      _ ≤ #A ^ 4 := hsumNT
  let m : F → ℕ := fun z => ((A ×ˢ A).filter fun p => p.1 + x * p.2 = z).card
  have hm_sum : ∑ z ∈ A + x • A, m z = #A ^ 2 := by
    have hmaps : ∀ p ∈ A ×ˢ A, p.1 + x * p.2 ∈ A + x • A := fun ⟨a, b⟩ hp => by
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact Finset.add_mem_add ha (Finset.mem_smul_finset.mpr ⟨b, hb, rfl⟩)
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) (A + x • A) (fun p => p.1 + x * p.2)
    have hfilt : (A ×ˢ A).filter (fun p => p.1 + x * p.2 ∈ A + x • A) = A ×ˢ A :=
      Finset.filter_true_of_mem hmaps
    rw [hfilt, Finset.card_product, ← sq] at hfib
    exact hfib
  have hm_sq : ∑ z ∈ A + x • A, m z ^ 2 ≤ #A ^ 2 + NT x := by
    have hexp : ∑ z ∈ A + x • A, m z ^ 2 =
        ∑ a₁ ∈ A, ∑ b₁ ∈ A, ∑ a₂ ∈ A, ∑ b₂ ∈ A, if a₁ + x * b₁ = a₂ + x * b₂ then 1 else 0 := by
      have h1 : ∀ z ∈ A + x • A, m z ^ 2 =
          ∑ a₁ ∈ A, ∑ b₁ ∈ A, ∑ a₂ ∈ A, ∑ b₂ ∈ A,
            if a₁ + x * b₁ = z ∧ a₂ + x * b₂ = z then 1 else 0 := by
        intro z _
        simp only [m, sq, Finset.card_filter, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
          Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        split_ifs <;> simp_all
      rw [Finset.sum_congr rfl h1]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ hb₁ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₂ _ => ?_
      have hmem : a₁ + x * b₁ ∈ A + x • A :=
        Finset.add_mem_add ha₁ (Finset.mem_smul_finset.mpr ⟨b₁, hb₁, rfl⟩)
      by_cases heq : a₁ + x * b₁ = a₂ + x * b₂
      · rw [if_pos heq]
        have hsum : ∑ z ∈ A + x • A, (if a₁ + x * b₁ = z ∧ a₂ + x * b₂ = z then 1 else 0) =
            ∑ z ∈ A + x • A, (if z = a₁ + x * b₁ then 1 else 0) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : z = a₁ + x * b₁
          · subst hz; simp [heq]
          · simp [hz, Ne.symm hz]
        rw [hsum, Finset.sum_ite_eq', if_pos hmem]
      · rw [if_neg heq]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [if_neg]; rintro ⟨h1', h2'⟩; exact heq (h1'.trans h2'.symm)
    rw [hexp]
    have hsplit :
        ∑ a₁ ∈ A, ∑ b₁ ∈ A, ∑ a₂ ∈ A, ∑ b₂ ∈ A, (if a₁ + x * b₁ = a₂ + x * b₂ then 1 else 0) =
        (∑ a₁ ∈ A, ∑ b₁ ∈ A, ∑ a₂ ∈ A, ∑ b₂ ∈ A, if b₁ = b₂ ∧ a₁ = a₂ then 1 else 0) +
        (∑ a₁ ∈ A, ∑ b₁ ∈ A, ∑ a₂ ∈ A, ∑ b₂ ∈ A, if b₁ ≠ b₂ ∧ a₁ + x * b₁ = a₂ + x * b₂ then 1 else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      by_cases hb : b₁ = b₂
      · subst hb; by_cases ha : a₁ = a₂ <;> simp [ha]
      · simp [hb]
    rw [hsplit]
    have htriv : ∑ a₁ ∈ A, ∑ b₁ ∈ A, ∑ a₂ ∈ A, ∑ b₂ ∈ A, (if b₁ = b₂ ∧ a₁ = a₂ then 1 else 0) = #A ^ 2 := by
      have hinner : ∀ a₁ ∈ A, ∀ b₁ ∈ A,
          ∑ a₂ ∈ A, ∑ b₂ ∈ A, (if b₁ = b₂ ∧ a₁ = a₂ then 1 else 0) = 1 := by
        intro a₁ ha₁ b₁ hb₁
        have : ∀ a₂ ∈ A, ∑ b₂ ∈ A, (if b₁ = b₂ ∧ a₁ = a₂ then 1 else 0) = if a₂ = a₁ then 1 else 0 := by
          intro a₂ _
          by_cases ha : a₂ = a₁
          · subst ha; simp [hb₁]
          · simp [ha, Ne.symm ha]
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq', if_pos ha₁]
      calc ∑ a₁ ∈ A, ∑ b₁ ∈ A, ∑ a₂ ∈ A, ∑ b₂ ∈ A, (if b₁ = b₂ ∧ a₁ = a₂ then 1 else 0)
          = ∑ a₁ ∈ A, ∑ b₁ ∈ A, (1 : ℕ) :=
            Finset.sum_congr rfl fun a₁ ha₁ => Finset.sum_congr rfl fun b₁ hb₁ => hinner a₁ ha₁ b₁ hb₁
        _ = #A ^ 2 := by simp [sq]
    have hnt_eq :
        ∑ a₁ ∈ A, ∑ b₁ ∈ A, ∑ a₂ ∈ A, ∑ b₂ ∈ A, (if b₁ ≠ b₂ ∧ a₁ + x * b₁ = a₂ + x * b₂ then 1 else 0) = NT x := by
      simp only [NT]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun b₂ _ => ?_
      by_cases hb : b₁ = b₂
      · simp [hb]
      · have hiff : (a₁ + x * b₁ = a₂ + x * b₂) ↔ (a₁ - a₂) / (b₂ - b₁) = x := by
          have hne : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
          rw [div_eq_iff hne]
          constructor <;> intro h <;> linear_combination h
        simp [hb, hiff]
    rw [htriv, hnt_eq]
  have hcs : (#A ^ 2 : ℝ) ^ 2 ≤ (#(A + x • A) : ℝ) * ((#A ^ 2 : ℝ) + (NT x : ℝ)) := by
    have h1 : (∑ z ∈ A + x • A, (m z : ℝ)) ^ 2 ≤ (#(A + x • A) : ℝ) * ∑ z ∈ A + x • A, (m z : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsumR : ∑ z ∈ A + x • A, (m z : ℝ) = (#A : ℝ) ^ 2 := by exact_mod_cast hm_sum
    have hsqR : ∑ z ∈ A + x • A, (m z : ℝ) ^ 2 ≤ (#A : ℝ) ^ 2 + (NT x : ℝ) := by exact_mod_cast hm_sq
    rw [hsumR] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hsqR (Nat.cast_nonneg _))
  refine ⟨x, hxQ, ?_⟩
  have hQpos : (0 : ℝ) < (#Q : ℝ) := Nat.cast_pos.mpr hQne.card_pos
  have hNTxR : (#Q : ℝ) * (NT x : ℝ) ≤ (#A : ℝ) ^ 4 := by exact_mod_cast hNTx
  have hmulQ : (#A : ℝ) ^ 4 * (#Q : ℝ) ≤ (#(A + x • A) : ℝ) * ((#A : ℝ) ^ 2 * (#Q : ℝ) + (#A : ℝ) ^ 4) := by
    calc (#A : ℝ) ^ 4 * (#Q : ℝ)
        = ((#A : ℝ) ^ 2) ^ 2 * (#Q : ℝ) := by ring
      _ ≤ ((#(A + x • A) : ℝ) * ((#A : ℝ) ^ 2 + (NT x : ℝ))) * (#Q : ℝ) :=
          mul_le_mul_of_nonneg_right hcs hQpos.le
      _ = (#(A + x • A) : ℝ) * ((#A : ℝ) ^ 2 * (#Q : ℝ) + (#Q : ℝ) * (NT x : ℝ)) := by ring
      _ ≤ (#(A + x • A) : ℝ) * ((#A : ℝ) ^ 2 * (#Q : ℝ) + (#A : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hNTxR) (Nat.cast_nonneg _)
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hle : #A ^ 2 ≤ #Q
  · have hleR : (#A : ℝ) ^ 2 ≤ (#Q : ℝ) := by exact_mod_cast hle
    have hmin : (min (#A ^ 2) #Q : ℝ) = (#A : ℝ) ^ 2 := by
      have : min (#A ^ 2) #Q = #A ^ 2 := Nat.min_eq_left hle
      exact_mod_cast this
    rw [hmin]
    have hA4 : (#A : ℝ) ^ 4 ≤ (#A : ℝ) ^ 2 * (#Q : ℝ) := by nlinarith [pow_nonneg hApos.le 2]
    have hstep : (#A : ℝ) ^ 4 * (#Q : ℝ) ≤ 2 * (#(A + x • A) : ℝ) * ((#A : ℝ) ^ 2 * (#Q : ℝ)) := by
      calc (#A : ℝ) ^ 4 * (#Q : ℝ)
          ≤ (#(A + x • A) : ℝ) * ((#A : ℝ) ^ 2 * (#Q : ℝ) + (#A : ℝ) ^ 4) := hmulQ
        _ ≤ (#(A + x • A) : ℝ) * ((#A : ℝ) ^ 2 * (#Q : ℝ) + (#A : ℝ) ^ 2 * (#Q : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hA4) (Nat.cast_nonneg _)
        _ = 2 * (#(A + x • A) : ℝ) * ((#A : ℝ) ^ 2 * (#Q : ℝ)) := by ring
    have hpos : (0 : ℝ) < (#A : ℝ) ^ 2 * (#Q : ℝ) := mul_pos (pow_pos hApos 2) hQpos
    have hstep' : (#A : ℝ) ^ 2 * ((#A : ℝ) ^ 2 * (#Q : ℝ)) ≤ (2 * (#(A + x • A) : ℝ)) * ((#A : ℝ) ^ 2 * (#Q : ℝ)) := by
      linarith [show (#A : ℝ) ^ 2 * ((#A : ℝ) ^ 2 * (#Q : ℝ)) = (#A : ℝ) ^ 4 * (#Q : ℝ) by ring]
    exact le_of_mul_le_mul_right hstep' hpos
  · have hlt : #Q ≤ #A ^ 2 := le_of_not_ge hle
    have hltR : (#Q : ℝ) ≤ (#A : ℝ) ^ 2 := by exact_mod_cast hlt
    have hmin : (min (#A ^ 2) #Q : ℝ) = (#Q : ℝ) := by
      have : min (#A ^ 2) #Q = #Q := Nat.min_eq_right hlt
      exact_mod_cast this
    rw [hmin]
    have hstep : (#A : ℝ) ^ 4 * (#Q : ℝ) ≤ 2 * (#(A + x • A) : ℝ) * (#A : ℝ) ^ 4 := by
      have h2Q : (#A : ℝ) ^ 2 * (#Q : ℝ) ≤ (#A : ℝ) ^ 4 := by nlinarith [pow_nonneg hApos.le 2]
      calc (#A : ℝ) ^ 4 * (#Q : ℝ)
          ≤ (#(A + x • A) : ℝ) * ((#A : ℝ) ^ 2 * (#Q : ℝ) + (#A : ℝ) ^ 4) := hmulQ
        _ ≤ (#(A + x • A) : ℝ) * ((#A : ℝ) ^ 4 + (#A : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left (add_le_add h2Q le_rfl) (Nat.cast_nonneg _)
        _ = 2 * (#(A + x • A) : ℝ) * (#A : ℝ) ^ 4 := by ring
    exact le_of_mul_le_mul_right (by linarith) (pow_pos hApos 4)

/-! ### Part 2: Main Katz–Shen Sum-Product Theorem (3 Modular Cases, Zero Dyadic Loss) -/

private lemma card_add_self_ge {F : Type*} [Field F] [DecidableEq F] (A : Finset F) (hAne : A.Nonempty) :
    (#A : ℝ) ≤ (#(A + A) : ℝ) := by
  obtain ⟨a₀, ha₀⟩ := hAne
  have hsubA : A.image (a₀ + ·) ⊆ A + A := fun z hz => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz; exact Finset.add_mem_add ha₀ hb
  have hcard := Finset.card_le_card hsubA
  rw [Finset.card_image_of_injective A (add_right_injective a₀)] at hcard
  exact_mod_cast hcard

private lemma katzShen_case_add {F : Type*} [Field F] [DecidableEq F]
    (A A₁ : Finset F) (hAne : A.Nonempty) (hA₁_sub : A₁ ⊆ A)
    (N : ℝ) (hNpos : 0 < N) (hNdef_eq : N = (#A : ℝ) ^ 2 / (2 * (#(A * A) : ℝ)))
    (hA₁_card : N ≤ (#A₁ : ℝ))
    (hAA_ge : (#A : ℝ) ≤ (#(A * A) : ℝ))
    (h4bound : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₁, ∀ b₁ ∈ A₁, ∀ b₂ ∈ A₁,
      (#(a₁ • A + (-a₂) • A + b₁ • A + (-b₂) • A) : ℝ) * (#A : ℝ) ^ 3 * N ^ 4 ≤
        2 ^ 16 * (#(A + A) : ℝ) ^ 8)
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : F}
    (ha₁ : a₁ ∈ A₁) (ha₂ : a₂ ∈ A₁) (hb₁ : b₁ ∈ A₁) (hb₂ : b₂ ∈ A₁) (hne1 : b₁ ≠ b₂)
    (hc₁ : c₁ ∈ A₁) (hc₂ : c₂ ∈ A₁) (hd₁ : d₁ ∈ A₁) (hd₂ : d₂ ∈ A₁) (hne2 : d₁ ≠ d₂)
    (hnotQ : ∀ u₁ ∈ A₁, ∀ u₂ ∈ A₁, ∀ v₁ ∈ A₁, ∀ v₂ ∈ A₁, v₁ ≠ v₂ →
      (u₁ - u₂) / (v₁ - v₂) ≠ (a₁ - a₂) / (b₁ - b₂) + (c₁ - c₂) / (d₁ - d₂)) :
    (#A : ℝ) ^ 51 ≤ 2 ^ 70 * (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 := by
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hAApos : (0 : ℝ) < (#(A * A) : ℝ) := lt_of_lt_of_le hApos hAA_ge
  have hApA_ge := card_add_self_ge A hAne
  have hL12 := katzShen_lemma12 A₁ ((a₁ - a₂) / (b₁ - b₂) + (c₁ - c₂) / (d₁ - d₂)) hnotQ
  set s₁ := b₁ - b₂
  set s₂ := d₁ - d₂
  have hs1 : s₁ ≠ 0 := sub_ne_zero.mpr hne1
  have hs2 : s₂ ≠ 0 := sub_ne_zero.mpr hne2
  have hs12 : s₁ * s₂ ≠ 0 := mul_ne_zero hs1 hs2
  have hscale : #A₁ ^ 2 ≤ #((s₁ * s₂) • A + (s₁ * (c₁ - c₂)) • A + ((a₁ - a₂) * s₂) • A) := by
    rw [← hL12, ← card_smul_field (s₁ * s₂) hs12 (A₁ + ((a₁ - a₂) / s₁ + (c₁ - c₂) / s₂) • A₁)]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_smul_finset.mp hz
    obtain ⟨u, hu, y, hy, rfl⟩ := Finset.mem_add.mp hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_smul_finset.mp hy
    have hid : s₁ * s₂ * (u + ((a₁ - a₂) / s₁ + (c₁ - c₂) / s₂) * v) =
        s₁ * s₂ * u + s₁ * (c₁ - c₂) * v + (a₁ - a₂) * s₂ * v := by
      field_simp [hs1, hs2]; ring
    rw [smul_eq_mul, smul_eq_mul, hid]
    exact Finset.add_mem_add
      (Finset.add_mem_add
        (Finset.mem_smul_finset.mpr ⟨u, hA₁_sub hu, rfl⟩)
        (Finset.mem_smul_finset.mpr ⟨v, hA₁_sub hv, rfl⟩))
      (Finset.mem_smul_finset.mpr ⟨v, hA₁_sub hv, rfl⟩)
  have hX : ((s₁ * s₂) • A).Nonempty := hAne.image _
  have h3 := card_add_three_le ((s₁ * s₂) • A) ((s₁ * s₂) • A)
    ((s₁ * (c₁ - c₂)) • A) (((a₁ - a₂) * s₂) • A) hX
  rw [card_smul_field (s₁ * s₂) hs12 A] at h3
  have hterm1 : #((s₁ * s₂) • A + (s₁ * s₂) • A) = #(A + A) := by
    rw [← smul_add_distrib_finset, card_smul_field (s₁ * s₂) hs12]
  have hterm2 : #((s₁ * s₂) • A + (s₁ * (c₁ - c₂)) • A) ≤
      #(d₁ • A + (-d₂) • A + c₁ • A + (-c₂) • A) := by
    have heq : (s₁ * s₂) • A + (s₁ * (c₁ - c₂)) • A = s₁ • (s₂ • A + (c₁ - c₂) • A) := by
      rw [smul_add_distrib_finset, mul_smul, mul_smul]
    rw [heq, card_smul_field s₁ hs1]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp hw₁
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hw₂
    have hid : (d₁ - d₂) * x + (c₁ - c₂) * y = d₁ * x + (-d₂) * x + c₁ * y + (-c₂) * y := by ring
    simp only [smul_eq_mul, s₂, hid]
    exact Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add
      (Finset.mem_smul_finset.mpr ⟨x, hx, rfl⟩) (Finset.mem_smul_finset.mpr ⟨x, hx, rfl⟩))
      (Finset.mem_smul_finset.mpr ⟨y, hy, rfl⟩)) (Finset.mem_smul_finset.mpr ⟨y, hy, rfl⟩)
  have hterm3 : #((s₁ * s₂) • A + ((a₁ - a₂) * s₂) • A) ≤
      #(b₁ • A + (-b₂) • A + a₁ • A + (-a₂) • A) := by
    have heq : (s₁ * s₂) • A + ((a₁ - a₂) * s₂) • A = s₂ • (s₁ • A + (a₁ - a₂) • A) := by
      rw [smul_add_distrib_finset, mul_comm s₁ s₂, mul_smul, mul_comm (a₁ - a₂) s₂, mul_smul]
    rw [heq, card_smul_field s₂ hs2]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp hw₁
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hw₂
    have hid : (b₁ - b₂) * x + (a₁ - a₂) * y = b₁ * x + (-b₂) * x + a₁ * y + (-a₂) * y := by ring
    simp only [smul_eq_mul, s₁, hid]
    exact Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add
      (Finset.mem_smul_finset.mpr ⟨x, hx, rfl⟩) (Finset.mem_smul_finset.mpr ⟨x, hx, rfl⟩))
      (Finset.mem_smul_finset.mpr ⟨y, hy, rfl⟩)) (Finset.mem_smul_finset.mpr ⟨y, hy, rfl⟩)
  have hNleA : N ≤ (#A : ℝ) := by
    rw [hNdef_eq]
    have : (#A : ℝ) ^ 2 ≤ (#A : ℝ) * (2 * (#(A * A) : ℝ)) := by nlinarith
    exact (div_le_iff₀ (show (0 : ℝ) < 2 * (#(A * A) : ℝ) by positivity)).mpr this
  have ht1_bound : (#(A + A) : ℝ) * (#A : ℝ) ^ 3 * N ^ 4 ≤ (#(A + A) : ℝ) ^ 8 := by
    have h1 : (#A : ℝ) ^ 3 ≤ (#(A + A) : ℝ) ^ 3 := pow_le_pow_left₀ hApos.le hApA_ge 3
    have h2 : N ^ 4 ≤ (#(A + A) : ℝ) ^ 4 := pow_le_pow_left₀ hNpos.le (hNleA.trans hApA_ge) 4
    have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
    calc (#(A + A) : ℝ) * (#A : ℝ) ^ 3 * N ^ 4
        = (#(A + A) : ℝ) * ((#A : ℝ) ^ 3 * N ^ 4) := by ring
      _ ≤ (#(A + A) : ℝ) * ((#(A + A) : ℝ) ^ 3 * (#(A + A) : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
      _ = (#(A + A) : ℝ) ^ 8 := by ring
  have hb2 := h4bound d₁ hd₁ d₂ hd₂ c₁ hc₁ c₂ hc₂
  have hb3 := h4bound b₁ hb₁ b₂ hb₂ a₁ ha₁ a₂ ha₂
  have ht2R : (#((s₁ * s₂) • A + (s₁ * (c₁ - c₂)) • A) : ℝ) * (#A : ℝ) ^ 3 * N ^ 4 ≤
      2 ^ 16 * (#(A + A) : ℝ) ^ 8 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hterm2) (by positivity)) (by positivity)).trans hb2
  have ht3R : (#((s₁ * s₂) • A + ((a₁ - a₂) * s₂) • A) : ℝ) * (#A : ℝ) ^ 3 * N ^ 4 ≤
      2 ^ 16 * (#(A + A) : ℝ) ^ 8 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hterm3) (by positivity)) (by positivity)).trans hb3
  have hsum3 :
      ((#((s₁ * s₂) • A + (s₁ * s₂) • A) : ℝ) +
       (#((s₁ * s₂) • A + (s₁ * (c₁ - c₂)) • A) : ℝ) +
       (#((s₁ * s₂) • A + ((a₁ - a₂) * s₂) • A) : ℝ)) * ((#A : ℝ) ^ 3 * N ^ 4) ≤
      2 ^ 18 * (#(A + A) : ℝ) ^ 8 := by
    rw [hterm1, add_mul, add_mul]
    have h1' : (#(A + A) : ℝ) * ((#A : ℝ) ^ 3 * N ^ 4) ≤ (#(A + A) : ℝ) ^ 8 := by linarith
    have h2' : (#((s₁ * s₂) • A + (s₁ * (c₁ - c₂)) • A) : ℝ) * ((#A : ℝ) ^ 3 * N ^ 4) ≤
        2 ^ 16 * (#(A + A) : ℝ) ^ 8 := by linarith
    have h3' : (#((s₁ * s₂) • A + ((a₁ - a₂) * s₂) • A) : ℝ) * ((#A : ℝ) ^ 3 * N ^ 4) ≤
        2 ^ 16 * (#(A + A) : ℝ) ^ 8 := by linarith
    have hnn : (0 : ℝ) ≤ (#(A + A) : ℝ) ^ 8 := pow_nonneg (Nat.cast_nonneg _) 8
    linarith
  have hscR : (#A₁ : ℝ) ^ 2 ≤ (#((s₁ * s₂) • A + (s₁ * (c₁ - c₂)) • A + ((a₁ - a₂) * s₂) • A) : ℝ) := by
    exact_mod_cast hscale
  have hcube : (#A₁ : ℝ) ^ 2 * (#A : ℝ) ^ 11 * N ^ 12 ≤ 2 ^ 54 * (#(A + A) : ℝ) ^ 24 := by
    have hstep1 : (#A₁ : ℝ) ^ 2 * (#A : ℝ) ^ 2 ≤
        (#((s₁ * s₂) • A + (s₁ * s₂) • A) + #((s₁ * s₂) • A + (s₁ * (c₁ - c₂)) • A) +
         #((s₁ * s₂) • A + ((a₁ - a₂) * s₂) • A) : ℝ) ^ 3 :=
      (mul_le_mul_of_nonneg_right hscR (pow_nonneg hApos.le 2)).trans h3
    have hnn3 : (0 : ℝ) ≤ ((#A : ℝ) ^ 3 * N ^ 4) ^ 3 := pow_nonneg (mul_nonneg (pow_nonneg hApos.le 3) (pow_nonneg hNpos.le 4)) 3
    calc (#A₁ : ℝ) ^ 2 * (#A : ℝ) ^ 11 * N ^ 12
        = ((#A₁ : ℝ) ^ 2 * (#A : ℝ) ^ 2) * ((#A : ℝ) ^ 3 * N ^ 4) ^ 3 := by ring
      _ ≤ ((#((s₁ * s₂) • A + (s₁ * s₂) • A) + #((s₁ * s₂) • A + (s₁ * (c₁ - c₂)) • A) +
            #((s₁ * s₂) • A + ((a₁ - a₂) * s₂) • A) : ℝ) ^ 3) * ((#A : ℝ) ^ 3 * N ^ 4) ^ 3 :=
          mul_le_mul_of_nonneg_right hstep1 hnn3
      _ = (((#((s₁ * s₂) • A + (s₁ * s₂) • A) : ℝ) +
            (#((s₁ * s₂) • A + (s₁ * (c₁ - c₂)) • A) : ℝ) +
            (#((s₁ * s₂) • A + ((a₁ - a₂) * s₂) • A) : ℝ)) * ((#A : ℝ) ^ 3 * N ^ 4)) ^ 3 := by ring
      _ ≤ (2 ^ 18 * (#(A + A) : ℝ) ^ 8) ^ 3 :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hApos.le 3) (pow_nonneg hNpos.le 4))) hsum3 3
      _ = 2 ^ 54 * (#(A + A) : ℝ) ^ 24 := by ring
  have hN14 : N ^ 14 * (#A : ℝ) ^ 11 ≤ 2 ^ 54 * (#(A + A) : ℝ) ^ 24 := by
    have hN2 : N ^ 2 ≤ (#A₁ : ℝ) ^ 2 := pow_le_pow_left₀ hNpos.le hA₁_card 2
    have hnn : (0 : ℝ) ≤ (#A : ℝ) ^ 11 * N ^ 12 := mul_nonneg (pow_nonneg hApos.le 11) (pow_nonneg hNpos.le 12)
    nlinarith
  have hNdef : N ^ 14 * (2 * (#(A * A) : ℝ)) ^ 14 = (#A : ℝ) ^ 28 := by
    rw [hNdef_eq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 14 (mul_ne_zero two_ne_zero hAApos.ne'))]; ring
  have hplug : (#A : ℝ) ^ 39 ≤ 2 ^ 68 * (#(A + A) : ℝ) ^ 24 * (#(A * A) : ℝ) ^ 14 := by
    have hmul := mul_le_mul_of_nonneg_right hN14 (pow_nonneg (mul_nonneg zero_le_two hAApos.le) 14)
    calc (#A : ℝ) ^ 39 = N ^ 14 * (2 * (#(A * A) : ℝ)) ^ 14 * (#A : ℝ) ^ 11 := by rw [hNdef]; ring
      _ = (N ^ 14 * (#A : ℝ) ^ 11) * (2 * (#(A * A) : ℝ)) ^ 14 := by ring
      _ ≤ (2 ^ 54 * (#(A + A) : ℝ) ^ 24) * (2 * (#(A * A) : ℝ)) ^ 14 := hmul
      _ = 2 ^ 68 * (#(A + A) : ℝ) ^ 24 * (#(A * A) : ℝ) ^ 14 := by ring
  have h12 : (#A : ℝ) ^ 12 ≤ (#(A + A) : ℝ) ^ 8 * (#(A * A) : ℝ) ^ 4 := by
    calc (#A : ℝ) ^ 12 = (#A : ℝ) ^ 8 * (#A : ℝ) ^ 4 := by ring
      _ ≤ (#(A + A) : ℝ) ^ 8 * (#(A * A) : ℝ) ^ 4 :=
          mul_le_mul (pow_le_pow_left₀ hApos.le hApA_ge 8) (pow_le_pow_left₀ hApos.le hAA_ge 4)
            (pow_nonneg hApos.le 4) (pow_nonneg (Nat.cast_nonneg _) 8)
  calc (#A : ℝ) ^ 51 = (#A : ℝ) ^ 39 * (#A : ℝ) ^ 12 := by ring
    _ ≤ (2 ^ 68 * (#(A + A) : ℝ) ^ 24 * (#(A * A) : ℝ) ^ 14) *
        ((#(A + A) : ℝ) ^ 8 * (#(A * A) : ℝ) ^ 4) :=
        mul_le_mul hplug h12 (pow_nonneg hApos.le 12) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 24)) (pow_nonneg hAApos.le 14))
    _ = 2 ^ 68 * (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 := by ring
    _ ≤ 2 ^ 70 * (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 := by
        have hnn : (0 : ℝ) ≤ (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 :=
          mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 32) (pow_nonneg hAApos.le 18)
        nlinarith [show (2 : ℝ) ^ 68 ≤ 2 ^ 70 by norm_num]

private lemma katzShen_case_mul {F : Type*} [Field F] [DecidableEq F]
    (A A₁ : Finset F) (hAne : A.Nonempty) (hA0 : (0 : F) ∉ A) (hA₁_sub : A₁ ⊆ A)
    (b₀ : F) (hb₀0 : b₀ ≠ 0)
    (N : ℝ) (hNpos : 0 < N) (hNdef_eq : N = (#A : ℝ) ^ 2 / (2 * (#(A * A) : ℝ)))
    (hA₁_card : N ≤ (#A₁ : ℝ))
    (hA₁_inter : ∀ a ∈ A₁, N ≤ (#((b₀ • A) ∩ (a • A)) : ℝ))
    (hAApos : (0 : ℝ) < (#(A * A) : ℝ))
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : F}
    (ha₁ : a₁ ∈ A₁) (ha₂ : a₂ ∈ A₁) (hb₁ : b₁ ∈ A₁) (hb₂ : b₂ ∈ A₁) (hne1 : b₁ ≠ b₂)
    (hc₁ : c₁ ∈ A₁) (hc₂ : c₂ ∈ A₁) (hd₁ : d₁ ∈ A₁) (hd₂ : d₂ ∈ A₁) (hne2 : d₁ ≠ d₂)
    (hnotQ : ∀ u₁ ∈ A₁, ∀ u₂ ∈ A₁, ∀ v₁ ∈ A₁, ∀ v₂ ∈ A₁, v₁ ≠ v₂ →
      (u₁ - u₂) / (v₁ - v₂) ≠ ((a₁ - a₂) / (b₁ - b₂)) * ((c₁ - c₂) / (d₁ - d₂))) :
    (#A : ℝ) ^ 51 ≤ 2 ^ 70 * (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 := by
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hL12 := katzShen_lemma12 A₁ (((a₁ - a₂) / (b₁ - b₂)) * ((c₁ - c₂) / (d₁ - d₂))) hnotQ
  set s := (b₁ - b₂) * (d₁ - d₂)
  have hs : s ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne1) (sub_ne_zero.mpr hne2)
  let B : Fin 8 → Finset F :=
    ![ (b₁ * d₁) • A, (-(b₁ * d₂)) • A, (-(b₂ * d₁)) • A, (b₂ * d₂) • A,
       (a₁ * c₁) • A, (-(a₁ * c₂)) • A, (-(a₂ * c₁)) • A, (a₂ * c₂) • A ]
  have hscale : #A₁ ^ 2 ≤ #(B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7) := by
    rw [← hL12, ← card_smul_field s hs (A₁ + (((a₁ - a₂) / (b₁ - b₂)) * ((c₁ - c₂) / (d₁ - d₂))) • A₁)]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_smul_finset.mp hz
    obtain ⟨u, hu, y, hy, rfl⟩ := Finset.mem_add.mp hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_smul_finset.mp hy
    have hid : s * (u + ((a₁ - a₂) / (b₁ - b₂)) * ((c₁ - c₂) / (d₁ - d₂)) * v) =
        (b₁ * d₁) * u + (-(b₁ * d₂)) * u + (-(b₂ * d₁)) * u + (b₂ * d₂) * u +
        (a₁ * c₁) * v + (-(a₁ * c₂)) * v + (-(a₂ * c₁)) * v + (a₂ * c₂) * v := by
      simp only [s]
      have h1 : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne1
      have h2 : d₁ - d₂ ≠ 0 := sub_ne_zero.mpr hne2
      field_simp [h1, h2]; ring
    rw [smul_eq_mul, smul_eq_mul, hid]
    have huA := hA₁_sub hu
    have hvA := hA₁_sub hv
    refine Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add
      (Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact Finset.mem_smul_finset.mpr ⟨u, huA, rfl⟩
    · exact Finset.mem_smul_finset.mpr ⟨u, huA, rfl⟩
    · exact Finset.mem_smul_finset.mpr ⟨u, huA, rfl⟩
    · exact Finset.mem_smul_finset.mpr ⟨u, huA, rfl⟩
    · exact Finset.mem_smul_finset.mpr ⟨v, hvA, rfl⟩
    · exact Finset.mem_smul_finset.mpr ⟨v, hvA, rfl⟩
    · exact Finset.mem_smul_finset.mpr ⟨v, hvA, rfl⟩
    · exact Finset.mem_smul_finset.mpr ⟨v, hvA, rfl⟩
  have hX : ((b₀ * b₀) • A).Nonempty := hAne.image _
  have h8 := card_add_eight_le ((b₀ * b₀) • A) hX B
  rw [card_smul_field (b₀ * b₀) (mul_ne_zero hb₀0 hb₀0) A] at h8
  have hterm : ∀ u ∈ A₁, ∀ v ∈ A₁,
      (#((b₀ * b₀) • A + (u * v) • A) : ℝ) * (#A : ℝ) * N ^ 2 ≤ 4 * (#(A + A) : ℝ) ^ 4 ∧
      (#((b₀ * b₀) • A + (-(u * v)) • A) : ℝ) * (#A : ℝ) * N ^ 2 ≤ 16 * (#(A + A) : ℝ) ^ 4 := by
    intro u hu v hv
    have hu0 : u ≠ 0 := fun h => hA0 (h ▸ hA₁_sub hu)
    have hv0 : v ≠ 0 := fun h => hA0 (h ▸ hA₁_sub hv)
    have hNu : N ≤ (#((u • A) ∩ (b₀ • A)) : ℝ) := by rw [Finset.inter_comm]; exact hA₁_inter u hu
    have hNv : N ≤ (#((v • A) ∩ (b₀ • A)) : ℝ) := by rw [Finset.inter_comm]; exact hA₁_inter v hv
    have hNsq : N ^ 2 ≤ (#((u • A) ∩ (b₀ • A)) : ℝ) * (#((v • A) ∩ (b₀ • A)) : ℝ) := by
      rw [sq]; exact mul_le_mul hNu hNv hNpos.le (Nat.cast_nonneg _)
    have hcor := katzShen_cor18 A u v b₀ hu0 hv0 hb₀0
    constructor
    · rw [add_comm]
      have hmulN := mul_le_mul_of_nonneg_left hNsq
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) #((u * v) • A + (b₀ * b₀) • A)) hApos.le)
      exact (by linarith : (#((u * v) • A + (b₀ * b₀) • A) : ℝ) * (#A : ℝ) * N ^ 2 ≤ _).trans hcor.1
    · have heq : #((b₀ * b₀) • A + (-(u * v)) • A) = #((u * v) • A - (b₀ * b₀) • A) := by
        rw [neg_smul_finset, ← sub_eq_add_neg, ← Finset.card_neg, neg_sub]
      rw [heq]
      have hmulN := mul_le_mul_of_nonneg_left hNsq
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) #((u * v) • A - (b₀ * b₀) • A)) hApos.le)
      exact (by linarith : (#((u * v) • A - (b₀ * b₀) • A) : ℝ) * (#A : ℝ) * N ^ 2 ≤ _).trans hcor.2
  have hsum8 : (∑ i : Fin 8, (#((b₀ * b₀) • A + B i) : ℝ)) * ((#A : ℝ) * N ^ 2) ≤
      80 * (#(A + A) : ℝ) ^ 4 := by
    rw [Fin.sum_univ_eight, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul]
    dsimp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have t0 := (hterm b₁ hb₁ d₁ hd₁).1
    have t1 := (hterm b₁ hb₁ d₂ hd₂).2
    have t2 := (hterm b₂ hb₂ d₁ hd₁).2
    have t3 := (hterm b₂ hb₂ d₂ hd₂).1
    have t4 := (hterm a₁ ha₁ c₁ hc₁).1
    have t5 := (hterm a₁ ha₁ c₂ hc₂).2
    have t6 := (hterm a₂ ha₂ c₁ hc₁).2
    have t7 := (hterm a₂ ha₂ c₂ hc₂).1
    nlinarith
  have hscR : (#A₁ : ℝ) ^ 2 ≤ (#(B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7) : ℝ) := by
    exact_mod_cast hscale
  have hpow8 : (#A₁ : ℝ) ^ 2 * (#A : ℝ) ^ 15 * N ^ 16 ≤ 80 ^ 8 * (#(A + A) : ℝ) ^ 32 := by
    have hstep1 : (#A₁ : ℝ) ^ 2 * (#A : ℝ) ^ 7 ≤ (∑ i : Fin 8, (#((b₀ * b₀) • A + B i) : ℝ)) ^ 8 :=
      (mul_le_mul_of_nonneg_right hscR (pow_nonneg hApos.le 7)).trans h8
    have hnn8 : (0 : ℝ) ≤ ((#A : ℝ) * N ^ 2) ^ 8 := pow_nonneg (mul_nonneg hApos.le (pow_nonneg hNpos.le 2)) 8
    calc (#A₁ : ℝ) ^ 2 * (#A : ℝ) ^ 15 * N ^ 16
        = ((#A₁ : ℝ) ^ 2 * (#A : ℝ) ^ 7) * ((#A : ℝ) * N ^ 2) ^ 8 := by ring
      _ ≤ (∑ i : Fin 8, (#((b₀ * b₀) • A + B i) : ℝ)) ^ 8 * ((#A : ℝ) * N ^ 2) ^ 8 :=
          mul_le_mul_of_nonneg_right hstep1 hnn8
      _ = ((∑ i : Fin 8, (#((b₀ * b₀) • A + B i) : ℝ)) * ((#A : ℝ) * N ^ 2)) ^ 8 := by ring
      _ ≤ (80 * (#(A + A) : ℝ) ^ 4) ^ 8 :=
          pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (mul_nonneg hApos.le (pow_nonneg hNpos.le 2))) hsum8 8
      _ = 80 ^ 8 * (#(A + A) : ℝ) ^ 32 := by ring
  have hN18 : N ^ 18 * (#A : ℝ) ^ 15 ≤ 80 ^ 8 * (#(A + A) : ℝ) ^ 32 := by
    have hN2 : N ^ 2 ≤ (#A₁ : ℝ) ^ 2 := pow_le_pow_left₀ hNpos.le hA₁_card 2
    have hnn : (0 : ℝ) ≤ (#A : ℝ) ^ 15 * N ^ 16 := mul_nonneg (pow_nonneg hApos.le 15) (pow_nonneg hNpos.le 16)
    nlinarith
  have hNdef : N ^ 18 * (2 * (#(A * A) : ℝ)) ^ 18 = (#A : ℝ) ^ 36 := by
    rw [hNdef_eq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 18 (mul_ne_zero two_ne_zero hAApos.ne'))]; ring
  have hmul' := mul_le_mul_of_nonneg_right hN18 (pow_nonneg (mul_nonneg zero_le_two hAApos.le) 18)
  calc (#A : ℝ) ^ 51 = N ^ 18 * (2 * (#(A * A) : ℝ)) ^ 18 * (#A : ℝ) ^ 15 := by rw [hNdef]; ring
    _ = (N ^ 18 * (#A : ℝ) ^ 15) * (2 * (#(A * A) : ℝ)) ^ 18 := by ring
    _ ≤ (80 ^ 8 * (#(A + A) : ℝ) ^ 32) * (2 * (#(A * A) : ℝ)) ^ 18 := hmul'
    _ = (80 ^ 8 * 2 ^ 18) * (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 := by ring
    _ ≤ 2 ^ 70 * (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 := by
        have hconst : (80 : ℝ) ^ 8 * 2 ^ 18 ≤ 2 ^ 70 := by norm_num
        have hnn : (0 : ℝ) ≤ (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 :=
          mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 32) (pow_nonneg hAApos.le 18)
        nlinarith

private lemma katzShen_case_top {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A A₁ Q₁ : Finset F) (hAne : A.Nonempty) (hA₁_sub : A₁ ⊆ A) (hA₁_two : 2 ≤ #A₁)
    (hQ₁_iff : ∀ x, x ∈ Q₁ ↔ ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₁, ∃ b₁ ∈ A₁, ∃ b₂ ∈ A₁, b₁ ≠ b₂ ∧ (a₁ - a₂) / (b₁ - b₂) = x)
    (hQcard : #Q₁ = Fintype.card F)
    (N : ℝ) (hNpos : 0 < N) (hNdef_eq : N = (#A : ℝ) ^ 2 / (2 * (#(A * A) : ℝ)))
    (hA₁_card : N ≤ (#A₁ : ℝ))
    (hAA_ge : (#A : ℝ) ≤ (#(A * A) : ℝ))
    (h4bound : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₁, ∀ b₁ ∈ A₁, ∀ b₂ ∈ A₁,
      (#(a₁ • A + (-a₂) • A + b₁ • A + (-b₂) • A) : ℝ) * (#A : ℝ) ^ 3 * N ^ 4 ≤
        2 ^ 16 * (#(A + A) : ℝ) ^ 8) :
    (#A : ℝ) ^ 11 * (Fintype.card F : ℝ) ≤ 2 ^ 30 * (#(A + A) : ℝ) ^ 8 * (#(A * A) : ℝ) ^ 4 ∨
    (#A : ℝ) ^ 51 ≤ 2 ^ 70 * (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 := by
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hAApos : (0 : ℝ) < (#(A * A) : ℝ) := lt_of_lt_of_le hApos hAA_ge
  have hApA_ge := card_add_self_ge A hAne
  obtain ⟨x, hxQ, hL11⟩ := katzShen_lemma11 A₁ Q₁ hA₁_two hQ₁_iff
  obtain ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hne, rfl⟩ := (hQ₁_iff x).mp hxQ
  have hs : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne
  have hscale : #(A₁ + ((a₁ - a₂) / (b₁ - b₂)) • A₁) ≤
      #(b₁ • A + (-b₂) • A + a₁ • A + (-a₂) • A) := by
    rw [← card_smul_field (b₁ - b₂) hs]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_smul_finset.mp hz
    obtain ⟨u, hu, y, hy, rfl⟩ := Finset.mem_add.mp hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_smul_finset.mp hy
    have hid : (b₁ - b₂) * (u + (a₁ - a₂) / (b₁ - b₂) * v) =
        b₁ * u + (-b₂) * u + a₁ * v + (-a₂) * v := by field_simp [hs]; ring
    rw [smul_eq_mul, smul_eq_mul, hid]
    exact Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add
      (Finset.mem_smul_finset.mpr ⟨u, hA₁_sub hu, rfl⟩)
      (Finset.mem_smul_finset.mpr ⟨u, hA₁_sub hu, rfl⟩))
      (Finset.mem_smul_finset.mpr ⟨v, hA₁_sub hv, rfl⟩))
      (Finset.mem_smul_finset.mpr ⟨v, hA₁_sub hv, rfl⟩)
  have h4b := h4bound b₁ hb₁ b₂ hb₂ a₁ ha₁ a₂ ha₂
  have hmin_bound : (min (#A₁ ^ 2) #Q₁ : ℝ) * (#A : ℝ) ^ 3 * N ^ 4 ≤ 2 ^ 17 * (#(A + A) : ℝ) ^ 8 := by
    have hscR : (#(A₁ + ((a₁ - a₂) / (b₁ - b₂)) • A₁) : ℝ) ≤
        (#(b₁ • A + (-b₂) • A + a₁ • A + (-a₂) • A) : ℝ) := by exact_mod_cast hscale
    have hnn : (0 : ℝ) ≤ (#A : ℝ) ^ 3 * N ^ 4 := mul_nonneg (pow_nonneg hApos.le 3) (pow_nonneg hNpos.le 4)
    calc (min (#A₁ ^ 2) #Q₁ : ℝ) * (#A : ℝ) ^ 3 * N ^ 4
        = (min (#A₁ ^ 2) #Q₁ : ℝ) * ((#A : ℝ) ^ 3 * N ^ 4) := by ring
      _ ≤ (2 * (#(A₁ + ((a₁ - a₂) / (b₁ - b₂)) • A₁) : ℝ)) * ((#A : ℝ) ^ 3 * N ^ 4) :=
          mul_le_mul_of_nonneg_right hL11 hnn
      _ ≤ 2 * ((#(b₁ • A + (-b₂) • A + a₁ • A + (-a₂) • A) : ℝ) * (#A : ℝ) ^ 3 * N ^ 4) := by nlinarith
      _ ≤ 2 * (2 ^ 16 * (#(A + A) : ℝ) ^ 8) := by linarith
      _ = 2 ^ 17 * (#(A + A) : ℝ) ^ 8 := by ring
  by_cases hle : #A₁ ^ 2 ≤ #Q₁
  · right
    have hmin : (min (#A₁ ^ 2) #Q₁ : ℝ) = (#A₁ : ℝ) ^ 2 := by
      have : min (#A₁ ^ 2) #Q₁ = #A₁ ^ 2 := Nat.min_eq_left hle
      exact_mod_cast this
    rw [hmin] at hmin_bound
    have hN6 : (#A : ℝ) ^ 15 ≤ 2 ^ 23 * (#(A + A) : ℝ) ^ 8 * (#(A * A) : ℝ) ^ 6 := by
      have h1 : N ^ 6 * (#A : ℝ) ^ 3 ≤ 2 ^ 17 * (#(A + A) : ℝ) ^ 8 := by
        have hN2 : N ^ 2 ≤ (#A₁ : ℝ) ^ 2 := pow_le_pow_left₀ hNpos.le hA₁_card 2
        have hnn : (0 : ℝ) ≤ (#A : ℝ) ^ 3 * N ^ 4 := mul_nonneg (pow_nonneg hApos.le 3) (pow_nonneg hNpos.le 4)
        calc N ^ 6 * (#A : ℝ) ^ 3 = N ^ 2 * ((#A : ℝ) ^ 3 * N ^ 4) := by ring
          _ ≤ (#A₁ : ℝ) ^ 2 * ((#A : ℝ) ^ 3 * N ^ 4) := mul_le_mul_of_nonneg_right hN2 hnn
          _ = (#A₁ : ℝ) ^ 2 * (#A : ℝ) ^ 3 * N ^ 4 := by ring
          _ ≤ 2 ^ 17 * (#(A + A) : ℝ) ^ 8 := hmin_bound
      have hNdef : N ^ 6 * (2 * (#(A * A) : ℝ)) ^ 6 = (#A : ℝ) ^ 12 := by
        rw [hNdef_eq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 6 (mul_ne_zero two_ne_zero hAApos.ne'))]; ring
      have hmul' := mul_le_mul_of_nonneg_right h1 (pow_nonneg (mul_nonneg zero_le_two hAApos.le) 6)
      calc (#A : ℝ) ^ 15 = N ^ 6 * (2 * (#(A * A) : ℝ)) ^ 6 * (#A : ℝ) ^ 3 := by rw [hNdef]; ring
        _ = (N ^ 6 * (#A : ℝ) ^ 3) * (2 * (#(A * A) : ℝ)) ^ 6 := by ring
        _ ≤ (2 ^ 17 * (#(A + A) : ℝ) ^ 8) * (2 * (#(A * A) : ℝ)) ^ 6 := hmul'
        _ = 2 ^ 23 * (#(A + A) : ℝ) ^ 8 * (#(A * A) : ℝ) ^ 6 := by ring
    have h36 : (#A : ℝ) ^ 36 ≤ (#(A + A) : ℝ) ^ 24 * (#(A * A) : ℝ) ^ 12 := by
      calc (#A : ℝ) ^ 36 = (#A : ℝ) ^ 24 * (#A : ℝ) ^ 12 := by ring
        _ ≤ (#(A + A) : ℝ) ^ 24 * (#(A * A) : ℝ) ^ 12 :=
            mul_le_mul (pow_le_pow_left₀ hApos.le hApA_ge 24) (pow_le_pow_left₀ hApos.le hAA_ge 12)
              (pow_nonneg hApos.le 12) (pow_nonneg (Nat.cast_nonneg _) 24)
    have hnn32 : (0 : ℝ) ≤ (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 32) (pow_nonneg hAApos.le 18)
    calc (#A : ℝ) ^ 51 = (#A : ℝ) ^ 15 * (#A : ℝ) ^ 36 := by ring
      _ ≤ (2 ^ 23 * (#(A + A) : ℝ) ^ 8 * (#(A * A) : ℝ) ^ 6) *
          ((#(A + A) : ℝ) ^ 24 * (#(A * A) : ℝ) ^ 12) :=
          mul_le_mul hN6 h36 (pow_nonneg hApos.le 36)
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 8)) (pow_nonneg hAApos.le 6))
      _ = 2 ^ 23 * ((#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18) := by ring
      _ ≤ 2 ^ 70 * ((#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18) :=
          mul_le_mul_of_nonneg_right (by norm_num) hnn32
      _ = 2 ^ 70 * (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 := by ring
  · left
    have hmin : (min (#A₁ ^ 2) #Q₁ : ℝ) = (Fintype.card F : ℝ) := by
      have : min (#A₁ ^ 2) #Q₁ = #Q₁ := Nat.min_eq_right (le_of_not_ge hle)
      rw [← hQcard]; exact_mod_cast this
    rw [hmin] at hmin_bound
    have hNdef : N ^ 4 * (2 * (#(A * A) : ℝ)) ^ 4 = (#A : ℝ) ^ 8 := by
      rw [hNdef_eq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 4 (mul_ne_zero two_ne_zero hAApos.ne'))]; ring
    have hmul' := mul_le_mul_of_nonneg_right hmin_bound (pow_nonneg (mul_nonneg zero_le_two hAApos.le) 4)
    have hnn8 : (0 : ℝ) ≤ (#(A + A) : ℝ) ^ 8 * (#(A * A) : ℝ) ^ 4 :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 8) (pow_nonneg hAApos.le 4)
    calc (#A : ℝ) ^ 11 * (Fintype.card F : ℝ)
        = (Fintype.card F : ℝ) * (#A : ℝ) ^ 3 * (N ^ 4 * (2 * (#(A * A) : ℝ)) ^ 4) := by rw [hNdef]; ring
      _ = ((Fintype.card F : ℝ) * (#A : ℝ) ^ 3 * N ^ 4) * (2 * (#(A * A) : ℝ)) ^ 4 := by ring
      _ ≤ (2 ^ 17 * (#(A + A) : ℝ) ^ 8) * (2 * (#(A * A) : ℝ)) ^ 4 := hmul'
      _ = 2 ^ 21 * ((#(A + A) : ℝ) ^ 8 * (#(A * A) : ℝ) ^ 4) := by ring
      _ ≤ 2 ^ 30 * ((#(A + A) : ℝ) ^ 8 * (#(A * A) : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right (by norm_num) hnn8
      _ = 2 ^ 30 * (#(A + A) : ℝ) ^ 8 * (#(A * A) : ℝ) ^ 4 := by ring

/-- Katz–Shen sum-product theorem for any finite field `F` whose every proper subfield has
cardinality `≤ p`. Zero dyadic pigeonholing, zero log loss (exponent `51/50`). -/
theorem katz_shen_sum_product {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) (hsub : ∀ S : Subfield F, S ≠ ⊤ → Nat.card S ≤ p)
    (A : Finset F) (hA3 : 3 ≤ #A) (hA0 : (0 : F) ∉ A) :
    (#A : ℝ) ^ 2 ≤ 2 * (p : ℝ) * (#(A * A) : ℝ) ∨
    (#A : ℝ) ^ 11 * (Fintype.card F : ℝ) ≤ 2 ^ 30 * (#(A + A) : ℝ) ^ 8 * (#(A * A) : ℝ) ^ 4 ∨
    (#A : ℝ) ^ 51 ≤ 2 ^ 70 * (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAA_ge : (#A : ℝ) ≤ (#(A * A) : ℝ) := by
    obtain ⟨a₀, ha₀⟩ := hAne
    have hsubA : a₀ • A ⊆ A * A := fun z hz => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hz
      exact Finset.mul_mem_mul ha₀ hb
    have ha₀0 : a₀ ≠ 0 := fun h => hA0 (h ▸ ha₀)
    exact_mod_cast (by rw [← card_smul_field a₀ ha₀0 A]; exact Finset.card_le_card hsubA)
  have hAApos : (0 : ℝ) < (#(A * A) : ℝ) := lt_of_lt_of_le hApos hAA_ge
  have hApA_ge := card_add_self_ge A hAne
  -- Step 1: Popular multiplicative intersection via Cauchy-Schwarz
  let mult : F → ℕ := fun z => ((A ×ˢ A).filter fun p => p.1 * p.2 = z).card
  have hmult_sum : ∑ z ∈ A * A, mult z = #A ^ 2 := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) (A * A) (fun p => p.1 * p.2)
    have hfilt : (A ×ˢ A).filter (fun p => p.1 * p.2 ∈ A * A) = A ×ˢ A :=
      Finset.filter_true_of_mem fun ⟨a, b⟩ hp =>
        Finset.mul_mem_mul (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
    rw [hfilt, Finset.card_product] at hfib
    simpa only [sq] using hfib
  have hinter_sum : ∑ b ∈ A, ∑ a ∈ A, #((b • A) ∩ (a • A)) = ∑ z ∈ A * A, mult z ^ 2 := by
    have h1 : ∀ b ∈ A, ∀ a ∈ A,
        #((b • A) ∩ (a • A)) = ∑ z ∈ A * A, if z ∈ b • A ∧ z ∈ a • A then 1 else 0 := by
      intro b hb a _
      rw [Finset.card_eq_sum_ones]
      have hsubI : (b • A) ∩ (a • A) ⊆ A * A := fun z hz => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp (Finset.mem_inter.mp hz).1
        exact Finset.mul_mem_mul hb hx
      rw [← Finset.sum_filter]
      congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun hz => ⟨hsubI (Finset.mem_inter.mpr hz), hz⟩, fun ⟨_, hz⟩ => hz⟩
    rw [Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => h1 b hb a ha]
    have hswap : ∑ b ∈ A, ∑ a ∈ A, ∑ z ∈ A * A, (if z ∈ b • A ∧ z ∈ a • A then 1 else 0) =
        ∑ z ∈ A * A, ∑ b ∈ A, ∑ a ∈ A, (if z ∈ b • A ∧ z ∈ a • A then 1 else 0) := by
      trans ∑ b ∈ A, ∑ z ∈ A * A, ∑ a ∈ A, (if z ∈ b • A ∧ z ∈ a • A then 1 else 0)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hcnt : ∀ b ∈ A, (if z ∈ b • A then (1 : ℕ) else 0) = ((A.filter fun c => b * c = z).card) := by
      intro b hb
      have hb0 : b ≠ 0 := fun h => hA0 (h ▸ hb)
      by_cases hz : z ∈ b • A
      · rw [if_pos hz]
        obtain ⟨c, hc, rfl⟩ := Finset.mem_smul_finset.mp hz
        simp only [smul_eq_mul]
        have hfilt : A.filter (fun c' => b * c' = b * c) = {c} := by
          ext c'; simp only [Finset.mem_filter, Finset.mem_singleton, mul_eq_mul_left_iff, hb0, or_false]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩
        rw [hfilt, Finset.card_singleton]
      · rw [if_neg hz]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc heq; exact hz (Finset.mem_smul_finset.mpr ⟨c, hc, heq⟩)
    have hmult_eq : mult z = ∑ b ∈ A, if z ∈ b • A then 1 else 0 := by
      rw [Finset.sum_congr rfl fun b hb => hcnt b hb]
      simp only [mult, Finset.card_filter, Finset.sum_product]
    rw [hmult_eq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp_all
  have hcs_mult : (#A : ℝ) ^ 4 ≤ (#(A * A) : ℝ) * ∑ b ∈ A, ∑ a ∈ A, (#((b • A) ∩ (a • A)) : ℝ) := by
    have hcs : (∑ z ∈ A * A, (mult z : ℝ)) ^ 2 ≤ (#(A * A) : ℝ) * ∑ z ∈ A * A, (mult z : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h1 : ∑ z ∈ A * A, (mult z : ℝ) = (#A : ℝ) ^ 2 := by exact_mod_cast hmult_sum
    have h2 : ∑ z ∈ A * A, (mult z : ℝ) ^ 2 = ∑ b ∈ A, ∑ a ∈ A, (#((b • A) ∩ (a • A)) : ℝ) := by
      exact_mod_cast hinter_sum.symm
    rw [h1, h2] at hcs
    linarith [show ((#A : ℝ) ^ 2) ^ 2 = (#A : ℝ) ^ 4 by ring]
  obtain ⟨b₀, hb₀, hb₀max⟩ := Finset.exists_max_image A (fun b => ∑ a ∈ A, #((b • A) ∩ (a • A))) hAne
  have hb₀0 : b₀ ≠ 0 := fun h => hA0 (h ▸ hb₀)
  have hb₀_sum : (#A : ℝ) ^ 3 ≤ (#(A * A) : ℝ) * ∑ a ∈ A, (#((b₀ • A) ∩ (a • A)) : ℝ) := by
    have hle : ∑ b ∈ A, ∑ a ∈ A, (#((b • A) ∩ (a • A)) : ℝ) ≤
        (#A : ℝ) * ∑ a ∈ A, (#((b₀ • A) ∩ (a • A)) : ℝ) := by
      calc ∑ b ∈ A, ∑ a ∈ A, (#((b • A) ∩ (a • A)) : ℝ)
          ≤ ∑ _b ∈ A, ∑ a ∈ A, (#((b₀ • A) ∩ (a • A)) : ℝ) :=
            Finset.sum_le_sum fun b hb => by exact_mod_cast hb₀max b hb
        _ = (#A : ℝ) * ∑ a ∈ A, (#((b₀ • A) ∩ (a • A)) : ℝ) := by simp
    have hmul : (#A : ℝ) ^ 4 ≤ (#A : ℝ) * ((#(A * A) : ℝ) * ∑ a ∈ A, (#((b₀ • A) ∩ (a • A)) : ℝ)) := by
      calc (#A : ℝ) ^ 4
          ≤ (#(A * A) : ℝ) * ∑ b ∈ A, ∑ a ∈ A, (#((b • A) ∩ (a • A)) : ℝ) := hcs_mult
        _ ≤ (#(A * A) : ℝ) * ((#A : ℝ) * ∑ a ∈ A, (#((b₀ • A) ∩ (a • A)) : ℝ)) :=
            mul_le_mul_of_nonneg_left hle hAApos.le
        _ = (#A : ℝ) * ((#(A * A) : ℝ) * ∑ a ∈ A, (#((b₀ • A) ∩ (a • A)) : ℝ)) := by ring
    exact le_of_mul_le_mul_left (by linarith [show (#A : ℝ) * (#A : ℝ) ^ 3 = (#A : ℝ) ^ 4 by ring]) hApos
  -- Step 2: Threshold set A₁
  set N : ℝ := (#A : ℝ) ^ 2 / (2 * (#(A * A) : ℝ))
  have hNpos : 0 < N := by positivity
  let A₁ : Finset F := A.filter fun a => N ≤ (#((b₀ • A) ∩ (a • A)) : ℝ)
  have hA₁_sub : A₁ ⊆ A := Finset.filter_subset _ _
  have hA₁_inter : ∀ a ∈ A₁, N ≤ (#((b₀ • A) ∩ (a • A)) : ℝ) := fun a ha => (Finset.mem_filter.mp ha).2
  have hA₁_card : N ≤ (#A₁ : ℝ) := by
    have hsplit : ∑ a ∈ A, (#((b₀ • A) ∩ (a • A)) : ℝ) ≤ (#A₁ : ℝ) * (#A : ℝ) + (#A : ℝ) * N := by
      have h1 : ∑ a ∈ A, (#((b₀ • A) ∩ (a • A)) : ℝ) =
          ∑ a ∈ A₁, (#((b₀ • A) ∩ (a • A)) : ℝ) + ∑ a ∈ A \ A₁, (#((b₀ • A) ∩ (a • A)) : ℝ) := by
        rw [← Finset.sum_sdiff hA₁_sub, add_comm]
      rw [h1]
      have hleft : ∑ a ∈ A₁, (#((b₀ • A) ∩ (a • A)) : ℝ) ≤ (#A₁ : ℝ) * (#A : ℝ) := by
        calc ∑ a ∈ A₁, (#((b₀ • A) ∩ (a • A)) : ℝ)
            ≤ ∑ _a ∈ A₁, (#A : ℝ) := Finset.sum_le_sum fun a _ => by
              have hle : #((b₀ • A) ∩ (a • A)) ≤ #A :=
                (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_smul_field b₀ hb₀0 A)
              exact_mod_cast hle
          _ = (#A₁ : ℝ) * (#A : ℝ) := by simp
      have hright : ∑ a ∈ A \ A₁, (#((b₀ • A) ∩ (a • A)) : ℝ) ≤ (#A : ℝ) * N := by
        calc ∑ a ∈ A \ A₁, (#((b₀ • A) ∩ (a • A)) : ℝ)
            ≤ ∑ _a ∈ A \ A₁, N := Finset.sum_le_sum fun a ha => by
              have hnot : ¬ (N ≤ (#((b₀ • A) ∩ (a • A)) : ℝ)) := fun hge =>
                (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hge⟩)
              linarith
          _ = (#(A \ A₁) : ℝ) * N := by simp
          _ ≤ (#A : ℝ) * N :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) hNpos.le
      linarith
    have hlow : (#A : ℝ) ^ 3 / (#(A * A) : ℝ) ≤ (#A₁ : ℝ) * (#A : ℝ) + (#A : ℝ) * N :=
      (div_le_iff₀ hAApos).mpr (by linarith) |>.trans hsplit
    have hNid : (#A : ℝ) ^ 3 / (#(A * A) : ℝ) - (#A : ℝ) * N = (#A : ℝ) * N := by
      simp only [N]; field_simp; ring
    exact le_of_mul_le_mul_left (by linarith) hApos
  by_cases hA₁_two : 2 ≤ #A₁
  swap
  · right; right
    have hNle1 : N ≤ 1 := hA₁_card.trans (by exact_mod_cast (show #A₁ ≤ 1 by omega))
    have hAA_big : (#A : ℝ) ^ 2 ≤ 2 * (#(A * A) : ℝ) := by
      have := (div_le_iff₀ (show (0 : ℝ) < 2 * (#(A * A) : ℝ) by positivity)).mp hNle1
      linarith
    have h1 : (#A : ℝ) ^ 32 ≤ (#(A + A) : ℝ) ^ 32 := pow_le_pow_left₀ hApos.le hApA_ge 32
    have h2 : (#A : ℝ) ^ 36 ≤ (2 * (#(A * A) : ℝ)) ^ 18 := by
      calc (#A : ℝ) ^ 36 = ((#A : ℝ) ^ 2) ^ 18 := by ring
        _ ≤ (2 * (#(A * A) : ℝ)) ^ 18 := pow_le_pow_left₀ (by positivity) hAA_big 18
    have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (show 1 ≤ #A by omega)
    have h51 : (#A : ℝ) ^ 51 ≤ (#A : ℝ) ^ 68 := pow_le_pow_right₀ hA1 (by omega)
    calc (#A : ℝ) ^ 51 ≤ (#A : ℝ) ^ 32 * (#A : ℝ) ^ 36 := by linarith [show (#A : ℝ) ^ 32 * (#A : ℝ) ^ 36 = (#A : ℝ) ^ 68 by ring]
      _ ≤ (#(A + A) : ℝ) ^ 32 * (2 * (#(A * A) : ℝ)) ^ 18 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 ^ 18 * (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 := by ring
      _ ≤ 2 ^ 70 * (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 := by
          have hnn : (0 : ℝ) ≤ (#(A + A) : ℝ) ^ 32 * (#(A * A) : ℝ) ^ 18 := by positivity
          nlinarith [show (2 : ℝ) ^ 18 ≤ 2 ^ 70 by norm_num]
  have h4bound : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₁, ∀ b₁ ∈ A₁, ∀ b₂ ∈ A₁,
      (#(a₁ • A + (-a₂) • A + b₁ • A + (-b₂) • A) : ℝ) * (#A : ℝ) ^ 3 * N ^ 4 ≤
        2 ^ 16 * (#(A + A) : ℝ) ^ 8 := by
    intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂
    have hmem : ∀ a ∈ A₁,
        (#(b₀ • A + a • A) : ℝ) * N ≤ 4 * (#(A + A) : ℝ) ^ 2 ∧
        (#(b₀ • A - a • A) : ℝ) * N ≤ (#(A + A) : ℝ) ^ 2 := fun a ha => by
      have ha0 : a ≠ 0 := fun h => hA0 (h ▸ hA₁_sub ha)
      exact ⟨(mul_le_mul_of_nonneg_left (hA₁_inter a ha) (Nat.cast_nonneg _)).trans (katzShen_cor17_add A b₀ a hb₀0 ha0),
             (mul_le_mul_of_nonneg_left (hA₁_inter a ha) (Nat.cast_nonneg _)).trans (katzShen_cor17_sub A b₀ a hb₀0 ha0)⟩
    have h4 := card_add_four_le (b₀ • A) (a₁ • A) ((-a₂) • A) (b₁ • A) ((-b₂) • A) (hAne.image _)
    rw [card_smul_field b₀ hb₀0 A] at h4
    have hneg : ∀ c : F, b₀ • A + (-c) • A = b₀ • A - c • A := fun c => by rw [neg_smul_finset, sub_eq_add_neg]
    rw [hneg a₂, hneg b₂] at h4
    have hsum : (#(b₀ • A + a₁ • A) + #(b₀ • A - a₂ • A) + #(b₀ • A + b₁ • A) + #(b₀ • A - b₂ • A) : ℝ) * N ≤
        16 * (#(A + A) : ℝ) ^ 2 := by
      have c1 := (hmem a₁ ha₁).1; have c2 := (hmem a₂ ha₂).2
      have c3 := (hmem b₁ hb₁).1; have c4 := (hmem b₂ hb₂).2
      nlinarith
    calc (#(a₁ • A + (-a₂) • A + b₁ • A + (-b₂) • A) : ℝ) * (#A : ℝ) ^ 3 * N ^ 4
        ≤ (#(b₀ • A + a₁ • A) + #(b₀ • A - a₂ • A) + #(b₀ • A + b₁ • A) + #(b₀ • A - b₂ • A) : ℝ) ^ 4 * N ^ 4 :=
          mul_le_mul_of_nonneg_right h4 (pow_nonneg hNpos.le 4)
      _ = ((#(b₀ • A + a₁ • A) + #(b₀ • A - a₂ • A) + #(b₀ • A + b₁ • A) + #(b₀ • A - b₂ • A) : ℝ) * N) ^ 4 := by ring
      _ ≤ (16 * (#(A + A) : ℝ) ^ 2) ^ 4 :=
          pow_le_pow_left₀
            (mul_nonneg (add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hNpos.le) hsum 4
      _ = 2 ^ 16 * (#(A + A) : ℝ) ^ 8 := by ring
  let Q₁ : Finset F :=
    (Finset.univ : Finset F).filter fun x =>
      ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₁, ∃ b₁ ∈ A₁, ∃ b₂ ∈ A₁, b₁ ≠ b₂ ∧ (a₁ - a₂) / (b₁ - b₂) = x
  have hQ₁_iff : ∀ x, x ∈ Q₁ ↔
      ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₁, ∃ b₁ ∈ A₁, ∃ b₂ ∈ A₁, b₁ ≠ b₂ ∧ (a₁ - a₂) / (b₁ - b₂) = x := fun x => by simp [Q₁]
  by_cases hadd : ∃ x₁ ∈ Q₁, ∃ x₂ ∈ Q₁, x₁ + x₂ ∉ Q₁
  · right; right
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := hadd
    obtain ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hne1, rfl⟩ := (hQ₁_iff x₁).mp hx₁
    obtain ⟨c₁, hc₁, c₂, hc₂, d₁, hd₁, d₂, hd₂, hne2, rfl⟩ := (hQ₁_iff x₂).mp hx₂
    exact katzShen_case_add A A₁ hAne hA₁_sub N hNpos rfl hA₁_card hAA_ge h4bound
      ha₁ ha₂ hb₁ hb₂ hne1 hc₁ hc₂ hd₁ hd₂ hne2
      (fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hne heq => hx12 ((hQ₁_iff _).mpr ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hne, heq⟩))
  · by_cases hmul : ∃ x₁ ∈ Q₁, ∃ x₂ ∈ Q₁, x₁ * x₂ ∉ Q₁
    · right; right
      obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := hmul
      obtain ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hne1, rfl⟩ := (hQ₁_iff x₁).mp hx₁
      obtain ⟨c₁, hc₁, c₂, hc₂, d₁, hd₁, d₂, hd₂, hne2, rfl⟩ := (hQ₁_iff x₂).mp hx₂
      exact katzShen_case_mul A A₁ hAne hA0 hA₁_sub b₀ hb₀0 N hNpos rfl hA₁_card hA₁_inter hAApos
        ha₁ ha₂ hb₁ hb₂ hne1 hc₁ hc₂ hd₁ hd₂ hne2
        (fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hne heq => hx12 ((hQ₁_iff _).mpr ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hne, heq⟩))
    · push Not at hadd hmul
      have h0Q : (0 : F) ∈ Q₁ := by
        obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hA₁_two)
        exact (hQ₁_iff 0).mpr ⟨u, hu, u, hu, u, hu, v, hv, hne, by simp⟩
      have h1Q : (1 : F) ∈ Q₁ := by
        obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hA₁_two)
        exact (hQ₁_iff 1).mpr ⟨u, hu, v, hv, u, hu, v, hv, hne, div_self (sub_ne_zero.mpr hne)⟩
      have hnegQ : ∀ x ∈ Q₁, -x ∈ Q₁ := fun x hx => by
        obtain ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hne, rfl⟩ := (hQ₁_iff x).mp hx
        exact (hQ₁_iff _).mpr ⟨a₂, ha₂, a₁, ha₁, b₁, hb₁, b₂, hb₂, hne, by rw [← neg_sub, neg_div]⟩
      have hinvQ : ∀ x ∈ Q₁, x⁻¹ ∈ Q₁ := fun x hx => by
        by_cases hx0 : x = 0
        · subst hx0; simpa using h0Q
        · obtain ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hne, rfl⟩ := (hQ₁_iff x).mp hx
          have hna : a₁ ≠ a₂ := fun h => hx0 (by simp [h])
          exact (hQ₁_iff _).mpr ⟨b₁, hb₁, b₂, hb₂, a₁, ha₁, a₂, ha₂, hna, (inv_div _ _).symm⟩
      let G : Subfield F :=
        { carrier := (Q₁ : Set F)
          zero_mem' := h0Q, one_mem' := h1Q
          add_mem' := fun hx hy => hadd _ hx _ hy
          neg_mem' := fun hx => hnegQ _ hx
          mul_mem' := fun hx hy => hmul _ hx _ hy
          inv_mem' := fun x hx => hinvQ x hx }
      by_cases hGtop : G = ⊤
      · right
        have hQcard : #Q₁ = Fintype.card F := by
          have hall : Q₁ = Finset.univ := by
            ext x; simp only [Finset.mem_univ, iff_true]
            have hxG : x ∈ G := hGtop ▸ Subfield.mem_top x
            exact hxG
          rw [hall, Finset.card_univ]
        exact katzShen_case_top A A₁ Q₁ hAne hA₁_sub hA₁_two hQ₁_iff hQcard N hNpos rfl hA₁_card hAA_ge h4bound
      · left
        have hG_le : Nat.card G ≤ p := hsub G hGtop
        have hA₁_le_G : #A₁ ≤ Nat.card G := katzShen_lemma13 A₁ hA₁_two G
          (fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hne => (hQ₁_iff _).mpr ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hne, rfl⟩)
        have hNp : N ≤ (p : ℝ) := hA₁_card.trans (by exact_mod_cast hA₁_le_G.trans hG_le)
        have := (div_le_iff₀ (mul_pos zero_lt_two hAApos)).mp hNp
        linarith

/-! ### Part 3: Cauchy–Schwarz Point-Line Incidence Bound (10-line elementary proof!) -/

/-- For ANY finite field `F` of cardinality `q` and any point set `P` and line set `L`
(`(a, b) ∈ L` represents `y = a * x + b`), the incidence count
`I = ∑ p ∈ P, ∑ l ∈ L, if p.2 = l.1 * p.1 + l.2 then 1 else 0`
satisfies `(I - #P * #L / q)^2 ≤ q * #P * #L`. -/
theorem point_line_incidence_sq_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P L : Finset (F × F)) :
    let q : ℝ := Fintype.card F
    let I : ℝ := ∑ p ∈ P, ∑ l ∈ L, if p.2 = l.1 * p.1 + l.2 then (1 : ℝ) else 0
    (I - (#P : ℝ) * (#L : ℝ) / q) ^ 2 ≤ q * (#P : ℝ) * (#L : ℝ) := by
  intro q I
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let d : F × F → ℕ := fun l => (P.filter fun p => p.2 = l.1 * p.1 + l.2).card
  have hI_eq : I = ∑ l ∈ L, (d l : ℝ) := by
    simp only [I, d, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
  have hd_sum : ∑ l : F × F, d l = Fintype.card F * #P := by
    simp only [d, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ p ∈ P, ∑ l : F × F, (if p.2 = l.1 * p.1 + l.2 then 1 else 0) = Fintype.card F := by
      intro p _
      rw [Fintype.sum_prod_type]
      have h1 : ∀ a : F, ∑ b : F, (if p.2 = a * p.1 + b then 1 else 0) = 1 := by
        intro a
        have heq : ∀ b : F, (p.2 = a * p.1 + b) ↔ b = p.2 - a * p.1 := fun b => by
          constructor <;> intro h <;> linear_combination -h
        simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp [h1]
    rw [Finset.sum_congr rfl hinner]
    simp [mul_comm]
  have hd_sq : ∑ l : F × F, d l ^ 2 ≤ Fintype.card F * #P + #P ^ 2 := by
    have hexp : ∑ l : F × F, d l ^ 2 =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ l : F × F,
          if p₁.2 = l.1 * p₁.1 + l.2 ∧ p₂.2 = l.1 * p₂.1 + l.2 then 1 else 0 := by
      have h1 : ∀ l : F × F, d l ^ 2 =
          ∑ p₁ ∈ P, ∑ p₂ ∈ P, if p₁.2 = l.1 * p₁.1 + l.2 ∧ p₂.2 = l.1 * p₂.1 + l.2 then 1 else 0 := by
        intro l
        simp only [d, sq, Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
        split_ifs <;> simp_all
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]
    rw [hexp]
    have hpair : ∀ p₁ ∈ P, ∀ p₂ ∈ P,
        (∑ l : F × F, if p₁.2 = l.1 * p₁.1 + l.2 ∧ p₂.2 = l.1 * p₂.1 + l.2 then 1 else 0) ≤
        (if p₁ = p₂ then Fintype.card F else 1) := by
      intro p₁ _ p₂ _
      by_cases heq : p₁ = p₂
      · subst heq
        simp only [and_self, if_true]
        rw [Fintype.sum_prod_type]
        have h1 : ∀ a : F, ∑ b : F, (if p₁.2 = a * p₁.1 + b then 1 else 0) = 1 := by
          intro a
          have : ∀ b : F, (p₁.2 = a * p₁.1 + b) ↔ b = p₁.2 - a * p₁.1 := fun b => by
            constructor <;> intro h <;> linear_combination -h
          simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        simp [h1]
      · rw [if_neg heq]
        by_cases hx : p₁.1 = p₂.1
        · have hy : p₁.2 ≠ p₂.2 := fun hy => heq (Prod.ext hx hy)
          have h0 : ∑ l : F × F, (if p₁.2 = l.1 * p₁.1 + l.2 ∧ p₂.2 = l.1 * p₂.1 + l.2 then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun l _ => ?_
            rw [if_neg]; rintro ⟨h1, h2⟩; rw [hx] at h1; exact hy (h1.trans h2.symm)
          omega
        · let a₀ : F := (p₁.2 - p₂.2) / (p₁.1 - p₂.1)
          let b₀ : F := p₁.2 - a₀ * p₁.1
          have huniq : ∀ l : F × F,
              (p₁.2 = l.1 * p₁.1 + l.2 ∧ p₂.2 = l.1 * p₂.1 + l.2) → l = (a₀, b₀) := by
            intro ⟨a, b⟩ ⟨h1, h2⟩
            have hsub : p₁.2 - p₂.2 = a * (p₁.1 - p₂.1) := by linear_combination h1 - h2
            have ha : a = a₀ := by
              simp only [a₀]; rw [hsub, mul_div_cancel_right₀ a (sub_ne_zero.mpr hx)]
            subst ha
            exact Prod.ext rfl (by simp only [b₀]; linear_combination -h1)
          calc ∑ l : F × F, (if p₁.2 = l.1 * p₁.1 + l.2 ∧ p₂.2 = l.1 * p₂.1 + l.2 then 1 else 0)
              ≤ ∑ l : F × F, (if l = (a₀, b₀) then 1 else 0) := by
                refine Finset.sum_le_sum fun l _ => ?_
                split_ifs with h1 h2
                · exact le_rfl
                · exfalso; exact h2 (huniq l h1)
                · omega
                · exact le_rfl
            _ = 1 := by rw [Finset.sum_ite_eq']; simp
    calc ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ l : F × F,
            (if p₁.2 = l.1 * p₁.1 + l.2 ∧ p₂.2 = l.1 * p₂.1 + l.2 then 1 else 0)
        ≤ ∑ p₁ ∈ P, ∑ p₂ ∈ P, (if p₁ = p₂ then Fintype.card F else 1) :=
          Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => hpair p₁ hp₁ p₂ hp₂
      _ ≤ ∑ p₁ ∈ P, ∑ p₂ ∈ P, ((if p₁ = p₂ then Fintype.card F else 0) + 1) := by
          refine Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum fun p₂ _ => ?_
          split_ifs <;> omega
      _ = Fintype.card F * #P + #P ^ 2 := by
          simp only [Finset.sum_add_distrib]
          have hdiag : ∑ p₁ ∈ P, ∑ p₂ ∈ P, (if p₁ = p₂ then Fintype.card F else 0) = Fintype.card F * #P := by
            have h1 : ∀ p₁ ∈ P, ∑ p₂ ∈ P, (if p₁ = p₂ then Fintype.card F else 0) = Fintype.card F := by
              intro p₁ hp₁
              have : ∀ p₂ ∈ P, (if p₁ = p₂ then Fintype.card F else 0) = if p₂ = p₁ then Fintype.card F else 0 :=
                fun _ _ => by simp [eq_comm]
              rw [Finset.sum_congr rfl this, Finset.sum_ite_eq', if_pos hp₁]
            rw [Finset.sum_congr rfl h1]; simp [mul_comm]
          rw [hdiag]; simp [sq]
  have hvar_univ : ∑ l : F × F, ((d l : ℝ) - (#P : ℝ) / q) ^ 2 ≤ q * (#P : ℝ) := by
    have hexp : ∑ l : F × F, ((d l : ℝ) - (#P : ℝ) / q) ^ 2 =
        (∑ l : F × F, (d l : ℝ) ^ 2) - 2 * ((#P : ℝ) / q) * (∑ l : F × F, (d l : ℝ)) +
          q ^ 2 * ((#P : ℝ) / q) ^ 2 := by
      have h1 : ∀ l : F × F, ((d l : ℝ) - (#P : ℝ) / q) ^ 2 =
          (d l : ℝ) ^ 2 - 2 * ((#P : ℝ) / q) * (d l : ℝ) + ((#P : ℝ) / q) ^ 2 := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [q, sq]
    rw [hexp]
    have hsumR : ∑ l : F × F, (d l : ℝ) = q * (#P : ℝ) := by dsimp only [q]; exact_mod_cast hd_sum
    have hsqR : ∑ l : F × F, (d l : ℝ) ^ 2 ≤ q * (#P : ℝ) + (#P : ℝ) ^ 2 := by dsimp only [q]; exact_mod_cast hd_sq
    rw [hsumR]
    have hcancel : -2 * ((#P : ℝ) / q) * (q * (#P : ℝ)) + q ^ 2 * ((#P : ℝ) / q) ^ 2 = -(#P : ℝ) ^ 2 := by
      field_simp [hq_pos.ne']; ring
    linarith
  have hdiff : I - (#P : ℝ) * (#L : ℝ) / q = ∑ l ∈ L, ((d l : ℝ) - (#P : ℝ) / q) := by
    rw [hI_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hdiff]
  calc (∑ l ∈ L, ((d l : ℝ) - (#P : ℝ) / q)) ^ 2
      ≤ (#L : ℝ) * ∑ l ∈ L, ((d l : ℝ) - (#P : ℝ) / q) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (#L : ℝ) * ∑ l : F × F, ((d l : ℝ) - (#P : ℝ) / q) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ ≤ (#L : ℝ) * (q * (#P : ℝ)) := mul_le_mul_of_nonneg_left hvar_univ (Nat.cast_nonneg _)
    _ = q * (#P : ℝ) * (#L : ℝ) := by ring

end LeafDKatzShen


end Mod_LeafD_KatzShen

section Mod_LeafD_ArtinSchreierPT

/-!
# Leaf D: Explicit Polynomial-Time Artin–Schreier Field `F_{p^p}` & Additive Character

Provides:
1. Base-`p` digit representation of `ASField p := AdjoinRoot (X^p - X - 1 : (ZMod p)[X])`
   in `ℕ < p^p`, with explicit bijection `asEquivFin : ASField p ≃ Fin (p^p)` and `Fintype`.
2. Concrete `ℕ` operations `asAdd`, `asMul`, `asEnc2` (computing `x^4 + θ*x^2 + x` where
   `θ = AdjoinRoot.root (X^p - X - 1)` is represented by `p : ℕ`) and exact ring homomorphisms.
3. Concrete additive character `asChar : ASField p → ℂ` satisfying the hypotheses of
   `LeafDExp.three_hadamard_sq_eq_univ`.
4. Explicit Bertrand-based prime selector `chooseASPrime L` returning a prime `p` with
   `5 ≤ p`, `p < L`, `2^(L/3) < p^p ≤ 2^L` for all `L ≥ 60`.
5. `CohenPT.Runs` polynomial-time proofs for `chooseASPrime`, `asAdd`, `asMul`, `asEnc2`.
-/

open scoped BigOperators
open Polynomial Finset

namespace LeafDAS

/- ## Section 1: Base-`p` Digit Representation -/

def asDigit (p a i : ℕ) : ℕ := (a / p ^ i) % p

lemma asDigit_lt {p : ℕ} (hp : 0 < p) (a i : ℕ) : asDigit p a i < p :=
  Nat.mod_lt _ hp

lemma sum_digits_lt_pow {p : ℕ} (hp : 0 < p) :
    ∀ (k : ℕ) (d : ℕ → ℕ), (∀ i < k, d i < p) →
      ∑ i ∈ range k, d i * p ^ i < p ^ k
  | 0, _, _ => by simp
  | k + 1, d, hd => by
    rw [Finset.sum_range_succ, pow_succ]
    have hprev : ∑ i ∈ range k, d i * p ^ i < p ^ k :=
      sum_digits_lt_pow hp k d (fun i hi => hd i (Nat.lt_succ_of_lt hi))
    have hlast : d k ≤ p - 1 := Nat.le_sub_one_of_lt (hd k (Nat.lt_succ_self k))
    have hmul : d k * p ^ k ≤ (p - 1) * p ^ k := Nat.mul_le_mul_right _ hlast
    have hsub : (p - 1) * p ^ k + p ^ k = p ^ k * p := by
      cases p with
      | zero => omega
      | succ m => simp [Nat.succ_mul, Nat.mul_comm, Nat.add_comm]
    omega

lemma sum_asDigit_eq {p : ℕ} (hp : 0 < p) :
    ∀ (k a : ℕ), a < p ^ k →
      ∑ i ∈ range k, asDigit p a i * p ^ i = a
  | 0, a, ha => by
    simp only [pow_zero] at ha
    have : a = 0 := by omega
    subst this; simp
  | k + 1, a, ha => by
    rw [Finset.sum_range_succ']
    simp only [asDigit, pow_zero, Nat.div_one, mul_one, pow_succ']
    have hquot : a / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul hp]
      simpa [pow_succ] using ha
    have hih := sum_asDigit_eq hp k (a / p) hquot
    have hshift : ∑ i ∈ range k, (a / (p * p ^ i) % p) * (p * p ^ i) =
        p * ∑ i ∈ range k, asDigit p (a / p) i * p ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [asDigit, Nat.div_div_eq_div_mul]
      ring
    rw [hshift, hih, add_comm]
    exact Nat.mod_add_div a p

lemma asDigit_sum_digits {p : ℕ} (hp : 0 < p) :
    ∀ (k : ℕ) (d : ℕ → ℕ), (∀ i < k, d i < p) →
      ∀ j < k, asDigit p (∑ i ∈ range k, d i * p ^ i) j = d j
  | 0, _, _, _, hj => by omega
  | k + 1, d, hd, j, hj => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ']
    have hmul : ∑ i ∈ range k, d (i + 1) * (p * p ^ i) =
        p * ∑ i ∈ range k, d (i + 1) * p ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul]
    set S := ∑ i ∈ range k, d (i + 1) * p ^ i
    have hd0 : d 0 < p := hd 0 (Nat.zero_lt_succ k)
    cases j with
    | zero =>
      simp only [asDigit, pow_zero, Nat.div_one]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd0]
    | succ j' =>
      simp only [asDigit, pow_succ']
      rw [← Nat.div_div_eq_div_mul]
      have hdiv : (p * S + d 0) / p = S := by
        rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hd0, add_zero]
      rw [hdiv]
      exact asDigit_sum_digits hp k (fun i => d (i + 1))
        (fun i hi => hd (i + 1) (Nat.succ_lt_succ hi)) j' (Nat.lt_of_succ_lt_succ hj)

/- ## Section 2: `ASField p` and Bijection with `Fin (p ^ p)` -/

abbrev ASField (p : ℕ) [Fact p.Prime] :=
  AdjoinRoot (X ^ p - X - 1 : (ZMod p)[X])

noncomputable def asTheta (p : ℕ) [Fact p.Prime] : ASField p :=
  AdjoinRoot.root (X ^ p - X - 1 : (ZMod p)[X])

noncomputable def asPowerBasis (p : ℕ) [Fact p.Prime] :
    PowerBasis (ZMod p) (ASField p) :=
  AdjoinRoot.powerBasis (LeafDExp.artinSchreier_monic p).ne_zero

lemma asPowerBasis_dim (p : ℕ) [Fact p.Prime] :
    (asPowerBasis p).dim = p := by
  rw [asPowerBasis, AdjoinRoot.powerBasis_dim, LeafDExp.artinSchreier_natDegree]

lemma asPowerBasis_gen (p : ℕ) [Fact p.Prime] :
    (asPowerBasis p).gen = asTheta p :=
  AdjoinRoot.powerBasis_gen (LeafDExp.artinSchreier_monic p).ne_zero

lemma asTheta_pow_p (p : ℕ) [Fact p.Prime] :
    (asTheta p) ^ p = asTheta p + 1 := by
  have h0 : aeval (asTheta p) (X ^ p - X - 1 : (ZMod p)[X]) = 0 := by
    rw [aeval_def, asTheta, ← AdjoinRoot.eval₂_root]
    rfl
  have h1 : (asTheta p) ^ p - asTheta p - 1 = 0 := by
    simpa [map_sub, map_pow, map_one, aeval_X] using h0
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact h1)

noncomputable def asOfNat (p : ℕ) [Fact p.Prime] (a : ℕ) : ASField p :=
  ∑ i ∈ range p, algebraMap (ZMod p) (ASField p) (asDigit p a i : ZMod p) * (asTheta p) ^ i

noncomputable def asToNat (p : ℕ) [Fact p.Prime] (x : ASField p) : ℕ :=
  ∑ i ∈ range p,
    (if h : i < (asPowerBasis p).dim then
      ((asPowerBasis p).basis.repr x ⟨i, h⟩).val
    else 0) * p ^ i

lemma asToNat_lt (p : ℕ) [Fact p.Prime] (x : ASField p) :
    asToNat p x < p ^ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  apply sum_digits_lt_pow hp p
  intro i _
  split_ifs
  · exact ZMod.val_lt _
  · exact hp

lemma asOfNat_asToNat (p : ℕ) [Fact p.Prime] (x : ASField p) :
    asOfNat p (asToNat p x) = x := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hdim : (asPowerBasis p).dim = p := asPowerBasis_dim p
  unfold asOfNat
  have hdig : ∀ i < p, asDigit p (asToNat p x) i =
      if h : i < (asPowerBasis p).dim then
        ((asPowerBasis p).basis.repr x ⟨i, h⟩).val
      else 0 := by
    intro i hi
    apply asDigit_sum_digits hp p _ (fun j _ => by split_ifs; exact ZMod.val_lt _; exact hp) i hi
  calc ∑ i ∈ range p, algebraMap (ZMod p) (ASField p) (asDigit p (asToNat p x) i : ZMod p) * (asTheta p) ^ i
      = ∑ i ∈ range p,
          (if h : i < (asPowerBasis p).dim then
            ((asPowerBasis p).basis.repr x ⟨i, h⟩) • (asPowerBasis p).basis ⟨i, h⟩
          else 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < p := Finset.mem_range.mp hi
        have hid : i < (asPowerBasis p).dim := by rw [hdim]; exact hi'
        rw [hdig i hi', dif_pos hid, dif_pos hid, ZMod.natCast_zmod_val,
            Algebra.smul_def, PowerBasis.coe_basis, asPowerBasis_gen]
    _ = ∑ i : Fin (asPowerBasis p).dim,
          ((asPowerBasis p).basis.repr x i) • (asPowerBasis p).basis i := by
        have hrange : range p = range (asPowerBasis p).dim := congrArg range hdim.symm
        rw [hrange, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [i.isLt, ↓reduceDIte]
    _ = x := (asPowerBasis p).basis.sum_repr x

lemma asToNat_asOfNat (p : ℕ) [Fact p.Prime] {a : ℕ} (ha : a < p ^ p) :
    asToNat p (asOfNat p a) = a := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hdim : (asPowerBasis p).dim = p := asPowerBasis_dim p
  have hrepr : ∀ j : Fin (asPowerBasis p).dim,
      (asPowerBasis p).basis.repr (asOfNat p a) j = (asDigit p a j.val : ZMod p) := by
    intro j
    have hsum : asOfNat p a =
        ∑ i : Fin (asPowerBasis p).dim,
          (asDigit p a i.val : ZMod p) • (asPowerBasis p).basis i := by
      unfold asOfNat
      have hrange : range p = range (asPowerBasis p).dim := congrArg range hdim.symm
      rw [hrange, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, PowerBasis.coe_basis, asPowerBasis_gen]
    rw [hsum, map_sum]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  unfold asToNat
  have hterm : ∀ i ∈ range p,
      (if h : i < (asPowerBasis p).dim then
        ((asPowerBasis p).basis.repr (asOfNat p a) ⟨i, h⟩).val
      else 0) * p ^ i = asDigit p a i * p ^ i := by
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    have hid : i < (asPowerBasis p).dim := by rw [hdim]; exact hi'
    rw [dif_pos hid, hrepr ⟨i, hid⟩, ZMod.val_natCast,
        Nat.mod_eq_of_lt (asDigit_lt hp a i)]
  rw [Finset.sum_congr rfl hterm]
  exact sum_asDigit_eq hp p a ha

noncomputable def asEquivFin (p : ℕ) [Fact p.Prime] : ASField p ≃ Fin (p ^ p) where
  toFun x := ⟨asToNat p x, asToNat_lt p x⟩
  invFun a := asOfNat p a.val
  left_inv x := asOfNat_asToNat p x
  right_inv a := Fin.ext (asToNat_asOfNat p a.isLt)

noncomputable instance instFintypeASField (p : ℕ) [Fact p.Prime] : Fintype (ASField p) :=
  Fintype.ofEquiv (Fin (p ^ p)) (asEquivFin p).symm

lemma card_asField (p : ℕ) [Fact p.Prime] : Fintype.card (ASField p) = p ^ p := by
  rw [Fintype.card_congr (asEquivFin p), Fintype.card_fin]

lemma asOfNat_zero (p : ℕ) [Fact p.Prime] : asOfNat p 0 = 0 := by
  simp [asOfNat, asDigit]

lemma asOfNat_one (p : ℕ) [Fact p.Prime] : asOfNat p 1 = 1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  unfold asOfNat
  rw [Finset.sum_eq_single 0]
  · simp [asDigit, Nat.mod_eq_of_lt hp]
  · intro i _ hi0
    have hpow : 1 < p ^ i := by
      have : 1 ≤ i := Nat.pos_of_ne_zero hi0
      calc 1 < p := hp
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ i := Nat.pow_le_pow_right (by omega) this
    simp [asDigit, Nat.div_eq_of_lt hpow]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

lemma asOfNat_theta (p : ℕ) [Fact p.Prime] : asOfNat p p = asTheta p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  unfold asOfNat
  rw [Finset.sum_eq_single 1]
  · simp [asDigit, Nat.div_self (by omega : 0 < p), Nat.mod_eq_of_lt hp]
  · intro i _ hi1
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [asDigit]
    · have h2 : 2 ≤ i := by omega
      have hpow : p < p ^ i := by
        calc p = p ^ 1 := (pow_one p).symm
          _ < p ^ i := Nat.pow_lt_pow_right hp (by omega)
      simp [asDigit, Nat.div_eq_of_lt hpow]
  · intro h; exfalso; exact h (Finset.mem_range.mpr hp)

/- ## Section 3: Explicit `ℕ` Field Arithmetic (`asAdd`, `asMul`, `asEnc2`) -/

def asAdd (p a b : ℕ) : ℕ :=
  ∑ i ∈ range p, ((asDigit p a i + asDigit p b i) % p) * p ^ i

lemma asAdd_lt {p : ℕ} (hp : 0 < p) (a b : ℕ) : asAdd p a b < p ^ p :=
  sum_digits_lt_pow hp p _ (fun _ _ => Nat.mod_lt _ hp)

lemma asOfNat_asAdd (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    asOfNat p (asAdd p a b) = asOfNat p a + asOfNat p b := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold asOfNat
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < p := Finset.mem_range.mp hi
  have hd : asDigit p (asAdd p a b) i = (asDigit p a i + asDigit p b i) % p :=
    asDigit_sum_digits hp p _ (fun _ _ => Nat.mod_lt _ hp) i hi'
  rw [hd, ZMod.natCast_mod, Nat.cast_add, map_add, add_mul]

def asMulTerm (p a b j u : ℕ) : ℕ :=
  (if u ≤ j then asDigit p a u * asDigit p b (j - u) else 0) +
  (if j < u then asDigit p a u * asDigit p b (j + p - u) else 0) +
  (if 1 ≤ j ∧ j ≤ u then asDigit p a u * asDigit p b (j + p - 1 - u) else 0)

def asMulCoeff (p a b j : ℕ) : ℕ :=
  (∑ u ∈ range p, asMulTerm p a b j u) % p

def asMul (p a b : ℕ) : ℕ :=
  ∑ j ∈ range p, asMulCoeff p a b j * p ^ j

lemma asMul_lt {p : ℕ} (hp : 0 < p) (a b : ℕ) : asMul p a b < p ^ p :=
  sum_digits_lt_pow hp p _ (fun _ _ => Nat.mod_lt _ hp)

lemma asOfNat_asMul (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    asOfNat p (asMul p a b) = asOfNat p a * asOfNat p b := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set θ := asTheta p
  set φ := algebraMap (ZMod p) (ASField p)
  have hθp : θ ^ p = θ + 1 := asTheta_pow_p p
  -- Step 1: rewrite LHS via digit extraction
  have hlhs : asOfNat p (asMul p a b) =
      ∑ j ∈ range p, ∑ u ∈ range p, φ ((asMulTerm p a b j u : ℕ) : ZMod p) * θ ^ j := by
    unfold asOfNat
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < p := Finset.mem_range.mp hj
    have hd : asDigit p (asMul p a b) j = asMulCoeff p a b j :=
      asDigit_sum_digits hp p _ (fun _ _ => Nat.mod_lt _ hp) j hj'
    rw [hd, asMulCoeff, ZMod.natCast_mod, Nat.cast_sum, map_sum, Finset.sum_mul]
  -- Step 2: swap sums and collapse the inner `j` sum for each `u < p`
  rw [hlhs, Finset.sum_comm]
  unfold asOfNat
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u < p := Finset.mem_range.mp hu
  rw [Finset.mul_sum]
  -- Split `asMulTerm` into 3 sums over `j ∈ range p`
  have hsplit : ∑ j ∈ range p, φ ((asMulTerm p a b j u : ℕ) : ZMod p) * θ ^ j =
      (∑ j ∈ range p, if u ≤ j then φ ((asDigit p a u * asDigit p b (j - u) : ℕ) : ZMod p) * θ ^ j else 0) +
      (∑ j ∈ range p, if j < u then φ ((asDigit p a u * asDigit p b (j + p - u) : ℕ) : ZMod p) * θ ^ j else 0) +
      (∑ j ∈ range p, if 1 ≤ j ∧ j ≤ u then φ ((asDigit p a u * asDigit p b (j + p - 1 - u) : ℕ) : ZMod p) * θ ^ j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold asMulTerm
    simp only [Nat.cast_add, map_add, add_mul]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
    · split_ifs <;> simp
  rw [hsplit]
  -- Reindex each of the 3 sums into a sum over `v ∈ range p`!
  -- Term 1: `j = u + v` for `v < p - u`
  have ht1 : (∑ j ∈ range p, if u ≤ j then φ ((asDigit p a u * asDigit p b (j - u) : ℕ) : ZMod p) * θ ^ j else 0) =
      ∑ v ∈ range p, if u + v < p then φ (asDigit p a u : ZMod p) * θ ^ u * (φ (asDigit p b v : ZMod p) * θ ^ v) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => j - u) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      omega
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      refine ⟨u + v, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hjv : j = u + (j - u) := by omega
      rw [Nat.cast_mul, map_mul]
      calc φ (asDigit p a u : ZMod p) * φ (asDigit p b (j - u) : ZMod p) * θ ^ j
          = φ (asDigit p a u : ZMod p) * φ (asDigit p b (j - u) : ZMod p) * θ ^ (u + (j - u)) := by
            rw [← hjv]
        _ = φ (asDigit p a u : ZMod p) * θ ^ u * (φ (asDigit p b (j - u) : ZMod p) * θ ^ (j - u)) := by
            rw [pow_add]; ring
  -- Term 2: `j = u + v - p` for `p ≤ u + v`
  have ht2 : (∑ j ∈ range p, if j < u then φ ((asDigit p a u * asDigit p b (j + p - u) : ℕ) : ZMod p) * θ ^ j else 0) =
      ∑ v ∈ range p, if p ≤ u + v then φ (asDigit p a u : ZMod p) * φ (asDigit p b v : ZMod p) * θ ^ (u + v - p) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => j + p - u) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      omega
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      refine ⟨u + v - p, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hidx : u + (j + p - u) - p = j := by omega
      rw [hidx, Nat.cast_mul, map_mul]
  -- Term 3: `j = u + v - p + 1` for `p ≤ u + v`
  have ht3 : (∑ j ∈ range p, if 1 ≤ j ∧ j ≤ u then φ ((asDigit p a u * asDigit p b (j + p - 1 - u) : ℕ) : ZMod p) * θ ^ j else 0) =
      ∑ v ∈ range p, if p ≤ u + v then φ (asDigit p a u : ZMod p) * φ (asDigit p b v : ZMod p) * θ ^ (u + v - p + 1) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => j + p - 1 - u) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      omega
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      refine ⟨u + v - p + 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hidx : u + (j + p - 1 - u) - p + 1 = j := by omega
      rw [hidx, Nat.cast_mul, map_mul]
  rw [ht1, ht2, ht3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u + v < p
  · have hnot : ¬ (p ≤ u + v) := by omega
    simp only [huv, hnot, ↓reduceIte, add_zero]
    rfl
  · have hge : p ≤ u + v := by omega
    simp only [huv, hge, ↓reduceIte, zero_add]
    have hpow : θ ^ (u + v) = θ ^ (u + v - p) + θ ^ (u + v - p + 1) := by
      have hdecomp : u + v = (u + v - p) + p := by omega
      calc θ ^ (u + v) = θ ^ ((u + v - p) + p) := congrArg (θ ^ ·) hdecomp
        _ = θ ^ (u + v - p) * θ ^ p := pow_add _ _ _
        _ = θ ^ (u + v - p) * (θ + 1) := by rw [hθp]
        _ = θ ^ (u + v - p) + θ ^ (u + v - p + 1) := by rw [pow_succ]; ring
    calc φ (asDigit p a u : ZMod p) * φ (asDigit p b v : ZMod p) * θ ^ (u + v - p) +
          φ (asDigit p a u : ZMod p) * φ (asDigit p b v : ZMod p) * θ ^ (u + v - p + 1)
        = φ (asDigit p a u : ZMod p) * φ (asDigit p b v : ZMod p) * (θ ^ (u + v - p) + θ ^ (u + v - p + 1)) := by ring
      _ = φ (asDigit p a u : ZMod p) * φ (asDigit p b v : ZMod p) * θ ^ (u + v) := by rw [← hpow]
      _ = φ (asDigit p a u : ZMod p) * θ ^ u * (φ (asDigit p b v : ZMod p) * θ ^ v) := by rw [pow_add]; ring

def asSq (p a : ℕ) : ℕ := asMul p a a

def asEnc2 (p a : ℕ) : ℕ :=
  asAdd p (asAdd p (asSq p (asSq p a)) (asMul p p (asSq p a))) a

lemma asEnc2_lt {p : ℕ} (hp : 0 < p) (a : ℕ) : asEnc2 p a < p ^ p :=
  asAdd_lt hp _ _

lemma asOfNat_asEnc2 (p : ℕ) [Fact p.Prime] (a : ℕ) :
    asOfNat p (asEnc2 p a) =
      (asOfNat p a) ^ 4 + asTheta p * (asOfNat p a) ^ 2 + asOfNat p a := by
  unfold asEnc2 asSq
  simp only [asOfNat_asAdd, asOfNat_asMul, asOfNat_theta]
  ring

/- ## Section 4: Concrete Additive Character `asChar : ASField p → ℂ` -/

noncomputable def asCoord0 (p : ℕ) [Fact p.Prime] : ASField p →+ ZMod p where
  toFun x := (asPowerBasis p).basis.repr x ⟨0, by rw [asPowerBasis_dim]; exact (Fact.out : p.Prime).pos⟩
  map_zero' := by simp
  map_add' x y := by simp

lemma asCoord0_one (p : ℕ) [Fact p.Prime] : asCoord0 p 1 = 1 := by
  unfold asCoord0
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have h1 : (1 : ASField p) = (asPowerBasis p).basis ⟨0, by rw [asPowerBasis_dim]; exact (Fact.out : p.Prime).pos⟩ := by
    simp [PowerBasis.coe_basis]
  conv_lhs => rw [h1]
  rw [Module.Basis.repr_self, Finsupp.single_eq_same]

noncomputable def asChar (p : ℕ) [Fact p.Prime] (x : ASField p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((asCoord0 p x).val : ℕ) : ℂ) / (p : ℂ))

lemma asChar_add (p : ℕ) [Fact p.Prime] (x y : ASField p) :
    asChar p (x + y) = asChar p x * asChar p y := by
  unfold asChar
  rw [← Complex.exp_add, map_add]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hmod : ((asCoord0 p x + asCoord0 p y).val : ℕ) =
      ((asCoord0 p x).val + (asCoord0 p y).val) % p := ZMod.val_add _ _
  have hdiv : ((asCoord0 p x).val + (asCoord0 p y).val : ℕ) =
      ((asCoord0 p x).val + (asCoord0 p y).val) % p +
      p * (((asCoord0 p x).val + (asCoord0 p y).val) / p) := (Nat.mod_add_div _ _).symm
  set q := ((asCoord0 p x).val + (asCoord0 p y).val) / p
  have hexp :
      2 * Real.pi * Complex.I * (((asCoord0 p x).val : ℕ) : ℂ) / (p : ℂ) +
      2 * Real.pi * Complex.I * (((asCoord0 p y).val : ℕ) : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * (((asCoord0 p x + asCoord0 p y).val : ℕ) : ℂ) / (p : ℂ) +
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hcast : (((asCoord0 p x).val : ℕ) : ℂ) + (((asCoord0 p y).val : ℕ) : ℂ) =
        (((asCoord0 p x + asCoord0 p y).val : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) := by
      rw [hmod]
      exact_mod_cast hdiv
    field_simp [hp0]
    exact hcast
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma asChar_norm (p : ℕ) [Fact p.Prime] (x : ASField p) :
    ‖asChar p x‖ = 1 := by
  unfold asChar
  have heq : 2 * Real.pi * Complex.I * (((asCoord0 p x).val : ℕ) : ℂ) / (p : ℂ) =
      (((2 * Real.pi * ((asCoord0 p x).val : ℝ) / (p : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

lemma asChar_one_ne_one (p : ℕ) [Fact p.Prime] : asChar p 1 ≠ 1 := by
  unfold asChar
  rw [asCoord0_one]
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hval : ((1 : ZMod p).val : ℕ) = 1 := ZMod.val_one p
  rw [hval]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (1 : ℂ) / (p : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc (2 * Real.pi * Complex.I) * ((1 : ℂ) / (p : ℂ))
        = 2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (p : ℂ) := by push_cast; ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
  have h2 : (1 : ℂ) = (n : ℂ) * (p : ℂ) := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hp0] at h1
    rw [h1]; ring
  have h3 : (1 : ℤ) = n * (p : ℤ) := by exact_mod_cast h2
  have hdvd : (p : ℤ) ∣ 1 := ⟨n, by linarith⟩
  have hle : p ≤ 1 := by
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdvd
    omega
  omega

lemma asChar_orth (p : ℕ) [Fact p.Prime] (a : ASField p) (ha : a ≠ 0) :
    ∑ x : ASField p, asChar p (a * x) = 0 := by
  have hbij : ∑ x : ASField p, asChar p (a * x) = ∑ y : ASField p, asChar p y :=
    Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun _ => rfl)
  rw [hbij]
  have hshift : ∑ y : ASField p, asChar p (y + 1) = ∑ y : ASField p, asChar p y :=
    Fintype.sum_equiv (Equiv.addRight (1 : ASField p)) _ _ (fun _ => rfl)
  have hmul : asChar p 1 * ∑ y : ASField p, asChar p y = ∑ y : ASField p, asChar p y := by
    rw [Finset.mul_sum]
    calc ∑ y : ASField p, asChar p 1 * asChar p y
        = ∑ y : ASField p, asChar p (y + 1) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [asChar_add, mul_comm]
      _ = ∑ y : ASField p, asChar p y := hshift
  have hsub : (asChar p 1 - 1) * ∑ y : ASField p, asChar p y = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (asChar_one_ne_one p))

/- ## Section 5: Explicit Bertrand Prime Selector `chooseASPrime` -/

def firstDiv (k : ℕ) : ℕ :=
  if h : ∃ d < k, 2 ≤ d ∧ k % d = 0 then Nat.find h else k

lemma firstDiv_le (k : ℕ) : firstDiv k ≤ k := by
  unfold firstDiv
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

lemma firstDiv_iff (k i : ℕ) (hik : i < k) (hi : i ≤ firstDiv k) :
    (2 ≤ i ∧ k % i = 0) ↔ firstDiv k = i := by
  unfold firstDiv at hi ⊢
  split_ifs at hi ⊢ with h
  · constructor
    · intro hcond
      have hle : Nat.find h ≤ i := Nat.find_min' h ⟨hik, hcond⟩
      omega
    · intro heq
      rw [← heq]
      exact (Nat.find_spec h).2
  · constructor
    · intro hcond
      exfalso; exact h ⟨i, hik, hcond⟩
    · intro heq; omega

def isPrimeNat (k : ℕ) : Bool :=
  decide (2 ≤ k) && decide (firstDiv k = k)

lemma isPrimeNat_eq_true_iff (k : ℕ) : isPrimeNat k = true ↔ k.Prime := by
  unfold isPrimeNat
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hk2, hfd⟩
    rw [Nat.prime_def_lt]
    refine ⟨hk2, fun m hm hdvd => ?_⟩
    by_cases hm2 : 2 ≤ m
    · exfalso
      have hmod : k % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hspec : firstDiv k = m :=
        (firstDiv_iff k m hm (by rw [hfd]; omega)).mp ⟨hm2, hmod⟩
      rw [hfd] at hspec
      omega
    · rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exfalso; exact absurd (zero_dvd_iff.mp hdvd) (by omega)
      · omega
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    unfold firstDiv
    split_ifs with h
    · exfalso
      obtain ⟨d, hdk, hd2, hmod⟩ := h
      have hdvd : d ∣ k := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
    · rfl

def isGoodASPrime (L p : ℕ) : Bool :=
  isPrimeNat p && decide (5 ≤ p) && decide (2 ^ (L / 3) < p ^ p) && decide (p ^ p ≤ 2 ^ L)

lemma exists_goodASPrime {L : ℕ} (hL : 60 ≤ L) :
    ∃ p < L, isGoodASPrime L p = true := by
  -- Let `m` be the largest natural with `(2 * m) ^ (2 * m) ≤ 2 ^ L`
  have h5 : (2 * 5) ^ (2 * 5) ≤ 2 ^ L := by
    calc (2 * 5) ^ (2 * 5) = 10 ^ 10 := by norm_num
      _ ≤ 2 ^ 60 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
  have hex_big : ∃ m, ¬ ((2 * m) ^ (2 * m) ≤ 2 ^ L) := by
    refine ⟨L + 1, ?_⟩
    push Not
    calc 2 ^ L < 2 ^ (2 * (L + 1)) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ ≤ (2 * (L + 1)) ^ (2 * (L + 1)) := Nat.pow_le_pow_left (by omega) _
  let m0 := Nat.find hex_big
  have hm0_gt : 2 ^ L < (2 * m0) ^ (2 * m0) := Nat.lt_of_not_ge (Nat.find_spec hex_big)
  have hm0_ge6 : 6 ≤ m0 := by
    by_contra hlt
    have hle5 : m0 ≤ 5 := by omega
    have : (2 * m0) ^ (2 * m0) ≤ (2 * 5) ^ (2 * 5) :=
      calc (2 * m0) ^ (2 * m0) ≤ (2 * 5) ^ (2 * m0) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (2 * 5) ^ (2 * 5) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set m := m0 - 1
  have hm_ge5 : 5 ≤ m := by omega
  have hm_le : (2 * m) ^ (2 * m) ≤ 2 ^ L := by
    have := Nat.find_min hex_big (show m < m0 by omega)
    exact not_not.mp this
  have hm1_gt : 2 ^ L < (2 * (m + 1)) ^ (2 * (m + 1)) := by
    have : m + 1 = m0 := by omega
    rwa [this]
  obtain ⟨p, hp_prime, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hp5 : 5 ≤ p := by omega
  have hpp_le : p ^ p ≤ 2 ^ L :=
    calc p ^ p ≤ (2 * m) ^ p := Nat.pow_le_pow_left hp2m p
      _ ≤ (2 * m) ^ (2 * m) := Nat.pow_le_pow_right (by omega) hp2m
      _ ≤ 2 ^ L := hm_le
  have h2p_gt : 2 ^ L < (2 * p) ^ (2 * p) := by
    have hle : 2 * (m + 1) ≤ 2 * p := by omega
    exact lt_of_lt_of_le hm1_gt
      (calc (2 * (m + 1)) ^ (2 * (m + 1)) ≤ (2 * p) ^ (2 * (m + 1)) := Nat.pow_le_pow_left hle _
        _ ≤ (2 * p) ^ (2 * p) := Nat.pow_le_pow_right (by omega) hle)
  have h2p_le_cube : (2 * p) ^ (2 * p) ≤ (p ^ p) ^ 3 := by
    calc (2 * p) ^ (2 * p) = ((2 * p) ^ 2) ^ p := by rw [← pow_mul]
      _ = (4 * p ^ 2) ^ p := by ring
      _ ≤ (p * p ^ 2) ^ p := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) p
      _ = (p ^ 3) ^ p := by ring
      _ = (p ^ p) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hpp_gt : 2 ^ (L / 3) < p ^ p := by
    by_contra hle
    have h1 : p ^ p ≤ 2 ^ (L / 3) := by omega
    have h2 : (p ^ p) ^ 3 ≤ (2 ^ (L / 3)) ^ 3 := Nat.pow_le_pow_left h1 3
    have h3 : (2 ^ (L / 3)) ^ 3 ≤ 2 ^ L := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hp_lt_L : p < L := by
    have h2p : 2 ^ p < p ^ p := Nat.pow_lt_pow_left (by omega : 2 < p) (by omega : p ≠ 0)
    have h2L : 2 ^ p < 2 ^ L := lt_of_lt_of_le h2p hpp_le
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2L
  refine ⟨p, hp_lt_L, ?_⟩
  unfold isGoodASPrime
  simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimeNat_eq_true_iff]
  exact ⟨⟨⟨hp_prime, hp5⟩, hpp_gt⟩, hpp_le⟩

def chooseASPrime (L : ℕ) : ℕ :=
  if h : ∃ p < L, isGoodASPrime L p = true then Nat.find h else L

lemma chooseASPrime_le (L : ℕ) : chooseASPrime L ≤ L := by
  unfold chooseASPrime
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

lemma chooseASPrime_iff (L i : ℕ) (hiL : i < L) (hi : i ≤ chooseASPrime L) :
    isGoodASPrime L i = true ↔ chooseASPrime L = i := by
  unfold chooseASPrime at hi ⊢
  split_ifs at hi ⊢ with h
  · constructor
    · intro hcond
      have hle : Nat.find h ≤ i := Nat.find_min' h ⟨hiL, hcond⟩
      omega
    · intro heq
      rw [← heq]
      exact (Nat.find_spec h).2
  · constructor
    · intro hcond; exfalso; exact h ⟨i, hiL, hcond⟩
    · intro heq; omega

lemma chooseASPrime_spec {L : ℕ} (hL : 60 ≤ L) :
    let p := chooseASPrime L
    p.Prime ∧ 5 ≤ p ∧ p < L ∧ 2 ^ (L / 3) < p ^ p ∧ p ^ p ≤ 2 ^ L := by
  have hex := exists_goodASPrime hL
  have hspec : chooseASPrime L < L ∧ isGoodASPrime L (chooseASPrime L) = true := by
    unfold chooseASPrime
    rw [dif_pos hex]
    exact Nat.find_spec hex
  unfold isGoodASPrime at hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimeNat_eq_true_iff] at hspec
  exact ⟨hspec.2.1.1.1, hspec.2.1.1.2, hspec.1, hspec.2.1.2, hspec.2.2⟩

/- ## Section 6: `CohenPT.Runs` Polynomial-Time Proofs -/

section PolyTime

open ComplexityTheory BitstringEncoding CohenPT

variable [CohenPTToolkit] {X A : Type} [BitstringEncoding A] {e : X → A}

lemma runs_firstDiv {k : X → ℕ} (hk : Runs e k) (hkle : ∀ x, k x ≤ len (e x)) :
    Runs e (fun x => firstDiv (k x)) := by
  apply Runs.find hk hkle (fun x => firstDiv_le (k x))
    (g := fun x i => 2 ≤ i ∧ k x % i = 0)
  · have hkw := hk.weaken k
    have hi := ix (e := e) (N := k)
    have hge2 : Runs (index e k) (fun t => decide (1 < t.2.val)) := (Runs.const 1).lt hi
    have hmod0 : Runs (index e k) (fun t => decide (k t.1 % t.2.val = 0)) := (hkw.mod hi).eq (Runs.const 0)
    exact (Runs.bin and hge2 hmod0).eqv (fun t => by
      by_cases h1 : 2 ≤ t.2.val <;> by_cases h2 : k t.1 % t.2.val = 0 <;>
        simp [h1, h2, show (1 < t.2.val ↔ 2 ≤ t.2.val) by omega])
  · intro x i hi1 hi2
    exact firstDiv_iff (k x) i hi1 hi2

lemma runs_isPrimeNat {k : X → ℕ} (hk : Runs e k) (hkle : ∀ x, k x ≤ len (e x)) :
    Runs e (fun x => isPrimeNat (k x)) := by
  have hfd := runs_firstDiv hk hkle
  have h2 : Runs e (fun x => decide (1 < k x)) := (Runs.const 1).lt hk
  have heq : Runs e (fun x => decide (firstDiv (k x) = k x)) := hfd.eq hk
  exact (Runs.bin and h2 heq).eqv (fun x => by
    unfold isPrimeNat
    simp [show (1 < k x ↔ 2 ≤ k x) by omega])

lemma runs_chooseASPrime {L : X → ℕ} (hL : Runs e L)
    (hLle : ∀ x, L x ≤ len (e x)) (hpos : ∀ x, 0 < len (e x)) :
    Runs e (fun x => chooseASPrime (L x)) := by
  apply Runs.find hL hLle (fun x => chooseASPrime_le (L x))
    (g := fun x i => isGoodASPrime (L x) i = true)
  · have hLw := hL.weaken L
    have hi := ix (e := e) (N := L)
    have hilen : ∀ t : Domain L, t.2.val ≤ len (index e L t) :=
      fun t => le_trans (le_of_lt t.2.isLt) (le_trans (hLle t.1) (indlen e L t))
    have hLlen : ∀ t : Domain L, L t.1 ≤ len (index e L t) :=
      fun t => le_trans (hLle t.1) (indlen e L t)
    have hpos' : ∀ t : Domain L, 0 < len (index e L t) :=
      fun t => lt_of_lt_of_le (hpos t.1) (indlen e L t)
    have hprime := runs_isPrimeNat hi hilen
    have hge5 : Runs (index e L) (fun t => decide (4 < t.2.val)) := (Runs.const 4).lt hi
    have hipp : Runs (index e L) (fun t => t.2.val ^ t.2.val) :=
      hi.pow hi hilen (fun t => le_trans (hilen t) (le_of_lt (Nat.lt_two_pow_self)))
    have h2L : Runs (index e L) (fun t => 2 ^ L t.1) := Runs.two hLw hLlen hpos'
    have h2L3 : Runs (index e L) (fun t => 2 ^ (L t.1 / 3)) :=
      Runs.two (hLw.div (Runs.const 3))
        (fun t => le_trans (Nat.div_le_self _ _) (hLlen t)) hpos'
    have hgt : Runs (index e L) (fun t => decide (2 ^ (L t.1 / 3) < t.2.val ^ t.2.val)) :=
      h2L3.lt hipp
    have hle : Runs (index e L) (fun t => decide (t.2.val ^ t.2.val < 2 ^ L t.1 + 1)) :=
      hipp.lt (h2L.add (Runs.const 1))
    have hc1 := Runs.bin and hprime hge5
    have hc2 := Runs.bin and hc1 hgt
    exact (Runs.bin and hc2 hle).eqv (fun t => by
      unfold isGoodASPrime
      by_cases h1 : isPrimeNat t.2.val = true <;>
        by_cases h2 : 5 ≤ t.2.val <;>
        by_cases h3 : 2 ^ (L t.1 / 3) < t.2.val ^ t.2.val <;>
        by_cases h4 : t.2.val ^ t.2.val ≤ 2 ^ L t.1 <;>
        simp [h1, h2, h3, h4] <;> omega)
  · intro x i hi1 hi2
    exact chooseASPrime_iff (L x) i hi1 hi2

lemma runs_asDigit {p a i : X → ℕ}
    (hp : Runs e p) (ha : Runs e a) (hi : Runs e i)
    (hile : ∀ x, i x ≤ len (e x)) (hple : ∀ x, p x ≤ 2 ^ len (e x)) :
    Runs e (fun x => asDigit (p x) (a x) (i x)) :=
  (ha.div (hp.pow hi hile hple)).mod hp

lemma runs_asAdd {p a b : X → ℕ}
    (hp : Runs e p) (ha : Runs e a) (hb : Runs e b)
    (hple : ∀ x, p x ≤ len (e x)) (hpp : ∀ x, p x ^ p x ≤ 2 ^ len (e x)) :
    Runs e (fun x => asAdd (p x) (a x) (b x)) := by
  apply Runs.sum hp hple
  · have hpw := hp.weaken p
    have haw := ha.weaken p
    have hbw := hb.weaken p
    have hi := ix (e := e) (N := p)
    have hilen : ∀ t : Domain p, t.2.val ≤ len (index e p t) :=
      fun t => le_trans (le_of_lt t.2.isLt) (le_trans (hple t.1) (indlen e p t))
    have hplen : ∀ t : Domain p, p t.1 ≤ 2 ^ len (index e p t) :=
      fun t => le_trans (le_trans (hple t.1) (indlen e p t)) (le_of_lt Nat.lt_two_pow_self)
    have hda := runs_asDigit hpw haw hi hilen hplen
    have hdb := runs_asDigit hpw hbw hi hilen hplen
    exact ((hda.add hdb).mod hpw).mul (hpw.pow hi hilen hplen)
  · intro x i hi
    have h1 : (asDigit (p x) (a x) i + asDigit (p x) (b x) i) % p x < p x :=
      Nat.mod_lt _ (by omega)
    calc ((asDigit (p x) (a x) i + asDigit (p x) (b x) i) % p x) * p x ^ i
        ≤ p x * p x ^ i := Nat.mul_le_mul_right _ (le_of_lt h1)
      _ = p x ^ (i + 1) := by rw [pow_succ']
      _ ≤ p x ^ p x := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 2 ^ len (e x) := hpp x

omit [CohenPTToolkit] in
lemma three_mul_sq_le_two_pow (n : ℕ) : 3 * (n * n) ≤ 2 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, pow_add]; ring
    rw [hpow]
    rcases k with _ | _ | k'
    · norm_num
    · norm_num
    · nlinarith

lemma runs_asMulCoeff {p a b j : X → ℕ}
    (hp : Runs e p) (ha : Runs e a) (hb : Runs e b) (hj : Runs e j)
    (hple : ∀ x, p x ≤ len (e x)) (hjle : ∀ x, j x ≤ p x)
    (h3p2 : ∀ x, 3 * (p x * p x) ≤ 2 ^ len (e x)) :
    Runs e (fun x => asMulCoeff (p x) (a x) (b x) (j x)) := by
  have hsum : Runs e (fun x => ∑ u ∈ range (p x), asMulTerm (p x) (a x) (b x) (j x) u) := by
    apply Runs.sum hp hple
    · have hpw := hp.weaken p
      have haw := ha.weaken p
      have hbw := hb.weaken p
      have hjw := hj.weaken p
      have hu := ix (e := e) (N := p)
      have hplen : ∀ t : Domain p, p t.1 ≤ 2 ^ len (index e p t) :=
        fun t => le_trans (le_trans (hple t.1) (indlen e p t)) (le_of_lt Nat.lt_two_pow_self)
      have hulen : ∀ t : Domain p, t.2.val ≤ len (index e p t) :=
        fun t => le_trans (le_of_lt t.2.isLt) (le_trans (hple t.1) (indlen e p t))
      have hda := runs_asDigit hpw haw hu hulen hplen
      have hdb1 := runs_asDigit hpw hbw (hjw.sub hu)
        (fun t => le_trans (Nat.sub_le _ _) (le_trans (hjle t.1) (le_trans (hple t.1) (indlen e p t)))) hplen
      have hdb2 := runs_asDigit hpw hbw ((hjw.add hpw).sub hu)
        (fun t => by
          have := hjle t.1; have := hple t.1
          have hpair : len (index e p t) = 2 * len (e t.1) + 1 + len t.2.val := len_pair _ _
          omega) hplen
      have hdb3 := runs_asDigit hpw hbw (((hjw.add hpw).sub (Runs.const 1)).sub hu)
        (fun t => by
          have := hjle t.1; have := hple t.1
          have hpair : len (index e p t) = 2 * len (e t.1) + 1 + len t.2.val := len_pair _ _
          omega) hplen
      have hc1 : Runs (index e p) (fun t => decide (t.2.val < j t.1 + 1)) := hu.lt (hjw.add (Runs.const 1))
      have hc2 : Runs (index e p) (fun t => decide (j t.1 < t.2.val)) := hjw.lt hu
      have hc3 : Runs (index e p) (fun t => decide (0 < j t.1) && decide (j t.1 < t.2.val + 1)) :=
        Runs.bin and ((Runs.const 0).lt hjw) (hjw.lt (hu.add (Runs.const 1)))
      have ht1 := hc1.branch (hda.mul hdb1) (Runs.const 0)
      have ht2 := hc2.branch (hda.mul hdb2) (Runs.const 0)
      have ht3 := hc3.branch (hda.mul hdb3) (Runs.const 0)
      exact ((ht1.add ht2).add ht3).eqv (fun t => by
        unfold asMulTerm
        congr 1; congr 1
        · by_cases h : t.2.val ≤ j t.1 <;> simp [h]
        · by_cases h : j t.1 < t.2.val <;> simp [h]
        · by_cases h1 : 1 ≤ j t.1 <;> by_cases h2 : j t.1 ≤ t.2.val <;>
            simp [h1, h2] <;> omega)
    · intro x u hu
      have hpx : 0 < p x := by omega
      have h1 : asDigit (p x) (a x) u * asDigit (p x) (b x) (j x - u) ≤ p x * p x :=
        Nat.mul_le_mul (le_of_lt (asDigit_lt hpx _ _)) (le_of_lt (asDigit_lt hpx _ _))
      have h2 : asDigit (p x) (a x) u * asDigit (p x) (b x) (j x + p x - u) ≤ p x * p x :=
        Nat.mul_le_mul (le_of_lt (asDigit_lt hpx _ _)) (le_of_lt (asDigit_lt hpx _ _))
      have h3 : asDigit (p x) (a x) u * asDigit (p x) (b x) (j x + p x - 1 - u) ≤ p x * p x :=
        Nat.mul_le_mul (le_of_lt (asDigit_lt hpx _ _)) (le_of_lt (asDigit_lt hpx _ _))
      have hterm : asMulTerm (p x) (a x) (b x) (j x) u ≤ 3 * (p x * p x) := by
        unfold asMulTerm
        split_ifs <;> omega
      exact le_trans hterm (h3p2 x)
  exact hsum.mod hp

lemma runs_asMul {p a b : X → ℕ}
    (hp : Runs e p) (ha : Runs e a) (hb : Runs e b)
    (hple : ∀ x, p x ≤ len (e x)) (hpp : ∀ x, p x ^ p x ≤ 2 ^ len (e x)) :
    Runs e (fun x => asMul (p x) (a x) (b x)) := by
  apply Runs.sum hp hple
  · have hpw := hp.weaken p
    have haw := ha.weaken p
    have hbw := hb.weaken p
    have hj := ix (e := e) (N := p)
    have hplen' : ∀ t : Domain p, p t.1 ≤ len (index e p t) :=
      fun t => le_trans (hple t.1) (indlen e p t)
    have hplen2 : ∀ t : Domain p, p t.1 ≤ 2 ^ len (index e p t) :=
      fun t => le_trans (hplen' t) (le_of_lt Nat.lt_two_pow_self)
    have hjlen : ∀ t : Domain p, t.2.val ≤ len (index e p t) :=
      fun t => le_trans (le_of_lt t.2.isLt) (hplen' t)
    have h3p2 : ∀ t : Domain p, 3 * (p t.1 * p t.1) ≤ 2 ^ len (index e p t) := by
      intro t
      have hpair : len (index e p t) = 2 * len (e t.1) + 1 + len t.2.val := len_pair _ _
      have hle : 2 * p t.1 + 1 ≤ len (index e p t) := by have := hple t.1; omega
      exact le_trans (three_mul_sq_le_two_pow (p t.1)) (Nat.pow_le_pow_right (by decide) hle)
    have hc := runs_asMulCoeff hpw haw hbw hj hplen' (fun t => le_of_lt t.2.isLt) h3p2
    exact hc.mul (hpw.pow hj hjlen hplen2)
  · intro x j hj
    have h1 : asMulCoeff (p x) (a x) (b x) j < p x := Nat.mod_lt _ (by omega)
    calc asMulCoeff (p x) (a x) (b x) j * p x ^ j
        ≤ p x * p x ^ j := Nat.mul_le_mul_right _ (le_of_lt h1)
      _ = p x ^ (j + 1) := by rw [pow_succ']
      _ ≤ p x ^ p x := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 2 ^ len (e x) := hpp x

lemma runs_asSq {p a : X → ℕ}
    (hp : Runs e p) (ha : Runs e a)
    (hple : ∀ x, p x ≤ len (e x)) (hpp : ∀ x, p x ^ p x ≤ 2 ^ len (e x)) :
    Runs e (fun x => asSq (p x) (a x)) :=
  runs_asMul hp ha ha hple hpp

lemma runs_asEnc2 {p a : X → ℕ}
    (hp : Runs e p) (ha : Runs e a)
    (hple : ∀ x, p x ≤ len (e x)) (hpp : ∀ x, p x ^ p x ≤ 2 ^ len (e x)) :
    Runs e (fun x => asEnc2 (p x) (a x)) := by
  have hsq := runs_asSq hp ha hple hpp
  have h4 := runs_asSq hp hsq hple hpp
  have hθ2 := runs_asMul hp hp hsq hple hpp
  exact runs_asAdd hp (runs_asAdd hp h4 hθ2 hple hpp) ha hple hpp

end PolyTime

end LeafDAS


end Mod_LeafD_ArtinSchreierPT

section Mod_LeafD_ZucStep

/-!
# Leaf D: Zuckerman Condenser Core Lemmas (`heavy_peeling`, `disjoint_slice`, `c1_anti_conc`, `c2_anti_conc`)

Pure finite-combinatorial building blocks for the explicit somewhere condenser `zuc`:
1. `heavy_peeling`: Converts simultaneous heavy-set anti-concentration into a partition `G ⊆ S`
   with row assignment `ρ : α → Fin r` where each kept piece has min-entropy `≥ log₂(M / τ)`.
2. `disjoint_slice_bad_le`: Bounding simultaneous heavy hits across `m` disjoint coordinates by
   a single Cartesian product (`M ^ m * R`).
3. `c1_anti_conc`: Low-rate step `C₁(a, b) = (a, b, a+b, a*b)` over any finite field `F` whose
   proper subfields have size `≤ p`, combining `LeafDBSG.bipartite_three_paths`,
   Mathlib's Ruzsa triangle inequality, and `LeafDKatzShen.katz_shen_sum_product`.
4. `c2_anti_conc`: High-rate step `C₂(a, b, c) = ((b, a*b+c), (a, c))` directly from
   `LeafDKatzShen.point_line_incidence_sq_le`.
-/

open scoped BigOperators Pointwise
open Finset

namespace LeafDZuc

/- ## Section 1: Heavy-Set Peeling Lemma (Pure `ℕ`, Zero Reals) -/

def heavySet {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (M : ℕ) : Finset β :=
  (S.image f).filter fun z => S.card < M * (S.filter fun x => f x = z).card

lemma card_heavySet_lt {α β : Type*} [DecidableEq β] (S : Finset α)
    (f : α → β) {M : ℕ} (hM : 1 ≤ M) : (heavySet S f M).card < M := by
  classical
  set H := heavySet S f M
  by_cases hH : H.Nonempty
  · have hsum_lt : H.card * S.card < M * ∑ z ∈ H, (S.filter fun x => f x = z).card := by
      rw [Finset.mul_sum]
      calc H.card * S.card = ∑ _z ∈ H, S.card := by simp
        _ < ∑ z ∈ H, M * (S.filter fun x => f x = z).card := by
          apply Finset.sum_lt_sum_of_nonempty hH
          intro z hz
          exact (Finset.mem_filter.mp hz).2
    have hsum_le : ∑ z ∈ H, (S.filter fun x => f x = z).card ≤ S.card := by
      have hsub : H.biUnion (fun z => S.filter fun x => f x = z) ⊆ S := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨_, _, hx'⟩
        exact (Finset.mem_filter.mp hx').1
      have hdisj : (H : Set β).PairwiseDisjoint (fun z => S.filter fun x => f x = z) := by
        intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        exact hne (h1.symm.trans h2)
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hmul : M * ∑ z ∈ H, (S.filter fun x => f x = z).card ≤ M * S.card :=
      Nat.mul_le_mul_left M hsum_le
    have hstrict : H.card * S.card < M * S.card := lt_of_lt_of_le hsum_lt hmul
    exact Nat.lt_of_mul_lt_mul_right hstrict
  · rw [Finset.not_nonempty_iff_eq_empty.mp hH, Finset.card_empty]
    omega

lemma fiber_le_of_not_mem_heavySet {α β : Type*} [DecidableEq β] (S : Finset α)
    (f : α → β) (M : ℕ) {z : β} (hz : z ∉ heavySet S f M) :
    M * (S.filter fun x => f x = z).card ≤ S.card := by
  by_cases him : z ∈ S.image f
  · by_contra hgt
    exact hz (Finset.mem_filter.mpr ⟨him, by omega⟩)
  · have hemp : (S.filter fun x => f x = z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hfx
      exact him (Finset.mem_image.mpr ⟨x, hx, hfx⟩)
    rw [hemp, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

/-- Heavy-set peeling (Zuckerman Lemma 8.5, pure `ℕ`):
If at most `E_max` elements of `S` land in the `M`-heavy set of EVERY coordinate `j : Fin r`,
then there exist `G ⊆ S` and `ρ : α → Fin r` such that:
- `τ * (S \ G).card ≤ τ * E_max + r * S.card`, and
- For every `j : Fin r` and `z : β`,
  `M * (G.filter fun x => ρ x = j ∧ f j x = z).card ≤ τ * (G.filter fun x => ρ x = j).card`. -/
theorem heavy_peeling {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : ℕ} (hr : 0 < r) (S : Finset α) (f : Fin r → α → β) (M τ E_max : ℕ)
    (hbad : (S.filter fun x => ∀ j : Fin r, f j x ∈ heavySet S (f j) M).card ≤ E_max) :
    ∃ (G : Finset α) (ρ : α → Fin r),
      G ⊆ S ∧
      τ * (S \ G).card ≤ τ * E_max + r * S.card ∧
      ∀ (j : Fin r) (z : β),
        M * (G.filter fun x => ρ x = j ∧ f j x = z).card ≤
          τ * (G.filter fun x => ρ x = j).card := by
  classical
  let H : Fin r → Finset β := fun j => heavySet S (f j) M
  let E : Finset α := S.filter fun x => ∀ j : Fin r, f j x ∈ H j
  let j0 : Fin r := ⟨0, hr⟩
  let ρ : α → Fin r := fun x =>
    if h : ∃ j : Fin r, f j x ∉ H j then
      ⟨Nat.find (show ∃ k, ∃ hk : k < r, f ⟨k, hk⟩ x ∉ H ⟨k, hk⟩ from
        let ⟨j, hj⟩ := h; ⟨j.val, j.isLt, hj⟩),
       (Nat.find_spec (show ∃ k, ∃ hk : k < r, f ⟨k, hk⟩ x ∉ H ⟨k, hk⟩ from
        let ⟨j, hj⟩ := h; ⟨j.val, j.isLt, hj⟩)).1⟩
    else j0
  have hρ_not_heavy : ∀ x ∈ S \ E, f (ρ x) x ∉ H (ρ x) := by
    intro x hx
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hxE : x ∉ E := (Finset.mem_sdiff.mp hx).2
    have hex : ∃ j : Fin r, f j x ∉ H j := by
      by_contra hall
      push Not at hall
      exact hxE (Finset.mem_filter.mpr ⟨hxS, hall⟩)
    simp only [ρ, dif_pos hex]
    exact (Nat.find_spec (show ∃ k, ∃ hk : k < r, f ⟨k, hk⟩ x ∉ H ⟨k, hk⟩ from
      let ⟨j, hj⟩ := hex; ⟨j.val, j.isLt, hj⟩)).2
  let B : Fin r → Finset α := fun j => (S \ E).filter fun x => ρ x = j
  let goodJ : Finset (Fin r) := Finset.univ.filter fun j => S.card ≤ τ * (B j).card
  let G : Finset α := (S \ E).filter fun x => ρ x ∈ goodJ
  refine ⟨G, ρ, ?_, ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  · -- Bound `τ * (S \ G).card`
    let smallJ : Finset (Fin r) := Finset.univ.filter fun j => τ * (B j).card < S.card
    have hsub : S \ G ⊆ E ∪ smallJ.biUnion B := by
      intro x hx
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hxG : x ∉ G := (Finset.mem_sdiff.mp hx).2
      by_cases hxE : x ∈ E
      · exact Finset.mem_union_left _ hxE
      · apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        refine ⟨ρ x, ?_, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, hxE⟩, rfl⟩⟩
        simp only [smallJ, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        exact hxG (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, hxE⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)
    have hcard_le : (S \ G).card ≤ E.card + ∑ j ∈ smallJ, (B j).card := by
      calc (S \ G).card ≤ (E ∪ smallJ.biUnion B).card := Finset.card_le_card hsub
        _ ≤ E.card + (smallJ.biUnion B).card := Finset.card_union_le _ _
        _ ≤ E.card + ∑ j ∈ smallJ, (B j).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
    calc τ * (S \ G).card
        ≤ τ * (E.card + ∑ j ∈ smallJ, (B j).card) := Nat.mul_le_mul_left τ hcard_le
      _ = τ * E.card + ∑ j ∈ smallJ, τ * (B j).card := by rw [mul_add, Finset.mul_sum]
      _ ≤ τ * E_max + ∑ _j ∈ smallJ, S.card := by
          apply Nat.add_le_add (Nat.mul_le_mul_left τ hbad)
          refine Finset.sum_le_sum fun j hj => ?_
          have hlt := (Finset.mem_filter.mp hj).2
          omega
      _ = τ * E_max + smallJ.card * S.card := by simp
      _ ≤ τ * E_max + r * S.card := by
          apply Nat.add_le_add_left
          apply Nat.mul_le_mul_right
          calc smallJ.card ≤ (Finset.univ : Finset (Fin r)).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = r := Fintype.card_fin r
  · -- Min-entropy bound on each kept piece `G_j`
    intro j z
    by_cases hj : j ∈ goodJ
    · have hGj_eq : (G.filter fun x => ρ x = j) = B j := by
        ext x
        simp only [G, B, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hx, _⟩, hρ⟩; exact ⟨hx, hρ⟩
        · rintro ⟨hx, hρ⟩; exact ⟨⟨hx, hρ ▸ hj⟩, hρ⟩
      rw [hGj_eq]
      by_cases hz : z ∈ H j
      · have hemp : (G.filter fun x => ρ x = j ∧ f j x = z) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx ⟨hρ, hfx⟩
          have hxSE : x ∈ S \ E := (Finset.mem_filter.mp hx).1
          have hnh := hρ_not_heavy x hxSE
          rw [hρ, hfx] at hnh
          exact hnh hz
        rw [hemp, Finset.card_empty, mul_zero]
        exact Nat.zero_le _
      · have hsub : (G.filter fun x => ρ x = j ∧ f j x = z) ⊆ (S.filter fun x => f j x = z) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxG, _, hfx⟩
          have hxS : x ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxG).1).1
          exact Finset.mem_filter.mpr ⟨hxS, hfx⟩
        have h1 : M * (G.filter fun x => ρ x = j ∧ f j x = z).card ≤
            M * (S.filter fun x => f j x = z).card :=
          Nat.mul_le_mul_left M (Finset.card_le_card hsub)
        have h2 : M * (S.filter fun x => f j x = z).card ≤ S.card :=
          fiber_le_of_not_mem_heavySet S (f j) M hz
        have h3 : S.card ≤ τ * (B j).card := (Finset.mem_filter.mp hj).2
        exact le_trans (le_trans h1 h2) h3
    · have hemp : (G.filter fun x => ρ x = j ∧ f j x = z) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx ⟨hρ, _⟩
        have hmem : ρ x ∈ goodJ := (Finset.mem_filter.mp hx).2
        rw [hρ] at hmem
        exact hj hmem
      rw [hemp, Finset.card_empty, mul_zero]
      exact Nat.zero_le _

/- ## Section 2: Disjoint Coordinate Slicing Bound -/

/-- If `x ↦ (fun i : Fin m => π i x, rem x)` is injective on `S`, `rem` maps `S` into a set
of size `≤ R`, and each `H i` has size `≤ M`, then at most `M ^ m * R` elements of `S` satisfy
`∀ i, π i x ∈ H i`. -/
theorem disjoint_slice_bad_le {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {m : ℕ} (S : Finset α) (π : Fin m → α → β) (rem : α → γ)
    (H : Fin m → Finset β) (R_set : Finset γ) {M : ℕ}
    (hH : ∀ i, (H i).card ≤ M)
    (hrem : ∀ x ∈ S, rem x ∈ R_set)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, (∀ i, π i x = π i y) → rem x = rem y → x = y) :
    (S.filter fun x => ∀ i : Fin m, π i x ∈ H i).card ≤ M ^ m * R_set.card := by
  let T := (Fintype.piFinset H) ×ˢ R_set
  have hcard : (S.filter fun x => ∀ i : Fin m, π i x ∈ H i).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun x => (fun i => π i x, rem x))
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      refine Finset.mem_product.mpr ⟨?_, hrem x hx'.1⟩
      exact Fintype.mem_piFinset.mpr hx'.2
    · intro x hx y hy heq
      have hxS := (Finset.mem_filter.mp hx).1
      have hyS := (Finset.mem_filter.mp hy).1
      have h1 : (fun i => π i x) = (fun i => π i y) := congrArg Prod.fst heq
      have h2 : rem x = rem y := congrArg Prod.snd heq
      exact hinj x hxS y hyS (fun i => congrFun h1 i) h2
  calc (S.filter fun x => ∀ i : Fin m, π i x ∈ H i).card
      ≤ T.card := hcard
    _ = (Fintype.piFinset H).card * R_set.card := Finset.card_product _ _
    _ = (∏ i : Fin m, (H i).card) * R_set.card := by rw [Fintype.card_piFinset]
    _ ≤ (∏ _i : Fin m, M) * R_set.card :=
        Nat.mul_le_mul_right _ (Finset.prod_le_prod' fun i _ => hH i)
    _ = M ^ m * R_set.card := by simp

/- ## Section 3: Low-Rate Step `C₁(a, b) = (a, b, a+b, a*b)` Anti-Concentration -/

private lemma card_add_le_of_three_paths {F : Type*} [Field F] [DecidableEq F]
    {A₀ B₀ A' B' H₂ : Finset F} {E₀ : Finset (F × F)} {δ : ℝ}
    (hE_add : ∀ e ∈ E₀, e.1 + e.2 ∈ H₂)
    (h3p : ∀ a ∈ A', ∀ b ∈ B',
      (δ ^ 5 / 4096) * (#A₀ : ℝ) * (#B₀ : ℝ) ≤
        (((A₀ ×ˢ B₀).filter fun p => (a, p.2) ∈ E₀ ∧ (p.1, p.2) ∈ E₀ ∧ (p.1, b) ∈ E₀).card : ℝ)) :
    (#(A' + B') : ℝ) * ((δ ^ 5 / 4096) * (#A₀ : ℝ) * (#B₀ : ℝ)) ≤ (#H₂ : ℝ) ^ 3 := by
  classical
  -- For each `s ∈ A' + B'`, choose one pair `(a_s, b_s) ∈ A' ×ˢ B'` with `a_s + b_s = s`
  have hrep : ∀ s ∈ A' + B', ∃ p : F × F, p.1 ∈ A' ∧ p.2 ∈ B' ∧ p.1 + p.2 = s := by
    intro s hs
    rcases Finset.mem_add.mp hs with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), ha, hb, rfl⟩
  let rep : F → F × F := fun s =>
    if h : s ∈ A' + B' then Classical.choose (hrep s h) else (0, 0)
  let paths : F → Finset (F × F) := fun s =>
    (A₀ ×ˢ B₀).filter fun p =>
      ((rep s).1, p.2) ∈ E₀ ∧ (p.1, p.2) ∈ E₀ ∧ (p.1, (rep s).2) ∈ E₀
  let total : Finset (F × (F × F)) := (A' + B').sigma paths |>.map
    ⟨fun x => (x.1, x.2), fun _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩
  have hcard_total : total.card ≤ (H₂ ×ˢ (H₂ ×ˢ H₂)).card := by
    apply Finset.card_le_card_of_injOn
      (fun x => ((rep x.1).1 + x.2.2, x.2.1 + x.2.2, x.2.1 + (rep x.1).2))
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨⟨s, p⟩, hsp, rfl⟩
      rcases Finset.mem_sigma.mp hsp with ⟨_, hp⟩
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2, h3⟩
      exact Finset.mem_product.mpr ⟨hE_add _ h1, Finset.mem_product.mpr ⟨hE_add _ h2, hE_add _ h3⟩⟩
    · intro x hx y hy heq
      rcases Finset.mem_map.mp hx with ⟨⟨s₁, p₁⟩, hsp₁, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨⟨s₂, p₂⟩, hsp₂, rfl⟩
      rcases Finset.mem_sigma.mp hsp₁ with ⟨hs₁, _⟩
      rcases Finset.mem_sigma.mp hsp₂ with ⟨hs₂, _⟩
      have hspec₁ := Classical.choose_spec (hrep s₁ hs₁)
      have hspec₂ := Classical.choose_spec (hrep s₂ hs₂)
      have hrep₁ : (rep s₁).1 + (rep s₁).2 = s₁ := by simp only [rep, dif_pos hs₁]; exact hspec₁.2.2
      have hrep₂ : (rep s₂).1 + (rep s₂).2 = s₂ := by simp only [rep, dif_pos hs₂]; exact hspec₂.2.2
      have hu : (rep s₁).1 + p₁.2 = (rep s₂).1 + p₂.2 := congrArg Prod.fst heq
      have hv : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg (fun t => t.2.1) heq
      have hw : p₁.1 + (rep s₁).2 = p₂.1 + (rep s₂).2 := congrArg (fun t => t.2.2) heq
      have hs : s₁ = s₂ := by
        calc s₁ = (rep s₁).1 + (rep s₁).2 := hrep₁.symm
          _ = ((rep s₁).1 + p₁.2) - (p₁.1 + p₁.2) + (p₁.1 + (rep s₁).2) := by ring
          _ = ((rep s₂).1 + p₂.2) - (p₂.1 + p₂.2) + (p₂.1 + (rep s₂).2) := by rw [hu, hv, hw]
          _ = (rep s₂).1 + (rep s₂).2 := by ring
          _ = s₂ := hrep₂
      subst hs
      have hp2 : p₁.2 = p₂.2 := add_left_cancel hu
      have hp1 : p₁.1 = p₂.1 := add_right_cancel (hp2 ▸ hv)
      exact Prod.ext rfl (Prod.ext hp1 hp2)
  have hsum_le : (∑ s ∈ A' + B', ((paths s).card : ℝ)) ≤ (#H₂ : ℝ) ^ 3 := by
    have hnat : ∑ s ∈ A' + B', (paths s).card ≤ H₂.card ^ 3 := by
      have h1 : total.card = ∑ s ∈ A' + B', (paths s).card := by
        simp only [total, Finset.card_map, Finset.card_sigma]
      have h2 : (H₂ ×ˢ (H₂ ×ˢ H₂)).card = H₂.card ^ 3 := by
        simp only [Finset.card_product]; ring
      omega
    exact_mod_cast hnat
  calc (#(A' + B') : ℝ) * ((δ ^ 5 / 4096) * (#A₀ : ℝ) * (#B₀ : ℝ))
      = ∑ _s ∈ A' + B', (δ ^ 5 / 4096) * (#A₀ : ℝ) * (#B₀ : ℝ) := by simp
    _ ≤ ∑ s ∈ A' + B', ((paths s).card : ℝ) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hspec := Classical.choose_spec (hrep s hs)
        have ha : (rep s).1 ∈ A' := by simp only [rep, dif_pos hs]; exact hspec.1
        have hb : (rep s).2 ∈ B' := by simp only [rep, dif_pos hs]; exact hspec.2.1
        exact h3p (rep s).1 ha (rep s).2 hb
    _ ≤ (#H₂ : ℝ) ^ 3 := hsum_le

private lemma card_mul_le_of_three_paths {F : Type*} [Field F] [DecidableEq F]
    {A₀ B₀ A' B' H₃ : Finset F} {E₀ : Finset (F × F)} {δ : ℝ}
    (hA₀ : ∀ a ∈ A₀, a ≠ 0) (hB₀ : ∀ b ∈ B₀, b ≠ 0)
    (hA' : A' ⊆ A₀)
    (hE_mul : ∀ e ∈ E₀, e.1 * e.2 ∈ H₃)
    (h3p : ∀ a ∈ A', ∀ b ∈ B',
      (δ ^ 5 / 4096) * (#A₀ : ℝ) * (#B₀ : ℝ) ≤
        (((A₀ ×ˢ B₀).filter fun p => (a, p.2) ∈ E₀ ∧ (p.1, p.2) ∈ E₀ ∧ (p.1, b) ∈ E₀).card : ℝ)) :
    (#(A' * B') : ℝ) * ((δ ^ 5 / 4096) * (#A₀ : ℝ) * (#B₀ : ℝ)) ≤ (#H₃ : ℝ) ^ 3 := by
  classical
  have hrep : ∀ s ∈ A' * B', ∃ p : F × F, p.1 ∈ A' ∧ p.2 ∈ B' ∧ p.1 * p.2 = s := by
    intro s hs
    rcases Finset.mem_mul.mp hs with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), ha, hb, rfl⟩
  let rep : F → F × F := fun s =>
    if h : s ∈ A' * B' then Classical.choose (hrep s h) else (1, 1)
  let paths : F → Finset (F × F) := fun s =>
    (A₀ ×ˢ B₀).filter fun p =>
      ((rep s).1, p.2) ∈ E₀ ∧ (p.1, p.2) ∈ E₀ ∧ (p.1, (rep s).2) ∈ E₀
  let total : Finset (F × (F × F)) := (A' * B').sigma paths |>.map
    ⟨fun x => (x.1, x.2), fun _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩
  have hcard_total : total.card ≤ (H₃ ×ˢ (H₃ ×ˢ H₃)).card := by
    apply Finset.card_le_card_of_injOn
      (fun x => ((rep x.1).1 * x.2.2, x.2.1 * x.2.2, x.2.1 * (rep x.1).2))
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨⟨s, p⟩, hsp, rfl⟩
      rcases Finset.mem_sigma.mp hsp with ⟨_, hp⟩
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2, h3⟩
      exact Finset.mem_product.mpr ⟨hE_mul _ h1, Finset.mem_product.mpr ⟨hE_mul _ h2, hE_mul _ h3⟩⟩
    · intro x hx y hy heq
      rcases Finset.mem_map.mp hx with ⟨⟨s₁, p₁⟩, hsp₁, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨⟨s₂, p₂⟩, hsp₂, rfl⟩
      rcases Finset.mem_sigma.mp hsp₁ with ⟨hs₁, hp₁⟩
      rcases Finset.mem_sigma.mp hsp₂ with ⟨hs₂, hp₂⟩
      have hp₁_mem := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
      have hp₂_mem := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
      have ha₁0 : p₁.1 ≠ 0 := hA₀ _ hp₁_mem.1
      have hb₁0 : p₁.2 ≠ 0 := hB₀ _ hp₁_mem.2
      have ha₂0 : p₂.1 ≠ 0 := hA₀ _ hp₂_mem.1
      have hb₂0 : p₂.2 ≠ 0 := hB₀ _ hp₂_mem.2
      have hspec₁ := Classical.choose_spec (hrep s₁ hs₁)
      have hspec₂ := Classical.choose_spec (hrep s₂ hs₂)
      have hrep₁ : (rep s₁).1 * (rep s₁).2 = s₁ := by simp only [rep, dif_pos hs₁]; exact hspec₁.2.2
      have hrep₂ : (rep s₂).1 * (rep s₂).2 = s₂ := by simp only [rep, dif_pos hs₂]; exact hspec₂.2.2
      have ha_s₁ : (rep s₁).1 ≠ 0 := hA₀ _ (hA' (by simp only [rep, dif_pos hs₁]; exact hspec₁.1))
      have hu : (rep s₁).1 * p₁.2 = (rep s₂).1 * p₂.2 := congrArg Prod.fst heq
      have hv : p₁.1 * p₁.2 = p₂.1 * p₂.2 := congrArg (fun t => t.2.1) heq
      have hw : p₁.1 * (rep s₁).2 = p₂.1 * (rep s₂).2 := congrArg (fun t => t.2.2) heq
      have hs : s₁ = s₂ := by
        have h1 : ((rep s₁).1 * p₁.2) * (p₁.1 * p₁.2)⁻¹ * (p₁.1 * (rep s₁).2) = (rep s₁).1 * (rep s₁).2 := by
          field_simp [ha₁0, hb₁0]
        have h2 : ((rep s₂).1 * p₂.2) * (p₂.1 * p₂.2)⁻¹ * (p₂.1 * (rep s₂).2) = (rep s₂).1 * (rep s₂).2 := by
          field_simp [ha₂0, hb₂0]
        rw [← hrep₁, ← hrep₂, ← h1, ← h2, hu, hv, hw]
      subst hs
      have hp2 : p₁.2 = p₂.2 := mul_left_cancel₀ ha_s₁ hu
      have hp1 : p₁.1 = p₂.1 := mul_right_cancel₀ hb₁0 (hp2 ▸ hv)
      exact Prod.ext rfl (Prod.ext hp1 hp2)
  have hsum_le : (∑ s ∈ A' * B', ((paths s).card : ℝ)) ≤ (#H₃ : ℝ) ^ 3 := by
    have hnat : ∑ s ∈ A' * B', (paths s).card ≤ H₃.card ^ 3 := by
      have h1 : total.card = ∑ s ∈ A' * B', (paths s).card := by
        simp only [total, Finset.card_map, Finset.card_sigma]
      have h2 : (H₃ ×ˢ (H₃ ×ˢ H₃)).card = H₃.card ^ 3 := by
        simp only [Finset.card_product]; ring
      omega
    exact_mod_cast hnat
  calc (#(A' * B') : ℝ) * ((δ ^ 5 / 4096) * (#A₀ : ℝ) * (#B₀ : ℝ))
      = ∑ _s ∈ A' * B', (δ ^ 5 / 4096) * (#A₀ : ℝ) * (#B₀ : ℝ) := by simp
    _ ≤ ∑ s ∈ A' * B', ((paths s).card : ℝ) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hspec := Classical.choose_spec (hrep s hs)
        have ha : (rep s).1 ∈ A' := by simp only [rep, dif_pos hs]; exact hspec.1
        have hb : (rep s).2 ∈ B' := by simp only [rep, dif_pos hs]; exact hspec.2.1
        exact h3p (rep s).1 ha (rep s).2 hb
    _ ≤ (#H₃ : ℝ) ^ 3 := hsum_le

private lemma ruzsa_mul_self_of_nonzero {F : Type*} [Field F] [DecidableEq F]
    (A B : Finset F) (hA : ∀ a ∈ A, a ≠ 0) (hB : ∀ b ∈ B, b ≠ 0) :
    B.card * (A * A).card ≤ (A * B).card ^ 2 := by
  classical
  let Au : Finset Fˣ := A.attach.image fun x => Units.mk0 x.1 (hA x.1 x.2)
  let Bu : Finset Fˣ := B.attach.image fun x => Units.mk0 x.1 (hB x.1 x.2)
  have hcardA : Au.card = A.card := by
    rw [Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Units.val h)),
        Finset.card_attach]
  have hcardB : Bu.card = B.card := by
    rw [Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Units.val h)),
        Finset.card_attach]
  have himg : ∀ (X Y : Finset F) (hX : ∀ x ∈ X, x ≠ 0) (hY : ∀ y ∈ Y, y ≠ 0),
      let Xu : Finset Fˣ := X.attach.image fun x => Units.mk0 x.1 (hX x.1 x.2)
      let Yu : Finset Fˣ := Y.attach.image fun y => Units.mk0 y.1 (hY y.1 y.2)
      (Xu * Yu).card = (X * Y).card := by
    intro X Y hX hY Xu Yu
    have heq : (Xu * Yu).image (fun u : Fˣ => (u : F)) = X * Y := by
      ext z
      simp only [Finset.mem_image, Finset.mem_mul, Xu, Yu]
      constructor
      · rintro ⟨u, ⟨u₁, ⟨⟨x, hx⟩, _, rfl⟩, u₂, ⟨⟨y, hy⟩, _, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, y, hy, rfl⟩
      · rintro ⟨x, hx, y, hy, rfl⟩
        refine ⟨Units.mk0 x (hX x hx) * Units.mk0 y (hY y hy), ?_, rfl⟩
        exact ⟨_, ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, _, ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
    rw [← heq, Finset.card_image_of_injective _ (fun _ _ h => Units.ext h)]
  have htri := Finset.ruzsa_triangle_inequality_mul_mul_mul Au Bu Au
  rw [hcardB, himg A A hA hA, himg A B hA hB, mul_comm Bu Au, himg A B hA hB] at htri
  rw [sq, mul_comm]
  simpa [pow_two] using htri

/-- Low-rate step `C₁(a, b) = (a, b, a+b, a*b)` anti-concentration over any finite field `F`
whose proper subfields have size `≤ p`.
For any `H₀, H₁, H₂, H₃ : Finset F` of size `≤ M`, letting `E₀ = {(a, b) ∈ (H₀ \ {0}) ×ˢ (H₁ \ {0}) :
a + b ∈ H₂ ∧ a * b ∈ H₃}`, one of 4 explicit polynomial bounds holds:
- `E₀.card ≤ 24 * M`, OR
- `E₀.card ^ 13 ≤ 2 ^ 33 * p * M ^ 25`, OR
- `E₀.card ^ 143 * Fintype.card F ≤ 2 ^ 375 * M ^ 287`, OR
- `E₀.card ^ 601 ≤ 2 ^ 1523 * M ^ 1201`. -/
theorem c1_anti_conc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} (hp_sub : ∀ S : Subfield F, S ≠ ⊤ → Nat.card S ≤ p)
    (H₀ H₁ H₂ H₃ : Finset F) {M : ℕ}
    (h0 : H₀.card ≤ M) (h1 : H₁.card ≤ M) (h2 : H₂.card ≤ M) (h3 : H₃.card ≤ M) :
    let E₀ := ((H₀.erase 0) ×ˢ (H₁.erase 0)).filter fun e => e.1 + e.2 ∈ H₂ ∧ e.1 * e.2 ∈ H₃
    E₀.card ≤ 24 * M ∨
    E₀.card ^ 13 ≤ 2 ^ 33 * p * M ^ 25 ∨
    E₀.card ^ 143 * Fintype.card F ≤ 2 ^ 375 * M ^ 287 ∨
    E₀.card ^ 601 ≤ 2 ^ 1523 * M ^ 1201 := by
  classical
  set A₀ := H₀.erase 0
  set B₀ := H₁.erase 0
  set E₀ := (A₀ ×ˢ B₀).filter fun e => e.1 + e.2 ∈ H₂ ∧ e.1 * e.2 ∈ H₃
  by_cases hsmall : E₀.card ≤ 24 * M
  · exact Or.inl hsmall
  have hE0_pos : 0 < E₀.card := by omega
  have hE0_ne : E₀.Nonempty := Finset.card_pos.mp hE0_pos
  have hA₀_le : A₀.card ≤ M := le_trans (Finset.card_erase_le) h0
  have hB₀_le : B₀.card ≤ M := le_trans (Finset.card_erase_le) h1
  have hA₀_ne : A₀.Nonempty := by
    obtain ⟨e, he⟩ := hE0_ne
    exact ⟨e.1, (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1⟩
  have hB₀_ne : B₀.Nonempty := by
    obtain ⟨e, he⟩ := hE0_ne
    exact ⟨e.2, (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2⟩
  have hA₀_pos : (0 : ℝ) < (A₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA₀_ne)
  have hB₀_pos : (0 : ℝ) < (B₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB₀_ne)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := lt_of_lt_of_le (Finset.card_pos.mpr hA₀_ne) hA₀_le
    exact Nat.cast_pos.mpr this
  have hL_pos : (0 : ℝ) < (E₀.card : ℝ) := Nat.cast_pos.mpr hE0_pos
  set L : ℝ := (E₀.card : ℝ)
  set MR : ℝ := (M : ℝ)
  set δ : ℝ := L / ((A₀.card : ℝ) * (B₀.card : ℝ))
  have hδ_pos : 0 < δ := div_pos hL_pos (mul_pos hA₀_pos hB₀_pos)
  have hE_sub : E₀ ⊆ A₀ ×ˢ B₀ := Finset.filter_subset _ _
  have hE_card : (E₀.card : ℝ) = δ * (A₀.card : ℝ) * (B₀.card : ℝ) := by
    simp only [δ, L]; field_simp [hA₀_pos.ne', hB₀_pos.ne']
  have hδ_le : δ ≤ 1 := by
    rw [div_le_one (mul_pos hA₀_pos hB₀_pos)]
    have hnat : E₀.card ≤ A₀.card * B₀.card := by
      calc E₀.card ≤ (A₀ ×ˢ B₀).card := Finset.card_le_card hE_sub
        _ = A₀.card * B₀.card := Finset.card_product _ _
    simpa only [L, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
  obtain ⟨A', hA'sub, B', hB'sub, hA'_lb, hB'_lb, _, h3p⟩ :=
    LeafDBSG.bipartite_three_paths A₀ B₀ E₀ hE_sub δ hδ_pos hδ_le (le_of_eq hE_card.symm)
  -- Lower bounds on `#A'` and `#B'` in terms of `L / M`
  have hA₀_leR : (A₀.card : ℝ) ≤ MR := Nat.cast_le.mpr hA₀_le
  have hB₀_leR : (B₀.card : ℝ) ≤ MR := Nat.cast_le.mpr hB₀_le
  have hA'_ge : L / (8 * MR) ≤ (A'.card : ℝ) := by
    have h1 : L / (8 * MR) ≤ (δ / 8) * (A₀.card : ℝ) := by
      have heq : (δ / 8) * (A₀.card : ℝ) = L / (8 * (B₀.card : ℝ)) := by
        dsimp only [δ]
        have ha : (A₀.card : ℝ) ≠ 0 := hA₀_pos.ne'
        rw [div_div, div_mul_eq_mul_div, mul_comm (A₀.card : ℝ) (B₀.card : ℝ),
            mul_assoc (B₀.card : ℝ) (A₀.card : ℝ) 8, mul_comm (A₀.card : ℝ) 8,
            ← mul_assoc, mul_comm (B₀.card : ℝ) 8, mul_div_mul_right _ _ ha]
      rw [heq]
      exact div_le_div_of_nonneg_left (le_of_lt hL_pos) (by linarith) (by linarith)
    exact le_trans h1 hA'_lb
  have hB'_ge : L / (4 * MR) ≤ (B'.card : ℝ) := by
    have h1 : L / (4 * MR) ≤ (δ / 4) * (B₀.card : ℝ) := by
      have heq : (δ / 4) * (B₀.card : ℝ) = L / (4 * (A₀.card : ℝ)) := by
        dsimp only [δ]
        have hb : (B₀.card : ℝ) ≠ 0 := hB₀_pos.ne'
        rw [div_div, div_mul_eq_mul_div, mul_assoc (A₀.card : ℝ) (B₀.card : ℝ) 4,
            mul_comm (B₀.card : ℝ) 4, ← mul_assoc, mul_comm (A₀.card : ℝ) 4,
            mul_div_mul_right _ _ hb]
      rw [heq]
      exact div_le_div_of_nonneg_left (le_of_lt hL_pos) (by linarith) (by linarith)
    exact le_trans h1 hB'_lb
  have hA'_ge3 : 3 ≤ A'.card := by
    have hgt : (3 : ℝ) < (A'.card : ℝ) := by
      have h24 : 24 * MR < L := by
        simpa only [L, MR, Nat.cast_mul, Nat.cast_ofNat] using
          (Nat.cast_lt (α := ℝ)).mpr (show 24 * M < E₀.card by omega)
      have h3 : (3 : ℝ) < L / (8 * MR) := by
        rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 8 * MR)]; linarith
      exact lt_of_lt_of_le h3 hA'_ge
    have hnat : 3 < A'.card := by exact_mod_cast hgt
    omega
  have hB'_pos : (0 : ℝ) < (B'.card : ℝ) :=
    lt_of_lt_of_le (div_pos hL_pos (by linarith)) hB'_ge
  -- Upper bounds on `#(A' + B')` and `#(A' * B')`
  have hA₀_nz : ∀ a ∈ A₀, a ≠ 0 := fun a ha => (Finset.mem_erase.mp ha).1
  have hB₀_nz : ∀ b ∈ B₀, b ≠ 0 := fun b hb => (Finset.mem_erase.mp hb).1
  have hadd_3p := card_add_le_of_three_paths (fun e he => (Finset.mem_filter.mp he).2.1) h3p
  have hmul_3p := card_mul_le_of_three_paths hA₀_nz hB₀_nz hA'sub
    (fun e he => (Finset.mem_filter.mp he).2.2) h3p
  -- Lower bound on `(δ^5 / 4096) * #A₀ * #B₀ ≥ L^5 / (4096 * MR^8)`
  have h3p_lb : L ^ 5 / (4096 * MR ^ 8) ≤ (δ ^ 5 / 4096) * (A₀.card : ℝ) * (B₀.card : ℝ) := by
    have hAB_le : (A₀.card : ℝ) * (B₀.card : ℝ) ≤ MR ^ 2 := by
      rw [sq]; exact mul_le_mul hA₀_leR hB₀_leR (le_of_lt hB₀_pos) (le_of_lt hM_pos)
    have hAB4_le : ((A₀.card : ℝ) * (B₀.card : ℝ)) ^ 4 ≤ MR ^ 8 := by
      calc ((A₀.card : ℝ) * (B₀.card : ℝ)) ^ 4 ≤ (MR ^ 2) ^ 4 :=
            pow_le_pow_left₀ (mul_nonneg (le_of_lt hA₀_pos) (le_of_lt hB₀_pos)) hAB_le 4
        _ = MR ^ 8 := by ring
    have heq : (δ ^ 5 / 4096) * (A₀.card : ℝ) * (B₀.card : ℝ) =
        L ^ 5 / (4096 * ((A₀.card : ℝ) * (B₀.card : ℝ)) ^ 4) := by
      set P := (A₀.card : ℝ) * (B₀.card : ℝ)
      have hP : P ≠ 0 := (mul_pos hA₀_pos hB₀_pos).ne'
      have hδeq : δ = L / P := rfl
      rw [hδeq, div_pow, div_div, mul_assoc, div_mul_eq_mul_div,
          show P ^ 5 * 4096 = (4096 * P ^ 4) * P by ring, mul_div_mul_right _ _ hP]
    rw [heq]
    have hnum_nn : (0 : ℝ) ≤ L ^ 5 := pow_nonneg (le_of_lt hL_pos) 5
    have hden_pos : (0 : ℝ) < 4096 * ((A₀.card : ℝ) * (B₀.card : ℝ)) ^ 4 :=
      mul_pos (by norm_num) (pow_pos (mul_pos hA₀_pos hB₀_pos) 4)
    exact div_le_div_of_nonneg_left hnum_nn hden_pos (mul_le_mul_of_nonneg_left hAB4_le (by norm_num))
  have hAB_add_le : (#(A' + B') : ℝ) ≤ 4096 * MR ^ 11 / L ^ 5 := by
    have h1 : (#(A' + B') : ℝ) * (L ^ 5 / (4096 * MR ^ 8)) ≤ MR ^ 3 := by
      have hH2 : (#H₂ : ℝ) ^ 3 ≤ MR ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h2) 3
      exact le_trans (mul_le_mul_of_nonneg_left h3p_lb (Nat.cast_nonneg _)) (le_trans hadd_3p hH2)
    rw [le_div_iff₀ (pow_pos hL_pos 5)]
    have hden_ne : (4096 * MR ^ 8 : ℝ) ≠ 0 := (mul_pos (by norm_num) (pow_pos hM_pos 8)).ne'
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4096) (pow_nonneg (le_of_lt hM_pos) 8))
    have hL_eq : (#(A' + B') : ℝ) * (L ^ 5 / (4096 * MR ^ 8)) * (4096 * MR ^ 8) = (#(A' + B') : ℝ) * L ^ 5 := by
      rw [mul_assoc, div_mul_cancel₀ _ hden_ne]
    rw [hL_eq] at h2
    linarith [show MR ^ 3 * (4096 * MR ^ 8) = 4096 * MR ^ 11 by ring]
  have hAB_mul_le : (#(A' * B') : ℝ) ≤ 4096 * MR ^ 11 / L ^ 5 := by
    have h1 : (#(A' * B') : ℝ) * (L ^ 5 / (4096 * MR ^ 8)) ≤ MR ^ 3 := by
      have hH3 : (#H₃ : ℝ) ^ 3 ≤ MR ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h3) 3
      exact le_trans (mul_le_mul_of_nonneg_left h3p_lb (Nat.cast_nonneg _)) (le_trans hmul_3p hH3)
    rw [le_div_iff₀ (pow_pos hL_pos 5)]
    have hden_ne : (4096 * MR ^ 8 : ℝ) ≠ 0 := (mul_pos (by norm_num) (pow_pos hM_pos 8)).ne'
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4096) (pow_nonneg (le_of_lt hM_pos) 8))
    have hL_eq : (#(A' * B') : ℝ) * (L ^ 5 / (4096 * MR ^ 8)) * (4096 * MR ^ 8) = (#(A' * B') : ℝ) * L ^ 5 := by
      rw [mul_assoc, div_mul_cancel₀ _ hden_ne]
    rw [hL_eq] at h2
    linarith [show MR ^ 3 * (4096 * MR ^ 8) = 4096 * MR ^ 11 by ring]
  -- Apply Ruzsa triangle inequality to get `#(A' + A')` and `#(A' * A')`
  have hAA_add_le : (#(A' + A') : ℝ) ≤ (2 : ℝ) ^ 26 * MR ^ 23 / L ^ 11 := by
    have htri_nat : B'.card * (A' + A').card ≤ (A' + B').card ^ 2 := by
      have h := Finset.ruzsa_triangle_inequality_add_add_add A' B' A'
      rw [add_comm B' A', ← sq, mul_comm] at h
      exact h
    have htri : (B'.card : ℝ) * (#(A' + A') : ℝ) ≤ (#(A' + B') : ℝ) ^ 2 := by exact_mod_cast htri_nat
    have hsq : (#(A' + B') : ℝ) ^ 2 ≤ (4096 * MR ^ 11 / L ^ 5) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hAB_add_le 2
    have h1 : (L / (4 * MR)) * (#(A' + A') : ℝ) ≤ (4096 * MR ^ 11 / L ^ 5) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hB'_ge (Nat.cast_nonneg _)) (le_trans htri hsq)
    rw [le_div_iff₀ (pow_pos hL_pos 11)]
    have h4M_ne : (4 * MR : ℝ) ≠ 0 := (mul_pos (by norm_num) hM_pos).ne'
    have hL10_ne : (L ^ 10 : ℝ) ≠ 0 := (pow_pos hL_pos 10).ne'
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (le_of_lt hM_pos)) (pow_nonneg (le_of_lt hL_pos) 10))
    have hl : L / (4 * MR) * (#(A' + A') : ℝ) * (4 * MR * L ^ 10) = (#(A' + A') : ℝ) * L ^ 11 := by
      calc L / (4 * MR) * (#(A' + A') : ℝ) * (4 * MR * L ^ 10)
          = (#(A' + A') : ℝ) * (L / (4 * MR) * (4 * MR)) * L ^ 10 := by ring
        _ = (#(A' + A') : ℝ) * L * L ^ 10 := by rw [div_mul_cancel₀ _ h4M_ne]
        _ = (#(A' + A') : ℝ) * L ^ 11 := by ring
    have hr : (4096 * MR ^ 11 / L ^ 5) ^ 2 * (4 * MR * L ^ 10) = (2 : ℝ) ^ 26 * MR ^ 23 := by
      rw [div_pow, show (L ^ 5) ^ 2 = L ^ 10 by ring]
      calc (4096 * MR ^ 11) ^ 2 / L ^ 10 * (4 * MR * L ^ 10)
          = (4096 * MR ^ 11) ^ 2 * (4 * MR) * (L ^ 10 / L ^ 10) := by ring
        _ = (4096 * MR ^ 11) ^ 2 * (4 * MR) * 1 := by rw [div_self hL10_ne]
        _ = (2 : ℝ) ^ 26 * MR ^ 23 := by ring
    rw [hl, hr] at h2
    exact h2
  have hAA_mul_le : (#(A' * A') : ℝ) ≤ (2 : ℝ) ^ 26 * MR ^ 23 / L ^ 11 := by
    have htri_nat : B'.card * (A' * A').card ≤ (A' * B').card ^ 2 :=
      ruzsa_mul_self_of_nonzero A' B' (fun a ha => hA₀_nz a (hA'sub ha)) (fun b hb => hB₀_nz b (hB'sub hb))
    have htri : (B'.card : ℝ) * (#(A' * A') : ℝ) ≤ (#(A' * B') : ℝ) ^ 2 := by exact_mod_cast htri_nat
    have hsq : (#(A' * B') : ℝ) ^ 2 ≤ (4096 * MR ^ 11 / L ^ 5) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hAB_mul_le 2
    have h1 : (L / (4 * MR)) * (#(A' * A') : ℝ) ≤ (4096 * MR ^ 11 / L ^ 5) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hB'_ge (Nat.cast_nonneg _)) (le_trans htri hsq)
    rw [le_div_iff₀ (pow_pos hL_pos 11)]
    have h4M_ne : (4 * MR : ℝ) ≠ 0 := (mul_pos (by norm_num) hM_pos).ne'
    have hL10_ne : (L ^ 10 : ℝ) ≠ 0 := (pow_pos hL_pos 10).ne'
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (le_of_lt hM_pos)) (pow_nonneg (le_of_lt hL_pos) 10))
    have hl : L / (4 * MR) * (#(A' * A') : ℝ) * (4 * MR * L ^ 10) = (#(A' * A') : ℝ) * L ^ 11 := by
      calc L / (4 * MR) * (#(A' * A') : ℝ) * (4 * MR * L ^ 10)
          = (#(A' * A') : ℝ) * (L / (4 * MR) * (4 * MR)) * L ^ 10 := by ring
        _ = (#(A' * A') : ℝ) * L * L ^ 10 := by rw [div_mul_cancel₀ _ h4M_ne]
        _ = (#(A' * A') : ℝ) * L ^ 11 := by ring
    have hr : (4096 * MR ^ 11 / L ^ 5) ^ 2 * (4 * MR * L ^ 10) = (2 : ℝ) ^ 26 * MR ^ 23 := by
      rw [div_pow, show (L ^ 5) ^ 2 = L ^ 10 by ring]
      calc (4096 * MR ^ 11) ^ 2 / L ^ 10 * (4 * MR * L ^ 10)
          = (4096 * MR ^ 11) ^ 2 * (4 * MR) * (L ^ 10 / L ^ 10) := by ring
        _ = (4096 * MR ^ 11) ^ 2 * (4 * MR) * 1 := by rw [div_self hL10_ne]
        _ = (2 : ℝ) ^ 26 * MR ^ 23 := by ring
    rw [hl, hr] at h2
    exact h2
  -- Plug `A'` into verified `LeafDKatzShen.katz_shen_sum_product`!
  have hks := LeafDKatzShen.katz_shen_sum_product p hp_sub A'
    hA'_ge3 (fun h0mem => hA₀_nz 0 (hA'sub h0mem) rfl)
  set U : ℝ := (2 : ℝ) ^ 26 * MR ^ 23 / L ^ 11
  have hU_nn : 0 ≤ U := div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hM_pos) 23)) (pow_nonneg (le_of_lt hL_pos) 11)
  have hA'lb_nn : 0 ≤ L / (8 * MR) := div_nonneg (le_of_lt hL_pos) (mul_nonneg (by norm_num) (le_of_lt hM_pos))
  have hM_ne : MR ≠ 0 := hM_pos.ne'
  have hL_ne : L ≠ 0 := hL_pos.ne'
  rcases hks with hcase1 | hcase2 | hcase3
  · -- Case 1: `A'.card ^ 2 ≤ 2 * p * (A' * A').card`
    right; left
    have h1R : (L / (8 * MR)) ^ 2 ≤ 2 * (p : ℝ) * U := by
      have hL2 : (L / (8 * MR)) ^ 2 ≤ (A'.card : ℝ) ^ 2 := pow_le_pow_left₀ hA'lb_nn hA'_ge 2
      have hR2 : (A'.card : ℝ) ^ 2 ≤ 2 * (p : ℝ) * (#(A' * A') : ℝ) := by exact_mod_cast hcase1
      have hR3 : 2 * (p : ℝ) * (#(A' * A') : ℝ) ≤ 2 * (p : ℝ) * U :=
        mul_le_mul_of_nonneg_left hAA_mul_le (mul_nonneg (by norm_num) (Nat.cast_nonneg p))
      exact le_trans hL2 (le_trans hR2 hR3)
    have h2R := mul_le_mul_of_nonneg_right h1R
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) (pow_nonneg (le_of_lt hM_pos) 2)) (pow_nonneg (le_of_lt hL_pos) 11))
    have hl : (L / (8 * MR)) ^ 2 * (64 * MR ^ 2 * L ^ 11) = L ^ 13 := by
      rw [div_pow, show (8 * MR) ^ 2 = 64 * MR ^ 2 by ring]
      have hne : (64 * MR ^ 2 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hM_ne)
      calc L ^ 2 / (64 * MR ^ 2) * (64 * MR ^ 2 * L ^ 11)
          = L ^ 2 * L ^ 11 * ((64 * MR ^ 2) / (64 * MR ^ 2)) := by ring
        _ = L ^ 2 * L ^ 11 * 1 := by rw [div_self hne]
        _ = L ^ 13 := by ring
    have hr : 2 * (p : ℝ) * U * (64 * MR ^ 2 * L ^ 11) = (2 : ℝ) ^ 33 * (p : ℝ) * MR ^ 25 := by
      simp only [U]
      have hne : (L ^ 11 : ℝ) ≠ 0 := pow_ne_zero 11 hL_ne
      calc 2 * (p : ℝ) * ((2 : ℝ) ^ 26 * MR ^ 23 / L ^ 11) * (64 * MR ^ 2 * L ^ 11)
          = (2 : ℝ) ^ 33 * (p : ℝ) * MR ^ 25 * (L ^ 11 / L ^ 11) := by ring
        _ = (2 : ℝ) ^ 33 * (p : ℝ) * MR ^ 25 * 1 := by rw [div_self hne]
        _ = (2 : ℝ) ^ 33 * (p : ℝ) * MR ^ 25 := by ring
    rw [hl, hr] at h2R
    dsimp only [L, MR] at h2R
    exact_mod_cast h2R
  · -- Case 2: `A'.card ^ 11 * q ≤ 2 ^ 30 * (A'+A')^8 * (A'*A')^4`
    right; right; left
    set qR : ℝ := (Fintype.card F : ℝ)
    have h1R : (L / (8 * MR)) ^ 11 * qR ≤ (2 : ℝ) ^ 30 * U ^ 12 := by
      have hL1 : (L / (8 * MR)) ^ 11 * qR ≤ (A'.card : ℝ) ^ 11 * qR :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA'lb_nn hA'_ge 11) (Nat.cast_nonneg _)
      have hR1 : (A'.card : ℝ) ^ 11 * qR ≤ (2 : ℝ) ^ 30 * (#(A' + A') : ℝ) ^ 8 * (#(A' * A') : ℝ) ^ 4 := by
        exact_mod_cast hcase2
      have hU8 : (#(A' + A') : ℝ) ^ 8 ≤ U ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hAA_add_le 8
      have hU4 : (#(A' * A') : ℝ) ^ 4 ≤ U ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hAA_mul_le 4
      have hR2 : (2 : ℝ) ^ 30 * (#(A' + A') : ℝ) ^ 8 * (#(A' * A') : ℝ) ^ 4 ≤ (2 : ℝ) ^ 30 * U ^ 12 := by
        have hmul := mul_le_mul hU8 hU4 (pow_nonneg (Nat.cast_nonneg _) 4) (pow_nonneg hU_nn 8)
        calc (2 : ℝ) ^ 30 * (#(A' + A') : ℝ) ^ 8 * (#(A' * A') : ℝ) ^ 4
            = (2 : ℝ) ^ 30 * ((#(A' + A') : ℝ) ^ 8 * (#(A' * A') : ℝ) ^ 4) := by ring
          _ ≤ (2 : ℝ) ^ 30 * (U ^ 8 * U ^ 4) := mul_le_mul_of_nonneg_left hmul (by norm_num)
          _ = (2 : ℝ) ^ 30 * U ^ 12 := by ring
      exact le_trans hL1 (le_trans hR1 hR2)
    have h2R := mul_le_mul_of_nonneg_right h1R
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ (8 : ℝ) ^ 11) (pow_nonneg (le_of_lt hM_pos) 11)) (pow_nonneg (le_of_lt hL_pos) 132))
    have hl : (L / (8 * MR)) ^ 11 * qR * ((8 : ℝ) ^ 11 * MR ^ 11 * L ^ 132) = L ^ 143 * qR := by
      rw [div_pow, show (8 * MR) ^ 11 = (8 : ℝ) ^ 11 * MR ^ 11 by ring]
      have hne : ((8 : ℝ) ^ 11 * MR ^ 11 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 11 hM_ne)
      calc L ^ 11 / ((8 : ℝ) ^ 11 * MR ^ 11) * qR * ((8 : ℝ) ^ 11 * MR ^ 11 * L ^ 132)
          = L ^ 143 * qR * (((8 : ℝ) ^ 11 * MR ^ 11) / ((8 : ℝ) ^ 11 * MR ^ 11)) := by ring
        _ = L ^ 143 * qR * 1 := by rw [div_self hne]
        _ = L ^ 143 * qR := by ring
    have hr : (2 : ℝ) ^ 30 * U ^ 12 * ((8 : ℝ) ^ 11 * MR ^ 11 * L ^ 132) = (2 : ℝ) ^ 375 * MR ^ 287 := by
      simp only [U]
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have h8 : (8 : ℝ) ^ 11 = (2 : ℝ) ^ 33 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
      have h2exp : (2 : ℝ) ^ 30 * (2 : ℝ) ^ (26 * 12) * (2 : ℝ) ^ 33 = (2 : ℝ) ^ 375 := by
        rw [← pow_add, ← pow_add]
      have hne : (L ^ (11 * 12) : ℝ) ≠ 0 := pow_ne_zero _ hL_ne
      rw [h8]
      calc (2 : ℝ) ^ 30 * ((2 : ℝ) ^ (26 * 12) * MR ^ (23 * 12) / L ^ (11 * 12)) * ((2 : ℝ) ^ 33 * MR ^ 11 * L ^ 132)
          = ((2 : ℝ) ^ 30 * (2 : ℝ) ^ (26 * 12) * (2 : ℝ) ^ 33) * (MR ^ (23 * 12) * MR ^ 11) * (L ^ (11 * 12) / L ^ (11 * 12)) := by
            have h132 : (132 : ℕ) = 11 * 12 := by norm_num
            rw [h132]; ring
        _ = (2 : ℝ) ^ 375 * MR ^ 287 * 1 := by
            rw [h2exp, ← pow_add, div_self hne]
        _ = (2 : ℝ) ^ 375 * MR ^ 287 := by ring
    rw [hl, hr] at h2R
    dsimp only [L, MR, qR] at h2R
    exact_mod_cast h2R
  · -- Case 3: `A'.card ^ 51 ≤ 2 ^ 70 * (A'+A')^32 * (A'*A')^18`
    right; right; right
    have h1R : (L / (8 * MR)) ^ 51 ≤ (2 : ℝ) ^ 70 * U ^ 50 := by
      have hL1 : (L / (8 * MR)) ^ 51 ≤ (A'.card : ℝ) ^ 51 := pow_le_pow_left₀ hA'lb_nn hA'_ge 51
      have hR1 : (A'.card : ℝ) ^ 51 ≤ (2 : ℝ) ^ 70 * (#(A' + A') : ℝ) ^ 32 * (#(A' * A') : ℝ) ^ 18 := by
        exact_mod_cast hcase3
      have hU32 : (#(A' + A') : ℝ) ^ 32 ≤ U ^ 32 := pow_le_pow_left₀ (Nat.cast_nonneg _) hAA_add_le 32
      have hU18 : (#(A' * A') : ℝ) ^ 18 ≤ U ^ 18 := pow_le_pow_left₀ (Nat.cast_nonneg _) hAA_mul_le 18
      have hR2 : (2 : ℝ) ^ 70 * (#(A' + A') : ℝ) ^ 32 * (#(A' * A') : ℝ) ^ 18 ≤ (2 : ℝ) ^ 70 * U ^ 50 := by
        have hmul := mul_le_mul hU32 hU18 (pow_nonneg (Nat.cast_nonneg _) 18) (pow_nonneg hU_nn 32)
        calc (2 : ℝ) ^ 70 * (#(A' + A') : ℝ) ^ 32 * (#(A' * A') : ℝ) ^ 18
            = (2 : ℝ) ^ 70 * ((#(A' + A') : ℝ) ^ 32 * (#(A' * A') : ℝ) ^ 18) := by ring
          _ ≤ (2 : ℝ) ^ 70 * (U ^ 32 * U ^ 18) := mul_le_mul_of_nonneg_left hmul (by norm_num)
          _ = (2 : ℝ) ^ 70 * U ^ 50 := by ring
      exact le_trans hL1 (le_trans hR1 hR2)
    have h2R := mul_le_mul_of_nonneg_right h1R
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ (8 : ℝ) ^ 51) (pow_nonneg (le_of_lt hM_pos) 51)) (pow_nonneg (le_of_lt hL_pos) 550))
    have hl : (L / (8 * MR)) ^ 51 * ((8 : ℝ) ^ 51 * MR ^ 51 * L ^ 550) = L ^ 601 := by
      rw [div_pow, show (8 * MR) ^ 51 = (8 : ℝ) ^ 51 * MR ^ 51 by ring]
      have hne : ((8 : ℝ) ^ 51 * MR ^ 51 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 51 hM_ne)
      calc L ^ 51 / ((8 : ℝ) ^ 51 * MR ^ 51) * ((8 : ℝ) ^ 51 * MR ^ 51 * L ^ 550)
          = L ^ 601 * (((8 : ℝ) ^ 51 * MR ^ 51) / ((8 : ℝ) ^ 51 * MR ^ 51)) := by ring
        _ = L ^ 601 * 1 := by rw [div_self hne]
        _ = L ^ 601 := by ring
    have hr : (2 : ℝ) ^ 70 * U ^ 50 * ((8 : ℝ) ^ 51 * MR ^ 51 * L ^ 550) = (2 : ℝ) ^ 1523 * MR ^ 1201 := by
      simp only [U]
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have h8 : (8 : ℝ) ^ 51 = (2 : ℝ) ^ 153 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
      have h2exp : (2 : ℝ) ^ 70 * (2 : ℝ) ^ (26 * 50) * (2 : ℝ) ^ 153 = (2 : ℝ) ^ 1523 := by
        rw [← pow_add, ← pow_add]
      have hne : (L ^ (11 * 50) : ℝ) ≠ 0 := pow_ne_zero _ hL_ne
      rw [h8]
      calc (2 : ℝ) ^ 70 * ((2 : ℝ) ^ (26 * 50) * MR ^ (23 * 50) / L ^ (11 * 50)) * ((2 : ℝ) ^ 153 * MR ^ 51 * L ^ 550)
          = ((2 : ℝ) ^ 70 * (2 : ℝ) ^ (26 * 50) * (2 : ℝ) ^ 153) * (MR ^ (23 * 50) * MR ^ 51) * (L ^ (11 * 50) / L ^ (11 * 50)) := by
            have h550 : (550 : ℕ) = 11 * 50 := by norm_num
            rw [h550]; ring
        _ = (2 : ℝ) ^ 1523 * MR ^ 1201 * 1 := by
            rw [h2exp, ← pow_add, div_self hne]
        _ = (2 : ℝ) ^ 1523 * MR ^ 1201 := by ring
    rw [hl, hr] at h2R
    dsimp only [L, MR] at h2R
    exact_mod_cast h2R

/- ## Section 4: High-Rate Step `C₂(a, b, c) = ((b, a*b+c), (a, c))` Anti-Concentration -/

/-- High-rate step `C₂(a, b, c) = ((b, a*b + c), (a, c))` anti-concentration directly from
`LeafDKatzShen.point_line_incidence_sq_le`.
For any `P, L : Finset (F × F)` of size `≤ M`, letting
`E = {(a, b, c) ∈ F × F × F : (b, a*b + c) ∈ P ∧ (a, c) ∈ L}`, we have
`E.card * q ≤ M ^ 2 ∨ (E.card * q - M ^ 2) ^ 2 ≤ q ^ 3 * M ^ 2` (in `ℝ`, equivalently
`((E.card : ℝ) * q - (M : ℝ) ^ 2) ^ 2 ≤ (q : ℝ) ^ 3 * (M : ℝ) ^ 2` whenever `M^2 ≤ E.card * q`). -/
theorem c2_anti_conc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P L : Finset (F × F)) {M : ℕ} (hP : P.card ≤ M) (hL : L.card ≤ M) :
    let E := (Finset.univ : Finset (F × F × F)).filter fun t =>
      (t.2.1, t.1 * t.2.1 + t.2.2) ∈ P ∧ (t.1, t.2.2) ∈ L
    let q := Fintype.card F
    E.card * q ≤ M ^ 2 ∨ (E.card * q - M ^ 2) ^ 2 ≤ q ^ 3 * M ^ 2 := by
  classical
  set E := (Finset.univ : Finset (F × F × F)).filter fun t =>
    (t.2.1, t.1 * t.2.1 + t.2.2) ∈ P ∧ (t.1, t.2.2) ∈ L
  set q := Fintype.card F
  -- Bijection between `E` and incidences `{(p, ℓ) ∈ P ×ˢ L : p.2 = ℓ.1 * p.1 + ℓ.2}`
  let Iset := (P ×ˢ L).filter fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2
  have hcardE : E.card = Iset.card := by
    refine Finset.card_bij (fun t _ => ((t.2.1, t.1 * t.2.1 + t.2.2), (t.1, t.2.2))) ?_ ?_ ?_
    · intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, rfl⟩
    · intro t₁ _ t₂ _ heq
      have h1 : t₁.1 = t₂.1 := congrArg (fun x => x.2.1) heq
      have h2 : t₁.2.1 = t₂.2.1 := congrArg (fun x => x.1.1) heq
      have h3 : t₁.2.2 = t₂.2.2 := congrArg (fun x => x.2.2) heq
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro pl hpl
      rcases Finset.mem_filter.mp hpl with ⟨hmem, hinc⟩
      rcases Finset.mem_product.mp hmem with ⟨hp, hl⟩
      refine ⟨(pl.2.1, pl.1.1, pl.2.2), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hl⟩
        rw [← hinc]; exact hp
      · exact Prod.ext (Prod.ext rfl hinc.symm) rfl
  have hI_eq : (∑ p ∈ P, ∑ l ∈ L, if p.2 = l.1 * p.1 + l.2 then (1 : ℝ) else 0) = (E.card : ℝ) := by
    rw [hcardE]
    have hnat : (∑ p ∈ P, ∑ l ∈ L, if p.2 = l.1 * p.1 + l.2 then (1 : ℕ) else 0) = Iset.card := by
      rw [← Finset.sum_product']
      simp only [Iset, Finset.card_filter]
    have hcast : (∑ p ∈ P, ∑ l ∈ L, if p.2 = l.1 * p.1 + l.2 then (1 : ℝ) else 0) =
        ((∑ p ∈ P, ∑ l ∈ L, if p.2 = l.1 * p.1 + l.2 then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp
    rw [hcast, hnat]
  have hinc : ((E.card : ℝ) - (P.card : ℝ) * (L.card : ℝ) / (q : ℝ)) ^ 2 ≤
      (q : ℝ) * (P.card : ℝ) * (L.card : ℝ) := by
    have h := LeafDKatzShen.point_line_incidence_sq_le P L
    dsimp only at h
    rwa [hI_eq] at h
  by_cases hle : E.card * q ≤ M ^ 2
  · exact Or.inl hle
  · right
    have hgt : M ^ 2 < E.card * q := by omega
    have hPL_le : (P.card : ℝ) * (L.card : ℝ) ≤ (M : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul (Nat.cast_le.mpr hP) (Nat.cast_le.mpr hL) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hdiff_nn : (0 : ℝ) ≤ (E.card : ℝ) * (q : ℝ) - (M : ℝ) ^ 2 := by
      have : ((M ^ 2 : ℕ) : ℝ) ≤ ((E.card * q : ℕ) : ℝ) := Nat.cast_le.mpr (le_of_lt hgt)
      push_cast at this; linarith
    have hdiff_le : (E.card : ℝ) * (q : ℝ) - (M : ℝ) ^ 2 ≤
        (E.card : ℝ) * (q : ℝ) - (P.card : ℝ) * (L.card : ℝ) := by linarith
    have hsq_real : ((E.card : ℝ) * (q : ℝ) - (M : ℝ) ^ 2) ^ 2 ≤ (q : ℝ) ^ 3 * (M : ℝ) ^ 2 := by
      have h1 : ((E.card : ℝ) * (q : ℝ) - (M : ℝ) ^ 2) ^ 2 ≤
          ((E.card : ℝ) * (q : ℝ) - (P.card : ℝ) * (L.card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hdiff_nn hdiff_le 2
      have h2 : ((E.card : ℝ) * (q : ℝ) - (P.card : ℝ) * (L.card : ℝ)) ^ 2 =
          (q : ℝ) ^ 2 * ((E.card : ℝ) - (P.card : ℝ) * (L.card : ℝ) / (q : ℝ)) ^ 2 := by
        field_simp [hq_pos.ne']
      have h3 : (q : ℝ) ^ 2 * ((E.card : ℝ) - (P.card : ℝ) * (L.card : ℝ) / (q : ℝ)) ^ 2 ≤
          (q : ℝ) ^ 2 * ((q : ℝ) * (P.card : ℝ) * (L.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hinc (pow_nonneg (le_of_lt hq_pos) 2)
      have h4 : (q : ℝ) ^ 2 * ((q : ℝ) * (P.card : ℝ) * (L.card : ℝ)) ≤ (q : ℝ) ^ 3 * (M : ℝ) ^ 2 := by
        calc (q : ℝ) ^ 2 * ((q : ℝ) * (P.card : ℝ) * (L.card : ℝ))
            = (q : ℝ) ^ 3 * ((P.card : ℝ) * (L.card : ℝ)) := by ring
          _ ≤ (q : ℝ) ^ 3 * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hPL_le (pow_nonneg (le_of_lt hq_pos) 3)
      exact le_trans h1 (by rw [h2]; exact le_trans h3 h4)
    have hcast : (((E.card * q - M ^ 2) ^ 2 : ℕ) : ℝ) = ((E.card : ℝ) * (q : ℝ) - (M : ℝ) ^ 2) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_sub (le_of_lt hgt), Nat.cast_mul, Nat.cast_pow]
    have hnat_R : (((E.card * q - M ^ 2) ^ 2 : ℕ) : ℝ) ≤ (((q ^ 3 * M ^ 2 : ℕ) : ℝ)) := by
      rw [hcast]; push_cast; exact hsq_real
    exact_mod_cast hnat_R

end LeafDZuc


end Mod_LeafD_ZucStep

section Mod_LeafD_ZucCore

/-!
# Leaf D: Complete Explicit Polynomial-Time Zuckerman Somewhere Condenser (`zuc`)

Completes `LeafD.R1.H2.R1.H1` (`Toolkit → zuc`):
Given any constant `β_inv ≥ 2`, constructs explicit polynomial-time functions
`zucLen : ℕ → ℕ` (taking `2^n`, returning `2^m`) and `zuc : ℕ × ℕ × ℕ → ℕ`
(taking `(2^n, x, rowIdx)`) with constants `D, c_m, c_e ≥ 1` such that for all
sufficiently large `n`, letting `m := (zucLen (2^n)).size - 1`:
- `n / c_m ≤ m ∧ m ≤ n`,
- `∀ x < 2^n, ∀ j < D, zuc (2^n, x, j) < 2^m`, and
- For every flat source `S ⊆ range (2^n)` with `2^(n / β_inv) ≤ S.card`, there exist
  `G ⊆ S` and `ρ : ℕ → Fin D` with `2^(n / c_e) * (S \ G).card ≤ S.card` and
  `∀ j z, 2^(98 * m / 100) * (G.filter fun x => ρ x = j ∧ zuc (2^n, x, j.val) = z).card ≤ (G.filter fun x => ρ x = j).card`.
-/

open scoped BigOperators
open Finset Filter

namespace LeafDZucCore

/- ## Section 1: Pure `ℕ` Somewhere-Condenser Predicate & Sequential Composition -/

def IsSomewhereCond (S : Finset ℕ) (D k_out E_inv : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ (G : Finset ℕ) (ρ : ℕ → Fin D),
    G ⊆ S ∧
    E_inv * (S \ G).card ≤ S.card ∧
    ∀ (j : Fin D) (z : ℕ),
      2 ^ k_out * (G.filter fun x => ρ x = j ∧ f x j.val = z).card ≤
        (G.filter fun x => ρ x = j).card

lemma card_preimage_le_of_minEntropy {β : Type*} [DecidableEq β]
    (T : Finset ℕ) (π : ℕ → β) (E_y : Finset β) (K : ℕ)
    (hmin : ∀ y, K * (T.filter fun x => π x = y).card ≤ T.card) :
    K * (T.filter fun x => π x ∈ E_y).card ≤ E_y.card * T.card := by
  have hpart : (T.filter fun x => π x ∈ E_y).card =
      ∑ y ∈ E_y, (T.filter fun x => π x = y).card := by
    have heq : (T.filter fun x => π x ∈ E_y) =
        E_y.biUnion (fun y => T.filter fun x => π x = y) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hx, hmem⟩; exact ⟨π x, hmem, hx, rfl⟩
      · rintro ⟨y, hy, hx, rfl⟩; exact ⟨hx, hy⟩
    rw [heq, Finset.card_biUnion]
    intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [hpart, Finset.mul_sum]
  calc ∑ y ∈ E_y, K * (T.filter fun x => π x = y).card
      ≤ ∑ _y ∈ E_y, T.card := Finset.sum_le_sum fun y _ => hmin y
    _ = E_y.card * T.card := by simp

theorem isSomewhereCond_comp
    {S : Finset ℕ} {D₁ D₂ L₁ k₁ k₂ E₁ E₂ E_comb : ℕ}
    {f₁ : ℕ → ℕ → ℕ} {f₂ : ℕ → ℕ → ℕ}
    (hD₁ : 0 < D₁) (_hD₂ : 0 < D₂)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hE : E_comb * (E₁ + E₂) ≤ E₁ * E₂)
    (hf₁_lt : ∀ x ∈ S, ∀ j < D₁, f₁ x j < 2 ^ L₁)
    (hf₁ : IsSomewhereCond S D₁ k₁ E₁ f₁)
    (hf₂ : ∀ (T : Finset ℕ) (π : ℕ → ℕ),
      (∀ x ∈ T, π x < 2 ^ L₁) →
      (∀ y, 2 ^ k₁ * (T.filter fun x => π x = y).card ≤ T.card) →
      IsSomewhereCond T D₂ k₂ E₂ (fun x j₂ => f₂ (π x) j₂)) :
    IsSomewhereCond S (D₁ * D₂) k₂ E_comb (fun x j => f₂ (f₁ x (j % D₁)) (j / D₁)) := by
  classical
  obtain ⟨G₁, ρ₁, hG₁_sub, hG₁_err, hG₁_min⟩ := hf₁
  let P₁ : Fin D₁ → Finset ℕ := fun j₁ => G₁.filter fun x => ρ₁ x = j₁
  have hstep2 : ∀ j₁ : Fin D₁,
      ∃ (G₂ : Finset ℕ) (ρ₂ : ℕ → Fin D₂),
        G₂ ⊆ P₁ j₁ ∧
        E₂ * ((P₁ j₁) \ G₂).card ≤ (P₁ j₁).card ∧
        ∀ (j₂ : Fin D₂) (z : ℕ),
          2 ^ k₂ * (G₂.filter fun x => ρ₂ x = j₂ ∧ f₂ (f₁ x j₁.val) j₂.val = z).card ≤
            (G₂.filter fun x => ρ₂ x = j₂).card := by
    intro j₁
    apply hf₂ (P₁ j₁) (fun x => f₁ x j₁.val)
    · intro x hx
      exact hf₁_lt x (hG₁_sub (Finset.mem_filter.mp hx).1) j₁.val j₁.isLt
    · intro y
      have hfil : ((P₁ j₁).filter fun x => f₁ x j₁.val = y) =
          (G₁.filter fun x => ρ₁ x = j₁ ∧ f₁ x j₁.val = y) := by
        ext x; simp [P₁, and_assoc]
      rw [hfil]
      exact hG₁_min j₁ y
  choose G₂ ρ₂ hG₂_sub hG₂_err hG₂_min using hstep2
  let G : Finset ℕ := Finset.univ.biUnion G₂
  let ρ : ℕ → Fin (D₁ * D₂) := fun x =>
    ⟨(ρ₁ x).val + D₁ * (ρ₂ (ρ₁ x) x).val, by
      have h1 := (ρ₁ x).isLt
      have h2 := (ρ₂ (ρ₁ x) x).isLt
      have hle : (ρ₂ (ρ₁ x) x).val + 1 ≤ D₂ := h2
      calc (ρ₁ x).val + D₁ * (ρ₂ (ρ₁ x) x).val
          < D₁ + D₁ * (ρ₂ (ρ₁ x) x).val := by omega
        _ = D₁ * ((ρ₂ (ρ₁ x) x).val + 1) := by ring
        _ ≤ D₁ * D₂ := Nat.mul_le_mul_left D₁ hle⟩
  have hG_sub_G₁ : G ⊆ G₁ := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j₁, _, hxj⟩
    exact (Finset.mem_filter.mp (hG₂_sub j₁ hxj)).1
  have hG_sub : G ⊆ S := Finset.Subset.trans hG_sub_G₁ hG₁_sub
  have hP₁_disj : ((Finset.univ : Finset (Fin D₁)) : Set (Fin D₁)).PairwiseDisjoint P₁ := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2)
  have hSdiff_sub : S \ G ⊆ (S \ G₁) ∪ Finset.univ.biUnion (fun j₁ => P₁ j₁ \ G₂ j₁) := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxG⟩
    by_cases hxG₁ : x ∈ G₁
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨ρ₁ x, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxG₁, rfl⟩, ?_⟩⟩
      intro hmem
      exact hxG (Finset.mem_biUnion.mpr ⟨ρ₁ x, Finset.mem_univ _, hmem⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxS, hxG₁⟩)
  have hSdiff_le : (S \ G).card ≤ (S \ G₁).card + ∑ j₁ : Fin D₁, (P₁ j₁ \ G₂ j₁).card := by
    calc (S \ G).card
        ≤ ((S \ G₁) ∪ Finset.univ.biUnion (fun j₁ => P₁ j₁ \ G₂ j₁)).card := Finset.card_le_card hSdiff_sub
      _ ≤ (S \ G₁).card + (Finset.univ.biUnion (fun j₁ => P₁ j₁ \ G₂ j₁)).card := Finset.card_union_le _ _
      _ ≤ (S \ G₁).card + ∑ j₁ : Fin D₁, (P₁ j₁ \ G₂ j₁).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  have hsum_P₁ : ∑ j₁ : Fin D₁, (P₁ j₁).card ≤ S.card := by
    rw [← Finset.card_biUnion hP₁_disj]
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j₁, _, hxj⟩
    exact hG₁_sub (Finset.mem_filter.mp hxj).1
  have hmul_err : E₁ * E₂ * (S \ G).card ≤ (E₁ + E₂) * S.card := by
    calc E₁ * E₂ * (S \ G).card
        ≤ E₁ * E₂ * ((S \ G₁).card + ∑ j₁ : Fin D₁, (P₁ j₁ \ G₂ j₁).card) :=
          Nat.mul_le_mul_left _ hSdiff_le
      _ = E₂ * (E₁ * (S \ G₁).card) + E₁ * ∑ j₁ : Fin D₁, E₂ * (P₁ j₁ \ G₂ j₁).card := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun j₁ _ => by ring
      _ ≤ E₂ * S.card + E₁ * ∑ j₁ : Fin D₁, (P₁ j₁).card :=
          Nat.add_le_add (Nat.mul_le_mul_left E₂ hG₁_err)
            (Nat.mul_le_mul_left E₁ (Finset.sum_le_sum fun j₁ _ => hG₂_err j₁))
      _ ≤ E₂ * S.card + E₁ * S.card :=
          Nat.add_le_add_left (Nat.mul_le_mul_left E₁ hsum_P₁) _
      _ = (E₁ + E₂) * S.card := by ring
  have herr_final : E_comb * (S \ G).card ≤ S.card := by
    have hpos : 0 < E₁ * E₂ := Nat.mul_pos hE₁ hE₂
    have h1 : E₁ * E₂ * (E_comb * (S \ G).card) ≤ E₁ * E₂ * S.card := by
      calc E₁ * E₂ * (E_comb * (S \ G).card)
          = E_comb * (E₁ * E₂ * (S \ G).card) := by ring
        _ ≤ E_comb * ((E₁ + E₂) * S.card) := Nat.mul_le_mul_left E_comb hmul_err
        _ = (E_comb * (E₁ + E₂)) * S.card := by ring
        _ ≤ (E₁ * E₂) * S.card := Nat.mul_le_mul_right S.card hE
    exact Nat.le_of_mul_le_mul_left h1 hpos
  refine ⟨G, ρ, hG_sub, herr_final, ?_⟩
  intro j z
  let j₁ : Fin D₁ := ⟨j.val % D₁, Nat.mod_lt _ hD₁⟩
  let j₂ : Fin D₂ := ⟨j.val / D₁, Nat.div_lt_of_lt_mul j.isLt⟩
  have hpiece : (G.filter fun x => ρ x = j) = ((G₂ j₁).filter fun x => ρ₂ j₁ x = j₂) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxG, hρ⟩
      rcases Finset.mem_biUnion.mp hxG with ⟨i₁, _, hxi⟩
      have hρ₁ : ρ₁ x = i₁ := (Finset.mem_filter.mp (hG₂_sub i₁ hxi)).2
      have hval : (ρ₁ x).val + D₁ * (ρ₂ (ρ₁ x) x).val = j.val := congrArg Fin.val hρ
      have hmod : (ρ₁ x).val = j.val % D₁ := by
        rw [← hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ρ₁ x).isLt]
      have hdiv : (ρ₂ (ρ₁ x) x).val = j.val / D₁ := by
        rw [← hval, Nat.add_mul_div_left _ _ hD₁, Nat.div_eq_of_lt (ρ₁ x).isLt, zero_add]
      have hi₁ : i₁ = j₁ := Fin.ext (by rw [← hρ₁, hmod])
      subst hi₁
      refine ⟨hxi, Fin.ext ?_⟩
      simpa only [hρ₁] using hdiv
    · rintro ⟨hxi, hρ₂⟩
      refine ⟨Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, hxi⟩, Fin.ext ?_⟩
      have hρ₁ : ρ₁ x = j₁ := (Finset.mem_filter.mp (hG₂_sub j₁ hxi)).2
      simp only [ρ, hρ₁, hρ₂, j₁, j₂]
      exact Nat.mod_add_div j.val D₁
  have hpiece_z : (G.filter fun x => ρ x = j ∧ f₂ (f₁ x (j.val % D₁)) (j.val / D₁) = z) =
      ((G₂ j₁).filter fun x => ρ₂ j₁ x = j₂ ∧ f₂ (f₁ x j₁.val) j₂.val = z) := by
    have h1 : (G.filter fun x => ρ x = j ∧ f₂ (f₁ x (j.val % D₁)) (j.val / D₁) = z) =
        ((G.filter fun x => ρ x = j).filter fun x => f₂ (f₁ x j₁.val) j₂.val = z) := by
      ext x; simp [j₁, j₂, and_assoc]
    have h2 : ((G₂ j₁).filter fun x => ρ₂ j₁ x = j₂ ∧ f₂ (f₁ x j₁.val) j₂.val = z) =
        (((G₂ j₁).filter fun x => ρ₂ j₁ x = j₂).filter fun x => f₂ (f₁ x j₁.val) j₂.val = z) := by
      ext x; simp [and_assoc]
    rw [h1, hpiece, ← h2]
  rw [hpiece, hpiece_z]
  exact hG₂_min j₁ j₂ z

lemma isSomewhereCond_congr {S : Finset ℕ} {D k E : ℕ} {f g : ℕ → ℕ → ℕ}
    (hfg : ∀ x j, f x j = g x j) (h : IsSomewhereCond S D k E f) :
    IsSomewhereCond S D k E g := by
  obtain ⟨G, ρ, hsub, herr, hmin⟩ := h
  refine ⟨G, ρ, hsub, herr, fun j z => ?_⟩
  have hfil : (G.filter fun x => ρ x = j ∧ g x j.val = z) =
      (G.filter fun x => ρ x = j ∧ f x j.val = z) := by
    ext x; simp [hfg]
  rw [hfil]
  exact hmin j z

lemma isSomewhereCond_mono {S : Finset ℕ} {D k₁ k₂ E₁ E₂ : ℕ} {f : ℕ → ℕ → ℕ}
    (hk : k₂ ≤ k₁) (hE : E₂ ≤ E₁) (h : IsSomewhereCond S D k₁ E₁ f) :
    IsSomewhereCond S D k₂ E₂ f := by
  obtain ⟨G, ρ, hsub, herr, hmin⟩ := h
  refine ⟨G, ρ, hsub, le_trans (Nat.mul_le_mul_right _ hE) herr, fun j z => ?_⟩
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)) (hmin j z)

/- ## Section 2: Explicit `ℕ` Functions `zucStep1`, `zucStep2`, `zucIter1`, `zucIter2` -/

def safeASPrime (L_blk : ℕ) : ℕ :=
  if 60 ≤ L_blk then LeafDAS.chooseASPrime L_blk else 1

lemma safeASPrime_le (L_blk : ℕ) : safeASPrime L_blk ≤ max L_blk 1 := by
  unfold safeASPrime
  split_ifs with h
  · exact le_trans (LeafDAS.chooseASPrime_le L_blk) (le_max_left _ _)
  · exact le_max_right _ _

lemma safeASPrime_pow_le (L_blk : ℕ) : safeASPrime L_blk ^ safeASPrime L_blk ≤ 2 ^ L_blk := by
  unfold safeASPrime
  split_ifs with h
  · exact (LeafDAS.chooseASPrime_spec h).2.2.2.2
  · simp only [pow_one]; exact Nat.one_le_pow _ _ (by decide)

def stepBlockBits (t L : ℕ) : ℕ :=
  let p := safeASPrime (L / t)
  (p ^ p).size - 1

lemma stepBlockBits_le (t L : ℕ) : stepBlockBits t L ≤ L / t := by
  unfold stepBlockBits
  dsimp only
  have hpp := safeASPrime_pow_le (L / t)
  have hlt := lt_of_le_of_lt hpp (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (L / t)))
  have hsize : (safeASPrime (L / t) ^ safeASPrime (L / t)).size ≤ L / t + 1 := Nat.size_le.mpr hlt
  exact Nat.sub_le_of_le_add hsize

lemma stepBlockBits_spec {t L : ℕ} (ht : 1 ≤ t) (hL : 60 * t ≤ L) :
    let p := safeASPrime (L / t)
    let b := stepBlockBits t L
    p.Prime ∧ 5 ≤ p ∧ p < L / t ∧
    2 ^ b ≤ p ^ p ∧ p ^ p < 2 ^ (b + 1) ∧
    (L / t) / 3 ≤ b ∧ b ≤ L / t := by
  have hLblk : 60 ≤ L / t := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < t)]
    exact hL
  have hsp := LeafDAS.chooseASPrime_spec hLblk
  have hp_eq : safeASPrime (L / t) = LeafDAS.chooseASPrime (L / t) := by
    unfold safeASPrime; rw [if_pos hLblk]
  dsimp only [stepBlockBits]
  rw [hp_eq]
  set p := LeafDAS.chooseASPrime (L / t)
  have hpp_pos : 0 < p ^ p := Nat.pow_pos (by omega)
  have hsize_pos : 0 < (p ^ p).size := Nat.size_pos.mpr hpp_pos
  have hlt : p ^ p < 2 ^ (p ^ p).size := Nat.lt_size_self _
  have hle : 2 ^ ((p ^ p).size - 1) ≤ p ^ p :=
    Nat.lt_size.mp (by omega)
  have hsub_add : (p ^ p).size - 1 + 1 = (p ^ p).size := by omega
  have hb_lb : (L / t) / 3 ≤ (p ^ p).size - 1 := by
    by_contra hlt_b
    have h1 : (p ^ p).size ≤ (L / t) / 3 := by omega
    have h2 : p ^ p < 2 ^ ((L / t) / 3) :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) h1)
    omega
  have hb_ub : (p ^ p).size - 1 ≤ L / t := by
    by_contra hgt_b
    have h1 : L / t + 1 ≤ (p ^ p).size - 1 := by omega
    have h2 : 2 ^ (L / t + 1) ≤ p ^ p := le_trans (Nat.pow_le_pow_right (by decide) h1) hle
    have h3 : 2 ^ (L / t) < 2 ^ (L / t + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hle, by rwa [hsub_add], hb_lb, hb_ub⟩

/-- Disjoint `k_blk`-tuple block extraction: extracts `k_blk * b` bits at index `r < m`. -/
def sliceTuple (k_blk b m y r : ℕ) : ℕ :=
  let r' := if r < m then r else 0
  (y / 2 ^ (k_blk * r' * b)) % 2 ^ (k_blk * b)

/-- `C₁` applied to a packed `2 * b`-bit pair `w = a + c * 2^b`. -/
def c1OnPair (p b w bit : ℕ) : ℕ :=
  let a := w % 2 ^ b
  let c := (w / 2 ^ b) % 2 ^ b
  if bit = 0 then a
  else if bit = 1 then c
  else if bit = 2 then LeafDAS.asAdd p a c
  else LeafDAS.asMul p a c

/-- `C₂` applied to a packed `3 * b`-bit triple `w = a + b0 * 2^b + c * 2^(2*b)`. -/
def c2OnTriple (p b w bit : ℕ) : ℕ :=
  let a := w % 2 ^ b
  let b0 := (w / 2 ^ b) % 2 ^ b
  let c := (w / 2 ^ (2 * b)) % 2 ^ b
  if bit = 0 then b0 + LeafDAS.asAdd p (LeafDAS.asMul p a b0) c * 2 ^ (b + 1)
  else a + c * 2 ^ (b + 1)

def zucStep1OutLen (t L : ℕ) : ℕ := stepBlockBits t L + 1

def zucStep1Val (t L x j : ℕ) : ℕ :=
  let p := safeASPrime (L / t)
  let b := stepBlockBits t L
  let m := if b = 0 then 0 else L / (2 * b)
  c1OnPair p b (sliceTuple 2 b m x (j % (3 * t))) (j / (3 * t))

def zucStep2OutLen (t L : ℕ) : ℕ := 2 * (stepBlockBits t L + 1)

def zucStep2Val (t L x j : ℕ) : ℕ :=
  let p := safeASPrime (L / t)
  let b := stepBlockBits t L
  let m := if b = 0 then 0 else L / (3 * b)
  c2OnTriple p b (sliceTuple 3 b m x (j % (4 * t))) (j / (4 * t))

lemma c1OnPair_lt {p b : ℕ} (hp_pos : 0 < p) (hpp_lt : p ^ p < 2 ^ (b + 1)) (w bit : ℕ) :
    c1OnPair p b w bit < 2 ^ (b + 1) := by
  have h2b_lt : 2 ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold c1OnPair
  dsimp only
  split_ifs
  · exact lt_trans (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_lt
  · exact lt_trans (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_lt
  · exact lt_trans (LeafDAS.asAdd_lt hp_pos _ _) hpp_lt
  · exact lt_trans (LeafDAS.asMul_lt hp_pos _ _) hpp_lt

lemma zucStep1Val_lt {t L : ℕ} (ht : 1 ≤ t) (hL : 60 * t ≤ L) (x j : ℕ) :
    zucStep1Val t L x j < 2 ^ zucStep1OutLen t L := by
  have hspec := stepBlockBits_spec ht hL
  exact c1OnPair_lt hspec.1.pos hspec.2.2.2.2.1 _ _

lemma c2OnTriple_lt {p b : ℕ} (hp_pos : 0 < p) (hpp_lt : p ^ p < 2 ^ (b + 1)) (w bit : ℕ) :
    c2OnTriple p b w bit < 2 ^ (2 * (b + 1)) := by
  have h2b_lt : 2 ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpack : ∀ u v : ℕ, u < 2 ^ (b + 1) → v < 2 ^ (b + 1) →
      u + v * 2 ^ (b + 1) < 2 ^ (2 * (b + 1)) := by
    intro u v hu hv
    have hv' : v + 1 ≤ 2 ^ (b + 1) := hv
    calc u + v * 2 ^ (b + 1)
        < 2 ^ (b + 1) + v * 2 ^ (b + 1) := by omega
      _ = (v + 1) * 2 ^ (b + 1) := by ring
      _ ≤ 2 ^ (b + 1) * 2 ^ (b + 1) := Nat.mul_le_mul_right _ hv'
      _ = 2 ^ (2 * (b + 1)) := by rw [← pow_add, two_mul]
  unfold c2OnTriple
  dsimp only
  split_ifs
  · exact hpack _ _
      (lt_trans (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_lt)
      (lt_trans (LeafDAS.asAdd_lt hp_pos _ _) hpp_lt)
  · exact hpack _ _
      (lt_trans (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_lt)
      (lt_trans (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_lt)

lemma zucStep2Val_lt {t L : ℕ} (ht : 1 ≤ t) (hL : 60 * t ≤ L) (x j : ℕ) :
    zucStep2Val t L x j < 2 ^ zucStep2OutLen t L := by
  have hspec := stepBlockBits_spec ht hL
  exact c2OnTriple_lt hspec.1.pos hspec.2.2.2.2.1 _ _

/- ## Section 3: Disjoint Block Slicing Soundness (Shared by Step 1 & Step 2) -/

lemma slice_blocks_inj {k_blk m b L : ℕ} :
    ∀ x < 2 ^ L, ∀ y < 2 ^ L,
      (∀ r : Fin m, (x / 2 ^ (k_blk * r.val * b)) % 2 ^ (k_blk * b) =
                    (y / 2 ^ (k_blk * r.val * b)) % 2 ^ (k_blk * b)) →
      x / 2 ^ (k_blk * m * b) = y / 2 ^ (k_blk * m * b) →
      x = y := by
  intro x _ y _ hblks hrem
  suffices hmod : ∀ n : ℕ, n ≤ m →
      (∀ r : Fin m, r.val < n →
        (x / 2 ^ (k_blk * r.val * b)) % 2 ^ (k_blk * b) =
        (y / 2 ^ (k_blk * r.val * b)) % 2 ^ (k_blk * b)) →
      x % 2 ^ (k_blk * n * b) = y % 2 ^ (k_blk * n * b) by
    have hm := hmod m le_rfl (fun r _ => hblks r)
    rw [← Nat.mod_add_div x (2 ^ (k_blk * m * b)), ← Nat.mod_add_div y (2 ^ (k_blk * m * b)), hm, hrem]
  intro n
  induction n with
  | zero => intro _ _; simp only [mul_zero, zero_mul, pow_zero, Nat.mod_one]
  | succ n ih =>
    intro hn hprev
    have hlow := ih (by omega) (fun r hr => hprev r (by omega))
    have htop := hprev ⟨n, hn⟩ (Nat.lt_succ_self n)
    have hexp : k_blk * (n + 1) * b = k_blk * n * b + k_blk * b := by ring
    rw [hexp, pow_add]
    set A := 2 ^ (k_blk * n * b)
    set B := 2 ^ (k_blk * b)
    have hdecomp : ∀ z : ℕ, z % (A * B) = z % A + A * ((z / A) % B) := by
      intro z
      have h1 : z = z % A + A * (z / A) := (Nat.mod_add_div z A).symm
      have h2 : z / A = (z / A) % B + B * (z / A / B) := (Nat.mod_add_div (z / A) B).symm
      have h3 : z = (z % A + A * ((z / A) % B)) + (A * B) * (z / A / B) := by
        calc z = z % A + A * ((z / A) % B + B * (z / A / B)) := by rw [← h2]; exact h1
          _ = (z % A + A * ((z / A) % B)) + (A * B) * (z / A / B) := by ring
      have hlt : z % A + A * ((z / A) % B) < A * B := by
        have hA : 0 < A := Nat.pow_pos (by decide)
        have hB : 0 < B := Nat.pow_pos (by decide)
        have hlt1 : z % A < A := Nat.mod_lt z hA
        have hlt2 : (z / A) % B + 1 ≤ B := Nat.mod_lt (z / A) hB
        calc z % A + A * ((z / A) % B) < A + A * ((z / A) % B) := by omega
          _ = A * ((z / A) % B + 1) := by ring
          _ ≤ A * B := Nat.mul_le_mul_left A hlt2
      conv_lhs => rw [h3]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hdecomp x, hdecomp y, hlow, htop]

/-- Generic disjoint-tuple slicing soundness:
Extracts `m` disjoint `(k_blk * b)`-bit tuples from a `k_in`-source on `range (2^L)`.
If `m * k_tup + (L - k_blk * m * b) + b ≤ k_in`, `0 < m ≤ D_row`, `e₁ ≤ b`, and `2 ^ e_err * (1 + m) ≤ 2 ^ e₁`,
then `sliceTuple k_blk b m` is a `(D_row, k_tup - e₁, 2 ^ e_err)`-somewhere condenser! -/
theorem sliceTuple_sound {k_blk b m D_row L k_in k_tup e₁ e_err : ℕ}
    (hm_pos : 0 < m) (hm_le : m ≤ D_row)
    (hfit : k_blk * m * b ≤ L)
    (hexp : m * k_tup + (L - k_blk * m * b) + b ≤ k_in)
    (he₁ : e₁ ≤ b) (herr : 2 ^ e_err * (1 + m) ≤ 2 ^ e₁)
    (T : Finset ℕ) (π : ℕ → ℕ)
    (hπ_lt : ∀ x ∈ T, π x < 2 ^ L)
    (hπ_min : ∀ y, 2 ^ k_in * (T.filter fun x => π x = y).card ≤ T.card) :
    IsSomewhereCond T D_row (k_tup - e₁) (2 ^ e_err)
      (fun x r => sliceTuple k_blk b m (π x) r) := by
  classical
  let f : Fin m → ℕ → ℕ := fun r x => sliceTuple k_blk b m (π x) r.val
  let M := 2 ^ k_tup
  let H : Fin m → Finset ℕ := fun r => LeafDZuc.heavySet T (f r) M
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  have hH_le : ∀ r : Fin m, (H r).card ≤ M :=
    fun r => le_of_lt (LeafDZuc.card_heavySet_lt T (f r) hM_pos)
  let E_y : Finset ℕ := (Finset.range (2 ^ L)).filter fun y =>
    ∀ r : Fin m, sliceTuple k_blk b m y r.val ∈ H r
  have hEy_le : E_y.card ≤ 2 ^ (m * k_tup + (L - k_blk * m * b)) := by
    have hrem : ∀ y ∈ Finset.range (2 ^ L),
        y / 2 ^ (k_blk * m * b) ∈ Finset.range (2 ^ (L - k_blk * m * b)) := by
      intro y hy
      rw [Finset.mem_range] at hy ⊢
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2)), ← pow_add,
          Nat.sub_add_cancel hfit]
      exact hy
    have hinj : ∀ y₁ ∈ Finset.range (2 ^ L), ∀ y₂ ∈ Finset.range (2 ^ L),
        (∀ r : Fin m, sliceTuple k_blk b m y₁ r.val = sliceTuple k_blk b m y₂ r.val) →
        y₁ / 2 ^ (k_blk * m * b) = y₂ / 2 ^ (k_blk * m * b) → y₁ = y₂ := by
      intro y₁ hy₁ y₂ hy₂ hblks hrem_eq
      apply slice_blocks_inj y₁ (Finset.mem_range.mp hy₁) y₂ (Finset.mem_range.mp hy₂)
      · intro r
        have h := hblks r
        simpa only [sliceTuple, r.isLt, ↓reduceIte] using h
      · exact hrem_eq
    have hdisj := LeafDZuc.disjoint_slice_bad_le (Finset.range (2 ^ L))
      (fun r y => sliceTuple k_blk b m y r.val) (fun y => y / 2 ^ (k_blk * m * b))
      H (Finset.range (2 ^ (L - k_blk * m * b))) hH_le hrem hinj
    rw [Finset.card_range] at hdisj
    calc E_y.card ≤ M ^ m * 2 ^ (L - k_blk * m * b) := hdisj
      _ = 2 ^ (m * k_tup + (L - k_blk * m * b)) := by
          simp only [M, ← pow_mul, mul_comm k_tup m, pow_add]
  -- Pull back to `T` via `card_preimage_le_of_minEntropy`
  have hbad_sub : (T.filter fun x => ∀ r : Fin m, f r x ∈ H r) ⊆
      (T.filter fun x => π x ∈ E_y) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxT, hhall⟩
    exact Finset.mem_filter.mpr ⟨hxT, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hπ_lt x hxT), hhall⟩⟩
  have hbad_card : (T.filter fun x => ∀ r : Fin m, f r x ∈ H r).card ≤ T.card / 2 ^ b := by
    have h1 := card_preimage_le_of_minEntropy T π E_y (2 ^ k_in) hπ_min
    have h2 : 2 ^ k_in * (T.filter fun x => ∀ r : Fin m, f r x ∈ H r).card ≤
        2 ^ (m * k_tup + (L - k_blk * m * b)) * T.card :=
      le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hbad_sub))
        (le_trans h1 (Nat.mul_le_mul_right _ hEy_le))
    have h3 : 2 ^ (m * k_tup + (L - k_blk * m * b)) * (2 ^ b * (T.filter fun x => ∀ r : Fin m, f r x ∈ H r).card) ≤
        2 ^ (m * k_tup + (L - k_blk * m * b)) * T.card := by
      have hpow : 2 ^ (m * k_tup + (L - k_blk * m * b)) * 2 ^ b ≤ 2 ^ k_in := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hexp
      calc 2 ^ (m * k_tup + (L - k_blk * m * b)) * (2 ^ b * (T.filter fun x => ∀ r : Fin m, f r x ∈ H r).card)
          = (2 ^ (m * k_tup + (L - k_blk * m * b)) * 2 ^ b) * (T.filter fun x => ∀ r : Fin m, f r x ∈ H r).card := by ring
        _ ≤ 2 ^ k_in * (T.filter fun x => ∀ r : Fin m, f r x ∈ H r).card := Nat.mul_le_mul_right _ hpow
        _ ≤ 2 ^ (m * k_tup + (L - k_blk * m * b)) * T.card := h2
    have h4 : 2 ^ b * (T.filter fun x => ∀ r : Fin m, f r x ∈ H r).card ≤ T.card :=
      Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by decide))
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
    rwa [mul_comm]
  obtain ⟨G, ρ_m, hG_sub, hG_err, hG_min⟩ :=
    LeafDZuc.heavy_peeling hm_pos T f M (2 ^ e₁) (T.card / 2 ^ b) hbad_card
  -- Embed `ρ_m : ℕ → Fin m` into `Fin D_row`
  let ρ : ℕ → Fin D_row := fun x => ⟨(ρ_m x).val, lt_of_lt_of_le (ρ_m x).isLt hm_le⟩
  refine ⟨G, ρ, hG_sub, ?_, ?_⟩
  · -- Error bound: `2 ^ e_err * (T \ G).card ≤ T.card`
    have hstep1 : 2 ^ e₁ * (T \ G).card ≤ (1 + m) * T.card := by
      have hdiv_le : 2 ^ e₁ * (T.card / 2 ^ b) ≤ T.card := by
        calc 2 ^ e₁ * (T.card / 2 ^ b) ≤ 2 ^ b * (T.card / 2 ^ b) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he₁)
          _ ≤ T.card := Nat.mul_div_le T.card (2 ^ b)
      calc 2 ^ e₁ * (T \ G).card ≤ 2 ^ e₁ * (T.card / 2 ^ b) + m * T.card := hG_err
        _ ≤ T.card + m * T.card := Nat.add_le_add_right hdiv_le _
        _ = (1 + m) * T.card := by ring
    have hstep2 : 2 ^ e₁ * (2 ^ e_err * (T \ G).card) ≤ 2 ^ e₁ * T.card := by
      calc 2 ^ e₁ * (2 ^ e_err * (T \ G).card)
          = 2 ^ e_err * (2 ^ e₁ * (T \ G).card) := by ring
        _ ≤ 2 ^ e_err * ((1 + m) * T.card) := Nat.mul_le_mul_left _ hstep1
        _ = (2 ^ e_err * (1 + m)) * T.card := by ring
        _ ≤ 2 ^ e₁ * T.card := Nat.mul_le_mul_right _ herr
    exact Nat.le_of_mul_le_mul_left hstep2 (Nat.pow_pos (by decide))
  · -- Min-entropy bound on each piece
    intro j z
    by_cases hjm : j.val < m
    · let j' : Fin m := ⟨j.val, hjm⟩
      have hfil1 : (G.filter fun x => ρ x = j) = (G.filter fun x => ρ_m x = j') := by
        ext x; simp [ρ, j', Fin.ext_iff]
      have hfil2 : (G.filter fun x => ρ x = j ∧ sliceTuple k_blk b m (π x) j.val = z) =
          (G.filter fun x => ρ_m x = j' ∧ f j' x = z) := by
        ext x; simp [ρ, j', f, Fin.ext_iff]
      rw [hfil1, hfil2]
      by_cases hle : e₁ ≤ k_tup
      · have hmin := hG_min j' z
        dsimp only [M] at hmin
        have hpow : 2 ^ k_tup = 2 ^ e₁ * 2 ^ (k_tup - e₁) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [hpow, mul_assoc] at hmin
        exact Nat.le_of_mul_le_mul_left hmin (Nat.pow_pos (by decide))
      · have : k_tup - e₁ = 0 := by omega
        rw [this, pow_zero, one_mul]
        exact Finset.card_le_card (fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hxG, hρ, _⟩
          exact Finset.mem_filter.mpr ⟨hxG, hρ⟩)
    · have hemp : (G.filter fun x => ρ x = j ∧ sliceTuple k_blk b m (π x) j.val = z) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ ⟨hρ, _⟩
        have hval : (ρ_m x).val = j.val := congrArg Fin.val hρ
        exact hjm (hval ▸ (ρ_m x).isLt)
      rw [hemp, Finset.card_empty, mul_zero]
      exact Nat.zero_le _

/- ## Section 4: `c1OnPair` & `c2OnTriple` Soundness -/

/-- Soundness of `c1OnPair` on a `2*b`-bit pair source with min-entropy `k_pair'`. -/
theorem c1OnPair_sound {p b k_pair' k_M k_E e_half : ℕ}
    [Fact p.Prime]
    (h2b_le_pp : 2 ^ b ≤ p ^ p)
    (hkE_le : k_E + e_half + 4 ≤ k_pair')
    (he_half : 4 ≤ e_half)
    (hc0 : 24 * 2 ^ k_M < 2 ^ k_E)
    (hc1 : 2 ^ 33 * p * (2 ^ k_M) ^ 25 < (2 ^ k_E) ^ 13)
    (hc2 : 2 ^ 375 * (2 ^ k_M) ^ 287 < (2 ^ k_E) ^ 143 * p ^ p)
    (hc3 : 2 ^ 1523 * (2 ^ k_M) ^ 1201 < (2 ^ k_E) ^ 601)
    (T : Finset ℕ) (π : ℕ → ℕ)
    (hπ_lt : ∀ x ∈ T, π x < 2 ^ (2 * b))
    (hπ_min : ∀ w, 2 ^ k_pair' * (T.filter fun x => π x = w).card ≤ T.card) :
    IsSomewhereCond T 4 (k_M - e_half) (2 ^ (e_half - 3))
      (fun x bit => c1OnPair p b (π x) bit) := by
  classical
  let f : Fin 4 → ℕ → ℕ := fun bit x => c1OnPair p b (π x) bit.val
  let M := 2 ^ k_M
  let H : Fin 4 → Finset ℕ := fun bit => LeafDZuc.heavySet T (f bit) M
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  have hH_le : ∀ bit : Fin 4, (H bit).card ≤ M :=
    fun bit => le_of_lt (LeafDZuc.card_heavySet_lt T (f bit) hM_pos)
  let HF : Fin 4 → Finset (LeafDAS.ASField p) := fun bit => (H bit).image (LeafDAS.asOfNat p)
  have hHF_le : ∀ bit : Fin 4, (HF bit).card ≤ M :=
    fun bit => le_trans Finset.card_image_le (hH_le bit)
  -- Map bad pairs `w < 2^(2*b)` injectively into `ASField p × ASField p`
  let E_w : Finset ℕ := (Finset.range (2 ^ (2 * b))).filter fun w =>
    ∀ bit : Fin 4, c1OnPair p b w bit.val ∈ H bit
  let E_F : Finset (LeafDAS.ASField p × LeafDAS.ASField p) :=
    (HF 0 ×ˢ HF 1).filter fun e => e.1 + e.2 ∈ HF 2 ∧ e.1 * e.2 ∈ HF 3
  have hEw_le_EF : E_w.card ≤ E_F.card := by
    apply Finset.card_le_card_of_injOn
      (fun w => (LeafDAS.asOfNat p (w % 2 ^ b), LeafDAS.asOfNat p ((w / 2 ^ b) % 2 ^ b)))
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, hall⟩
      have h0 : w % 2 ^ b ∈ H 0 := by simpa [c1OnPair] using hall ⟨0, by decide⟩
      have h1 : (w / 2 ^ b) % 2 ^ b ∈ H 1 := by simpa [c1OnPair] using hall ⟨1, by decide⟩
      have h2 : LeafDAS.asAdd p (w % 2 ^ b) ((w / 2 ^ b) % 2 ^ b) ∈ H 2 := by
        simpa [c1OnPair] using hall ⟨2, by decide⟩
      have h3 : LeafDAS.asMul p (w % 2 ^ b) ((w / 2 ^ b) % 2 ^ b) ∈ H 3 := by
        simpa [c1OnPair] using hall ⟨3, by decide⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ h0, Finset.mem_image_of_mem _ h1⟩, ?_, ?_⟩
      · rw [← LeafDAS.asOfNat_asAdd]; exact Finset.mem_image_of_mem _ h2
      · rw [← LeafDAS.asOfNat_asMul]; exact Finset.mem_image_of_mem _ h3
    · intro w₁ hw₁ w₂ hw₂ heq
      have hlt₁ : w₁ < 2 ^ (2 * b) := Finset.mem_range.mp (Finset.mem_filter.mp hw₁).1
      have hlt₂ : w₂ < 2 ^ (2 * b) := Finset.mem_range.mp (Finset.mem_filter.mp hw₂).1
      have ha₁ : w₁ % 2 ^ b < p ^ p := lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_le_pp
      have ha₂ : w₂ % 2 ^ b < p ^ p := lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_le_pp
      have hc₁ : (w₁ / 2 ^ b) % 2 ^ b < p ^ p := lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_le_pp
      have hc₂ : (w₂ / 2 ^ b) % 2 ^ b < p ^ p := lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_le_pp
      have hmod : w₁ % 2 ^ b = w₂ % 2 ^ b := by
        have h := congrArg (LeafDAS.asToNat p ∘ Prod.fst) heq
        simpa only [Function.comp_apply, LeafDAS.asToNat_asOfNat p ha₁, LeafDAS.asToNat_asOfNat p ha₂] using h
      have hdiv_mod : (w₁ / 2 ^ b) % 2 ^ b = (w₂ / 2 ^ b) % 2 ^ b := by
        have h := congrArg (LeafDAS.asToNat p ∘ Prod.snd) heq
        simpa only [Function.comp_apply, LeafDAS.asToNat_asOfNat p hc₁, LeafDAS.asToNat_asOfNat p hc₂] using h
      have hdiv₁ : w₁ / 2 ^ b < 2 ^ b := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← pow_add, ← two_mul]; exact hlt₁
      have hdiv₂ : w₂ / 2 ^ b < 2 ^ b := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← pow_add, ← two_mul]; exact hlt₂
      rw [Nat.mod_eq_of_lt hdiv₁, Nat.mod_eq_of_lt hdiv₂] at hdiv_mod
      rw [← Nat.mod_add_div w₁ (2 ^ b), ← Nat.mod_add_div w₂ (2 ^ b), hmod, hdiv_mod]
  -- Split `E_F` into zero-coordinate pairs (`≤ 2 * M`) and nonzero pairs `E₀`
  let E₀ := (((HF 0).erase 0) ×ˢ ((HF 1).erase 0)).filter fun e => e.1 + e.2 ∈ HF 2 ∧ e.1 * e.2 ∈ HF 3
  have hEF_le : E_F.card ≤ E₀.card + 2 * M := by
    let Z₁ : Finset (LeafDAS.ASField p × LeafDAS.ASField p) := (HF 1).image fun y => (0, y)
    let Z₂ : Finset (LeafDAS.ASField p × LeafDAS.ASField p) := (HF 0).image fun x => (x, 0)
    have hsub : E_F ⊆ E₀ ∪ (Z₁ ∪ Z₂) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨hmem, hadd, hmul⟩
      rcases Finset.mem_product.mp hmem with ⟨he1, he2⟩
      by_cases h1 : e.1 = 0
      · apply Finset.mem_union_right; apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨e.2, he2, Prod.ext h1.symm rfl⟩
      · by_cases h2 : e.2 = 0
        · apply Finset.mem_union_right; apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨e.1, he1, Prod.ext rfl h2.symm⟩
        · apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_erase.mpr ⟨h1, he1⟩, Finset.mem_erase.mpr ⟨h2, he2⟩⟩, hadd, hmul⟩
    calc E_F.card ≤ (E₀ ∪ (Z₁ ∪ Z₂)).card := Finset.card_le_card hsub
      _ ≤ E₀.card + (Z₁ ∪ Z₂).card := Finset.card_union_le _ _
      _ ≤ E₀.card + (Z₁.card + Z₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ E₀.card + (M + M) := Nat.add_le_add_left
          (Nat.add_le_add (le_trans Finset.card_image_le (hHF_le 1))
            (le_trans Finset.card_image_le (hHF_le 0))) _
      _ = E₀.card + 2 * M := by ring
  -- Apply `c1_anti_conc` to bound `E₀.card < 2 ^ k_E`
  have hE0_lt : E₀.card < 2 ^ k_E := by
    have hp_sub : ∀ S : Subfield (LeafDAS.ASField p), S ≠ ⊤ → Nat.card S ≤ p :=
      fun S hS => le_of_eq (LeafDExp.artinSchreier_proper_subfield_card p S hS)
    have hanti := LeafDZuc.c1_anti_conc hp_sub (HF 0) (HF 1) (HF 2) (HF 3)
      (hHF_le 0) (hHF_le 1) (hHF_le 2) (hHF_le 3)
    dsimp only at hanti
    rw [LeafDAS.card_asField p] at hanti
    by_contra hge
    have hle : 2 ^ k_E ≤ E₀.card := by omega
    rcases hanti with h0 | h1 | h2 | h3
    · exact absurd (le_trans hle h0) (not_le.mpr hc0)
    · exact absurd (le_trans (Nat.pow_le_pow_left hle 13) h1) (not_le.mpr hc1)
    · exact absurd (le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 143)) h2) (not_le.mpr hc2)
    · exact absurd (le_trans (Nat.pow_le_pow_left hle 601) h3) (not_le.mpr hc3)
  have hEw_le : E_w.card ≤ 2 ^ (k_E + 1) := by
    have h2M : 2 * M ≤ 2 ^ k_E := by omega
    calc E_w.card ≤ E_F.card := hEw_le_EF
      _ ≤ E₀.card + 2 * M := hEF_le
      _ ≤ 2 ^ k_E + 2 ^ k_E := by omega
      _ = 2 ^ (k_E + 1) := by rw [pow_succ]; ring
  -- Pull back to `T` and peel with `τ = 2 ^ e_half`
  have hbad_sub : (T.filter fun x => ∀ bit : Fin 4, f bit x ∈ H bit) ⊆
      (T.filter fun x => π x ∈ E_w) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxT, hhall⟩
    exact Finset.mem_filter.mpr ⟨hxT, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hπ_lt x hxT), hhall⟩⟩
  have hbad_card : (T.filter fun x => ∀ bit : Fin 4, f bit x ∈ H bit).card ≤
      T.card / 2 ^ (e_half + 3) := by
    have h1 := card_preimage_le_of_minEntropy T π E_w (2 ^ k_pair') hπ_min
    have h2 : 2 ^ k_pair' * (T.filter fun x => ∀ bit : Fin 4, f bit x ∈ H bit).card ≤
        2 ^ (k_E + 1) * T.card :=
      le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hbad_sub))
        (le_trans h1 (Nat.mul_le_mul_right _ hEw_le))
    have hpow : 2 ^ (k_E + 1) * 2 ^ (e_half + 3) ≤ 2 ^ k_pair' := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (k_E + 1) * (2 ^ (e_half + 3) * (T.filter fun x => ∀ bit : Fin 4, f bit x ∈ H bit).card) ≤
        2 ^ (k_E + 1) * T.card := by
      calc 2 ^ (k_E + 1) * (2 ^ (e_half + 3) * (T.filter fun x => ∀ bit : Fin 4, f bit x ∈ H bit).card)
          = (2 ^ (k_E + 1) * 2 ^ (e_half + 3)) * (T.filter fun x => ∀ bit : Fin 4, f bit x ∈ H bit).card := by ring
        _ ≤ 2 ^ k_pair' * (T.filter fun x => ∀ bit : Fin 4, f bit x ∈ H bit).card := Nat.mul_le_mul_right _ hpow
        _ ≤ 2 ^ (k_E + 1) * T.card := h2
    have h4 : 2 ^ (e_half + 3) * (T.filter fun x => ∀ bit : Fin 4, f bit x ∈ H bit).card ≤ T.card :=
      Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by decide))
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
    rwa [mul_comm]
  obtain ⟨G, ρ, hG_sub, hG_err, hG_min⟩ :=
    LeafDZuc.heavy_peeling (by decide : 0 < 4) T f M (2 ^ e_half) (T.card / 2 ^ (e_half + 3)) hbad_card
  refine ⟨G, ρ, hG_sub, ?_, ?_⟩
  · -- `2 ^ (e_half - 3) * (T \ G).card ≤ T.card`
    have hdiv_le : 2 ^ e_half * (T.card / 2 ^ (e_half + 3)) ≤ T.card := by
      calc 2 ^ e_half * (T.card / 2 ^ (e_half + 3))
          ≤ 2 ^ (e_half + 3) * (T.card / 2 ^ (e_half + 3)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ T.card := Nat.mul_div_le T.card _
    have hstep1 : 2 ^ e_half * (T \ G).card ≤ 5 * T.card := by
      calc 2 ^ e_half * (T \ G).card ≤ 2 ^ e_half * (T.card / 2 ^ (e_half + 3)) + 4 * T.card := hG_err
        _ ≤ T.card + 4 * T.card := Nat.add_le_add_right hdiv_le _
        _ = 5 * T.card := by ring
    have hpow8 : 2 ^ (e_half - 3) * 5 ≤ 2 ^ e_half := by
      have h8 : 5 ≤ 2 ^ 3 := by decide
      calc 2 ^ (e_half - 3) * 5 ≤ 2 ^ (e_half - 3) * 2 ^ 3 := Nat.mul_le_mul_left _ h8
        _ = 2 ^ e_half := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hstep2 : 2 ^ e_half * (2 ^ (e_half - 3) * (T \ G).card) ≤ 2 ^ e_half * T.card := by
      calc 2 ^ e_half * (2 ^ (e_half - 3) * (T \ G).card)
          = 2 ^ (e_half - 3) * (2 ^ e_half * (T \ G).card) := by ring
        _ ≤ 2 ^ (e_half - 3) * (5 * T.card) := Nat.mul_le_mul_left _ hstep1
        _ = (2 ^ (e_half - 3) * 5) * T.card := by ring
        _ ≤ 2 ^ e_half * T.card := Nat.mul_le_mul_right _ hpow8
    exact Nat.le_of_mul_le_mul_left hstep2 (Nat.pow_pos (by decide))
  · intro bit z
    by_cases hle : e_half ≤ k_M
    · have hmin := hG_min bit z
      dsimp only [M] at hmin
      have hpow : 2 ^ k_M = 2 ^ e_half * 2 ^ (k_M - e_half) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow, mul_assoc] at hmin
      exact Nat.le_of_mul_le_mul_left hmin (Nat.pow_pos (by decide))
    · have : k_M - e_half = 0 := by omega
      rw [this, pow_zero, one_mul]
      exact Finset.card_le_card (fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hxG, hρ, _⟩
        exact Finset.mem_filter.mpr ⟨hxG, hρ⟩)

/-- Soundness of `c2OnTriple` on a `3*b`-bit triple source with min-entropy `k_trip'`. -/
theorem c2OnTriple_sound {p b k_trip' k_M k_E e_half : ℕ}
    [Fact p.Prime]
    (h2b_le_pp : 2 ^ b ≤ p ^ p) (hpp_lt_2b1 : p ^ p < 2 ^ (b + 1))
    (hkE_le : k_E + e_half + 4 ≤ k_trip')
    (he_half : 4 ≤ e_half)
    (hc1 : 2 * (2 ^ k_M) ^ 2 < 2 ^ k_E * 2 ^ b)
    (hc2 : 4 * (2 ^ (b + 1)) ^ 3 * (2 ^ k_M) ^ 2 < (2 ^ k_E * 2 ^ b) ^ 2)
    (T : Finset ℕ) (π : ℕ → ℕ)
    (hπ_lt : ∀ x ∈ T, π x < 2 ^ (3 * b))
    (hπ_min : ∀ w, 2 ^ k_trip' * (T.filter fun x => π x = w).card ≤ T.card) :
    IsSomewhereCond T 2 (k_M - e_half) (2 ^ (e_half - 3))
      (fun x bit => c2OnTriple p b (π x) bit) := by
  classical
  let f : Fin 2 → ℕ → ℕ := fun bit x => c2OnTriple p b (π x) bit.val
  let M := 2 ^ k_M
  let H : Fin 2 → Finset ℕ := fun bit => LeafDZuc.heavySet T (f bit) M
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  have hH_le : ∀ bit : Fin 2, (H bit).card ≤ M :=
    fun bit => le_of_lt (LeafDZuc.card_heavySet_lt T (f bit) hM_pos)
  let unpack : ℕ → LeafDAS.ASField p × LeafDAS.ASField p := fun z =>
    (LeafDAS.asOfNat p (z % 2 ^ (b + 1)), LeafDAS.asOfNat p (z / 2 ^ (b + 1)))
  let P : Finset (LeafDAS.ASField p × LeafDAS.ASField p) := (H 0).image unpack
  let Lset : Finset (LeafDAS.ASField p × LeafDAS.ASField p) := (H 1).image unpack
  have hP_le : P.card ≤ M := le_trans Finset.card_image_le (hH_le 0)
  have hL_le : Lset.card ≤ M := le_trans Finset.card_image_le (hH_le 1)
  let E_w : Finset ℕ := (Finset.range (2 ^ (3 * b))).filter fun w =>
    ∀ bit : Fin 2, c2OnTriple p b w bit.val ∈ H bit
  let E_F : Finset (LeafDAS.ASField p × LeafDAS.ASField p × LeafDAS.ASField p) :=
    (Finset.univ : Finset (LeafDAS.ASField p × LeafDAS.ASField p × LeafDAS.ASField p)).filter fun t =>
      (t.2.1, t.1 * t.2.1 + t.2.2) ∈ P ∧ (t.1, t.2.2) ∈ Lset
  have hEw_le_EF : E_w.card ≤ E_F.card := by
    apply Finset.card_le_card_of_injOn
      (fun w => (LeafDAS.asOfNat p (w % 2 ^ b),
                 LeafDAS.asOfNat p ((w / 2 ^ b) % 2 ^ b),
                 LeafDAS.asOfNat p ((w / 2 ^ (2 * b)) % 2 ^ b)))
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, hall⟩
      have h0 : c2OnTriple p b w 0 ∈ H 0 := hall ⟨0, by decide⟩
      have h1 : c2OnTriple p b w 1 ∈ H 1 := hall ⟨1, by decide⟩
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      have h2b_lt : 2 ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      have ha_lt : w % 2 ^ b < 2 ^ (b + 1) := lt_trans (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_lt
      have hb0_lt : (w / 2 ^ b) % 2 ^ b < 2 ^ (b + 1) := lt_trans (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_lt
      have hpos2b1 : 0 < 2 ^ (b + 1) := Nat.pow_pos (by decide)
      have hunpack0 : unpack (c2OnTriple p b w 0) =
          (LeafDAS.asOfNat p ((w / 2 ^ b) % 2 ^ b),
           LeafDAS.asOfNat p (w % 2 ^ b) * LeafDAS.asOfNat p ((w / 2 ^ b) % 2 ^ b) +
           LeafDAS.asOfNat p ((w / 2 ^ (2 * b)) % 2 ^ b)) := by
        simp only [c2OnTriple, ↓reduceIte, unpack]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb0_lt,
            Nat.add_mul_div_right _ _ hpos2b1, Nat.div_eq_of_lt hb0_lt, zero_add,
            LeafDAS.asOfNat_asAdd, LeafDAS.asOfNat_asMul]
      have hunpack1 : unpack (c2OnTriple p b w 1) =
          (LeafDAS.asOfNat p (w % 2 ^ b), LeafDAS.asOfNat p ((w / 2 ^ (2 * b)) % 2 ^ b)) := by
        simp only [c2OnTriple, one_ne_zero, ↓reduceIte, unpack]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_lt,
            Nat.add_mul_div_right _ _ hpos2b1, Nat.div_eq_of_lt ha_lt, zero_add]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [← hunpack0]; exact Finset.mem_image_of_mem _ h0
      · rw [← hunpack1]; exact Finset.mem_image_of_mem _ h1
    · intro w₁ hw₁ w₂ hw₂ heq
      have hlt₁ : w₁ < 2 ^ (3 * b) := Finset.mem_range.mp (Finset.mem_filter.mp hw₁).1
      have hlt₂ : w₂ < 2 ^ (3 * b) := Finset.mem_range.mp (Finset.mem_filter.mp hw₂).1
      have h1a : w₁ % 2 ^ b < p ^ p := lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_le_pp
      have h2a : w₂ % 2 ^ b < p ^ p := lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_le_pp
      have h1b : (w₁ / 2 ^ b) % 2 ^ b < p ^ p := lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_le_pp
      have h2b : (w₂ / 2 ^ b) % 2 ^ b < p ^ p := lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_le_pp
      have h1c : (w₁ / 2 ^ (2 * b)) % 2 ^ b < p ^ p := lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_le_pp
      have h2c : (w₂ / 2 ^ (2 * b)) % 2 ^ b < p ^ p := lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) h2b_le_pp
      have ha : w₁ % 2 ^ b = w₂ % 2 ^ b := by
        have h := congrArg (LeafDAS.asToNat p ∘ Prod.fst) heq
        simpa only [Function.comp_apply, LeafDAS.asToNat_asOfNat p h1a, LeafDAS.asToNat_asOfNat p h2a] using h
      have hb0 : (w₁ / 2 ^ b) % 2 ^ b = (w₂ / 2 ^ b) % 2 ^ b := by
        have h := congrArg (LeafDAS.asToNat p ∘ Prod.fst ∘ Prod.snd) heq
        simpa only [Function.comp_apply, LeafDAS.asToNat_asOfNat p h1b, LeafDAS.asToNat_asOfNat p h2b] using h
      have hc : (w₁ / 2 ^ (2 * b)) % 2 ^ b = (w₂ / 2 ^ (2 * b)) % 2 ^ b := by
        have h := congrArg (LeafDAS.asToNat p ∘ Prod.snd ∘ Prod.snd) heq
        simpa only [Function.comp_apply, LeafDAS.asToNat_asOfNat p h1c, LeafDAS.asToNat_asOfNat p h2c] using h
      have hdiv1 : w₁ / 2 ^ (2 * b) < 2 ^ b := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← pow_add, show b + 2 * b = 3 * b by omega]
        exact hlt₁
      have hdiv2 : w₂ / 2 ^ (2 * b) < 2 ^ b := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← pow_add, show b + 2 * b = 3 * b by omega]
        exact hlt₂
      rw [Nat.mod_eq_of_lt hdiv1, Nat.mod_eq_of_lt hdiv2] at hc
      have hq : w₁ / 2 ^ b = w₂ / 2 ^ b := by
        have h1 : w₁ / 2 ^ b / 2 ^ b = w₁ / 2 ^ (2 * b) := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
        have h2 : w₂ / 2 ^ b / 2 ^ b = w₂ / 2 ^ (2 * b) := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
        rw [← Nat.mod_add_div (w₁ / 2 ^ b) (2 ^ b), ← Nat.mod_add_div (w₂ / 2 ^ b) (2 ^ b), hb0, h1, h2, hc]
      rw [← Nat.mod_add_div w₁ (2 ^ b), ← Nat.mod_add_div w₂ (2 ^ b), ha, hq]
  -- Apply `c2_anti_conc` to bound `E_F.card < 2 ^ k_E`
  have hEF_lt : E_F.card < 2 ^ k_E := by
    have hanti := LeafDZuc.c2_anti_conc P Lset hP_le hL_le
    dsimp only at hanti
    rw [LeafDAS.card_asField p] at hanti
    by_contra hge
    have hle : 2 ^ k_E ≤ E_F.card := by omega
    have hEq_ge : 2 ^ k_E * 2 ^ b ≤ E_F.card * p ^ p := Nat.mul_le_mul hle h2b_le_pp
    rcases hanti with h1 | h2
    · have hlt : M ^ 2 < 2 ^ k_E * 2 ^ b := lt_of_le_of_lt (by omega : M ^ 2 ≤ 2 * M ^ 2) hc1
      exact absurd h1 (not_le.mpr (lt_of_lt_of_le hlt hEq_ge))
    · have hhalf : 2 ^ k_E * 2 ^ b ≤ 2 * (E_F.card * p ^ p - M ^ 2) := by
        have h1 : 2 * M ^ 2 ≤ E_F.card * p ^ p := le_trans (le_of_lt hc1) hEq_ge
        omega
      have hsq : (2 ^ k_E * 2 ^ b) ^ 2 ≤ 4 * (E_F.card * p ^ p - M ^ 2) ^ 2 := by
        calc (2 ^ k_E * 2 ^ b) ^ 2 ≤ (2 * (E_F.card * p ^ p - M ^ 2)) ^ 2 := Nat.pow_le_pow_left hhalf 2
          _ = 4 * (E_F.card * p ^ p - M ^ 2) ^ 2 := by ring
      have hq3 : (p ^ p) ^ 3 ≤ (2 ^ (b + 1)) ^ 3 := Nat.pow_le_pow_left (le_of_lt hpp_lt_2b1) 3
      have hrhs : 4 * (E_F.card * p ^ p - M ^ 2) ^ 2 ≤ 4 * (2 ^ (b + 1)) ^ 3 * M ^ 2 := by
        calc 4 * (E_F.card * p ^ p - M ^ 2) ^ 2
            ≤ 4 * ((p ^ p) ^ 3 * M ^ 2) := Nat.mul_le_mul_left 4 h2
          _ = 4 * (p ^ p) ^ 3 * M ^ 2 := by ring
          _ ≤ 4 * (2 ^ (b + 1)) ^ 3 * M ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hq3)
      exact absurd (le_trans hsq hrhs) (not_le.mpr hc2)
  have hEw_le : E_w.card ≤ 2 ^ k_E := le_of_lt (lt_of_le_of_lt hEw_le_EF hEF_lt)
  have hbad_sub : (T.filter fun x => ∀ bit : Fin 2, f bit x ∈ H bit) ⊆
      (T.filter fun x => π x ∈ E_w) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxT, hhall⟩
    exact Finset.mem_filter.mpr ⟨hxT, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hπ_lt x hxT), hhall⟩⟩
  have hbad_card : (T.filter fun x => ∀ bit : Fin 2, f bit x ∈ H bit).card ≤
      T.card / 2 ^ (e_half + 3) := by
    have h1 := card_preimage_le_of_minEntropy T π E_w (2 ^ k_trip') hπ_min
    have h2 : 2 ^ k_trip' * (T.filter fun x => ∀ bit : Fin 2, f bit x ∈ H bit).card ≤
        2 ^ k_E * T.card :=
      le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hbad_sub))
        (le_trans h1 (Nat.mul_le_mul_right _ hEw_le))
    have hpow : 2 ^ k_E * 2 ^ (e_half + 3) ≤ 2 ^ k_trip' := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ k_E * (2 ^ (e_half + 3) * (T.filter fun x => ∀ bit : Fin 2, f bit x ∈ H bit).card) ≤
        2 ^ k_E * T.card := by
      calc 2 ^ k_E * (2 ^ (e_half + 3) * (T.filter fun x => ∀ bit : Fin 2, f bit x ∈ H bit).card)
          = (2 ^ k_E * 2 ^ (e_half + 3)) * (T.filter fun x => ∀ bit : Fin 2, f bit x ∈ H bit).card := by ring
        _ ≤ 2 ^ k_trip' * (T.filter fun x => ∀ bit : Fin 2, f bit x ∈ H bit).card := Nat.mul_le_mul_right _ hpow
        _ ≤ 2 ^ k_E * T.card := h2
    have h4 : 2 ^ (e_half + 3) * (T.filter fun x => ∀ bit : Fin 2, f bit x ∈ H bit).card ≤ T.card :=
      Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by decide))
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
    rwa [mul_comm]
  obtain ⟨G, ρ, hG_sub, hG_err, hG_min⟩ :=
    LeafDZuc.heavy_peeling (by decide : 0 < 2) T f M (2 ^ e_half) (T.card / 2 ^ (e_half + 3)) hbad_card
  refine ⟨G, ρ, hG_sub, ?_, ?_⟩
  · have hdiv_le : 2 ^ e_half * (T.card / 2 ^ (e_half + 3)) ≤ T.card := by
      calc 2 ^ e_half * (T.card / 2 ^ (e_half + 3))
          ≤ 2 ^ (e_half + 3) * (T.card / 2 ^ (e_half + 3)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ T.card := Nat.mul_div_le T.card _
    have hstep1 : 2 ^ e_half * (T \ G).card ≤ 3 * T.card := by
      calc 2 ^ e_half * (T \ G).card ≤ 2 ^ e_half * (T.card / 2 ^ (e_half + 3)) + 2 * T.card := hG_err
        _ ≤ T.card + 2 * T.card := Nat.add_le_add_right hdiv_le _
        _ = 3 * T.card := by ring
    have hpow8 : 2 ^ (e_half - 3) * 3 ≤ 2 ^ e_half := by
      calc 2 ^ (e_half - 3) * 3 ≤ 2 ^ (e_half - 3) * 2 ^ 3 := Nat.mul_le_mul_left _ (by decide)
        _ = 2 ^ e_half := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hstep2 : 2 ^ e_half * (2 ^ (e_half - 3) * (T \ G).card) ≤ 2 ^ e_half * T.card := by
      calc 2 ^ e_half * (2 ^ (e_half - 3) * (T \ G).card)
          = 2 ^ (e_half - 3) * (2 ^ e_half * (T \ G).card) := by ring
        _ ≤ 2 ^ (e_half - 3) * (3 * T.card) := Nat.mul_le_mul_left _ hstep1
        _ = (2 ^ (e_half - 3) * 3) * T.card := by ring
        _ ≤ 2 ^ e_half * T.card := Nat.mul_le_mul_right _ hpow8
    exact Nat.le_of_mul_le_mul_left hstep2 (Nat.pow_pos (by decide))
  · intro bit z
    by_cases hle : e_half ≤ k_M
    · have hmin := hG_min bit z
      dsimp only [M] at hmin
      have hpow : 2 ^ k_M = 2 ^ e_half * 2 ^ (k_M - e_half) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow, mul_assoc] at hmin
      exact Nat.le_of_mul_le_mul_left hmin (Nat.pow_pos (by decide))
    · have : k_M - e_half = 0 := by omega
      rw [this, pow_zero, one_mul]
      exact Finset.card_le_card (fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hxG, hρ, _⟩
        exact Finset.mem_filter.mpr ⟨hxG, hρ⟩)

/- ## Section 5: Combined One-Step Soundness for `zucStep1Val` & `zucStep2Val` -/

lemma sq_lt_two_pow {n : ℕ} (hn : 5 ≤ n) : n * n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
    omega

/-- Helper: `2 ^ (L / (64 * Q * t₁))` error bound from `e_half - 3` when `L ≤ 4 * b * t₁`. -/
lemma err_comb_pow2 {e₁ e₂ e_c : ℕ} (h1 : e_c + 1 ≤ e₁) (h2 : e_c + 1 ≤ e₂) :
    2 ^ e_c * (2 ^ e₁ + 2 ^ e₂) ≤ 2 ^ e₁ * 2 ^ e₂ := by
  have ha : 2 ^ e_c * 2 ^ e₁ ≤ 2 ^ e₁ * 2 ^ e₂ / 2 := by
    have hpow : 2 ^ e_c * 2 ≤ 2 ^ e₂ := by
      calc 2 ^ e_c * 2 = 2 ^ (e_c + 1) := (pow_succ _ _).symm
        _ ≤ 2 ^ e₂ := Nat.pow_le_pow_right (by decide) h2
    have hmul : 2 * (2 ^ e_c * 2 ^ e₁) ≤ 2 ^ e₁ * 2 ^ e₂ := by
      calc 2 * (2 ^ e_c * 2 ^ e₁) = 2 ^ e₁ * (2 ^ e_c * 2) := by ring
        _ ≤ 2 ^ e₁ * 2 ^ e₂ := Nat.mul_le_mul_left _ hpow
    omega
  have hb : 2 ^ e_c * 2 ^ e₂ ≤ 2 ^ e₁ * 2 ^ e₂ / 2 := by
    have hpow : 2 ^ e_c * 2 ≤ 2 ^ e₁ := by
      calc 2 ^ e_c * 2 = 2 ^ (e_c + 1) := (pow_succ _ _).symm
        _ ≤ 2 ^ e₁ := Nat.pow_le_pow_right (by decide) h1
    have hmul : 2 * (2 ^ e_c * 2 ^ e₂) ≤ 2 ^ e₁ * 2 ^ e₂ := by
      calc 2 * (2 ^ e_c * 2 ^ e₂) = (2 ^ e_c * 2) * 2 ^ e₂ := by ring
        _ ≤ 2 ^ e₁ * 2 ^ e₂ := Nat.mul_le_mul_right _ hpow
    omega
  rw [mul_add]
  omega

/-- One-step soundness of `zucStep1Val`: boosts `num / Q → (num + 1) / Q`
where `Q = 6000 * β_inv`, `t₁ = 36000 * β_inv`, `6000 ≤ num ≤ 3300 * β_inv`. -/
theorem zucStep1_sound {β_inv num L : ℕ}
    (hβ : 2 ≤ β_inv)
    (hnum_lo : 6000 ≤ num) (hnum_hi : num ≤ 3300 * β_inv)
    (hL : 400000 * (6000 * β_inv) * (36000 * β_inv) * (36000 * β_inv) ≤ L)
    (T : Finset ℕ) (π : ℕ → ℕ)
    (hπ_lt : ∀ x ∈ T, π x < 2 ^ L)
    (hπ_min : ∀ y, 2 ^ (num * L / (6000 * β_inv)) * (T.filter fun x => π x = y).card ≤ T.card) :
    let t₁ := 36000 * β_inv
    let Q := 6000 * β_inv
    let L_out := zucStep1OutLen t₁ L
    IsSomewhereCond T (12 * t₁) ((num + 1) * L_out / Q) (2 ^ (L / (64 * Q * t₁)))
      (fun x j => zucStep1Val t₁ L (π x) j) := by
  set t₁ := 36000 * β_inv
  set Q := 6000 * β_inv
  have ht₁_pos : 1 ≤ t₁ := by omega
  have hQ_pos : 1 ≤ Q := by omega
  have hL60 : 60 * t₁ ≤ L := by
    have h1 : 1 ≤ 400000 * Q * t₁ := Nat.mul_pos (Nat.mul_pos (by decide) hQ_pos) ht₁_pos
    have h2 : 60 * t₁ ≤ 400000 * Q * t₁ * t₁ := by
      have h60 : 60 ≤ 400000 * Q * t₁ := by
        calc 60 ≤ 400000 := by decide
          _ = 400000 * 1 * 1 := by ring
          _ ≤ 400000 * Q * t₁ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ_pos) ht₁_pos
      exact Nat.mul_le_mul_right t₁ h60
    exact le_trans h2 hL
  have hspec := stepBlockBits_spec ht₁_pos hL60
  set p := safeASPrime (L / t₁)
  set b := stepBlockBits t₁ L
  have hp_prime : p.Prime := hspec.1
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_lt_Lblk : p < L / t₁ := hspec.2.2.1
  have h2b_le_pp : 2 ^ b ≤ p ^ p := hspec.2.2.2.1
  have hb_lb_raw : (L / t₁) / 3 ≤ b := hspec.2.2.2.2.2.1
  have hb_ub : b ≤ L / t₁ := hspec.2.2.2.2.2.2
  have hLblk_ge : 400000 * Q * t₁ ≤ L / t₁ := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < t₁)]; exact hL
  have hb_ge : 100000 * Q * t₁ ≤ b := by
    have h1 : 3 * (100000 * Q * t₁) ≤ 400000 * Q * t₁ := by
      calc 3 * (100000 * Q * t₁) = 300000 * (Q * t₁) := by ring
        _ ≤ 400000 * (Q * t₁) := Nat.mul_le_mul_right _ (by decide)
        _ = 400000 * Q * t₁ := by ring
    have h2 : 100000 * Q * t₁ ≤ (L / t₁) / 3 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 3), mul_comm]
      exact le_trans h1 hLblk_ge
    exact le_trans h2 hb_lb_raw
  have hb_pos : 0 < b := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) hQ_pos) ht₁_pos) hb_ge
  have h4bt₁_ge : L ≤ 4 * b * t₁ := by
    have h1 : L / t₁ < 3 * b + 3 := by omega
    have h2 : L < (L / t₁ + 1) * t₁ := by
      have hdiv := Nat.div_add_mod L t₁
      have hmod := Nat.mod_lt L (by omega : 0 < t₁)
      have : L < t₁ * (L / t₁) + t₁ := by omega
      linarith
    have h3 : L / t₁ + 1 ≤ 4 * b := by
      have : 4 ≤ b := by
        have hqt : 1 ≤ Q * t₁ := Nat.mul_pos hQ_pos ht₁_pos
        have : 100000 ≤ 100000 * (Q * t₁) := Nat.le_mul_of_pos_right _ hqt
        have : 100000 ≤ b := by calc 100000 ≤ 100000 * (Q * t₁) := this
          _ = 100000 * Q * t₁ := by ring
          _ ≤ b := hb_ge
        omega
      omega
    exact le_of_lt (lt_of_lt_of_le h2 (Nat.mul_le_mul_right t₁ h3))
  set m := L / (2 * b)
  have hm_ge : 3 * Q ≤ m := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * b)]
    have h1 : b * t₁ ≤ L := by
      calc b * t₁ ≤ (L / t₁) * t₁ := Nat.mul_le_mul_right t₁ hb_ub
        _ ≤ L := Nat.div_mul_le_self L t₁
    have h2 : 3 * Q * (2 * b) = b * t₁ := by
      have htq : t₁ = 6 * Q := by omega
      rw [htq]; ring
    rw [h2]; exact h1
  have hm_le : m ≤ 3 * t₁ := by
    have h1 : m * (2 * b) ≤ L := Nat.div_mul_le_self L (2 * b)
    have h2 : m * (2 * b) ≤ (2 * t₁) * (2 * b) := by
      calc m * (2 * b) ≤ L := h1
        _ ≤ 4 * b * t₁ := h4bt₁_ge
        _ = (2 * t₁) * (2 * b) := by ring
    have h3 : m ≤ 2 * t₁ := Nat.le_of_mul_le_mul_right h2 (by omega)
    omega
  have hfit : 2 * m * b ≤ L := by
    have h1 : m * (2 * b) ≤ L := Nat.div_mul_le_self L (2 * b)
    linarith
  have hrem_lt : L - 2 * m * b < 2 * b := by
    have hdiv := Nat.div_add_mod L (2 * b)
    have hmod := Nat.mod_lt L (by omega : 0 < 2 * b)
    have h1 : 2 * b * m = 2 * m * b := by ring
    rw [h1] at hdiv
    omega
  set e₁ := b / (4 * Q)
  have he₁_ge : 25000 * t₁ ≤ e₁ := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 4 * Q)]
    calc 25000 * t₁ * (4 * Q) = 100000 * Q * t₁ := by ring
      _ ≤ b := hb_ge
  have he₁_mul : 4 * Q * e₁ ≤ b := Nat.mul_div_le b (4 * Q)
  have he₁_mul_ub : b < 4 * Q * (e₁ + 1) := by
    have hdiv := Nat.div_add_mod b (4 * Q)
    have hmod := Nat.mod_lt b (by omega : 0 < 4 * Q)
    have h1 : 4 * Q * (e₁ + 1) = 4 * Q * (b / (4 * Q)) + 4 * Q := by simp only [e₁]; ring
    rw [h1]
    omega
  set k_pair := (2 * num - 1) * b / Q
  set k_M := (4 * num + 6) * e₁
  set e_half := e₁ / 2
  set k_E := (8 * num - 6) * e₁
  have he_half_ge : 12500 * t₁ ≤ e_half := by omega
  have he₁_pos : 0 < e₁ := by
    have : 1 ≤ t₁ := ht₁_pos; omega
  have hQ_le_e₁ : 4 * Q ≤ e₁ := by
    have htq : t₁ = 6 * Q := by omega
    omega
  -- Check `k_pair ≥ (8 * num - 4) * e₁`
  have hk_pair_lb : (8 * num - 4) * e₁ ≤ k_pair := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < Q)]
    calc (8 * num - 4) * e₁ * Q = (2 * num - 1) * (4 * Q * e₁) := by
          have : 8 * num - 4 = 4 * (2 * num - 1) := by omega
          rw [this]; ring
      _ ≤ (2 * num - 1) * b := Nat.mul_le_mul_left _ he₁_mul
  -- Substep 1A: `sliceTuple 2 b m`
  have hexp_1A : m * k_pair + (L - 2 * m * b) + b ≤ num * L / Q := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < Q)]
    have hk_mul : k_pair * Q ≤ (2 * num - 1) * b := Nat.div_mul_le_self _ _
    have h1 : m * k_pair * Q ≤ m * ((2 * num - 1) * b) := by
      calc m * k_pair * Q = m * (k_pair * Q) := by ring
        _ ≤ m * ((2 * num - 1) * b) := Nat.mul_le_mul_left m hk_mul
    have h2 : (m * k_pair + (L - 2 * m * b) + b) * Q ≤
        m * ((2 * num - 1) * b) + (L - 2 * m * b) * Q + b * Q := by
      rw [add_mul, add_mul]; exact Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
    have h3 : (Q - num) * (L - 2 * m * b) ≤ Q * (2 * b) :=
      Nat.mul_le_mul (by omega) (le_of_lt hrem_lt)
    have h4 : 3 * Q * b ≤ m * b := Nat.mul_le_mul_right b hm_ge
    have h5 : m * ((2 * num - 1) * b) + m * b = 2 * m * b * num := by
      have : (2 * num - 1) + 1 = 2 * num := by omega
      calc m * ((2 * num - 1) * b) + m * b = m * b * ((2 * num - 1) + 1) := by ring
        _ = m * b * (2 * num) := by rw [this]
        _ = 2 * m * b * num := by ring
    have h6 : (L - 2 * m * b) * Q = (Q - num) * (L - 2 * m * b) + num * (L - 2 * m * b) := by
      have : (Q - num) + num = Q := by omega
      calc (L - 2 * m * b) * Q = ((Q - num) + num) * (L - 2 * m * b) := by rw [this, mul_comm]
        _ = (Q - num) * (L - 2 * m * b) + num * (L - 2 * m * b) := by ring
    have h7 : num * (L - 2 * m * b) + 2 * m * b * num = num * L := by
      have : (L - 2 * m * b) + 2 * m * b = L := Nat.sub_add_cancel hfit
      calc num * (L - 2 * m * b) + 2 * m * b * num = num * ((L - 2 * m * b) + 2 * m * b) := by ring
        _ = num * L := by rw [this]
    have h8 : Q * (2 * b) + b * Q = 3 * Q * b := by ring
    omega
  have herr_1A : 2 ^ (e_half - 3) * (1 + m) ≤ 2 ^ e₁ := by
    have h1m : 1 + m < 2 ^ (e_half + 3) := lt_trans (by omega : 1 + m < e_half + 3) Nat.lt_two_pow_self
    calc 2 ^ (e_half - 3) * (1 + m) ≤ 2 ^ (e_half - 3) * 2 ^ (e_half + 3) :=
          Nat.mul_le_mul_left _ (le_of_lt h1m)
      _ = 2 ^ ((e_half - 3) + (e_half + 3)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ e₁ := Nat.pow_le_pow_right (by decide) (by omega)
  have he₁_le_b : e₁ ≤ b := Nat.div_le_self b (4 * Q)
  have h1A := sliceTuple_sound (by omega : 0 < m) hm_le hfit hexp_1A
    he₁_le_b herr_1A T π hπ_lt hπ_min
  -- Substep 1B: `c1OnPair p b`
  have h1B : ∀ (T' : Finset ℕ) (π' : ℕ → ℕ),
      (∀ x ∈ T', π' x < 2 ^ (2 * b)) →
      (∀ w, 2 ^ (k_pair - e₁) * (T'.filter fun x => π' x = w).card ≤ T'.card) →
      IsSomewhereCond T' 4 (k_M - e_half) (2 ^ (e_half - 3))
        (fun x bit => c1OnPair p b (π' x) bit) := by
    intro T' π' hπ'lt hπ'min
    apply c1OnPair_sound (k_pair' := k_pair - e₁) (k_M := k_M) (k_E := k_E) (e_half := e_half) h2b_le_pp
    · have hdiff : (8 * num - 6) * e₁ + 2 * e₁ = (8 * num - 4) * e₁ := by
        rw [← add_mul]; congr 1; omega
      have hsm : e₁ + e_half + 4 ≤ 2 * e₁ := by omega
      omega
    · omega
    · have h24 : 24 < 2 ^ 5 := by decide
      have hexp : 5 + k_M ≤ k_E := by
        have h1 : 4 * num - 12 ≥ 23988 := by omega
        have h2 : k_M + 23988 * e₁ ≤ k_E := by
          simp only [k_M, k_E]
          rw [← add_mul]
          exact Nat.mul_le_mul_right e₁ (by omega)
        omega
      calc 24 * 2 ^ k_M < 2 ^ 5 * 2 ^ k_M := Nat.mul_lt_mul_of_pos_right h24 (Nat.pow_pos (by decide))
        _ = 2 ^ (5 + k_M) := (pow_add _ _ _).symm
        _ ≤ 2 ^ k_E := Nat.pow_le_pow_right (by decide) hexp
    · have hp_lt2 : p < 2 ^ e₁ := by
        have h1 : p < 4 * b := by
          have : L / t₁ < 3 * b + 3 := by omega
          have : 3 ≤ b := by omega
          omega
        have h2 : 4 * b ≤ 16 * Q * (e₁ + 1) := by
          have := Nat.mul_le_mul_left 4 (le_of_lt he₁_mul_ub)
          linarith
        have h3 : 16 * Q * (e₁ + 1) ≤ e₁ * e₁ := by
          have h16Q : 32 * Q ≤ e₁ := by
            have htq : t₁ = 6 * Q := by omega
            omega
          have he2 : e₁ + 1 ≤ 2 * e₁ := by omega
          calc 16 * Q * (e₁ + 1) ≤ 16 * Q * (2 * e₁) := Nat.mul_le_mul_left _ he2
            _ = (32 * Q) * e₁ := by ring
            _ ≤ e₁ * e₁ := Nat.mul_le_mul_right e₁ h16Q
        exact lt_of_lt_of_le (lt_of_lt_of_le h1 (le_trans h2 h3)) (le_of_lt (sq_lt_two_pow (by omega)))
      have hexp : 33 + e₁ + k_M * 25 ≤ k_E * 13 := by
        have h1 : e₁ + k_M * 25 + 23000 * e₁ ≤ k_E * 13 := by
          simp only [k_M, k_E]
          have hcoef : (1 + (4 * num + 6) * 25 + 23000) * e₁ ≤ ((8 * num - 6) * 13) * e₁ :=
            Nat.mul_le_mul_right e₁ (by omega)
          linarith
        omega
      calc 2 ^ 33 * p * (2 ^ k_M) ^ 25
          < 2 ^ 33 * 2 ^ e₁ * (2 ^ k_M) ^ 25 := by
            apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos (by decide)))
            exact Nat.mul_lt_mul_of_pos_left hp_lt2 (Nat.pow_pos (by decide))
        _ = 2 ^ (33 + e₁ + k_M * 25) := by rw [← pow_mul, ← pow_add, ← pow_add]
        _ ≤ 2 ^ (k_E * 13) := Nat.pow_le_pow_right (by decide) hexp
        _ = (2 ^ k_E) ^ 13 := by rw [← pow_mul]
    · have hexp : 375 + k_M * 287 < k_E * 143 + 4 * Q * e₁ := by
        have h1 : k_M * 287 + 19000 * e₁ ≤ k_E * 143 + 4 * Q * e₁ := by
          simp only [k_M, k_E]
          have hcoef : ((4 * num + 6) * 287 + 19000) * e₁ ≤ ((8 * num - 6) * 143 + 4 * Q) * e₁ :=
            Nat.mul_le_mul_right e₁ (by omega)
          linarith
        omega
      calc 2 ^ 375 * (2 ^ k_M) ^ 287 = 2 ^ (375 + k_M * 287) := by rw [← pow_mul, ← pow_add]
        _ < 2 ^ (k_E * 143 + 4 * Q * e₁) := Nat.pow_lt_pow_right (by decide) hexp
        _ = (2 ^ k_E) ^ 143 * 2 ^ (4 * Q * e₁) := by rw [pow_add, pow_mul]
        _ ≤ (2 ^ k_E) ^ 143 * p ^ p := Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_right (by decide) he₁_mul) h2b_le_pp)
    · have hexp : 1523 + k_M * 1201 < k_E * 601 := by
        have h1 : k_M * 1201 + 13000 * e₁ ≤ k_E * 601 := by
          simp only [k_M, k_E]
          have hcoef : ((4 * num + 6) * 1201 + 13000) * e₁ ≤ ((8 * num - 6) * 601) * e₁ :=
            Nat.mul_le_mul_right e₁ (by omega)
          linarith
        omega
      calc 2 ^ 1523 * (2 ^ k_M) ^ 1201 = 2 ^ (1523 + k_M * 1201) := by rw [← pow_mul, ← pow_add]
        _ < 2 ^ (k_E * 601) := Nat.pow_lt_pow_right (by decide) hexp
        _ = (2 ^ k_E) ^ 601 := by rw [← pow_mul]
    · exact hπ'lt
    · exact hπ'min
  have hcomp := isSomewhereCond_comp (by omega : 0 < 3 * t₁) (by decide : 0 < 4)
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    (err_comb_pow2 (e_c := e_half - 4) (by omega) (by omega))
    (fun x _ r _ => by unfold sliceTuple; exact Nat.mod_lt _ (Nat.pow_pos (by decide)))
    h1A h1B
  have hD_eq : 3 * t₁ * 4 = 12 * t₁ := by ring
  rw [hD_eq] at hcomp
  have hm_eq : (if b = 0 then 0 else L / (2 * b)) = m := by rw [if_neg hb_pos.ne']
  have hf_eq : (fun x j => c1OnPair p b (sliceTuple 2 b m (π x) (j % (3 * t₁))) (j / (3 * t₁))) =
      (fun x j => zucStep1Val t₁ L (π x) j) := by
    funext x j; unfold zucStep1Val; dsimp only; rw [hm_eq]
  rw [hf_eq] at hcomp
  apply isSomewhereCond_mono _ _ hcomp
  · have hle : (num + 1) * (b + 1) ≤ (k_M - e_half) * Q := by
      have h1 : (num + 1) * (b + 1) ≤ (num + 1) * (4 * Q * (e₁ + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : (4 * num + 5) * e₁ ≤ k_M - e_half := by
        simp only [k_M]
        have : (4 * num + 6) * e₁ = (4 * num + 5) * e₁ + e₁ := by ring
        omega
      have h3 : (num + 1) * (4 * Q * (e₁ + 1)) = (4 * num + 4) * e₁ * Q + (4 * num + 4) * Q := by ring
      have h4 : (4 * num + 5) * e₁ * Q = (4 * num + 4) * e₁ * Q + e₁ * Q := by ring
      have h5 : (4 * num + 4) * Q ≤ e₁ * Q := Nat.mul_le_mul_right Q (by omega)
      have h6 : (4 * num + 5) * e₁ * Q ≤ (k_M - e_half) * Q := Nat.mul_le_mul_right Q h2
      linarith
    exact Nat.div_le_of_le_mul (by rw [mul_comm Q]; exact hle)
  · apply Nat.pow_le_pow_right (by decide)
    have h1 : L / (64 * Q * t₁) ≤ (4 * b * t₁) / (64 * Q * t₁) := Nat.div_le_div_right h4bt₁_ge
    have h2 : (4 * b * t₁) / (64 * Q * t₁) = b / (16 * Q) := by
      have hrew : 4 * b * t₁ = b * (4 * t₁) := by ring
      have hrew2 : 64 * Q * t₁ = (16 * Q) * (4 * t₁) := by ring
      rw [hrew, hrew2, Nat.mul_div_mul_right _ _ (by omega)]
    have h3 : b / (16 * Q) ≤ e_half / 2 + 1 := by
      have hdiv : 16 * Q * (b / (16 * Q)) ≤ b := Nat.mul_div_le b (16 * Q)
      have h4 : 16 * Q * (b / (16 * Q)) < 16 * Q * (e_half / 2 + 2) := by
        have hlt : 4 * Q * (e₁ + 1) ≤ 16 * Q * (e_half / 2 + 2) := by
          have : e₁ + 1 ≤ 4 * (e_half / 2 + 2) := by omega
          calc 4 * Q * (e₁ + 1) ≤ 4 * Q * (4 * (e_half / 2 + 2)) := Nat.mul_le_mul_left _ this
            _ = 16 * Q * (e_half / 2 + 2) := by ring
        exact lt_of_le_of_lt hdiv (lt_of_lt_of_le he₁_mul_ub hlt)
      have h5 : b / (16 * Q) < e_half / 2 + 2 := Nat.lt_of_mul_lt_mul_left h4
      omega
    omega

/-- One-step soundness of `zucStep2Val`: boosts `num / 1000 → (num + 1) / 1000`
for `550 ≤ num ≤ 985` with `t₂ = 12000`. -/
theorem zucStep2_sound {num L : ℕ}
    (hnum_lo : 550 ≤ num) (hnum_hi : num ≤ 985)
    (hL : 400000 * 2000 * 12000 ≤ L)
    (T : Finset ℕ) (π : ℕ → ℕ)
    (hπ_lt : ∀ x ∈ T, π x < 2 ^ L)
    (hπ_min : ∀ y, 2 ^ (num * L / 1000) * (T.filter fun x => π x = y).card ≤ T.card) :
    let t₂ := 12000
    let L_out := zucStep2OutLen t₂ L
    IsSomewhereCond T (8 * t₂) ((num + 1) * L_out / 1000) (2 ^ (L / (32 * 1000 * t₂)))
      (fun x j => zucStep2Val t₂ L (π x) j) := by
  set t₂ := 12000
  have hspec := stepBlockBits_spec (by decide : 1 ≤ t₂) (by omega : 60 * t₂ ≤ L)
  set p := safeASPrime (L / t₂)
  set b := stepBlockBits t₂ L
  have hp_prime : p.Prime := hspec.1
  have : Fact p.Prime := ⟨hp_prime⟩
  have h2b_le_pp : 2 ^ b ≤ p ^ p := hspec.2.2.2.1
  have hpp_lt_2b1 : p ^ p < 2 ^ (b + 1) := hspec.2.2.2.2.1
  have hb_lb_raw : (L / t₂) / 3 ≤ b := hspec.2.2.2.2.2.1
  have hb_ub : b ≤ L / t₂ := hspec.2.2.2.2.2.2
  have hb_ge : 200000000 ≤ b := by
    have h1 : 800000000 ≤ L / t₂ := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < t₂)]
      calc 800000000 * t₂ = 400000 * 2000 * 12000 := by norm_num
        _ ≤ L := hL
    omega
  have hb_pos : 0 < b := by omega
  have h4bt₂_ge : L ≤ 4 * b * t₂ := by
    have h1 : L / t₂ < 3 * b + 3 := by omega
    have h2 : L < (L / t₂ + 1) * t₂ := by
      have hdiv := Nat.div_add_mod L t₂
      have hmod := Nat.mod_lt L (by decide : 0 < t₂)
      omega
    have h3 : L / t₂ + 1 ≤ 4 * b := by omega
    exact le_of_lt (lt_of_lt_of_le h2 (Nat.mul_le_mul_right t₂ h3))
  set m := L / (3 * b)
  have hm_ge : 4000 ≤ m := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 3 * b)]
    have h1 : b * t₂ ≤ L := le_trans (Nat.mul_le_mul_right t₂ hb_ub) (Nat.div_mul_le_self L t₂)
    calc 4000 * (3 * b) = b * t₂ := by simp only [t₂]; ring
      _ ≤ L := h1
  have hm_le : m ≤ 4 * t₂ := by
    have h1 : m * (3 * b) ≤ L := Nat.div_mul_le_self L (3 * b)
    have h2 : m * (3 * b) ≤ (4 * t₂) * (3 * b) := by
      calc m * (3 * b) ≤ L := h1
        _ ≤ 4 * b * t₂ := h4bt₂_ge
        _ ≤ (4 * t₂) * (3 * b) := by
          have : 4 * b * t₂ = (4 * t₂) * b := by ring
          rw [this]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  have hfit : 3 * m * b ≤ L := by
    have h1 : m * (3 * b) ≤ L := Nat.div_mul_le_self L (3 * b)
    linarith
  have hrem_lt : L - 3 * m * b < 3 * b := by
    have hdiv := Nat.div_add_mod L (3 * b)
    have hmod := Nat.mod_lt L (by omega : 0 < 3 * b)
    have h1 : 3 * b * m = 3 * m * b := by ring
    rw [h1] at hdiv
    omega
  set e₂ := b / 2000
  have he₂_ge : 100000 ≤ e₂ := by omega
  have he₂_mul : 2000 * e₂ ≤ b := by omega
  have he₂_mul_ub : b < 2000 * (e₂ + 1) := by omega
  set k_trip := (3 * num - 1) * b / 1000
  set e_half := e₂ / 2
  set k_M := (4 * num + 8) * e₂
  set k_E := (6 * num - 6) * e₂
  have hk_trip_lb : (6 * num - 2) * e₂ ≤ k_trip := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 1000)]
    have h1 : (6 * num - 2) * e₂ * 1000 = (3 * num - 1) * (2000 * e₂) := by
      have : 6 * num - 2 = 2 * (3 * num - 1) := by omega
      rw [this]; ring
    rw [h1]
    exact Nat.mul_le_mul_left _ he₂_mul
  -- Substep 2A: `sliceTuple 3 b m`
  have hexp_2A : m * k_trip + (L - 3 * m * b) + b ≤ num * L / 1000 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 1000)]
    have hk_mul : k_trip * 1000 ≤ (3 * num - 1) * b := Nat.div_mul_le_self _ _
    have h1 : m * k_trip * 1000 ≤ m * ((3 * num - 1) * b) := by
      calc m * k_trip * 1000 = m * (k_trip * 1000) := by ring
        _ ≤ m * ((3 * num - 1) * b) := Nat.mul_le_mul_left m hk_mul
    have h2 : (m * k_trip + (L - 3 * m * b) + b) * 1000 ≤
        m * ((3 * num - 1) * b) + (L - 3 * m * b) * 1000 + b * 1000 := by
      rw [add_mul, add_mul]; exact Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
    have h3 : (1000 - num) * (L - 3 * m * b) ≤ 1000 * (3 * b) :=
      Nat.mul_le_mul (by omega) (le_of_lt hrem_lt)
    have h4 : 4000 * b ≤ m * b := Nat.mul_le_mul_right b hm_ge
    have h5 : m * ((3 * num - 1) * b) + m * b = 3 * m * b * num := by
      have : (3 * num - 1) + 1 = 3 * num := by omega
      calc m * ((3 * num - 1) * b) + m * b = m * b * ((3 * num - 1) + 1) := by ring
        _ = m * b * (3 * num) := by rw [this]
        _ = 3 * m * b * num := by ring
    have h6 : (L - 3 * m * b) * 1000 = (1000 - num) * (L - 3 * m * b) + num * (L - 3 * m * b) := by
      have : (1000 - num) + num = 1000 := by omega
      calc (L - 3 * m * b) * 1000 = ((1000 - num) + num) * (L - 3 * m * b) := by rw [this, mul_comm]
        _ = (1000 - num) * (L - 3 * m * b) + num * (L - 3 * m * b) := by ring
    have h7 : num * (L - 3 * m * b) + 3 * m * b * num = num * L := by
      have : (L - 3 * m * b) + 3 * m * b = L := Nat.sub_add_cancel hfit
      calc num * (L - 3 * m * b) + 3 * m * b * num = num * ((L - 3 * m * b) + 3 * m * b) := by ring
        _ = num * L := by rw [this]
    linarith
  have herr_2A : 2 ^ (e_half - 3) * (1 + m) ≤ 2 ^ e₂ := by
    have h1m : 1 + m < 2 ^ (e_half + 3) := lt_trans (by omega : 1 + m < e_half + 3) Nat.lt_two_pow_self
    calc 2 ^ (e_half - 3) * (1 + m) ≤ 2 ^ (e_half - 3) * 2 ^ (e_half + 3) :=
          Nat.mul_le_mul_left _ (le_of_lt h1m)
      _ = 2 ^ ((e_half - 3) + (e_half + 3)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ e₂ := Nat.pow_le_pow_right (by decide) (by omega)
  have h2A := sliceTuple_sound (by omega : 0 < m) hm_le hfit hexp_2A
    (by omega : e₂ ≤ b) herr_2A T π hπ_lt hπ_min
  -- Substep 2B: `c2OnTriple p b`
  have h2B : ∀ (T' : Finset ℕ) (π' : ℕ → ℕ),
      (∀ x ∈ T', π' x < 2 ^ (3 * b)) →
      (∀ w, 2 ^ (k_trip - e₂) * (T'.filter fun x => π' x = w).card ≤ T'.card) →
      IsSomewhereCond T' 2 (k_M - e_half) (2 ^ (e_half - 3))
        (fun x bit => c2OnTriple p b (π' x) bit) := by
    intro T' π' hπ'lt hπ'min
    apply c2OnTriple_sound (k_trip' := k_trip - e₂) (k_M := k_M) (k_E := k_E) (e_half := e_half) h2b_le_pp hpp_lt_2b1
    · have h1 : (6 * num - 6) * e₂ + 4 * e₂ = (6 * num - 2) * e₂ := by
        rw [← add_mul]; congr 1; omega
      have h2 : e₂ + e_half + 4 ≤ 4 * e₂ := by omega
      omega
    · omega
    · have hexp : 1 + k_M * 2 < k_E + b := by
        have h1 : k_M * 2 + 8 * e₂ ≤ k_E + 2000 * e₂ := by
          simp only [k_M, k_E]
          have hc : ((4 * num + 8) * 2 + 8) * e₂ ≤ ((6 * num - 6) + 2000) * e₂ :=
            Nat.mul_le_mul_right e₂ (by omega)
          linarith
        omega
      calc 2 * (2 ^ k_M) ^ 2 = 2 ^ (1 + k_M * 2) := by
            rw [← pow_mul, pow_add, pow_one]
        _ < 2 ^ (k_E + b) := Nat.pow_lt_pow_right (by decide) hexp
        _ = 2 ^ k_E * 2 ^ b := pow_add _ _ _
    · have hexp : 2 + (b + 1) * 3 + k_M * 2 < (k_E + b) * 2 := by
        have h1 : (b + 1) * 3 ≤ 6000 * e₂ + 6003 := by omega
        have h2 : 6000 * e₂ + k_M * 2 + 100 * e₂ ≤ (k_E + 2000 * e₂) * 2 := by
          simp only [k_M, k_E]
          have hc : (6000 + (4 * num + 8) * 2 + 100) * e₂ ≤ (((6 * num - 6) + 2000) * 2) * e₂ :=
            Nat.mul_le_mul_right e₂ (by omega)
          linarith
        have h3 : (k_E + 2000 * e₂) * 2 ≤ (k_E + b) * 2 := Nat.mul_le_mul_right 2 (by omega)
        omega
      calc 4 * (2 ^ (b + 1)) ^ 3 * (2 ^ k_M) ^ 2
          = 2 ^ (2 + (b + 1) * 3 + k_M * 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        _ < 2 ^ ((k_E + b) * 2) := Nat.pow_lt_pow_right (by decide) hexp
        _ = (2 ^ k_E * 2 ^ b) ^ 2 := by rw [← pow_add, pow_mul]
    · exact hπ'lt
    · exact hπ'min
  have hcomp := isSomewhereCond_comp (by decide : 0 < 4 * t₂) (by decide : 0 < 2)
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    (err_comb_pow2 (e_c := e_half - 4) (by omega) (by omega))
    (fun x _ r _ => by unfold sliceTuple; exact Nat.mod_lt _ (Nat.pow_pos (by decide)))
    h2A h2B
  have hD_eq : 4 * t₂ * 2 = 8 * t₂ := by decide
  rw [hD_eq] at hcomp
  have hm_eq : (if b = 0 then 0 else L / (3 * b)) = m := by rw [if_neg hb_pos.ne']
  have hf_eq : (fun x j => c2OnTriple p b (sliceTuple 3 b m (π x) (j % (4 * t₂))) (j / (4 * t₂))) =
      (fun x j => zucStep2Val t₂ L (π x) j) := by
    funext x j; unfold zucStep2Val; dsimp only; rw [hm_eq]
  rw [hf_eq] at hcomp
  apply isSomewhereCond_mono _ _ hcomp
  · have hle : (num + 1) * (2 * (b + 1)) ≤ (k_M - e_half) * 1000 := by
      have h1 : (num + 1) * (2 * (b + 1)) ≤ (num + 1) * (4000 * (e₂ + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : (4 * num + 7) * e₂ ≤ k_M - e_half := by
        simp only [k_M]
        have : (4 * num + 8) * e₂ = (4 * num + 7) * e₂ + e₂ := by ring
        omega
      have h3 : (num + 1) * (4000 * (e₂ + 1)) = (4 * num + 4) * e₂ * 1000 + (4 * num + 4) * 1000 := by ring
      have h4 : (4 * num + 7) * e₂ * 1000 = (4 * num + 4) * e₂ * 1000 + 3 * e₂ * 1000 := by ring
      have h5 : (4 * num + 4) * 1000 ≤ 3 * e₂ * 1000 := Nat.mul_le_mul_right 1000 (by omega)
      have h6 : (4 * num + 7) * e₂ * 1000 ≤ (k_M - e_half) * 1000 := Nat.mul_le_mul_right 1000 h2
      linarith
    exact Nat.div_le_of_le_mul (by rw [mul_comm 1000]; exact hle)
  · apply Nat.pow_le_pow_right (by decide)
    have h1 : L / (32 * 1000 * t₂) ≤ (4 * b * t₂) / (32 * 1000 * t₂) := Nat.div_le_div_right h4bt₂_ge
    have h2 : (4 * b * t₂) / (32 * 1000 * t₂) = b / 8000 := by
      have hrew : 4 * b * t₂ = b * (4 * t₂) := by ring
      have hrew2 : 32 * 1000 * t₂ = 8000 * (4 * t₂) := by ring
      rw [hrew, hrew2, Nat.mul_div_mul_right _ _ (by decide)]
    omega

/- ## Section 6: Symbolic Iteration (`zucIter1`, `zucIter2`) & Length Bounds -/

def zucIter1Len (t₁ : ℕ) : ℕ → ℕ → ℕ
  | 0, L => L
  | k + 1, L => zucIter1Len t₁ k (zucStep1OutLen t₁ L)

def zucIter1Val (t₁ : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, x, _ => x
  | k + 1, L, x, j =>
    zucIter1Val t₁ k (zucStep1OutLen t₁ L) (zucStep1Val t₁ L x (j % (12 * t₁))) (j / (12 * t₁))

def zucIter2Len (t₂ : ℕ) : ℕ → ℕ → ℕ
  | 0, L => L
  | k + 1, L => zucIter2Len t₂ k (zucStep2OutLen t₂ L)

def zucIter2Val (t₂ : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, x, _ => x
  | k + 1, L, x, j =>
    zucIter2Val t₂ k (zucStep2OutLen t₂ L) (zucStep2Val t₂ L x (j % (8 * t₂))) (j / (8 * t₂))

lemma zucStep1OutLen_bounds {t L : ℕ} (ht : 2 ≤ t) (hL : 60 * t ≤ L) :
    L / (4 * t) ≤ zucStep1OutLen t L ∧ zucStep1OutLen t L ≤ L := by
  have hsp := stepBlockBits_spec (by omega : 1 ≤ t) hL
  unfold zucStep1OutLen
  have h1 : (L / t) / 3 ≤ stepBlockBits t L := hsp.2.2.2.2.2.1
  have h2 : stepBlockBits t L ≤ L / t := hsp.2.2.2.2.2.2
  have h3 : L / (4 * t) ≤ (L / t) / 3 + 1 := by
    have hdiv : (L / (4 * t)) * (4 * t) ≤ L := Nat.div_mul_le_self L (4 * t)
    have hlt : L < (L / t + 1) * t := by
      have := Nat.div_add_mod L t; have := Nat.mod_lt L (by omega : 0 < t); nlinarith
    have h4 : 4 * (L / (4 * t)) ≤ L / t := by nlinarith
    omega
  constructor
  · omega
  · have hlt : L / t < L := Nat.div_lt_self (by omega) (by omega)
    omega

lemma zucStep2OutLen_bounds {t L : ℕ} (ht : 3 ≤ t) (hL : 60 * t ≤ L) :
    L / (2 * t) ≤ zucStep2OutLen t L ∧ zucStep2OutLen t L ≤ L := by
  have hsp := stepBlockBits_spec (by omega : 1 ≤ t) hL
  unfold zucStep2OutLen
  have h1 : (L / t) / 3 ≤ stepBlockBits t L := hsp.2.2.2.2.2.1
  have h2 : stepBlockBits t L ≤ L / t := hsp.2.2.2.2.2.2
  have h3 : L / (2 * t) ≤ 2 * ((L / t) / 3 + 1) := by
    have hdiv : (L / (2 * t)) * (2 * t) ≤ L := Nat.div_mul_le_self L (2 * t)
    have hlt : L < (L / t + 1) * t := by
      have := Nat.div_add_mod L t; have := Nat.mod_lt L (by omega : 0 < t); nlinarith
    have h4 : 2 * (L / (2 * t)) ≤ L / t := by nlinarith
    omega
  have h4 : 2 * (L / t + 1) ≤ L := by
    have hdiv : (L / t) * t ≤ L := Nat.div_mul_le_self L t
    nlinarith
  omega

/-- Inductive soundness of `k` steps of `zucIter1Val`. -/
theorem zucIter1_sound {β_inv : ℕ} (hβ : 2 ≤ β_inv) :
    let t₁ := 36000 * β_inv
    let Q := 6000 * β_inv
    ∀ k num L : ℕ,
      6000 ≤ num → num + k ≤ 3300 * β_inv + 1 →
      (4 * t₁) ^ k * (400000 * Q * t₁ * t₁) ≤ L →
      (L / (4 * t₁) ^ k ≤ zucIter1Len t₁ k L ∧ zucIter1Len t₁ k L ≤ L) ∧
      (∀ x < 2 ^ L, ∀ j < (12 * t₁) ^ k, zucIter1Val t₁ k L x j < 2 ^ zucIter1Len t₁ k L) ∧
      ∀ (T : Finset ℕ) (π : ℕ → ℕ),
        (∀ x ∈ T, π x < 2 ^ L) →
        (∀ y, 2 ^ (num * L / Q) * (T.filter fun x => π x = y).card ≤ T.card) →
        IsSomewhereCond T ((12 * t₁) ^ k) ((num + k) * zucIter1Len t₁ k L / Q)
          (2 ^ (L / ((4 * t₁) ^ k * (64 * Q * t₁)) - k))
          (fun x j => zucIter1Val t₁ k L (π x) j) := by
  intro t₁ Q k
  induction k with
  | zero =>
    intro num L _ _ _
    refine ⟨⟨by simp [zucIter1Len], by simp [zucIter1Len]⟩,
            fun x hx _ _ => by simpa [zucIter1Val, zucIter1Len] using hx, ?_⟩
    intro T π _ hmin
    refine ⟨T, fun _ => ⟨0, by simp⟩, Finset.Subset.refl T, by simp, fun j z => ?_⟩
    have hj : j = ⟨0, by simp⟩ := Fin.ext (by
      have hlt : j.val < 1 := by simpa only [pow_zero] using j.isLt
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt))
    subst hj
    have hfil1 : (T.filter fun x => (⟨0, by simp⟩ : Fin ((12 * t₁) ^ 0)) = ⟨0, by simp⟩) = T := by simp
    have hfil2 : (T.filter fun x => (⟨0, by simp⟩ : Fin ((12 * t₁) ^ 0)) = ⟨0, by simp⟩ ∧
        zucIter1Val t₁ 0 L (π x) 0 = z) = (T.filter fun x => π x = z) := by
      ext x; simp [zucIter1Val]
    dsimp only
    rw [hfil1, hfil2]
    simpa [zucIter1Len] using hmin z
  | succ k ih =>
    intro num L hnum_lo hnum_hi hL
    have ht₁_ge2 : 2 ≤ t₁ := by omega
    have h4t₁_pos : 0 < 4 * t₁ := by omega
    have hL_step : 400000 * Q * t₁ * t₁ ≤ L := by
      have h1 : 1 ≤ (4 * t₁) ^ (k + 1) := Nat.one_le_pow _ _ h4t₁_pos
      calc 400000 * Q * t₁ * t₁ = 1 * (400000 * Q * t₁ * t₁) := (one_mul _).symm
        _ ≤ (4 * t₁) ^ (k + 1) * (400000 * Q * t₁ * t₁) := Nat.mul_le_mul_right _ h1
        _ ≤ L := hL
    have hL60 : 60 * t₁ ≤ L := by
      have h60 : 60 ≤ 400000 * Q * t₁ := by
        calc 60 ≤ 400000 := by decide
          _ = 400000 * 1 * 1 := by ring
          _ ≤ 400000 * Q * t₁ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      exact le_trans (Nat.mul_le_mul_right t₁ h60) hL_step
    have hLbnd := zucStep1OutLen_bounds ht₁_ge2 hL60
    set L₁ := zucStep1OutLen t₁ L
    have hL₁_ge : (4 * t₁) ^ k * (400000 * Q * t₁ * t₁) ≤ L₁ := by
      have h1 : (4 * t₁) ^ k * (400000 * Q * t₁ * t₁) * (4 * t₁) ≤ L := by
        calc (4 * t₁) ^ k * (400000 * Q * t₁ * t₁) * (4 * t₁)
            = (4 * t₁) ^ (k + 1) * (400000 * Q * t₁ * t₁) := by rw [pow_succ]; ring
          _ ≤ L := hL
      have h2 : (4 * t₁) ^ k * (400000 * Q * t₁ * t₁) ≤ L / (4 * t₁) :=
        (Nat.le_div_iff_mul_le h4t₁_pos).mpr h1
      exact le_trans h2 hLbnd.1
    have hih := ih (num + 1) L₁ (by omega) (by omega) hL₁_ge
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · calc L / (4 * t₁) ^ (k + 1) = (L / (4 * t₁)) / (4 * t₁) ^ k := by
              rw [pow_succ', Nat.div_div_eq_div_mul]
          _ ≤ L₁ / (4 * t₁) ^ k := Nat.div_le_div_right hLbnd.1
          _ ≤ zucIter1Len t₁ k L₁ := hih.1.1
      · exact le_trans hih.1.2 hLbnd.2
    · intro x hx j hj
      exact hih.2.1 (zucStep1Val t₁ L x (j % (12 * t₁))) (zucStep1Val_lt (by omega) hL60 x _)
        (j / (12 * t₁)) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hj))
    · intro T π hπ_lt hπ_min
      have hstep1 := zucStep1_sound hβ hnum_lo (by omega) hL_step T π hπ_lt hπ_min
      set eA := L / (64 * Q * t₁)
      set eB := L₁ / ((4 * t₁) ^ k * (64 * Q * t₁)) - k
      set eC := L / ((4 * t₁) ^ (k + 1) * (64 * Q * t₁)) - (k + 1)
      have h64_pos : 0 < 64 * Q * t₁ := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
      have hpos : k + 1 ≤ L / ((4 * t₁) ^ (k + 1) * (64 * Q * t₁)) := by
        have hk_le : k + 1 ≤ t₁ := by omega
        have h1 : (k + 1) * (64 * Q * t₁) ≤ 400000 * Q * t₁ * t₁ := by
          have h1' : (k + 1) * (64 * Q * t₁) ≤ t₁ * (64 * Q * t₁) := Nat.mul_le_mul_right _ hk_le
          have h2' : 64 * (Q * t₁ * t₁) ≤ 400000 * (Q * t₁ * t₁) := Nat.mul_le_mul_right _ (by decide)
          linarith
        have hle : (k + 1) * ((4 * t₁) ^ (k + 1) * (64 * Q * t₁)) ≤ L := by
          calc (k + 1) * ((4 * t₁) ^ (k + 1) * (64 * Q * t₁))
              = (4 * t₁) ^ (k + 1) * ((k + 1) * (64 * Q * t₁)) := by ring
            _ ≤ (4 * t₁) ^ (k + 1) * (400000 * Q * t₁ * t₁) := Nat.mul_le_mul_left _ h1
            _ ≤ L := hL
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.pow_pos h4t₁_pos) h64_pos)).mpr hle
      have heC_le_B : eC + 1 ≤ eB := by
        have h1 : L / ((4 * t₁) ^ (k + 1) * (64 * Q * t₁)) ≤ L₁ / ((4 * t₁) ^ k * (64 * Q * t₁)) := by
          have hrew : (4 * t₁) ^ (k + 1) * (64 * Q * t₁) = (4 * t₁) * ((4 * t₁) ^ k * (64 * Q * t₁)) := by
            rw [pow_succ']; ring
          rw [hrew, ← Nat.div_div_eq_div_mul]
          exact Nat.div_le_div_right hLbnd.1
        omega
      have heC_le_A : eC + 1 ≤ eA := by
        have h1 : L / ((4 * t₁) ^ (k + 1) * (64 * Q * t₁)) ≤ L / (64 * Q * t₁) :=
          Nat.div_le_div_left (Nat.le_mul_of_pos_left _ (Nat.pow_pos h4t₁_pos)) h64_pos
        omega
      have hcomp := isSomewhereCond_comp (by omega : 0 < 12 * t₁) (Nat.pow_pos (by omega : 0 < 12 * t₁))
        (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        (err_comb_pow2 heC_le_A heC_le_B)
        (fun x _ j _ => zucStep1Val_lt (by omega) hL60 (π x) j)
        hstep1 hih.2.2
      have hD_eq : 12 * t₁ * (12 * t₁) ^ k = (12 * t₁) ^ (k + 1) := (pow_succ' _ _).symm
      have hnum_eq : num + 1 + k = num + (k + 1) := by omega
      rw [hD_eq, hnum_eq] at hcomp
      exact hcomp

/-- Inductive soundness of `k` steps of `zucIter2Val`. -/
theorem zucIter2_sound :
    let t₂ := 12000
    ∀ k num L : ℕ,
      550 ≤ num → num + k ≤ 986 →
      (2 * t₂) ^ k * (400000 * 2000 * t₂) ≤ L →
      (L / (2 * t₂) ^ k ≤ zucIter2Len t₂ k L ∧ zucIter2Len t₂ k L ≤ L) ∧
      (∀ x < 2 ^ L, ∀ j < (8 * t₂) ^ k, zucIter2Val t₂ k L x j < 2 ^ zucIter2Len t₂ k L) ∧
      ∀ (T : Finset ℕ) (π : ℕ → ℕ),
        (∀ x ∈ T, π x < 2 ^ L) →
        (∀ y, 2 ^ (num * L / 1000) * (T.filter fun x => π x = y).card ≤ T.card) →
        IsSomewhereCond T ((8 * t₂) ^ k) ((num + k) * zucIter2Len t₂ k L / 1000)
          (2 ^ (L / ((2 * t₂) ^ k * (32 * 1000 * t₂)) - k))
          (fun x j => zucIter2Val t₂ k L (π x) j) := by
  intro t₂ k
  induction k with
  | zero =>
    intro num L _ _ _
    refine ⟨⟨by simp [zucIter2Len], by simp [zucIter2Len]⟩,
            fun x hx _ _ => by simpa [zucIter2Val, zucIter2Len] using hx, ?_⟩
    intro T π _ hmin
    refine ⟨T, fun _ => ⟨0, by simp⟩, Finset.Subset.refl T, by simp, fun j z => ?_⟩
    have hj : j = ⟨0, by simp⟩ := Fin.ext (by
      have hlt : j.val < 1 := by simpa only [pow_zero] using j.isLt
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt))
    subst hj
    have hfil1 : (T.filter fun x => (⟨0, by simp⟩ : Fin ((8 * t₂) ^ 0)) = ⟨0, by simp⟩) = T := by simp
    have hfil2 : (T.filter fun x => (⟨0, by simp⟩ : Fin ((8 * t₂) ^ 0)) = ⟨0, by simp⟩ ∧
        zucIter2Val t₂ 0 L (π x) 0 = z) = (T.filter fun x => π x = z) := by
      ext x; simp [zucIter2Val]
    dsimp only
    rw [hfil1, hfil2]
    simpa [zucIter2Len] using hmin z
  | succ k ih =>
    intro num L hnum_lo hnum_hi hL
    have h2t₂_pos : 0 < 2 * t₂ := by decide
    have hL_step : 400000 * 2000 * t₂ ≤ L := by
      have h1 : 1 ≤ (2 * t₂) ^ (k + 1) := Nat.one_le_pow _ _ h2t₂_pos
      calc 400000 * 2000 * t₂ = 1 * (400000 * 2000 * t₂) := (one_mul _).symm
        _ ≤ (2 * t₂) ^ (k + 1) * (400000 * 2000 * t₂) := Nat.mul_le_mul_right _ h1
        _ ≤ L := hL
    have hL60 : 60 * t₂ ≤ L := le_trans (by decide : 60 * 12000 ≤ 400000 * 2000 * 12000) hL_step
    have hLbnd := zucStep2OutLen_bounds (by decide : 3 ≤ t₂) hL60
    set L₁ := zucStep2OutLen t₂ L
    have hL₁_ge : (2 * t₂) ^ k * (400000 * 2000 * t₂) ≤ L₁ := by
      have h1 : (2 * t₂) ^ k * (400000 * 2000 * t₂) * (2 * t₂) ≤ L := by
        calc (2 * t₂) ^ k * (400000 * 2000 * t₂) * (2 * t₂)
            = (2 * t₂) ^ (k + 1) * (400000 * 2000 * t₂) := by rw [pow_succ]; ring
          _ ≤ L := hL
      exact le_trans ((Nat.le_div_iff_mul_le h2t₂_pos).mpr h1) hLbnd.1
    have hih := ih (num + 1) L₁ (by omega) (by omega) hL₁_ge
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · calc L / (2 * t₂) ^ (k + 1) = (L / (2 * t₂)) / (2 * t₂) ^ k := by
              rw [pow_succ', Nat.div_div_eq_div_mul]
          _ ≤ L₁ / (2 * t₂) ^ k := Nat.div_le_div_right hLbnd.1
          _ ≤ zucIter2Len t₂ k L₁ := hih.1.1
      · exact le_trans hih.1.2 hLbnd.2
    · intro x hx j hj
      exact hih.2.1 (zucStep2Val t₂ L x (j % (8 * t₂))) (zucStep2Val_lt (by decide) hL60 x _)
        (j / (8 * t₂)) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hj))
    · intro T π hπ_lt hπ_min
      have hstep2 := zucStep2_sound hnum_lo (by omega) hL_step T π hπ_lt hπ_min
      set eA := L / (32 * 1000 * t₂)
      set eB := L₁ / ((2 * t₂) ^ k * (32 * 1000 * t₂)) - k
      set eC := L / ((2 * t₂) ^ (k + 1) * (32 * 1000 * t₂)) - (k + 1)
      have hpos : k + 1 ≤ L / ((2 * t₂) ^ (k + 1) * (32 * 1000 * t₂)) := by
        have hk_le : k + 1 ≤ 440 := by omega
        have h1 : (k + 1) * (32 * 1000 * t₂) ≤ 400000 * 2000 * t₂ := by
          exact le_trans (Nat.mul_le_mul_right _ hk_le) (by decide)
        have hle : (k + 1) * ((2 * t₂) ^ (k + 1) * (32 * 1000 * t₂)) ≤ L := by
          calc (k + 1) * ((2 * t₂) ^ (k + 1) * (32 * 1000 * t₂))
              = (2 * t₂) ^ (k + 1) * ((k + 1) * (32 * 1000 * t₂)) := by ring
            _ ≤ (2 * t₂) ^ (k + 1) * (400000 * 2000 * t₂) := Nat.mul_le_mul_left _ h1
            _ ≤ L := hL
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.pow_pos h2t₂_pos) (by decide))).mpr hle
      have heC_le_B : eC + 1 ≤ eB := by
        have h1 : L / ((2 * t₂) ^ (k + 1) * (32 * 1000 * t₂)) ≤ L₁ / ((2 * t₂) ^ k * (32 * 1000 * t₂)) := by
          have hrew : (2 * t₂) ^ (k + 1) * (32 * 1000 * t₂) = (2 * t₂) * ((2 * t₂) ^ k * (32 * 1000 * t₂)) := by
            rw [pow_succ']; ring
          rw [hrew, ← Nat.div_div_eq_div_mul]
          exact Nat.div_le_div_right hLbnd.1
        omega
      have heC_le_A : eC + 1 ≤ eA := by
        have h1 : L / ((2 * t₂) ^ (k + 1) * (32 * 1000 * t₂)) ≤ L / (32 * 1000 * t₂) :=
          Nat.div_le_div_left (Nat.le_mul_of_pos_left _ (Nat.pow_pos h2t₂_pos)) (by decide)
        omega
      have hcomp := isSomewhereCond_comp (by decide : 0 < 8 * t₂) (Nat.pow_pos (by decide : 0 < 8 * t₂))
        (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        (err_comb_pow2 heC_le_A heC_le_B)
        (fun x _ j _ => zucStep2Val_lt (by decide) hL60 (π x) j)
        hstep2 hih.2.2
      have hD_eq : 8 * t₂ * (8 * t₂) ^ k = (8 * t₂) ^ (k + 1) := (pow_succ' _ _).symm
      have hnum_eq : num + 1 + k = num + (k + 1) := by omega
      rw [hD_eq, hnum_eq] at hcomp
      exact hcomp

/- ## Section 7: `CohenPT` Polynomial-Time Proofs for `zuc` -/

section PolyTime

open ComplexityTheory BitstringEncoding CohenPT

variable [CohenPTToolkit]

/-- Unary-length version of `zucStep1` for clean `IsPolyTime` recursion:
takes `(u, x, j)` where `L = u.size - 1`, outputs `(2 ^ L', x', j / (12 * t₁))`. -/
def zucStep1Unary (t₁ : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let L := s.1.size - 1
  (2 ^ zucStep1OutLen t₁ L, zucStep1Val t₁ L s.2.1 (s.2.2 % (12 * t₁)), s.2.2 / (12 * t₁))

def zucStep2Unary (t₂ : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let L := s.1.size - 1
  (2 ^ zucStep2OutLen t₂ L, zucStep2Val t₂ L s.2.1 (s.2.2 % (8 * t₂)), s.2.2 / (8 * t₂))

def zucIter1Unary (t₁ : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, s => s
  | k + 1, s => zucIter1Unary t₁ k (zucStep1Unary t₁ s)

def zucIter2Unary (t₂ : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, s => s
  | k + 1, s => zucIter2Unary t₂ k (zucStep2Unary t₂ s)

omit [CohenPTToolkit] in
lemma size_two_pow_sub_one (L : ℕ) : (2 ^ L).size - 1 = L := by
  rw [Nat.size_pow]; omega

omit [CohenPTToolkit] in
lemma zucIter1Unary_eq (t₁ : ℕ) :
    ∀ k L x j : ℕ,
      zucIter1Unary t₁ k (2 ^ L, x, j) =
        (2 ^ zucIter1Len t₁ k L, zucIter1Val t₁ k L x j, j / (12 * t₁) ^ k)
  | 0, L, x, j => by simp [zucIter1Unary, zucIter1Len, zucIter1Val]
  | k + 1, L, x, j => by
    simp only [zucIter1Unary, zucStep1Unary, size_two_pow_sub_one, zucIter1Len, zucIter1Val]
    rw [zucIter1Unary_eq t₁ k]
    congr 1; congr 1
    rw [Nat.div_div_eq_div_mul, pow_succ']

omit [CohenPTToolkit] in
lemma zucIter2Unary_eq (t₂ : ℕ) :
    ∀ k L x j : ℕ,
      zucIter2Unary t₂ k (2 ^ L, x, j) =
        (2 ^ zucIter2Len t₂ k L, zucIter2Val t₂ k L x j, j / (8 * t₂) ^ k)
  | 0, L, x, j => by simp [zucIter2Unary, zucIter2Len, zucIter2Val]
  | k + 1, L, x, j => by
    simp only [zucIter2Unary, zucStep2Unary, size_two_pow_sub_one, zucIter2Len, zucIter2Val]
    rw [zucIter2Unary_eq t₂ k]
    congr 1; congr 1
    rw [Nat.div_div_eq_div_mul, pow_succ']

private lemma runs_safeASPrime {X A : Type} [BitstringEncoding A] {e : X → A}
    {L_blk : X → ℕ} (hL : Runs e L_blk) (hLle : ∀ x, L_blk x ≤ len (e x)) (hpos : ∀ x, 0 < len (e x)) :
    Runs e (fun x => safeASPrime (L_blk x)) := by
  have hcond : Runs e (fun x => decide (59 < L_blk x)) := (Runs.const 59).lt hL
  have hch := LeafDAS.runs_chooseASPrime hL hLle hpos
  exact (hcond.branch hch (Runs.const 1)).eqv (fun x => by
    unfold safeASPrime
    by_cases h : 60 ≤ L_blk x <;> simp [h, show (59 < L_blk x ↔ 60 ≤ L_blk x) by omega])

omit [CohenPTToolkit] in
private lemma len_triple_ge_fst (s : ℕ × ℕ × ℕ) :
    s.1.size ≤ len s ∧ 1 ≤ len s := by
  have h1 : len s = 2 * len s.1 + 1 + len s.2 := len_pair s.1 s.2
  have h2 : len s.1 = s.1.size := len_nat s.1
  omega

lemma zucStep1Unary_pt (t₁ : ℕ) (ht₁ : 2 ≤ t₁) : IsPolyTime (zucStep1Unary t₁) := by
  set e : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) := id
  have hself : Runs e id := Runs.self e
  have hu : Runs e (fun s : ℕ × ℕ × ℕ => s.1) := hself.comp PT.fst
  have hx : Runs e (fun s : ℕ × ℕ × ℕ => s.2.1) := hself.comp (PT.comp PT.fst PT.snd)
  have hj : Runs e (fun s : ℕ × ℕ × ℕ => s.2.2) := hself.comp (PT.comp PT.snd PT.snd)
  have hL : Runs e (fun s : ℕ × ℕ × ℕ => s.1.size - 1) := hu.size.sub (Runs.const 1)
  have hLle : ∀ s : ℕ × ℕ × ℕ, s.1.size - 1 ≤ len s := fun s => by have := len_triple_ge_fst s; omega
  have hpos : ∀ s : ℕ × ℕ × ℕ, 0 < len s := fun s => by have := len_triple_ge_fst s; omega
  have hLblk : Runs e (fun s : ℕ × ℕ × ℕ => (s.1.size - 1) / t₁) := hL.div (Runs.const t₁)
  have hLblk_le : ∀ s : ℕ × ℕ × ℕ, (s.1.size - 1) / t₁ ≤ len s :=
    fun s => le_trans (Nat.div_le_self _ _) (hLle s)
  have hp : Runs e (fun s : ℕ × ℕ × ℕ => safeASPrime ((s.1.size - 1) / t₁)) :=
    runs_safeASPrime hLblk hLblk_le hpos
  have hple : ∀ s : ℕ × ℕ × ℕ, safeASPrime ((s.1.size - 1) / t₁) ≤ len s := by
    intro s
    have h1 := safeASPrime_le ((s.1.size - 1) / t₁)
    have h2 := hLblk_le s; have h3 := hpos s
    omega
  have hpp_le : ∀ s : ℕ × ℕ × ℕ, safeASPrime ((s.1.size - 1) / t₁) ^ safeASPrime ((s.1.size - 1) / t₁) ≤ 2 ^ len s := by
    intro s
    exact le_trans (safeASPrime_pow_le _) (Nat.pow_le_pow_right (by decide) (hLblk_le s))
  have hpp : Runs e (fun s : ℕ × ℕ × ℕ => safeASPrime ((s.1.size - 1) / t₁) ^ safeASPrime ((s.1.size - 1) / t₁)) :=
    hp.pow hp hple (fun s => le_trans (hple s) (le_of_lt Nat.lt_two_pow_self))
  have hb : Runs e (fun s : ℕ × ℕ × ℕ => stepBlockBits t₁ (s.1.size - 1)) := hpp.size.sub (Runs.const 1)
  have hble : ∀ s : ℕ × ℕ × ℕ, stepBlockBits t₁ (s.1.size - 1) ≤ (s.1.size - 1) / t₁ :=
    fun s => stepBlockBits_le t₁ _
  have h2b_le : ∀ s : ℕ × ℕ × ℕ, 2 * stepBlockBits t₁ (s.1.size - 1) ≤ len s := by
    intro s
    have h1 := hble s; have h2 := hLle s
    have h3 : 2 * ((s.1.size - 1) / t₁) ≤ s.1.size - 1 := by
      have := Nat.div_mul_le_self (s.1.size - 1) t₁
      nlinarith
    omega
  have hm : Runs e (fun s : ℕ × ℕ × ℕ =>
      if stepBlockBits t₁ (s.1.size - 1) = 0 then 0 else (s.1.size - 1) / (2 * stepBlockBits t₁ (s.1.size - 1))) :=
    ((hb.eq (Runs.const 0)).branch (Runs.const 0) (hL.div ((Runs.const 2).mul hb))).eqv
      (fun s => by simp only [decide_eq_true_eq])
  have hr_raw : Runs e (fun s : ℕ × ℕ × ℕ => (s.2.2 % (12 * t₁)) % (3 * t₁)) :=
    (hj.mod (Runs.const (12 * t₁))).mod (Runs.const (3 * t₁))
  have hr : Runs e (fun s : ℕ × ℕ × ℕ =>
      let b := stepBlockBits t₁ (s.1.size - 1)
      let m := if b = 0 then 0 else (s.1.size - 1) / (2 * b)
      if (s.2.2 % (12 * t₁)) % (3 * t₁) < m then (s.2.2 % (12 * t₁)) % (3 * t₁) else 0) :=
    ((hr_raw.lt hm).branch hr_raw (Runs.const 0)).eqv
      (fun s => by simp only [decide_eq_true_eq])
  have hbit : Runs e (fun s : ℕ × ℕ × ℕ => (s.2.2 % (12 * t₁)) / (3 * t₁)) :=
    (hj.mod (Runs.const (12 * t₁))).div (Runs.const (3 * t₁))
  have hshift_le : ∀ s : ℕ × ℕ × ℕ,
      let b := stepBlockBits t₁ (s.1.size - 1)
      let m := if b = 0 then 0 else (s.1.size - 1) / (2 * b)
      let r := if (s.2.2 % (12 * t₁)) % (3 * t₁) < m then (s.2.2 % (12 * t₁)) % (3 * t₁) else 0
      2 * r * b ≤ len s := by
    intro s
    dsimp only
    by_cases hb0 : stepBlockBits t₁ (s.1.size - 1) = 0
    · simp only [hb0, mul_zero, Nat.zero_le]
    · simp only [hb0, ↓reduceIte]
      split_ifs with hlt
      · have h1 : ((s.2.2 % (12 * t₁)) % (3 * t₁)) * (2 * stepBlockBits t₁ (s.1.size - 1)) ≤ s.1.size - 1 :=
          le_trans (Nat.mul_le_mul_right _ (le_of_lt hlt)) (Nat.div_mul_le_self _ _)
        have h2 := hLle s
        linarith
      · simp only [mul_zero, zero_mul, Nat.zero_le]
  have hpow_shift : Runs e (fun s : ℕ × ℕ × ℕ =>
      let b := stepBlockBits t₁ (s.1.size - 1)
      let m := if b = 0 then 0 else (s.1.size - 1) / (2 * b)
      let r := if (s.2.2 % (12 * t₁)) % (3 * t₁) < m then (s.2.2 % (12 * t₁)) % (3 * t₁) else 0
      2 ^ (2 * r * b)) :=
    Runs.two (((Runs.const 2).mul hr).mul hb) hshift_le hpos
  have hpow_2b : Runs e (fun s : ℕ × ℕ × ℕ => 2 ^ (2 * stepBlockBits t₁ (s.1.size - 1))) :=
    Runs.two ((Runs.const 2).mul hb) h2b_le hpos
  have hpow_b : Runs e (fun s : ℕ × ℕ × ℕ => 2 ^ stepBlockBits t₁ (s.1.size - 1)) :=
    Runs.two hb (fun s => le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (h2b_le s)) hpos
  have hw := (hx.div hpow_shift).mod hpow_2b
  have ha := hw.mod hpow_b
  have hc := (hw.div hpow_b).mod hpow_b
  have hadd := LeafDAS.runs_asAdd hp ha hc hple hpp_le
  have hmul := LeafDAS.runs_asMul hp ha hc hple hpp_le
  have hval := (hbit.eq (Runs.const 0)).branch ha
    ((hbit.eq (Runs.const 1)).branch hc
      ((hbit.eq (Runs.const 2)).branch hadd hmul))
  have hunext := (Runs.const 2).mul hpow_b
  have hjnext := hj.div (Runs.const (12 * t₁))
  have hall : Runs e (zucStep1Unary t₁) := (hunext.pair (hval.pair hjnext)).eqv (fun s => by
    simp only [zucStep1Unary, zucStep1OutLen, zucStep1Val, c1OnPair, sliceTuple,
      decide_eq_true_eq, pow_succ'])
  obtain ⟨g, hg, heq⟩ := hall
  have : g = zucStep1Unary t₁ := funext heq
  rwa [← this]

lemma zucStep2Unary_pt (t₂ : ℕ) (ht₂ : 3 ≤ t₂) : IsPolyTime (zucStep2Unary t₂) := by
  set e : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) := id
  have hself : Runs e id := Runs.self e
  have hu : Runs e (fun s : ℕ × ℕ × ℕ => s.1) := hself.comp PT.fst
  have hx : Runs e (fun s : ℕ × ℕ × ℕ => s.2.1) := hself.comp (PT.comp PT.fst PT.snd)
  have hj : Runs e (fun s : ℕ × ℕ × ℕ => s.2.2) := hself.comp (PT.comp PT.snd PT.snd)
  have hL : Runs e (fun s : ℕ × ℕ × ℕ => s.1.size - 1) := hu.size.sub (Runs.const 1)
  have hLle : ∀ s : ℕ × ℕ × ℕ, s.1.size - 1 ≤ len s := fun s => by have := len_triple_ge_fst s; omega
  have hpos : ∀ s : ℕ × ℕ × ℕ, 0 < len s := fun s => by have := len_triple_ge_fst s; omega
  have hLblk : Runs e (fun s : ℕ × ℕ × ℕ => (s.1.size - 1) / t₂) := hL.div (Runs.const t₂)
  have hLblk_le : ∀ s : ℕ × ℕ × ℕ, (s.1.size - 1) / t₂ ≤ len s :=
    fun s => le_trans (Nat.div_le_self _ _) (hLle s)
  have hp := runs_safeASPrime hLblk hLblk_le hpos
  have hple : ∀ s : ℕ × ℕ × ℕ, safeASPrime ((s.1.size - 1) / t₂) ≤ len s := by
    intro s; have := safeASPrime_le ((s.1.size - 1) / t₂); have := hLblk_le s; have := hpos s; omega
  have hpp_le : ∀ s : ℕ × ℕ × ℕ, safeASPrime ((s.1.size - 1) / t₂) ^ safeASPrime ((s.1.size - 1) / t₂) ≤ 2 ^ len s :=
    fun s => le_trans (safeASPrime_pow_le _) (Nat.pow_le_pow_right (by decide) (hLblk_le s))
  have hpp := hp.pow hp hple (fun s => le_trans (hple s) (le_of_lt Nat.lt_two_pow_self))
  have hb : Runs e (fun s : ℕ × ℕ × ℕ => stepBlockBits t₂ (s.1.size - 1)) := hpp.size.sub (Runs.const 1)
  have h3b_le : ∀ s : ℕ × ℕ × ℕ, 3 * stepBlockBits t₂ (s.1.size - 1) ≤ len s := by
    intro s
    have h1 := stepBlockBits_le t₂ (s.1.size - 1)
    have h2 := hLle s
    have h3 : 3 * ((s.1.size - 1) / t₂) ≤ s.1.size - 1 := by
      have := Nat.div_mul_le_self (s.1.size - 1) t₂
      nlinarith
    omega
  have hm : Runs e (fun s : ℕ × ℕ × ℕ =>
      if stepBlockBits t₂ (s.1.size - 1) = 0 then 0 else (s.1.size - 1) / (3 * stepBlockBits t₂ (s.1.size - 1))) :=
    ((hb.eq (Runs.const 0)).branch (Runs.const 0) (hL.div ((Runs.const 3).mul hb))).eqv
      (fun s => by simp only [decide_eq_true_eq])
  have hr_raw := (hj.mod (Runs.const (8 * t₂))).mod (Runs.const (4 * t₂))
  have hr : Runs e (fun s : ℕ × ℕ × ℕ =>
      let b := stepBlockBits t₂ (s.1.size - 1)
      let m := if b = 0 then 0 else (s.1.size - 1) / (3 * b)
      if (s.2.2 % (8 * t₂)) % (4 * t₂) < m then (s.2.2 % (8 * t₂)) % (4 * t₂) else 0) :=
    ((hr_raw.lt hm).branch hr_raw (Runs.const 0)).eqv
      (fun s => by simp only [decide_eq_true_eq])
  have hbit := (hj.mod (Runs.const (8 * t₂))).div (Runs.const (4 * t₂))
  have hshift_le : ∀ s : ℕ × ℕ × ℕ,
      let b := stepBlockBits t₂ (s.1.size - 1)
      let m := if b = 0 then 0 else (s.1.size - 1) / (3 * b)
      let r := if (s.2.2 % (8 * t₂)) % (4 * t₂) < m then (s.2.2 % (8 * t₂)) % (4 * t₂) else 0
      3 * r * b ≤ len s := by
    intro s; dsimp only
    by_cases hb0 : stepBlockBits t₂ (s.1.size - 1) = 0
    · simp only [hb0, mul_zero, Nat.zero_le]
    · simp only [hb0, ↓reduceIte]
      split_ifs with hlt
      · have h1 : ((s.2.2 % (8 * t₂)) % (4 * t₂)) * (3 * stepBlockBits t₂ (s.1.size - 1)) ≤ s.1.size - 1 :=
          le_trans (Nat.mul_le_mul_right _ (le_of_lt hlt)) (Nat.div_mul_le_self _ _)
        have h2 := hLle s
        linarith
      · simp only [mul_zero, zero_mul, Nat.zero_le]
  have hpow_shift := Runs.two (((Runs.const 3).mul hr).mul hb) hshift_le hpos
  have hpow_3b := Runs.two ((Runs.const 3).mul hb) h3b_le hpos
  have hpow_b := Runs.two hb (fun s => le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) (h3b_le s)) hpos
  have hpow_2b := hpow_b.mul hpow_b
  have hpow_b1 := (Runs.const 2).mul hpow_b
  have hw := (hx.div hpow_shift).mod hpow_3b
  have ha := hw.mod hpow_b
  have hb0 := (hw.div hpow_b).mod hpow_b
  have hc := (hw.div hpow_2b).mod hpow_b
  have habc := LeafDAS.runs_asAdd hp (LeafDAS.runs_asMul hp ha hb0 hple hpp_le) hc hple hpp_le
  have hval := (hbit.eq (Runs.const 0)).branch
    (hb0.add (habc.mul hpow_b1))
    (ha.add (hc.mul hpow_b1))
  have hunext := hpow_b1.mul hpow_b1
  have hjnext := hj.div (Runs.const (8 * t₂))
  have hall : Runs e (zucStep2Unary t₂) := (hunext.pair (hval.pair hjnext)).eqv (fun s => by
    have hp2b : 2 ^ stepBlockBits t₂ (s.1.size - 1) * 2 ^ stepBlockBits t₂ (s.1.size - 1) =
        2 ^ (2 * stepBlockBits t₂ (s.1.size - 1)) := by rw [← pow_add, two_mul]
    have hpb1 : 2 * 2 ^ stepBlockBits t₂ (s.1.size - 1) = 2 ^ (stepBlockBits t₂ (s.1.size - 1) + 1) :=
      (pow_succ' _ _).symm
    have hpb2 : 2 ^ (stepBlockBits t₂ (s.1.size - 1) + 1) * 2 ^ (stepBlockBits t₂ (s.1.size - 1) + 1) =
        2 ^ (2 * (stepBlockBits t₂ (s.1.size - 1) + 1)) := by
      rw [← pow_add, two_mul]
    simp only [zucStep2Unary, zucStep2OutLen, zucStep2Val, c2OnTriple, sliceTuple,
      decide_eq_true_eq, hp2b, hpb1, hpb2])
  obtain ⟨g, hg, heq⟩ := hall
  have : g = zucStep2Unary t₂ := funext heq
  rwa [← this]

lemma zucIter1Unary_pt (t₁ : ℕ) (ht₁ : 2 ≤ t₁) (k : ℕ) : IsPolyTime (zucIter1Unary t₁ k) := by
  induction k with
  | zero => exact PT.id'
  | succ k ih =>
    change IsPolyTime (fun s => zucIter1Unary t₁ k (zucStep1Unary t₁ s))
    exact PT.comp ih (zucStep1Unary_pt t₁ ht₁)

lemma zucIter2Unary_pt (t₂ : ℕ) (ht₂ : 3 ≤ t₂) (k : ℕ) : IsPolyTime (zucIter2Unary t₂ k) := by
  induction k with
  | zero => exact PT.id'
  | succ k ih =>
    change IsPolyTime (fun s => zucIter2Unary t₂ k (zucStep2Unary t₂ s))
    exact PT.comp ih (zucStep2Unary_pt t₂ ht₂)

/- ## Section 8: Main Theorem `zuc_exists` (`Toolkit → zuc`) -/

omit [CohenPTToolkit] in
private lemma err_sub_ge {n A c_e K : ℕ} (hA : 0 < A) (hce : 0 < c_e)
    (h1 : 4 * A ≤ c_e) (hbig : 4 * (K + 10) * c_e ≤ n) :
    n / c_e + 1 ≤ n / A - K := by
  have hdiv1 : 4 * (n / c_e) ≤ n / A := by
    rw [Nat.le_div_iff_mul_le hA]
    calc 4 * (n / c_e) * A = (n / c_e) * (4 * A) := by ring
      _ ≤ (n / c_e) * c_e := Nat.mul_le_mul_left _ h1
      _ ≤ n := Nat.div_mul_le_self n c_e
  have hdiv2 : K + 10 ≤ n / c_e := by
    rw [Nat.le_div_iff_mul_le hce]
    have h4 : (K + 10) * c_e ≤ 4 * (K + 10) * c_e := by
      calc (K + 10) * c_e = 1 * ((K + 10) * c_e) := (one_mul _).symm
        _ ≤ 4 * ((K + 10) * c_e) := Nat.mul_le_mul_right _ (by decide)
        _ = 4 * (K + 10) * c_e := by ring
    exact le_trans h4 hbig
  omega

/-- Top-level `zucFull` definition parameterized by `(t₁ k₁ k₂)` so `Nat.sub` never appears
in the recursion argument of `zucIter1Unary`. -/
def zucFullFn (t₁ k₁ k₂ : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let D₁ := (12 * t₁) ^ k₁
  let s1 := zucIter1Unary t₁ k₁ (s.1, s.2.1, s.2.2 % D₁)
  zucIter2Unary 12000 k₂ (s1.1, s1.2.1, s.2.2 / D₁)

def zucLenFn (t₁ k₁ k₂ : ℕ) (u : ℕ) : ℕ := (zucFullFn t₁ k₁ k₂ (u, 0, 0)).1
def zucOutFn (t₁ k₁ k₂ : ℕ) (s : ℕ × ℕ × ℕ) : ℕ := (zucFullFn t₁ k₁ k₂ s).2.1

private lemma zucFullFn_pt (t₁ k₁ k₂ : ℕ) (ht₁ : 2 ≤ t₁) :
    IsPolyTime (zucFullFn t₁ k₁ k₂) := by
  let D₁ := (12 * t₁) ^ k₁
  have h1 : IsPolyTime (fun s : ℕ × ℕ × ℕ => (s.1, s.2.1, s.2.2 % D₁)) :=
    PT.pair PT.fst (PT.pair (PT.comp PT.fst PT.snd)
      (PT.comp Erdos78Arith.arithFacts.mod (PT.pair (PT.comp PT.snd PT.snd) (PT.const D₁))))
  have hs1 : IsPolyTime (fun s : ℕ × ℕ × ℕ => zucIter1Unary t₁ k₁ (s.1, s.2.1, s.2.2 % D₁)) :=
    PT.comp (zucIter1Unary_pt t₁ ht₁ k₁) h1
  have hj2 : IsPolyTime (fun s : ℕ × ℕ × ℕ => s.2.2 / D₁) :=
    PT.comp Erdos78Arith.arithFacts.div (PT.pair (PT.comp PT.snd PT.snd) (PT.const D₁))
  have h2 : IsPolyTime (fun s : ℕ × ℕ × ℕ =>
      ((zucIter1Unary t₁ k₁ (s.1, s.2.1, s.2.2 % D₁)).1,
       (zucIter1Unary t₁ k₁ (s.1, s.2.1, s.2.2 % D₁)).2.1,
       s.2.2 / D₁)) :=
    PT.pair (PT.comp PT.fst hs1) (PT.pair (PT.comp PT.fst (PT.comp PT.snd hs1)) hj2)
  change IsPolyTime (fun s : ℕ × ℕ × ℕ =>
    zucIter2Unary 12000 k₂ ((zucIter1Unary t₁ k₁ (s.1, s.2.1, s.2.2 % D₁)).1,
      (zucIter1Unary t₁ k₁ (s.1, s.2.1, s.2.2 % D₁)).2.1, s.2.2 / D₁))
  exact PT.comp (zucIter2Unary_pt 12000 (by norm_num) k₂) h2

omit [CohenPTToolkit] in
private lemma zucFullFn_eval (t₁ k₁ k₂ n x j : ℕ) :
    let D₁ := (12 * t₁) ^ k₁
    let D₂ := (8 * 12000) ^ k₂
    let L₁ := zucIter1Len t₁ k₁ n
    let m := zucIter2Len 12000 k₂ L₁
    zucFullFn t₁ k₁ k₂ (2 ^ n, x, j) =
      (2 ^ m, zucIter2Val 12000 k₂ L₁ (zucIter1Val t₁ k₁ n x (j % D₁)) (j / D₁), (j / D₁) / D₂) := by
  unfold zucFullFn
  dsimp only
  rw [zucIter1Unary_eq, zucIter2Unary_eq]

/-- Parametric helper with symbolic `k₁, k₂` so Lean never reduces `Nat.sub` or `^ 436` in `whnf`. -/
private theorem zuc_exists_param_general (β_inv k₁ k₂ : ℕ) (hβ : 2 ≤ β_inv)
    (hk₁ : 6000 + k₁ = 3300 * β_inv)
    (hk₂_lo : 430 ≤ k₂) (hk₂_hi : 550 + k₂ ≤ 986) :
    ∃ D c_m c_e : ℕ, 1 ≤ D ∧ 1 ≤ c_m ∧ 1 ≤ c_e ∧
      ∃ (zucLen : ℕ → ℕ) (zuc : ℕ × ℕ × ℕ → ℕ),
        IsPolyTime zucLen ∧ IsPolyTime zuc ∧
        ∀ᶠ n : ℕ in atTop,
          let m := (zucLen (2 ^ n)).size - 1
          (n / c_m ≤ m ∧ m ≤ n) ∧
          (∀ x < 2 ^ n, ∀ j < D, zuc (2 ^ n, x, j) < 2 ^ m) ∧
          ∀ (T : Finset ℕ) (π : ℕ → ℕ),
            (∀ x ∈ T, π x < 2 ^ n) →
            (∀ y, 2 ^ (n / β_inv) * (T.filter fun x => π x = y).card ≤ T.card) →
            ∃ (G : Finset ℕ) (ρ : ℕ → Fin D),
              G ⊆ T ∧
              2 ^ (n / c_e) * (T \ G).card ≤ T.card ∧
              ∀ (j : Fin D) (z : ℕ),
                2 ^ (98 * m / 100) * (G.filter fun x => ρ x = j ∧ zuc (2 ^ n, π x, j.val) = z).card ≤
                  (G.filter fun x => ρ x = j).card := by
  set t₁ := 36000 * β_inv
  set Q := 6000 * β_inv
  set D₁ := (12 * t₁) ^ k₁
  set D₂ := (8 * 12000) ^ k₂
  set D := D₁ * D₂
  set P₁ := (4 * t₁) ^ k₁
  set P₂ := (2 * 12000) ^ k₂
  set c_m := P₁ * P₂
  set c_e := 4 * P₁ * P₂ * (64 * Q * t₁ + 32 * 1000 * 12000)
  have hD₁_pos : 0 < D₁ := Nat.pow_pos (by omega)
  have hD₂_pos : 0 < D₂ := Nat.pow_pos (by norm_num)
  have hP₁_pos : 0 < P₁ := Nat.pow_pos (by omega)
  have hP₂_pos : 0 < P₂ := Nat.pow_pos (by norm_num)
  have hcm_pos : 1 ≤ c_m := Nat.mul_pos hP₁_pos hP₂_pos
  have hsum_pos : 0 < 64 * Q * t₁ + 32 * 1000 * 12000 := by positivity
  have hce_pos : 1 ≤ c_e := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hP₁_pos) hP₂_pos) hsum_pos
  have hzucFull_pt := zucFullFn_pt t₁ k₁ k₂ (by omega)
  have hzucLen_pt : IsPolyTime (zucLenFn t₁ k₁ k₂) := by
    change IsPolyTime (fun u : ℕ => (zucFullFn t₁ k₁ k₂ (u, 0, 0)).1)
    exact PT.comp PT.fst (PT.comp hzucFull_pt (PT.pair PT.id' (PT.pair (PT.const 0) (PT.const 0))))
  have hzuc_pt : IsPolyTime (zucOutFn t₁ k₁ k₂) := by
    change IsPolyTime (fun s : ℕ × ℕ × ℕ => (zucFullFn t₁ k₁ k₂ s).2.1)
    exact PT.comp PT.fst (PT.comp PT.snd hzucFull_pt)
  refine ⟨D, c_m, c_e, Nat.mul_pos hD₁_pos hD₂_pos, hcm_pos, hce_pos,
          zucLenFn t₁ k₁ k₂, zucOutFn t₁ k₁ k₂, hzucLen_pt, hzuc_pt, ?_⟩
  set N₀ := max (P₁ * (400000 * Q * t₁ * t₁))
    (max (P₁ * (P₂ * (400000 * 2000 * 12000)))
         (4 * (k₁ + k₂ + 10) * c_e))
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  have hL1_req : P₁ * (400000 * Q * t₁ * t₁) ≤ n := le_trans (le_max_left _ _) hn
  have hL2_req_n : P₁ * (P₂ * (400000 * 2000 * 12000)) ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_big : 4 * (k₁ + k₂ + 10) * c_e ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have h1 := zucIter1_sound hβ k₁ 6000 n le_rfl (by omega) hL1_req
  set L₁ := zucIter1Len t₁ k₁ n
  have hL2_req : P₂ * (400000 * 2000 * 12000) ≤ L₁ := by
    have hdiv : P₂ * (400000 * 2000 * 12000) ≤ n / P₁ := by
      rw [Nat.le_div_iff_mul_le hP₁_pos, mul_comm]
      exact hL2_req_n
    exact le_trans hdiv h1.1.1
  have h2 := zucIter2_sound k₂ 550 L₁ le_rfl hk₂_hi hL2_req
  set m := zucIter2Len 12000 k₂ L₁
  have hm_eq : (zucLenFn t₁ k₁ k₂ (2 ^ n)).size - 1 = m := by
    simp only [zucLenFn, zucFullFn_eval, size_two_pow_sub_one]; rfl
  dsimp only
  rw [hm_eq]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · calc n / c_m = (n / P₁) / P₂ := by simp only [c_m, Nat.div_div_eq_div_mul]
        _ ≤ L₁ / P₂ := Nat.div_le_div_right h1.1.1
        _ ≤ m := h2.1.1
    · exact le_trans h2.1.2 h1.1.2
  · intro x hx j hj
    simp only [zucOutFn, zucFullFn_eval]
    exact h2.2.1 _ (h1.2.1 x hx (j % D₁) (Nat.mod_lt _ hD₁_pos))
      (j / D₁) (Nat.div_lt_of_lt_mul hj)
  · intro T π hπ_lt hπ_min
    have hrate : 6000 * n / (6000 * β_inv) = n / β_inv :=
      Nat.mul_div_mul_left n β_inv (by norm_num : 0 < 6000)
    have hstage1 := h1.2.2 T π hπ_lt (by simpa only [hrate] using hπ_min)
    have hrate1 : (6000 + k₁) * L₁ / Q = 550 * L₁ / 1000 := by
      rw [hk₁]
      have hnum : 3300 * β_inv * L₁ = (550 * L₁) * (6 * β_inv) := by ring
      have hden : Q = 1000 * (6 * β_inv) := by simp only [Q]; ring
      rw [hnum, hden, Nat.mul_div_mul_right _ _ (by omega : 0 < 6 * β_inv)]
    rw [hrate1] at hstage1
    set A₁ := P₁ * (64 * Q * t₁)
    set A₂ := P₂ * (32 * 1000 * 12000)
    have hA₁_pos : 0 < A₁ := Nat.mul_pos hP₁_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have hA₂_pos : 0 < A₂ := Nat.mul_pos hP₂_pos (by norm_num)
    have h4A1 : 4 * A₁ ≤ c_e := by
      have hle : 64 * Q * t₁ ≤ 64 * Q * t₁ + 32 * 1000 * 12000 := Nat.le_add_right _ _
      calc 4 * A₁ = 4 * P₁ * 1 * (64 * Q * t₁) := by simp only [A₁]; ring
        _ ≤ 4 * P₁ * P₂ * (64 * Q * t₁ + 32 * 1000 * 12000) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hP₂_pos) hle
    have h4A2 : 4 * (P₁ * A₂) ≤ c_e := by
      have hle : 32 * 1000 * 12000 ≤ 64 * Q * t₁ + 32 * 1000 * 12000 := Nat.le_add_left _ _
      calc 4 * (P₁ * A₂) = 4 * P₁ * P₂ * (32 * 1000 * 12000) := by simp only [A₂]; ring
        _ ≤ 4 * P₁ * P₂ * (64 * Q * t₁ + 32 * 1000 * 12000) := Nat.mul_le_mul_left _ hle
    have he1_ge : n / c_e + 1 ≤ n / A₁ - k₁ := by
      have hbig1 : 4 * (k₁ + 10) * c_e ≤ n :=
        le_trans (Nat.mul_le_mul_right c_e (Nat.mul_le_mul_left 4 (by omega : k₁ + 10 ≤ k₁ + k₂ + 10))) hn_big
      exact err_sub_ge hA₁_pos hce_pos h4A1 hbig1
    have he2_ge : n / c_e + 1 ≤ L₁ / A₂ - k₂ := by
      have hbig2 : 4 * (k₂ + 10) * c_e ≤ n :=
        le_trans (Nat.mul_le_mul_right c_e (Nat.mul_le_mul_left 4 (by omega : k₂ + 10 ≤ k₁ + k₂ + 10))) hn_big
      have hsub := err_sub_ge (Nat.mul_pos hP₁_pos hA₂_pos) hce_pos h4A2 hbig2
      have hdiv_le : n / (P₁ * A₂) ≤ L₁ / A₂ := by
        rw [← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right h1.1.1
      exact le_trans hsub (Nat.sub_le_sub_right hdiv_le k₂)
    have hcomp := isSomewhereCond_comp hD₁_pos hD₂_pos
      (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
      (err_comb_pow2 he1_ge he2_ge)
      (fun x hx j hj => h1.2.1 (π x) (hπ_lt x hx) j hj)
      hstage1 h2.2.2
    have hcomp' : IsSomewhereCond T D ((550 + k₂) * m / 1000) (2 ^ (n / c_e))
        (fun x j => zucOutFn t₁ k₁ k₂ (2 ^ n, π x, j)) :=
      isSomewhereCond_congr (fun x j => by simp only [zucOutFn, zucFullFn_eval]; rfl) hcomp
    have hrate2 : 98 * m / 100 ≤ (550 + k₂) * m / 1000 := by
      have h1' : 98 * m / 100 = 980 * m / 1000 := by
        rw [show 980 * m = 98 * m * 10 by ring, show (1000 : ℕ) = 100 * 10 by norm_num,
            Nat.mul_div_mul_right _ _ (by norm_num : 0 < 10)]
      rw [h1']
      exact Nat.div_le_div_right (Nat.mul_le_mul_right m (by omega : 980 ≤ 550 + k₂))
    exact isSomewhereCond_mono hrate2 le_rfl hcomp'

/-- General Zuckerman somewhere-condenser theorem (`LeafD.R1.H2.R1.H1`):
Works on any source `(T, π)` with `∀ y, 2^(n / β_inv) * (T.filter (π = y)).card ≤ T.card`! -/
theorem zuc_exists_general (β_inv : ℕ) (hβ : 2 ≤ β_inv) :
    ∃ D c_m c_e : ℕ, 1 ≤ D ∧ 1 ≤ c_m ∧ 1 ≤ c_e ∧
      ∃ (zucLen : ℕ → ℕ) (zuc : ℕ × ℕ × ℕ → ℕ),
        IsPolyTime zucLen ∧ IsPolyTime zuc ∧
        ∀ᶠ n : ℕ in atTop,
          let m := (zucLen (2 ^ n)).size - 1
          (n / c_m ≤ m ∧ m ≤ n) ∧
          (∀ x < 2 ^ n, ∀ j < D, zuc (2 ^ n, x, j) < 2 ^ m) ∧
          ∀ (T : Finset ℕ) (π : ℕ → ℕ),
            (∀ x ∈ T, π x < 2 ^ n) →
            (∀ y, 2 ^ (n / β_inv) * (T.filter fun x => π x = y).card ≤ T.card) →
            ∃ (G : Finset ℕ) (ρ : ℕ → Fin D),
              G ⊆ T ∧
              2 ^ (n / c_e) * (T \ G).card ≤ T.card ∧
              ∀ (j : Fin D) (z : ℕ),
                2 ^ (98 * m / 100) * (G.filter fun x => ρ x = j ∧ zuc (2 ^ n, π x, j.val) = z).card ≤
                  (G.filter fun x => ρ x = j).card :=
  zuc_exists_param_general β_inv (3300 * β_inv - 6000) 436 hβ (by omega) (by norm_num) (by norm_num)

/-- Flat-source specialization (`zuc_exists`). -/
theorem zuc_exists (β_inv : ℕ) (hβ : 2 ≤ β_inv) :
    ∃ D c_m c_e : ℕ, 1 ≤ D ∧ 1 ≤ c_m ∧ 1 ≤ c_e ∧
      ∃ (zucLen : ℕ → ℕ) (zuc : ℕ × ℕ × ℕ → ℕ),
        IsPolyTime zucLen ∧ IsPolyTime zuc ∧
        ∀ᶠ n : ℕ in atTop,
          let m := (zucLen (2 ^ n)).size - 1
          (n / c_m ≤ m ∧ m ≤ n) ∧
          (∀ x < 2 ^ n, ∀ j < D, zuc (2 ^ n, x, j) < 2 ^ m) ∧
          ∀ S : Finset ℕ, (∀ x ∈ S, x < 2 ^ n) → 2 ^ (n / β_inv) ≤ S.card →
            ∃ (G : Finset ℕ) (ρ : ℕ → Fin D),
              G ⊆ S ∧
              2 ^ (n / c_e) * (S \ G).card ≤ S.card ∧
              ∀ (j : Fin D) (z : ℕ),
                2 ^ (98 * m / 100) * (G.filter fun x => ρ x = j ∧ zuc (2 ^ n, x, j.val) = z).card ≤
                  (G.filter fun x => ρ x = j).card := by
  obtain ⟨D, c_m, c_e, hD, hcm, hce, zucLen, zuc, hptL, hpt, hev⟩ := zuc_exists_general β_inv hβ
  refine ⟨D, c_m, c_e, hD, hcm, hce, zucLen, zuc, hptL, hpt, ?_⟩
  filter_upwards [hev] with n ⟨hlen, hbd, hgen⟩
  refine ⟨hlen, hbd, fun S hS hcard => hgen S id hS (fun y => ?_)⟩
  have hfil_le : (S.filter fun x => x = y).card ≤ 1 := by
    calc (S.filter fun x => x = y).card ≤ ({y} : Finset ℕ).card := by
          apply Finset.card_le_card; intro x hx; exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
      _ = 1 := Finset.card_singleton y
  calc 2 ^ (n / β_inv) * (S.filter fun x => x = y).card ≤ 2 ^ (n / β_inv) * 1 :=
        Nat.mul_le_mul_left _ hfil_le
    _ ≤ S.card := by simpa using hcard

end PolyTime

end LeafDZucCore


end Mod_LeafD_ZucCore


namespace LeafBFront
open ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Finset Filter
open scoped Classical

private theorem of_eq_pt {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f g : α → β} (hf : IsPolyTime f) (h : ∀ a, f a = g a) : IsPolyTime g := by
  have e : f = g := funext h
  rw [← e]
  exact hf

private theorem log2_pt [CohenPTToolkit] : IsPolyTime (fun n : ℕ => Nat.log 2 n) := by
  obtain ⟨g,hg,eg⟩ := (Runs.self (id : ℕ → ℕ)).size.sub (Runs.const 1)
  refine of_eq_pt hg (fun n => (eg n).trans ?_)
  change n.size - 1 = Nat.log 2 n
  by_cases hn : n = 0
  · simp [hn]
  · have hi : n.size ≤ Nat.log 2 n + 1 := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n)
    have lo : Nat.log 2 n < n.size := Nat.lt_size.mpr (Nat.pow_log_le_self 2 hn)
    omega

private lemma fiber_card_bound {X Y : Type} [DecidableEq Y] (S : Finset X) (f : X → Y)
    {M : ℕ} (hs : S.Nonempty) (hf : ∀ y, M * (S.filter fun x => f x = y).card ≤ S.card) :
    M ≤ (S.image f).card := by
  have eq : (∑ y ∈ S.image f, (S.filter fun x => f x = y).card) = S.card := by
    simpa using (sum_fiberwise_of_maps_to (s := S) (t := S.image f) (g := f)
      (fun x hx => mem_image_of_mem f hx) (fun _ => (1 : ℕ)))
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hs)
  calc
    M * S.card = ∑ y ∈ S.image f, M * (S.filter fun x => f x = y).card := by rw [← mul_sum, eq]
    _ ≤ ∑ _y ∈ S.image f, S.card := sum_le_sum (fun y _ => hf y)
    _ = _ := by simp

private lemma one_column {D m E : ℕ} (f : ℕ → ℕ → ℕ) {S G : Finset ℕ} (ρ : ℕ → Fin D)
    (hs : S.Nonempty) (sub : G ⊆ S) (e : 2 ≤ E) (loss : E * (S \ G).card ≤ S.card)
    (cap : ∀ j : Fin D, ∀ z, 2 ^ m * (G.filter fun x => ρ x = j ∧ f x j.val = z).card ≤
      (G.filter fun x => ρ x = j).card) :
    ∃ j : Fin D, 2 ^ m ≤ (S.image fun x => f x j.val).card := by
  have ng : G.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sdiff_empty] at loss
    have := Nat.mul_le_mul_right S.card e
    have := card_pos.mpr hs
    omega
  obtain ⟨x, hx⟩ := ng
  let j := ρ x
  let T := G.filter fun y => ρ y = j
  refine ⟨j, le_trans ?_ (card_le_card (image_subset_image (show T ⊆ S from (filter_subset _ _).trans sub)))⟩
  apply fiber_card_bound T _ ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  intro y
  simpa only [T, filter_filter] using cap j y

private def inputBits (a w : ℕ) := 4 * a * Nat.log 2 w
private abbrev rowCount (a w : ℕ) := (w ^ (a + 1)) ^ 2

private lemma input_fits {a w : ℕ} (ha : 3 ≤ a) (hw : 4 ≤ w) :
    rowCount a w ≤ 2 ^ inputBits a w ∧ 2 ^ (inputBits a w / 4) ≤ w ^ a := by
  let l := Nat.log 2 w
  have hl : 2 ≤ l := Nat.le_log_of_pow_le (by decide) hw
  have hb : (a + 1) * 2 * (l + 1) ≤ 4 * a * l := by
    have h : 3 * l ≤ a * l := Nat.mul_le_mul_right _ ha
    have g : 2 * a ≤ a * l := (le_of_eq (mul_comm _ _)).trans (Nat.mul_le_mul_left a hl)
    nlinarith
  constructor
  · unfold rowCount
    rw [← pow_mul]
    apply (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w).le _).trans
    rw [← pow_mul, mul_comm (Nat.log 2 w + 1)]
    exact Nat.pow_le_pow_right (by decide) hb
  · rw [show inputBits a w / 4 = l * a by unfold inputBits l; rw [mul_assoc, mul_comm a, Nat.mul_div_cancel_left _ (by decide)], pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _

private lemma binary_scale_pt [CohenPTToolkit] : IsPolyTime (fun z : ℕ => 2 ^ Nat.log 2 z) := by
  have h1 : Runs (id : ℕ → ℕ) (fun z : ℕ => Nat.log 2 z) :=
    (Runs.self (id : ℕ → ℕ)).comp log2_pt
  have hbd : ∀ z : ℕ, Nat.log 2 z ≤ len (id z) := by
    intro z
    rw [len_nat, id_eq]
    by_cases hz : z = 0
    · simp [hz]
    · exact (Nat.lt_size.mpr (Nat.pow_log_le_self 2 hz)).le
  have base := ((Runs.self (id : ℕ → ℕ)).eq (Runs.const 0)).branch
    (Runs.const (1 : ℕ)) (Runs.const 2)
  obtain ⟨g, hg, eg⟩ := base.pow h1 hbd (by
    intro z
    simp only [id_eq, len_nat, decide_eq_true_eq]
    by_cases hz : z = 0
    · simp [hz]
    rw [if_neg hz]
    have hp : 0 < z.size := Nat.lt_size.mpr (by rw [pow_zero]; omega : 2 ^ 0 ≤ z)
    exact Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ z.size from hp))
  exact of_eq_pt hg (fun z => (eg z).trans (by by_cases hz : z = 0 <;> simp [hz]))

private lemma input_pt [CohenPTToolkit] (a : ℕ) : IsPolyTime (fun z : ℕ => 2 ^ inputBits a (Nat.log 2 z)) := by
  have f : Runs (id : ℕ → ℕ) (fun z : ℕ => 2 ^ Nat.log 2 (Nat.log 2 z)) :=
    ((Runs.self (id : ℕ → ℕ)).comp log2_pt).comp binary_scale_pt
  have powers (k : ℕ) : Runs (id : ℕ → ℕ) (fun z => (2 ^ Nat.log 2 (Nat.log 2 z) : ℕ) ^ k) := by
    induction k with
    | zero => simp only [pow_zero]; exact Runs.const 1
    | succ k ih => simp only [pow_succ]; exact ih.mul f
  obtain ⟨g, hg, eg⟩ := powers (4 * a)
  exact of_eq_pt hg (fun z => by
    have h := eg z
    simp only [id, ← pow_mul] at h
    rw [h, inputBits, mul_comm (4 * a)])

private lemma bits_tend {a : ℕ} (ha : 3 ≤ a) : Tendsto (inputBits a) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2 ^ b)] with w hw
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hw).trans
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 4 * a))

theorem front20000 [CohenPTToolkit] :
    ∃ (a D : ℕ), 1 ≤ D ∧ ∃ (m : ℕ → ℕ) (f : ℕ × ℕ × ℕ → ℕ),
      IsPolyTime (fun z : ℕ => m (Nat.log 2 z)) ∧
      IsPolyTime f ∧
      ∀ᶠ w : ℕ in atTop,
        20000 * Nat.log 2 w ≤ m w ∧ m w ≤ 4 * a * Nat.log 2 w ∧
        ∀ z : ℕ, Nat.log 2 z = w →
          (∀ i < (w ^ (a + 1)) ^ 2, ∀ j < D, f (z, i, j) < 2 ^ m w) ∧
          ∀ S : Finset ℕ, (∀ i ∈ S, i < (w ^ (a + 1)) ^ 2) → w ^ a ≤ S.card →
            ∃ j : Fin D, 2 ^ (98 * m w / 100) ≤ (S.image fun i => f (z, i, j.val)).card := by
  obtain ⟨D, cm, ce, hD, hcm, hce, Z, F, hZ, hF, hs⟩ := LeafDZucCore.zuc_exists 4 (by decide)
  let a := 3 + 20000 * cm
  have ha : 3 ≤ a := Nat.le_add_right _ _
  let m := fun w => (Z (2 ^ inputBits a w)).size - 1
  let f := fun t : ℕ × ℕ × ℕ => F (2 ^ inputBits a (Nat.log 2 t.1), t.2)
  have hlen : IsPolyTime (fun z : ℕ => m (Nat.log 2 z)) := by
    obtain ⟨g, hg, eg⟩ := ((((Runs.self (id : ℕ → ℕ)).comp (input_pt a)).comp hZ).size).sub (Runs.const 1)
    exact of_eq_pt hg (fun z => eg z)
  have hf : IsPolyTime f := by
    have t := Runs.self (id : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ))
    obtain ⟨g, hg, eg⟩ := ((((t.comp PT.fst).comp (input_pt a)).pair (t.comp PT.snd)).comp hF)
    exact of_eq_pt hg (fun x => eg x)
  refine ⟨a, D, hD, m, f, hlen, hf, ?_⟩
  have ht := bits_tend ha
  filter_upwards [ht.eventually hs, ht.eventually (eventually_ge_atTop ce), eventually_ge_atTop 4] with w hw he hw4
  obtain ⟨⟨lo, hi⟩, bound, good⟩ := hw
  have scale : 20000 * Nat.log 2 w ≤ inputBits a w / cm := by
    rw [Nat.le_div_iff_mul_le hcm]
    unfold inputBits
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by unfold a; omega)
  refine ⟨scale.trans lo, hi, ?_⟩
  intro z hz
  obtain ⟨hfit, hsize⟩ := input_fits ha hw4
  have eq (i j : ℕ) : f (z, i, j) = F (2 ^ inputBits a w, i, j) := by simp only [f, hz]
  constructor
  · intro i hi j hj
    rw [eq]
    exact bound i (hi.trans_le hfit) j hj
  intro S hS hc
  obtain ⟨G, ρ, hsub, loss, cap⟩ := good S (fun i hi => (hS i hi).trans_le hfit) (hsize.trans hc)
  have h₂ : 2 ≤ 2 ^ (inputBits a w / ce) :=
    Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ inputBits a w / ce from
      (Nat.le_div_iff_mul_le hce).mpr (by simpa using he))
  have ns : S.Nonempty := card_pos.mp ((Nat.pow_pos (by omega : 0 < w)).trans_le hc)
  simp only [eq]
  exact one_column (fun x j => F (2 ^ inputBits a w, x, j)) ρ ns hsub h₂ loss cap

end LeafBFront

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H2_R1.H2 :=
  fun htk => by
    haveI : CohenPTToolkit := ⟨htk⟩
    exact LeafBFront.front20000
