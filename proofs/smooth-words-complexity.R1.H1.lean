import OMAReductions.R_smooth_words_complexity_R1
import Mathlib

-- Credit: @Qwert-ly

section
open Classical
open OMA.S_smooth_words_complexity

namespace SmoothTree

abbrev Word := List ℕ
def bit (a : ℕ) := a = 1 ∨ a = 2
def binary (w : Word) := ∀ a ∈ w, bit a
def small (w : Word) := ∀ a ∈ w, a ≤ 2

lemma other {a : ℕ} (ha : bit a) : bit (3-a) := by
  unfold bit at *
  omega

lemma opposite {a b : ℕ} (ha : bit a) (hb : bit b) (hne : a ≠ b) :
    3-a = b := by
  unfold bit at *
  omega

lemma bin_cons {a : ℕ} {w : Word} : binary (a :: w) ↔ bit a ∧ binary w := by
  simp [binary]

lemma sm_cons {a : ℕ} {w : Word} : small (a :: w) ↔ a ≤ 2 ∧ small w := by
  simp [small]

lemma snoc {w : Word} (hw : w ≠ []) : ∃ t a, w = t ++ [a] := by
  obtain h | ⟨t, a, h⟩ := List.eq_nil_or_concat w
  · contradiction
  · exact ⟨t, a, by simpa using h⟩

-- Adding a letter changes just the first run or creates a new one.
def push (a b : ℕ) (r : Word) : Word :=
  if a = b then (r.headD 0 + 1) :: r.tail else 1 :: r

lemma push_self (a : ℕ) (r : Word) :
    push a a r = (r.headD 0 + 1) :: r.tail := by
  unfold push
  exact if_pos rfl

lemma runs_cons (a b : ℕ) (w : Word) :
    lengths (a :: b :: w) = push a b (lengths (b :: w)) := by
  simp only [lengths, push]

lemma first_run (a : ℕ) (w : Word) :
    ∃ k t, lengths (a :: w) = k :: t ∧ 1 ≤ k := by
  cases w with
  | nil => exact ⟨1, [], by rw [lengths], le_rfl⟩
  | cons b w =>
    rw [runs_cons]
    unfold push
    split
    · exact ⟨_, _, rfl, Nat.succ_pos _⟩
    · exact ⟨_, _, rfl, le_rfl⟩

lemma runs_ne (a : ℕ) (w : Word) : lengths (a :: w) ≠ [] := by
  obtain ⟨k, t, e, _⟩ := first_run a w
  simp [e]

lemma run_stats (w : Word) :
    (lengths w).sum = w.length ∧ (lengths w).length ≤ w.length := by
  induction w with
  | nil => simp [lengths]
  | cons a w ih =>
    cases w with
    | nil => simp [lengths]
    | cons b w =>
      obtain ⟨k, t, e, _⟩ := first_run b w
      rw [runs_cons, e]
      rw [e] at ih
      by_cases h : a = b <;>
        simp [push, h] at ih ⊢ <;> omega

def backPush (a b : ℕ) (r : Word) := (push a b r.reverse).reverse

lemma push_comm (a b c d : ℕ) {r : Word} (hr : r ≠ []) :
    backPush a b (push c d r) = push c d (backPush a b r) := by
  cases r with
  | nil => contradiction
  | cons x t =>
    by_cases ht : t = []
    · subst t
      by_cases h : a = b <;> by_cases g : c = d <;>
        simp [backPush, push, h, g]
    · obtain ⟨m, y, rfl⟩ := snoc ht
      by_cases h : a = b <;> by_cases g : c = d <;>
        simp [backPush, push, h, g]

lemma runs_right (v : Word) (a b : ℕ) :
    lengths (v ++ [b,a]) = backPush a b (lengths (v ++ [b])) := by
  induction v with
  | nil =>
    change lengths [b,a] = backPush a b (lengths [b])
    rw [runs_cons]
    by_cases h : a = b
    · subst a
      simp [backPush, push, lengths]
    · simp [backPush, push, lengths, h, Ne.symm h]
  | cons c v ih =>
    cases v with
    | nil =>
      change lengths [c,b,a] = backPush a b (lengths [c,b])
      rw [runs_cons, runs_cons c b [], push_comm a b c b (runs_ne b [])]
      exact congrArg (push c b) ih
    | cons d v =>
      simp only [List.cons_append] at ih ⊢
      rw [runs_cons, runs_cons c d (v ++ [b]), push_comm a b c d (runs_ne d (v ++ [b])), ih]

lemma runs_rev (w : Word) : lengths w.reverse = (lengths w).reverse := by
  induction w with
  | nil => simp [lengths]
  | cons a w ih =>
    cases w with
    | nil => simp [lengths]
    | cons b w =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, runs_right, runs_cons]
      rw [List.reverse_cons] at ih
      simp only [backPush, ih, List.reverse_reverse]

def cut (r : Word) := (trim r.reverse).reverse

lemma cut_cons (x : ℕ) {t : Word} (ht : t ≠ []) :
    cut (x :: t) = x :: cut t := by
  obtain ⟨m, y, rfl⟩ := snoc ht
  by_cases h : y = 1 <;> simp [cut, trim, h]

lemma cut_trim (r : Word) : cut (trim r) = trim (cut r) := by
  cases r with
  | nil => rfl
  | cons x t =>
    by_cases ht : t = []
    · subst t
      by_cases h : x = 1 <;> simp [cut, trim, h]
    · rw [cut_cons x ht]
      by_cases h : x = 1
      · subst x
        simp [trim]
      · simp [trim, h, cut_cons x ht]

lemma deriv_rev (w : Word) :
    OMA.S_smooth_words_complexity.deriv w.reverse =
      (OMA.S_smooth_words_complexity.deriv w).reverse := by
  unfold OMA.S_smooth_words_complexity.deriv
  rw [runs_rev, List.reverse_reverse]
  simpa only [cut, List.reverse_reverse] using cut_trim (lengths w).reverse

lemma level_deriv (w : Word) (n : ℕ) :
    level (OMA.S_smooth_words_complexity.deriv w) n = level w (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [level, ih]
    rfl

lemma smooth_deriv {w : Word} (h : Smooth w) :
    Smooth (OMA.S_smooth_words_complexity.deriv w) := by
  intro n
  rw [level_deriv]
  exact h _

lemma smooth_rev {w : Word} (h : Smooth w) : Smooth w.reverse := by
  intro n
  have e : level w.reverse n = (level w n).reverse := by
    induction n with
    | zero => rfl
    | succ n ih => rw [level, ih, deriv_rev, level]
  rw [e, runs_rev]
  simpa only [List.mem_reverse] using h n

lemma smooth_bin {w : Word} (h : Smooth w) : binary w := (h 0).1
lemma smooth_sm {w : Word} (h : Smooth w) : small (lengths w) := (h 0).2

-- Removing a letter removes at most one letter of the derivative.
lemma trim_step (k : ℕ) (t : Word) :
    cut (trim (k :: t)) = cut (k :: t) ∨
      ∃ x, cut (k :: t) = x :: cut (trim (k :: t)) := by
  by_cases h : k = 1
  · subst k
    by_cases ht : t = []
    · subst t
      left
      simp [cut, trim]
    · right
      exact ⟨1, by rw [cut_cons 1 ht]; rfl⟩
  · left
    simp [trim, h]

lemma tail_step (a : ℕ) (w : Word) (h : small (lengths (a :: w))) :
    small (lengths w) ∧
    (deriv w = deriv (a :: w) ∨ ∃ x, deriv (a :: w) = x :: deriv w) := by
  cases w with
  | nil =>
    exact ⟨by simp [small, lengths], Or.inl rfl⟩
  | cons b w =>
    obtain ⟨k, t, e, hk⟩ := first_run b w
    change small (lengths (b :: w)) ∧
      (cut (trim (lengths (b :: w))) = cut (trim (lengths (a :: b :: w))) ∨
        ∃ x, cut (trim (lengths (a :: b :: w))) = x :: cut (trim (lengths (b :: w))))
    rw [runs_cons, e] at h
    rw [runs_cons, e]
    by_cases hab : a = b
    · simp only [push, if_pos hab, List.headD_cons, List.tail_cons, sm_cons] at h
      have ek : k = 1 := by omega
      subst k
      refine ⟨sm_cons.mpr ⟨by decide, h.2⟩, Or.inr ⟨2, ?_⟩⟩
      rw [push, if_pos hab]
      change cut (2 :: t) = 2 :: cut t
      by_cases ht : t = []
      · subst t
        rfl
      exact cut_cons _ ht
    · rw [push, if_neg hab] at h ⊢
      exact ⟨(sm_cons.mp h).2, trim_step k t⟩

lemma smooth_tail {a : ℕ} {w : Word} (h : Smooth (a :: w)) : Smooth w := by
  intro n
  induction n generalizing a w with
  | zero =>
    exact ⟨(bin_cons.mp (smooth_bin h)).2, (tail_step a w (smooth_sm h)).1⟩
  | succ n ih =>
    rw [← level_deriv]
    have hd := smooth_deriv h
    rcases (tail_step a w (smooth_sm h)).2 with e | ⟨x, e⟩
    · rw [e]
      exact hd n
    · rw [e] at hd
      exact ih (a := x) (w := OMA.S_smooth_words_complexity.deriv w) hd

lemma smooth_init {w : Word} {a : ℕ} (h : Smooth (w ++ [a])) : Smooth w := by
  have hr : Smooth (a :: w.reverse) := by simpa using smooth_rev h
  simpa using smooth_rev (smooth_tail hr)

-- A strong factor has all four two-sided extensions.
def lefts (P : Word → Prop) (w : Word) := ∀ a, bit a → P (a :: w)
def rights (w : Word) := ∀ b, bit b → Smooth (w ++ [b])
def strong (w : Word) := lefts rights w

lemma rights_smooth {w : Word} (h : rights w) : Smooth w :=
  smooth_init (h 1 (Or.inl rfl))

lemma rights_tail {a : ℕ} {w : Word} (h : rights (a :: w)) : rights w :=
  fun b hb => smooth_tail (h b hb)

lemma left_reverse {w : Word} (h : lefts Smooth w) : rights w.reverse := by
  intro a ha
  simpa using smooth_rev (h a ha)

lemma expose {w : Word} (h : lefts Smooth w) (hw : w ≠ []) :
    ∃ t, lengths w = 1 :: t := by
  cases w with
  | nil => contradiction
  | cons a w =>
    have ha := (bin_cons.mp (smooth_bin (smooth_tail (h 1 (Or.inl rfl))))).1
    have hh := smooth_sm (h a ha)
    obtain ⟨k, t, e, hk⟩ := first_run a w
    rw [runs_cons, e] at hh
    rw [push_self] at hh
    simp only [List.headD_cons, List.tail_cons, sm_cons] at hh
    exact ⟨t, by rw [e, show k = 1 by omega]⟩

def edge (i : ℕ) : Word := if i = 1 then [1,1] else [2]

lemma make_edge {w t : Word} (hw : binary w) (e : lengths w = 1 :: t)
    {i : ℕ} (hi : bit i) :
    ∃ a, bit a ∧ lengths (a :: w) = edge i ++ t := by
  cases w with
  | nil => simp [lengths] at e
  | cons b w =>
    have hb := (bin_cons.mp hw).1
    rcases hi with rfl | rfl
    · refine ⟨3-b, other hb, ?_⟩
      have hne : 3-b ≠ b := by unfold bit at hb; omega
      rw [runs_cons, e, push, if_neg hne]; rfl
    · refine ⟨b, hb, ?_⟩
      rw [runs_cons, e, push, if_pos rfl]; rfl

lemma derive_edges {w v : Word} {i j : ℕ} (hi : bit i) (hj : bit j)
    (e : lengths w = edge i ++ (v ++ (edge j).reverse)) :
    OMA.S_smooth_words_complexity.deriv w = i :: (v ++ [j]) := by
  have tr (x : ℕ) (hx : bit x) (s : Word) :
      trim (edge x ++ s) = x :: s := by rcases hx with rfl | rfl <;> rfl
  unfold OMA.S_smooth_words_complexity.deriv
  rw [e, tr i hi]
  simp only [List.reverse_cons, List.reverse_append, List.reverse_reverse, List.append_assoc]
  rw [tr j hj]
  simp

lemma descend {w : Word} (h : strong w) (hw : w ≠ []) :
    ∃ v, lengths w = 1 :: (v ++ [1]) ∧ strong v ∧ v.length < w.length := by
  have hl : lefts Smooth w := fun a ha => rights_smooth (h a ha)
  have hr : rights w := rights_tail (h 1 (Or.inl rfl))
  have hb := smooth_bin (rights_smooth hr)
  have hrl : lefts Smooth w.reverse := by
    intro b hbit
    simpa using smooth_rev (hr b hbit)
  obtain ⟨t, et⟩ := expose hl hw
  obtain ⟨s, es⟩ := expose hrl (by simpa using hw)
  rw [runs_rev, et, List.reverse_cons] at es
  have ht : t ≠ [] := by
    intro ht
    subst t
    have hlen := (run_stats w).1
    rw [et] at hlen
    cases w with
    | nil => contradiction
    | cons a w =>
      have he : w = [] := by simpa using hlen.symm
      subst w
      have ha := (bin_cons.mp hb).1
      have bad := smooth_sm (h a ha a ha)
      change small (lengths [a,a,a]) at bad
      simp [small, lengths] at bad
  obtain ⟨v, x, rfl⟩ := snoc ht
  simp at es
  have ex : x = 1 := es.1
  subst x
  refine ⟨v, et, ?_, ?_⟩
  · intro i hi j hj
    have er : lengths w.reverse = 1 :: (v.reverse ++ [1]) := by
      rw [runs_rev, et]
      simp
    have hbr : binary w.reverse := by simpa [binary] using hb
    obtain ⟨b, hbit, eb⟩ := make_edge hbr er hj
    have eb' : lengths (w ++ [b]) = 1 :: (v ++ (edge j).reverse) := by
      have eq := congrArg List.reverse eb
      rw [← runs_rev] at eq
      simpa using eq
    obtain ⟨a, ha, ea⟩ := make_edge (smooth_bin (hr b hbit)) eb' hi
    have hs : Smooth (a :: (w ++ [b])) := h a ha b hbit
    change Smooth (i :: (v ++ [j]))
    rw [← derive_edges hi hj ea]
    exact smooth_deriv hs
  · have he := (run_stats w).2
    rw [et] at he
    simp only [List.length_cons, List.length_append, List.length_nil] at he
    omega

-- Decode runs with alternating letters, starting at a.
def decode (a : ℕ) : Word → Word
  | [] => []
  | k :: t =>
    let u := decode (3-a) t
    if k = 1 then a :: u else a :: a :: u

lemma decode_bin {a : ℕ} (ha : bit a) (r : Word) : binary (decode a r) := by
  induction r generalizing a with
  | nil => simp [binary, decode]
  | cons k t ih =>
    have h := ih (a := 3-a) (other ha)
    by_cases hk : k = 1 <;> simp [decode, hk, bin_cons, ha, h]

lemma decode_start {a : ℕ} (ha : bit a) (t : Word) :
    lengths (a :: decode (3-a) t) = 1 :: lengths (decode (3-a) t) := by
  have hne : a ≠ 3-a := by
    rcases ha with rfl | rfl <;> decide
  cases t with
  | nil => simp [decode, lengths]
  | cons k t =>
    by_cases h : k = 1
    · simp only [decode, if_pos h]
      rw [runs_cons, push, if_neg hne]
    · simp only [decode, if_neg h]
      rw [runs_cons, push, if_neg hne]

lemma decode_runs {a : ℕ} {r : Word} (ha : bit a) (hr : binary r) :
    lengths (decode a r) = r := by
  induction r generalizing a with
  | nil => simp [decode, lengths]
  | cons k t ih =>
    obtain ⟨hk, ht⟩ := bin_cons.mp hr
    have e := ih (a := 3-a) (other ha) ht
    rcases hk with rfl | rfl
    · change lengths (a :: decode (3-a) t) = 1 :: t
      rw [decode_start ha, e]
    · change lengths (a :: a :: decode (3-a) t) = 2 :: t
      rw [runs_cons, decode_start ha, e, push_self]
      rfl

lemma recover (a : ℕ) (w : Word) (hb : binary (a :: w))
    (hs : small (lengths (a :: w))) : decode a (lengths (a :: w)) = a :: w := by
  induction w generalizing a with
  | nil => rw [lengths]; rfl
  | cons b w ih =>
    obtain ⟨ha, hb⟩ := bin_cons.mp hb
    have recov := ih b hb (tail_step a (b :: w) hs).1
    rw [runs_cons] at hs ⊢
    by_cases h : a = b
    · subst b
      obtain ⟨k, t, e, hk⟩ := first_run a w
      rw [e] at hs recov ⊢
      rw [push_self] at hs ⊢
      simp only [List.headD_cons, List.tail_cons, sm_cons] at hs
      have ek : k = 1 := by omega
      subst k
      change a :: decode a (1 :: t) = a :: a :: w
      rw [recov]
    · rw [push, if_neg h]
      change a :: decode (3-a) (lengths (b :: w)) = a :: b :: w
      rw [opposite ha (bin_cons.mp hb).1 h, recov]

def flipW (v : Word) := v.map (fun x => 3-x)

lemma flip_bin {v : Word} (h : binary v) : binary (flipW v) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact other (h y hy)

lemma flip_decode {a : ℕ} (ha : bit a) (r : Word) :
    flipW (decode a r) = decode (3-a) r := by
  induction r generalizing a with
  | nil => rfl
  | cons k t ih =>
    have e := ih (a := 3-a) (other ha)
    unfold flipW at e ⊢
    by_cases hk : k = 1 <;> simp [decode, hk, e]

def child (v : Word) := decode 1 (1 :: (v ++ [1]))

lemma child_bin (v : Word) : binary (child v) := decode_bin (Or.inl rfl) _

lemma child_runs {v : Word} (h : binary v) :
    lengths (child v) = 1 :: (v ++ [1]) := by
  apply decode_runs (Or.inl rfl)
  apply bin_cons.mpr
  refine ⟨Or.inl rfl, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h _ hx
  · exact Or.inl (by simpa using hx)

lemma child_size {v : Word} (h : binary v) : (child v).length = 1 + (v.sum + 1) := by
  rw [← (run_stats (child v)).1, child_runs h]
  simp

lemma flip_sum {v : Word} (h : binary v) :
    v.sum + (flipW v).sum = 3 * v.length := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨ha, hv⟩ := bin_cons.mp h
    have e := ih hv
    change (a + v.sum) + ((3-a) + (flipW v).sum) = 3 * (v.length + 1)
    unfold bit at ha
    omega

def tree : ℕ → ℕ → Word
  | 0, _ => []
  | d+1, j => if j < 2^d then child (tree d j)
              else child (flipW (tree d (j - 2^d)))

lemma tree_bin (d j : ℕ) : binary (tree d j) := by
  cases d with
  | zero => simp [tree, binary]
  | succ d => rw [tree]; split <;> apply child_bin

lemma tree_lo {d j : ℕ} (h : j < 2^d) : tree (d+1) j = child (tree d j) := by
  rw [tree, if_pos h]

lemma tree_hi (d j : ℕ) : tree (d+1) (2^d+j) = child (flipW (tree d j)) := by
  rw [tree, if_neg (by omega : ¬2^d+j < 2^d), Nat.add_sub_cancel_left]

lemma balance_nat (d j : ℕ) (h : j < 2^d) :
    ((tree (d+1) j).length + 4) + ((tree (d+1) (2^d+j)).length + 4) =
      3 * ((tree d j).length + 4) := by
  have hb := tree_bin d j
  rw [tree_lo h, tree_hi, child_size hb, child_size (flip_bin hb)]
  have := flip_sum hb
  omega

lemma rep_child {w v : Word} (h : strong w) (e : lengths w = 1 :: (v ++ [1])) :
    w = child v ∨ w = flipW (child v) := by
  have hs := rights_smooth (rights_tail (h 1 (Or.inl rfl)))
  cases w with
  | nil => simp [lengths] at e
  | cons a w =>
    have eq := recover a w (smooth_bin hs) (smooth_sm hs)
    rw [e] at eq
    rcases (bin_cons.mp (smooth_bin hs)).1 with rfl | rfl
    · exact Or.inl eq.symm
    · right
      unfold child
      rw [flip_decode (a := 1) (Or.inl rfl)]
      exact eq.symm

lemma represent (w : Word) (h : strong w) :
    ∃ d j : ℕ, d ≤ w.length ∧ j < 2^d ∧ (w = tree d j ∨ w = flipW (tree d j)) := by
  by_cases hw : w = []
  · subst w
    exact ⟨0, 0, le_rfl, by decide, Or.inl rfl⟩
  obtain ⟨v, e, hv, lt⟩ := descend h hw
  obtain ⟨d, j, hd, hj, eq⟩ := represent v hv
  have hc := rep_child h e
  rcases eq with eq | eq
  · refine ⟨d+1, j, by omega, ?_, ?_⟩
    · rw [pow_succ]; omega
    · rw [tree_lo hj, ← eq]
      exact hc
  · refine ⟨d+1, 2^d+j, by omega, ?_, ?_⟩
    · rw [pow_succ]; omega
    · rw [tree_hi, ← eq]
      exact hc
termination_by w.length
decreasing_by exact lt

-- Count binary words satisfying a predicate. Splitting by the first
-- letter counts the intersection of the two tail sets one extra time.
def pool : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => (pool n).image (List.cons 1) ∪ (pool n).image (List.cons 2)

lemma mem_pool {n : ℕ} {w : Word} :
    w ∈ pool n ↔ w.length = n ∧ binary w := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [pool, binary]
  | succ n ih =>
    cases w with
    | nil => simp [pool, Finset.mem_image]
    | cons a w =>
      simp only [pool, Finset.mem_union, Finset.mem_image, List.cons.injEq,
        List.length_cons, Nat.add_right_cancel_iff, bin_cons]
      constructor
      · rintro (⟨v, hv, rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩)
        · exact ⟨(ih.mp hv).1, Or.inl rfl, (ih.mp hv).2⟩
        · exact ⟨(ih.mp hv).1, Or.inr rfl, (ih.mp hv).2⟩
      · rintro ⟨hl, ha, hw⟩
        have hm := ih.mpr ⟨hl, hw⟩
        rcases ha with rfl | rfl
        · exact Or.inl ⟨w, hm, rfl, rfl⟩
        · exact Or.inr ⟨w, hm, rfl, rfl⟩

noncomputable def pop (P : Word → Prop) (n : ℕ) := (pool n).filter P

lemma mem_pop {P : Word → Prop} {n : ℕ} {w : Word} :
    w ∈ pop P n ↔ w.length = n ∧ binary w ∧ P w := by
  rw [pop, Finset.mem_filter, mem_pool, and_assoc]

lemma pop_zero (P : Word → Prop) : (pop P 0).card ≤ 1 := by
  exact (Finset.card_filter_le (pool 0) P).trans (by simp [pool])

lemma pop_step (P : Word → Prop) (closed : ∀ a w, P (a :: w) → P w) (n : ℕ) :
    (pop P (n+1)).card ≤ (pop P n).card + (pop (lefts P) n).card := by
  let A := pop (fun w => P (1 :: w)) n
  let B := pop (fun w => P (2 :: w)) n
  have sub : pop P (n+1) ⊆ A.image (List.cons 1) ∪ B.image (List.cons 2) := by
    intro w hw
    obtain ⟨hl, hb, hp⟩ := mem_pop.mp hw
    cases w with
    | nil => simp at hl
    | cons a w =>
      have e := Nat.succ.inj hl
      obtain ⟨ha, ht⟩ := bin_cons.mp hb
      rw [Finset.mem_union]
      rcases ha with rfl | rfl
      · exact Or.inl (Finset.mem_image.mpr ⟨w, mem_pop.mpr ⟨e, ht, hp⟩, rfl⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨w, mem_pop.mpr ⟨e, ht, hp⟩, rfl⟩)
  have u : A ∪ B ⊆ pop P n := by
    intro w hw
    rcases Finset.mem_union.mp hw with ha | hb
    · obtain ⟨hl, ht, hp⟩ := mem_pop.mp ha
      exact mem_pop.mpr ⟨hl, ht, closed 1 w hp⟩
    · obtain ⟨hl, ht, hp⟩ := mem_pop.mp hb
      exact mem_pop.mpr ⟨hl, ht, closed 2 w hp⟩
  have i : A ∩ B ⊆ pop (lefts P) n := by
    intro w hw
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hw
    obtain ⟨hl, ht, h1⟩ := mem_pop.mp ha
    refine mem_pop.mpr ⟨hl, ht, ?_⟩
    intro a ha'
    rcases ha' with rfl | rfl
    · exact h1
    · exact (mem_pop.mp hb).2.2
  calc
    _ ≤ (A.image (List.cons 1) ∪ B.image (List.cons 2)).card :=
      Finset.card_le_card sub
    _ ≤ (A.image (List.cons 1)).card + (B.image (List.cons 2)).card :=
      Finset.card_union_le _ _
    _ ≤ A.card + B.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = (A ∪ B).card + (A ∩ B).card := (Finset.card_union_add_card_inter A B).symm
    _ ≤ _ := Nat.add_le_add (Finset.card_le_card u) (Finset.card_le_card i)

lemma left_le_right (n : ℕ) :
    (pop (lefts Smooth) n).card ≤ (pop rights n).card := by
  apply Finset.card_le_card_of_injOn List.reverse
  · intro w hw
    obtain ⟨hl, hb, hp⟩ := mem_pop.mp hw
    exact mem_pop.mpr ⟨by simpa using hl, by simpa [binary] using hb, left_reverse hp⟩
  · intro x _ y _ h
    exact List.reverse_inj.mp h

lemma count_pop (n : ℕ) : count n ≤ (pop Smooth n).card := by
  unfold count
  apply Finset.card_le_card_of_injOn
    (fun f : Fin n → Bool => List.ofFn fun i => if f i then (1 : ℕ) else 2)
  · intro f hf
    refine mem_pop.mpr ⟨List.length_ofFn, ?_, (Finset.mem_filter.mp hf).2⟩
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro f _ g _ he
    have eq := List.ofFn_injective he
    funext i
    have e := congrFun eq i
    cases hf : f i <;> cases hg : g i <;> simp [hf, hg] at e ⊢

-- A finite cover of the strong factors shorter than n.
def pair (n d j : ℕ) : Finset Word :=
  if (tree d j).length < n then {tree d j, flipW (tree d j)} else ∅

def cover (n : ℕ) : Finset Word :=
  (Finset.range n).biUnion fun d => (Finset.range (2^d)).biUnion (pair n d)

def mass (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.range n, ∑ j ∈ Finset.range (2^d),
    if (tree d j).length < n then 1 else 0

lemma in_cover {n : ℕ} {w : Word} (h : strong w) (hw : w.length < n) :
    w ∈ cover n := by
  obtain ⟨d, j, hd, hj, e⟩ := represent w h
  have ht : (tree d j).length < n := by
    rcases e with e | e <;> simpa [e, flipW] using hw
  refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩
  rw [pair, if_pos ht, Finset.mem_insert, Finset.mem_singleton]
  exact e

lemma card_cover (n : ℕ) : (cover n).card ≤ 2 * mass n := by
  unfold cover mass
  rw [Finset.mul_sum]
  apply Finset.card_biUnion_le.trans
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.mul_sum]
  apply Finset.card_biUnion_le.trans
  refine Finset.sum_le_sum fun j _ => ?_
  unfold pair
  by_cases h : (tree d j).length < n
  · rw [if_pos h, if_pos h, mul_one]
    exact (Finset.card_insert_le _ _).trans (by simp)
  · simp [h]

lemma mass_pos {n : ℕ} (hn : 1 ≤ n) : 0 < mass n := by
  unfold mass
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, Finset.mem_range.mpr hn, ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, ?_⟩
  simp [tree, show 0 < n from hn]

def shortCover (n k : ℕ) := (cover n).filter fun w => w.length < k

lemma right_bound (n k : ℕ) (hk : k ≤ n) :
    (pop rights k).card ≤ 1 + (shortCover n k).card := by
  induction k with
  | zero => exact (pop_zero rights).trans (Nat.le_add_right _ _)
  | succ k ih =>
    have step : (pop rights (k+1)).card ≤ (pop rights k).card + (pop strong k).card :=
      pop_step rights (fun _ _ => rights_tail) k
    have dis : Disjoint (shortCover n k) (pop strong k) := by
      apply Finset.disjoint_left.mpr
      intro w hw hp
      have hl : w.length < k := (Finset.mem_filter.mp hw).2
      have he := (mem_pop.mp hp).1
      omega
    have sub : shortCover n k ∪ pop strong k ⊆ shortCover n (k+1) := by
      intro w hw
      rw [shortCover, Finset.mem_filter]
      rcases Finset.mem_union.mp hw with h | h
      · obtain ⟨hm, hl⟩ := Finset.mem_filter.mp h
        exact ⟨hm, Nat.lt_succ_of_lt hl⟩
      · obtain ⟨hl, _, hs⟩ := mem_pop.mp h
        exact ⟨in_cover hs (by omega), by omega⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis] at le
    have prev := ih (by omega)
    omega

lemma pop_bound (n k : ℕ) (hk : k ≤ n) :
    (pop Smooth k).card ≤ 1 + k * (1 + 2 * mass n) := by
  induction k with
  | zero => simpa using pop_zero Smooth
  | succ k ih =>
    have hk' : k ≤ n := by omega
    have step := pop_step Smooth (fun _ _ => smooth_tail) k
    have cov : (shortCover n k).card ≤ 2 * mass n :=
      (Finset.card_filter_le _ _).trans (card_cover n)
    have right := right_bound n k hk'
    have left := left_le_right k
    have prev := ih hk'
    rw [Nat.succ_mul]
    omega

lemma estimate (n : ℕ) (hn : 1 ≤ n) : count n ≤ 5 * n * mass n := by
  apply ((count_pop n).trans (pop_bound n n le_rfl)).trans
  have hm : 1 ≤ mass n := mass_pos hn
  have hnm : n ≤ n * mass n := by simpa using Nat.mul_le_mul_left n hm
  nlinarith only [hn, hnm]

end SmoothTree
end

open SmoothTree in
theorem OMA.solution : OMA.R_smooth_words_complexity_R1.H1 := by
  refine ⟨tree, ⟨rfl, ?_⟩, ?_, ?_⟩
  · intro d j hj
    rw [tree_lo hj, tree_hi]
    have hb := tree_bin d j
    exact ⟨⟨rfl, child_bin _, child_runs hb⟩,
      ⟨rfl, child_bin _, child_runs (flip_bin hb)⟩⟩
  · intro d j hj
    exact_mod_cast balance_nat d j hj
  · intro n hn
    have h := (Nat.cast_le (α := ℝ)).mpr (estimate n hn)
    simpa only [mass, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero] using h
