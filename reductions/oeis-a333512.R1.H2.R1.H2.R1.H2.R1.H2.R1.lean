import OMAReductions.R_oeis_a333512_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A333512
-- Follows the unequal-length branch of @perturbedmuffin.
-- The finite obstruction also appears in my proof for the preceding interval.

namespace OMA.R_oeis_a333512_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Eliminate an infinite family by digit lengths alone. Any surviving base
b must satisfy n ≥ b^(jb+2) simultaneously for every j with 3^j ≤ b.
Thus log n must be at least of order b(log b)^2. Separate words whose
outer bases have exactly two digits of difference (a single drop) from
the larger drops. The remaining palindrome exclusions are open. -/

/-- A single total drop of two digits. -/
def H1 : Prop :=
  ∀ n b : ℕ, n.Prime → 2 ≤ b → 65536 ≤ n →
    (∀ j : ℕ, 3 ^ j ≤ b → b ^ (j * b + 2) ≤ n) →
    5 ≤ (Nat.digits b n).length → 3 ≤ (Nat.digits (b + 3) n).length →
    (∀ i < 4, Odd (Nat.digits (b + i) n).length) →
    (Nat.digits b n).length = (Nat.digits (b + 3) n).length + 2 →
    ¬ ∀ i < 4, (Nat.digits (b + i) n).reverse = Nat.digits (b + i) n

/-- At least four digits of total drop. -/
def H2 : Prop :=
  ∀ n b : ℕ, n.Prime → 2 ≤ b → 65536 ≤ n →
    (∀ j : ℕ, 3 ^ j ≤ b → b ^ (j * b + 2) ≤ n) →
    5 ≤ (Nat.digits b n).length → 3 ≤ (Nat.digits (b + 3) n).length →
    (∀ i < 4, Odd (Nat.digits (b + i) n).length) →
    (Nat.digits (b + 3) n).length + 4 ≤ (Nat.digits b n).length →
    ¬ ∀ i < 4, (Nat.digits (b + i) n).reverse = Nat.digits (b + i) n

-- Odd digit length forces a jump from each odd power to the next
-- even power. This uses only lengths, not primality or palindrome tests.
lemma oddLengthGap (n b : ℕ) (lo : 27 ≤ n) (hb : 2 ≤ b)
    (five : 5 ≤ (Nat.digits b n).length)
    (gap : (Nat.digits (b + 3) n).length + 2 ≤ (Nat.digits b n).length)
    (odd : ∀ i < 4, Odd (Nat.digits (b + i) n).length) : 65536 ≤ n := by
  have jump (a r : ℕ) (ha : b ≤ a) (ha' : a ≤ b + 3)
      (start : a ^ (2 * r + 1) ≤ n) : a ^ (2 * r + 2) ≤ n := by
    have h := odd (a - b) (by omega)
    rw [Nat.add_sub_of_le ha] at h
    obtain ⟨j, hj⟩ := h
    have high := (Nat.lt_digits_length_iff (by omega : 1 < a) n).mpr start
    apply (Nat.lt_digits_length_iff (by omega : 1 < a) n).mp
    omega
  have fourth : b ^ 4 ≤ n := (Nat.lt_digits_length_iff (by omega : 1 < b) n).mp five
  by_cases large : 6 ≤ b
  · -- The last base already has four digits. The gap then forces
    -- at least six digits in the first base, hence at least seven.
    have bound : (b + 3) ^ 3 ≤ b ^ 4 := by
      by_cases big : 8 ≤ b
      · calc
          _ ≤ (2 * b) ^ 3 := Nat.pow_le_pow_left (by omega) _
          _ = 8 * b ^ 3 := mul_pow 2 b 3
          _ ≤ b * b ^ 3 := Nat.mul_le_mul_right _ big
          _ = b ^ 4 := by rw [pow_succ b 3, Nat.mul_comm]
      · rcases (show b = 6 ∨ b = 7 by omega) with rfl | rfl <;> decide
    have last := (Nat.lt_digits_length_iff (by omega : 1 < b + 3) n).mpr
      (bound.trans fourth)
    have sixth := jump b 2 le_rfl (by omega)
      ((Nat.lt_digits_length_iff (by omega : 1 < b) n).mp (by omega))
    by_cases big : 7 ≤ b
    · exact (show 65536 ≤ 7 ^ 6 by decide).trans ((Nat.pow_le_pow_left big 6).trans sixth)
    · have h := jump 8 2 (by omega) (by omega)
        ((show 8 ^ 5 ≤ 6 ^ 6 by decide).trans ((Nat.pow_le_pow_left large 6).trans sixth))
      exact (show 65536 ≤ 8 ^ 6 by decide).trans h
  have block : 4096 ≤ n := by
    by_cases low : b ≤ 4
    · have base : 256 ≤ n := by
        by_cases small : b ≤ 3
        · have h := jump 3 1 (by omega) (by omega) lo
          exact jump 4 1 (by omega) (by omega) ((show 4 ^ 3 ≤ 3 ^ 4 by decide).trans h)
        · exact (Nat.pow_le_pow_left (show 4 ≤ b by omega) 4).trans fourth
      by_cases two : b = 2
      · have h := jump 3 2 (by omega) (by omega) ((show 3 ^ 5 ≤ 256 by decide).trans base)
        have h' := jump 2 4 (by omega) (by omega) ((show 2 ^ 9 ≤ 3 ^ 6 by decide).trans h)
        exact jump 4 2 (by omega) (by omega) h'
      · have h := jump 6 1 (by omega) (by omega) ((show 6 ^ 3 ≤ 256 by decide).trans base)
        exact jump 4 2 (by omega) (by omega) ((show 4 ^ 5 ≤ 6 ^ 4 by decide).trans h)
    · exact jump 8 1 (by omega) (by omega) ((show 8 ^ 3 ≤ 5 ^ 4 by decide).trans
        ((Nat.pow_le_pow_left (show 5 ≤ b by omega) 4).trans fourth))
  have h5 := jump 5 2 (by omega) (by omega) ((show 5 ^ 5 ≤ 4096 by decide).trans block)
  by_cases two : b = 2
  · have h2 := jump 2 6 (by omega) (by omega) ((show 2 ^ 13 ≤ 5 ^ 6 by decide).trans h5)
    exact jump 4 3 (by omega) (by omega) h2
  have h6 := jump 6 2 (by omega) (by omega) ((show 6 ^ 5 ≤ 5 ^ 6 by decide).trans h5)
  by_cases low : b ≤ 4
  · exact jump 4 3 (by omega) (by omega) ((show 4 ^ 7 ≤ 6 ^ 6 by decide).trans h6)
  · have h := jump 8 2 (by omega) (by omega) ((show 8 ^ 5 ≤ 6 ^ 6 by decide).trans h6)
    exact (show 65536 ≤ 8 ^ 6 by decide).trans h

-- An integral version of (1 + 1/a)^a ≤ 3. The quadratic weight
-- W(t) = t(a+t)+a² drops fast enough when t decreases from a to 0.
lemma adjacentPower (a : ℕ) (ha : 0 < a) :
    (a + 1) ^ a ≤ 3 * a ^ a := by
  let W (t : ℕ) := t * (a + t) + a ^ 2
  have step (t : ℕ) (ht : t ≤ a) : (a + 1) * W t ≤ a * W (t + 1) := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ht
    calc
      _ ≤ (a + 1) * W t + (t * r + a) := Nat.le_add_right _ _
      _ = a * W (t + 1) := by dsimp [W]; rw [hr]; ring
  have iter (m : ℕ) (hm : m ≤ a) :
      (a + 1) ^ m * W (a - m) ≤ a ^ m * (3 * a ^ 2) := by
    induction m with
    | zero =>
      simp only [pow_zero, one_mul, Nat.sub_zero]
      dsimp [W]
      exact le_of_eq (by ring)
    | succ m ih =>
      let t := a - (m + 1)
      calc
        _ = (a + 1) ^ m * ((a + 1) * W t) := by rw [pow_succ, mul_assoc]
        _ ≤ (a + 1) ^ m * (a * W (t + 1)) :=
          Nat.mul_le_mul_left _ (step t (Nat.sub_le _ _))
        _ = a * ((a + 1) ^ m * W (a - m)) := by
          rw [show t + 1 = a - m by dsimp [t]; omega, mul_left_comm]
        _ ≤ a * (a ^ m * (3 * a ^ 2)) := Nat.mul_le_mul_left a (ih (by omega))
        _ = a ^ (m + 1) * (3 * a ^ 2) := by rw [pow_succ]; ring
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < a ^ 2 from Nat.pow_pos ha)
  have last := iter a le_rfl
  simp only [Nat.sub_self, W, zero_mul, zero_add] at last
  exact last.trans_eq (by ring)

-- A length drop by at least two between adjacent bases gives
-- a^(k+1) ≤ n < (a+1)^k. Hence k must exceed a*j whenever 3^j ≤ a.
lemma adjacentDrop (n a j : ℕ) (ha : 2 ≤ a) (hj : 3 ^ j ≤ a)
    (drop : (Nat.digits (a + 1) n).length + 2 ≤ (Nat.digits a n).length) :
    a ^ (j * a + 2) ≤ n := by
  let k := (Nat.digits (a + 1) n).length
  have low : a ^ (k + 1) ≤ n := (Nat.lt_digits_length_iff (by omega : 1 < a) n).mp drop
  have high : n < (a + 1) ^ k := Nat.lt_base_pow_length_digits (by omega : 1 < a + 1)
  have hp : 0 < a := by omega
  have far : j * a < k := by
    by_contra! small
    have big : (a + 1) ^ (j * a) ≤ a * a ^ (j * a) := by
      rw [Nat.mul_comm j a, pow_mul, pow_mul]
      have h := Nat.pow_le_pow_left (adjacentPower a hp) j
      rw [mul_pow] at h
      exact h.trans (Nat.mul_le_mul_right _ hj)
    let e := j * a - k
    have eq : k + e = j * a := Nat.add_sub_of_le small
    have impossible : (a + 1) ^ k * a ^ e ≤ a ^ (k + 1) * a ^ e := by
      calc
        _ ≤ (a + 1) ^ k * (a + 1) ^ e :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a) _)
        _ = (a + 1) ^ (j * a) := by rw [← pow_add, eq]
        _ ≤ a * a ^ (j * a) := big
        _ = a ^ (k + 1) * a ^ e := by rw [← eq, pow_add, pow_succ]; ring
    exact (not_le_of_gt (low.trans_lt high))
      (Nat.le_of_mul_le_mul_right impossible (Nat.pow_pos hp))
  exact (Nat.pow_le_pow_right hp (show j * a + 2 ≤ k + 1 by omega)).trans low

lemma oddAsymptotic (n b j : ℕ) (hb : 2 ≤ b)
    (gap : (Nat.digits (b + 3) n).length + 2 ≤ (Nat.digits b n).length)
    (odd : ∀ i < 4, Odd (Nat.digits (b + i) n).length)
    (hj : 3 ^ j ≤ b) : b ^ (j * b + 2) ≤ n := by
  have edge : ∃ a : ℕ, b ≤ a ∧ a ≤ b + 2 ∧
      (Nat.digits (a + 1) n).length + 2 ≤ (Nat.digits a n).length := by
    by_contra! h
    have e0 := h b le_rfl (by omega)
    have e1 := h (b + 1) (by omega) (by omega)
    have e2 := h (b + 2) (by omega) (by omega)
    obtain ⟨u, hu⟩ := odd 0 (by decide)
    obtain ⟨v, hv⟩ := odd 1 (by decide)
    obtain ⟨w, hw⟩ := odd 2 (by decide)
    obtain ⟨z, hz⟩ := odd 3 (by decide)
    change (Nat.digits (b+2) n).length + 2 > (Nat.digits (b+1) n).length at e1
    change (Nat.digits (b+3) n).length + 2 > (Nat.digits (b+2) n).length at e2
    change (Nat.digits b n).length = 2*u+1 at hu
    omega
  obtain ⟨a, lower, _, drop⟩ := edge
  have powA := adjacentDrop n a j (hb.trans lower) (hj.trans lower) drop
  have expo : j * b + 2 ≤ j * a + 2 := by
    have := Nat.mul_le_mul_left j lower
    omega
  exact (Nat.pow_le_pow_left lower (j * b + 2)).trans
    ((Nat.pow_le_pow_right (by omega : 0 < a) expo).trans powA)

theorem main : H1 → H2 → OMA.R_oeis_a333512_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro single multiple n b lo prime hb five three gap odd
  have large := oddLengthGap n b (by omega) hb five gap odd
  have bound := fun j => oddAsymptotic n b j hb gap odd
  by_cases e : (Nat.digits b n).length = (Nat.digits (b + 3) n).length + 2
  · exact single n b prime hb large bound five three odd e
  apply multiple n b prime hb large bound five three odd
  obtain ⟨i,hi⟩ := odd 0 (by decide)
  obtain ⟨j,hj⟩ := odd 3 (by decide)
  change (Nat.digits b n).length = 2*i+1 at hi
  omega

end OMA.R_oeis_a333512_R1_H2_R1_H2_R1_H2_R1_H2_R1
