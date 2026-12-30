import OMAStatements.S_arxiv_2501_03754

-- Reduction arxiv-2501.03754.R2 of Do perfect powers repel partition numbers?
-- Credit: @Aranduil
import Mathlib

/-!
Merca, Ono and Tsai, arXiv:2501.03754, equation (1) and Conjecture 1.
For the gap [r^k,(r+1)^k] containing p(n), divide the gap width by one
plus the distance from each endpoint, using integer quotients. The added
one keeps the left statistic well-defined even at an exact power.

Two quadratic estimates on partial sums of these statistics suffice.
The reason is elementary: the squared width dominates p(n), which in
turn admits a quintic lower bound. This yields an explicit cutoff for
each fixed distance in terms of the two implied constants.
-/

namespace OMA.R_arxiv_2501_03754_R2

open Finset

/-- Choose multiplicities for parts 2 through 6 independently, filling
the remaining weight with ones. -/
private lemma growth (n : ℕ) : (n/20+1)^5 ≤ Fintype.card (Nat.Partition n) := by
  let V := Fin 5 → Fin (n/20+1)
  let weight (f : V) := 2*(f 0 : ℕ) + 3*(f 1 : ℕ) + 4*(f 2 : ℕ) +
    5*(f 3 : ℕ) + 6*(f 4 : ℕ)
  let parts (f : V) := Multiset.replicate (n - weight f) (1:ℕ) +
    Multiset.replicate (f 0 : ℕ) 2 + Multiset.replicate (f 1 : ℕ) 3 +
    Multiset.replicate (f 2 : ℕ) 4 + Multiset.replicate (f 3 : ℕ) 5 +
    Multiset.replicate (f 4 : ℕ) 6
  have sum_parts (f : V) : (parts f).sum = n := by
    have h : weight f ≤ n := by
      dsimp only [weight]
      have h₀ := (f 0).isLt
      have h₁ := (f 1).isLt
      have h₂ := (f 2).isLt
      have h₃ := (f 3).isLt
      have h₄ := (f 4).isLt
      omega
    simp only [parts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have he := Nat.sub_add_cancel h
    dsimp only [weight] at he ⊢
    omega
  let encode : V → Nat.Partition n := fun f => Nat.Partition.ofSums n (parts f) (sum_parts f)
  have read (f : V) (i : Fin 5) : (encode f).parts.count (i.val+2) = (f i : ℕ) := by
    rw [show encode f = Nat.Partition.ofSums n (parts f) (sum_parts f) from rfl,
      Nat.Partition.count_ofSums_of_ne_zero _ (by omega)]
    fin_cases i <;> norm_num [parts, Multiset.count_replicate] <;> rfl
  have hinj : Function.Injective encode := by
    intro f g h
    funext i
    apply Fin.ext
    rw [← read f i, ← read g i, h]
  simpa only [V, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective encode hinj

/-- Squared consecutive-power spacing dominates every number inside the gap. -/
private lemma width (p k : ℕ) (hk : 1 < k) :
    let r := Nat.nthRoot k p
    p < ((r+1)^k - r^k)^2 := by
  let r := Nat.nthRoot k p
  have hw : (r+1)^(k-1) ≤ (r+1)^k - r^k := by
    have h : r^(k-1) ≤ (r+1)^(k-1) := Nat.pow_le_pow_left (by omega) _
    have h' := Nat.mul_le_mul_right r h
    have h₁ : (r+1)^k = (r+1)^(k-1)*(r+1) := by
      rw [← pow_succ, Nat.sub_add_cancel hk.le]
    have h₂ : r^k = r^(k-1)*r := by
      rw [← pow_succ, Nat.sub_add_cancel hk.le]
    rw [h₁, h₂, mul_add, mul_one]
    omega
  calc
    p < (r+1)^k := Nat.lt_pow_nthRoot_add_one (by omega : k ≠ 0) p
    _ ≤ (r+1)^((k-1)*2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ((r+1)^(k-1))^2 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hw _

private lemma cutoff {n C d w z : ℕ}
    (hw : Fintype.card (Nat.Partition n) < w^2) (hz : z ≤ d)
    (ht : w/(z+1) ≤ C*(n+1)^2) :
    n < 20^5 * ((C+1)*(d+1))^2 := by
  have h : w < (C*(n+1)^2+1)*(z+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < z+1)).mp (by omega)
  have h' : w ≤ (n+1)^2 * ((C+1)*(d+1)) := by
    calc
      w ≤ (C*(n+1)^2+1)*(z+1) := h.le
      _ ≤ ((C+1)*(n+1)^2)*(d+1) := by
        apply Nat.mul_le_mul _ (by omega)
        rw [add_mul, one_mul]
        exact Nat.add_le_add_left (show 0 < (n+1)^2 by positivity) _
      _ = _ := by ring
  have h₀ : n+1 ≤ 20 * (n/20+1) := by omega
  have huge : (n+1)^4 * (n+1) < (n+1)^4 * (20^5 * ((C+1)*(d+1))^2) := by
    calc
      _ = (n+1)^5 := by ring
      _ ≤ (20 * (n/20+1))^5 := Nat.pow_le_pow_left h₀ _
      _ = 20^5 * (n/20+1)^5 := mul_pow _ _ _
      _ ≤ 20^5 * Fintype.card (Nat.Partition n) := Nat.mul_le_mul_left _ (growth n)
      _ < 20^5 * w^2 := Nat.mul_lt_mul_of_pos_left hw (by norm_num)
      _ ≤ 20^5 * ((n+1)^2 * ((C+1)*(d+1)))^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h' _)
      _ = _ := by ring
  exact lt_trans (Nat.lt_succ_self n) (Nat.lt_of_mul_lt_mul_left huge)

/-- Quadratic bound for the sum of reciprocal relative left distances. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 < k → ∃ C : ℕ, ∀ N : ℕ,
    (∑ n ∈ range (N+1),
      let p := Fintype.card (Nat.Partition n)
      let r := Nat.nthRoot k p
      ((r+1)^k - r^k) / (p - r^k + 1)) ≤ C * (N+1)^2

/-- Quadratic bound for the corresponding right distances. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 < k → ∃ C : ℕ, ∀ N : ℕ,
    (∑ n ∈ range (N+1),
      let p := Fintype.card (Nat.Partition n)
      let r := Nat.nthRoot k p
      ((r+1)^k - r^k) / ((r+1)^k - p + 1)) ≤ C * (N+1)^2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_03754.main := by
  intro hl hr k hk d
  obtain ⟨A,hA⟩ := hl k hk
  obtain ⟨B,hB⟩ := hr k hk
  let C := max A B
  apply (Set.finite_Iio (20^5 * ((C+1)*(d+1))^2)).subset
  rintro n ⟨m, hm⟩
  let p := Fintype.card (Nat.Partition n)
  let r := Nat.nthRoot k p
  let w := (r+1)^k - r^k
  have hw : p < w^2 := width p k hk
  have hx : (p : ℤ) - (m^k : ℕ) ≤ d ∧ -(d : ℤ) ≤ (p : ℤ) - (m^k : ℕ) := by
    push_cast
    exact (abs_le.mp hm).symm
  have term_bound (f : ℕ → ℕ) {c : ℕ}
      (h : ∑ i ∈ range (n+1), f i ≤ c*(n+1)^2) : f n ≤ c*(n+1)^2 :=
    (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self n))).trans h
  rcases le_or_gt m r with h | h
  · have hnear : p - r^k ≤ d := by
      have := Nat.pow_le_pow_left h k
      omega
    have hc : w / (p-r^k+1) ≤ A*(n+1)^2 :=
      term_bound (fun j =>
        let x := Fintype.card (Nat.Partition j)
        let y := Nat.nthRoot k x
        ((y+1)^k-y^k) / (x-y^k+1)) (hA n)
    exact cutoff (n:=n) (C:=C) (d:=d) hw hnear (hc.trans (Nat.mul_le_mul_right _ (le_max_left A B)))
  · have hnear : (r+1)^k - p ≤ d := by
      have := Nat.pow_le_pow_left (show r+1 ≤ m by omega) k
      omega
    have hc : w / ((r+1)^k-p+1) ≤ B*(n+1)^2 :=
      term_bound (fun j =>
        let x := Fintype.card (Nat.Partition j)
        let y := Nat.nthRoot k x
        ((y+1)^k-y^k) / ((y+1)^k-x+1)) (hB n)
    exact cutoff (n:=n) (C:=C) (d:=d) hw hnear (hc.trans (Nat.mul_le_mul_right _ (le_max_right A B)))

end OMA.R_arxiv_2501_03754_R2
