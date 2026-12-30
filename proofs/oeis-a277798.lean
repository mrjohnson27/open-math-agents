import OMAStatements.S_oeis_a277798

open OMA.S_oeis_a277798 PowerSeries

namespace Rule1

def update (c r l u d : Bool) : Bool :=
  (1 : ℕ).testBit (c.toNat + 2 * (r.toNat + l.toNat + u.toNat + d.toNat))

lemma step (t : ℕ) (i j : ℤ) :
    cell 1 (t + 1) i j = update (cell 1 t i j) (cell 1 t (i + 1) j)
      (cell 1 t (i - 1) j) (cell 1 t i (j + 1)) (cell 1 t i (j - 1)) := rfl

lemma update_true_iff : ∀ c r l u d,
    update c r l u d = true ↔ (c = false ∧ r = false ∧ l = false ∧ u = false ∧ d = false) := by
  decide

lemma step_from_even {t : ℕ} (h : ∀ i j : ℤ, cell 1 t i j = decide (i = 0 ∧ j = 0))
    (i j : ℤ) : cell 1 (t + 1) i j = decide (1 < i.natAbs + j.natAbs) := by
  rw [Bool.eq_iff_iff, step, update_true_iff]
  simp only [h, decide_eq_false_iff_not, decide_eq_true_eq]
  omega

lemma step_from_odd {t : ℕ} (h : ∀ i j : ℤ, cell 1 t i j = decide (1 < i.natAbs + j.natAbs))
    (i j : ℤ) : cell 1 (t + 1) i j = decide (i = 0 ∧ j = 0) := by
  rw [Bool.eq_iff_iff, step, update_true_iff]
  simp only [h, decide_eq_false_iff_not, decide_eq_true_eq]
  omega

lemma cell_even (m : ℕ) : ∀ i j : ℤ, cell 1 (2 * m) i j = decide (i = 0 ∧ j = 0) := by
  induction m with
  | zero => intro i j; rfl
  | succ m ih =>
    rw [Nat.mul_succ]
    exact step_from_odd (step_from_even ih)

lemma cell_odd (m : ℕ) (i j : ℤ) : cell 1 (2 * m + 1) i j = decide (1 < i.natAbs + j.natAbs) :=
  step_from_even (cell_even m) i j

lemma a_even (m : ℕ) : a (2 * m) = (10 : ℤ) ^ (2 * m) := by
  simp [a, cell_even]

lemma a_odd_mul (m : ℕ) : (a (2 * m + 1) : ℚ) * 9 = (10 : ℚ) ^ (2 * m) - 1 := by
  have ha : a (2 * m + 1) = ∑ j ∈ Finset.range (2 * m), (10 : ℤ) ^ j := by
    unfold a
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    rw [← Finset.sum_range_reflect (fun j => (10:ℤ)^j)]
    simp [cell_odd]
    <;> exact Finset.sum_congr rfl fun j _ => by simp [show 2*m-1-j = 2*m-(j+1) by omega]; omega
  rw [ha]
  push_cast
  have hg := geom_sum_mul (10 : ℚ) (2 * m)
  linarith

lemma closed_form (n : ℕ) :
    (a n : ℚ) = (-10 + 89 * (-10 : ℚ) ^ n + 10 * (-1 : ℚ) ^ n + 91 * (10 : ℚ) ^ n) / 180 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [a_even]
    push_cast
    simp only [pow_mul]
    norm_num
    ring
  · have hm := a_odd_mul m
    simp only [pow_succ, pow_mul] at hm ⊢
    norm_num at hm ⊢
    linarith

lemma recurrence (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℚ) = 101 * a (n - 2) - 100 * a (n - 4) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.reduceSubDiff, closed_form]
  ring

end Rule1

open Rule1

theorem OMA.solution : type_of% @OMA.S_oeis_a277798.main := by
  refine ⟨?_, recurrence, closed_form⟩
  ring_nf
  ext (_|_|_|_|k) <;> simp [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow]
  all_goals norm_num [closed_form, pow_add] <;> ring
  all_goals decide
