import OMAStatements.S_oeis_a266450

open OMA.S_oeis_a266450 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266450.main := by
  let P (m : ℕ) (i : ℤ) := decide (i = m - 4 ∨ i = m - 3 ∨ i = m - 2 ∨ i = m)
  let Q (m : ℕ) (i : ℤ) := decide (i ≤ m - 6 ∨ i = m - 4 ∨ m + 1 ≤ i)
  have st (m : ℕ) : ((∀ i, row 25 (2*m) i = P m i) → ∀ i, row 25 (2*m+1) i = Q m i) ∧
      ((∀ i, row 25 (2*m+1) i = Q m i) → ∀ i, row 25 (2*m+2) i = P (m+1) i) := by
    refine ⟨fun h i => ?_, fun h i => ?_⟩ <;> show rule 25 _ _ _ = _ <;> simp only [h,P,Q] <;> try push_cast
    all_goals rcases (by omega : i < m-6 ∨ (m-6 ≤ i ∧ i ≤ m+2) ∨ m+2 < i) with h|⟨h,h'⟩|h
    all_goals first
      | simp (disch := omega) only [decide_eq_true, decide_eq_false]; decide
      | obtain ⟨j,hj,rfl⟩ : ∃ j : ℕ, j ≤ 8 ∧ i = j + m - 6 := ⟨(i-m+6).toNat, by omega, by omega⟩
        interval_cases j <;> simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
  have pat (m : ℕ) (hm : 2 ≤ m) : ∀ i, row 25 (2*m) i = P m i := by
    induction m, hm using Nat.le_induction with
    | base =>
      intro i
      rcases (by omega : i < -6 ∨ (-6 ≤ i ∧ i ≤ 6) ∨ 6 < i) with h|⟨_,_⟩|h
      all_goals first
        | simp (disch := omega) only [row,P,decide_eq_false]; decide
        | interval_cases i <;> decide
    | succ m _ ih => exact (st m).2 ((st m).1 ih)
  have ov : ∀ m, 2 ≤ m → (off (2 * m) : ℤ) = 4 * m - 3 ∧ off (2 * m + 1) = 5 := fun m hm => by
    constructor
    · have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * (2 * m) + 1)) (fun k : ℕ => row 25 (2 * m) ((k : ℤ) - (2 * m : ℕ)) = false)
      rw [show (Finset.range _).filter (fun k : ℕ => ¬ row 25 (2 * m) ((k : ℤ) - (2 * m : ℕ)) = false) = {3 * m - 4, 3 * m - 3, 3 * m - 2, 3 * m} by
        ext k; simp [pat m hm, P]; omega] at h
      simp (disch := simp <;> omega) only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.card_range] at h
      rw [off]; omega
    · rw [off, show (Finset.range _).filter _ = {3 * m - 4, 3 * m - 2, 3 * m - 1, 3 * m, 3 * m + 1} by
        ext k; simp [(st m).1 (pat m hm), Q]; omega]
      simp (disch := simp <;> omega) only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.card_range]
  have cf : ∀ n, 2 < n → 4 * (a n : ℤ) = 2 * n ^ 2 + 2 * ((-1) ^ n + 3) * n - 7 * (-1) ^ n - 1 := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => rw [show a 3 = 9 by decide +kernel]; norm_num
    | succ n hn ih =>
      rw [show a (n + 1) = a n + off (n + 1) from Finset.sum_range_succ _ _]
      obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · have := (ov m (by omega)).2; push_cast at ih ⊢; simp [pow_succ, pow_mul, this] at ih ⊢; linarith
      · have := (ov (m + 1) (by omega)).1; rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
        push_cast at ih this ⊢; simp [pow_succ, pow_mul] at ih ⊢; linarith
  have rc : ∀ n, 7 < n → (a n : ℤ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) := fun n hn => by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 8 ≤ n from hn)
    simp only [Nat.reduceSubDiff]
    have := cf (m + 8) (by omega); have := cf (m + 7) (by omega); have := cf (m + 6) (by omega)
    have := cf (m + 5) (by omega); have := cf (m + 4) (by omega); have := cf (m + 3) (by omega)
    push_cast at *; ring_nf at *; linarith
  refine ⟨cf, rc, ?_⟩
  generalize hg : (fun n => (a n : ℤ)) = g
  have hr : ∀ k, g (k + 8) = g (k + 7) + 2 * g (k + 6) - 2 * g (k + 5) - g (k + 4) + g (k + 3) := fun k => by
    subst hg; exact rc (k + 8) (by omega)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ : g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 5 ∧ g 3 = 9 ∧ g 4 = 14 ∧ g 5 = 19 ∧ g 6 = 28 ∧ g 7 = 33 := by
    subst hg; decide +kernel
  ring_nf
  ext (_|_|_|_|_|_|_|_|k) <;>
    simp [-eq_intCast, ← map_ofNat C, coeff_X, coeff_X_pow, coeff_mul_X_pow', Nat.add_assoc,
      h0,h1,h2,h3,h4,h5,h6,h7,hr] <;> norm_num <;> ring
