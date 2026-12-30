import OMAStatements.S_mo_207082

open OMA.S_mo_207082
open scoped BigOperators
open Asymptotics Filter

noncomputable def moEnergy {d : ℕ} (x : Fin d → ℤ) : ℝ :=
  ∑ i, (x i : ℝ) ^ 2

lemma moEnergy_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ moEnergy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma moEnergy_pair {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    moEnergy (x + step (i, true)) + moEnergy (x + step (i, false)) =
      2 * moEnergy x + 2 := by
  unfold moEnergy
  rw [← Finset.sum_add_distrib]
  trans ∑ j, (2 * (x j : ℝ)^2 + if j = i then (2:ℝ) else 0)
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j; simp [step]; ring
    · simp [step,h,Pi.single_eq_of_ne h]; ring
  · simp [Finset.sum_add_distrib,Finset.mul_sum]

lemma moAverage_const {d : ℕ} (hd : 1 ≤ d) (a : ℝ) :
    (1 / (2 * d : ℝ)) * (∑ _s : Fin d × Bool, a) = a := by
  have : 0 < d := hd
  simp [Fintype.card_prod]
  field_simp

lemma moEnergy_average {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) :
    (1 / (2 * d : ℝ)) * (∑ s : Fin d × Bool, moEnergy (x + step s)) =
      moEnergy x + 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, moEnergy_pair, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : 0 < d := hd
  field_simp

lemma moStep_box {d N : ℕ} {x : Fin d → ℤ} (hx : inBox d N x)
    (s : Fin d × Bool) : inBox d (N + 1) (x + step s) := by
  intro i
  have hs : |step s i| ≤ (1 : ℤ) := by
    rcases s with ⟨j, b⟩
    by_cases h : i = j
    · subst i
      cases b <;> simp [step]
    · simp [step, Pi.single_eq_of_ne h]
  simpa [Pi.add_apply, Nat.cast_add] using
    (abs_add_le (x i) (step s i)).trans (add_le_add (hx i) hs)

lemma moEnergy_box {d N : ℕ} {x : Fin d → ℤ} (hx : inBox d N x) :
    moEnergy x ≤ (d : ℝ) * (N : ℝ) ^ 2 := by
  trans ∑ _ : Fin d, (N : ℝ)^2
  · apply Finset.sum_le_sum
    intro i _
    rw [← sq_abs]
    gcongr
    exact_mod_cast hx i
  · simp

lemma moEnergy_outside {d N : ℕ} {x : Fin d → ℤ} (hx : ¬ inBox d N x) :
    (N : ℝ)^2 ≤ moEnergy x := by
  obtain ⟨i,h⟩ := not_forall.mp hx
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => sq_nonneg (x j : ℝ)) (Finset.mem_univ i))
  rw [← sq_abs (x i : ℝ)]
  gcongr
  exact_mod_cast (lt_of_not_ge h).le

noncomputable def moTime (d N n : ℕ) (x : Fin d → ℤ) : ℝ :=
  ∑ k ∈ Finset.range n, surv d N k x

lemma moTime_outside {d N : ℕ} {x : Fin d → ℤ} (hx : ¬ inBox d N x) (n : ℕ) :
    moTime d N n x = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  cases k <;> simp [surv, hx]

lemma moTime_succ {d N : ℕ} {x : Fin d → ℤ} (hx : inBox d N x) (n : ℕ) :
    moTime d N (n + 1) x =
      1 + (1 / (2 * d : ℝ)) * ∑ s : Fin d × Bool, moTime d N n (x + step s) := by
  unfold moTime
  rw [Finset.sum_range_succ']
  simp only [surv, if_pos hx]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, add_comm]

lemma moSurv_nonneg (d N n : ℕ) (x : Fin d → ℤ) :
    0 ≤ surv d N n x := by
  induction n generalizing x with
  | zero =>
    rw [surv]
    split <;> norm_num
  | succ n ih =>
    rw [surv]
    split
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => ih _)
    · exact le_rfl

lemma moTime_upper {d : ℕ} (hd : 1 ≤ d) (N n : ℕ) (x : Fin d → ℤ)
    (hx : inBox d (N + 1) x) :
    moTime d N n x + moEnergy x ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by
  induction n generalizing x with
  | zero =>
    simpa [moTime] using moEnergy_box hx
  | succ n ih =>
    by_cases h : inBox d N x
    · rw [moTime_succ h]
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d × Bool)))
        (fun s _ => ih (x + step s) (moStep_box h s))
      have hh := mul_le_mul_of_nonneg_left hsum
        (show 0 ≤ (1 / (2 * d : ℝ)) by positivity)
      rw [Finset.sum_add_distrib, mul_add, moEnergy_average hd x, moAverage_const hd] at hh
      linarith
    · simpa [moTime_outside h, Nat.cast_add] using moEnergy_box hx

lemma moTime_lower {d : ℕ} (hd : 1 ≤ d) (N n : ℕ) (x : Fin d → ℤ) :
    (N : ℝ) ^ 2 * (1 - surv d N n x) ≤ moTime d N n x + moEnergy x := by
  induction n generalizing x with
  | zero =>
    by_cases h : inBox d N x
    · rw [surv, if_pos h]
      simpa [moTime] using moEnergy_nonneg x
    · rw [surv, if_neg h]
      simpa [moTime] using moEnergy_outside h
  | succ n ih =>
    by_cases h : inBox d N x
    · rw [moTime_succ h, surv, if_pos h]
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d × Bool)))
        (fun s _ => ih (x + step s))
      have hh := mul_le_mul_of_nonneg_left hsum
        (show 0 ≤ (1 / (2 * d : ℝ)) by positivity)
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_add_distrib] at hh
      rw [mul_add, moEnergy_average hd x, moAverage_const hd] at hh
      nlinarith only [hh]
    · rw [surv, if_neg h, moTime_outside h]
      simpa using moEnergy_outside h

lemma moTime_bounds {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    Summable (fun n => surv d N n 0) ∧
      (N : ℝ) ^ 2 ≤ expectedExitTime d N ∧
      expectedExitTime d N ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by
  have hz : moEnergy (0 : Fin d → ℤ) = 0 := by simp [moEnergy]
  have hu (n : ℕ) : moTime d N n 0 ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by
    simpa [hz] using moTime_upper hd N n 0 (by intro i; simp; positivity)
  have hs : Summable (fun n => surv d N n 0) :=
    summable_of_sum_range_le (fun n => moSurv_nonneg d N n 0) hu
  refine ⟨hs, ?_, ?_⟩
  · have ht := (hs.tendsto_atTop_zero.const_sub 1).const_mul ((N:ℝ)^2)
    rw [sub_zero,mul_one] at ht
    apply le_of_tendsto_of_tendsto' ht hs.hasSum.tendsto_sum_nat
    intro n
    simpa [hz, moTime] using moTime_lower hd N n 0
  · exact le_of_tendsto' hs.hasSum.tendsto_sum_nat hu

theorem OMA.solution : type_of% @OMA.S_mo_207082.main := by
  intro d hd
  refine ⟨fun N => (moTime_bounds hd N).1, ?_⟩
  refine ⟨IsBigO.of_bound (4 * (d : ℝ)) ?_, IsBigO.of_bound 1 ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    obtain ⟨_, hl, hu⟩ := moTime_bounds hd N
    have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((sq_nonneg _).trans hl),
      abs_of_nonneg (sq_nonneg _)]
    apply hu.trans
    rw [show 4*(d:ℝ)*N^2 = d*(2*(N:ℝ))^2 by ring]
    gcongr
    linarith
  · filter_upwards [] with N
    have hl := (moTime_bounds hd N).2.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg ((sq_nonneg _).trans hl), one_mul]
    exact hl
