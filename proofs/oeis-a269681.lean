import OMAStatements.S_oeis_a269681
-- Credit: @yongukpark

open PowerSeries Finset
open OMA.S_oeis_a269681

private abbrev R {n} (x y : Fin (n + 1)) := y = x + 1 ∨ x = y + 1

private theorem D (k) : (a (k + 1) : ℚ) = if k=0 then 22 else (k:ℚ)^6 + 12*k^5 + 50*k^4 + 112*k^3 + 147*k^2 + 104*k + 36 := by
  let F m (v : Fin (k + 2)) l : ℚ := ∑ x : Fin m → Fin (k + 2), if (l ++ reps (Fin.cons v x : Fin (m + 1) → _)).IsChain R then 1 else 0
  have P m v l : F (m + 1) v l = ∑ y, F m y l - F m v l + F m v (l ++ [v]) := by
    have J (x : Fin (m + 1) → _) : reps (Fin.cons v x : Fin (m + 2) → _) = if v = x 0 then v :: reps x else reps x := by
      simp [reps, List.finRange_succ, List.filterMap_map, List.filterMap_cons]
      split_ifs <;> simp_all
    change ∑ _, _ = _
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ (F m · l) (mem_univ v), add_comm, add_sub_cancel_left]
    congr 1
    · apply sum_congr rfl
      intro y h
      simp [F, Fin.consEquiv, J, (ne_of_mem_erase h).symm]
    simp [F, Fin.consEquiv, J]
  have T m l : ∑ v, F (m + 1) v l = (k + 1) * ∑ v, F m v l + ∑ v, F m v (l ++ [v]) := by
    simp [P, sum_add_distrib]
    ring
  have L m r v : F m v [r, v] = (if R r v then 1 else 0) * F m v [v] := by
    simp [F, ite_and, mul_sum, -sum_boole]
    split_ifs <;> simp
  have Z v : F 0 v [] = 1 ∧ ∀ r, F 0 v [r] = 1 := by simp [F, reps]
  have V (x : Fin (k + 2)) : (∑ y, if R x y then 1 else 0 : ℚ) = 2 - if k = 0 then 1 else 0 := by
    have c (y : Fin (k + 2)) : x = y + 1 ↔ y = x - 1 := by simp [eq_sub_iff_add_eq, eq_comm]
    have d : x + 1 = x - 1 ↔ k = 0 := by
      rw [eq_sub_iff_add_eq, add_assoc, add_eq_left]
      rcases k with _ | k <;> simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt]
    rw [sum_congr rfl fun y _ => (show _ = (if y = x + 1 then 1 else 0 : ℚ) + (if y = x - 1 then 1 else 0) - if y = x + 1 then if k = 0 then 1 else 0 else 0 by grind)]
    simp [sum_add_distrib, sum_sub_distrib, -sum_boole]
    ring
  have : a (k + 1) = ∑ v, F 5 v [] := by
    rw [a, card_filter]
    push_cast
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    rfl
  clear_value F
  simp [this, ↓T, fun m r v => P m v [r], L, Z, V, mul_comm _ (k : ℚ), mul_left_comm _ (k : ℚ), add_mul, mul_add, mul_sub, mul_two, sum_add_distrib, ← mul_sum, ← sum_mul, -sum_boole, -mul_ite, -ite_mul]
  split_ifs with e
  · subst k;norm_num
  · ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269681.main := by
  refine ⟨?_,fun n h => ?_⟩
  · have D := D
    generalize a = f at *
    ring_nf
    ext n
    obtain h | ⟨n,rfl⟩ := (lt_or_ge n 9).imp_right Nat.exists_eq_add_of_le'
    on_goal 1 => interval_cases n
    all_goals
      simp [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',D]
      try ring
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
  qify
  simp [D]
  ring
