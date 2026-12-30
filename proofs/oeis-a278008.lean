import OMAStatements.S_oeis_a278008

namespace OMA.S_oeis_a278008

open PowerSeries

abbrev R := Fin 3 × Fin 3

-- Count the continuations with prescribed previous and current rows.
def D : ℕ → Option R → R → ℕ
  | 0, p, c => if rowOK p c none then 1 else 0
  | m+1, p, c => ∑ r : R, if rowOK p c (some r) then D m (some c) r else 0

theorem sum_cons (m : ℕ) (f : List (R) → ℕ) :
    ∑ x : Fin (m + 1) → R, f (List.ofFn x) =
      ∑ c : R, ∑ y : Fin m → R, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ => R).sum_comp]
  rw [Fintype.sum_prod_type (f := fun q : (R) × (Fin m → R) =>
    f (List.ofFn ((Fin.consEquiv fun _ => R) q)))]
  simp [List.ofFn_succ]

theorem scan (n : ℕ) (p : Option R) (c : R) :
    (∑ y : Fin n → R, if okRows p c (List.ofFn y) then 1 else 0) = D n p c := by
  induction n generalizing p c with
  | zero => simp [okRows,D]
  | succ n ih =>
    rw [sum_cons n (fun l => if okRows p c l then 1 else 0),D]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases e : rowOK p c (some r) <;> simp [okRows,e,ih]

theorem start (n : ℕ) : a (n+1) = ∑ c : R, if c.1 = 0 then D n none c else 0 := by
  rw [a,Finset.card_filter,sum_cons n (fun l => if valid l then 1 else 0)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← scan]; by_cases h : c.1 = 0 <;> simp [valid,h]

set_option maxHeartbeats 2000000 in
theorem step (m : ℕ) : ∀ (p : Option R) (c : R),
    D (m+3) p c = 5 * D (m+2) p c + 8 * D (m+1) p c := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    intro p c
    have eq (k : ℕ) : D (k+1) p c = ∑ r : R, if rowOK p c (some r) then D k (some c) r else 0 := by rw [D]
    rw [eq (m+3),eq (m+2),eq (m+1),Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp [ih]

lemma values : a 1 = 0 ∧ a 2 = 6 ∧ a 3 = 30 := by
  rw [start 0,start 1,start 2]
  decide +kernel

theorem recurrence (n : ℕ) : a (n+3) = 5*a (n+2) + 8*a (n+1) := by
  cases n with
  | zero => obtain ⟨h,i,j⟩ := values; norm_num [h,i,j]
  | succ n =>
    rw [start (n+3),start (n+2),start (n+1),Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp [step]

open Real in
theorem scaled (m : ℕ) :
    19*(a (m+1):ℝ)*2^(m+4) =
      (57-5*√57)*(5+√57)^(m+1)+(5-√57)^(m+1)*(57+5*√57) := by
  have hs : (√57)^2 = 57 := Real.sq_sqrt (by norm_num)
  obtain ⟨h,i,j⟩ := values
  have recn := recurrence
  generalize a = f at *
  induction m using Nat.twoStepInduction with
  | zero => rw [h]; push_cast; nlinarith
  | one => rw [i]; push_cast; nlinarith
  | more n u v =>
    rw [recn n]; push_cast
    linear_combination 10*v + 32*u -
      ((57-5*√57)*(5+√57)^(n+1)+(5-√57)^(n+1)*(57+5*√57))*hs

end OMA.S_oeis_a278008

open OMA.S_oeis_a278008 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a278008.main := by
  constructor
  · obtain ⟨h,i,j⟩ := values
    have recn := recurrence
    generalize a = f at *
    rw [← map_ofNat (C (R := ℤ)) 5,← map_ofNat (C (R := ℤ)) 8,← map_ofNat (C (R := ℤ)) 6]
    simp only [mul_sub,pow_succ,←mul_assoc,mul_one,pow_zero]
    ext (_|_|_|n) <;>
      simp only [map_sub,coeff_mul_C,coeff_succ_mul_X,coeff_zero_mul_X,coeff_mk,coeff_C] <;>
      norm_num [h,i,Nat.add_assoc]
    rw [recn n]; push_cast; ring
  · rintro (_|m) hm
    · omega
    rw [show -3 - ((m+1:ℕ):ℤ) = -((m+4:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
    field_simp
    linear_combination scaled m
