import OMAReductions.R_Erdos420_erdos_420_parts_iii_R2

/-!
A descending crossing criterion. The right endpoint of the factorial window
can jump arbitrarily far forward. Only the divisor growth at the departing
end needs to be controlled, and only on one interval per scale.
-/

namespace OMA.R_Erdos420_erdos_420_parts_iii_R2_H2_R1

open Filter
open scoped ArithmeticFunction.sigma



/-- Divisibility of factorials gives monotonicity of their divisor counts. -/
def H1 : Prop := Monotone (fun n : ℕ => ((σ 0 n.factorial : ℕ) : ℤ))

theorem divisor_mono : H1 := by
  intro i j hij
  simp only [ArithmeticFunction.sigma_zero_apply]
  exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.factorial_ne_zero j)
    (Nat.factorial_dvd_factorial hij))

/-- Find a window with gain at least M followed by one with gain below
1 + 1/M, with each intervening single factorial step growing by at most
a factor 1 + 1/M. There is no prescribed intermediate gain. -/
def H2 : Prop :=
  ∀ f : ℕ → ℝ, Monotone f → (∀ n, f n ≤ Real.log n) → Tendsto f atTop atTop →
    ∀ M : ℕ, 1 ≤ M → ∃ l r : ℕ, l ≤ r ∧
      M * ((σ 0 l.factorial : ℕ) : ℤ) ≤ ((σ 0 (l + ⌊f l⌋₊).factorial : ℕ) : ℤ) ∧
      M * ((σ 0 (r + ⌊f r⌋₊).factorial : ℕ) : ℤ) < ((M : ℤ) + 1) * ((σ 0 r.factorial : ℕ) : ℤ) ∧
      ∀ i : ℕ, l ≤ i → i < r → M * ((σ 0 (i+1).factorial : ℕ) : ℤ) ≤ ((M : ℤ) + 1) * ((σ 0 i.factorial : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_Erdos420_erdos_420_parts_iii_R2.H2 := by
  intro mono blocks f hf hlog ht a b k hb hba
  let D := fun n : ℕ => ((σ 0 n.factorial : ℕ) : ℤ)
  have pos (i : ℕ) : 0 < D i := by
    unfold D
    exact_mod_cast ArithmeticFunction.sigma_pos 0 _ (Nat.factorial_ne_zero i)
  let M := (k+1)*a
  have hm : a ≤ M := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨l,r,hlr,hl,hr,step⟩ := blocks f hf hlog ht M (by omega)
  let T := fun i : ℕ => D (i + ⌊f i⌋₊)
  have bh : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have ab : (b : ℤ) + 1 ≤ a := by omega
  have mb : (b : ℤ) ≤ M := by omega
  have mp : (0 : ℤ) < M := by omega
  have start : (a : ℤ) * D l ≤ T l * b := calc
    _ ≤ (M : ℤ) * D l := mul_le_mul_of_nonneg_right (by omega) (pos l).le
    _ ≤ T l := hl
    _ ≤ T l * b := le_mul_of_one_le_right (pos _).le bh
  have finish : T r * b < (a : ℤ) * D r := by
    apply lt_of_mul_lt_mul_left _ mp.le
    change (M : ℤ) * T r < _ at hr
    calc
      _ = (M : ℤ) * T r * b := by ring
      _ < ((M : ℤ)+1) * D r * b := mul_lt_mul_of_pos_right hr (by omega)
      _ = ((M : ℤ)*b+b) * D r := by ring
      _ ≤ ((M : ℤ)*(b+1)) * D r := mul_le_mul_of_nonneg_right (by linarith) (pos r).le
      _ ≤ ((M : ℤ)*a) * D r := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ab mp.le) (pos r).le
      _ = _ := by ring
  have cross : ∃ i : ℕ, l ≤ i ∧ i < r ∧ (a : ℤ)*D i ≤ T i*b ∧ T (i+1)*b < a*D (i+1) := by
    clear hr step
    induction r, hlr using Nat.le_induction with
    | base => exact False.elim (finish.not_ge start)
    | succ j hj ih =>
      by_cases h : T j*b < (a : ℤ)*D j
      · obtain ⟨i,hi,hj',u,v⟩ := ih h
        exact ⟨i,hi,by omega,u,v⟩
      · exact ⟨j,hj,by omega,le_of_not_gt h,finish⟩
  obtain ⟨i,hi,hj,u,v⟩ := cross
  have inc : T i ≤ T (i+1) :=
    mono (Nat.add_le_add (Nat.le_succ i) (Nat.floor_mono (hf (Nat.le_succ i))))
  have lower := u.trans (mul_le_mul_of_nonneg_right inc (by omega))
  have growth := step i hi hj
  change (M : ℤ)*D (i+1) ≤ ((M : ℤ)+1)*D i at growth
  have strict : D i < D (i+1) := lt_of_mul_lt_mul_left (lower.trans_lt v) (by omega)
  refine ⟨i+1, ?_⟩
  change ((k : ℤ)+1) * |T (i+1)*b - a*D (i+1)| < (b : ℤ)*D (i+1)
  rw [abs_of_neg (sub_neg.mpr v)]
  calc
    _ ≤ ((k : ℤ)+1) * (a*D (i+1) - a*D i) :=
      mul_le_mul_of_nonneg_left (by linarith) (by omega)
    _ = (M : ℤ)*D (i+1) - M*D i := by unfold M; push_cast; ring
    _ ≤ D i := by linarith
    _ < D (i+1) := strict
    _ ≤ _ := le_mul_of_one_le_left (pos _).le bh

end OMA.R_Erdos420_erdos_420_parts_iii_R2_H2_R1
