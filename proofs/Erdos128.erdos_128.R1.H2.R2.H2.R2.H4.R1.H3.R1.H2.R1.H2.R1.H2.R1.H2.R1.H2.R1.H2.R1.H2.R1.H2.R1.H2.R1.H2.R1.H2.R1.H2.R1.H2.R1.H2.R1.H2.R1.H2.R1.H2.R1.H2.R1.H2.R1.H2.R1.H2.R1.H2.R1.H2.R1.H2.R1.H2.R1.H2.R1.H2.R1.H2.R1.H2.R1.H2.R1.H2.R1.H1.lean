import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Each minimum in the pair bound is at most any selected term. -/

open scoped BigOperators Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k L A T U p cap lower pair i j s t f
  have slack (i j : Fin 3 × Fin 3) : L*(A i*A j-p j i) ≤ A j*T i := by
    calc
      L*(A i*A j-p j i) ≤ L*(A i*A j) :=
        Nat.mul_le_mul_left L (Nat.sub_le _ _)
      _ = A j*(L*A i) := by ac_rfl
      _ ≤ A j*T i := Nat.mul_le_mul_left _ (lower i)
  have win (i j : Fin 3 × Fin 3) (s : Bool) :
      (min (U i*p j i) (A j*T i-L*(A i*A j-p j i)) : ℕ) ≤
        if s then U i*p j i else A j*T i-L*(A i*A j-p j i) := by
    cases s
    · exact min_le_right _ _
    · exact min_le_left _ _
  have common (l : Fin 3 × Fin 3) :
      min (A l*(A i*A j-p j i)) (min (A j*p i l) (A i*p j l)) ≤
        if f l=0 then A l*(A i*A j-p j i) else if f l=1 then A j*p i l else A i*p j l := by
    split
    · exact min_le_left _ _
    split
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have pair' := pair i j
  dsimp only at pair' ⊢
  have enlarged := pair'.trans
    (add_le_add (add_le_add (add_le_add le_rfl (win i j s)) (win j i t))
      (Finset.sum_le_sum fun l _ => common l))
  -- Convert subtraction to integer subtraction using the capacity and degree bounds.
  have h := Int.ofNat_le.mpr enlarged
  push_cast [Nat.cast_sub (cap i j), Nat.cast_sub (cap j i),
    Nat.cast_sub (slack i j), Nat.cast_sub (slack j i)] at h
  simpa only [apply_ite Int.ofNat, Int.natCast_zero] using h
