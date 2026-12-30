import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Symmetry cancels the factor of two in the row edge totals. -/

open scoped BigOperators Finset
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hs
  dsimp only
  intro i j
  have fiber (r : Fin 3) (f : Fin 3 × Fin 3 → ℕ) :
      (∑ l ∈ univ.filter (fun l : Fin 3 × Fin 3 => l.1 = r), f l) =
        ∑ l : Fin 3, f (r, l) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have pull (x : Fin 3) : (∑ y : Fin 3, if x = r then f (x,y) else 0) =
        if x = r then ∑ y : Fin 3, f (x,y) else 0 := by
      split <;> simp_all
    simp only [pull, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp_rw [fiber]
  have hsum : (∑ l : Fin 3, ∑ m : Fin 3, (p (i,m) (j,l) + p (j,l) (i,m))) =
      2 * (∑ l : Fin 3, ∑ m : Fin 3, p (i,m) (j,l)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [hs (j,l) (i,m), two_mul]
  rw [hsum]
  omega
