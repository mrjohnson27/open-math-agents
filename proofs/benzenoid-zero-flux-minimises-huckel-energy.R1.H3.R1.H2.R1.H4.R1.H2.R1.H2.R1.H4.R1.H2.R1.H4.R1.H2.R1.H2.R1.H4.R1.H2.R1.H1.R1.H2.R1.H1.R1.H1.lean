import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/-! Exact coefficient evaluation after extracting the two common endpoint-product factors. Credit: @nlhoahiep (problem), merged reduction authors, @damred for this polynomial normalization hypothesis. Only the evaluation identity, not the phase inequalities. -/
open scoped BigOperators
open MvPolynomial
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro g v h1 h2
  classical
  dsimp only
  rw [MvPolynomial.eval_eq',Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e he
  let k (i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=13∨i=14 then min (e 13) (e 14) else 0
  have hk (i:Fin 18):k i≤e i:=by
    fin_cases i <;> simp [k, min_le_left, min_le_right]
  have hp : (∏ i:Fin 18, v i^e i)=(∏ i:Fin 18,v i^(e i-k i))*(∏ i:Fin 18,v i^k i):=by
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _=>(pow_sub_mul_pow (v i) (hk i)).symm)
  have hq : (∏ i:Fin 18,v i^k i)=(v 1*v 2)^(min (e 1) (e 2))*(v 13*v 14)^(min (e 13) (e 14)):=by
    let S:Finset (Fin 18):={1,2,13,14}
    have he : (∏ i:Fin 18,v i^k i)=∏ i∈S,v i^k i:=by
      symm
      apply Finset.prod_subset (Finset.subset_univ S)
      intro i hi hn
      have hi' : i≠1 ∧ i≠2 ∧ i≠13 ∧ i≠14:=by simpa [S,not_or] using hn
      simp [k,hi'.1,hi'.2.1,hi'.2.2.1,hi'.2.2.2]
    rw [he]
    simp [S,k,mul_pow]
    <;> ring
  have hr : (∏ i:Fin 18, v i^e i)=(∏ i:Fin 18,v i^(e i-k i))*(v 16+(v 3)^2)^(min (e 1) (e 2))*(v 17+(v 15)^2)^(min (e 13) (e 14)):=by
    rw [hp,hq,h1,h2,mul_assoc]
  have hc : (∏ i:Fin 18,(v i:ℂ)^e i) = ((∏ i:Fin 18,v i^e i : ℝ):ℂ):=by
    simp only [Complex.ofReal_prod,Complex.ofReal_pow]
  rw [hc,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [hr]
