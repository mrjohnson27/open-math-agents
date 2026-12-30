import OMAStatements.S_mo_121922
import Mathlib

namespace OMA.W207

open OMA.S_mo_121922

theorem mix_nonneg {n : ℕ} (F : Joint n → ℝ) (hF : Continuous F)
    (hlin : ∀ x y : Joint n, ∀ a b : ℝ, a + b = 1 → F (a • x + b • y) = a * F x + b * F y)
    (hprod : ∀ p ∈ stdSimplex ℝ (Fin n), 0 ≤ F (productLaw p)) :
    ∀ P ∈ mixtures n, 0 ≤ F P := by
  intro P hP
  have hcl : IsClosed {Q : Joint n | 0 ≤ F Q} := isClosed_le continuous_const hF
  have hcv : Convex ℝ {Q : Joint n | 0 ≤ F Q} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [hlin x y a b hab]
    positivity
  have hsub : productLaw '' stdSimplex ℝ (Fin n) ⊆ {Q : Joint n | 0 ≤ F Q} := by
    rintro _ ⟨p, hp, rfl⟩
    exact hprod p hp
  exact closure_minimal (convexHull_min hsub hcv) hcl hP

theorem expectation_lin {n : ℕ} (h : Fin n → ℝ) (x y : Joint n) (a b : ℝ) :
    expectation (a • x + b • y) h = a * expectation x h + b * expectation y h := by
  simp only [expectation, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem expectation_cont {n : ℕ} (h : Fin n → ℝ) : Continuous fun P : Joint n => expectation P h := by
  unfold expectation
  fun_prop

theorem expectation_prod {n : ℕ} (h : Fin n → ℝ) (p : Fin n → ℝ) :
    expectation (productLaw p) h = (∑ i, h i * p i) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  simp only [expectation, productLaw]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem cycleGap_lin (x y : Joint 5) (a b : ℝ) (hab : a + b = 1) :
    cycleGap (a • x + b • y) = a * cycleGap x + b * cycleGap y := by
  simp only [cycleGap, Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb : b = 1 - a := by linarith
  subst hb
  ring

theorem cycleGap_cont : Continuous cycleGap := by
  unfold cycleGap
  fun_prop

theorem cyc_ineq (p0 p1 p2 p3 p4 : ℝ) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (h2 : 0 ≤ p2) (h3 : 0 ≤ p3)
    (h4 : 0 ≤ p4) :
    4 * (p0 * p1 + p1 * p2 + p2 * p3 + p3 * p4 + p4 * p0) ≤ (p0 + p1 + p2 + p3 + p4) ^ 2 := by
  rcases le_total p4 p0 with a | a
  · nlinarith only [sq_nonneg (p0 + p2 - p1 - p3 - p4),
      mul_nonneg h3 (sub_nonneg.2 a),mul_nonneg h2 h4]
  · nlinarith only [sq_nonneg (p4 + p2 - p3 - p1 - p0),
      mul_nonneg h1 (sub_nonneg.2 a),mul_nonneg h2 h0]

theorem part2 : ∀ P ∈ mixtures 5, 0 ≤ cycleGap P := by
  apply mix_nonneg cycleGap cycleGap_cont cycleGap_lin
  intro p hp
  have hs := hp.2
  have hn := hp.1
  simp only [Fin.sum_univ_five] at hs
  simp only [cycleGap, productLaw, Fin.sum_univ_five]
  have := cyc_ineq (p 0) (p 1) (p 2) (p 3) (p 4) (hn 0) (hn 1) (hn 2) (hn 3) (hn 4)
  nlinarith

noncomputable def Pex : Joint 5 := fun ij =>
  (![![23, 13, 0, 0, 13], ![13, 23, 13, 0, 0], ![0, 13, 23, 13, 0], ![0, 0, 13, 23, 13],
    ![13, 0, 0, 13, 23]] : Fin 5 → Fin 5 → ℝ) ij.1 ij.2 / 245

end OMA.W207

open OMA.S_mo_121922 OMA.W207 in
theorem OMA.solution : type_of% @OMA.S_mo_121922.main := by
  refine ⟨?_, part2, Pex, ?_, ?_, ?_, ?_⟩
  · intro n P hP h
    exact mix_nonneg (fun Q => expectation Q h) (expectation_cont h)
      (fun x y a b _ => expectation_lin h x y a b)
      (fun p _ => by rw [expectation_prod]; positivity) P hP
  · refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [Pex] <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [Pex]
    · simp [Pex, Fin.sum_univ_five]
      norm_num
  · intro h
    simp only [expectation, Pex, Fin.sum_univ_five]
    simp
    nlinarith [sq_nonneg (3 * h 0 + 3 * h 1 + 2 * h 2 - h 3),
      sq_nonneg (3 * h 1 + 3 * h 2 + 2 * h 3 - h 4),
      sq_nonneg (3 * h 2 + 3 * h 3 + 2 * h 4 - h 0),
      sq_nonneg (3 * h 3 + 3 * h 4 + 2 * h 0 - h 1),
      sq_nonneg (3 * h 4 + 3 * h 0 + 2 * h 1 - h 2)]
  · simp [cycleGap, Pex, Fin.sum_univ_five]
    norm_num
  · intro hm
    have := part2 Pex hm
    simp [cycleGap, Pex, Fin.sum_univ_five] at this
    norm_num at this
