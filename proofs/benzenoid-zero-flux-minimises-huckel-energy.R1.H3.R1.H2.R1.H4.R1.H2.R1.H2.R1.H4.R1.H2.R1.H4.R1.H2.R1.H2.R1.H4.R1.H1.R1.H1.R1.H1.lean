import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib
/- Exact universal original three-sector PSD monomial normalization. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
namespace Astra2.ForkANormalizedPolynomialV2
open scoped BigOperators
open MvPolynomial
/-- Exact ordinary three-sector PSD substitution on every monomial of the actual
normalized twelve-vertex scalar polynomial. No sign hypothesis is needed. -/
def take (e : Fin 18 →₀ ℕ) (i : Fin 18) : ℕ :=
  if i=1∨i=2 then min (e 1) (e 2) else if i=5∨i=6 then min (e 5) (e 6)
  else if i=12∨i=13 then min (e 12) (e 13) else 0
noncomputable def normWeight (v : Fin 18→ℝ) (e : Fin 18 →₀ ℕ) : ℝ :=
  (∏ i, v i^(e i-take e i))*(v 15+(v 3)^2)^(min (e 1) (e 2))*
    (v 16+(v 7)^2)^(min (e 5) (e 6))*(v 17+(v 14)^2)^(min (e 12) (e 13))
lemma take_le (e : Fin 18 →₀ ℕ) (i : Fin 18) : take e i≤e i := by
  fin_cases i <;> simp [take,min_le_left,min_le_right]
lemma normWeight_eq (v : Fin 18→ℝ) (e : Fin 18 →₀ ℕ)
    (h0 : v 1*v 2=v 15+(v 3)^2)
    (h2 : v 5*v 6=v 16+(v 7)^2)
    (h6 : v 12*v 13=v 17+(v 14)^2) :
    (∏ i, v i^(e i))=normWeight v e := by
  have P : (∏ i, v i^(e i))=(∏ i, v i^(e i-take e i))*(∏ i, v i^(take e i)) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [←pow_add,Nat.sub_add_cancel (take_le e i)]
  have Q : (∏ i, v i^(take e i))=
      (v 1*v 2)^(min (e 1) (e 2))*(v 5*v 6)^(min (e 5) (e 6))*(v 12*v 13)^(min (e 12) (e 13)) := by
    simp [Fin.prod_univ_succ,take,mul_pow,mul_assoc]
  rw [P,Q,h0,h2,h6,normWeight]
  ring
/-- A universal exact coefficient-level evaluation identity, supporting a
concrete scalar angular proof without naming a huge coefficient table. -/
theorem normalized_eval_eq (p : MvPolynomial (Fin 18) ℂ) (v : Fin 18→ℝ)
    (h0 : v 1*v 2=v 15+(v 3)^2)
    (h2 : v 5*v 6=v 16+(v 7)^2)
    (h6 : v 12*v 13=v 17+(v 14)^2) :
    (MvPolynomial.eval (fun i=>(v i:ℂ)) p).re =
      ∑ e∈p.support,(p.coeff e).re*normWeight v e := by
  classical
  rw [MvPolynomial.eval_eq',Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e he
  have H : (∏ i,(v i:ℂ)^e i)=((∏ i,v i^e i:ℝ):ℂ) := by
    push_cast
    rfl
  rw [H,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [normWeight_eq v e h0 h2 h6]
end Astra2.ForkANormalizedPolynomialV2

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := Astra2.ForkANormalizedPolynomialV2.normalized_eval_eq
