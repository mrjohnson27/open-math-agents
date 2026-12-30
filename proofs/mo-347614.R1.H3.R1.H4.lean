import OMAReductions.R_mo_347614_R1_H3_R1
import Mathlib

/-!
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
If V=P(U)/Q(U), then X*P^2*Q=(P+Q)^3. Comparison of orders
at zero rules this out even without assuming P and Q relatively prime.
-/
namespace DegreeDrop
open Polynomial IntermediateField
variable {k K : Type} [Field k] [Field K]

lemma no_inverse {P Q : k[X]} (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : X*P^2*Q=(P+Q)^3) : False := by
  have hx : (X : k[X]) ≠ 0 := X_ne_zero
  have hn : P+Q ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 3 ≠ 0)] at h
    exact (mul_ne_zero (mul_ne_zero hx (pow_ne_zero 2 hp)) hq) h
  have eq := congrArg natTrailingDegree h
  rw [natTrailingDegree_mul (mul_ne_zero hx (pow_ne_zero 2 hp)) hq,
      natTrailingDegree_mul hx (pow_ne_zero 2 hp),natTrailingDegree_X,
      pow_two,natTrailingDegree_mul hp hp,
      pow_succ (P+Q) 2,natTrailingDegree_mul (pow_ne_zero 2 hn) hn,
      pow_two,natTrailingDegree_mul hn hn] at eq
  rcases lt_trichotomy P.natTrailingDegree Q.natTrailingDegree with hlt | heq | hgt
  · have h1 : (P+Q).natTrailingDegree ≤ P.natTrailingDegree := by
      apply natTrailingDegree_le_of_ne_zero
      rw [coeff_add,coeff_eq_zero_of_lt_natTrailingDegree hlt,add_zero]
      exact coeff_natTrailingDegree_ne_zero.mpr hp
    omega
  · omega
  · have h2 : (P+Q).natTrailingDegree ≤ Q.natTrailingDegree := by
      apply natTrailingDegree_le_of_ne_zero
      rw [coeff_add,coeff_eq_zero_of_lt_natTrailingDegree hgt,zero_add]
      exact coeff_natTrailingDegree_ne_zero.mpr hq
    omega

lemma proper [Algebra k K] {U V : K} (hu : Transcendental k U)
    (hv : V ≠ 0) (h : U*V^2=(V+1)^3) : V ∉ k⟮U⟯ := by
  intro hmem
  obtain ⟨P,Q,e⟩ := (mem_adjoin_simple_iff k V).mp hmem
  have hqv : aeval U Q ≠ 0 := by intro e'; apply hv; simp [e,e']
  have hp : P ≠ 0 := by intro e';apply hv; simp [e,e']
  have hq : Q ≠ 0 := by intro e'; simp [e'] at hqv
  apply no_inverse hp hq
  apply (transcendental_iff_injective.mp hu)
  rw [map_mul,map_mul,map_pow,aeval_X,map_pow,map_add]
  rw [e] at h
  field_simp at h
  exact h

end DegreeDrop

open IntermediateField

theorem OMA.solution : OMA.R_mo_347614_R1_H3_R1.H4 := by
  intro k K _ _ _ _ _ hK U V hu hv h
  let _ : FunctionField k K := hK
  have hfin := FunctionField.finiteDimensional_of_adjoin_transcendental hu
  have hle : k⟮U⟯ ≤ k⟮V⟯ := by
    apply adjoin_simple_le_iff.mpr
    have hV := mem_adjoin_simple_self k V
    rw [(eq_div_iff (pow_ne_zero 2 hv)).mpr h]
    exact div_mem (pow_mem (add_mem hV (one_mem _)) _) (pow_mem hV _)
  by_contra! ge
  have eq := IntermediateField.eq_of_le_of_finrank_le' hle ge
  exact DegreeDrop.proper hu hv h (eq.symm ▸ mem_adjoin_simple_self k V)
