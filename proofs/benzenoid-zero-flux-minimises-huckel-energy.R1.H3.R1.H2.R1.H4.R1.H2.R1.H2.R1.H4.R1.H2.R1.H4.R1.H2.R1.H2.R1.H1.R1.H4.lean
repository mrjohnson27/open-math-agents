import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! High-degree cleared determinant coefficients: a nonidentity permutation moving three or more indices contributes below degree 10; only swaps remain. -/
open scoped BigOperators Matrix
open Polynomial Equiv Equiv.Perm
namespace HuckelStarHighCoeff196
noncomputable section
abbrev P := Polynomial ℂ
def N (d : Fin 6→ℂ) (f : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) P :=
  fun i j=>(X+3)*(if i=j then 1+X+C (d i) else C (f i j))-1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma prod_degree_le {ι:Type*} (s:Finset ι) (p:ι→P) (w:ι→ℕ)
    (h:∀ i∈s,(p i).natDegree≤w i):
    (∏ i∈s,p i).natDegree≤∑ i∈s,w i :=
  (natDegree_prod_le s p).trans (Finset.sum_le_sum h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma coeff_prod_degree {ι:Type*} (s:Finset ι) (p:ι→P) (w:ι→ℕ)
    (h:∀ i∈s,(p i).natDegree≤w i):
    (∏ i∈s,p i).coeff (∑ i∈s,w i)=∏ i∈s,(p i).coeff (w i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih=>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,Finset.prod_insert ha]
    rw [coeff_mul_add_eq_of_natDegree_le (h a (Finset.mem_insert_self _ _))
      (prod_degree_le s p w (fun i hi=>h i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi=>h i (Finset.mem_insert_of_mem hi))]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma diag_expand (x:ℂ): (X+3:P)*(1+X+C x)-1=X^2+C (4+x)*X+C (2+3*x):=by
  simp only [map_add,map_mul,map_ofNat];ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma off_expand (x:ℂ): (X+3:P)*C x-1=C x*X+C (3*x-1):=by
  simp only [map_sub,map_mul,map_ofNat,map_one];ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma diag_degree (x:ℂ): ((X+3:P)*(1+X+C x)-1).natDegree≤2:=by
  rw [diag_expand]
  have h1:(C (4+x)*X:P).natDegree≤1:=natDegree_mul_le.trans (by simp)
  have h2:(X^2+C (4+x)*X:P).natDegree≤2:=by
    exact (natDegree_add_le_of_le (p:=X^2) (q:=C (4+x)*X) (m:=2) (n:=1) (by simp) h1)
  exact (natDegree_add_le_of_le (m:=2) (n:=0) h2 (by rw [natDegree_C]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma off_degree (x:ℂ): ((X+3:P)*C x-1).natDegree≤1:=by
  rw [off_expand]
  have h1:(C x*X:P).natDegree≤1:=natDegree_mul_le.trans (by simp)
  exact (natDegree_add_le_of_le (m:=1) (n:=0) h1 (by rw [natDegree_C]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma diag_coeff (x:ℂ): ((X+3:P)*(1+X+C x)-1).coeff 2=1:=by
  rw [diag_expand]
  simp [coeff_add,coeff_C_mul,coeff_X_pow]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma off_coeff (x:ℂ): ((X+3:P)*C x-1).coeff 1=x:=by
  rw [off_expand]
  simp [coeff_add,coeff_C_mul,Polynomial.coeff_one]

def w (σ:Perm (Fin 6)) (i:Fin 6):ℕ:=if σ i=i then 2 else 1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma w_sum (σ:Perm (Fin 6)): (∑ i,w σ i) + σ.support.card =12:=by
  let t : Fin 6→ℕ := fun i=>if i∈σ.support then 1 else 0
  have he (i:Fin 6):w σ i+t i=2:=by
    by_cases h:σ i=i <;> simp [w,t,mem_support,h]
  have hs : (∑ i,(w σ i+t i))=∑ _i:Fin 6,(2:ℕ):=Finset.sum_congr rfl (fun i _=>he i)
  rw [Finset.sum_add_distrib] at hs
  have ht : (∑ i,t i)=σ.support.card:=by simp [t,Finset.sum_ite,Equiv.Perm.support]
  rw [ht] at hs
  simpa using hs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma entry_degree (d:Fin 6→ℂ) (f:Matrix (Fin 6) (Fin 6) ℂ) (σ:Perm (Fin 6)) (i:Fin 6):
    (N d f (σ i) i).natDegree≤w σ i:=by
  by_cases h:σ i=i
  · simpa [N,w,h] using diag_degree (d i)
  · simpa [N,w,h] using off_degree (f (σ i) i)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma entry_leading (d:Fin 6→ℂ) (f:Matrix (Fin 6) (Fin 6) ℂ) (σ:Perm (Fin 6)) (i:Fin 6):
    (N d f (σ i) i).coeff (w σ i)=if σ i=i then 1 else f (σ i) i:=by
  by_cases h:σ i=i
  · simpa [N,w,h] using diag_coeff (d i)
  · simpa [N,w,h] using off_coeff (f (σ i) i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma leading_swap (d:Fin 6→ℂ) (f:Matrix (Fin 6) (Fin 6) ℂ) (a b:Fin 6) (hab:a≠b):
    (∏ i,N d f ((swap a b) i) i).coeff 10=f b a*f a b:=by
  have hw:=w_sum (swap a b)
  rw [card_support_swap hab] at hw
  have hw10 : (∑ i,w (swap a b) i)=10:=by omega
  rw [←hw10,coeff_prod_degree Finset.univ (fun i=>N d f ((swap a b) i) i)
      (w (swap a b)) (fun i _=>entry_degree d f _ i)]
  simp_rw [entry_leading]
  have hf : ∀ i:Fin 6, (if (swap a b) i=i then 1 else f ((swap a b) i) i)=
      if i=a then f b a else if i=b then f a b else 1:=by
    intro i
    by_cases ha:i=a
    · subst i; simp [hab,hab.symm]
    by_cases hb:i=b
    · subst i; simp [hab,hab.symm]
    · rw [swap_apply_of_ne_of_ne ha hb]; simp [ha,hb]
  simp_rw [hf]
  rw [←Finset.prod_subset (Finset.subset_univ ({a,b}:Finset (Fin 6))) (by
    intro i hi hnot
    have hia:i≠a:=by intro h;subst i;exact hnot (by simp)
    have hib:i≠b:=by intro h;subst i;exact hnot (by simp)
    simp [hia,hib])]
  simp [Finset.prod_insert,hab,hab.symm]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem high_coeff_compare (d:Fin 6→ℂ) (f g:Matrix (Fin 6) (Fin 6) ℂ)
    (hfg:∀ a b:Fin 6,a≠b→(g b a*g a b).re≤(f b a*f a b).re)
    (k:ℕ) (hk:10≤k):
    ((N d f).det.coeff k).re≤((N d g).det.coeff k).re:=by
  classical
  rw [Matrix.det_apply' (N d f),Matrix.det_apply' (N d g)]
  simp only [Polynomial.finsetSum_coeff,Complex.re_sum]
  apply Finset.sum_le_sum
  intro σ _
  by_cases hs:σ=1
  · subst σ
    have hdiag (i:Fin 6):N d f i i=N d g i i:=by simp [N]
    simp only [Equiv.Perm.one_apply]
    rw [Finset.prod_congr rfl (fun i _=>hdiag i)]
  have hw:=w_sum σ
  have htwo:=two_le_card_support_of_ne_one hs
  have hdeg (u:Matrix (Fin 6) (Fin 6) ℂ):
      (∏ i,N d u (σ i) i).natDegree≤∑ i,w σ i:=
    prod_degree_le Finset.univ _ _ (fun i _=>entry_degree d u σ i)
  by_cases hsmall:(∑ i,w σ i)<k
  · have hf:=coeff_eq_zero_of_natDegree_lt ((hdeg f).trans_lt hsmall)
    have hg:=coeff_eq_zero_of_natDegree_lt ((hdeg g).trans_lt hsmall)
    have hs' : ((sign σ:ℤ):P)=C ((sign σ:ℤ):ℂ):=by simp
    simp only [hs',coeff_C_mul,hf,hg,mul_zero,le_refl]
  · have hk10:k=10:=by omega
    have hc:σ.support.card=2:=by omega
    obtain ⟨a,b,hab,rfl⟩:=card_support_eq_two.mp hc
    subst k
    rw [sign_swap hab]
    simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_mul,one_mul,coeff_neg,Complex.neg_re]
    rw [leading_swap d f a b hab,leading_swap d g a b hab]
    exact neg_le_neg (hfg a b hab)
end
end HuckelStarHighCoeff196

open scoped BigOperators Matrix
open Polynomial
namespace HuckelStarHighPhase196
noncomputable section
def evenE (x t:ℝ):ℂ:=1-(x:ℂ)*Complex.exp ((t:ℂ)*Complex.I)
def oddE (x t:ℝ):ℂ:=(x:ℂ)*Complex.exp ((t:ℂ)*Complex.I)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma even_pair (x t:ℝ) (hx:0≤x):
    (evenE x 0*evenE x 0).re≤(evenE x t*evenE x (-t)).re:=by
  have h (s:ℝ): (evenE x s*evenE x (-s)).re=1-2*x*Real.cos s+x^2:=by
    unfold evenE
    simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,
      Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,zero_add,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg]
    calc
      _ = 1-2*x*Real.cos s+x^2*(Real.sin s^2+Real.cos s^2):=by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq];ring
  have h0:=h 0
  simp only [neg_zero,Real.cos_zero,mul_one] at h0
  rw [h0,h t]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr (Real.cos_le_one t))]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma odd_pair (x t:ℝ):
    (oddE x 0*oddE x 0).re=(oddE x t*oddE x (-t)).re:=by
  have h (s:ℝ): (oddE x s*oddE x (-s)).re=x^2:=by
    unfold oddE
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,zero_add,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      Real.cos_neg,Real.sin_neg]
    calc
      _ = x^2*(Real.sin s^2+Real.cos s^2):=by ring
      _ = x^2:=by rw [Real.sin_sq_add_cos_sq];ring
  simpa using (h 0).trans (h t).symm

def B (v:Fin 16→ℝ):Fin 6→ℝ:=![v 7,v 10,v 8,v 11,v 9,v 12]
def E (v:Fin 16→ℝ) (φ:Fin 6→ℝ) (i:Fin 6):ℂ:=
    if i.val%2=0 then evenE (B v i) (φ i) else oddE (B v i) (φ i)
def F (v:Fin 16→ℝ) (φ:Fin 6→ℝ):Matrix (Fin 6) (Fin 6) ℂ:=
    fun i j=>if j=i+1 then E v φ i else if i=j+1 then E v (-φ) j else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma E_compare (v:Fin 16→ℝ) (θ:Fin 6→ℝ) (hv:∀ i,0≤v i) (i:Fin 6):
    (E v 0 i*E v (-0) i).re≤(E v θ i*E v (-θ) i).re:=by
  have hB:0≤B v i:=by fin_cases i <;> simp [B,hv]
  by_cases h:i.val%2=0
  · simp only [E,h,if_pos,Pi.zero_apply,Pi.neg_apply,neg_zero]
    exact even_pair (B v i) (θ i) hB
  · simp only [E,h,if_false,Pi.zero_apply,Pi.neg_apply,neg_zero]
    exact (odd_pair (B v i) (θ i)).le

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma F_compare (v:Fin 16→ℝ) (θ:Fin 6→ℝ) (hv:∀ i,0≤v i) (a b:Fin 6):
    (F v 0 b a*F v 0 a b).re≤(F v θ b a*F v θ a b).re:=by
  have hn (i j:Fin 6):j=i+1→i≠j+1:=by fin_cases i <;> fin_cases j <;> decide
  by_cases h:b=a+1
  · have h' := hn a b h
    simp only [F,if_pos h,if_neg h']
    rw [mul_comm (E v (-0) a),mul_comm (E v (-θ) a)]
    exact E_compare v θ hv a
  by_cases h':a=b+1
  · simp only [F,if_pos h',if_neg h]
    exact E_compare v θ hv b
  · simp [F,h,h']
end
end HuckelStarHighPhase196

open scoped BigOperators Matrix
open HuckelStarHighCoeff196 HuckelStarHighPhase196
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro v θ hv _ _ _ _ _ _ _ _ _
  dsimp only
  intro k hk
  let d : Fin 6→ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b : Fin 6→ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  let e (φ:Fin 6→ℝ) (i:Fin 6):Polynomial ℂ := Polynomial.C
    (if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I) else b i*Complex.exp ((φ i:ℂ)*Complex.I))
  let M (φ:Fin 6→ℝ):Matrix (Fin 6) (Fin 6) (Polynomial ℂ):=fun i j=>
    (Polynomial.X+3)*(if i=j then 1+Polynomial.X+Polynomial.C (d i) else if j=i+1 then e φ i else if i=j+1 then e (-φ) j else 0)-1
  change ((M θ).det.coeff k).re≤((M 0).det.coeff k).re
  have hb (i:Fin 6):b i=(B v i:ℂ):=by fin_cases i <;> rfl
  have he (φ:Fin 6→ℝ) (i:Fin 6):e φ i=Polynomial.C (E v φ i):=by
    by_cases h:i.val%2=0 <;> simp [e,E,h,hb,evenE,oddE]
  have hM (φ:Fin 6→ℝ):M φ=N d (F v φ):=by
    apply Matrix.ext
    intro i j
    by_cases h:i=j
    · simp only [M,N,if_pos h]
    by_cases h':j=i+1
    · simp only [M,N,F,if_neg h,if_pos h',he]
    by_cases h'':i=j+1
    · simp only [M,N,F,if_neg h,if_neg h',if_pos h'',he]
    · simp only [M,N,F,if_neg h,if_neg h',if_neg h'',map_zero]
  rw [hM θ,hM 0]
  exact high_coeff_compare d (F v θ) (F v 0) (fun a b _=>F_compare v θ hv a b) k hk
