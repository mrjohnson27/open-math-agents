import OMAStatements.S_fermionic_k_body_purity_slater_maximal
import Mathlib

/-! Full physical contraction proof, using Wren Aquila, hexagon:2612.05730v1 §8–9. The polynomial certificates for smaller cuts 2–9 are independently kernel-checked from the article’s ancillary data. Independent newly reconstructed exact finite certificates cover all totals up to 28. The two remaining hypotheses are arithmetic only. No claim that the remaining inequalities are proved. Credit: @mrjohnson27. -/


/-! Development module FermionComplement. -/
section

open BigOperators Matrix
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionComplement

private noncomputable def rowPur {I J : Type*} [Fintype I] [Fintype J] (M : I → J → ℂ) : ℝ :=
  ∑ i, ∑ j, ‖∑ l, M i l * star (M j l)‖ ^ 2
private noncomputable def colPur {I J : Type*} [Fintype I] [Fintype J] (M : I → J → ℂ) : ℝ :=
  ∑ l, ∑ m, ‖∑ i, M i l * star (M i m)‖ ^ 2

lemma normSq_complex (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=z*star z := by
  push_cast
  exact (Complex.mul_conj' z).symm

/- The two Gram matrices of a rectangular amplitude array have the same purity. -/
theorem gram_purity_symm {I J : Type*} [Fintype I] [Fintype J] (M : I → J → ℂ) :
    rowPur M=colPur M := by
  apply Complex.ofReal_injective
  unfold rowPur colPur
  simp only [Complex.ofReal_sum,normSq_complex,star_sum,star_mul,star_star]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  calc
    _ = ∑ i : I, ∑ l : J, ∑ j : I, ∑ m : J,
      (M i l * star (M j l))*(M j m * star (M i m)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ l : J, ∑ i : I, ∑ j : I, ∑ m : J,
      (M i l * star (M j l))*(M j m * star (M i m)) := by rw [Finset.sum_comm]
    _ = ∑ l : J, ∑ i : I, ∑ m : J, ∑ j : I,
      (M i l * star (M j l))*(M j m * star (M i m)) := by
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
    _ = ∑ l : J, ∑ m : J, ∑ i : I, ∑ j : I,
      (M i l * star (M j l))*(M j m * star (M i m)) := by
      apply Finset.sum_congr rfl; intro l _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring

private def cutFlip (k R : ℕ) : Fin (k+R) ≃ Fin (R+k) :=
  (finSumFinEquiv (m:=k) (n:=R)).symm.trans
    ((Equiv.sumComm (Fin k) (Fin R)).trans (finSumFinEquiv (m:=R) (n:=k)))

lemma flip_left (k R : ℕ) (i : Fin k) :
    cutFlip k R (Fin.castAdd R i)=Fin.natAdd R i := by
  simp [cutFlip]
lemma flip_right (k R : ℕ) (i : Fin R) :
    cutFlip k R (Fin.natAdd k i)=Fin.castAdd k i := by
  simp [cutFlip]

private def cutSwap {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ) :
    (Fin (R+k) → Fin d) → ℂ := fun f=>Ψ (f ∘ cutFlip k R)

lemma cutSwap_append {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (I : Fin k → Fin d) (J : Fin R → Fin d) :
    cutSwap Ψ (Fin.append J I)=Ψ (Fin.append I J) := by
  unfold cutSwap
  congr 1
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp [Function.comp_apply,flip_left,Fin.append_left,Fin.append_right]
  · simp [Function.comp_apply,flip_right,Fin.append_left,Fin.append_right]

lemma cutSwap_antisym {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (h : Antisymmetric Ψ) : Antisymmetric (cutSwap Ψ) := by
  intro σ f
  unfold cutSwap
  let e := cutFlip k R
  let τ := (e.trans σ).trans e.symm
  have he : (f ∘ σ) ∘ e = (f ∘ e) ∘ τ := by
    funext i
    simp [τ,Function.comp_apply]
  rw [he,h τ (f ∘ e)]
  have hs : Equiv.Perm.sign τ=Equiv.Perm.sign σ := by
    exact Equiv.Perm.sign_trans_trans_symm σ e
  rw [hs]

private def functionPullback {k R d : ℕ} : (Fin (R+k) → Fin d) ≃ (Fin (k+R) → Fin d) where
  toFun f := f ∘ cutFlip k R
  invFun f := f ∘ (cutFlip k R).symm
  left_inv f := by funext i; simp [Function.comp_apply]
  right_inv f := by funext i; simp [Function.comp_apply]

lemma cutSwap_norm {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ) :
    ∑ f, ‖cutSwap Ψ f‖^2=∑ f, ‖Ψ f‖^2 :=
  Equiv.sum_comp functionPullback (fun f=>‖Ψ f‖^2)

theorem purity_complement {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ) :
    purity Ψ=purity (cutSwap Ψ) := by
  let M := fun (I : Fin k → Fin d) (J : Fin R → Fin d)=>Ψ (Fin.append I J)
  change rowPur M=_
  rw [gram_purity_symm]
  unfold colPur purity rdm
  simp [M,cutSwap_append]

end FermionComplement
end


/-! Development module FermionPauliCore. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionPauli

lemma normSq_complex_core (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=z*star z := by
  push_cast
  exact (Complex.mul_conj' z).symm


private abbrev Twin (N d : ℕ) := (Fin N  →  Fin d) × (Fin N  →  Fin d)

private def cross {N d : ℕ} (i j : Fin N) (p : Twin N d) : Twin N d :=
  (fun a => if a=i then p.2 j else p.1 a,
   fun a => if a=j then p.1 i else p.2 a)

lemma cross_twice {N d : ℕ} (i j : Fin N) (p : Twin N d) :
    cross i j (cross i j p)=p := by
  apply Prod.ext
  · funext a; by_cases h:a=i <;> simp [cross,h]
  · funext a; by_cases h:a=j <;> simp [cross,h]

private def crossEquiv {N d : ℕ} (i j : Fin N) : Twin N d ≃ Twin N d where
  toFun := cross i j
  invFun := cross i j
  left_inv := cross_twice i j
  right_inv := cross_twice i j

private def leftSwap {N d : ℕ} (i l : Fin N) (p : Twin N d) : Twin N d :=
  (p.1 ∘ Equiv.swap i l,p.2)

lemma leftSwap_twice {N d : ℕ} (i l : Fin N) (p : Twin N d) :
    leftSwap i l (leftSwap i l p)=p := by
  apply Prod.ext
  · funext a; simp [leftSwap,Function.comp_apply]
  · rfl

private def leftSwapEquiv {N d : ℕ} (i l : Fin N) : Twin N d ≃ Twin N d where
  toFun := leftSwap i l
  invFun := leftSwap i l
  left_inv := leftSwap_twice i l
  right_inv := leftSwap_twice i l

/- A product of two different cross-copy swaps equals the second cross-swap
    followed by the exchange of two slots in the first copy. -/
lemma double_cross {N d : ℕ} {i l : Fin N} (h : i ≠ l)
    (j : Fin N) (p : Twin N d) :
    cross l j (cross i j p)=leftSwap i l (cross l j p) := by
  apply Prod.ext
  · funext a
    by_cases ha:a=i
    · subst a; simp [cross,leftSwap,Function.comp_apply,h]
    by_cases hb:a=l
    · subst a; simp [cross,leftSwap,Function.comp_apply,h,h.symm]
    · simp [cross,leftSwap,Function.comp_apply,ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]
  · funext a; by_cases ha:a=j <;> simp [cross,leftSwap,ha,h,h.symm]

lemma cross_leftSwap {N d : ℕ} {i l : Fin N} (h : i ≠ l)
    (j : Fin N) (p : Twin N d) :
    cross i j (leftSwap i l p)=leftSwap i l (cross l j p) := by
  apply Prod.ext
  · funext a
    by_cases ha:a=i
    · subst a; simp [cross,leftSwap,Function.comp_apply,h]
    by_cases hb:a=l
    · subst a; simp [cross,leftSwap,Function.comp_apply,h,h.symm]
    · simp [cross,leftSwap,Function.comp_apply,ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]
  · funext a; by_cases ha:a=j <;> simp [cross,leftSwap,ha,h,h.symm,Function.comp_apply]

private def twoCopy {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (p : Twin N d) : ℂ :=
  Ψ p.1 * Ψ p.2

lemma twoCopy_leftSwap {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    {i l : Fin N} (h : i ≠ l) (p : Twin N d) :
    twoCopy Ψ (leftSwap i l p)= -twoCopy Ψ p := by
  unfold twoCopy leftSwap
  rw [ha (Equiv.swap i l) p.1,Equiv.Perm.sign_swap h]
  norm_num

private noncomputable def rInner {A : Type*} [Fintype A] (f g : A → ℂ) : ℝ :=
  ∑ a, (star (f a)*g a).re

lemma rInner_symm {A : Type*} [Fintype A] (f g : A → ℂ) :
    rInner f g=rInner g f := by
  unfold rInner
  apply Finset.sum_congr rfl
  intro a _
  simp [Complex.mul_re]; ring

lemma rInner_self {A : Type*} [Fintype A] (f : A → ℂ) :
    rInner f f=∑ a, ‖f a‖^2 := by
  unfold rInner
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm,← normSq_complex_core,Complex.ofReal_re]

lemma rInner_nonneg {A : Type*} [Fintype A] (f : A → ℂ) : 0 ≤ rInner f f := by
  rw [rInner_self]; positivity

lemma rInner_reindex {A : Type*} [Fintype A] (e : A≃A) (f g : A → ℂ) :
    rInner (f ∘ e) (g ∘ e)=rInner f g :=
  Equiv.sum_comp e (fun a=>(star (f a)*g a).re)

lemma rInner_neg_right {A : Type*} [Fintype A] (f g : A → ℂ) :
    rInner f (-g)= -rInner f g := by
  simp only [rInner,Pi.neg_apply,mul_neg,Complex.neg_re,Finset.sum_neg_distrib]

lemma rInner_sub_right {A : Type*} [Fintype A] (f g h : A → ℂ) :
    rInner f (g-h)=rInner f g-rInner f h := by
  simp [rInner,mul_sub,Complex.sub_re,Finset.sum_sub_distrib]

lemma rInner_sub_left {A : Type*} [Fintype A] (f g h : A → ℂ) :
    rInner (f-g) h=rInner f h-rInner g h := by
  rw [rInner_symm,rInner_sub_right,rInner_symm h f,rInner_symm h g]

lemma rInner_sum_right {A B : Type*} [Fintype A] [Fintype B] (f : A → ℂ) (g : B → A → ℂ) :
    rInner f (∑ b,g b)=∑ b,rInner f (g b) := by
  simp only [rInner,Finset.sum_apply,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]

lemma rInner_sum_left {A B : Type*} [Fintype A] [Fintype B] (f : A → ℂ) (g : B → A → ℂ) :
    rInner (∑ b,g b) f=∑ b,rInner (g b) f := by
  rw [rInner_symm,rInner_sum_right]
  apply Finset.sum_congr rfl
  intro b _
  exact rInner_symm _ _

lemma twoCopy_norm {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ)
    (hn : ∑ f, ‖Ψ f‖^2=1) : rInner (twoCopy Ψ) (twoCopy Ψ)=1 := by
  rw [rInner_self,Fintype.sum_prod_type]
  simp only [twoCopy,norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul,hn,one_mul,mul_one]

lemma inner_cross_diagonal {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ)
    (hn : ∑ f, ‖Ψ f‖^2=1) (i j : Fin N) :
    rInner (twoCopy Ψ ∘ cross i j) (twoCopy Ψ ∘ cross i j)=1 := by
  rw [show cross i j = ⇑(crossEquiv (d:=d) i j) by rfl,rInner_reindex,twoCopy_norm Ψ hn]

lemma inner_cross_off {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    {i l : Fin N} (h : i ≠ l) (j : Fin N) :
    rInner (twoCopy Ψ ∘ cross i j) (twoCopy Ψ ∘ cross l j) =
      -rInner (twoCopy Ψ) (twoCopy Ψ ∘ cross l j) := by
  rw [← rInner_reindex (crossEquiv i j)]
  have he : (twoCopy Ψ ∘ cross i j) ∘ crossEquiv i j=twoCopy Ψ := by
    funext p; simp only [Function.comp_apply]; rw [show crossEquiv i j p=cross i j p by rfl,cross_twice]
  have hh : (twoCopy Ψ ∘ cross l j) ∘ crossEquiv i j= -(twoCopy Ψ ∘ cross l j) := by
    funext p
    simp only [Function.comp_apply,Pi.neg_apply]
    rw [show crossEquiv i j p=cross i j p by rfl,double_cross h, twoCopy_leftSwap Ψ ha h]
  rw [he,hh,rInner_neg_right]

lemma cross_equal_expectation {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (i l j : Fin N) :
    rInner (twoCopy Ψ) (twoCopy Ψ ∘ cross i j)=
      rInner (twoCopy Ψ) (twoCopy Ψ ∘ cross l j) := by
  by_cases h:i=l
  · subst i; rfl
  · rw [← rInner_reindex (leftSwapEquiv i l)]
    have h1 : twoCopy Ψ ∘ leftSwapEquiv i l= -twoCopy Ψ := by
      funext p; exact twoCopy_leftSwap Ψ ha h p
    have h2 : (twoCopy Ψ ∘ cross i j) ∘ leftSwapEquiv i l= -(twoCopy Ψ ∘ cross l j) := by
      funext p
      simp only [Function.comp_apply,Pi.neg_apply]
      rw [show leftSwapEquiv i l p=leftSwap i l p by rfl,cross_leftSwap h,twoCopy_leftSwap Ψ ha h]
    rw [h1,h2]
    simp [rInner]

/- Positivity of the (N+1)-slot antisymmetrizer, expressed as a sum of swaps.
    It gives N times the one-slot purity at most one. -/
theorem cross_expectation_bound {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (hn : ∑ f, ‖Ψ f‖^2=1) (i₀ j : Fin N) :
    (N:ℝ)*rInner (twoCopy Ψ) (twoCopy Ψ ∘ cross i₀ j) ≤ 1 := by
  classical
  let F := twoCopy Ψ
  let G := fun i : Fin N => F ∘ cross i j
  let p := rInner F (G i₀)
  have hself : rInner F F=1 := twoCopy_norm Ψ hn
  have hcross (i : Fin N) : rInner F (G i)=p := cross_equal_expectation Ψ ha i i₀ j
  have hgg (i l : Fin N) : rInner (G i) (G l)=if i=l then 1 else -p := by
    by_cases h:i=l
    · subst l; rw [if_pos rfl]; exact inner_cross_diagonal Ψ hn i j
    · rw [if_neg h]
      change rInner (twoCopy Ψ ∘ cross i j) (twoCopy Ψ ∘ cross l j)= -p
      rw [inner_cross_off Ψ ha h]
      exact congrArg Neg.neg (hcross l)
  have hfg : rInner F (∑ i,G i)=(N:ℝ)*p := by
    rw [rInner_sum_right]
    simp_rw [hcross]
    simp
  have hgf : rInner (∑ i,G i) F=(N:ℝ)*p := by rw [rInner_symm,hfg]
  have hsum (i : Fin N) : (∑ l : Fin N, rInner (G i) (G l))=1-((N:ℝ)-1)*p := by
    simp_rw [hgg]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hother : ∑ l ∈ (Finset.univ.erase i), (if i=l then 1 else -p) =
        ∑ _l ∈ (Finset.univ.erase i), -p := by
      apply Finset.sum_congr rfl
      intro l hl
      exact if_neg (Ne.symm (Finset.ne_of_mem_erase hl))
    rw [hother,if_pos rfl,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hN : 1 ≤ N := by have := i₀.isLt; omega
    simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub hN,Nat.cast_one]
    ring
  have hggsum : rInner (∑ i,G i) (∑ i,G i)=(N:ℝ)*(1-((N:ℝ)-1)*p) := by
    rw [rInner_sum_left]
    simp_rw [rInner_sum_right,hsum]
    simp <;> ring
  have H := rInner_nonneg (F-∑ i,G i)
  rw [rInner_sub_left,rInner_sub_right,rInner_sub_right,hself,hfg,hgf,hggsum] at H
  have he : 0 ≤ ((N:ℝ)+1)*(1-(N:ℝ)*p) := by nlinarith only [H]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (by positivity))

end FermionPauli
end


/-! Development module FermionPauli. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionComplement
namespace FermionPauli

lemma rowPur_expansion {I J : Type*} [Fintype I] [Fintype J]
    (M : I→J→ℂ) :
    rowPur M = ∑ i, ∑ j, ∑ l, ∑ m,
      (star (M i l * star (M j l)) * (M i m * star (M j m))).re := by
  unfold rowPur
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg Complex.re (normSq_complex (∑ l, M i l * star (M j l)))
  rw [Complex.ofReal_re,mul_comm,star_sum,Finset.sum_mul] at h
  simp_rw [Finset.mul_sum,Complex.re_sum] at h
  exact h

private def zeroIndex (R : ℕ) : Fin (1+R) := Fin.castAdd R (0:Fin 1)

lemma cross_append {R d : ℕ} (I J : Fin 1→Fin d) (K L : Fin R→Fin d) :
    cross (zeroIndex R) (zeroIndex R) (Fin.append I K,Fin.append J L) =
      (Fin.append J K,Fin.append I L) := by
  have hne (a : Fin R) : Fin.natAdd 1 a≠zeroIndex R := by
    intro h
    have hh := congrArg Fin.val h
    simp [zeroIndex] at hh
  apply Prod.ext
  · funext a
    refine Fin.addCases (fun i=>?_) (fun i=>?_) a
    · have hi : i=0 := Subsingleton.elim _ _
      subst i
      simp [cross,zeroIndex,Fin.append_left]
    · simp [cross,hne i,Fin.append_right]
  · funext a
    refine Fin.addCases (fun i=>?_) (fun i=>?_) a
    · have hi : i=0 := Subsingleton.elim _ _
      subst i
      simp [cross,zeroIndex,Fin.append_left]
    · simp [cross,hne i,Fin.append_right]

/- The expectation of swapping one particle between the two copies is exactly
    the one-particle purity, with the site's trace-one normalization. -/
theorem cross_expectation_purity {R d : ℕ} (Ψ : (Fin (1+R)→Fin d)→ℂ) :
    rInner (twoCopy Ψ) (twoCopy Ψ ∘ cross (zeroIndex R) (zeroIndex R))=purity Ψ := by
  let M := fun (I : Fin 1→Fin d) (K : Fin R→Fin d)=>Ψ (Fin.append I K)
  change _=rowPur M
  rw [rowPur_expansion]
  unfold rInner
  let e := Equiv.prodCongr (Fin.appendEquiv (α:=Fin d) 1 R) (Fin.appendEquiv (α:=Fin d) 1 R)
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type,Equiv.prodCongr_apply,Fin.appendEquiv,Equiv.coe_fn_mk,
    Function.comp_apply,cross_append,twoCopy]
  apply Finset.sum_congr rfl
  intro I _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.sum_congr rfl
  intro K _
  apply Finset.sum_congr rfl
  intro L _
  congr 1
  rw [show e ((I,K),J,L) = (Fin.append I K,Fin.append J L) from rfl,cross_append]
  simp [M,star_mul,star_star]
  ring

theorem purity_one {R d : ℕ} (Ψ : (Fin (1+R)→Fin d)→ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) :
    purity Ψ ≤ 1 / ((1+R).choose 1 : ℝ) := by
  have h := cross_expectation_bound Ψ ha hn (zeroIndex R) (zeroIndex R)
  rw [cross_expectation_purity] at h
  rw [Nat.choose_one_right]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<((1+R:ℕ):ℝ))).2
  simpa only [mul_comm] using h

end FermionPauli
end


/-! Development module FermionReduction. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open FermionComplement FermionPauli
namespace FermionReduction

lemma zero_of_repeat {N d : ℕ} {Ψ : (Fin N → Fin d) → ℂ}
    (ha : Antisymmetric Ψ) (f : Fin N → Fin d) {i j : Fin N}
    (hne : i ≠ j) (he : f i=f j) : Ψ f=0 := by
  have hf : f ∘ Equiv.swap i j=f := by
    funext a
    by_cases h:a=i
    · subst a; simp [Function.comp_apply,he]
    by_cases h':a=j
    · subst a; simp [Function.comp_apply,he]
    · simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h h']
  have hh := ha (Equiv.swap i j) f
  rw [hf,Equiv.Perm.sign_swap hne] at hh
  norm_num at hh
  linear_combination hh/2

lemma zero_of_small_dimension {N d : ℕ} {Ψ : (Fin N → Fin d) → ℂ}
    (ha : Antisymmetric Ψ) (hd : d<N) :
    Ψ=0 := by
  funext f
  have hfi : ¬Function.Injective f := by
    intro h
    have hh := Fintype.card_le_of_injective f h
    simp at hh; omega
  unfold Function.Injective at hfi
  push Not at hfi
  obtain ⟨i,j,he,hne⟩ := hfi
  exact zero_of_repeat ha f hne he

lemma impossible_dimension {N d : ℕ} {Ψ : (Fin N → Fin d) → ℂ}
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) : N ≤ d := by
  by_contra! h
  rw [zero_of_small_dimension ha h] at hn
  simp at hn

lemma choose_complement (k R : ℕ) : (R+k).choose R=(k+R).choose k := by
  calc
    (R+k).choose R=(k+R).choose R := by rw [Nat.add_comm]
    _ = (k+R).choose k := (Nat.choose_symm_add (a:=k) (b:=R)).symm

private def CutGoal : Prop :=
  ∀ (d k R : ℕ), 2 ≤ k  →  k ≤ R  →  k+R ≤ d  → 
    ∀ Ψ : (Fin (k+R) → Fin d) → ℂ, Antisymmetric Ψ  → 
      ∑ f, ‖Ψ f‖^2=1  → 
      purity Ψ  ≤  1 / ((k+R).choose k : ℝ)

/- Finite-dimensional structural reduction: only the smaller cuts of size at
least two and physically admissible orbital dimensions remain. -/
theorem reduction_basic : CutGoal  →  type_of% @OMA.S_fermionic_k_body_purity_slater_maximal.main := by
  intro h d k R hk hR Ψ ha hn
  have hd := impossible_dimension ha hn
  by_cases hk1 : k=1
  · subst k; exact purity_one Ψ ha hn
  by_cases hr1 : R=1
  · subst R
    have hh := purity_one (cutSwap Ψ) (cutSwap_antisym Ψ ha) ((cutSwap_norm Ψ).trans hn)
    rw [←purity_complement Ψ,choose_complement k 1] at hh
    exact hh
  by_cases hkr : k ≤ R
  · exact h d k R (by omega) hkr hd Ψ ha hn
  · have hh := h d R k (by omega) (by omega) (by omega) (cutSwap Ψ)
      (cutSwap_antisym Ψ ha) ((cutSwap_norm Ψ).trans hn)
    rw [←purity_complement Ψ,choose_complement k R] at hh
    exact hh

end FermionReduction
end


/-! Development module AquilaGeneral. -/
section
open BigOperators
namespace AquilaGeneral

/- Coefficients in the three-copy contraction reduction, Aquila §8.2. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def V (k a : ℕ) (c i b : Fin (k+1)) : ℤ :=
  ∑ r : Fin (k+1), if r.val ≤ b.val then
    (-1:ℤ)^r.val * (i.val.choose r.val : ℤ) *
      ((a-c.val+i.val).choose r.val : ℤ) *
      ((k-i.val).choose (b.val-r.val) : ℤ)
    else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def R (k a : ℕ) (d : ℤ) (L : Fin (k+1) → Fin (k+1) → ℤ) (c i : Fin (k+1)) : ℤ :=
  d*((if c=0 then 1 else 0)-(if c=Fin.last k ∧ i=Fin.last k then 1 else 0)) +
    ∑ b, L c b * V k a c i b

/- Nonnegative coefficient rows and symmetry of the contraction matrix imply
    that the target last-row weight is bounded by the sum of first-row weights. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem certificate_bound {k a : ℕ} (d : ℤ) (L : Fin (k+1) → Fin (k+1) → ℤ)
    (d_pos : 0<d) (skew : ∀ c b, L c b = - L b c)
    (nonneg_R : ∀ c i, 0≤R k a d L c i)
    (u : Fin (k+1) → Fin (k+1) → ℝ)
    (hu : ∀ c i, 0≤u c i)
    (hs : ∀ c b, (∑ i, u c i * (V k a c i b:ℝ)) = ∑ i, u b i * (V k a b i c:ℝ)) :
    u (Fin.last k) (Fin.last k) ≤ ∑ i, u 0 i := by
  let M := fun c b : Fin (k+1) => ∑ i, u c i * (V k a c i b:ℝ)
  have hz : ∑ c, ∑ b, (L c b:ℝ)*M c b=0 := by
    let S : ℝ := ∑ c, ∑ b, (L c b:ℝ)*M c b
    have he : S = -S := by
      calc
        S = ∑ b, ∑ c, (L c b:ℝ)*M c b := Finset.sum_comm
        _ = -S := by
          unfold S
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro b _
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro c _
          rw [show L c b = -L b c from skew c b,Int.cast_neg]
          change -(L b c:ℝ)*M c b= -((L b c:ℝ)*M b c)
          rw [show M c b=M b c from hs c b]
          ring
    change S=0
    linarith
  have hnon : 0 ≤ ∑ c, ∑ i, (R k a d L c i:ℝ)*u c i := by
    apply Finset.sum_nonneg; intro c _
    apply Finset.sum_nonneg; intro i _
    exact mul_nonneg (by exact_mod_cast nonneg_R c i) (hu c i)
  have hform : (∑ c, ∑ i, (R k a d L c i:ℝ)*u c i) =
      (d:ℝ)*((∑ i,u 0 i)-u (Fin.last k) (Fin.last k)) + ∑ c, ∑ b, (L c b:ℝ)*M c b := by
    have hpoint (c i : Fin (k+1)) : (R k a d L c i:ℝ)*u c i =
        (d:ℝ)*(↑(if c=0 then (1:ℤ) else 0))*u c i -
        (d:ℝ)*(↑(if c=Fin.last k ∧ i=Fin.last k then (1:ℤ) else 0))*u c i +
        (∑ b, (L c b:ℝ)*(V k a c i b:ℝ))*u c i := by
      unfold R
      push_cast
      ring
    -- the first two indicator contributions collapse to the prescribed rows;
    -- prove the scalar part separately, and commute the two inner sums.
    have ha : (∑ c : Fin (k+1), ∑ i : Fin (k+1), (d:ℝ)*(↑(if c=0 then (1:ℤ) else 0))*u c i) =
        (d:ℝ)*(∑ i,u 0 i) := by
      rw [Finset.sum_eq_single 0]
      · simp [← Finset.mul_sum]
      · intro c _ hc; simp [hc]
      · simp
    have hb : (∑ c : Fin (k+1), ∑ i : Fin (k+1), (d:ℝ)*(↑(if c=Fin.last k ∧ i=Fin.last k then (1:ℤ) else 0))*u c i) =
        (d:ℝ)*u (Fin.last k) (Fin.last k) := by
      rw [Finset.sum_eq_single (Fin.last k)]
      · simp only [true_and,if_true]
        rw [Finset.sum_eq_single (Fin.last k)]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      · intro c _ hc; simp [hc]
      · simp
    have hc : (∑ c : Fin (k+1), ∑ i : Fin (k+1), (∑ b : Fin (k+1), (L c b:ℝ)*(V k a c i b:ℝ))*u c i) =
        ∑ c, ∑ b, (L c b:ℝ)*M c b := by
      apply Finset.sum_congr rfl; intro c _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      unfold M
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      ring
    -- Normalize coefficient products before applying these three identities.
    simp_rw [hpoint,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [ha,hb,hc,mul_sub]
  rw [hform,hz,add_zero] at hnon
  have hd : 0<(d:ℝ) := by exact_mod_cast d_pos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnon hd)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem middle_cut_bound {k a : ℕ} (d : ℤ) (L : Fin (k+1) → Fin (k+1) → ℤ)
    (d_pos : 0<d) (skew : ∀ c b, L c b = - L b c)
    (nonneg_R : ∀ c i, 0≤R k a d L c i)
    (u : Fin (k+1) → Fin (k+1) → ℝ)
    (hu : ∀ c i, 0≤u c i)
    (hs : ∀ c b, (∑ i, u c i * (V k a c i b:ℝ)) = ∑ i, u b i * (V k a b i c:ℝ))
    (C P : ℝ) (hC : 0<C) (hP : P=∑ i,u 0 i) (hQ : P^2/C ≤ u (Fin.last k) (Fin.last k)) :
    P ≤ C := by
  have h := certificate_bound d L d_pos skew nonneg_R u hu hs
  rw [←hP] at h
  have hle : P^2/C ≤ P := hQ.trans h
  have hp : 0≤P := by rw [hP]; exact Finset.sum_nonneg (fun i _=>hu 0 i)
  have hh := (div_le_iff₀ hC).mp hle
  by_contra! hbad
  nlinarith [mul_pos (sub_pos.mpr hbad) (lt_trans hC hbad)]

end AquilaGeneral
end


/-! Development module FermionAquilaReduction. -/
section
/-!
Structural sufficient conditions based on Aquila's three-copy contraction matrix,
hexagon:2612.05730v1 §8.1-8.4. PhysicalHypothesis is the physical-to-combinatorial construction;
CertificatesHypothesis is existence of an exact certificate for every smaller cut. Neither is assumed
solved. The verified finite certificates provide progress on CertificatesHypothesis. Not a claim that
this sufficient certificate method must be complete.
-/
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionAquilaReduction

/- Exact three-copy contraction weights for every physical normalized antisymmetric state.
The target values are precisely those in Aquila §8.1–8.2. -/
private def PhysicalHypothesis : Prop :=
  ∀ d k R : ℕ, 2 ≤ k  →  k ≤ R  →  k+R ≤ d  → 
    ∀ Ψ : (Fin (k+R) → Fin d) → ℂ, Antisymmetric Ψ  →  ∑ f, ‖Ψ f‖^2=1  → 
      let C : ℝ := ((k+R).choose k : ℝ)
      let P : ℝ := C^2 * purity Ψ
      ∃ u : Fin (k+1) → Fin (k+1) → ℝ,
        (∀ c i, 0 ≤ u c i)  ∧ 
        (∀ c b, (∑ i, u c i * (AquilaGeneral.V k R c i b:ℝ)) =
          ∑ i, u b i * (AquilaGeneral.V k R b i c:ℝ))  ∧ 
        P = ∑ i,u 0 i  ∧  P^2/C  ≤  u (Fin.last k) (Fin.last k)

/- Finite exact linear certificate existence. Many individual cuts are now
verified; the all-growing-cut case is still open. -/
private def CertificatesHypothesis : Prop :=
  ∀ k R : ℕ, 2 ≤ k  →  k ≤ R  → 
    ∃ D : ℤ, ∃ L : Fin (k+1) → Fin (k+1) → ℤ,
      0<D  ∧  (∀ c b, L c b= -L b c)  ∧ 
      (∀ c i, 0 ≤ AquilaGeneral.R k R D L c i)

theorem combine : PhysicalHypothesis  →  CertificatesHypothesis  →  type_of% @OMA.S_fermionic_k_body_purity_slater_maximal.main := by
  intro h1 h2
  apply FermionReduction.reduction_basic
  intro d k R hk hkR hd Ψ ha hn
  let C : ℝ := ((k+R).choose k : ℝ)
  let P : ℝ := C^2*purity Ψ
  obtain ⟨u,hu,hs,hP,hQ⟩ := h1 d k R hk hkR hd Ψ ha hn
  obtain ⟨D,L,hD,hsk,hR⟩ := h2 k R hk hkR
  have hC : 0<C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos (by omega : k ≤ k+R)
  have h := AquilaGeneral.middle_cut_bound D L hD hsk hR u hu hs C P hC hP hQ
  change purity Ψ  ≤  1/C
  apply (le_div_iff₀ hC).2
  have he : 0 ≤ C*(1-purity Ψ*C) := by
    dsimp [P] at h
    nlinarith only [h]
  have hh := nonneg_of_mul_nonneg_right he hC
  linarith

end FermionAquilaReduction
end


/-! Development module FermionTensorNetwork. -/
section

open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionTensorNetwork

/- A row amplitude multiplied by the conjugate of a column amplitude, both in
    the same abstract finite index shape. The shared choice of ordering cancels
    because antisymmetry contributes the same sign to each amplitude. -/
private def paired {N d : ℕ} {α : Type*} (Ψ : (Fin N  →  Fin d)  →  ℂ)
    (e : α ≃ Fin N) (f g : α  →  Fin d) : ℂ :=
  Ψ (f ∘ e.symm) * star (Ψ (g ∘ e.symm))

theorem paired_indep {N d : ℕ} {α : Type*} (Ψ : (Fin N  →  Fin d)  →  ℂ)
    (ha : Antisymmetric Ψ) (e e' : α ≃ Fin N) (f g : α  →  Fin d) :
    paired Ψ e f g=paired Ψ e' f g := by
  let σ : Equiv.Perm (Fin N) := e'.symm.trans e
  have hf : f ∘ e'.symm=(f ∘ e.symm) ∘ σ := by
    funext i; simp [σ,Function.comp_apply]
  have hg : g ∘ e'.symm=(g ∘ e.symm) ∘ σ := by
    funext i; simp [σ,Function.comp_apply]
  unfold paired
  rw [hf,hg,ha σ (f ∘ e.symm),ha σ (g ∘ e.symm)]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

lemma paired_transport {N d : ℕ} {α β : Type*} (Ψ : (Fin N  →  Fin d)  →  ℂ)
    (ha : Antisymmetric Ψ) (r : α ≃ β) (e : α ≃ Fin N) (e' : β ≃ Fin N)
    (f g : β  →  Fin d) :
    paired Ψ e (f ∘ r) (g ∘ r)=paired Ψ e' f g := by
  rw [paired_indep Ψ ha e (r.trans e')]
  have hf : (f ∘ r) ∘ (r.trans e').symm=f ∘ e'.symm := by
    funext i; simp [Function.comp_apply]
  have hg : (g ∘ r) ∘ (r.trans e').symm=g ∘ e'.symm := by
    funext i; simp [Function.comp_apply]
  simp only [paired,hf,hg]

private abbrev Shape := Fin 3  →  Fin 3  →  ℕ
private abbrev Row (s : Shape) (i : Fin 3) := Σ j : Fin 3, Fin (s i j)
private abbrev Cell (s : Shape) := Σ i : Fin 3, Row s i

private def SymmetricShape (s : Shape) : Prop := ∀ i j, s i j=s j i
private def RowSize (s : Shape) (N : ℕ) : Prop := ∀ i, ∑ j, s i j=N

private noncomputable def rowOrder {s : Shape} {N : ℕ} (h : RowSize s N) (i : Fin 3) :
    Row s i ≃ Fin N :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simpa using h i)

private def rowWord {s : Shape} {d : ℕ} (w : Cell s  →  Fin d) (i : Fin 3) : Row s i  →  Fin d :=
  fun j => w ⟨i,j⟩

private def colWord {s : Shape} {d : ℕ} (hs : SymmetricShape s) (w : Cell s  →  Fin d)
    (i : Fin 3) : Row s i  →  Fin d :=
  fun j => w ⟨j.1,⟨i,Fin.cast (hs i j.1) j.2⟩⟩

private noncomputable def networkTerm {N d : ℕ} (Ψ : (Fin N  →  Fin d)  →  ℂ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N) (w : Cell s  →  Fin d) : ℂ :=
  ∏ i, paired Ψ (rowOrder h i) (rowWord w i) (colWord hs w i)

private noncomputable def network {N d : ℕ} (Ψ : (Fin N  →  Fin d)  →  ℂ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N) : ℂ :=
  ∑ w : Cell s  →  Fin d, networkTerm Ψ s hs h w

private def permShape (s : Shape) (π : Equiv.Perm (Fin 3)) : Shape := fun i j=>s (π i) (π j)

lemma permSymmetric {s : Shape} (hs : SymmetricShape s) (π : Equiv.Perm (Fin 3)) :
    SymmetricShape (permShape s π) := fun i j=>hs (π i) (π j)

lemma permSize {s : Shape} {N : ℕ} (h : RowSize s N) (π : Equiv.Perm (Fin 3)) :
    RowSize (permShape s π) N := by
  intro i
  exact (Equiv.sum_comp π (s (π i))).trans (h (π i))

private def rowPerm (s : Shape) (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    Row (permShape s π) i ≃ Row s (π i) :=
  Equiv.sigmaCongrLeft (β:=fun j : Fin 3=>Fin (s (π i) j)) π

private def cellPerm (s : Shape) (π : Equiv.Perm (Fin 3)) :
    Cell (permShape s π) ≃ Cell s :=
  (Equiv.sigmaCongrRight (rowPerm s π)).trans (Equiv.sigmaCongrLeft π)

theorem term_perm {N d : ℕ} (Ψ : (Fin N  →  Fin d)  →  ℂ) (ha : Antisymmetric Ψ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N)
    (π : Equiv.Perm (Fin 3)) (w : Cell s  →  Fin d) :
    networkTerm Ψ (permShape s π) (permSymmetric hs π) (permSize h π) (w ∘ cellPerm s π) =
      networkTerm Ψ s hs h w := by
  unfold networkTerm
  calc
    _ = ∏ i, paired Ψ (rowOrder h (π i)) (rowWord w (π i)) (colWord hs w (π i)) := by
      apply Finset.prod_congr rfl
      intro i _
      have hrow : rowWord (w ∘ cellPerm s π) i=(rowWord w (π i)) ∘ rowPerm s π i := rfl
      have hcol : colWord (permSymmetric hs π) (w ∘ cellPerm s π) i=
          (colWord hs w (π i)) ∘ rowPerm s π i := by
        funext j
        cases j
        rfl
      rw [hrow,hcol]
      exact paired_transport Ψ ha (rowPerm s π i) _ _ _ _
    _ = _ := Equiv.prod_comp π (fun i => paired Ψ (rowOrder h i) (rowWord w i) (colWord hs w i))

/- Simultaneous row/column reordering preserves the three-copy contraction.
    This abstracts the exact word reindexing in Aquila's Lemma 8.1. -/
theorem network_perm {N d : ℕ} (Ψ : (Fin N  →  Fin d)  →  ℂ) (ha : Antisymmetric Ψ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N)
    (π : Equiv.Perm (Fin 3)) :
    network Ψ (permShape s π) (permSymmetric hs π) (permSize h π) =
      network Ψ s hs h := by
  unfold network
  let e := Equiv.arrowCongr (cellPerm s π).symm (Equiv.refl (Fin d))
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro w _
  change networkTerm Ψ _ _ _ (w ∘ cellPerm s π)=_
  exact term_perm Ψ ha s hs h π w

/- Matrix of lengths in the triple contraction for smaller cut k, a=n-k. -/
private def lengths (n k c b : ℕ) : Shape :=
  ![![k-b,b,n-k],![b,n-b-c,c],![n-k,c,k-c]]

lemma lengths_symmetric (n k c b : ℕ) : SymmetricShape (lengths n k c b) := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

lemma lengths_size (n k c b : ℕ) (hk : 2*k ≤ n) (hc : c ≤ k) (hb : b ≤ k) :
    RowSize (lengths n k c b) n := by
  intro i; fin_cases i <;> simp [lengths,Fin.sum_univ_succ] <;> omega

lemma lengths_flip (n k c b : ℕ) :
    permShape (lengths n k c b) (Equiv.swap (0:Fin 3) 2)=lengths n k b c := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [permShape,lengths,Equiv.swap_apply_def] <;> omega

lemma network_shape_congr {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ)
    (s t : Shape) (hs : SymmetricShape s) (ht : SymmetricShape t)
    (h : RowSize s N) (h' : RowSize t N) (he : s=t) :
    network Ψ s hs h=network Ψ t ht h' := by
  subst t
  rfl

/- The raw network sum for a pair of exchanged-block lengths is symmetric in
    b,c. Multipliers from the multinomial lengths are separately symmetric. -/
theorem contraction_network_symm {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (k c b : ℕ) (hk : 2*k ≤ N) (hc : c ≤ k) (hb : b ≤ k) :
    network Ψ (lengths N k c b) (lengths_symmetric N k c b) (lengths_size N k c b hk hc hb) =
      network Ψ (lengths N k b c) (lengths_symmetric N k b c) (lengths_size N k b c hk hb hc) := by
  have hh := network_perm Ψ ha (lengths N k c b) (lengths_symmetric N k c b)
    (lengths_size N k c b hk hc hb) (Equiv.swap (0:Fin 3) 2)
  exact hh.symm.trans (network_shape_congr Ψ _ _ _ _ _ _ (lengths_flip N k c b))

end FermionTensorNetwork
end


/-! Development module FermionNetworkScale. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionTensorNetwork
namespace FermionNetworkScale

lemma disjoint_choose_comm (n c b : ℕ) :
    n.choose c*(n-c).choose b=n.choose b*(n-b).choose c := by
  have h1 := Nat.choose_mul (n:=n) (k:=c+b) (s:=c) (by omega)
  have h2 := Nat.choose_mul (n:=n) (k:=c+b) (s:=b) (by omega)
  rw [show c+b-c=b by omega] at h1
  rw [show c+b-b=c by omega] at h2
  calc
    _ = n.choose (c+b)*(c+b).choose c := h1.symm
    _ = n.choose (c+b)*(c+b).choose b := by rw [Nat.choose_symm_add]
    _ = _ := h2

private def scale (n k c b : ℕ) : ℕ :=
  (n.choose k)^2 * k.choose c * n.choose c * k.choose b * (n-c).choose b

lemma scale_symm (n k c b : ℕ) : scale n k c b=scale n k b c := by
  unfold scale
  rw [show (n.choose k)^2*k.choose c*n.choose c*k.choose b*(n-c).choose b =
       (n.choose k)^2*k.choose c*k.choose b*(n.choose c*(n-c).choose b) by ring,
      disjoint_choose_comm n c b]
  ring

/- The scaled 3-copy tensor contraction is symmetric under b,c. The definition
    uses the exact nine-word tensor network of Aquila §8.1. -/
private noncomputable def M {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (k c b : ℕ)
    (hk : 2*k ≤ N) (hc : c ≤ k) (hb : b ≤ k) : ℝ :=
  (scale N k c b:ℝ)*(network Ψ (lengths N k c b) (lengths_symmetric N k c b)
    (lengths_size N k c b hk hc hb)).re

theorem contraction_matrix_symmetry {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (k c b : ℕ) (hk : 2*k ≤ N) (hc : c ≤ k) (hb : b ≤ k) :
    M Ψ k c b hk hc hb=M Ψ k b c hk hb hc := by
  unfold M
  rw [scale_symm N k c b,contraction_network_symm Ψ ha k c b hk hc hb]

end FermionNetworkScale
end


/-! Development module FermionFirstContraction. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionComplement FermionPauli
namespace FermionFirstContraction

lemma append_flip_fun {k R d : ℕ} (I : Fin k → Fin d) (A : Fin R → Fin d) :
    Fin.append A I ∘ cutFlip k R=Fin.append I A := by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp [Function.comp_apply,flip_left,Fin.append_left,Fin.append_right]
  · simp [Function.comp_apply,flip_right,Fin.append_left,Fin.append_right]

/- Evaluate a word given in the reversed order (R-block followed by k-block),
    using the canonical cast rather than rotating the particle order silently. -/
private def beforeAmp {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ) (A : Fin R → Fin d)
    (I : Fin k → Fin d) : ℂ :=
  Ψ (Fin.append A I ∘ finCongr (Nat.add_comm k R))

/- Reordering both paired factors by the same block permutation contributes
    two identical antisymmetry signs, which cancel. -/
theorem before_pair {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (A : Fin R → Fin d) (I L : Fin k → Fin d) :
    beforeAmp Ψ A I * star (beforeAmp Ψ A L) =
      Ψ (Fin.append I A)*star (Ψ (Fin.append L A)) := by
  let σ : Equiv.Perm (Fin (k+R)) := (finCongr (Nat.add_comm k R)).trans (cutFlip k R).symm
  have hI : Fin.append A I ∘ finCongr (Nat.add_comm k R)=Fin.append I A ∘ σ := by
    rw [← append_flip_fun I A]
    funext i
    simp [σ,Function.comp_apply]
  have hL : Fin.append A L ∘ finCongr (Nat.add_comm k R)=Fin.append L A ∘ σ := by
    rw [← append_flip_fun L A]
    funext i
    simp [σ,Function.comp_apply]
  unfold beforeAmp
  rw [hI,hL,ha σ _,ha σ _]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

/- Original first (c=0) contraction, with the A word before I and L. -/
private def firstContraction {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (I L : Fin k → Fin d) (J : Fin (k+R) → Fin d) : ℂ :=
  ∑ A : Fin R → Fin d, beforeAmp Ψ A I * Ψ J * star (beforeAmp Ψ A L)

lemma firstContraction_eq {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (I L : Fin k → Fin d) (J : Fin (k+R) → Fin d) :
    firstContraction Ψ I L J=rdm Ψ I L * Ψ J := by
  unfold firstContraction rdm
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A _
  rw [mul_right_comm,before_pair Ψ ha]

/- M00 before the C² normalization: its value is exactly trace-one purity. -/
theorem firstContraction_norm {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ J, ‖Ψ J‖^2=1) :
    (∑ I, ∑ L, ∑ J, ‖firstContraction Ψ I L J‖^2)=purity Ψ := by
  simp_rw [firstContraction_eq Ψ ha,norm_mul,mul_pow,← Finset.mul_sum,hn,mul_one]
  rfl

end FermionFirstContraction
end


/-! Development module FermionLastContraction. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionPauli FermionComplement
namespace FermionLastContraction

/- Last triple contraction F_k, with the two consistently reordered blocks
    (their equal antisymmetry signs cancel). -/
private def lastContraction {k R d : ℕ} (Ψ : (Fin (k+R)  →  Fin d)  →  ℂ) :
    (Fin (k+R)  →  Fin d)  →  ℂ :=
  fun f => ∑ A : Fin R → Fin d, ∑ B : Fin k → Fin d,
    Ψ (Fin.append (f ∘ Fin.castAdd R) A) *
      Ψ (Fin.append B (f ∘ Fin.natAdd k)) * star (Ψ (Fin.append B A))

lemma last_append {k R d : ℕ} (Ψ : (Fin (k+R)  →  Fin d)  →  ℂ)
    (I : Fin k → Fin d) (J : Fin R → Fin d) :
    lastContraction Ψ (Fin.append I J) =
      ∑ A : Fin R → Fin d, ∑ B : Fin k → Fin d,
        Ψ (Fin.append I A)*Ψ (Fin.append B J)*star (Ψ (Fin.append B A)) := by
  have hi : Fin.append I J ∘ Fin.castAdd R=I := by funext i; simp [Function.comp_apply]
  have hj : Fin.append I J ∘ Fin.natAdd k=J := by funext j; simp [Function.comp_apply]
  simp [lastContraction,hi,hj]

/- The overlap of the original vector and the last contraction is exactly purity. -/
theorem overlap_last {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ) :
    rInner Ψ (lastContraction Ψ)=purity Ψ := by
  let M := fun (I : Fin k → Fin d) (J : Fin R → Fin d)=>Ψ (Fin.append I J)
  change _=rowPur M
  rw [rowPur_expansion]
  unfold rInner
  rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) k R)]
  simp only [Fintype.sum_prod_type,Fin.appendEquiv_apply,last_append,Finset.mul_sum,Complex.re_sum]
  calc
    _ = ∑ I : Fin k → Fin d, ∑ J : Fin R → Fin d, ∑ B : Fin k → Fin d, ∑ A : Fin R → Fin d,
          (star (M I J)*(M I A*M B J*star (M B A))).re := by
      apply Finset.sum_congr rfl; intro I _
      apply Finset.sum_congr rfl; intro J _
      rw [show (Fin.appendEquiv k R) (I,J)=Fin.append I J from rfl,last_append]
      simp only [Finset.mul_sum,Complex.re_sum]
      rw [Finset.sum_comm]
    _ = ∑ I : Fin k → Fin d, ∑ B : Fin k → Fin d, ∑ J : Fin R → Fin d, ∑ A : Fin R → Fin d,
          (star (M I J)*(M I A*M B J*star (M B A))).re := by
      apply Finset.sum_congr rfl; intro I _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl; intro I _
      apply Finset.sum_congr rfl; intro B _
      apply Finset.sum_congr rfl; intro J _
      apply Finset.sum_congr rfl; intro A _
      congr 1
      simp only [star_mul,star_star]
      ring

private def permRelabel {N d : ℕ} (σ : Equiv.Perm (Fin N)) :
    (Fin N → Fin d) ≃ (Fin N → Fin d) where
  toFun f := f ∘ σ
  invFun f := f ∘ σ.symm
  left_inv f := by funext i; simp [Function.comp_apply]
  right_inv f := by funext i; simp [Function.comp_apply]

private def signedPerm {N d : ℕ} (σ : Equiv.Perm (Fin N))
    (f : (Fin N → Fin d) → ℂ) : (Fin N → Fin d) → ℂ :=
  fun x => (Equiv.Perm.sign σ:ℤ)*f (x ∘ σ)

lemma inner_signedPerm {N d : ℕ} (Ψ f : (Fin N → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (σ : Equiv.Perm (Fin N)) :
    rInner Ψ (signedPerm σ f)=rInner Ψ f := by
  have h := rInner_reindex (permRelabel (d:=d) σ) Ψ f
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · have h1 : Ψ ∘ permRelabel σ=Ψ := by
      funext x
      change Ψ (x ∘ σ)=Ψ x
      rw [ha σ x,hs]; norm_num
    have h2 : signedPerm σ f=f ∘ permRelabel σ := by
      funext x
      simp [signedPerm,hs,permRelabel,Function.comp_apply]
    rw [h1] at h
    rw [h2]; exact h
  · have h1 : Ψ ∘ permRelabel σ= -Ψ := by
      funext x
      change Ψ (x ∘ σ)= -Ψ x
      rw [ha σ x,hs]; norm_num
    have h2 : signedPerm σ f= -(f ∘ permRelabel σ) := by
      funext x
      simp [signedPerm,hs,permRelabel,Function.comp_apply]
    rw [h2,rInner_neg_right]
    rw [h1,rInner_symm (-Ψ),rInner_neg_right,rInner_symm] at h
    exact h

private noncomputable def alt {N d : ℕ} (f : (Fin N → Fin d) → ℂ) :
    (Fin N → Fin d) → ℂ :=
  ((Fintype.card (Equiv.Perm (Fin N)):ℝ)⁻¹:ℂ) • ∑ σ, signedPerm σ f

lemma inner_real_smul {A : Type*} [Fintype A] (f g : A → ℂ) (r : ℝ) :
    rInner f ((r:ℂ) • g)=r*rInner f g := by
  simp only [rInner,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  simp [Complex.mul_re]
  ring

theorem overlap_alt {N d : ℕ} (Ψ f : (Fin N → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) : rInner Ψ (alt f)=rInner Ψ f := by
  unfold alt
  change rInner Ψ (((((Fintype.card (Equiv.Perm (Fin N))):ℝ)⁻¹):ℂ) • ∑ σ, signedPerm σ f) = _
  rw [← Complex.ofReal_inv,inner_real_smul,rInner_sum_right]
  simp_rw [inner_signedPerm Ψ f ha]
  have hp : (Fintype.card (Equiv.Perm (Fin N)):ℝ)  ≠  0 := by
    exact_mod_cast (Fintype.card_pos.ne' : Fintype.card (Equiv.Perm (Fin N)) ≠ 0)
  simp [hp,←mul_assoc]

/- The real inner product satisfies squared Cauchy-Schwarz. -/
lemma rInner_cauchy {A : Type*} [Fintype A] (f g : A → ℂ) :
    (rInner f g)^2 ≤ (∑ a,‖f a‖^2)*(∑ a,‖g a‖^2) := by
  unfold rInner
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _; positivity
  · intro i _; positivity
  · intro i _
    calc
      _ = |(star (f i)*g i).re|^2 := (sq_abs _).symm
      _  ≤  ‖star (f i)*g i‖^2 := by
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (Complex.abs_re_le_norm _)
      _ = _ := by rw [norm_mul,norm_star,mul_pow]

/- Last-row contraction overlap after orthogonal antisymmetrization, and the
    exact lower bound on its squared norm. This is the Cauchy-Schwarz step in
    Aquila's Lemma 8.2, before identifying this norm with the constant Johnson
    eigenspace weight. -/
theorem last_antisym_norm_bound {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f,‖Ψ f‖^2=1) :
    (purity Ψ)^2  ≤  ∑ f, ‖alt (lastContraction Ψ) f‖^2 := by
  have hh := rInner_cauchy Ψ (alt (lastContraction Ψ))
  rw [overlap_alt Ψ _ ha,overlap_last,hn,one_mul] at hh
  exact hh

end FermionLastContraction
end


/-! Development module FermionSpectralWeights. -/
section
open BigOperators Matrix
namespace FermionSpectralWeights

variable {X J B : Type*} [Fintype X] [DecidableEq X] [Fintype J]

/- For a positive semidefinite Gram matrix and an orthogonal spectral
    projection represented as QᴴQ, the trace pairing is nonnegative. -/
lemma trace_weight_nonneg (G Q : Matrix X X ℝ) (hG : G.PosSemidef) :
    0 ≤ (G*(Qᴴ*Q)).trace := by
  have h := (hG.mul_mul_conjTranspose_same Q).trace_nonneg
  rwa [Matrix.mul_assoc, Matrix.trace_mul_comm Q (G*Qᴴ), Matrix.mul_assoc] at h

/- Abstract spectral-weight step in the Johnson-scheme decomposition: once the
    common spectral projectors and their eigenvalues are known, the PSD Gram
    matrix supplies nonnegative weights independent of the distance b. -/
theorem spectral_weights (G : Matrix X X ℝ) (Q : J → Matrix X X ℝ)
    (A : B → Matrix X X ℝ) (ev : J → B → ℝ) (hG : G.PosSemidef)
    (hA : ∀ b, A b=∑ j, ev j b • ((Q j)ᴴ*Q j)) :
    ∃ u : J → ℝ, (∀ j, 0≤u j) ∧ ∀ b, (G * A b).trace=∑ j,u j*ev j b := by
  refine ⟨fun j=>(G*((Q j)ᴴ*Q j)).trace, fun j=>trace_weight_nonneg G (Q j) hG,?_⟩
  intro b
  rw [hA b,Finset.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_comm]

/- The real part of the Gram matrix of complex tensor amplitudes is PSD.
    We take real and imaginary components as separate real columns. -/
private def realEncoding {Y : Type*} (v : X → Y → ℂ) : Matrix X (Y×Bool) ℝ :=
  fun x p=>if p.2 then (v x p.1).re else (v x p.1).im

theorem real_gram_psd {Y : Type*} [Fintype Y] (v : X → Y → ℂ) :
    (Matrix.of (fun i j=>∑ y, (star (v i y)*v j y).re) : Matrix X X ℝ).PosSemidef := by
  let T := realEncoding v
  have he : (Matrix.of (fun i j=>∑ y, (star (v i y)*v j y).re) : Matrix X X ℝ)=T*Tᴴ := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    simp [T,realEncoding,Complex.mul_re]
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose T

end FermionSpectralWeights
end


/-! Development module JohnsonGenerating. -/
section
open BigOperators
namespace JohnsonGenerating

/-! Pair-difference eigenfunctions for the Johnson scheme. This module proves
 the generating-function identity from the bijective product of Boolean choices;
 coefficient extraction and transfer to a common k-subset universe are separate. -/
private abbrev Config (j r : ℕ) := (Fin j → Bool × Bool) × (Fin r → Bool)

private def bit (b : Bool) : ℕ := if b then 1 else 0
private def lost (s t : Bool) : ℕ := if s && !t then 1 else 0

private def restCount {j r : ℕ} (s : Config j r) : ℕ := ∑ i, bit (s.2 i)
private def size {j r : ℕ} (s : Config j r) : ℕ :=
  (∑ i, (bit (s.1 i).1 + bit (s.1 i).2)) + restCount s

private def distance {j r : ℕ} (s t : Config j r) : ℕ :=
  (∑ i, (lost (s.1 i).1 (t.1 i).1 + lost (s.1 i).2 (t.1 i).2)) +
    ∑ i, lost (s.2 i) (t.2 i)

private def delta {R : Type*} [Ring R] (p : Bool×Bool) : R :=
  (if p.1 then 1 else 0) - (if p.2 then 1 else 0)

private def character {R : Type*} [CommRing R] {j r : ℕ} (s : Config j r) : R :=
  ∏ i, delta (s.1 i)

section Ring
variable {R : Type*} [CommRing R]

private def atom (x z : R) (s t : Bool) : R := if t then x else if s then z else 1
lemma atom_monomial (x z : R) (s t : Bool) : atom x z s t=x^bit t*z^lost s t := by
  cases s <;> cases t <;> simp [atom,bit,lost]

/- A single pair gives a signed factor x(1-z), zero when the fixed pair
 is unoccupied or doubly occupied. -/
lemma pair_sum (x z : R) (s : Bool×Bool) :
    (∑ t : Bool×Bool, (delta t:R)*atom x z s.1 t.1*atom x z s.2 t.2) =
      delta s*x*(1-z) := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> simp [Fintype.sum_prod_type, Fintype.univ_bool,delta,atom] <;> ring

lemma rest_sum (x z : R) (s : Bool) : (∑ t : Bool, atom x z s t)=if s then x+z else 1+x := by
  cases s <;> simp [Fintype.univ_bool,atom,add_comm]

lemma prod_monomials {j r : ℕ} (x z : R) (s t : Config j r) :
    (∏ i, (atom x z (s.1 i).1 (t.1 i).1 * atom x z (s.1 i).2 (t.1 i).2)) *
    (∏ i, atom x z (s.2 i) (t.2 i)) = x^size t*z^distance s t := by
  simp only [atom_monomial, size,distance,restCount]
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, pow_add]
  ring

lemma char_eq_zero_of_unsplit {j r : ℕ} (s : Config j r) (i : Fin j)
    (h : (s.1 i).1=(s.1 i).2) : (character s:R)=0 := by
  unfold character
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  unfold delta
  rw [h,sub_self]

lemma rest_prod {r : ℕ} (x z : R) (s : Fin r → Bool) :
    (∏ i, (if s i then x+z else 1+x)) =
      (x+z)^(∑ i,bit (s i))*(1+x)^(r-∑ i,bit (s i)) := by
  classical
  have hm : ∀ i, (if s i then x+z else 1+x) =
      (x+z)^bit (s i)*(1+x)^bit (!(s i)) := by intro i; cases s i <;> simp [bit]
  have hb : (∑ i,bit (s i)) + (∑ i,bit (!(s i)))=r := by
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin r, (1:ℕ) := by apply Finset.sum_congr rfl; intro i _; cases s i <;> simp [bit]
      _ = r := by simp
  simp_rw [hm,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [show r-(∑ i,bit (s i))=∑ i,bit (!(s i)) by omega]

/- The complete factorization over all Boolean configurations. -/
theorem generating_factor {j r : ℕ} (x z : R) (s : Config j r) :
    (∑ t : Config j r, (character t:R)*x^size t*z^distance s t) =
      (character s:R)*(x*(1-z))^j*(x+z)^restCount s*(1+x)^(r-restCount s) := by
  classical
  calc
    _ = ∑ t : Config j r,
        (∏ i, (delta (t.1 i):R)*atom x z (s.1 i).1 (t.1 i).1*atom x z (s.1 i).2 (t.1 i).2) *
        (∏ i, atom x z (s.2 i) (t.2 i)) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [mul_assoc, ← prod_monomials x z s t]
      unfold character
      simp only [Finset.prod_mul_distrib]
      ring
    _ = (∏ i, ∑ t : Bool×Bool, (delta t:R)*atom x z (s.1 i).1 t.1*atom x z (s.1 i).2 t.2) *
         (∏ i, ∑ t : Bool, atom x z (s.2 i) t) := by
      rw [Fintype.sum_prod_type, Fintype.prod_sum, Fintype.prod_sum,Finset.sum_mul_sum]
    _ = _ := by
      simp_rw [pair_sum,rest_sum,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [rest_prod]
      unfold character restCount
      rw [mul_pow]
      ring

/- If the fixed configuration has k particles and m holes, the exponents of
 the residual factors are k-j and m-j, respectively; nonsplit configurations
 vanish automatically. -/
theorem generating_size {j r k m : ℕ} (x z : R) (s : Config j r)
    (hs : size s=k) (hr : 2*j+r=k+m) :
    (∑ t : Config j r, (character t:R)*x^size t*z^distance s t) =
      (character s:R)*(x*(1-z))^j*(x+z)^(k-j)*(1+x)^(m-j) := by
  rw [generating_factor]
  by_cases hall : ∀ i, (s.1 i).1≠(s.1 i).2
  · have hp : (∑ i, (bit (s.1 i).1+bit (s.1 i).2))=j := by
      calc
        _ = ∑ _i : Fin j, (1:ℕ) := by
          apply Finset.sum_congr rfl
          intro i _
          have hh := hall i
          cases ha : (s.1 i).1 <;> cases hb : (s.1 i).2 <;> simp [ha,hb,bit] at hh ⊢
        _ = j := by simp
    unfold size at hs
    rw [hp] at hs
    rw [show restCount s=k-j by omega,show r-(k-j)=m-j by omega]
  · push_neg at hall
    obtain ⟨i,hi⟩ := hall
    rw [char_eq_zero_of_unsplit s i hi]
    ring

end Ring
end JohnsonGenerating
end


/-! Development module JohnsonCoefficients. -/
section
open BigOperators Polynomial
namespace JohnsonGenerating

lemma character_map {R S : Type*} [CommRing R] [CommRing S] {j r : ℕ}
    (f : R →+* S) (t : Config j r) : f (character t : R)=(character t:S) := by
  simp only [character, map_prod, delta,map_sub,apply_ite f,map_one,map_zero]

/- Extract the first coefficient before the final z coefficient. -/
lemma residual_poly (a m : ℕ) :
    (((X + C (X:ℝ[X]))^a*(1+X)^m : (ℝ[X])[X]).coeff a) =
      ∑ t ∈ Finset.range (a+1), (C ((a.choose t:ℝ)*(m.choose t:ℝ)))*X^t := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro t ht
  have hta : t≤a := by simpa using Finset.mem_range.mp ht
  simp only [Prod.swap,coeff_X_add_C_pow,coeff_one_add_X_pow]
  rw [show a-(a-t)=t by omega,Nat.choose_symm hta]
  simp only [← C_eq_natCast, C_mul]
  ring

/- Coefficient of (1-z)^j times the remaining two-binomial product. -/
private noncomputable def ev (j a m b : ℕ) : ℝ :=
    (((1-X)^j * (∑ t ∈ Finset.range (a+1), C ((a.choose t:ℝ)*(m.choose t:ℝ))*X^t)) : ℝ[X]).coeff b

lemma char_nested {j r : ℕ} (t : Config j r) :
    (character t : (ℝ[X])[X]) = C (C (character t : ℝ)) := by
  symm
  exact character_map ((C : ℝ[X] →+* (ℝ[X])[X]).comp C) t

lemma individual_coeff {j r : ℕ} (s t : Config j r) (k b : ℕ) :
    (((character t : (ℝ[X])[X]) * X^size t*(C (X:ℝ[X]))^distance s t).coeff k).coeff b =
      if size t=k ∧ distance s t=b then (character t:ℝ) else 0 := by
  rw [char_nested,← C_pow,coeff_mul_C,coeff_C_mul_X_pow]
  by_cases h : k=size t
  · rw [if_pos h]
    rw [coeff_C_mul_X_pow]
    simp [h,eq_comm]
  · rw [if_neg h,zero_mul,coeff_zero]
    simp [h,eq_comm]

/- The full generating-function coefficient is the signed sum of all
 configurations of the specified size and distance. No spectral assumption. -/
theorem eigenfunction_config {j r k m : ℕ} (s : Config j r)
    (hs : size s=k) (hr : 2*j+r=k+m) (hj : j≤k) (b : ℕ) :
    (∑ t : Config j r, if size t=k ∧ distance s t=b then (character t:ℝ) else 0) =
      (character s:ℝ)*ev j (k-j) (m-j) b := by
  have h := generating_size (R:=(ℝ[X])[X]) X (C (X:ℝ[X])) s hs hr
  have hh := congrArg (fun p : (ℝ[X])[X] => (p.coeff k).coeff b) h
  simp only [Polynomial.finsetSum_coeff,individual_coeff] at hh
  rw [char_nested] at hh
  have he : (C (C (character s : ℝ)) * (X * (1 - C (X:ℝ[X]))) ^ j *
       (X + C (X:ℝ[X])) ^ (k - j) * (1 + X) ^ (m - j) : (ℝ[X])[X]) =
       X^j * (C (C (character s:ℝ) * (1-X)^j) *
       ((X+C (X:ℝ[X]))^(k-j)*(1+X)^(m-j))) := by
    simp only [map_mul,map_pow,map_sub,map_one,mul_pow]
    ring
  rw [he,coeff_X_pow_mul',if_pos hj,coeff_C_mul,residual_poly,mul_assoc,coeff_C_mul] at hh
  exact hh

end JohnsonGenerating
end


/-! Development module JohnsonVertex. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

private abbrev Word (n : ℕ) := Fin n → Bool

private def wordSize {n : ℕ} (s : Word n) : ℕ := ∑ i,bit (s i)
private def wordDist {n : ℕ} (s t : Word n) : ℕ := ∑ i,lost (s i) (t i)
private abbrev Vertex (n k : ℕ) := {s : Word n // wordSize s=k}

/- The Johnson distance matrix, on k-element subsets encoded as Boolean words. -/
private def A {n k : ℕ} (b : ℕ) : Matrix (Vertex n k) (Vertex n k) ℝ :=
  fun s t=>if wordDist s.1 t.1=b then 1 else 0

lemma distance_balance {n : ℕ} (s t : Word n) : wordDist s t+wordSize t=wordDist t s+wordSize s := by
  unfold wordDist wordSize
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases s i  <;> cases t i  <;> simp [bit,lost]

lemma A_symmetric {n k : ℕ} (b : ℕ) : (A (n:=n) (k:=k) b).IsHermitian := by
  ext s t
  have he := distance_balance s.val t.val
  rw [s.property,t.property] at he
  simp [A,show wordDist s.val t.val=wordDist t.val s.val by omega]

private abbrev Shape (j r : ℕ) := (Fin j × Bool) ⊕ Fin r

private def flatten {j r : ℕ} : Config j r  ≃  (Shape j r → Bool) where
  toFun s := Sum.elim (fun p=>if p.2 then (s.1 p.1).2 else (s.1 p.1).1) s.2
  invFun f := (fun i=>(f (.inl (i,false)),f (.inl (i,true))),fun i=>f (.inr i))
  left_inv s := by rcases s with ⟨p,q⟩; simp
  right_inv f := by funext i; cases i with | inl p => rcases p with ⟨i,b⟩; cases b  <;> rfl | inr i => rfl

private noncomputable def coordEquiv (j r n : ℕ) (hn : 2*j+r=n) : Shape j r  ≃  Fin n :=
  Fintype.equivFinOfCardEq (by simp [Shape]  <;> omega)

private noncomputable def wordEquiv (j r n : ℕ) (hn : 2*j+r=n) : Config j r  ≃  Word n :=
  flatten.trans (Equiv.arrowCongr (coordEquiv j r n hn) (Equiv.refl Bool))

lemma wordSize_equiv {j r n : ℕ} (hn : 2*j+r=n) (s : Config j r) :
    wordSize (wordEquiv j r n hn s)=size s := by
  unfold wordSize
  rw [← Equiv.sum_comp (coordEquiv j r n hn)]
  unfold size restCount
  simp [wordEquiv,flatten,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.univ_bool,add_comm]

lemma wordDist_equiv {j r n : ℕ} (hn : 2*j+r=n) (s t : Config j r) :
    wordDist (wordEquiv j r n hn s) (wordEquiv j r n hn t)=distance s t := by
  unfold wordDist
  rw [← Equiv.sum_comp (coordEquiv j r n hn)]
  unfold distance
  simp [wordEquiv,flatten,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.univ_bool,add_comm]

private noncomputable def v {j k m : ℕ} (hj : j ≤ k) (hm : k ≤ m) : Vertex (k+m) k → ℝ :=
  fun s=>character ((wordEquiv j (k+m-2*j) (k+m) (by omega)).symm s.val)

/- A nonzero pair-difference vector for each j  ≤  k. -/
theorem v_nonzero {j k m : ℕ} (hj : j ≤ k) (hm : k ≤ m) :
    ∃ s, v hj hm s=1 := by
  let r:=k+m-2*j
  let s : Config j r := (fun _=>(true,false),fun i=> decide (i.val < k-j))
  have hr : 2*j+r=k+m := by dsimp [r]; omega
  have hc : restCount s=k-j := by
    have hle : k-j ≤ r := by omega
    unfold restCount s
    simp only [bit,decide_eq_true_eq,Finset.sum_boole]
    -- the initial segment of Fin r has cardinal k-j
    rw [Fin.card_filter_val_lt,Nat.min_eq_right hle]
    rfl
  have hs : size s=k := by
    unfold size
    rw [hc]
    simp [s,bit]  <;> omega
  refine ⟨⟨wordEquiv j r (k+m) hr s, (wordSize_equiv hr s).trans hs⟩,?_⟩
  change (character ((wordEquiv j r (k+m) hr).symm (wordEquiv j r (k+m) hr s)) : ℝ)=1
  rw [Equiv.symm_apply_apply]
  simp [s,character,delta]

/- With the coefficient identity, the pair-difference vectors are simultaneous
 eigenvectors of every distance matrix, on the same fixed vertex universe. -/
theorem v_eigen {j k m : ℕ} (hj : j ≤ k) (hm : k ≤ m) (b : ℕ) :
    (A (n:=k+m) (k:=k) b) *ᵥ v hj hm = ev j (k-j) (m-j) b • v hj hm := by
  classical
  let r:=k+m-2*j
  have hr : 2*j+r=k+m := by dsimp [r]; omega
  let e := wordEquiv j r (k+m) hr
  funext s
  let ss:=e.symm s.val
  have hs : size ss=k := by rw [← wordSize_equiv hr ss]; change wordSize (e ss)=k; simp [ss,s.property]
  change (∑ t : Vertex (k+m) k, (if wordDist s.val t.val=b then 1 else 0)*character (e.symm t.val)) =
    ev j (k-j) (m-j) b*character ss
  have H := eigenfunction_config ss hs hr hj b
  have H' : (∑ t : Config j r, if size t=k ∧ distance ss t=b then (character t:ℝ) else 0) =
      ∑ t : Word (k+m), if wordSize t=k ∧ wordDist s.val t=b then character (e.symm t) else 0 := by
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro t _
    have hd := wordDist_equiv hr ss t
    change wordDist (e ss) (e t)=_ at hd
    rw [show e ss=s.val by simp [ss]] at hd
    rw [wordSize_equiv hr t,hd,e.symm_apply_apply]
  rw [H'] at H
  rw [mul_comm (ev j (k-j) (m-j) b),← H]
  simp only [ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_subtype (p:=fun t : Word (k+m)=>wordSize t=k) (Finset.univ.filter (fun t : Word (k+m)=>wordSize t=k)) (by simp) (fun t=>if wordDist s.val t=b then (character (e.symm t):ℝ) else 0),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : wordSize t=k  <;> simp [ht]

end JohnsonGenerating

end


/-! Development module JohnsonEigenvalues. -/
section
open BigOperators Polynomial
namespace JohnsonGenerating

lemma coeff_one_sub_X_pow (j t : ℕ) : (((1-X)^j : ℝ[X]).coeff t)=(-1:ℝ)^t*(j.choose t:ℝ) := by
  have h : (1-X:ℝ[X])= -(X+C (-1)) := by simp  <;> ring
  rw [h,neg_pow,show (-1:ℝ[X])=C (-1) by simp,← C_pow,coeff_C_mul,coeff_X_add_C_pow]
  by_cases ht : t  ≤  j
  · have he : (-1:ℝ)^j * (-1:ℝ)^(j-t)=(-1:ℝ)^t := by
      rw [← pow_add,show j+(j-t)=t+2*(j-t) by omega,pow_add,pow_mul]
      norm_num
    rw [← mul_assoc,he]
  · rw [Nat.choose_eq_zero_of_lt (by omega : j < t)]; simp

lemma residual_coeff (a m b : ℕ) :
    (∑ t ∈ Finset.range (a+1), (C ((a.choose t:ℝ)*(m.choose t:ℝ)))*X^t : ℝ[X]).coeff b =
      (a.choose b:ℝ)*(m.choose b:ℝ) := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hb : b  ≤  a
  · rw [Finset.sum_eq_single b]
    · simp
    · intro i _ hi; rw [if_neg (Ne.symm hi)]
    · intro hn; exfalso; exact hn (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega : a < b),Nat.cast_zero,zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by have := Finset.mem_range.mp hi; omega)]

/- The exact Johnson distance eigenvalue, with no interpolation assumptions. -/
theorem ev_formula (j a m b : ℕ) : ev j a m b =
    ∑ t ∈ Finset.range (b+1), (-1:ℝ)^t*(j.choose t:ℝ)*(a.choose (b-t):ℝ)*(m.choose (b-t):ℝ) := by
  unfold ev
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro t _
  rw [coeff_one_sub_X_pow,residual_coeff]
  ring

lemma ev_one (j a m : ℕ) : ev j a m 1 = (a:ℝ)*m-j := by
  rw [ev_formula]
  simp [Finset.sum_range_succ,Nat.choose_one_right]  <;> ring

/- The k+1 adjacency eigenvalues are pairwise distinct for k  ≤  m. -/
theorem adjacency_ev_injective (k m : ℕ) (hk : k  ≤  m) :
    Function.Injective (fun j : Fin (k+1)=>ev j.val (k-j.val) (m-j.val) 1) := by
  intro i j h
  simp only [ev_one] at h
  apply Fin.ext
  by_contra hn
  have H (a b : Fin (k+1)) (hab : a.val < b.val) :
      ev a.val (k-a.val) (m-a.val) 1 > ev b.val (k-b.val) (m-b.val) 1 := by
    rw [ev_one,ev_one]
    have ha : ((k-b.val:ℕ):ℝ)  ≤  ((k-a.val:ℕ):ℝ) := by exact_mod_cast (show k-b.val ≤ k-a.val by omega)
    have hb : ((m-b.val:ℕ):ℝ)  ≤  ((m-a.val:ℕ):ℝ) := by exact_mod_cast (show m-b.val ≤ m-a.val by omega)
    have hp : ((k-b.val:ℕ):ℝ)*((m-b.val:ℕ):ℝ)  ≤  ((k-a.val:ℕ):ℝ)*((m-a.val:ℕ):ℝ) :=
      mul_le_mul ha hb (by positivity) (by positivity)
    have hc : (a.val:ℝ) < b.val := by exact_mod_cast hab
    linarith
  rcases lt_or_gt_of_ne hn with hij|hji
  · have hh:=H i j hij; simp only [ev_one] at hh; linarith
  · have hh:=H j i hji; simp only [ev_one] at hh; linarith

end JohnsonGenerating
end


/-! Development module JohnsonAbstractAlgebra. -/
section
open BigOperators Matrix Polynomial
namespace JohnsonAbstractAlgebra

variable {X J B : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

/- Polynomials in a matrix act on its eigenvectors by scalar evaluation. -/
lemma aeval_mulVec (T : Matrix X X ℝ) (v : X → ℝ) (l : ℝ) (p : ℝ[X])
    (h : T *ᵥ v=l • v) : (aeval T p) *ᵥ v=p.eval l • v := by
  have hh : Matrix.toLinAlgEquiv' T v=l • v := by simpa [Matrix.toLinAlgEquiv'_apply] using h
  have hh' := Module.End.aeval_apply_of_mem_apply_eq_smul (p:=p) hh
  rw [aeval_algHom_apply Matrix.toLinAlgEquiv' T p,Matrix.toLinAlgEquiv'_apply] at hh'
  exact hh' 

/- Evaluation at the distinguished coordinate of a common eigenvector. -/
private noncomputable def sample (S : Subalgebra ℝ (Matrix X X ℝ)) (v : J → X → ℝ) (x : J → X) :
    S →ₗ[ℝ] (J → ℝ) where
  toFun M i := ((M.val) *ᵥ v i) (x i)
  map_add' M N := by funext i; simp [Matrix.add_mulVec]
  map_smul' c M := by funext i; simp [Matrix.smul_mulVec]

/- A symmetric matrix subalgebra of dimension at most |J| with |J| distinct
 adjacency eigenvalues has simultaneous spectral projectors. This isolates the
 linear-algebraic portion of the Johnson scheme argument. -/
theorem spectral_projectors (S : Subalgebra ℝ (Matrix X X ℝ))
    (dim : Module.finrank ℝ S ≤ Fintype.card J) (T : S) (M : B → S)
    (v : J → X → ℝ) (x : J → X) (l : J → ℝ) (ev : J → B → ℝ)
    (hnorm : ∀ j, v j (x j)=1) (hl : Function.Injective l)
    (hT : ∀ j, T.val *ᵥ v j=l j • v j)
    (hM : ∀ b j,(M b).val *ᵥ v j=ev j b • v j)
    (hsym : ∀ N : S, N.val.IsHermitian) :
    ∃ Q : J → Matrix X X ℝ, ∀ b, (M b).val=∑ j, ev j b • ((Q j)ᴴ*Q j) := by
  classical
  let E := sample S v x
  have hp (p : ℝ[X]) (i : J) : E (aeval T p) i=p.eval (l i) := by
    change (((aeval T p : S):Matrix X X ℝ) *ᵥ v i) (x i)=_
    rw [aeval_subalgebra_coe,aeval_mulVec T.val (v i) (l i) p (hT i)]
    simp [hnorm]
  have hsurj : Function.Surjective E := by
    intro z
    refine ⟨aeval T (Lagrange.interpolate Finset.univ l z),?_⟩
    funext i
    rw [hp,Lagrange.eval_interpolate_at_node _ hl.injOn (Finset.mem_univ i)]
  have hr := E.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_fintype_fun_eq_card] at hr
  have hker : Module.finrank ℝ E.ker=0 := by omega
  have hinj : Function.Injective E := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
  let P (j : J) : S := aeval T (Lagrange.interpolate Finset.univ l (fun i=>if i=j then 1 else 0))
  have hP (i j : J) : (P j).val *ᵥ v i=(if i=j then (1:ℝ) else 0) • v i := by
    unfold P
    rw [aeval_subalgebra_coe,aeval_mulVec T.val (v i) (l i) _ (hT i),Lagrange.eval_interpolate_at_node _ hl.injOn (Finset.mem_univ i)]
  have hEP (i j : J) : E (P j) i=if i=j then 1 else 0 := by
    change ((P j).val *ᵥ v i) (x i)=_
    rw [hP]
    simp [hnorm]
  have hidem (j : J) : P j*P j=P j := by
    apply hinj
    funext i
    change (((P j).val * (P j).val) *ᵥ v i) (x i)=_
    rw [← Matrix.mulVec_mulVec,hP,hEP]
    by_cases h : i=j <;> simp [h,hP,hnorm]
  have hsum (b : B) : M b=∑ j, ev j b • P j := by
    apply hinj
    funext i
    have hEM : E (M b) i=ev i b := by
      change ((M b).val *ᵥ v i) (x i)=_
      rw [hM]
      simp [hnorm]
    rw [hEM,map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hEP,mul_ite,mul_one,mul_zero]
    symm
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  refine ⟨fun j=>(P j).val,fun b=>?_⟩
  have hc (j : J) : (P j).valᴴ*(P j).val=(P j).val := by
    rw [(hsym (P j)).eq]
    exact congrArg Subtype.val (hidem j)
  simp_rw [hc]
  exact_mod_cast hsum b

end JohnsonAbstractAlgebra
end


/-! Development module JohnsonRadial. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

/- Four fiber counts determine the orbit of a pair of Boolean words. -/
private def joint {n : ℕ} (s t : Word n) (a b : Bool) : ℕ :=
  ∑ i, if s i=a ∧ t i=b then 1 else 0

lemma joint_tf {n : ℕ} (s t : Word n) : joint s t true false=wordDist s t := by
  unfold joint wordDist
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> cases t i <;> simp [lost]
lemma joint_left {n : ℕ} (s t : Word n) :
    joint s t true true+joint s t true false=wordSize s := by
  unfold joint wordSize
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> cases t i <;> simp [bit]
lemma joint_right {n : ℕ} (s t : Word n) :
    joint s t true true+joint s t false true=wordSize t := by
  unfold joint wordSize
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> cases t i <;> simp [bit]
lemma joint_total {n : ℕ} (s t : Word n) :
    joint s t true true+joint s t true false+joint s t false true+joint s t false false=n := by
  unfold joint
  simp only [← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      cases s i <;> cases t i <;> simp
    _ = n := by simp

lemma joint_card {n : ℕ} (s t : Word n) (p : Bool×Bool) :
    Fintype.card {i : Fin n // (s i,t i)=p}=joint s t p.1 p.2 := by
  rw [Fintype.card_of_subtype (Finset.univ.filter (fun i : Fin n=>(s i,t i)=p)) (by simp)]
  unfold joint
  rw [Finset.sum_boole]
  congr 1
  ext i
  simp [Prod.ext_iff]

/- Equal sizes and equal directed distance imply simultaneous permutation
 equivalence of the two ordered words. -/
theorem pair_align {n : ℕ} (s t s' t' : Word n)
    (hs : wordSize s=wordSize s') (ht : wordSize t=wordSize t')
    (hd : wordDist s t=wordDist s' t') :
    ∃ π : Equiv.Perm (Fin n), s' ∘ π=s ∧ t' ∘ π=t := by
  have he : ∀ a b, joint s t a b=joint s' t' a b := by
    have h1 := joint_tf s t; have h1' := joint_tf s' t'
    have h2 := joint_left s t; have h2' := joint_left s' t'
    have h3 := joint_right s t; have h3' := joint_right s' t'
    have h4 := joint_total s t; have h4' := joint_total s' t'
    intro a b
    cases a <;> cases b <;> omega
  let e (p : Bool×Bool) : {i : Fin n // (s i,t i)=p} ≃ {i : Fin n // (s' i,t' i)=p} :=
    Fintype.equivOfCardEq (by rw [joint_card,joint_card,he])
  refine ⟨Equiv.ofFiberEquiv e,?_,?_⟩
  · funext i
    exact congrArg Prod.fst (Equiv.ofFiberEquiv_map e i)
  · funext i
    exact congrArg Prod.snd (Equiv.ofFiberEquiv_map e i)

lemma wordSize_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Word n) :
    wordSize (s ∘ π)=wordSize s := Equiv.sum_comp π (fun i=>bit (s i))
lemma wordDist_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (s t : Word n) :
    wordDist (s ∘ π) (t ∘ π)=wordDist s t := Equiv.sum_comp π (fun i=>lost (s i) (t i))

private def permVertex {n k : ℕ} (π : Equiv.Perm (Fin n)) : Vertex n k ≃ Vertex n k where
  toFun s := ⟨s.val ∘ π,(wordSize_perm π s.val).trans s.property⟩
  invFun s := ⟨s.val ∘ π.symm,(wordSize_perm π.symm s.val).trans s.property⟩
  left_inv s := by apply Subtype.ext; funext i; simp [Function.comp_apply]
  right_inv s := by apply Subtype.ext; funext i; simp [Function.comp_apply]

lemma wordDist_le_size {n : ℕ} (s t : Word n) : wordDist s t≤wordSize s := by
  unfold wordDist wordSize
  apply Finset.sum_le_sum
  intro i _
  cases s i <;> cases t i <;> simp [bit,lost]
lemma wordDist_self {n : ℕ} (s : Word n) : wordDist s s=0 := by
  unfold wordDist
  apply Finset.sum_eq_zero
  intro i _
  cases s i <;> simp [lost]
lemma zero_dist_iff {n k : ℕ} (s t : Vertex n k) : wordDist s.val t.val=0 ↔ s=t := by
  constructor
  · intro h
    have hbal := distance_balance s.val t.val
    rw [s.property,t.property,h] at hbal
    have h' : wordDist t.val s.val=0 := by omega
    have hz : ∀ i, lost (s.val i) (t.val i)=0 := by
      intro i; unfold wordDist at h
      exact (Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_of_eq h)))
    have hz' : ∀ i, lost (t.val i) (s.val i)=0 := by
      intro i; unfold wordDist at h'
      exact (Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_of_eq h')))
    apply Subtype.ext
    funext i
    have ha:=hz i; have hb:=hz' i
    cases hsi : s.val i <;> cases hti : t.val i <;> simp [hsi,hti,lost] at ha hb ⊢
  · rintro rfl; exact wordDist_self _

/- Invariant matrices are precisely those depending only on distance. -/
private def Radial {n k : ℕ} (G : Matrix (Vertex n k) (Vertex n k) ℝ) : Prop :=
  ∀ s t s' t', wordDist s.val t.val=wordDist s'.val t'.val → G s t=G s' t'

lemma radial_A {n k : ℕ} (b : ℕ) : Radial (A (n:=n) (k:=k) b) := by
  intro s t s' t' h; simp [A,h]
lemma radial_one {n k : ℕ} : Radial (1 : Matrix (Vertex n k) (Vertex n k) ℝ) := by
  intro s t s' t' h
  simp only [Matrix.one_apply,← zero_dist_iff, h]
lemma radial_zero {n k : ℕ} : Radial (0 : Matrix (Vertex n k) (Vertex n k) ℝ) := by
  intro s t s' t' h; rfl
lemma Radial.add {n k : ℕ} {G H : Matrix (Vertex n k) (Vertex n k) ℝ}
    (hG : Radial G) (hH : Radial H) : Radial (G+H) := by
  intro s t s' t' h; simp [hG s t s' t' h,hH s t s' t' h]
lemma Radial.smul {n k : ℕ} {G : Matrix (Vertex n k) (Vertex n k) ℝ}
    (hG : Radial G) (a : ℝ) : Radial (a • G) := by
  intro s t s' t' h; simp [hG s t s' t' h]

/- The exact closure of the Johnson distance algebra, without requiring any
 explicit intersection-number formulas. -/
theorem Radial.mul {n k : ℕ} {G H : Matrix (Vertex n k) (Vertex n k) ℝ}
    (hG : Radial G) (hH : Radial H) : Radial (G*H) := by
  intro s t s' t' h
  obtain ⟨π,hs,ht⟩ := pair_align s.val t.val s'.val t'.val (s.property.trans s'.property.symm) (t.property.trans t'.property.symm) h
  let p := permVertex (k:=k) π
  have hps : p s'=s := Subtype.ext hs
  have hpt : p t'=t := Subtype.ext ht
  calc
    (G*H) s t = ∑ u, G s (p u)*H (p u) t := (Equiv.sum_comp p (fun u=>G s u*H u t)).symm
    _ = ∑ u, G s' u*H u t' := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← hps,← hpt,hG (p s') (p u) s' u (wordDist_perm π s'.val u.val),hH (p u) (p t') u t' (wordDist_perm π u.val t'.val)]
    _ = (G*H) s' t' := rfl

end JohnsonGenerating
end


/-! Development module JohnsonRadialAlgebra. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

/- Johnson distance matrices generate a subalgebra of symmetric matrices. -/
private def radialAlg (n k : ℕ) : Subalgebra ℝ (Matrix (Vertex n k) (Vertex n k) ℝ) where
  carrier := {G | Radial G}
  add_mem' := fun hx hy=>hx.add hy
  zero_mem' := radial_zero
  one_mem' := radial_one
  mul_mem' := fun hx hy=>hx.mul hy
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact radial_one.smul r

private def radialA (n k b : ℕ) : radialAlg n k := ⟨A b,radial_A b⟩

theorem radial_hermitian {n k : ℕ} (M : radialAlg n k) : M.val.IsHermitian := by
  ext s t
  have hh := distance_balance s.val t.val
  rw [s.property,t.property] at hh
  have he : wordDist s.val t.val=wordDist t.val s.val := by omega
  simp only [Matrix.conjTranspose_apply,star_trivial]
  exact M.property t s s t he.symm

private noncomputable def radialCoeff {n k : ℕ} (M : radialAlg n k) (b : Fin (k+1)) : ℝ :=
  if h : ∃ s t : Vertex n k, wordDist s.val t.val=b.val then M.val (Classical.choose h) (Classical.choose (Classical.choose_spec h)) else 0

lemma radialCoeff_apply {n k : ℕ} (M : radialAlg n k) (s t : Vertex n k) (b : Fin (k+1))
    (h : wordDist s.val t.val=b.val) : radialCoeff M b=M.val s t := by
  have he : ∃ s t : Vertex n k, wordDist s.val t.val=b.val := ⟨s,t,h⟩
  unfold radialCoeff
  rw [dif_pos he]
  exact M.property _ _ s t ((Classical.choose_spec (Classical.choose_spec he)).trans h.symm)

/- Every radial matrix is a linear combination of the k+1 distance matrices. -/
theorem radial_span {n k : ℕ} (M : radialAlg n k) :
    Fintype.linearCombination ℝ (fun b : Fin (k+1)=>radialA n k b.val) (radialCoeff M)=M := by
  classical
  rw [Fintype.linearCombination_apply]
  apply Subtype.ext
  ext s t
  have hle : wordDist s.val t.val ≤ k := (wordDist_le_size s.val t.val).trans (Nat.le_of_eq s.property)
  let b : Fin (k+1) := ⟨wordDist s.val t.val,by omega⟩
  change ((radialAlg n k).val (∑ i : Fin (k+1), radialCoeff M i • radialA n k i.val : radialAlg n k)) s t=M.val s t
  rw [map_sum]
  have he : ∀ i : Fin (k+1), (radialAlg n k).val (radialCoeff M i • radialA n k i.val) = radialCoeff M i • A i.val := by intro i; rfl
  simp_rw [he,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,A]
  rw [Finset.sum_eq_single b]
  · rw [if_pos rfl,mul_one,radialCoeff_apply M s t b rfl]
  · intro i _ hi
    have he : wordDist s.val t.val≠i.val := by intro h; apply hi; apply Fin.ext; exact h.symm
    rw [if_neg he,mul_zero]
  · simp

theorem radial_finrank (n k : ℕ) : Module.finrank ℝ (radialAlg n k) ≤ Fintype.card (Fin (k+1)) := by
  have hsurj : Function.Surjective (Fintype.linearCombination ℝ (fun b : Fin (k+1)=>radialA n k b.val)) :=
    fun M=>⟨radialCoeff M,radial_span M⟩
  have h:=LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa using h

end JohnsonGenerating
end


/-! Development module JohnsonProjectors. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

/- Complete spectral decomposition of the Johnson distance matrices, with
 exactly the pair-difference eigenvalues given by ev_formula. -/
theorem johnson_projectors (k m : ℕ) (hk : k ≤ m) :
    ∃ Q : Fin (k+1) → Matrix (Vertex (k+m) k) (Vertex (k+m) k) ℝ,
    ∀ b : ℕ, A b=∑ j, ev j.val (k-j.val) (m-j.val) b • ((Q j)ᴴ*Q j) := by
  classical
  let vv (j : Fin (k+1)) : Vertex (k+m) k → ℝ := v (Nat.le_of_lt_succ j.isLt) hk
  have hv (j : Fin (k+1)) : ∃ s, vv j s=1 := v_nonzero (Nat.le_of_lt_succ j.isLt) hk
  let x (j : Fin (k+1)) := Classical.choose (hv j)
  have hx (j : Fin (k+1)) : vv j (x j)=1 := Classical.choose_spec (hv j)
  let l (j : Fin (k+1)) := ev j.val (k-j.val) (m-j.val) 1
  let E (j : Fin (k+1)) (b : ℕ) := ev j.val (k-j.val) (m-j.val) b
  have hM (b : ℕ) (j : Fin (k+1)) : (radialA (k+m) k b).val *ᵥ vv j=E j b • vv j :=
    v_eigen (Nat.le_of_lt_succ j.isLt) hk b
  exact JohnsonAbstractAlgebra.spectral_projectors (radialAlg (k+m) k) (radial_finrank (k+m) k)
    (radialA (k+m) k 1) (radialA (k+m) k) vv x l E hx
    (adjacency_ev_injective k m hk) (hM 1) hM radial_hermitian

/- A PSD Gram matrix has nonnegative spectral weights for every distance
 matrix. This holds without assuming the Gram matrix itself radial. -/
theorem johnson_weights (k m : ℕ) (hk : k ≤ m)
    (G : Matrix (Vertex (k+m) k) (Vertex (k+m) k) ℝ) (hG : G.PosSemidef) :
    ∃ u : Fin (k+1) → ℝ, (∀ j,0 ≤ u j) ∧
    ∀ b : ℕ, (G*A b).trace=∑ j,u j*ev j.val (k-j.val) (m-j.val) b := by
  obtain ⟨Q,hQ⟩ := johnson_projectors k m hk
  exact FermionSpectralWeights.spectral_weights G Q A (fun j b=>ev j.val (k-j.val) (m-j.val) b) hG hQ

/- Aquila's signed coefficient equals the Johnson distance eigenvalue after
 reversing j=k-i and incorporating the permutation sign (-1)^b. -/
theorem sign_ev (k a : ℕ) (c i b : Fin (k+1)) :
    (-1:ℝ)^b.val * ev (k-i.val) i.val (a-c.val+i.val) b.val=(AquilaGeneral.V k a c i b:ℝ) := by
  rw [ev_formula,Finset.mul_sum]
  let f (r : ℕ) : ℝ := (-1:ℝ)^r*(i.val.choose r:ℝ)*((a-c.val+i.val).choose r:ℝ)*((k-i.val).choose (b.val-r):ℝ)
  have he : (∑ t ∈ Finset.range (b.val+1), (-1:ℝ)^b.val * ((-1:ℝ)^t*((k-i.val).choose t:ℝ)*(i.val.choose (b.val-t):ℝ)*((a-c.val+i.val).choose (b.val-t):ℝ))) =
      ∑ r ∈ Finset.range (b.val+1), f r := by
    rw [← Finset.sum_range_reflect (fun t=>(-1:ℝ)^b.val * ((-1:ℝ)^t*((k-i.val).choose t:ℝ)*(i.val.choose (b.val-t):ℝ)*((a-c.val+i.val).choose (b.val-t):ℝ))) (b.val+1)]
    apply Finset.sum_congr rfl
    intro r hr
    have hr' : r ≤ b.val := by simpa using Finset.mem_range.mp hr
    rw [show b.val+1-1-r=b.val-r by omega, show b.val-(b.val-r)=r by omega]
    have hsign : (-1:ℝ)^b.val*(-1:ℝ)^(b.val-r)=(-1:ℝ)^r := by
      rw [← pow_add,show b.val+(b.val-r)=r+2*(b.val-r) by omega,pow_add,pow_mul]
      norm_num
    unfold f
    calc
      _ = ((-1:ℝ)^b.val*(-1:ℝ)^(b.val-r))*((i.val.choose r:ℝ)*((a-c.val+i.val).choose r:ℝ)*((k-i.val).choose (b.val-r):ℝ)) := by ring
      _ = _ := by rw [hsign]; ring
  rw [he]
  have hfilter : (Finset.range (k+1)).filter (fun r=>r ≤ b.val)=Finset.range (b.val+1) := by
    have hb:=b.isLt
    ext r; simp; omega
  rw [← hfilter,Finset.sum_filter]
  unfold AquilaGeneral.V
  push_cast
  change (∑ r ∈ Finset.range (k+1), if r ≤ b.val then f r else 0)=∑ r : Fin (k+1), if r.val ≤ b.val then f r.val else 0
  exact (Fin.sum_univ_eq_sum_range (fun r=>if r ≤ b.val then f r else 0) (n:=k+1)).symm

end JohnsonGenerating
end


/-! Development module JohnsonSignedOrbit. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

variable {n d : ℕ} {Y : Type*}

private abbrev Tensor (n d : ℕ) (Y : Type*) := ((Fin n → Fin d) × Y) → ℂ

/- Signed coordinate permutation. The inverse in the tensor argument makes
 this the compatible right action for Boolean subset relabeling. -/
private def signedAct (π : Equiv.Perm (Fin n)) (F : Tensor n d Y) : Tensor n d Y :=
  fun w=>(Equiv.Perm.sign π:ℤ)*F (w.1 ∘ π.symm,w.2)

lemma signedAct_mul (π σ : Equiv.Perm (Fin n)) (F : Tensor n d Y) :
    signedAct σ (signedAct π F)=signedAct (π*σ) F := by
  funext w
  have he : (w.1 ∘ σ.symm) ∘ π.symm=w.1 ∘ (π*σ).symm := by
    funext i
    rfl
  unfold signedAct
  rw [he,Equiv.Perm.sign_mul]
  push_cast
  ring

lemma signedAct_one (F : Tensor n d Y) : signedAct (1:Equiv.Perm (Fin n)) F=F := by
  funext w
  rcases w with ⟨u,y⟩
  simp [signedAct,show (1:Equiv.Perm (Fin n)).symm=1 from rfl,Equiv.Perm.one_def]

/- Separate antisymmetry is exactly signed invariance under the stabilizer of
 a base partition. The signed orbit therefore depends only on the subset. -/
lemma signedAct_independent (F : Tensor n d Y) {k : ℕ} (base : Vertex n k)
    (hF : ∀ π : Equiv.Perm (Fin n), base.val ∘ π=base.val → signedAct π F=F)
    (π σ : Equiv.Perm (Fin n)) (h : base.val ∘ π=base.val ∘ σ) : signedAct π F=signedAct σ F := by
  have hst : base.val ∘ (π*σ⁻¹)=base.val := by
    funext i
    calc
      _ = (base.val ∘ π) (σ.symm i) := rfl
      _ = (base.val ∘ σ) (σ.symm i) := congrFun h _
      _ = base.val i := by simp [Function.comp_apply]
  have ha := congrArg (signedAct σ) (hF (π*σ⁻¹) hst)
  rwa [signedAct_mul,inv_mul_cancel_right] at ha

private noncomputable def choosePerm {k : ℕ} (base s : Vertex n k) : Equiv.Perm (Fin n) :=
  Classical.choose (pair_align s.val s.val base.val base.val (s.property.trans base.property.symm)
    (s.property.trans base.property.symm) (by rw [wordDist_self,wordDist_self]))
lemma choosePerm_spec {k : ℕ} (base s : Vertex n k) : base.val ∘ choosePerm base s=s.val :=
  (Classical.choose_spec (pair_align s.val s.val base.val base.val (s.property.trans base.property.symm)
    (s.property.trans base.property.symm) (by rw [wordDist_self,wordDist_self]))).1

private noncomputable def orbit {k : ℕ} (base : Vertex n k) (F : Tensor n d Y) (s : Vertex n k) : Tensor n d Y :=
  signedAct (choosePerm base s) F

theorem orbit_base {k : ℕ} (base : Vertex n k) (F : Tensor n d Y)
    (hF : ∀ π : Equiv.Perm (Fin n), base.val ∘ π=base.val → signedAct π F=F) : orbit base F base=F :=
  hF _ (choosePerm_spec base base)

theorem orbit_perm {k : ℕ} (base : Vertex n k) (F : Tensor n d Y)
    (hF : ∀ π : Equiv.Perm (Fin n), base.val ∘ π=base.val → signedAct π F=F)
    (π : Equiv.Perm (Fin n)) (s : Vertex n k) :
    orbit base F (permVertex π s)=signedAct π (orbit base F s) := by
  unfold orbit
  rw [signedAct_mul]
  apply signedAct_independent F base hF
  rw [choosePerm_spec]
  funext i
  change s.val (π i)=base.val (choosePerm base s (π i))
  exact (congrFun (choosePerm_spec base s) (π i)).symm

variable [Fintype Y]

private noncomputable def realInner (F G : Tensor n d Y) : ℝ := ∑ w, (star (F w)*G w).re

lemma signedAct_inner (π : Equiv.Perm (Fin n)) (F G : Tensor n d Y) :
    realInner (signedAct π F) (signedAct π G)=realInner F G := by
  let e : ((Fin n→Fin d)×Y) ≃ ((Fin n→Fin d)×Y) :=
    (Equiv.arrowCongr π (Equiv.refl (Fin d))).prodCongr (Equiv.refl Y)
  unfold realInner
  rw [← Equiv.sum_comp e (fun w=>(star (F w)*G w).re)]
  apply Finset.sum_congr rfl
  intro w _
  change (star (signedAct π F w)*signedAct π G w).re=(star (F (w.1∘π.symm,w.2))*G (w.1∘π.symm,w.2)).re
  unfold signedAct
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hp|hp <;> simp [hp]

private noncomputable def gram {k : ℕ} (base : Vertex n k) (F : Tensor n d Y) : Matrix (Vertex n k) (Vertex n k) ℝ :=
  fun s t=>realInner (orbit base F s) (orbit base F t)

theorem gram_psd {k : ℕ} (base : Vertex n k) (F : Tensor n d Y) : (gram base F).PosSemidef :=
  FermionSpectralWeights.real_gram_psd (orbit base F)

/- Every separately alternating tensor gives a PSD Gram matrix in the Johnson
 distance algebra, with no chosen representative ambiguity. -/
theorem gram_radial {k : ℕ} (base : Vertex n k) (F : Tensor n d Y)
    (hF : ∀ π : Equiv.Perm (Fin n), base.val ∘ π=base.val → signedAct π F=F) : Radial (gram base F) := by
  intro s t s' t' hd
  obtain ⟨π,hs,ht⟩ := pair_align s.val t.val s'.val t'.val (s.property.trans s'.property.symm)
    (t.property.trans t'.property.symm) hd
  have hps : permVertex π s'=s := Subtype.ext hs
  have hpt : permVertex π t'=t := Subtype.ext ht
  unfold gram
  rw [← hps,← hpt,orbit_perm base F hF,orbit_perm base F hF,signedAct_inner]

end JohnsonGenerating
end


/-! Development module JohnsonTrace. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

@[simp] lemma v_zero {k m : ℕ} (hk : k ≤ m) (s : Vertex (k+m) k) :
    v (j:=0) (Nat.zero_le k) hk s=1 := by simp [v,character]

lemma ev_zero (a m b : ℕ) : ev 0 a m b=(a.choose b:ℝ)*(m.choose b:ℝ) := by
  rw [ev_formula,Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi),Nat.cast_zero,mul_zero,zero_mul,zero_mul]
  · simp

/- Valency of the b-th Johnson distance graph follows from the constant
 eigenfunction j=0, avoiding a second cardinality enumeration. -/
theorem row_sum (k m b : ℕ) (hk : k ≤ m) (s : Vertex (k+m) k) :
    (∑ t : Vertex (k+m) k, A b s t)=(k.choose b:ℝ)*(m.choose b:ℝ) := by
  have hh := congrFun (v_eigen (j:=0) (Nat.zero_le k) hk b) s
  simpa [Matrix.mulVec,dotProduct,ev_zero] using hh

/- A radial Gram entry is converted into its distance-matrix trace pairing by
 the number of vertices and the valency. -/
theorem trace_valency {k m : ℕ} (hk : k ≤ m) (b : ℕ)
    (G : Matrix (Vertex (k+m) k) (Vertex (k+m) k) ℝ) (hG : Radial G)
    (s0 t0 : Vertex (k+m) k) (hd : wordDist s0.val t0.val=b) :
    (G*A b).trace=(Fintype.card (Vertex (k+m) k):ℝ)*(k.choose b:ℝ)*(m.choose b:ℝ)*G s0 t0 := by
  classical
  unfold Matrix.trace
  calc
    _ = ∑ s : Vertex (k+m) k, ∑ t : Vertex (k+m) k, G s0 t0*A b s t := by
      apply Finset.sum_congr rfl
      intro s _
      change (G*A b : Matrix (Vertex (k+m) k) (Vertex (k+m) k) ℝ) s s = _
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro t _
      have he := distance_balance s.val t.val
      rw [s.property,t.property] at he
      have he' : wordDist s.val t.val=wordDist t.val s.val := by omega
      by_cases ht : wordDist s.val t.val=b
      · have hg:=hG s t s0 t0 (ht.trans hd.symm)
        simp [A,hg,ht,← he']
      · simp [A,ht,← he']
    _ = _ := by
      simp_rw [← Finset.mul_sum,row_sum k m b hk]
      simp [mul_assoc,mul_comm,mul_left_comm]

/- In the physical contraction problem the order of Johnson eigenvalues is
 reversed. For every PSD Gram matrix, the exact signed coefficient expansion
 (with a common nonnegative row multiplier) exists. -/
theorem signed_weights (k a : ℕ) (c : Fin (k+1)) (hk : k ≤ a)
    (G : Matrix (Vertex (k+(k+a-c.val)) k) (Vertex (k+(k+a-c.val)) k) ℝ) (hG : G.PosSemidef)
    (scale : ℝ) (hscale : 0 ≤ scale) :
    ∃ u : Fin (k+1) → ℝ, (∀ i,0 ≤ u i) ∧ ∀ b : Fin (k+1),
      scale*(-1:ℝ)^b.val*(G*A b.val).trace=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ) := by
  have hc:=c.isLt
  have hm : k ≤ k+a-c.val := by omega
  obtain ⟨w,hw,h⟩ := johnson_weights k (k+a-c.val) hm G hG
  let u (i : Fin (k+1)) := scale*w (Fin.rev i)
  refine ⟨u,?_,?_⟩
  · intro i; exact mul_nonneg hscale (hw _)
  intro b
  rw [h,Finset.mul_sum,← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro i _
  have hi:=i.isLt
  have hrev : (Fin.rev i).val=k-i.val := by simp [Fin.rev]
  have he : ev (Fin.rev i).val (k-(Fin.rev i).val) (k+a-c.val-(Fin.rev i).val) b.val =
      ev (k-i.val) i.val (a-c.val+i.val) b.val := by
    rw [hrev,show k-(k-i.val)=i.val by omega,show k+a-c.val-(k-i.val)=a-c.val+i.val by omega]
  change scale*(-1:ℝ)^b.val*(w (Fin.rev i)*ev (Fin.rev i).val (k-(Fin.rev i).val) (k+a-c.val-(Fin.rev i).val) b.val)=u i*(AquilaGeneral.V k a c i b:ℝ)
  rw [he,← sign_ev]
  unfold u
  ring

end JohnsonGenerating
end


/-! Development module JohnsonConstantWeight. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

private abbrev JMatrix (n k : ℕ) := Matrix (Vertex n k) (Vertex n k) ℝ

private def allOnes (n k : ℕ) : JMatrix n k := fun _ _=>1

lemma distance_partition (n k : ℕ) : (∑ b : Fin (k+1), A b.val : JMatrix n k)=allOnes n k := by
  classical
  ext s t
  rw [Matrix.sum_apply]
  have hd : wordDist s.val t.val ≤ k := (wordDist_le_size s.val t.val).trans (Nat.le_of_eq s.property)
  let d : Fin (k+1) := ⟨wordDist s.val t.val,by omega⟩
  rw [Finset.sum_eq_single d]
  · simp [A,d,allOnes]
  · intro i _ hi
    have he : wordDist s.val t.val ≠ i.val := by intro h; apply hi; apply Fin.ext; exact h.symm
    simp [A,he]
  · simp

lemma sum_eigen_eq_sum_v {j k m : ℕ} (hj : j ≤ k) (hm : k ≤ m) :
    (∑ b : Fin (k+1),ev j (k-j) (m-j) b.val)=∑ s : Vertex (k+m) k,v hj hm s := by
  classical
  obtain ⟨s,hs⟩:=v_nonzero hj hm
  calc
    _ = ∑ b : Fin (k+1), (A b.val *ᵥ v hj hm) s := by
      apply Finset.sum_congr rfl
      intro b _
      rw [v_eigen hj hm]
      simp [hs]
    _ = ((∑ b : Fin (k+1), A b.val) *ᵥ v hj hm) s := by rw [sum_mulVec,Finset.sum_apply]
    _ = _ := by simp [distance_partition,allOnes,Matrix.mulVec,dotProduct]

lemma sum_v_eq_zero {j k m : ℕ} (hj : j ≤ k) (hm : k ≤ m) (hj0 : j ≠ 0) :
    (∑ s : Vertex (k+m) k,v hj hm s)=0 := by
  let jj : Fin (k+1) := ⟨j,by omega⟩
  have hinj := adjacency_ev_injective k m hm
  have hdistinct : ev j (k-j) (m-j) 1 ≠ (k:ℝ)*m := by
    intro h
    have he : ev jj.val (k-jj.val) (m-jj.val) 1=ev (0:Fin (k+1)).val (k-(0:Fin (k+1)).val) (m-(0:Fin (k+1)).val) 1 := by simpa [jj,ev_one,ev_zero] using h
    exact hj0 (congrArg Fin.val (hinj he))
  have hsum : ev j (k-j) (m-j) 1*(∑ s : Vertex (k+m) k,v hj hm s) =
      ((k:ℝ)*m)*(∑ s : Vertex (k+m) k,v hj hm s) := by
    calc
      _ = ∑ s : Vertex (k+m) k,(A 1 *ᵥ v hj hm) s := by rw [v_eigen hj hm]; simp [Finset.mul_sum]
      _ = ∑ t : Vertex (k+m) k, (∑ s : Vertex (k+m) k,A 1 s t)*v hj hm t := by
        simp_rw [Matrix.mulVec,dotProduct,Finset.sum_mul]
        rw [Finset.sum_comm]
      _ = _ := by
        have hc (t : Vertex (k+m) k) : (∑ s : Vertex (k+m) k,A 1 s t)=(k:ℝ)*m := by
          have he := row_sum k m 1 hm t
          rw [Nat.choose_one_right,Nat.choose_one_right] at he
          rw [← he]
          apply Finset.sum_congr rfl
          intro s _
          have hbal:=distance_balance s.val t.val
          rw [s.property,t.property] at hbal
          simp [A,show wordDist s.val t.val=wordDist t.val s.val by omega]
        simp_rw [hc,Finset.mul_sum]
  have hz : (ev j (k-j) (m-j) 1-(k:ℝ)*m)*(∑ s : Vertex (k+m) k,v hj hm s)=0 := by rw [sub_mul,hsum,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hdistinct)

/- The constant eigenspace is the only one with nonzero sum of eigenvalues
 over all distance classes. -/
theorem sum_eigen (k m : ℕ) (hm : k ≤ m) (j : Fin (k+1)) :
    (∑ b : Fin (k+1),ev j.val (k-j.val) (m-j.val) b.val)=
      if j.val=0 then (Fintype.card (Vertex (k+m) k):ℝ) else 0 := by
  have hj : j.val ≤ k := Nat.le_of_lt_succ j.isLt
  rw [sum_eigen_eq_sum_v hj hm]
  by_cases h0 : j.val=0
  · rw [if_pos h0]
    have he : j=0 := Fin.ext h0
    subst j
    simp
  · rw [if_neg h0,sum_v_eq_zero hj hm h0]

lemma sum_signedV (k a : ℕ) (c i : Fin (k+1)) (hk : k ≤ a) :
    (∑ b : Fin (k+1),(-1:ℝ)^b.val*(AquilaGeneral.V k a c i b:ℝ)) =
      if k-i.val=0 then (Fintype.card (Vertex (k+(k+a-c.val)) k):ℝ) else 0 := by
  have hi:=i.isLt; have hc:=c.isLt
  have hm : k ≤ k+a-c.val := by omega
  let j : Fin (k+1):=⟨k-i.val,by omega⟩
  have h := sum_eigen k (k+a-c.val) hm j
  change (∑ b : Fin (k+1),ev (k-i.val) (k-(k-i.val)) (k+a-c.val-(k-i.val)) b.val)=_ at h
  rw [show k-(k-i.val)=i.val by omega,show k+a-c.val-(k-i.val)=a-c.val+i.val by omega] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro b _
  rw [← sign_ev,← mul_assoc,← pow_add,show b.val+b.val=2*b.val by omega,pow_mul]
  norm_num

/- The last coefficient is fixed by the total Gram sum, independently of
 which nonnegative weight witness was chosen. -/
theorem constant_weight_identity (k a : ℕ) (c : Fin (k+1)) (hk : k ≤ a)
    (G : JMatrix (k+(k+a-c.val)) k) (scale : ℝ) (u : Fin (k+1)→ℝ)
    (h : ∀ b : Fin (k+1), scale*(-1:ℝ)^b.val*(G*A b.val).trace=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) :
    scale*(G*allOnes (k+(k+a-c.val)) k).trace =
      u (Fin.last k)*(Fintype.card (Vertex (k+(k+a-c.val)) k):ℝ) := by
  have hh (b : Fin (k+1)) : scale*(G*A b.val).trace=∑ i,u i*((-1:ℝ)^b.val*(AquilaGeneral.V k a c i b:ℝ)) := by
    have H := congrArg (fun x : ℝ=>(-1:ℝ)^b.val*x) (h b)
    have hsgn : (-1:ℝ)^b.val*(-1:ℝ)^b.val=1 := by rw [← pow_add,show b.val+b.val=2*b.val by omega,pow_mul]; norm_num
    simp only [Finset.mul_sum] at H
    calc
      _ = scale*((-1:ℝ)^b.val*(-1:ℝ)^b.val)*(G*A b.val).trace := by rw [hsgn,mul_one]
      _ = (-1:ℝ)^b.val*(scale*(-1:ℝ)^b.val*(G*A b.val).trace) := by ring
      _ = _ := by rw [H]; apply Finset.sum_congr rfl; intro i _; ring
  rw [← distance_partition,Finset.mul_sum,Matrix.trace_sum,Finset.mul_sum]
  simp_rw [hh]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,sum_signedV k a c _ hk]
  rw [Finset.sum_eq_single (Fin.last k)]
  · simp
  · intro i _ hi
    have he : k-i.val ≠ 0 := by intro hz; apply hi; apply Fin.ext; simp; have := i.isLt; omega
    rw [if_neg he,mul_zero]
  · simp

end JohnsonGenerating
end


/-! Development module FermionBlocks. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace JohnsonGenerating

/- Canonical base subset of the first k coordinates. -/
private def baseVertex (k m : ℕ) : Vertex (k+m) k :=
  ⟨fun i=>decide (i.val < k),by
    unfold wordSize
    simp only [bit,decide_eq_true_eq,Finset.sum_boole]
    rw [Fin.card_filter_val_lt,Nat.min_eq_right (by omega)]
    rfl⟩

private def blockPerm {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (k+m)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ τ)

lemma block_left {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) (i : Fin k) :
    blockPerm σ τ (Fin.castAdd m i)=Fin.castAdd m (σ i) := by
  simp [blockPerm,Equiv.permCongr_apply,Equiv.sumCongr_apply]
lemma block_right {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    blockPerm σ τ (Fin.natAdd k i)=Fin.natAdd k (τ i) := by
  simp [blockPerm,Equiv.permCongr_apply,Equiv.sumCongr_apply]
lemma block_sign {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (blockPerm σ τ)=Equiv.Perm.sign σ*Equiv.Perm.sign τ := by
  simp [blockPerm, Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr]

/- A permutation stabilizing the base subset is exactly a pair of independent
 block permutations. -/
theorem base_stabilizer {k m : ℕ} (π : Equiv.Perm (Fin (k+m)))
    (h : (baseVertex k m).val ∘ π=(baseVertex k m).val) :
    ∃ σ : Equiv.Perm (Fin k), ∃ τ : Equiv.Perm (Fin m), π=blockPerm σ τ := by
  let e : Fin k ⊕ Fin m ≃ Fin (k+m) := finSumFinEquiv
  let p := e.symm.permCongr π
  have hp : Set.MapsTo p (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i,rfl⟩
    rcases he : p (Sum.inl i) with j|j
    · exact ⟨j,rfl⟩
    · have h1 : e (p (Sum.inl i))=π (e (Sum.inl i)) := by simp [p,Equiv.permCongr_apply]
      rw [he] at h1
      have h2 := congrFun h (e (Sum.inl i))
      change (baseVertex k m).val (π (e (Sum.inl i)))=(baseVertex k m).val (e (Sum.inl i)) at h2
      rw [← h1] at h2
      simp [baseVertex,e] at h2
  obtain ⟨⟨σ,τ⟩,he⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hp
  rw [Equiv.Perm.sumCongrHom_apply] at he
  refine ⟨σ,τ,?_⟩
  change π=e.permCongr (Equiv.sumCongr σ τ)
  change Equiv.sumCongr σ τ=p at he
  rw [he]
  exact (e.permCongr.apply_symm_apply π).symm

lemma append_comp_block {k m d : ℕ} (I : Fin k → Fin d) (J : Fin m → Fin d)
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) :
    Fin.append (I∘σ) (J∘τ)=Fin.append I J ∘ blockPerm σ τ := by
  funext i
  refine Fin.addCases (fun x=>?_) (fun x=>?_) i
  · simp [Function.comp_apply,block_left]
  · simp [Function.comp_apply,block_right]

lemma append_antisym {k m d : ℕ} (Ψ : (Fin (k+m)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (I : Fin k → Fin d) (J : Fin m → Fin d) (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) :
    Ψ (Fin.append (I∘σ) (J∘τ))=(Equiv.Perm.sign σ:ℤ)*(Equiv.Perm.sign τ:ℤ)*Ψ (Fin.append I J) := by
  rw [append_comp_block,ha (blockPerm σ τ),block_sign]
  push_cast
  ring

/- The same identity transported across an arithmetically equal total length. -/
lemma append_cast_antisym {k m N d : ℕ} (h : k+m=N) (Ψ : (Fin N→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (I : Fin k → Fin d) (J : Fin m → Fin d) (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) :
    Ψ (Fin.append (I∘σ) (J∘τ) ∘ finCongr h.symm)=
      (Equiv.Perm.sign σ:ℤ)*(Equiv.Perm.sign τ:ℤ)*Ψ (Fin.append I J ∘ finCongr h.symm) := by
  subst N
  simpa using append_antisym Ψ ha I J σ τ

end JohnsonGenerating
end


/-! Development module JohnsonExchange. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

private abbrev ExchangeShape (k m b : ℕ) := (Fin (k-b) ⊕ Fin b) ⊕ (Fin b ⊕ Fin (m-b))

private def exchangeShapeFun {k m b : ℕ} : ExchangeShape k m b → ExchangeShape k m b
  | .inl (.inl x) => .inl (.inl x)
  | .inl (.inr y) => .inr (.inl y)
  | .inr (.inl z) => .inl (.inr z)
  | .inr (.inr w) => .inr (.inr w)

lemma exchangeShape_inv {k m b : ℕ} (x : ExchangeShape k m b) : exchangeShapeFun (exchangeShapeFun x)=x := by
  rcases x with (x|x)|(x|x) <;> rfl

private def exchangeShapePerm (k m b : ℕ) : Equiv.Perm (ExchangeShape k m b) :=
  ⟨exchangeShapeFun,exchangeShapeFun,exchangeShape_inv,exchangeShape_inv⟩

lemma exchangeShape_sign (k m b : ℕ) : Equiv.Perm.sign (exchangeShapePerm k m b)=(-1)^b := by
  classical
  let p:=exchangeShapePerm k m b
  have hp : p^2=1 := by
    ext x
    rw [pow_two]
    exact exchangeShape_inv x
  have hcard : Fintype.card (Function.fixedPoints p)=(k-b)+(m-b) := by
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun x : ExchangeShape k m b=>p x=x)) (by simp [Function.fixedPoints,Function.IsFixedPt])]
    rw [Finset.card_filter]
    simp only [Fintype.sum_sum_type]
    simp [p,exchangeShapePerm,exchangeShapeFun]
  rw [Equiv.Perm.sign_of_pow_two_eq_one hp,hcard]
  have he : Fintype.card (ExchangeShape k m b)=k-b+b+(b+(m-b)) := by simp
  rw [he,show (k-b+b+(b+(m-b))-(k-b+(m-b)))/2=b by omega]

/- Coordinate bijection that preserves X,Y and Z,W as contiguous blocks. -/
private def exchangeEquiv (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) : ExchangeShape k m b ≃ Fin (k+m) :=
  (Equiv.sumCongr (finSumFinEquiv.trans (finCongr (by omega : k-b+b=k)))
    (finSumFinEquiv.trans (finCongr (by omega : b+(m-b)=m)))).trans finSumFinEquiv

private def exchange (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) : Equiv.Perm (Fin (k+m)) :=
  (exchangeEquiv k m b hk hm).permCongr (exchangeShapePerm k m b)

lemma exchange_sign (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) :
    Equiv.Perm.sign (exchange k m b hk hm)=(-1)^b := by
  rw [exchange,Equiv.Perm.sign_permCongr,exchangeShape_sign]
lemma exchange_symm (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) :
    (exchange k m b hk hm).symm=exchange k m b hk hm := by
  apply (exchangeEquiv k m b hk hm).symm.permCongr.injective
  rfl

lemma exchange_base_left (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) (x : Fin (k-b) ⊕ Fin b) :
    (baseVertex k m).val (exchangeEquiv k m b hk hm (Sum.inl x))=true := by
  unfold exchangeEquiv baseVertex
  simp
  have hval := (finSumFinEquiv x : Fin (k-b+b)).isLt
  omega
lemma exchange_base_right (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) (x : Fin b ⊕ Fin (m-b)) :
    (baseVertex k m).val (exchangeEquiv k m b hk hm (Sum.inr x))=false := by
  unfold exchangeEquiv baseVertex
  simp

lemma exchange_distance (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) :
    wordDist (baseVertex k m).val (permVertex (exchange k m b hk hm) (baseVertex k m)).val=b := by
  unfold wordDist
  rw [← Equiv.sum_comp (exchangeEquiv k m b hk hm)]
  simp only [Fintype.sum_sum_type]
  have he (x : ExchangeShape k m b) : exchange k m b hk hm (exchangeEquiv k m b hk hm x)=
      exchangeEquiv k m b hk hm (exchangeShapeFun x) := by simp [exchange,Equiv.permCongr_apply,exchangeShapePerm]
  simp only [permVertex,Equiv.coe_fn_mk,Function.comp_apply,he,exchangeShapeFun]
  simp [exchange_base_left,exchange_base_right,lost]

variable {n d : ℕ} {Y : Type*} [Fintype Y]
lemma realInner_mul_real (F G : Tensor n d Y) (q : ℝ) :
    realInner F (fun w=>(q:ℂ)*G w)=q*realInner F G := by
  unfold realInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp [Complex.mul_re,Complex.mul_im]
  ring

/- The radial Gram entry at an explicit b-exchange is exactly the swap
 expectation multiplied by the permutation sign. -/
theorem exchange_gram {k m d : ℕ} (b : ℕ) (hk : b ≤ k) (hm : b ≤ m)
    (F : Tensor (k+m) d Y)
    (hF : ∀ π : Equiv.Perm (Fin (k+m)), (baseVertex k m).val ∘ π=(baseVertex k m).val → signedAct π F=F) :
    gram (baseVertex k m) F (baseVertex k m) (permVertex (exchange k m b hk hm) (baseVertex k m)) =
      (-1:ℝ)^b*realInner F (fun w=>F (w.1∘exchange k m b hk hm,w.2)) := by
  unfold gram
  rw [orbit_perm _ _ hF,orbit_base _ _ hF]
  unfold signedAct
  rw [exchange_sign,exchange_symm]
  push_cast
  have hc : (-1:ℂ)^b=((-1:ℝ)^b:ℝ) := by push_cast; rfl
  rw [hc,realInner_mul_real]

end JohnsonGenerating
end


/-! Development module FermionTriple. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace JohnsonGenerating

/- Three-copy contraction with the common A word moved to the end of the
 first and third amplitudes. The remaining two groups of free fermion indices
 have lengths k and n-c; L is a spectator group of length k-c. The ordering
 differs from Aquila §8 by an overall sign independent of the free words. -/
private def triple {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (c : ℕ) (hc : c ≤ k) :
    Tensor (k+(k+a-c)) d (Fin (k-c)→Fin d) := fun w=>
  ∑ A : Fin a → Fin d, ∑ B : Fin c → Fin d,
    Ψ (Fin.append (w.1 ∘ Fin.castAdd (k+a-c)) A) *
    Ψ (Fin.append B (w.1 ∘ Fin.natAdd k) ∘ finCongr (by omega : k+a=c+(k+a-c))) *
    star (Ψ (Fin.append (Fin.append B w.2 ∘ finCongr (by omega : k=c+(k-c))) A))

/- Relabeling either free group of the contraction changes only the
 associated fermionic sign. -/
theorem triple_block {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (c : ℕ) (hc : c ≤ k) (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin (k+a-c)))
    (w : (Fin (k+(k+a-c))→Fin d)×(Fin (k-c)→Fin d)) :
    triple Ψ c hc (w.1 ∘ blockPerm σ τ,w.2)=
      (Equiv.Perm.sign σ:ℤ)*(Equiv.Perm.sign τ:ℤ)*triple Ψ c hc w := by
  have hi : (w.1 ∘ blockPerm σ τ) ∘ Fin.castAdd (k+a-c)=(w.1 ∘ Fin.castAdd (k+a-c))∘σ := by
    funext i; simp [Function.comp_apply,block_left]
  have hj : (w.1 ∘ blockPerm σ τ) ∘ Fin.natAdd k=(w.1 ∘ Fin.natAdd k)∘τ := by
    funext i; simp [Function.comp_apply,block_right]
  unfold triple
  simp only [hi,hj,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  have hσ := append_antisym Ψ ha (w.1 ∘ Fin.castAdd (k+a-c)) A σ (1:Equiv.Perm (Fin a))
  have hτ := append_cast_antisym (by omega : c+(k+a-c)=k+a) Ψ ha B (w.1 ∘ Fin.natAdd k) (1:Equiv.Perm (Fin c)) τ
  simp only [Equiv.Perm.coe_one,Function.comp_id,Equiv.Perm.sign_one,Int.cast_one,mul_one,one_mul] at hσ hτ
  norm_num [Units.val_one] at hσ hτ
  rw [hσ,hτ]
  ring

/- The actual physical three-copy tensor obeys the stabilizer hypothesis used
 in the abstract signed Johnson orbit construction. -/
theorem triple_stabilizer {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (c : ℕ) (hc : c ≤ k) (π : Equiv.Perm (Fin (k+(k+a-c))))
    (h : (baseVertex k (k+a-c)).val ∘ π=(baseVertex k (k+a-c)).val) :
    signedAct π (triple Ψ c hc)=triple Ψ c hc := by
  have hst : (baseVertex k (k+a-c)).val ∘ π.symm=(baseVertex k (k+a-c)).val := by
    funext i
    have hh := congrFun h (π.symm i)
    simpa [Function.comp_apply] using hh.symm
  obtain ⟨σ,τ,hπ⟩ := base_stabilizer π.symm hst
  funext w
  unfold signedAct
  rw [hπ,triple_block Ψ ha c hc σ τ]
  have hs : Equiv.Perm.sign π=Equiv.Perm.sign σ*Equiv.Perm.sign τ := by
    have hh := congrArg Equiv.Perm.sign hπ
    rw [Equiv.Perm.sign_symm,block_sign] at hh
    exact hh
  have hsc := congrArg (fun u : ℤˣ=>((u:ℤ):ℂ)) hs
  push_cast at hsc
  rw [← hsc]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1|h1 <;> simp [h1]

/- Physical triple-contraction Gram matrix: positive semidefinite and radial,
 proved for all cuts c and finite orbital dimensions. -/
theorem triple_gram {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (c : ℕ) (hc : c ≤ k) :
    let G := gram (baseVertex k (k+a-c)) (triple Ψ c hc)
    G.PosSemidef ∧ Radial G := by
  dsimp only
  exact ⟨gram_psd _ _,gram_radial _ _ (triple_stabilizer Ψ ha c hc)⟩

end JohnsonGenerating
end


/-! Development module FermionPhysicalWeights. -/
section
open BigOperators Matrix
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace JohnsonGenerating

/- Exact physical swap expectation with the binomial multiplier of Aquila
 equation (8.1). The separately defined nine-word network has the same
 mathematical contraction, but their formal identification is a later step. -/
private noncomputable def physicalM {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
    (hk : k ≤ a) (c b : Fin (k+1)) : ℝ :=
  let F := triple Ψ c.val (Nat.le_of_lt_succ c.isLt)
  let π:=exchange k (k+a-c.val) b.val (Nat.le_of_lt_succ b.isLt) (by have := c.isLt; have := b.isLt; omega)
  (FermionNetworkScale.scale (k+a) k c.val b.val:ℝ)*realInner F (fun w=>F (w.1∘π,w.2))

/- Exact nonnegative coefficient weights for the physical swap expectation
 for every c, at all orbital dimensions and cuts. -/
theorem physical_weights_trace {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (hk : k ≤ a) (c : Fin (k+1)) :
    ∃ u : Fin (k+1)→ℝ, (∀ i,0 ≤ u i) ∧
      (∀ b : Fin (k+1), (((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)/(Fintype.card (Vertex (k+(k+a-c.val)) k):ℝ))*(-1:ℝ)^b.val*(gram (baseVertex k (k+a-c.val)) (triple Ψ c.val (Nat.le_of_lt_succ c.isLt))*A b.val).trace=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) ∧
      (∀ b : Fin (k+1),physicalM Ψ hk c b=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) := by
  let m:=k+a-c.val
  have hc : c.val ≤ k := Nat.le_of_lt_succ c.isLt
  have hm : k ≤ m := by dsimp [m]; omega
  let base := baseVertex k m
  let F := triple Ψ c.val hc
  let G:=gram base F
  let Nc : ℝ := ((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)
  let Nv : ℝ := Fintype.card (Vertex (k+m) k)
  letI : Nonempty (Vertex (k+m) k) := ⟨base⟩
  have hNv : 0 < Nv := by dsimp [Nv]; exact_mod_cast Fintype.card_pos
  have hNc : 0 ≤ Nc := by dsimp [Nc]; positivity
  have hF := triple_stabilizer Ψ ha c.val hc
  have hG := triple_gram Ψ ha c.val hc
  obtain ⟨u,hu,hw⟩ := signed_weights k a c hk G hG.1 (Nc/Nv) (div_nonneg hNc hNv.le)
  refine ⟨u,hu,hw,fun b=>?_⟩
  have hb : b.val ≤ k := Nat.le_of_lt_succ b.isLt
  have hb' : b.val ≤ m := hb.trans hm
  let π := exchange k m b.val hb hb'
  have hd : wordDist base.val (permVertex π base).val=b.val := exchange_distance k m b.val hb hb'
  have ht := trace_valency hm b.val G hG.2 base (permVertex π base) hd
  have hg := exchange_gram b.val hb hb' F hF
  rw [← hw b,ht]
  change physicalM Ψ hk c b = Nc/Nv*(-1:ℝ)^b.val*(Nv*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*gram (baseVertex k m) F (baseVertex k m) (permVertex π (baseVertex k m)))
  rw [hg]
  have hsign : (-1:ℝ)^b.val*(-1:ℝ)^b.val=1 := by rw [← pow_add,show b.val+b.val=2*b.val by omega,pow_mul]; norm_num
  unfold physicalM FermionNetworkScale.scale
  push_cast
  change ((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*realInner F (fun w=>F (w.1∘π,w.2)) = _
  have he : Nc/Nv*(-1:ℝ)^b.val*(Nv*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*((-1:ℝ)^b.val*realInner F (fun w=>F (w.1∘π,w.2)))) =
      Nc*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*realInner F (fun w=>F (w.1∘π,w.2)) := by
    calc
      _ = (Nc/Nv*Nv)*((-1:ℝ)^b.val*(-1:ℝ)^b.val)*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*realInner F (fun w=>F (w.1∘π,w.2)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hNv.ne',hsign,mul_one]
  rw [he]

theorem physical_weights {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (hk : k ≤ a) (c : Fin (k+1)) :
    ∃ u : Fin (k+1)→ℝ, (∀ i,0 ≤ u i) ∧ ∀ b : Fin (k+1), physicalM Ψ hk c b=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ) := by
  obtain ⟨u,hu,_,hw⟩:=physical_weights_trace Ψ ha hk c
  exact ⟨u,hu,hw⟩

end JohnsonGenerating
end


/-! Development module FermionGramMean. -/
section
open BigOperators Matrix
open FermionPauli FermionLastContraction
namespace JohnsonGenerating

variable {n k d : ℕ} {Y : Type*} [Fintype Y]

set_option maxHeartbeats 1000000 in
private noncomputable def orbitSum (base : Vertex n k) (F : Tensor n d Y) : Tensor n d Y := ∑ s : Vertex n k, orbit base F s

set_option maxHeartbeats 1000000 in
lemma realInner_sum_right {J : Type*} [Fintype J] (F : Tensor n d Y) (G : J→Tensor n d Y) :
    realInner F (∑ j,G j)=∑ j,realInner F (G j) := by
  change rInner F (∑ j,G j)=∑ j,rInner F (G j)
  exact rInner_sum_right F G
set_option maxHeartbeats 1000000 in
lemma realInner_sum_left {J : Type*} [Fintype J] (F : J→Tensor n d Y) (G : Tensor n d Y) :
    realInner (∑ j,F j) G=∑ j,realInner (F j) G := by
  change rInner (∑ j,F j) G=∑ j,rInner (F j) G
  exact rInner_sum_left G F

/- Trace against the all-ones matrix is the squared norm of the sum of the
 signed orbit vectors. -/
set_option maxHeartbeats 1000000 in
theorem gram_trace_allOnes (base : Vertex n k) (F : Tensor n d Y) :
    (gram base F*allOnes n k).trace=realInner (orbitSum base F) (orbitSum base F) := by
  unfold orbitSum
  rw [realInner_sum_left]
  simp_rw [realInner_sum_right]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro s _
  change (gram base F * allOnes n k : JMatrix n k) s s = _
  rw [Matrix.mul_apply]
  simp [gram,allOnes]

set_option maxHeartbeats 1000000 in
lemma orbit_overlap (base : Vertex n k) (F Ψ : Tensor n d Y)
    (ha : ∀ π : Equiv.Perm (Fin n),signedAct π Ψ=Ψ) :
    realInner Ψ (orbitSum base F)=(Fintype.card (Vertex n k):ℝ)*realInner Ψ F := by
  unfold orbitSum
  rw [realInner_sum_right]
  have he (s : Vertex n k) : realInner Ψ (orbit base F s)=realInner Ψ F := by
    unfold orbit
    calc
      _ = realInner (signedAct (choosePerm base s) Ψ) (signedAct (choosePerm base s) F) := by rw [ha]
      _ = _ := signedAct_inner _ _ _
  simp_rw [he]
  simp

/- The last-row constant weight bound can use overlap against any unit
 completely antisymmetric tensor; no coset-average enumeration is necessary. -/
set_option maxHeartbeats 1000000 in
theorem gram_mean_bound (base : Vertex n k) (F Ψ : Tensor n d Y)
    (ha : ∀ π : Equiv.Perm (Fin n),signedAct π Ψ=Ψ)
    (hn : ∑ w,‖Ψ w‖^2=1) :
    (Fintype.card (Vertex n k):ℝ)^2*(realInner Ψ F)^2 ≤ (gram base F*allOnes n k).trace := by
  rw [gram_trace_allOnes]
  have h := rInner_cauchy Ψ (orbitSum base F)
  change (realInner Ψ (orbitSum base F))^2 ≤ (∑ w,‖Ψ w‖^2)*(∑ w,‖orbitSum base F w‖^2) at h
  rw [orbit_overlap base F Ψ ha,hn,one_mul,mul_pow] at h
  change _ ≤ rInner (orbitSum base F) (orbitSum base F)
  rw [rInner_self]
  exact h

/- The constant weight is at least N_c times the squared normalized overlap,
 when the trace expansion is scaled by N_c divided by the vertex count. -/
set_option maxHeartbeats 1000000 in
theorem last_weight_from_overlap {k a d : ℕ} {Y : Type*} [Fintype Y]
    (c : Fin (k+1)) (hk : k ≤ a) (base : Vertex (k+(k+a-c.val)) k)
    (F Ψ : Tensor (k+(k+a-c.val)) d Y)
    (ha : ∀ π : Equiv.Perm (Fin (k+(k+a-c.val))),signedAct π Ψ=Ψ)
    (hn : ∑ w,‖Ψ w‖^2=1) (Nc : ℝ) (hNc : 0 ≤ Nc)
    (u : Fin (k+1)→ℝ)
    (hw : ∀ b : Fin (k+1),
       (Nc/(Fintype.card (Vertex (k+(k+a-c.val)) k):ℝ))*(-1:ℝ)^b.val*(gram base F*A b.val).trace=
         ∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) :
    Nc*(realInner Ψ F)^2 ≤ u (Fin.last k) := by
  let C : ℝ := Fintype.card (Vertex (k+(k+a-c.val)) k)
  letI : Nonempty (Vertex (k+(k+a-c.val)) k) := ⟨base⟩
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Fintype.card_pos
  have h1 := gram_mean_bound base F Ψ ha hn
  change C^2*(realInner Ψ F)^2 ≤ _ at h1
  have h2 := constant_weight_identity k a c hk (gram base F) (Nc/C) u hw
  change Nc/C*(gram base F*allOnes _ _).trace =u (Fin.last k)*C at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg hNc hC.le)
  rw [h2] at h3
  apply (mul_le_mul_iff_left₀ hC).mp
  calc
    _ = Nc/C*(C^2*(realInner Ψ F)^2) := by field_simp <;> ring
    _ ≤ _ := h3

end JohnsonGenerating
end


/-! Development module FermionTripleEndpoints. -/
section
open BigOperators Matrix
open OMA.S_fermionic_k_body_purity_slater_maximal FermionPauli FermionComplement
namespace JohnsonGenerating

lemma append_zero_cast {n d : ℕ} (B : Fin 0→Fin d) (J : Fin n→Fin d) :
    Fin.append B J ∘ finCongr (Nat.zero_add n).symm=J := by
  rw [Fin.append_left_nil _ _ rfl]
  funext i
  rfl

/- The zero-th triple contraction is the vectorized reduced density matrix
 times the original state. -/
theorem triple_zero_eq {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
    (w : (Fin (k+(k+a))→Fin d)×(Fin k→Fin d)) :
    triple Ψ 0 (Nat.zero_le k) w=rdm Ψ (w.1 ∘ Fin.castAdd (k+a)) w.2 * Ψ (w.1 ∘ Fin.natAdd k) := by
  unfold triple
  simp_rw [append_zero_cast]
  simp [Fintype.card_fun]
  unfold rdm
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change _ = _
  simp only [starRingEnd_apply]
  ring

theorem triple_zero_norm {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
    (hn : ∑ w,‖Ψ w‖^2=1) :
    (∑ w, ‖triple Ψ 0 (Nat.zero_le k) w‖^2)=purity Ψ := by
  let e := (Fin.appendEquiv (α:=Fin d) k (k+a)).prodCongr (Equiv.refl (Fin k→Fin d))
  have he := Equiv.sum_comp e (fun w : (Fin (k+(k+a))→Fin d)×(Fin k→Fin d)=>‖triple Ψ 0 (Nat.zero_le k) w‖^2)
  change (∑ w : (Fin (k+(k+a))→Fin d)×(Fin k→Fin d), ‖triple Ψ 0 (Nat.zero_le k) w‖^2)=purity Ψ
  rw [← he]
  simp only [triple_zero_eq,Fintype.sum_prod_type,e,Equiv.prodCongr_apply,Fin.appendEquiv_apply,Equiv.refl_apply]
  unfold purity
  apply Finset.sum_congr rfl
  intro I _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L _
  have hI (J : Fin (k+a)→Fin d) : Fin.append I J ∘ Fin.castAdd (k+a)=I := by funext i; simp [Function.comp_apply]
  have hJ (J : Fin (k+a)→Fin d) : Fin.append I J ∘ Fin.natAdd k=J := by funext i; simp [Function.comp_apply]
  change (∑ J : Fin (k+a)→Fin d, ‖rdm Ψ (Fin.append I J ∘ Fin.castAdd (k+a)) L * Ψ (Fin.append I J ∘ Fin.natAdd k)‖^2)=‖rdm Ψ I L‖^2
  simp_rw [hI,hJ,norm_mul,mul_pow,← Finset.mul_sum,hn,mul_one]

lemma gram_trace_norm {n k d : ℕ} {Y : Type*} [Fintype Y] (base : Vertex n k) (F : Tensor n d Y) :
    (gram base F).trace=(Fintype.card (Vertex n k):ℝ)*realInner F F := by
  unfold Matrix.trace
  have he (s : Vertex n k) : (gram base F).diag s=realInner F F := by
    change realInner (orbit base F s) (orbit base F s)=_
    unfold orbit
    exact signedAct_inner _ _ _
  simp_rw [he]
  simp

lemma distance_zero_one (n k : ℕ) : (A 0 : JMatrix n k)=1 := by
  ext s t
  simp [A,Matrix.one_apply,zero_dist_iff]

lemma V_zero (k a : ℕ) (c i : Fin (k+1)) : AquilaGeneral.V k a c i 0=1 := by
  unfold AquilaGeneral.V
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have he : j.val ≠ 0 := by intro h; apply hj; exact Fin.ext h
    simp [hj]
  · simp

/- Any trace-weight expansion for the physical c=0 contraction has total
 first row C² times the trace-one purity at the requisite scaling. -/
theorem first_row_total {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (hn : ∑ w,‖Ψ w‖^2=1)
    (u : Fin (k+1)→ℝ) (h : ∀ b : Fin (k+1),
      (((k+a).choose k:ℝ)^2 / (Fintype.card (Vertex (k+(k+a)) k):ℝ))*(-1:ℝ)^b.val*
      (gram (baseVertex k (k+a)) (triple Ψ 0 (Nat.zero_le k))*A b.val).trace=
        ∑ i,u i*(AquilaGeneral.V k a 0 i b:ℝ)) :
    ((k+a).choose k:ℝ)^2*purity Ψ=∑ i,u i := by
  have H:=h 0
  rw [show (0:Fin (k+1)).val=0 from rfl,pow_zero,mul_one,distance_zero_one,mul_one,gram_trace_norm] at H
  change _ = _ at H
  have hh : realInner (triple Ψ 0 (Nat.zero_le k)) (triple Ψ 0 (Nat.zero_le k))=purity Ψ := by
    change rInner _ _=_
    rw [rInner_self,triple_zero_norm Ψ hn]
  have hcard : (Fintype.card (Vertex (k+(k+a)) k):ℝ)≠0 := by
    letI : Nonempty (Vertex (k+(k+a)) k) := ⟨baseVertex k (k+a)⟩
    exact_mod_cast Fintype.card_pos.ne'
  rw [hh,← mul_assoc,div_mul_cancel₀ _ hcard] at H
  simpa [V_zero] using H

end JohnsonGenerating
end


/-! Development module FermionLastEndpoint. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionPauli FermionLastContraction FermionComplement
namespace JohnsonGenerating

/- The original normalized state embedded in the last contraction's exact
 uncontracted-coordinate type. The third, spectator, word is empty. -/
private def lastEmbed {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) :
    Tensor (k+(k+a-k)) d (Fin (k-k)→Fin d) :=
  fun w=>Ψ (w.1 ∘ finCongr (by omega : k+a=k+(k+a-k)))

lemma lastEmbed_antisymmetric {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (π : Equiv.Perm (Fin (k+(k+a-k)))) : signedAct π (lastEmbed Ψ)=lastEmbed Ψ := by
  let e := finCongr (by omega : k+a=k+(k+a-k))
  let σ := e.symm.permCongr π.symm
  funext w
  have h : (w.1 ∘ π.symm)∘e=(w.1∘e)∘σ := by funext i; simp [σ,Function.comp_apply,Equiv.permCongr_apply]
  unfold signedAct lastEmbed
  change (Equiv.Perm.sign π:ℤ)*Ψ ((w.1 ∘ π.symm)∘e)=Ψ (w.1∘e)
  rw [h,ha σ]
  have hs : Equiv.Perm.sign σ=Equiv.Perm.sign π := by simp [σ,Equiv.Perm.sign_permCongr,Equiv.Perm.sign_symm]
  rw [hs]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hh|hh <;> simp [hh]

/- The actual last triple contraction agrees with the previously audited
 two-copy contraction formula, transported across the natural arithmetic cast. -/
theorem triple_last_eq {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
    (w : (Fin (k+(k+a-k))→Fin d)×(Fin (k-k)→Fin d)) :
    triple Ψ k (le_refl k) w=lastContraction Ψ (w.1∘finCongr (by omega : k+a=k+(k+a-k))) := by
  let e:=finCongr (by omega : k+a=k+(k+a-k))
  have hI : (w.1∘e)∘Fin.castAdd a=w.1∘Fin.castAdd (k+a-k) := by
    funext i; simp [Function.comp_apply,e,Fin.castAdd]
  have hJ (B : Fin k→Fin d) : Fin.append B (w.1∘Fin.natAdd k) ∘ e=
      Fin.append B (w.1∘e∘Fin.natAdd k) := by
    funext i
    refine Fin.addCases (fun x=>?_) (fun x=>?_) i
    · have he : e (Fin.castAdd a x)=Fin.castAdd (k+a-k) x := by apply Fin.ext; rfl
      simp [Function.comp_apply,he]
    · have he : e (Fin.natAdd k x)=Fin.natAdd k (Fin.cast (by omega : a=k+a-k) x) := by apply Fin.ext; rfl
      simp [Function.comp_apply,he]
  have hB (B : Fin k→Fin d) : Fin.append B w.2 ∘ finCongr (by omega : k=k+(k-k))=B := by
    rw [Fin.append_right_nil _ _ (Nat.sub_self k)]
    funext i; rfl
  unfold triple lastContraction
  simp only [hB]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  change Ψ (Fin.append (w.1∘Fin.castAdd (k+a-k)) A)*Ψ (Fin.append B (w.1∘Fin.natAdd k)∘e)*star (Ψ (Fin.append B A)) =
    Ψ (Fin.append ((w.1∘e)∘Fin.castAdd a) A)*Ψ (Fin.append B (w.1∘e∘Fin.natAdd k))*star (Ψ (Fin.append B A))
  rw [hI,hJ]

/- Particle-word transport and the empty spectator preserve normalization. -/
theorem lastEmbed_norm {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
    (hn : ∑ w,‖Ψ w‖^2=1) : (∑ w,‖lastEmbed Ψ w‖^2)=1 := by
  let e0 := finCongr (by omega : k+a=k+(k+a-k))
  let e := Equiv.arrowCongr e0 (Equiv.refl (Fin d))
  have he (w : Fin (k+a)→Fin d) : e w ∘ e0=w := by
    funext i
    change w (e0.symm (e0 i))=w i
    simp
  unfold lastEmbed
  rw [Fintype.sum_prod_type,← Equiv.sum_comp e]
  have hcard : (Finset.univ : Finset (Fin (k-k)→Fin d)).card=1 := by simp
  simp only [Finset.sum_const,hcard,one_nsmul]
  change (∑ w,‖Ψ (e w∘e0)‖^2)=1
  simp_rw [he]
  exact hn

/- Endpoint overlap exactly equals the trace-one purity. -/
theorem lastEmbed_overlap {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) :
    realInner (lastEmbed Ψ) (triple Ψ k (le_refl k))=purity Ψ := by
  let e0 := finCongr (by omega : k+a=k+(k+a-k))
  let e := Equiv.arrowCongr e0 (Equiv.refl (Fin d))
  have he (w : Fin (k+a)→Fin d) : e w ∘ e0=w := by
    funext i
    change w (e0.symm (e0 i))=w i
    simp
  unfold realInner lastEmbed
  simp_rw [triple_last_eq]
  rw [Fintype.sum_prod_type,← Equiv.sum_comp e]
  have hcard : (Finset.univ : Finset (Fin (k-k)→Fin d)).card=1 := by simp
  simp only [Finset.sum_const,hcard,one_nsmul]
  change (∑ w, (star (Ψ (e w∘e0))*lastContraction Ψ (e w∘e0)).re)=purity Ψ
  simp_rw [he]
  exact overlap_last Ψ

end JohnsonGenerating
end


/-! Development module FermionH1Almost. -/
section
open BigOperators Matrix
open OMA.S_fermionic_k_body_purity_slater_maximal FermionPauli FermionComplement
namespace JohnsonGenerating

/- Given the single remaining symmetry of physical swap expectations,
 all spectral and endpoint requirements of Aquila's H1 follow. -/
theorem H1_of_symmetry (hsym : ∀ (k a d : ℕ) (Ψ : (Fin (k+a)→Fin d)→ℂ),
    Antisymmetric Ψ → ∀ (hk : k ≤ a) (c b : Fin (k+1)), physicalM Ψ hk c b=physicalM Ψ hk b c) :
    FermionAquilaReduction.PhysicalHypothesis := by
  intro d k a hk hka hd Ψ ha hn
  let C : ℝ := ((k+a).choose k:ℝ)
  let P : ℝ := C^2*purity Ψ
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Nat.choose_pos (by omega : k ≤ k+a)
  choose u hu htrace hphysical using (fun c : Fin (k+1)=>physical_weights_trace Ψ ha hka c)
  refine ⟨u,hu,?_,?_,?_⟩
  · intro c b
    rw [← hphysical c b,← hphysical b c,hsym k a d Ψ ha hka c b]
  · apply first_row_total Ψ hn (u 0)
    intro b
    have h:=htrace 0 b
    have he : ((k+a).choose k:ℝ)^2*(k.choose (0:Fin (k+1)).val:ℝ)*((k+a).choose (0:Fin (k+1)).val:ℝ)=((k+a).choose k:ℝ)^2 := by simp
    rw [he] at h
    exact h
  · let c := Fin.last k
    let base:=baseVertex k (k+a-c.val)
    let F:=triple Ψ c.val (Nat.le_of_lt_succ c.isLt)
    let ψ := lastEmbed Ψ
    have huLast := last_weight_from_overlap (k:=k) (a:=a) c hka base F ψ (lastEmbed_antisymmetric Ψ ha)
      (lastEmbed_norm Ψ hn) (C^3) (by positivity) (u c) (by
        intro b
        have h:=htrace c b
        have he : ((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)=C^3 := by simp [c,C,pow_succ,mul_assoc]
        rw [he] at h
        exact h)
    change C^3*(realInner (lastEmbed Ψ) (triple Ψ k (le_refl k)))^2 ≤ u (Fin.last k) (Fin.last k) at huLast
    rw [lastEmbed_overlap] at huLast
    change P^2/C ≤ _
    have he : P^2/C=C^3*(purity Ψ)^2 := by dsimp [P]; field_simp <;> ring
    rwa [he]

end JohnsonGenerating
end


/-! Development module FermionNetworkConcat. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionTensorNetwork
namespace FermionNetworkConcat

/- A row of the nine-cell array, split into its three actual coordinate
 blocks. This fixes ordering without changing any amplitudes. -/
private def rowSplit (t : Fin 3→ℕ) : (Σ j : Fin 3,Fin (t j)) ≃ (Fin (t 0)⊕Fin (t 1))⊕Fin (t 2) where
  toFun x := by
    rcases x with ⟨j,i⟩
    revert i
    refine Fin.cases (fun i=>.inl (.inl i)) (fun j=>?_) j
    refine Fin.cases (fun i=>.inl (.inr i)) (fun j=>?_) j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    exact fun i=>.inr i
  invFun x := match x with
    | .inl (.inl i) => ⟨0,i⟩
    | .inl (.inr i) => ⟨1,i⟩
    | .inr i => ⟨2,i⟩
  left_inv x := by rcases x with ⟨j,i⟩; fin_cases j <;> rfl
  right_inv x := by rcases x with (x|x)|x <;> rfl

lemma sum3 (t : Fin 3→ℕ) : (∑ j,t j)=t 0+t 1+t 2 := by simp [Fin.sum_univ_succ]; omega

private def order3 {N : ℕ} (t : Fin 3→ℕ) (h : ∑ j,t j=N) : (Σ j : Fin 3,Fin (t j)) ≃ Fin N :=
  (rowSplit t).trans (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (t 2)))).trans finSumFinEquiv).trans (finCongr ((sum3 t).symm.trans h)))

/- Explicit row/column reading is concatenation of the three cell words.
 The ordering proof is independent of the dimension or tensor amplitudes. -/
theorem order3_concat {N d : ℕ} (t : Fin 3→ℕ) (h : ∑ j,t j=N)
    (f : (Σ j : Fin 3,Fin (t j))→Fin d) :
    f ∘ (order3 t h).symm =
      Fin.append (Fin.append (fun i=>f ⟨0,i⟩) (fun i=>f ⟨1,i⟩)) (fun i=>f ⟨2,i⟩) ∘ finCongr (h.symm.trans (sum3 t)) := by
  funext x
  obtain ⟨z,rfl⟩ := (order3 t h).surjective x
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  obtain ⟨q,rfl⟩ := (rowSplit t).symm.surjective z
  have he : order3 t h ((rowSplit t).symm q) =
      finCongr ((sum3 t).symm.trans h) (finSumFinEquiv ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (t 2)))) q)) := by
    unfold order3
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  simp only [Function.comp_apply,he]
  rcases q with (i|i)|i <;> simp [rowSplit,Function.comp_apply]

/- The same array summand with row and column words read in explicit
 concatenation order. This is the bridge for expanding a swap expectation. -/
theorem networkTerm_explicit {N d : ℕ} (Ψ : (Fin N→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N) (w : Cell s→Fin d) :
    networkTerm Ψ s hs h w =
      ∏ i, paired Ψ (order3 (s i) (h i)) (rowWord w i) (colWord hs w i) := by
  unfold networkTerm
  apply Finset.prod_congr rfl
  intro i _
  exact paired_indep Ψ ha _ _ _ _

end FermionNetworkConcat
end


/-! Development module FermionNineData. -/
section
open BigOperators
open FermionTensorNetwork JohnsonGenerating
namespace FermionNineData

private abbrev W (n d : ℕ) := Fin n → Fin d

/- Same 3×3 array as FermionTensorNetwork.lengths, with the complementary
 lengths expressed directly in the original k,a,c,b parameters. -/
private def sh (k a c b : ℕ) : Shape := ![![k-b,b,a],![b,k+a-c-b,c],![a,c,k-c]]
lemma sh_eq (k a c b : ℕ) : sh k a c b=lengths (k+a) k c b := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [sh,lengths] <;> omega
lemma sh_symmetric (k a c b : ℕ) : SymmetricShape (sh k a c b) := by
  rw [sh_eq]; exact lengths_symmetric _ _ _ _
lemma sh_size (k a c b : ℕ) (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k) : RowSize (sh k a c b) (k+a) := by
  rw [sh_eq]; exact lengths_size _ _ _ _ (by omega) hc hb

/- Currying a function on a dependent sum. -/
private def sigmaFun {ι : Type*} (A : ι→Type*) (D : Type*) : ((Σ i,A i)→D) ≃ (∀ i,A i→D) where
  toFun f i x := f ⟨i,x⟩
  invFun f x := f x.1 x.2
  left_inv f := by funext x; cases x; rfl
  right_inv f := rfl

/- Extract the three coordinates of a dependent family; the inverse uses
 the two successive finite eliminators rather than any choice of enumeration. -/
private def piThree (A : Fin 3→Type*) : (∀ j,A j) ≃ (A 0×A 1)×A 2 where
  toFun f := ((f 0,f 1),f 2)
  invFun w := by
    intro j
    refine Fin.cases w.1.1 (fun i=>?_) j
    refine Fin.cases w.1.2 (fun j=>?_) i
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    exact w.2
  left_inv f := by funext j; fin_cases j <;> rfl
  right_inv w := by rcases w with ⟨⟨a,b⟩,c⟩; rfl

private abbrev RowWords (s : Shape) (i : Fin 3) (d : ℕ) := (W (s i 0) d × W (s i 1) d) × W (s i 2) d
private abbrev CellWords (s : Shape) (d : ℕ) := (RowWords s 0 d × RowWords s 1 d) × RowWords s 2 d

private def rowWordsEquiv (s : Shape) (i : Fin 3) (d : ℕ) : (Row s i→Fin d) ≃ RowWords s i d :=
  (sigmaFun (fun j=>Fin (s i j)) (Fin d)).trans (piThree (fun j=>W (s i j) d))

private def cellWordsEquiv (s : Shape) (d : ℕ) : (Cell s→Fin d) ≃ CellWords s d :=
  ((sigmaFun (Row s) (Fin d)).trans (Equiv.piCongrRight (fun i=>rowWordsEquiv s i d))).trans (piThree (fun i=>RowWords s i d))

/- X,Y,A / Z,W,B / A',B',L. -/
private abbrev Nine (k a c b d : ℕ) := CellWords (sh k a c b) d

/- Independent free words and the two contraction pairs, arranged in the
 exact order required by expansion of a product of two double sums. -/
private abbrev Expanded (k a c b d : ℕ) :=
  (((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d))×W (k-c) d)×(W a d×W c d)×(W a d×W c d)

/- Pure product-coordinate permutation from nine cells to the four free
 blocks, spectator, and two pairs of contracted words. -/
private def expandEquiv (k a c b d : ℕ) : Nine k a c b d ≃ Expanded k a c b d where
  toFun w := (((w.1.1.1,w.1.2.1),w.2.2),(w.1.1.2,w.1.2.2),(w.2.1.1,w.2.1.2))
  invFun w := (((w.1.1.1,w.2.1.1),(w.1.1.2,w.2.1.2)),(w.2.2,w.1.2))
  left_inv w := by rcases w with ⟨⟨⟨⟨x,y⟩,A⟩,⟨⟨z,v⟩,B⟩⟩,⟨⟨A',B'⟩,l⟩⟩; rfl
  right_inv w := by rcases w with ⟨⟨⟨⟨x,y⟩,⟨z,v⟩⟩,l⟩,⟨A,B⟩,⟨A',B'⟩⟩; rfl

/- The 4-block assignment assembled into a word on the original k+m
 coordinate space. -/
private def freeEquiv (k a c b d : ℕ) (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k) :
    ((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d)) ≃ W (k+(k+a-c)) d :=
  let m := k+a-c
  let e := exchangeEquiv k m b hb (by dsimp [m]; omega)
  let f := (Equiv.sumArrowEquivProdArrow (Fin (k-b)⊕Fin b) (Fin b⊕Fin (m-b)) (Fin d)).trans
      ((Equiv.sumArrowEquivProdArrow (Fin (k-b)) (Fin b) (Fin d)).prodCongr
        (Equiv.sumArrowEquivProdArrow (Fin b) (Fin (m-b)) (Fin d)))
  f.symm.trans (Equiv.arrowCongr e (Equiv.refl (Fin d)))

lemma sumElim_append {x y d : ℕ} (A : W x d) (B : W y d) (i : Fin (x+y)) :
    Sum.elim A B (finSumFinEquiv.symm i)=Fin.append A B i := by
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i <;> simp

lemma free_left {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (w : ((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d))) :
    (freeEquiv k a c b d hk hc hb w) ∘ Fin.castAdd (k+a-c)=
      Fin.append w.1.1 w.1.2 ∘ finCongr (by omega : k=k-b+b) := by
  funext i
  unfold freeEquiv exchangeEquiv
  simp [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.sumArrowEquivProdArrow]
  exact sumElim_append _ _ _

lemma free_right {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (w : ((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d))) :
    (freeEquiv k a c b d hk hc hb w) ∘ Fin.natAdd k=
      Fin.append w.2.1 w.2.2 ∘ finCongr (by omega : k+a-c=b+(k+a-c-b)) := by
  funext i
  unfold freeEquiv exchangeEquiv
  simp [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.sumArrowEquivProdArrow]
  exact sumElim_append _ _ _

lemma free_exchange {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (w : ((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d))) :
    freeEquiv k a c b d hk hc hb w ∘ exchange k (k+a-c) b hb (by omega) =
      freeEquiv k a c b d hk hc hb ((w.1.1,w.2.1),(w.1.2,w.2.2)) := by
  funext i
  obtain ⟨x,rfl⟩ := (exchangeEquiv k (k+a-c) b hb (by omega)).surjective i
  rw [Function.comp_apply]
  have he : exchange k (k+a-c) b hb (by omega) (exchangeEquiv k (k+a-c) b hb (by omega) x)=
      exchangeEquiv k (k+a-c) b hb (by omega) (exchangeShapeFun x) := by simp [exchange,Equiv.permCongr_apply,exchangeShapePerm]
  rw [he]
  rcases x with (x|x)|(x|x) <;> simp [freeEquiv,exchangeShapeFun,Equiv.arrowCongr_apply,Equiv.sumArrowEquivProdArrow]

end FermionNineData

end


/-! Development module FermionNetworkWords. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionTensorNetwork FermionNetworkConcat
namespace FermionNetworkWords

/- Concatenation of three words into a fixed total coordinate length. -/
private def concat3 {x y z N d : ℕ} (h : x+y+z=N) (X : Fin x→Fin d) (Y : Fin y→Fin d) (Z : Fin z→Fin d) : Fin N→Fin d :=
  Fin.append (Fin.append X Y) Z ∘ finCongr h.symm

/- Concatenating two words at a cast total length and then the third agrees
 with direct three-block concatenation. -/
lemma concat3_left {x y z p N d : ℕ} (hxy : x+y=p) (hN : p+z=N)
    (X : Fin x→Fin d) (Y : Fin y→Fin d) (Z : Fin z→Fin d) :
    Fin.append (Fin.append X Y ∘ finCongr hxy.symm) Z ∘ finCongr hN.symm =
      concat3 (by omega : x+y+z=N) X Y Z := by
  unfold concat3
  change Fin.append (Fin.append X Y ∘ Fin.cast hxy.symm) Z ∘ Fin.cast hN.symm = _
  rw [Fin.append_cast_left]
  funext i
  rfl

lemma concat3_right {x y z p N d : ℕ} (hyz : y+z=p) (hN : x+p=N)
    (X : Fin x→Fin d) (Y : Fin y→Fin d) (Z : Fin z→Fin d) :
    Fin.append X (Fin.append Y Z ∘ finCongr hyz.symm) ∘ finCongr hN.symm =
      concat3 (by omega : x+y+z=N) X Y Z := by
  unfold concat3
  change Fin.append X (Fin.append Y Z ∘ Fin.cast hyz.symm) ∘ Fin.cast hN.symm = _
  rw [Fin.append_cast_right,Fin.append_assoc]
  funext i
  rfl

/- Construct row reading order with positions permuted by π beforehand. -/
private def orderPerm {N : ℕ} (t : Fin 3→ℕ) (h : ∑ j,t j=N) (π : Equiv.Perm (Fin 3)) :
    (Σ j : Fin 3,Fin (t j)) ≃ Fin N :=
  (Equiv.sigmaCongrLeft (β:=fun j : Fin 3=>Fin (t j)) π).symm.trans
    (order3 (t ∘ π) ((Equiv.sum_comp π t).trans h))

lemma permOrder_length {N : ℕ} (t : Fin 3→ℕ) (h : ∑ j,t j=N) (π : Equiv.Perm (Fin 3)) :
    t (π 0)+t (π 1)+t (π 2)=N := by
  rw [← Fin.sum_univ_three (fun j=>t (π j)),Equiv.sum_comp π t,h]

lemma orderPerm_concat {N d : ℕ} (t : Fin 3→ℕ) (h : ∑ j,t j=N) (π : Equiv.Perm (Fin 3))
    (f : (Σ j : Fin 3,Fin (t j))→Fin d) :
    f ∘ (orderPerm t h π).symm =
      concat3 (permOrder_length t h π) (fun i=>f ⟨π 0,i⟩) (fun i=>f ⟨π 1,i⟩) (fun i=>f ⟨π 2,i⟩) := by
  let r := Equiv.sigmaCongrLeft (β:=fun j : Fin 3=>Fin (t j)) π
  have hh := order3_concat (t ∘ π) ((Equiv.sum_comp π t).trans h) (f ∘ r)
  exact hh

/- Read paired amplitudes in any shared order of their three cell words;
 antisymmetric signs cancel by the earlier order-independence lemma. -/
theorem paired_concat_perm {N d : ℕ} (Ψ : (Fin N→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (t : Fin 3→ℕ) (h : ∑ j,t j=N) (e : (Σ j : Fin 3,Fin (t j)) ≃ Fin N)
    (π : Equiv.Perm (Fin 3)) (f g : (Σ j : Fin 3,Fin (t j))→Fin d) :
    paired Ψ e f g =
      Ψ (concat3 (permOrder_length t h π) (fun i=>f ⟨π 0,i⟩) (fun i=>f ⟨π 1,i⟩) (fun i=>f ⟨π 2,i⟩))*
      star (Ψ (concat3 (permOrder_length t h π) (fun i=>g ⟨π 0,i⟩) (fun i=>g ⟨π 1,i⟩) (fun i=>g ⟨π 2,i⟩))) := by
  rw [paired_indep Ψ ha e (orderPerm t h π)]
  unfold paired
  rw [orderPerm_concat,orderPerm_concat]

/- Second row ordering B,Z,W and third row ordering B',L,A'. -/
private def π1 : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
private def π2 : Equiv.Perm (Fin 3) := π1.symm
@[simp] lemma π1_zero : π1 0=2 := by decide
@[simp] lemma π1_one : π1 1=0 := by decide
@[simp] lemma π1_two : π1 2=1 := by decide
@[simp] lemma π2_zero : π2 0=1 := by decide
@[simp] lemma π2_one : π2 1=2 := by decide
@[simp] lemma π2_two : π2 2=0 := by decide

end FermionNetworkWords
end


/-! Development module FermionNetworkExpansion. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionTensorNetwork FermionNetworkWords FermionNineData
namespace FermionNetworkExpansion

/- Product of the six amplitudes in the explicit nine-cell expansion. Each
 row/column pair uses the same reordered positions; no unaccounted sign. -/
private def termNine {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : Nine k a c b d) : ℂ :=
  let X : W (k-b) d := w.1.1.1.1
  let Y : W b d := w.1.1.1.2
  let A : W a d := w.1.1.2
  let Z : W b d := w.1.2.1.1
  let V : W (k+a-c-b) d := w.1.2.1.2
  let B : W c d := w.1.2.2
  let A' : W a d := w.2.1.1
  let B' : W c d := w.2.1.2
  let L : W (k-c) d := w.2.2
  (Ψ (concat3 (by omega) X Y A)*star (Ψ (concat3 (by omega) X Z A')))*
  (Ψ (concat3 (by omega) B Z V)*star (Ψ (concat3 (by omega) B' Y V)))*
  (Ψ (concat3 (by omega) B' L A')*star (Ψ (concat3 (by omega) B L A)))

/- Reading the physical nine-cell network with the shared permutations
 (0,1,2), (2,0,1), (1,2,0) gives the six independent concatenated amplitudes. -/
theorem term_expanded {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (w : Cell (sh k a c b)→Fin d) :
    networkTerm Ψ (sh k a c b) (sh_symmetric k a c b) (sh_size k a c b hk hc hb) w=
    termNine hk hc hb Ψ (cellWordsEquiv (sh k a c b) d w) := by
  let s:=sh k a c b
  let hs:=sh_symmetric k a c b
  let h:=sh_size k a c b hk hc hb
  change networkTerm Ψ s hs h w=_
  unfold networkTerm
  rw [Fin.prod_univ_three]
  rw [paired_concat_perm Ψ ha (s 0) (h 0) (rowOrder h 0) (1:Equiv.Perm (Fin 3))]
  rw [paired_concat_perm Ψ ha (s 1) (h 1) (rowOrder h 1) π1]
  rw [paired_concat_perm Ψ ha (s 2) (h 2) (rowOrder h 2) π2]
  simp only [Equiv.Perm.one_apply,π1_zero,π1_one,π1_two,π2_zero,π2_one,π2_two]
  rfl

/- Reindex every cell independently into the nine-word product. -/
theorem network_expanded {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ) :
    network Ψ (sh k a c b) (sh_symmetric k a c b) (sh_size k a c b hk hc hb) =
      ∑ w : Nine k a c b d, termNine hk hc hb Ψ w := by
  unfold network
  rw [← Equiv.sum_comp (cellWordsEquiv (sh k a c b) d).symm]
  apply Finset.sum_congr rfl
  intro w _
  rw [term_expanded hk hc hb Ψ ha,Equiv.apply_symm_apply]

end FermionNetworkExpansion
end


/-! Development module FermionTripleExpansion. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionNineData FermionNetworkWords FermionTensorNetwork FermionNetworkExpansion JohnsonGenerating
namespace FermionTripleExpansion

private abbrev FreeData (k a c b d : ℕ) := ((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d))

private noncomputable def expandedTriple {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : FreeData k a c b d) (L : W (k-c) d) : ℂ :=
  ∑ A : W a d, ∑ B : W c d,
    Ψ (concat3 (by omega) w.1.1 w.1.2 A)*Ψ (concat3 (by omega) B w.2.1 w.2.2)*
      star (Ψ (concat3 (by omega) B L A))

/- In the four explicit free blocks X,Y,Z,W, the physical contraction is
 the sum of three concatenated amplitudes, exactly the row factors of the
 nine-cell expansion. -/
theorem triple_concat {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : FreeData k a c b d) (L : W (k-c) d) :
    triple Ψ c hc (freeEquiv k a c b d hk hc hb w,L)=expandedTriple hk hc hb Ψ w L := by
  unfold triple expandedTriple
  simp only [Prod.fst,Prod.snd,free_left,free_right]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  have h1 := concat3_left (by omega : k-b+b=k) (rfl : k+a=k+a) w.1.1 w.1.2 A
  have h2 := concat3_right (by omega : b+(k+a-c-b)=k+a-c) (by omega : c+(k+a-c)=k+a) B w.2.1 w.2.2
  have h3 := concat3_left (by omega : c+(k-c)=k) (rfl : k+a=k+a) B L A
  rw [← h1,← h2,← h3]
  rfl

/- The physical swap expectation reindexed by the four free blocks. -/
theorem swap_expansion {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) :
    realInner (triple Ψ c hc) (fun w=>triple Ψ c hc (w.1∘exchange k (k+a-c) b hb (by omega),w.2)) =
      ∑ w : FreeData k a c b d, ∑ L : W (k-c) d,
        (expandedTriple hk hc hb Ψ w L * star (expandedTriple hk hc hb Ψ ((w.1.1,w.2.1),(w.1.2,w.2.2)) L)).re := by
  let e := (freeEquiv k a c b d hk hc hb).prodCongr (Equiv.refl (W (k-c) d))
  unfold realInner
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro L _
  change (star (triple Ψ c hc (freeEquiv k a c b d hk hc hb w,L)) * triple Ψ c hc ((freeEquiv k a c b d hk hc hb w)∘exchange k (k+a-c) b hb (by omega),L)).re = _
  rw [free_exchange hk hc hb,triple_concat hk hc hb,triple_concat hk hc hb]
  simp [Complex.mul_re]

/- Exact identification of the physical swap expectation with the real
 part of the symmetric nine-word tensor network. -/
theorem swap_equals_network {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ) :
    realInner (triple Ψ c hc) (fun w=>triple Ψ c hc (w.1∘exchange k (k+a-c) b hb (by omega),w.2)) =
      (network Ψ (sh k a c b) (sh_symmetric k a c b) (sh_size k a c b hk hc hb)).re := by
  rw [swap_expansion hk hc hb,network_expanded hk hc hb Ψ ha]
  rw [← Equiv.sum_comp (expandEquiv k a c b d).symm,Complex.re_sum]
  unfold expandedTriple
  simp_rw [star_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,Fintype.sum_prod_type]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  simp only [termNine,expandEquiv,Equiv.coe_fn_symm_mk,star_mul,star_star]
  congr 1
  ring

end FermionTripleExpansion
end


/-! Development module FermionH1. -/
section
open OMA.S_fermionic_k_body_purity_slater_maximal JohnsonGenerating FermionTensorNetwork FermionNineData FermionTripleExpansion
namespace FermionH1

/- The physical scaled swap expectation is exactly the scaled nine-word
 contraction, whose symmetry was already independently verified. -/
theorem physicalM_eq_networkM {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (hk : k ≤ a) (c b : Fin (k+1)) :
    physicalM Ψ hk c b = FermionNetworkScale.M Ψ k c.val b.val (by omega)
      (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ b.isLt) := by
  have hc : c.val ≤ k := Nat.le_of_lt_succ c.isLt
  have hb : b.val ≤ k := Nat.le_of_lt_succ b.isLt
  unfold physicalM FermionNetworkScale.M
  dsimp only
  rw [swap_equals_network hk hc hb Ψ ha]
  have hh := network_shape_congr Ψ (sh k a c.val b.val) (lengths (k+a) k c.val b.val)
      (sh_symmetric k a c.val b.val) (lengths_symmetric (k+a) k c.val b.val)
      (sh_size k a c.val b.val hk hc hb) (lengths_size (k+a) k c.val b.val (by omega) hc hb)
      (sh_eq k a c.val b.val)
  rw [hh]

/- Complete exact physical three-copy contraction reduction (H1), all sizes
 and orbital dimensions. No arithmetic certificate hypothesis is used here. -/
theorem H1_proof : FermionAquilaReduction.PhysicalHypothesis := by
  apply H1_of_symmetry
  intro k a d Ψ ha hk c b
  rw [physicalM_eq_networkM Ψ ha hk c b,physicalM_eq_networkM Ψ ha hk b c]
  exact FermionNetworkScale.contraction_matrix_symmetry Ψ ha k c.val b.val (by omega)
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ b.isLt)

end FermionH1
end


/-! Development module AquilaDense. -/
section
open BigOperators
namespace AquilaDense

/- Dense integer coefficient lists, in ascending degree. All operations are
 structurally recursive, enabling exact kernel reduction of finite arithmetic
 certificates without a native-code oracle. -/
private abbrev P := List ℤ

private def eval (x : ℤ) : P → ℤ
  | [] => 0
  | a::p => a+x*eval x p

private def add : P → P → P
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::add p q

private def scale (a : ℤ) (p : P) : P := p.map (a*·)
private def neg (p : P) : P := scale (-1) p

private def mul : P → P → P
  | [], _ => []
  | a::p, q => add (scale a q) (0::mul p q)

private def sumP : List P → P
  | [] => []
  | a::p => add a (sumP p)

lemma eval_add (x : ℤ) (p q : P) : eval x (add p q)=eval x p+eval x q := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add,eval]
    | cons b q => simp [add,eval,ih]; ring
lemma eval_scale (x a : ℤ) (p : P) : eval x (scale a p)=a*eval x p := by
  induction p with
  | nil => simp [scale,eval]
  | cons b p ih => simp [scale,eval] at *; rw [ih]; ring
lemma eval_neg (x : ℤ) (p : P) : eval x (neg p)= -eval x p := by simp [neg,eval_scale]
lemma eval_mul (x : ℤ) (p q : P) : eval x (mul p q)=eval x p*eval x q := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih => simp [mul,eval_add,eval_scale,eval,ih]; ring
lemma eval_sumP (x : ℤ) (ps : List P) : eval x (sumP ps)=(ps.map (eval x)).sum := by
  induction ps with
  | nil => simp [sumP,eval]
  | cons p ps ih => simp [sumP,eval_add,ih]
lemma eval_sum_range (x : ℤ) (n : ℕ) (f : ℕ→P) : eval x (sumP ((List.range n).map f))=∑ i ∈ Finset.range n,eval x (f i) := by
  rw [eval_sumP,List.map_map]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]; simp

/- Exact nonnegative coefficient check, executable by kernel decide. -/
private def good (p : P) : Bool := p.all (fun a=>decide (0 ≤ a))
lemma eval_nonneg (x : ℤ) (hx : 0 ≤ x) (p : P) (h : good p=true) : 0 ≤ eval x p := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    have hh : 0 ≤ a ∧ good p=true := by simpa [good] using h
    exact add_nonneg hh.1 (mul_nonneg hx (ih hh.2))
lemma eval_pos (x : ℤ) (hx : 0 ≤ x) (p : P) (hg : good p=true) (hp : 0 < p.headD 0) : 0 < eval x p := by
  cases p with
  | nil => simp at hp
  | cons a p =>
    have hh0 : 0 ≤ a ∧ good p=true := by simpa [good] using hg
    have hh : good p=true := hh0.2
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg hx (eval_nonneg x hx p hh))

/- Falling factorial as an integer polynomial in x+offset. -/
private def fall (off : ℕ) : ℕ→P
  | 0 => [1]
  | r+1 => mul (fall off r) [(off:ℤ)-(r:ℤ),1]
lemma eval_fall (x : ℤ) (off r : ℕ) : eval x (fall off r)=∏ j ∈ Finset.range r,(x+(off:ℤ)-(j:ℤ)) := by
  induction r with
  | zero => simp [fall,eval]
  | succ r ih => rw [fall,eval_mul,ih,Finset.prod_range_succ]; simp only [eval,mul_zero,add_zero,mul_one]; ring

lemma eval_fall_choose (x off r : ℕ) : eval x (fall off r)=(r.factorial:ℤ)*((x+off).choose r:ℤ) := by
  rw [eval_fall]
  by_cases hr : r  ≤  x+off
  · have he : (∏ j ∈ Finset.range r,((x:ℤ)+(off:ℤ)-(j:ℤ))) = ((x+off).descFactorial r:ℤ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i hi
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega),Nat.cast_add]
    rw [he,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  · rw [Nat.choose_eq_zero_of_lt (by omega : x+off < r),Nat.cast_zero,mul_zero]
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : x+off < r))
    push_cast
    ring

/- k! times V, as an integer polynomial in the gap x=a-k. -/
private def vScaled (k c i b : ℕ) : P :=
  sumP ((List.range (k+1)).map fun r=> if r ≤ b then
    scale ((k.factorial/r.factorial:ℕ)*(-1:ℤ)^r*(i.choose r:ℤ)*((k-i).choose (b-r):ℤ))
      (fall (k-c+i) r) else [])

lemma vScaled_eval (k x : ℕ) (c i b : Fin (k+1)) :
    eval x (vScaled k c.val i.val b.val)=(k.factorial:ℤ)*AquilaGeneral.V k (k+x) c i b := by
  unfold vScaled AquilaGeneral.V
  rw [eval_sum_range]
  let f (r : ℕ) : ℤ := if r ≤ b.val then (-1:ℤ)^r*(i.val.choose r:ℤ)*((k+x-c.val+i.val).choose r:ℤ)*((k-i.val).choose (b.val-r):ℤ) else 0
  change _ = (k.factorial:ℤ)*(∑ r : Fin (k+1), f r.val)
  rw [Fin.sum_univ_eq_sum_range f,Finset.mul_sum]
  unfold f
  apply Finset.sum_congr rfl
  intro r hr
  have hrk : r ≤ k := by simpa using Finset.mem_range.mp hr
  split_ifs with h
  · rw [eval_scale,eval_fall_choose]
    have hc:=c.isLt
    rw [show x+(k-c.val+i.val)=k+x-c.val+i.val by omega]
    have hf : ((k.factorial/r.factorial:ℕ):ℤ)*(r.factorial:ℤ)=(k.factorial:ℤ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hrk)
    calc
      _ = (((k.factorial/r.factorial:ℕ):ℤ)*(r.factorial:ℤ))*((-1:ℤ)^r*(i.val.choose r:ℤ)*((k+x-c.val+i.val).choose r:ℤ)*((k-i.val).choose (b.val-r):ℤ)) := by ring
      _ = _ := by rw [hf]
  · simp [eval]

end AquilaDense
end


/-! Development module AquilaDenseCert. -/
section
open BigOperators
namespace AquilaDense

/- Data for c,b≥1. Reflect the strictly upper triangle with a minus sign. -/
private def freeSkew (t : ℕ→ℕ→P) (c b : ℕ) : P :=
  if c < b then t c b else if b < c then neg (t b c) else []
lemma eval_freeSkew (x : ℤ) (t : ℕ→ℕ→P) (c b : ℕ) :
    eval x (freeSkew t c b)= -eval x (freeSkew t b c) := by
  unfold freeSkew
  by_cases h : c < b
  · simp [h,not_lt_of_ge h.le,eval_neg]
  · by_cases h' : b < c
    · simp [h,h',eval_neg]
    · simp [h,h',eval]

/- Global k! scaling clears every polynomial-binomial denominator. -/
private def Dpoly (k : ℕ) (d : P) : P := scale (k.factorial:ℤ) d

/- Row/column-zero coefficients, using Aquila's equation (8.6) in
 integer-scaled polynomial form. -/
private def Lzero (k : ℕ) (d : P) (t : ℕ→ℕ→P) (c : ℕ) : P :=
  add (if c=k then Dpoly k d else [])
    (neg (sumP ((List.range (k+1)).map fun b=>if b=0 then [] else mul (freeSkew t c b) (vScaled k c c b))))

private def Lpoly (k : ℕ) (d : P) (t : ℕ→ℕ→P) (c b : ℕ) : P :=
  if c=0 then if b=0 then [] else neg (Lzero k d t b)
  else if b=0 then Lzero k d t c
  else scale (k.factorial:ℤ) (freeSkew t c b)

lemma eval_Lpoly_skew (x : ℤ) (k : ℕ) (d : P) (t : ℕ→ℕ→P) (c b : ℕ) :
    eval x (Lpoly k d t c b)= -eval x (Lpoly k d t b c) := by
  unfold Lpoly
  by_cases hc : c=0 <;> by_cases hb : b=0
  · simp [hc,hb,eval]
  · simp [hc,hb,eval_neg]
  · simp [hc,hb,eval_neg]
  · simp only [hc,hb,if_false,eval_scale]
    rw [eval_freeSkew x t c b]
    ring

/- k! times the coefficient R, as a dense integer polynomial. -/
private def Rpoly (k : ℕ) (d : P) (t : ℕ→ℕ→P) (c i : ℕ) : P :=
  add (scale ((k.factorial:ℤ)*((if c=0 then 1 else 0)-(if c=k ∧ i=k then 1 else 0))) (Dpoly k d))
      (sumP ((List.range (k+1)).map fun b=>mul (Lpoly k d t c b) (vScaled k c i b)))

lemma eval_Rpoly (k x : ℕ) (d : P) (t : ℕ→ℕ→P) (c i : Fin (k+1)) :
    eval x (Rpoly k d t c.val i.val)=(k.factorial:ℤ)*
      AquilaGeneral.R k (k+x) (eval x (Dpoly k d)) (fun c b=>eval x (Lpoly k d t c.val b.val)) c i := by
  unfold Rpoly AquilaGeneral.R
  rw [eval_add,eval_scale,eval_sum_range]
  rw [mul_add,Finset.mul_sum]
  have he0 : (c.val=0)↔c=0 := ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  have hec : c.val=k ↔ c=Fin.last k := ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  have hei : i.val=k ↔ i=Fin.last k := ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  simp only [he0,hec,hei]
  congr 1
  · ring
  · let f (b : Fin (k+1)) := (k.factorial:ℤ)*(eval x (Lpoly k d t c.val b.val)*AquilaGeneral.V k (k+x) c i b)
    change (∑ b ∈ Finset.range (k+1), eval x (mul (Lpoly k d t c.val b) (vScaled k c.val i.val b)))=∑ b : Fin (k+1), f b
    rw [← Fin.sum_univ_eq_sum_range (fun b=>eval x (mul (Lpoly k d t c.val b) (vScaled k c.val i.val b))) (n:=k+1)]
    apply Finset.sum_congr rfl
    intro b _
    rw [eval_mul,vScaled_eval]
    unfold f
    ring

/- Any finite, kernel-checked nonnegative coefficient array yields an
 exact certificate over all integer gap values. -/
theorem all_certificates (k : ℕ) (d : P) (t : ℕ→ℕ→P)
    (hd : good d=true) (hp : 0 < d.headD 0)
    (hR : ∀ c i : Fin (k+1),good (Rpoly k d t c.val i.val)=true) :
    ∀ a : ℕ, k ≤ a → ∃ D : ℤ, ∃ L : Fin (k+1)→Fin (k+1)→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R k a D L c i) := by
  intro a ha
  let x:=a-k
  have hka : k+x=a := by dsimp [x]; omega
  refine ⟨eval x (Dpoly k d),fun c b=>eval x (Lpoly k d t c.val b.val),?_,?_,?_⟩
  · unfold Dpoly
    rw [eval_scale]
    exact mul_pos (by exact_mod_cast Nat.factorial_pos k) (eval_pos x (by positivity) d hd hp)
  · intro c b
    exact eval_Lpoly_skew x k d t c.val b.val
  · intro c i
    have hh := eval_nonneg (x:ℤ) (by positivity) _ (hR c i)
    rw [eval_Rpoly,hka] at hh
    exact nonneg_of_mul_nonneg_right hh (by exact_mod_cast Nat.factorial_pos k)

end AquilaDense
end


/-! Development module AquilaCut2. -/
section
open AquilaDense
namespace AquilaCut2

/- Exact polynomial coefficients from Aquila §8, ancillary cut2.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [6,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[]],[[],[],[1]],[[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 3).all fun c => (List.range 3).all fun i => good (Rpoly 2 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 3) : good (Rpoly 2 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 2 ≤ a → ∃ D : ℤ, ∃ L : Fin 3→Fin 3→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 2 a D L c i) :=
  all_certificates 2 d upper (by decide) (by decide) row_good

end AquilaCut2
end


/-! Development module AquilaCut3. -/
section
open AquilaDense
namespace AquilaCut3

/- Exact polynomial coefficients from Aquila §8, ancillary cut3.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [1624391200,1587831600,422558400,33196902]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[],[]],[[],[],[17209068,25856764,5532817],[62059400,37089488]],[[],[],[],[-87404440,-22131268]],[[],[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 4).all fun c => (List.range 4).all fun i => good (Rpoly 3 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 4) : good (Rpoly 3 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 3 ≤ a → ∃ D : ℤ, ∃ L : Fin 4→Fin 4→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 3 a D L c i) :=
  all_certificates 3 d upper (by decide) (by decide) row_good

end AquilaCut3
end


/-! Development module AquilaCut4. -/
section
open AquilaDense
namespace AquilaCut4

/- Exact polynomial coefficients from Aquila §8, ancillary cut4.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [12156069000,9165612000,2094126300,145297020,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[],[],[]],[[],[],[80280660,42222390,12108085,0],[25154823,33667290,0],[86275830,69019200]],[[],[],[],[-2210328,-24216170,0],[-170125440,0]],[[],[],[],[],[217945530,0]],[[],[],[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 5).all fun c => (List.range 5).all fun i => good (Rpoly 4 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 5) : good (Rpoly 4 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 4 ≤ a → ∃ D : ℤ, ∃ L : Fin 5→Fin 5→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 4 a D L c i) :=
  all_certificates 4 d upper (by decide) (by decide) row_good

end AquilaCut4
end


/-! Development module AquilaCut5. -/
section
open AquilaDense
namespace AquilaCut5

/- Exact polynomial coefficients from Aquila §8, ancillary cut5.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [251391196800000,153953769600000,27808917120000,2091865536000,373936608000,70257062880,3976189800,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[],[],[],[]],[[],[],[528273216000,351480672000,45326736000,4026502080,649605600,198809490,0],[125671363200,122916787200,16299164160,-1090187136,435345120,0],[92451168000,148365100800,26013879360,-1803248640,663423465],[921556224000,395458848000,-50857200000,5008210560]],[[],[],[],[-208733932800,-81155836800,-1466350272,488545920,-265079320,0],[-84978115200,17088189120,1593571392,-965770560,0],[-896615712000,1911241440,-4472616960,-2076542496]],[[],[],[],[],[150416064000,47020867200,-9193464000,1192856940,0],[1080761472000,-150777734400,19765667520,0]],[[],[],[],[],[],[-984120192000,137928412800,-19085711040,0]],[[],[],[],[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 6).all fun c => (List.range 6).all fun i => good (Rpoly 5 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 6) : good (Rpoly 5 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 5 ≤ a → ∃ D : ℤ, ∃ L : Fin 6→Fin 6→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 5 a D L c i) :=
  all_certificates 5 d upper (by decide) (by decide) row_good

end AquilaCut5
end


/-! Development module AquilaCut6. -/
section
open AquilaDense
namespace AquilaCut6

/- Exact polynomial coefficients from Aquila §8, ancillary cut6.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [11180790180000000,8406267660000000,2455506900000000,358715826000000,28068012000000,1156883784000,20920321800,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[],[],[],[],[]],[[],[],[10180579500000,9842558040000,3102070860000,447010704000,25687876410,697344060,0],[-858412013040,-142464420000,104368635000,41209509600,2116664060,0],[5655324780000,4055783760000,971902008000,38583102600,1066521855],[-1106319564000,1032540642000,464407650000,19852377909],[13920933600000,6950013840000,330134364000]],[[],[],[],[-4140630963000,-1875154680000,-253261890000,-16703580600,-697344060,0],[-2690713620000,-386917650000,-58860496800,-5118166620,0],[-602946162000,-64928934000,-119077471800,-2701734000],[-11271575700000,-2608743060000,-92605928800]],[[],[],[],[],[2134869660000,680795388000,29498968800,2092032180,0],[451142370000,-76017236400,28430010000,0],[12645649800000,859921020000,23013370800]],[[],[],[],[],[],[-549746442000,-159930288000,-16736257440,0],[-11983731480000,-489126960000,0]],[[],[],[],[],[],[],[7121235240000,418406436000,0]],[[],[],[],[],[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 7).all fun c => (List.range 7).all fun i => good (Rpoly 6 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 7) : good (Rpoly 6 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 6 ≤ a → ∃ D : ℤ, ∃ L : Fin 7→Fin 7→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 6 a D L c i) :=
  all_certificates 6 d upper (by decide) (by decide) row_good

end AquilaCut6
end


/-! Development module AquilaCut7. -/
section
open AquilaDense
namespace AquilaCut7

/- Exact polynomial coefficients from Aquila §8, ancillary cut7.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [432140956303784775470111266150494758249537764459872,328875724694029649925203951962625558184268800000000,99905872249750837503004735821613574535843840000000,16059009644987028909477822418955060247828480000000,1534660428206878705291062312827017625041920000000,92192083527367948366837506218204671404664320000,3317969395605247815454020309115788453627292800,52419273968496416754543447015144269110483200,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[],[],[],[],[],[]],[[],[],[200509830441531673010808921811014793330726854600,249196980745639049744676621290631177312502958870,98167415205894582904744847661377982355918988490,11936074145238286022146622970798266512854764184,1020026921015864571867180342205891098169726980,53205660323563219107780692161971592666920000,1248077951630867065584367786074863550249600,0],[-89913402503521664099855063243058398861276535840,-45361547111946305846838248708580849503393481816,-12533768693342692564832639180419516932132466170,1300228587334721954295435829466766237444268740,46602441230419115665938486417868712883904320,1747309132283213891818114900504808970349440,0],[98387325985749840665421812264025826145624756664,72092202718030098470650159075002392801293229544,15811642251962519050489623435111801556607619792,784951963244542096303558791111361484406518610,95607673755572849605915581435764564341418898,2371348108098647424610298793542240745474240],[16766380747924304666092419146517174184813181712,26750465799953086802820981957360057188719258561,8138530058043849134172597811621300046251418241,641083941501951391287923613427033667716224000,6953505082151839975204781702426522543494080],[9936519447194224153289482435865723377869256248,13328624972034080491425560172098042765852160000,5599946783882092534942966310157617018995200000,606960383807190319602908992366767742984835952],[162341911100963832270397621552520270772176073072,55518779099135606449669788147653843617305600000,3856884456890489513435954914171060308860928000]],[[],[],[],[-71201536787704705756634716170016789219366349088,-39358333292873529329077441012504796949614937144,-4250549288725899857912855404350239428791180624,-671178748214169224313368659490281052269968768,-34047906071699988868753933157929944319464960,-998462361304693652467494228859890840199680,0],[-17951001115372123158551519164615964991804070272,-4251686794552331844919914874452989740876658688,-1377266931145786609538278921475521244593824384,62084158118603559799806339642636438556938264,-1747309132283213891818114900504808970349440,0],[-36092310692778728165431376585315966561864316800,-8698069347473148860920043882913426836522496000,-1103238982905653307874021245837265773848832000,-126138225665304366960485120635864240774284672,-4008695503249119795618436728608692196985600],[3870951865680318797995548507431108616045312000,-514383941868933537571408111549756839656217600,-1066964480657765660819683154791788004501632000,-91331580436159638907933001589104283666902400],[-137814606164780179320441291848945129155276800000,-51600252474056624599120395422885243929689600000,-1338081438800507857618244050688521689913853376]],[[],[],[],[],[14841073286073048403527174450368780837576248224,6229915348517762874154368364582607510092800000,937540578166531000004528361508951325863296000,44246517905764968497612448449651620211779200,2246540312935560718051862014934754390449280,0],[16874695016703594345746683002801090524356273824,3856821729651107500667442293126249016244992000,92021729550941008427087440643875055668753920,19630875648925162388123349737727146294471040,0],[682393350164235263228208087002697857702553600,-1202985197824008664456748594620612289915904000,436319321309996905672769501101010949985836288,18266316087231927781586600317820856733380480],[114312800476319395384379273726314162384588800000,13966076786280236564424432807307538340956160000,861605529818338908296127168746892688809676800]],[[],[],[],[],[],[-12536093814389446535289870736277891832192000000,-3256613388429608587752300079312342493792256000,-74031788396535364359446455701108796075315200,-11981548335656323829609930746318690082396160,0],[-1546919751833468569172300881935750953840640000,811715898642363198148976697860497342482508800,-189995415746485590516558761520781205006668800,0],[-141789752376985556906779708306267079809382400000,-4182351891530308080109221346170790176504576000,-215401382454584727074031792186723172202419200]],[[],[],[],[],[],[],[-389985591730081994474965362571125950302003200,273800548229892102194612015449417890943872000,149769354195704047870124134328983626029952000,0],[101673536860314796269298907850544012960396800000,5687584440643951637281055600062741558691328000,0]],[[],[],[],[],[],[],[],[-61014312541393745099060517883571189699458560000,-5391696751045345723324468835843410537078272000,0]],[[],[],[],[],[],[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 8).all fun c => (List.range 8).all fun i => good (Rpoly 7 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 8) : good (Rpoly 7 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 7 ≤ a → ∃ D : ℤ, ∃ L : Fin 8→Fin 8→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 7 a D L c i) :=
  all_certificates 7 d upper (by decide) (by decide) row_good

end AquilaCut7
end


/-! Development module AquilaCut8. -/
section
open AquilaDense
namespace AquilaCut8

/- Exact polynomial coefficients from Aquila §8, ancillary cut8.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [115209471915786992015483270857652470846466202770633297569756605829688202367697480178708344939498496366058117346788282548132946848894810110092800,93425065671857723795396256837964358445954659354825488869869975797841681178634073164468403264862672971646568126266864941632801841115044090624768,30342805536649011050836687440895784744284571911314355861503092270648434745211574182358109002313053122974646047739730403552229560411378400000000,5234733251743516481583745522118421232257904335393235200336093001575816819432346464919982409785091395938875100889382953042540062939497776438776,533748468617856579565279837077593636623717815962660521555731008494648644295197072618782711124862787593113452281450125992962348542891720000000,34032742442816717931232397959996738164353690486739672479290553873628613996812830399721195368898096764935061030968123272360129625097105257056,1400294743087336647138246379458571982348014236885669170338628373633736161701793597955037744723434528310258995112852838376101650465388043200,35587403837565685604286657243472010040308301526886600256527276902426028612940808270552971939916342746954222846410316538311989877463310400,411239238324016596675568726830752180592537561105574265247399917308256865026629889511300977381186402246870298373621183572660438867698400,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[],[],[],[],[],[],[]],[[],[],[42992172196261873038552368454194515368916451517965366246521624460082807937295366961945598275530271106276771479339191659015905042003044009520,42404713770286706906991640777686321351314772458929237745042540964255303370688675536099588911333778974971805037005411598523879107888411611936,16046844378767760546366030005440972188874260905797817860953299907370391885549081204434994754986782248855115110611403561643329270120250593932,2484251411220655599008009976226673436401124590566977625668403934408307605905834783815359663300499769569611587702952538063464539356003832660,228175627855137523709216311320508317497719576892059289857026099960400398692529791926334507396343324320520550417142243031950267969540682857,14060343893967457291521507186894861705540715898625904931396656780239801768084086251848527707616516796275043388366791155641470340883130180,459243966389094415787017996420249244751560715363443176617672837268354711648244480755031222906569090946952422954346573795859631154259800,7343557827214582083492298693406288939152456448313826165132141380504586875475533741273231738949757182979826756671806849511793551208900,0],[-16334575204975652968661536071865943975710946445182345179267186789480030723615982675903447914679685326554567386953490016025618000609950399776,-9116655180157629347489811069008796482625661678238738976923885988154821248208145697090451153760911511266325675613632744960060905329138501536,-1363330887660413757072882528643767165993996534264269124201939346409966275889257914927338886437915291260736920351878373633883290631000496620,113535935844603607677237143804715418153156617901287510271988661620504852795480886258087006774257801249000012407678365618059289064054820128,16611996934528674604404459706986065126697535479295782171151709174605687110978764480852223692973943158842410725656167371725733530695825340,116227159746963009186766483494663029112670562642945756779081343097051968832201028262916641955264080456854934155077813449682788301789600,9791410436286109444656398257875051918869941931085101553509521840672782500634044988364308985266342910639769008895742466015724734945200,0],[12301411546671172053936705065548923950884036183239506154411499421873022913066279894170290167519361201626299501551261625225228781002567513264,7831081303473630364924902196815703373560838548588186831219322018438190408147000935737519974562427631940292738571066447011516039731881401208,1879709104888833016639709135009601942398727957056334876826483663376659905157492009874273074329847209891818477605806545498163897445188481388,233850651535273688462453616627644314580034567175985382433041070117417484057853089320537663095074997084738244285772490849524723617008700492,20181020952009406182116085122249745451036332326633518490693622919158047853395151250406436986619532443934286875310790081874478080160108462,595931709248032013908828190807122130153811761080408913008447220683044135600500769030291450307704154728542675692079902381449813097542744,11260122001729025861354857996556309706700433220747866786535950116773699875729151736618955333056294347235734360230103835918083445186980],[3320069939157803414078113126790720391644093762053922157195930081286885468359338134630139533727336969016512484801036409925325774246898728960,3987939175015409521798600204030952918743985729302460814695552338771292779310176074697591754134468490646005777653890213614430116413489736344,1128916201250567222471559225505725658082956482997408844625140073444161347900819669062959572648106547809411873408580020417994172866634048292,88461599612795272493780632712703339030384266734976539008151982112000306121620878778401893070465500094694567781281870384100694469015301966,-2827899772439079794493474672996274110706769657845954422068081291958523365841378773991613551196438310080380790348163514148654486945222898,123371771497204979002670618049225654177761268331672279574219975192477059507988966853390293214355920674061089512086355071798131660309520],[4143828896941730201891737850750838090334828165385644758792601351505063375922060184439001712505404967834170407712398257260329726624331120128,3483149187532794890903861245820405432837437055596154901884399886201051329293925665515538747226540774954221840619412224271663975275900153560,682558943666051226040438223715897315237028304660695609034288167107914511547150557242599644621389123997760408515688992235070407202580719212,63091533416298610891951975490169260983604241117756010581502047032915584624297426333090115235942789425178145309458009091166249195444426460,5280088144859027788598631960079030588261376420375992236354096123619400707105324766091322269974551796944210923820816130670079253282579211],[90339377565795004194747832461097139703768890976047417969945216245433070333726944406885741488507725005776198791441350891397306797709378896,-1267994335173479256531491959825314261732610235058612172287110675229595388448967690275966001551946613259026524099638893181681815549062160648,76091060172720451460861500233571228169825297346312924342719370501500093364513884074084722843347116062961025070624195142403548832855009836,31583662352995707272029886796054631143281468441159615704599334043858251206556049775424232147076658124500253238123779171387800427018393404],[23152703312155160569465101172929855279556777002642305345306583365013533411512535579428975406416393765386221780032709467897171669163166815280,10360983559321001249744169459016818130368845180095962752536297923064112173599526792947829924636948654854623000246742737320005510071746606200,776791991435263255509808273040835700377738230585461859520383219923904869575241598882533430888062142686971925647109087649485347823888037204]],[[],[],[],[-5895399572733405909164467830172127172892532209574044528090219414786564967293078565073456696070039615310267670637709877552841897361662548384,-4118820717817807688000197172061336674875593909484460202681179515097351287938610753185741180078640187538099612522406145334209012886376829088,-900467145110685291116082871623091541755821517193591322000919964893408000330426895442674290071686900830300478407987021817299263442952466464,-109514719506881755357444898534297724605580732490132833201150754788996047442532733119803897722844226551887637048254494003697880405526810424,-6598473475080371156933720929108945748485980249258504685282317932454821729879653202139130104559804101273395493995879041927250368283734880,-247414181641679620523406941399582518321154158655784841757391427134866446095025383906501628026114669834129667916189927734478739026502000,-4895705218143054722328199128937525959434970965542550776754760920336391250317022494182154492633171455319884504447871233007862367472600,0],[-1379990183117189024829783537821385758677506024597648477842427753956687255863170496032633599482781389399974247209185927208267064139183354976,-525326115665963856216782391317506865613936988527757553825981475319397867103372945287376671386092741150075523745765441460155498864314755072,-17720080642612534612104239374800067401076681130876772128700519678022922074266015349807648194812972555350242158586694349779192585961660176,10086117838064570946183863614194184993508514715829502615742895820957519947183695681098042932659036971834470144910148461821935817062782728,-304012581436069621128932441099602760323409776250576801431653765269457527425285542050434675827647963951453341140764797952196288671962944,-7833128349028887555725118606300041535095953544868081242807617472538226000507235990691447188213074328511815207116593972812579787956160,0],[-1768586247497016675420618719626208214957381328987551716172084966630493079380166582125247697761241071862346342129035163964382095623712289360,-921134561036757802062642233275397499487549467104662939882682898406636902556918860284238951678520370842821725499828154048227696630761820984,-169930640545357787015938563038837738959390604493533722782819194506940336074283667912504413645311984917684772639340027695076050209023673184,-20006299370838534575460206723313594846720413156454821839415805181340892104902121900313097617748030784147276996324952006143009157919012504,-540600843585200306969985881698389905094819402986152797482939485092468389249623036056717670808899023453280137140640723494666771536605144,-17624538785314997000381516864175093453965895475953182796317139313211008501141280979055756173479417239151584216012336438828304522901360],[-1449167035740492044880846951642314405350796583812731736352924327745460191416627979445559707531198851180559109785490609688222310869616785536,-559336762994819463619700199837704491501873728974319981865922818542023614576306652639102969090933992688524866115436902886874593944366530128,-81058199010132330471275384621896011142162892402527557404904865477553917617518728974979019509036304826932892301001641720762706777764500856,-1538320535406190425952580021255153441786096149522142091116968510279092097286365115484022435573278885729733817071576537658734297066503268,-405364392062244931008774887876027149441215595946923204315294204203853195526249462518282391990026596500486436968283738093051004026731280],[-551553637654605900841617722754938685849126170677287514871264490034111209856340205783377217653894266762099984672845739031649168250265896080,-178711237438496682005998291496643423852039984647681652583847558145903380392087552910793433542376383958941931395257512179892273324865976000,-60686158029471268148529101595345169936311817238319692291357981216610240126105922117871650709675455120892951178952719156344965029077032800,-13306383933118767779467109314992997148406993783497729400157663880700436291414877367614679330152802599033321624378304291352050413449207544],[-13374743514306079901925679541428662406757337853849241806054819824253400382312220048871524047552669378751481042909065116491797237412381628000,-5908114254129904452486459036644439442618767714915290104544658644333909015373402822485245538160307536243692490095287349266218973153955187664,-291301863442240950331988462952533031874184453398510012060816989904854436074016771058147618347089953770925950530428542981989153546839126016]],[[],[],[],[],[1272744126202219280273574009959640725274166831982114685671375238552571106322288841232404366454101166468907562623866021507897706931699949520,727558219325277210912282541056371899275261423351354933255566257103606516235784490945667492829125500911870030509587283281221265842664397960,127568211392115394215467592647720984439183044648222317448021703266167413614305501647902937965189856832692361084782512480949246811028616480,8508153352263559063206961958605939443385286112872761707036867512819752141312902588588409775576095603680327873827264302346334752246697672,357222833028448331940224910198373065708248008200646801181718872276704560465339286136424149579609319505675481169080187727920207633196800,8812269392657498500190758432087546726982947737976591398158569656605504250570640489527878086739708619575792108006168219414152261450680,0],[157198286679583767818014244356556770113643638798402259966881805862468154353743161269043435873295095543652120940460157038182550567845162160,167959140943013724485029579644447862846617657763727363736146164731200825950259808052759142787418227710012403019556938604782779424140280104,28165363267749854195490712908763087695690412822775013893158262024654761665347087385082928504385575261103638352307768345052603647314956376,46564844356885088820868778027253934303644356400660651246146862808348259466800457971510486535641998647029809788533793891505832392724184,17624538785314997000381516864175093453965895475953182796317139313211008501141280979055756173479417239151584216012336438828304522901360,0],[1345180557189930903264264138479423993663902447339583673652632376899241244529321344303673580502789388980897564355695199965863590192256597824,438603421493812087485286344874845727501608432044231965132267589470177381471939351600782148770588803688139694350704888129972333894813595032,31512011550987945394918606551181454533900707683416862802594117642344797898503631157214675233188787620775023791427630070527555765772672720,1619933419582933659579706941578068654835133781871259400355605941140983899693104243190179596237904849287849674910310665406334899228702832,67560732010374155168129147979337858240202599324487200719215700700642199254374910419713731998337766083414406161380623015508500671121880],[-148227496802082731597779014503545450279725490142707598843586306077570467660059027631109286283047211912164230393633845304900399667322022784,-2896217462591454074352690044884574525603368343811180530140802935946893800709529322971855018501911227215872576155104568756273667604069640,8819957858625400514575699606041478911178478648898066150084105315032108368323532206552303882247322576767011109306135923343920786923352000,2247107372891639200612594556252731217127854462959282286109633143824337065671105483379883402550762199611281364892035812468952758232793440],[5953301968131196054096055818658223637533178809216388402093776778923470687193183390121755445200135148186688057276853560656637541107436548160,2285523291605098067681126205142499653425853388564495421639568801898719490012490466243987462027958990896116227929093323008070128090436240000,83701746215308131542320881442936997122989151900606340719810861745184243373914743210316631942686402260907989056088695419359823866457647256]],[[],[],[],[],[],[-380822546715370772582343940472442262029698046849824438703807723344845395291409837777574191741197577165535255751446202365393796627985875936,-160160266950507746678969833679048213500502092956570457119767950920707901800505219077605316700124388801121011891733151633851517786232596992,-29399651379166456942174442735736817225112899264296310252188426234313632176816053232039591364634787952840945061956101103270365219966692704,-870772408351075922641065402522777024156286458640837008008511896744443032035453443629040782331110332764016842109448596956122093266058816,-35249077570629994000763033728350186907931790951906365592634278626422017002282561958111512346958834478303168432024672877656609045802720,0],[-712042300135280466716268472721715291121790788462572064849961497038254769154378331688765226243086011015799523784357083616575733877759744192,-232507986215958476827637620474592332026987967410080854494538536704956564522000677472608222176180628413071439282127866618191743858265408320,1740586260446913473243133712775801245002499203194905459721123020904057105189205397111413226434089185714822396241977914679516262617806912,-370123843386024103782431391719514241834402689084916246890980773021457785813730037140061083470213161374401517596073898608056822355780544,0],[-11297199584598852048423970238093709153898285148505433942667972045802546171231663600893674373814167626002810853830600812311485986998783200,54776541099131065399231580650045706394539932341936501386634531204604146093217229892478995507835864381101954781831359345280264277079705600,-11504611800272261793137372096601982472599369948121629938943998344342260288441621076882643572116076873755319531401616942537685290058528000,-449421474578327840122518911250546243425570892591856457221926628764867413134221096675976680510152439922256272978407162493790551646558688],[-9285983822566558766720355790658010991974205526402603817639053741152597168953220733327630915059011636115502902056599770934031298681360800000,-678686384966326535864301661646176283954746239915601329098331999784733393873413921276895222151821158913333981860180091234622976843488960000,-26928561393193823890569625008701824326678840113894841550452674857741884332589784078455344510793821314375332660238728917259001626032208000]],[[],[],[],[],[],[],[637017605116319718567031091811956036793867560017524604272770145861100599851682665234847895843826826042000520428720618922240628333089200480,198153598963841014620533334632244280700282241583131514307801259623358759024049393751759864970084127470927081516156798211969643852892096000,2024093230255238270763136468515885515382529389562714344662241241175196880081746196419477985567768962077268023857292983129898347418853600,293742313088583283339691947736251557566098257932553046605285655220183475019021349650929269557990287319193070266872273980471742048356000,0],[147597954010010648743807609696861084597428520920298444512276552743853022504505227035038783716735334406486283210834152541990212083784600960,-47268100491829071143404723118759315219461072115257099939587402034810424230257204119818781567272537620708630922749893623726845874412488800,6806946793389158443780935122353374573722565109409546865406348511412389867745161372746663662212539103241104518837557476812334940924247200,0],[10478226019451274148789781836830299912095065910409317756335992549818770697659147302642066494452057500069604608042249248936092325275614400000,269699777726024823954214960361781813677113145592954054496873493817649180753296993713112272629423602409914630241020444681802901847844248000,6732140348298455972642406252175456081669710028473710387613168714435471083147446019613836127698455328593833165059682229314750406508052000]],[[],[],[],[],[],[],[],[9931051063735928874320777597808411990324580853152357177198598566322786760612284645947188363083443006433057501394596668733981707697904000,-10008611088195459027348961188641128912727683833775106099673528127755813781263937419482991947009632708434409629860573662165673350727107200,-5287361635594499100114455059252528036189768642785954838895141793963302550342384293716726852043825171745475264803700931648491356870408000,0],[-7228765828975018555939208693873023407551628859890125655586671532793393172602430085665253239859207328907973917925846509316850279660184000000,-275804387749516496796089970728431328606487765967970000257649822088726690940245604078141130903150475001678582008614131046221138339010112000,0]],[[],[],[],[],[],[],[],[],[4615782450358915746543231915783129104458931724974109752636324028663501725834153717043260242221603256889958104361559535308436436950020800000,259080720144130455905608297903373873773298663496511787105861947904201824966776830392119615750147433415528287975381345650776076486649992000,0]],[[],[],[],[],[],[],[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 9).all fun c => (List.range 9).all fun i => good (Rpoly 8 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 9) : good (Rpoly 8 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 8 ≤ a → ∃ D : ℤ, ∃ L : Fin 9→Fin 9→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 8 a D L c i) :=
  all_certificates 8 d upper (by decide) (by decide) row_good

end AquilaCut8
end


/-! Development module AquilaCut9. -/
section
open AquilaDense
namespace AquilaCut9

/- Exact polynomial coefficients from Aquila §8, ancillary cut9.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [21653317934063129083755437197898723281959244542834065138598938781658501286043840946016018623523258711161160051263351442551404014621579006419278349959831062302898256351281543747893949873119572195244685303567354879057569280544082000516781088567119281177436877382536768094839932936383153861781483131903325902677312269848526141443466673809664,16685648267228201792187874383576747536196808633195360309131189820138893513515023645159945356952199044499570087835118207322323499014359543078608691876957587730706997953099770386102959875218849230558810832971608470912673623963578044926734759341685226535369398233007942930752985657557000120960786783601996572555062447065051732009499495742080,5115351188653658118980399514956996231754842325151769150308774246172801758304150900421835449106678776814853263890813965782773058401342938861595787188322675772051462933504959418826432242075659249500383815277581052286537568606454896015456444661088283050166998991760833071229384210657401858217736428210632582371963508453040226028522991272960,838008519263648987862246788466975657141667032355232334059741264794042492688957460681779881920649844802594909584925457015388743912633697943725764050112060986804002788704646123947145020931399113876494441488698813665683009976381263478184031186532104322959548779856379931950569950939804169078316223998524643707934785502968086568960000000000,81544813290826181419880731566262842125169735036991115343871860477907788368575063436548944841294287546718570809707908017422986909107126573308706633025579420678340044127730995569663025242508986447589524029074804219862753029911737524726556939320364625582243131795964585472274519673381201170353106743179589699514014932416575195593540618752,5022443058026611994506153191679393252025412224512491853979413500498753268442522467150568169358476437093683332731126083515706249865475509280747003316069322319405812445637579225440131831738414209487496634762164780773405449053106599759246240712439499936792538610404639144426963548773387200116724772452836465991377258161852559689678059776,231465491177627780717531783090377652305543324362348735306657813246359941337658927593937556763892576823567596291272165145626333546681077856807049333778493371058197060772862218030327725326795178327761991518652754668901102352881234709906663742995258423062801307620151406901747303541616815625948733106236593836929619854784756850562121600,11540065446887645999112268966663648440974294688660621298498474700708055963795282161229405688119465228581759937515016079345779756638737583638591964816386033658757668212598547104157282119031129378807762985796158686536186697696414983822955216324303715078859148248109482145222078630051092656003042567193313909703098434503897785757785600,584127214088688940501743195958973516260447738654238930975109550435164344467977098272144449648256619417807214228498411081642441902171965494714452253685953295117470600820265008054886194080941427483838166707083994872687638693090596029090957131559663861993167008141128767634687251416993565717053499196800840082298054434293012748384000,18170146711896308744092927329184681613173109035702300910578118714991152181929231921239034337158658151672122604302760328945916544192423897303022556344481649516945168065821263719164931425705115772583029186442103452490790936325934362250983120198903042530765595975670154990107308460084220534365774575062430180965407544513402267296000,222989303256370034202291714177003323470524351894179971354359697273895882124804934877494404880831558813754286712366253233686343875325629370667993067035679912392951288999441477078840551600094695807449959140036617627458659650096876267934197992294014894190257419703122387826749080229938958583938458738224172092284814066416126384000,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[],[],[],[],[],[],[],[]],[[],[],[6900990137723078109482754583756997746516121373574283175252390750998869368654017821503810626402828857871486683426862615081529055172408258227298030187680802847037763365179428166306246691271878942166781881712029102320785819752296356884987536372048518963547860674551155592055153307408660423546087525540800002749580245778320693776388846752,6030759652988832008527342192212968617850660869340321298088745371290405736753895120004038241761730550040832395428742110275475968506960999800711571749537141781964278436333500236803864294552971770705178785301538885430726526890876566909511712102966404663782160519886453595213453338156697601474581879001060997679785283154323475306588684728,1870016560388518320838297852129224192369107397921975317507076618670285466209016663752607603119963259206472744706399625017908559491022044707201565771108483994969511528326020906640045989823654357610997062649037956885310823399719364965755066672967445917241535674031434460672039675122198565642134772888097450201479397945727553699295061128,230349050387409274600736248197586520216162479885579477738157390102518615328033032114797254573633998634897690514351265649932647846983148307540257409678176527670046534263692753750968896006243037598607078484900317108918804014049684636686872240271195066082784387721658014092945454634956982643602110380587351268319512846951069977985265352,22186791282115504504621504439388722241747326765812024185567318865527366579688903086077333187395386832629583751829331355513418284020757769619661112614898917229813717413141610862439748280629983829710361099561029954873960117541481037151220522247169962157403258074275076199126857967877671846428813379573695122255956660173287129967904552,1694655212249527169809466227576378985272311374178923847207631186761106690868819173771835609029874182183191169657454426540244810597891233407165468403623629063112005457679743577606154288636123430812609994285500698289087872762386924178161150509033586136703311713400209959893334049288063172766230061183617192829824084370103331518720096,45736481041424929980437715608696493547737527123636100176677428298188655885037964077025712212204475106877385482484778503453709478256292924086539710834328836057882164853720413495029390745965134957758979527141688922194288447746702244989781633016435950194907262682260618460357838871256309483667187586732726169675719791766208722288672,2932313661269982725553681588615868450023832801957529197245117677845309340724157931827347495203021059976612516457934694756360455235202926933861431516634811798884238836529269804149790544475998389191015565714915506902853957949705218905600578881866260843080347441397690385546236637913205565908185523896344582510723498515735304494800,167709802169752701054124358449258205161742269684185856854985467446824047275711532887789638015036049223557945844880778804053099235187824460714315914520922202475062493053285139060323467805127695655269402360385683851947975544767866818436782987169444010503220738478492727632076392599063273144510972725244946441337351296731872400000,3097073656338472697254051585791712825979504887419166268810551351026331696177846317742977845567104983524365093227309072690088109379522630148166570375495554338790990124992242737206118772223537441770138321389397467048036939584678837054641638781861317974864686384765588719815959447638041091443589704697557945726177973144668422000,0],[-809918195540525615347985572371301065284508144096509130354644025618925984561016112480214645896892026789435171019446308858301379227792143780849197639123405890771706141051747827276168610288832683207595845849929249617302028572481309170790480192170195195293146664969420406320527094130437665887000907436691080648507225342030988073254140096,-967876849228998003418292868267961273180341347777415173812946021935828175067027981832748729502488750916000015496958345486507515864467619186714152768266117508776860987523412749283839796176274842791638810489134734574378049985134905788287348043395606064987023921119090257999494515680240154765277366898677098011957300576154606286063520128,-133240147370296358500820556208177180168646832193013729620398521789316348520350978423149811282743526911389830637799241172978407591949734677418449876817134292796942597871555486931784321225086165605419315791167820960159072347995106160611726812175762075541244660123787552933377227126720580608373224219167118131462011802829101145850473336,24780889966172486559080774592205984143974744644666575915158468530550603192451095307483687868864211289594446784381650119091571604924393604126933331406090176929985956339757937296280587778272802626246029318905955309288356655638280744664580759743539349351769485181876207232697329357274327562169994777315640077340532691871899945396406884,1721104080158472715088457621980792079342883193012489334767990430103186153357117310406078080712615446998630516661380204021235176023942375905786958172900179799472038479415610009154213179022646476185935705031016361062582045757698381697287078076139201989451248765522687112804501910397965678999359148494006934866640835527974019655953832,-38987969095571583739491404689511628876836158834598119287243736600240090139717264125178108157188197880409529530183179066286159799426402875075157786145497802589038727184683800859566297487845268299287391774918572170429580292126154071921925384316697824394203625151337890704028829143657910729629612776648903429135297657135337440143596,6689401272031499823951702008092927396538536568160565864763296711462516569345262023050919995574776848148375319076141374939255651605986558079541006824266839324059325522647209726453257246615518991034159227074760466256192299904311481156946819293339246681235734583823949404906226964465000997395551867710173154755002252049831298329488,100150285031918990786258823164526685553575664505895759362187900629077693254140843865598503491758577473166031895942763037766413795519287668251052623240565734264444859265227271018873458670829426942202645622976916538284876953044232127809939880351313157584186214268945127545246016794005819061974548800163127733929101525689770494000,3981951843863750610755209181732202204830791998110356631327851737033855037942945265669542944300563550245612262720825950601541854916529095904785590482779998435588415874990026376407866992858833853704463556072082457633190350894587076213110678433821694539111739637555756925477662146963195688998901048896860215933657394043145114000,0],[491676694954696545302943926255385385891897486854273174639430213393030543857720180560599809351331016675204716793931448984352394342616984269516536281746627674368888254978206581982427739475399316809780361817672090619694249713122418835314113291109025947546712742784447297232280400989487421983712688255511013452488797398035032638898076992,417243692118979517504053702132402919513626554247001068263460280588047304494966956612661544929049101107361908210409516428937518890836705565158825470456393627016771712697869479788489355161301675368066464846290889591012069673340129348312586135109561602399088668978783648838508099540237393148936781816503202084822055140182976422698703808,119995630815618960238276795576076220067420921094210150239795240453132879258027901960559871176505331429952624848110173393095827114249510813313857852853470372881095101843001582373486465234436670426084768900858155219501775820465696880974545013920101801364231515789340647502637111069163121264858377456127579139795688885399446928916906416,19912523230916220561162491848915017476560417326204588222262989925225387394260150864379709167736666354600689702193066112798196065593334474685568291443853311647006845421525981772167733245912976054962672302471006883460244359001719097473585053566209380725295393811043831954755963662662379199992768114057674958963924388414261973116961168,2535053278709141861634311436505754516905142630886712073173266228486131291951887075769808288574903890347022677139617898790078326534553639341342829305975411690622236564568943959723899691943900890821877478409959365430918776735564562418618615495888799918110982134215524741912977472006631608748838878796175516922360016849034948559745768,16596100192150659868275059543594171465658459753838042924317900887656695431314119926642523259350406957786390178704443748794180495407310263054966854069504487560878070630912243950947887083383048409962457923860984192067440206024626112932629733205491003942746372608280446694613594545459141188098517735973839946942257587036101070769840,1316747696019487214307067054273314037719978493402096420908109060408377168829601971891690153888989498949095222461113508282960855697369797502663848885722089264465578970276933013893379688433030402974386767915159781466746099995488574016805407810708137150863336403521188378900406394654357668592995504969136011080564224808921597408952,248367381442403041297702720484558656511166255546670145083835715285337852999794917643298157529612887398974932786106840087934916172967870682484738491210710120478013672389856030585166285627241575941202122432326652461298073347453862186853504022054676232095567634111298301993581218930969214152489198953546257993681904526184616404000,3981951843863750610755209181732202204830791998110356631327851737033855037942945265669542944300563550245612262720825950601541854916529095904785590482779998435588415874990026376407866992858833853704463556072082457633190350894587076213110678433821694539111739637555756925477662146963195688998901048896860215933657394043145114000],[346109141414637691613551168465646694036576641187023234803050542387359746193864297543542996660422798516489025248074967163835080047413916304944617842340635067208039113073965779240415138849148445677850869447842573514683304500464584222127064308663348526113511236855791760471243364719295088583239680475889010567627862872059023438337537792,297041289129094221131401403497291356603946521969988452695750936008581870710655002951999000960848866638093258608655428289598268428908533558465864694580855389225646279453691438905372497111259563771635973901426060966522076100593058149512825672630056468483473900310705351143778668049786437765887538331340568339880540322872458413224901840,87467264377362811856267157842154296679189507439536998705080856329043166872298275035372699125831802813114296083477339039373403439804130266885718236984951230196218179304956824110687572486100874307862587352960633717506658257834682795196623032174432995035359714046419061525256815064640320329990836576519971948395221110029252433470375072,6191336615210169600484642839235810361009568568634267538231456043955154285041081063612216132217172457796101067706455611279497118163688202183527814785156063460537526042840983782431790745225565677036590081500890995362768548955834789476606394004656492327969023138811570339107315564374622731208042970128484644312441291761745158621253064,-331292764667867763962857651868395424912686850822474003743377877478859937943015036208947538316295674327717858363490116311765224451970563289306212058036658406917180388461181036687903019354130924123792318147735478965590069871806858450173974823226868188663166773563079812265723400181131132044181481589851383441495585400189389525087176,16982565460921273122586019194630960030387965542339790035294311392578435933093805727916727315596719018686400387896329756312761417042300317156517660609381563826913037201522382513384700263102942007074279783522918112420037053475629149586609051567267386288983603588047907076709594302276051241853603529832892768707390160492929900196464,-91144502895854579923875777889680460251127946984802680007209104321781358354419331810155747453735671666520348157768256480499366556540330654859170156744501895604606269776984311971273580377315573733839264406081181872099529169675098515130474266395262009490217125035470605706412735857823681235947678678900919693861633695268608986768,15662343919197419068970489448146662005667781859234069416556216832333163149242251378300202247582216630966074900035248739032731296005014443892156655898934660513314435774960770413870943505244746491237556653883524333357215380185375833104902001839698665187172842574385977240212137778055236376729010792327650182672385749903037448400],[477983015762599032359984518164987661353380646203069296860180925558907397144030504125556040438136622126875056215071909421218584912977471845328120689262625158996280183440737891724214756349444740791547508301736482427265452926450335948018236542900348209094205963091548781550220590952659095170574987884841674373939860050523747385384931360,313843382884295052722682873947903933034785451954401337847663133316210975595364186150528738460398179324565477197174463849602924586707276489971091482373285307032063718964516827341881766887023379350607544608488391179263761270103666470865417291757364770415950402615925794871190922656924748149986505646599694795702828939232492323197183416,70310181128453826701517227591131205495021641074454814470411694661981554902088603323813359508148999868204125930254995916508576324411289755216770559950971930216143679490354286438301823137672309226757625549245851803282237056322993067096876081635489450068432953159013463577211447459710139758251822587742285539959013395512877162018751112,4646390430338935811548639124441152675715250965808541280257920415084610543494750532456805908440630613209626426607500537599484325642110629124719751925110105949423470574870775209100800658486040749577324709810699385807119939702981461785348502720214283007250517563656983089732963841291503740724798115641237275872336305216103104048737696,-5410639373413752860013895068931067156657629231310761752485305439168405810761139091970554686349445886769161361383454801185009542618756877352967620263197731455150024696756500963609430994577843268277413727075552417986507757708544349847873637801630074355620917705458176430345990787540306840561906652519005118679740502455594419124452,2215520891864838442593633886811133230088800237910272922599656795830881636427357983131497129004055753380720277924556446482637745537614723772745441115685992721874981912270129992221067658474782459880308395729235732071548914056708460504550761599612321834287072264567239468695208372920613166640122038315113350046425532604259329492676,1462623428072115981823700708533414151252374089437764555780164016262954411094736228944838156911052157459212060602897055970170042778432079308804079545975099571691489589064851459398932887500963765044979130883028836196167548735930446093605159083420313114164189983049690340906809043703947930166154730657520811584640974614809819900576],[-170566493946021512841044592217831252717998229410526246192029117300263138271890926686406755894989244672540684422508009129461305073828573195113541437595343084356220456312195900668950795260614976186697076649912547606571350673301569215482048821066271588894893167849946819345716795929516587078947217053988121729626691775080345381153356928,-12020957654003546714654459906987057620715424329803259834472140960171960190627548078940357349448912611040439104824142596612577938716044741824152848234642785823721987187292111728686036599182401512772841178575336812239341593370288104306926306936454892295283426298857878886829631479213064251883631355797327507839444069916854065872600912,12409636422500962955508018003438642980375809540874899348434018291426871974199679160332563158791288609060915622821090603743597702784369745823944333755503001195732087057983767362583289761989133782752532928988936429614415935937646110926681756138648802677081600399839123260145369866898459869501776875040233137930895063556947927692578584,2083610551196314323433504987703969821526403166301795467037103011381188012800669066102021072275230006916507934478242850835577704422670902283026034966954020692838357627280432524907428300188765248859619810064532886932463393563592719495175937139134456753878810720971062796471994718134359484731516768924602030733577053672958723447358356,-134436396475633798237223539564411996234357284440274903868928769961496020893794143485890358441651346235750544177251759333417978039308318166821961555993737096217381212874242367948239303496760583986111253124634140471888776585613070829554637538499986781635678189664101830786400760362718082110243897018115412009465020636560122343857764,17295502442689173367680769096272273989475964931753847121842464341547469708945850052742490426052351767303694406487910345650967739608390123234695993181801945172151287607725408246975291422267352924212679591130223263090574249378826376638007112059944952984672386534681724781444256967683741198954450770550211785644806971640465868853292],[157229996536837433611681632607454433407663841376697183276447056354197687668734842983874935414485310520560559502620767267941003946822760650236929282464441708522662562658657815917497170341131524364279660466278556834641638421217129305416429547859875021707420681447563855205843259598046021600200541393865249532584818276099600896050098688,-24693817873087930519826528163754047941095438154499038529740735043160166106488596903463949891505491453031582449579057656356186229177410686663175178585030613754825761937235714996051054363780981800220901532910740007739110390332813305488254859738533379221603972346410935577741913730279299686403324993929955046349513800189299360977311360,3120854361615280823321451289539094085102891692388444744119828760516704292028854993888377673971322510451689938887132155904319175456895909218579506702249056323581829306625097696944171053804447724482291444627716797681012744859409108747489988450814357047082419401749617185321365677360405553268108965781729663975076892706163905450979872,3087764844782825326559773124060287642209295827897161578671760928369689510195420170716173124434605070677849584217544884385901082190840484371539760199206784149885878877046454366860783298618992969795970312321809468458530139215798835871160959751347860683158174125598307189232462719283367251142410094812212633163302298840159026714582512,327285153087451106721014592643348387484415757520255822902503410028610759573533963221564350787819007820728740849918923073526420944042224690933822275328809469041738765518725232610813777601392907689949767462138505892933900581343285300049741032595144640002956496391321137717549683962954453057215814786726680485896387064547766607148272],[3309855167739446498067723939727334250243879652646650454595396388253602825265153849229596611088607329941559371535689179792069961137284276276773138138297355964094088674092445888170476018960022464528806034431851321213531878418411820299397870391239584923584973105721579029102562967754469726569150366698015484103977648755417027747308261504,318757282196122408432727983734033320871824893230701553655450170715012295556999885937432936688535663984364324921804266696296962405892948472640796240228131702345781716475473852842258346731082150600120114168299913555146710305460900817768805878144906779121438118537355856845198075000699199659633627338604307233364876591392218745226236928,-50244359846394251819569255166107462091961699391424842198469236956734857789565258637969894239611901834804392962513685506026500796012016460937226503299687028602213256191495818680883230822900203663026154423935309883431509906250375161854061016919302258182694428219193993977130410487674051908117262745098972104891981325090387554736603136,5529089141666791766607901913018975673018138523139033241157953460567819586453018855097759081378576911531480448774274624679087088901507608775777822239948755183761932472218924031537813983239593835354135017303861833341694881724831105257157109862546699127987912184389956479442553834125476589814890105066077428371591216333642063111589888]],[[],[],[],[-562050371664317121504817114337593082199837959078832278860299902810700298619813308584862675226087198416925814429100756251290521665952762000075483101325646073993457365671477044783490018874472637162989011103686345065982060894648481327757443824378084568515481436809123119098504659116126482209689771618814137442028417641925687263133922624,-388907492985140830846577252658667241153484316147842247613739922705313518065277318023749927253704763671057296997301182204745683446879618321514991384903696107276578488589076592121329926665184059060104517408262588537064787912968591699327095369301315585831121476451047314083889409793692510209814251152910048475294934509402141342169200960,-68150767921960175800167304419578371629674868034525817618621402063226551359266424773652541012450363582205688226433682769079185051293581210435184644052519932415665004310100354958036821017588635625074397750497612046830402617274212174470395173334848155736011075165915664038438441225594204465874385568672192187261935553214696332596242710,-8468809895413737894973059486185171328716498770364524139877666967362016792559604038019574737722051244675011000031508827657736266453967498022913598582935855022570707406273086623830850620393448023912062973753421085526083293241145517619958157510126168751056435286027400571939021659935205860505645875571614617240597795403536965461890217,-452940839022517296405294037988477411854533899442760419909711206531612332087334737343708166908352100516628188144887664713924836629357088346478077779794244063301325978007680327886369993881586639948160923366420741689040651226542905582068189251308379879081245534996141496722447398977849967531257219689729997106768118351354082308217906,-16126271424686410573959731637101508394194595794877538022416872838771481018758708301176178898778801623901690417509359201308026963876743217595938894766967040245661146195667212904604344420399592238768992585825360103700883828125983357230679175030665689624417461023600378946558094502659239825756698432259451409959540250942965660808321,-1458695131478360935974705323494581654108803775846945113092663941278536745389853117010615881607661255339332107024648034585442358396616206440649375533959361500405346251239731338786799010657928767040685165656883477114098500630145935717803050770428793751040685097148031705021344747785978477317418820093263763938935991930953892506080,-71057583417722333310038649284670986056016686434467159480935856304260230588126676822507398958340902545266762594113401020795351830785432936365705102436562538132564932173367851851107317139427526554564266206248068179014547651761350342669600025270506033631494359481013991745515977332646113065314695348273791543526205527260865424000,-1769756375050555827002315191880978757702574221382380725034600772015046683530197895853130197466917133442494338987033755822907491074012931513238040214568888193594851499995567278403496441270592823868650469365369981170306822619816478316938079303920753128494106505580336411323405398650309195110622688398604540414958841796953384000,0],[-148528552535377103704769949140965843528875774899852547883549066396530312276076016163891855270023130421928081065803037230644649794428443569385631100790485036403174905319868710468359834180797097083962898033305638876063763983544544423914871907622726132504723262175145316103863821243122373856110254711342658054450853439774172085225521888,-36709299066351772353282524168240088604245622189737333024353365050613798713791868026834817715595300687466931368345549777124001226345676596529341410739226432253093391964987922847790637602861145450154634239614969206468154158604107107775041013066285064484682559756167333953015987997720020631136799339444961353163433032666416760422095712,2733588153799057906448311233334427668046485924484260361250518815534632749447716814584085843543446134226917636244324694494980604225299683496082863017308065061209029646600950503547921584729995972775451443219664007910825385953646655914387398000413767267029390968866444608550669924515876712497959310140730320806411563238337633649535452,2103222929958128343983931916123388305844562995675962027543937639259839720230249205333405580167438266890710473213292553804304280459262391548699072161551193692757941970697001827829131773905158280346721038637669359645021156828117119244291817336214649147842228308248379951413884219243594777153183859999477125239148205133994193491445630,-107524791341195896218283435022458351720735630281496622670632588604606407279753570562477015698436529512703949256027242876536096342185957096641843684750123464240154726752937859727098681720764633077574519660301882015502693912556674637006211345648506012998505372931721616877403971627283190538359584950876344760234385928392907661319382,-2269639963037627650525637765999601186808235749194491476758929286893000881561162391022821647146752127497362468543252786112686027677377300368615527775037024801140127222253313808162646678275991490830054330354978917294680015722315175923945689259414216158749499728208941427098684230933511619601448634045933539530729163565927204188288,242055630758375997954398118873546336183382091960628263610412567630573850773258970249305550463471321470271240889275548365919747995402398103559336268615227166939338347239074976068827823221165496470277743155605784022028622578461820714432401584966629315866097442377805285412436897535141741838820626592114407146457583543108518512000,-2654634562575833740503472787821468136553861332073571087551901158022570025295296843779695296200375700163741508480550633734361236611019397269857060321853332290392277249993350917605244661905889235802975704048054971755460233929724717475407118955881129692741159758370504616985108097975463792665934032597906810622438262695430076000,0],[-143044291009382024163257931047417080333075726325985608141775360926288110332824590266631443094961135576480846742955137810460849127080731846413689463739865321772367895677503993071838069749194825880664700710092737212120124720803028412203508252885759476682967274257685507196232135164020653193819876431783831725171030566892316872009978656,-53260129447909640162557691736583537348934923696538766929468442341532798015149501201680960833734357145476655964418628850376056703274907772696792374638471348812453423634413332241361880565330379032282707020018968300284643991572202045947183483534386088109844024673820524305485300748788795191836319614916425465526070489645930366411683104,-6897867817441778847916828706735935646750454840091421170771483702734319564919855623347333181044030593765589117164740898106408489910852107647693665502406715318032219118606700452192529779818751105711062771849787102199869594701913692019252880633260081489273214015127841022892016439693512901934558701405348355761059517508165648377688800,-1494161553529139860546243277612588838652432618251541512239050667326868089682222457985701777146454721950498326203132089279021653342151336618037707950311561381563151456256081641930246199492595982013721392389783441417060759200939327499376795308777368544019937273103471103117503156773535802035138389150677302563681871064645770897541924,-43768697698952566603057838612495923593747199410367812502638692300941082834692077304150273908793199424225292538218956931224030181324911777120668151628330738342151815284370419553705109081591846496911400121462909015875959718702978050902585572423306429029746824510162831311640242394982024217972982534224389559393085818196205348131122,-2244439962895906056061375278370064429607706468855025926764761763281959495371735373621831229200379657086823786779784518467144509550371474349696790256574801709831971305517739660818863802557018932379732728665958572341572955808988573489215321359984786729203549100368929406297467352254459218685475385332211885008446983779613270893202,-135967526249039918357838234124929864640741854304830019176745463559652210592397223430102037278013486443545590451319428706250118778081889675751684919145154030498160151736807251734615869921555019976291275812728682274505169365936108811197382379605379754184746039754904208042487316120959486070683412668266606526976334055697905573504,-5132293487646611898306714056454838397337465242008904102600342238843635382237573897974077572654059686983233583062397891886431724114637501388390316622249775761425069349987145107370139679684719189219086361159572945393889785597467787119120429981370184072632908866182975592837875656085896665820805796355953167203380641211164813600],[-51379553095467714754247723130285697038454453387384369335095277716616965363791337998983163410288826235061102835546685728859856943833849331902389074712466752651630962218959004382383616839437611646467865722366766204656974963125958293202971029440163849552182525877499430499490730049418534384864773279753267691558363940245409702605652576,-27078329299093443884080949132906203842978639519221105793616464791825740619489344823707333048828126113448263271329618566128911523501438082702787526225401085303377650835777125586796156445846058527051294300076743166357537408667957621607739030418246843161913480062755517723667873783840149242198545407314151892924013749896515779965781800,-4757868140095392876120771366168088238562124398591712730006074237302569555947376639291273065594249362649931293553709296244311547021955242106132361150311691562825189903510409959879398383137817485058655831987002782397645120516908180929180730841588480811532595995213095337728852663991055066097492684268872129415771211776054374595688446,-368558787370426577291336410487364011439529463956499334840447087394782542456594245566105571829901925656693316267886560944381751664515647513933256617162799653504887583257070486831843763270483178819623916006825972435036639511169623790210316274311163144325038445813490219856317470560028036976599963306252823819567839512119607583712441,-32749938776179361894542430998725629169711255540671343676283656006341667619919317126150452156832472505257591371216926830813221039136380488612247509740353353406531646044402091422802393835689364094822670968024468317054415918538418122419675784061318799220436761589119654249266187134322533827678369291177690240875703249729641604653441,3171994738511707661993918213296003123447622059629147520090712312975281616995334647448123279403925796882427997330567646265342564481100982844817879970118296014699687148657419592124209084131334246634049425839432398270837221388001868800202659662879106729952470424883726846854664532917162862250432308729612246922237976976199020933968,-107778163240578849864440995185551606344086770082186986154607187015716343026989051857455629025735253426647905244310355729615066206407387529156196649067245290989926456349730047254772933273379102973600813584351031853271685497546823529501529029608773865525291086189842487449595388777803829982236921723475016511270993465434461085600],[-97460803345116535394491976695422063489167150055631107569362142129032147916437476548488830955043133256528046533649940343803611028187934010339502360839743008638323755951978447537642944034844046438332084157181258843421478718188781970546060528165150087185756391597818454736892103465244063342064084826016901313263633763628391675006484832,-51832861597433069420282296974419703188417856933641563039558568463179265392891246568242271751530920185229956274840889568685615330441956379135946422740400518419561466899729081065847489540871264655172253588976475334911333241881191832638044635480145255773141404220050712185907198363708008929570647665952408294041360561015550494905121640,-5409807637036766752877467595374164886168188147528746166761317297231493582097494300896234891944809958474135155186401169100132417513791702046299522897735821280170495671664760754382875510218165167875772192773475211295540246429782395436181128636417579259607953195564614404271601342198042700365037640496236767659245546592266776700907032,-1020287636556761406743731690738500151376499504728404448816537294636345277789523777290621555184634733213849444689436934794652039510980936116557451377950264487159536265675386956668068394159741611784065298542241037725808356955751179439509334054295354751428202866534030285392732930668143258852855043081465208239107345988052787145764304,64646772622211025828449230612644625781076847546892168822893190447658155599273309347347092959475139626969882401141731800358230918697824757318442727691372041369379713787478222939371985964495203015932894282204918640595290206516783751583465721995369773585902336404777851236029119955567482774752811654837667130456275493868122007560849,-3618278409277457139984800426567875363401332142263799491587069174796976278923485173819818487932679075452627010838466825316990816959894041274403217010743210475685977652722533043905967056626998166503739215431876001293085699560846790596415806544708731145699811289307910762654396433777596138187353937467653066193537500764858227346023],[-76885194764991736401583906875583791464086852798685226026653182713030487098128131471386159569409806940059673878624208312818234447599982303405779162918226997313186556405985816546025287921049307489470580287996529775537872150640697684483081105785016517671922011537387836806935872897319732446606597068999203612838520403520093797475183104,-30263353613470556208518026857167907201560773867073662702503594842208715919185214629535852525785795375520558505692250706603819097159475509184958591077560035829260611604152393108492470813092738424145391856472042492599302546129012362413182810591159190192020245536983680074826895209553501567824369876691791047372833141786003317476626528,730025325108072169913579738779262702278085430476390824798764001115081714799161660226066365481759696578929913687220081379659203694490367020243470074567326374572425125471152853844734264948055728914727830642468949031304752881878923221253165166980171911337091712860238602685558668286197787487111002408615714126525349133941881017243968,587657109723367414040098027017552939347361157940120409560619165619181313692460549688364650709707112948767473114875180610450098830361601394953883666315622438867991297727625407430521918466423485809167789172428293855206974294592798233313232105672356423338851204849617423762963897705215793670620970192653040070895932196097746353762880,-60346593189606600481367890810587088809182927131540533110065465580665161896913975033062165246739784464745777690620522261772376154150648687113278058026560197866623442193800210175032056555855096217645186730027948126825559320513960975586880212665733653026357286465085002354563392263651914098986289454023948837228970794548919344620752],[-1126656532078123071724920067535100161299680877942712190877853627502499315769741707431864893333315861988572049241373931581785077377127237247535961942706398550433528708862173182815887236431415119149312649388399800853046111920882392037184288726174032046392254081234382712559510461010746833630497405723391766678314140938410794403707323904,-346590458120305053456739199521256430766510737462333206098671939203368932805456538262017015872787232174005697485760596350135633333270590287736784899742356370439755096611317475549423900292696304048849020072537737328564852032152488138353541744070211718592041550172933409448344392205543268553698538201468037821243007093216573249579505664,24106919865736938292636192641344645370308442701278630134903693743371498488660824414816086210455624455825006068004667025103650258768490980253757455993354422285493200728089282440450344629473827495184580302658862162391950578809268346616654010535713877571103739952321377995603591617590196050423102371244100488263967311786010378540395520,-1334696532128957403923009388726755882747486334444825929001003183640981951683414865269021251265735062695791454074109583881285251078741273925711706131725042483966931882221317480297735424435241257072307512628031145098622647280902536059277524055134976192986948908930798078057344844893424793189448533933596426170006074816229088177358336]],[[],[],[],[],[41326572039196759480310925641993025546361211108934555453258296457441978567635979480057680885822011748115866181625213240052805922440991220461138622151318214086094903627816982778578522475511058729053966392605343086074682744072343423197073490030083763035996649633303335188381747395029000078818399968586344757297100919750408740284473632,38730774875559078694815946791044804181269791076839159204433304926647286859831948896005251345936133759660430176607190638782919986031347488317919573559747943521304227177094859174886485828239773337749593414938899747026251294869489970667278743050671423948252561901583660191779494604853983089915073302965154266822277728574553813343696288,9056446479412485794733300787205326630967467392982216979661119605320364132851532046503776117051741183374908907895723085355467935348265266131317583330907545683952366276597200170053026575789371018702662085719718185451302546862953080592455756308183142141699642730113302942479681883149590425179148521619615047771032827051987263516310652,468037238367184115155225000277447380344512340677310125444132768062080399343053152654773383354542359167591053466754491016010017622909757250763973658963019581962115832843163625788141132286259889313394909619621487383740618097817345167566170776496281271787378389687250048906024581251264625900708197392847285510270497764021411086264942,23441972280605694900105987879999270661910886570983775550639453947422869470160963350416091049438176168787498547111545339907102772545347907583091767523731989480509134254531939793948173675144555970548445142029466243351740041602987943965088347473892455264319492189667890422211789727898167955660528977020783010843634582902214728112474,1168485250170523692597099899892377209937218108554334144771199976193659151337426549551414131709918421191545023271012714018901045146498004823158818814837424275115335225688719633563502074876191262806449005804112445627125813247954738051506823558710947788021258015000725256387362278099549365296303271649683732474477346576372812995680,74730760375673495079016300473148861445378693666817886170780970560119505578646453108404754883106845415935245789403493926380692906845916637310272929792603819714140071260131566765398039766270619002210690860795442607456298670485328904299514610435185494134347622121074932214452668823263604085980834631235805587820049138546137224000,2654634562575833740503472787821468136553861332073571087551901158022570025295296843779695296200375700163741508480550633734361236611019397269857060321853332290392277249993350917605244661905889235802975704048054971755460233929724717475407118955881129692741159758370504616985108097975463792665934032597906810622438262695430076000,0],[17074756628610594807545380331713031978296301577304708275502145473929040807923060869855406769862960821386738082604214299056535636253673421175762337292850747511073835639552370765517860986438314672383601889454007452431930745460022333938739885433947352944880640285039415285939863444418463854010752365974343936399854890724402683815432160,14691721866069947704384381559318718197158399709336651274699470484540577024410385120915955743559900181587547399701942134489002442734067016594587446324378900568562419758038978481580358051327293020664248904612889630609823911378372749873614781301697224550497017831064658562674008886009727041225742718082655210294103748336754834649295360,567247333376999446023434430244878898465747001110205327746508252824816012481072138281166998982101881960874678426933384760818991503515948074159322362156792153964578948612156575539309055652291790313198052560186902736424977057551531910387361476466264967250981047332457749966598140393082803524604863841276279540478864182145426377896896,73630899007627215719783403775934178557769086449873323661395466823350812029002254709020575141186518082198634400368533151543870408036439019057009756215148320080184194621064870055971489578218981772137351793496198952056858449646633410609111409926909516764683454242362251964179214646593551644162113068992816302240453254208924528492852,-7685564173164552830607128864759277759480456091232175295678524731379668835879370716715871137768023141637734243110793812519768841797320786916734472352086187280862451781067478512365009975246230354380759957528148539425994121390347963057801831456623641391710692235883385545169688784932887544843616780371503924556782068252061838446658,249813905260201581424696977757011687501644159804849596842394170042163868240194411396258951461661440911882512911647928660500258435825407931089245088104761930310021004278487029079022823605142019569148470253283881388709610596635161692194134665227773728153444563943491634115659437164183377000829686170546577209885106405336809767968,4778342212636500732906251018078642645796950397732427957593422084440626045531534318803451533160676260294734715264991140721850225899834915085742708579335998122706099049988031651689440391430600624445356267286498949159828421073504491455732814120586033446934087565066908310573194576355834826798681258676232259120388872851774136800,0],[15664466171577588371973091911706359158629664008915934018022172863396785419831619310088809237583100132826190385312983275415789151468287193408636958627128397556157059291117968001081605848212491353936195693861749649364250311409469265714468014351337338416666169519194857943958237377318556839510884556667736488251832414048327191243767456,14355798448390615415428337094229578626665151962697646100794073613025405134763047600773777275892555607933864311431173630643050191082310709823310162100875312910153502857833221154325601731596080542397896679998759515093536445528768288518369827225055719762136889759135806852148631080660740899119832753635786496459527145349099004270648984,3174265177772162560464864687135321074265858385456286292654182768537771625624456201435413237184490315509456617015176322937925743079065413407029913332448946835363312227911421345526164237258435333228554810801339869176912145315805790592390130888228806501495587677018219795053804121030703989617130689241550032128996153582562523182067154,-131754456820006847101617385260510569555350964586804679792634893320238629806881165450079646263509504731780077250011680734835559333353871487478997487402700268958245326986324499688648567520627718302858543129006262575308800265827739353281198290885350634344876020127904583609208698557766150114573320290208215284317761462628234995325241,15110541033713248907107664236433973633164597451638715565637294476331926499141049970873952550246059166006123232261518456081700549826719814059837763722330112472281050501750397184499892454656877817943355579584196826601677717570966478683588602264357157150360065774322040492063288378829067205449083994888356860596303318213102519923975,-46754611761298816991443540384634521289979273615172375250787269882899358914310721361869802224019894766109801692964328589542895475817791838061114938824330219856944697610944243960541844603850369202998554896018348383591283864575933373798518165345716155128346456398144857207148056730316983768045341113992554921926702293911612342096,15396880462939835694920142169364515192012395726026712307801026716530906146712721693922232717962179060949700749187193675659295172343912504165170949866749327284275208049961435322110419039054157567657259083478718836181669356792403361357361289944110552217898726598548926778513626968257689997462417389067859501610141923633494440800],[24799524693006548846762893210001099824746556276546766953514738251231201009818876847121884060724555792096670335716131564240175096886859259230808180937493903716945758204582644084154955418718919849168729123432711214688936193857985116788228844854984265905488986742884604492683562443467737513629984349662722340534273000877833930123459872,21125340894977436933653157038091606922657133161191202557806926976180530467698943858461316342243918815551683193950431980987003238156001814754663678449188375634117245679934651377074448639340324230614838688817112922856186071544327282926361282726337713011601836265029800664999486434303372062313883980286293100090022478477206828878416632,-1341742233525380037994363912004492499806652080943950383931127201511605404758478191755032052963815748403167426823289748273112999371914009296797352018838513273882249517302799905361711134168842987965367875683167585597866005923690276624375779450554817546612059625834919866200594015048858152115551649618395228606167534505403040593712288,261161336570124700570865684105820512793489883164006603051582699885998638943329653552553794254501803889647733022076450015216299822852252251883303251703396971137202297221229691936907202726613483509380874753970953565066079749762910621015075982880736795519373145075282002781010492183846043139307860415277519291305565609203165480232736,-11308684425731286667023013440455192322222812024484524337575146965524643534817986507233538865045093858076024884089506919926449328445451435653010965154754744962683413760773274664056155182229847849235223243926901764852919608902882190197085525884210511721111776441888455342564417387765761480096215678800661846911154808643081518585247,511070828066725348375939044970907549775970734843538887502905370592190328149745967092782399201211288521452509187259714146835038921471314842849023594147997879984598543569236800293431127228720386550754413378916948152651100456736839201884364126846377474961780449983658465523695976146169993622865201591720752869830184335715392716736],[-27488653799580517095732771453612830663059105112409729121093899318674741907876584764598086693483426793387563928257821663372359949095926017956791861727472270842041226030834880829434379478823617106932561665708248475852075864057173408519089051635429012862245318170106988945448931306372722815838691252935709463966890022629163668719250944,5285870890693951824503087559860076577230122697731489586382042153062411966978364181359279985712511221565517226927993285680120181343759303240110737310828294772400599463887596012525312688914602506986295626345957912225345870042742257669370211010012737580285137295294220703629365837682120963347577731606749129496809854402318424400540576,3076373358823258982357681551695438808672549300585095524076290389767743657991356075957078810755387004694789202788658449126774898227849432460828316382124354635811886791450976452890618014074732681436499497025725261705080710363115316334408298710904885395389052874984213342240336382977836075795922566112194618838529170805536278528000000,-248576672252055146863570032753192884407128583085985667852084441116643894961589675036210190669606150342806922676400665001747726746467783636381745666280998579195195404448025758698384331479817747948877683643355315778328268507740505630490313694517000512973699417517000215411893968692740644885107008750901086842895096242856319907840000,16033630364739033370966008839725586367202839664807881163628196823562431203990273921789649679796568559806258289964920773518905352540285206465615105967981483723558521613311087282678441255924559752693805647910471037980822393150147661832536145936724736002290086387443259745592591036274791753525232593484338206266090073936804639692560],[391225549363442774198923340814995564648102998871829866623232553572242341463544595034129011862652448251640706664136771483913768420189667568421445526592332423426975296292616409804483111080765060312295247140386650527318554995487627024410578267696476038460288312515592030654480353629499004042137304535686500354135198967573089462812106240,149676753411316788415709690277567984422714642477261144358145091971260845133760102770853281387601383684328205240801849150555380591206596770977575760076351578786922747706308357076953099411508252153214826159654332886821785246962877842916253779178249447882945763768576545061311737665695614974623696448652040181163331646904651121438678528,-5114420094137942337821117483186370361718135651493728834785557084496709023712411732557556574780868591826703849008145171734969394556732956639225041559125635931421541085274705905664860522483134336007330226694255906816743329533612218941154941325223507684411687392166561933469604881583855783178831214477165020663673780117652389231015424,439099224635545355097090782967764764358475024667679277526827751035788450987842285750077687350634908657721780188329384309052133015596592502540671028190330142692232982299583086025117748024191002325584826439300207522755994121339119934594657927766981507526701065697804744706183105381338321204373163807911599883901004071146367785318400]],[[],[],[],[],[],[-19935606180598030451209108155211956722939742197614095108037727737928697772369384579685578184500634704878982548247590853799769067689898570417812364127854789041469451633701028443498308019378722879188559983861578224913544789074437446653200818122337114405601180357311044830582680403418813773459628625743488267635976263028331277402068224,-9483440576490836533986880014414870354022990231519922228449542765705292314261627062685801756239076861209167290728281046551488665952725116468516809950316931053300504430591235340401552290357402827126285259394782100318589898186746746488257407860637536940455628946916077696339585095959590046894260864703460467872012177531231552665953536,-789431935608812811299351032413041221192783749180869338713591355309753897895074645006135618202877724353281528515289389191645719995138696202114416755024906675063056657020150844032561952328541048934538731073463287858433091186079643067194027835452277667159558673836533670970377644182786321400212825466140320688562049690716907664712448,-145070763986463937719907121481115071222824542565560791257018276198316945632070557501442251461760144049685996077013782640229122316312321501205944178406519156679891879303965974077236074942216681167978389971222091348733202231150182128339886725359665441525833815633209005002504125991431446832837333917677503529045561690867609470332320,1484049366068621709962764656231834186562930536163621279344863049297814188819541046611288177244860433482691214706669344205602407174068324601323228986897172527686621682056532382286442994594578637577821575592400741070588707700546566348349880113491762320327449419144871392483726444385069387926703419036968786141388083203994033858368,-158249463141515211044975926094237109852098103599499472791726342247563073429746304217510905915638109281911708866577015319598069888591197665297437608812883401778337806793510803925881726106485777368043758098125995072454714118722080293887535133297542752411508997572548649184197490618743699827454170358353205255967133308423343821184,-8494830600242667969611112921028698036972356262635427480166083705672224080944949900095024947841202240523972827137762027949955957155262071263542593029930663329255287199978722936336782918098845554569522252953775909617472748575119095921302780658819615016771711226785614774352345913521484136530988904313301793991802440625376243200,0],[155899806099983633429390457802261156856717692562575526013782632615327042391606680887263761372949761647006057867447026809269826963063002849925270144100096509020105139821055995076675684348783616394556360873500338177773404624073431380485217970057627148398993623064427519855261697178574525223306378965389845620406908412022880986447936,2757259891979419229289000532429162227982526656568023586031326026204114279587705135420280533276352262446308364397389889365149276373311439675189456679675824451189764482908587670559458023869808961185457250603188575501746572989526332662663777657731051257949779598026181771686283231313665890894831659863526850635146690666692498716176832,-1559906580437921023894498794352220949749699833676251237536261848845468921955113496334293165104135367867464183647427533321752281804664252678869555830994732497954608069439902064767422110072442670314209202763169460520027835887726816765732097750737698077717969286296930734524736013629200263689892388344650106964619621360671738548248976,60049361777242454750940213241499730618659618719074127520998299589120089073175575632378484902579768770199245819972652475354781824095214791628916875733213091394126151779615159708678547042058116278046155243651147949713637834943075422995825804701840334947513244833730524720399165845632726005285273145302928080852569263955100865022016,-1467173658145299101890454509760917790272195387221761017284624278717179435819653142289170322503151297037822727185108878519197334816196108966764697074914558137465869727267740841346837022384640649033132306828617853642996874721152268041761819845717155409218170071872945923203690665944909655335085917203701584069672051286845514670336,-27472073787928439616309403376845631738160097158970200474980531505258522207368919166702800378266902315418889662551440835512192855565709585646325991658135402288025394557734783104986800838510224508230429915163981175342722433514525214952468757839762562891464500371180214945737802381754199513878122318843626083153801990158613595552,0],[-14263231812753507382511774173119804454427752584653226955857495234489061029919989398164425025246782395751551162199842799438932995898891133043232815732293832159936506052357564034442948067755624330144866029740598156132374953373490087241057808584504367602268138947469025279339140511424988494179708073144845681277445335394749154015897792,-15674629149629521126658683976499678359268786085879978556509691683483113504755674882028596700577970462406709966079188112079570336783583293962433037163003573990183069691317879574563225652813717741882607241504204962432326961460678675855483088249591658739235559728511808999205982731392922573833330356088279530793015948522274102578811712,188827625505728840304093803142121927545864539944533299387819891732370290111283354122501562265077349720776889415005433820601726819657263501351029249630241838534767966302532304267173742371063930641526028814105612884590098643128022218959706331203554731343392843645920507792805779115567746967191904588115726723188980817008699430093744,-31373276667688337957928054227211065791884150223215335291028930099065153701022565251240690468269161365752222073097914307812667553795767062944695708828749976053463261935312129155220378297971776355710647229454864317843646205076180339302274837947247123737602876087733415332919122060078747806320086914282214091651255398658498361344000,924293043368423418518566471200130259778577045420870698071829834949870023693468011859518150307645527728748663390679254764465980867178666835852068094545546474865380492727370044616599529778413623268102447489812601557134408625826402448675640396759089960401136715241874397983589186029586864794753353857966944042976657660526634352640,-85178471344454224729323174161817924962661789140589814583817561765365054691624327848797066533535214753575418197876619024472506486911885807141503932357999646664099757261539466715571854538120064425125735563152824692108516742789473200314060687807729579160296741663943077587282662691028332270477533598620125478305030722619232119456],[1790112174889454228929716206646328906569360341376106842861283347101441363671555156088319851087087180773514875748122506586053080586540132405927834432748510659356246000159747533241169579479099687928780480731394910928807860698072451583461719113147055390884771521368944137306614015118969108327891171014229402652173545086615236305371136,6430275152486575109940248920695695440777477785762541817614653896265284060639459564596011003971749762782820492774242728975625153356048753666870946428784503657548902077686095284811588119674310360936192253759647416417519671564149428310407241028406697342531832784926820027867839479300780317097338310375511841253367615506351861566218240,-1201076287537497630018600134135002653719431193609238623576492594362957107560760387401332877152249029057925951211290799086585259676558043179124911626077856249534603365148681490464385430867453557867430457147960604922938508391896360680417109509772891816423020570345785709970801528704319215330106848338800756150310474986262099619840000,84138585468503585425202196247075958670095035148841635904331033720982764432683764499190299558851381255669100345193889293369067311453864296358150190693953893933070486399161014899277478384499723820463368880968167732164824518014677851150178775315829520989982768871706565188237155244960634432302783341995363566263438301414510218240000,-4076109545173695566090281915860684751834767017576152717191421198009160600505079683446386384088648072851213299715515472007707894885742640414901134838075374431806608270127336957257142876500753733981633897041062972971242906160329159323548013430704475299709210796976266735157012718511654434161112540153970093969360781383772611080000],[-325176510896822581598985130979090871083309583385546147934893052079435215434918627008694473369255726967680050392224120377352433887420884799097457218019020167026094794543442983301640597286450877477071744256422490462526978583932243916370690914834694032522448322533098163268676153164476893680258865508256053602150943088508961299504492544,-44492633027590786145014206842963694840733651326921915143228128126275956414108363796547920841979934792673282582374618754402251268283995645460349055195097928284539623719861269383319102091142690079764849859800485361647862510052083515818809676348967718312151741569739282334180374205203781695203226649366752569942458930667245608844046336,1670757821386763379414203712828482422351582710192149923709639306282133246891191775288991986488397656310668708262679083198406897475081304671587204606547233244430991295767590164962190914479316540183630952669431040344085846432860759651150962999554329885577457715329471767315210990136834111411137415571532007269844702059295461683200000,-187858652767475130981554473348558828030578666443107640290963742126352423286241728251805918465966411604498031456911294057502755095494839116301055050216308816108388255800972142540239691291630683840539241420776474533397495878287639164906891000977978070407373740939653803002604855105240957403797109837992658414924457478836470291046400]],[[],[],[],[],[],[],[16723812298381562901027285314082647825993544664226562831577601215129724446726127590947850934536486417760958502849410823642977888359212875057959458495369289837448443054480690530879130835357666336601954017516810532507067873726422595241456233482456051726756958195002686883603749686010990239300199538612667476289125479515378788824592320,57201899841880062750535127488247383873793748828982327900212354011642445331166079894632108782479700594553114337984694566781135430791254604968463464331541353237336278909695217312716350680440789282681813577690759876875698412416795064183646663170595844228566607121241068803998588153369212373018800173727209903672705112348066351636160,706240397675495055756651142107664319974709100041185802051637211702833937365794606995137446721423063722731551678001626638324530645639066964992235558843644883845435908767525953257173338150510826570767264114606712496424680109937036401559118338532434531980494844368638173157964860269486007070813619385486919590016102832736392217307120,-5986940508027933856668810388375157367108093923906462286236049258584282333584938387302170576106385197561685208157881971170329733756392956536812286372856230432465950589463708023160346954909053768040792493577959290190207152677557218478911587014733412866045660829089890262247912538753571075825810889483997874440358907131458735119440,190401299314238207728770697109059703315416904333982267577988912684458312467453253729039699986575321225484727232195999125189730604718678823504909419773417537877832790679939914054325426354992669898869102280331068125386653712119617493356456633857012620879476493871741029364970124920477455905395315805244807840659946325725722984800,53092691251516674810069455756429362731077226641471421751038023160451400505905936875593905924007514003274830169611012674687224732220387945397141206437066645807845544999867018352104893238117784716059514080961099435109204678594494349508142379117622593854823195167410092339702161959509275853318680651958136212448765253908601520000,0],[18500760822716106524286227908630697200780950690375458636691415526517179536714118159960693285058108299924348766814627362371779523231774345581724539300591822297750276693534842499226653587639917982536673163229607775459734819098755633681100435203781423144273533384603284812308645625972395913686725607135377806279506617624815299926016320,7359281651795746186004222411783470333808108857856208442943661325745352802954868865229006456868121732995403841545052653054371577474220502699304068734218620162599207254401567900611530678863577416062887621227285358988987382130015072778158017006695671015040090585167684648006503138703894530441306581645721246981523332889789121536000000,-161894355188075923057154663781581763270595484813642913094032208105843924438232875048229176123403670375689928082975555218804533350234489276964178045704608814379112463137209273057852116333579143130231318260296031337792192239260323442441809364114844006961348710307730890189462102184350324847125829881879438872176400174022461014440880,371087586532755144571365838843039146402731108840657190493882004990400874147584506583528801498990255663808958906886937102747449795866989642979169567962939746588977028541338352178883665765910535397277358122223394791282416806726049689035313501180583552573369849330276578280973426380758395779136643007957993484447211669272156866560,679162277126711937920417896705438570766165839437567745384838625593187390821740653343471567124386513520053321032147999584771673000083562291245401462143218953418963316834294717931368136435792995878825420668990163645224146353613461529426541103936916734613109924883954321086035870636513773549123342411234908238675602017588922214400,0],[11749470168348599043049803706249820688416134158440476799805750175242935142383994348026275893847505470653580713161105054157300839830929518595602878983559642514412493824342198787190338927396192862913305503604364764868204054076682999789875100655483678539082937859271936371600823825318749670542246766160088851213562374163129419776000000,-505150974229358260509877152860183364782144087203189911983184527535605951079995951482464955688731625600753418089771089424865593594157658354927118323797936855763651000871549934721942431290237331213604323829092698328626613318441475937772542877653341641703036938246151009866788104525861768316018019817564269527225306186834829834240000,183451320976271873156433880697403709613056664588910962797291972371604099704290715899797713651162263494765234531562682047908432196337699443592262257377371499612244574049044989202323808442739894393740755002603515217214494725548197002309526771873004198038115795810917186410744829672937548609149677039350819493050975556458194595840000,-5634236775830201712057890263846078854140369610174393742773550136337126965482735226809710066015681180272474573534527095646159577451876983662568276120709266538257867248575499517735377999642552631345656561424281664778842224118521065189710435810696920865009992032197064414585228807561359091057431086744661761479925967942559472128000,815221909034739113218056383172136950366953403515230543438284239601832120101015936689277276817729614570242659943103094401541578977148528082980226967615074886361321654025467391451428575300150746796326779408212594594248581232065831864709602686140895059941842159395253347031402543702330886832222508030794018793872156276754522216000],[462600584629019212529401028218534042253751475775517318912401407323212296847481185496050610244246395417810213710072070561655622859238246950694069092970439862070882629699649592422678373533584570305151434420862242831019569215243966830392374322605973540889851907444808231983773460325071581338932276612546787241740615716140877711360000000,3791267863421465124483056443317628041149065133582580136470770139497146890092089893138903223934379731056245867826797138419864267191016836420373679160466787728590514186968441234356358112788501637501331340700285695933710346123726692387983700944906569567818684718227403428584173461656771446578296036697866748523758376522630314086400000,32160742380595151032772019977339385901616442066700000917565538177709831100169418056331453105364463270596735382898692200933819867374055051050767202711194305088194727330416065544634183745903095066058798879516460259442885931040631153240807281884591421526468397747248109670759893618819300900045875673710108986285431945838502005760000,60246238938360801018297888950302720654229585402474683507015438189887412560433086574167269946850807097688055359507352731033740725704088983422073586368493471333227525107459453292753485355291186628181204696133287333578182684089314612199974225996864288356660334645330504667659818932820399581980138048370679562053551553909547868160000]],[[],[],[],[],[],[],[],[-15310722582746571454578034026834410527777203334322234464258554524211778048741830593309552366184342516003451462760529381550128656090641298063323348973984342018459308049325372883299567274224884841209195163613596880385117817813148934298962977545870616770184437017800285164006448854349400652565655807025432950763844155190769040320138880,-6135118079088067180954964157233059796510399307885738871613835488914696253210401116682764074342307374906006603668449673935399208287414656539566915661258134844450420727698333005325573512121634241821553394557604735028815646961317257246600668095953329411523650449837197200880471900629966706128072161702698994550334462196501928479334720,4929977695541224318850344121005553476553662570999767450842227971502399942397043912264000944242191265279148593344787189762965017035755936118653057389949978194074485880018416645559495772267187628222600186724977568120355065899224308575867229652694778347139073598850817889382889372797516085638135231080085404478761357730406809647680,9086737366067125522657940620120996330562841665980385568980425034361614450254857902683235675997443046600574417719052666502975207947734354802292997569546203673617194580350526001272336661074822891251591935631084983611048199266642242234273022394722397926675214256437605364167035827771173231149138610297021661544253143269167547217600,-637112295018200097720833469077152352772926719697657061012456277925416806070871242507126871088090168039297962035332152096246696786644655344765694477244799749694146539998404220225258718857413416592714168971533193221310456143133932194097708549411471126257878342008921108076425943514111310239824167823497634549385183046903218240000,0],[5131070304784250044157529775124564285062957881324365447998172600426768506049234805421571363968491880279680753623112567881072219485593065354057471471854160956805800665571304485378745771537967226633218014584698640632571053372425681137894907114520695430373029942045410976203382797874234000989413879283606973972236442130900534597662720,-3139935487803038796911438962310841192150049468685898919827135405237657504445670559077071063198468992509144508783865604001913078201010413396119368863905752932603062548810773929043240848534831468857248152526852469300804314132720547022404213545580650324613370345618712111352997781875854376113242059054456404733898609381148984217600000,463611499569136712450478704277845312260355336249822570068087990403141971990445836382086194550656146798038525655147568873687818630560805987586812410783643477654824047176805919704116529900210707729211161633772101454127380741981553017790252698091542926963755789493067467343895972385016721299186913176217482858687346866535929323520000,-19285230862248951224796305068331938356578213264111735236251063707841540634913929795938448020390728981688841788751269491077348481945791922182053450760059465064355063963192993041058883734364555316790031263031423539180375828478499612065774598444090927027794229749254729897826254991623539122248156898647330582533941867024700459008000,0],[-560009851380375592601488636783284358246423236765984116507126885660500491979806355732756168153107844293143122158790772913908265030712204805204247374473515528344646462743762751090220265440437789934713027156877751399982132448493921774009809453091185922237148198656366381813206345252896602668495532601988380821162038341117031680000000000,22881243639451265171213430418543639663951432666496261461483926936632767710304383688179003963183475429167656578962314194052644374566551643129491435571459289215455943824086378318399981279167275813878335006111408536862440287531954748858730030903204135218490532637568654120142259480411599462156987716105048972421276012083284819968000000,-1131768798664676628223313998138484797718613065073811056144452761952065180097580429068532543227954513995606407170971897028308130762664871964479001808640642666660582976370054129935449456766115676846475632825928405498966449927889217114869560903644498443245958082908387732411208232956820292123507302055767119176900398431351429703680000,-15061559734590200254574472237575680163557396350618670876753859547471853140108271643541817486712701774422013839876838182758435181426022245855518396592123367833306881276864863323188371338822796657045301174033321833394545671022328653049993556499216072089165083661332626166914954733205099895495034512092669890513387888477386967040000]],[[],[],[],[],[],[],[],[],[-9812243824810033514084511917561985484638567748613978320239340817817009674268110234612100570618960752386654999961575004504207946893556921829700538731025423652214908837246875414389013194507485271036374391928030757896767946881148526129715545816942115293013048154447805094044367523203458064746788844665919655796189365966890773023692800,6717839213559217758625721055545748785323256836552525445658647546409041609008562517952546884104081615183869426944291701752546550737308902250706783174534345318622310353667515120692253053584741031367790181630237222865634037546560692850310781491830584625941367278637361812104887774580169170363564591222460945330747082582597077504000000,-466401626961188766506470987283214224616503513601246008241514017574544809030287447531996319845049210168221363189212973639026921112258248749332350631087112336738540578327248141373826067841919048255092560424035118132146999147573167481681987227565930343215990718359914845708456578340151678913099051194264888371334323641972845958880000,15609251227945902394160419992390232642936704632592597994805178809172711748736345441424608341658209116962800069865637726358044071272794055946759514692497593867506590229960903395518838612006628706521497139802563233922106175506781338755393859460581042593318019379218567147872435616095727100875692111675692046459936984649128846880000,0],[521496839244832139638353673766849489049971601885500484319262348276253847887876976499310859331008775744445080056098950469438539340457330715442348733960419593585231326385759918447949399942669397781215057815544331432055300848946920506157991596383315812480721961623061446592164526223419777121991740660447476759910590551592262942720000000,-26768768302532496951542800078916910290034470832388961988638893700928242904072678003182353217340631077378975074186601561144166071455111047213169523757024889543605327899700143625899544409051966839610280039504114765687678904811246420901722875645337080826690071855255653365186174395159511149324755051043848953079352715107830844416000000,1259967730182155693978384619384741450281585771791537670374123769747986299972946905968800810883328380024559730788836558018666317233042549114264816447625646991208806366868617331790181146734531438239531876367095324105696852584773907361240729742492785919575617381134677912748838976933203174032831899201947757311715927499696531015680000,0]],[[],[],[],[],[],[],[],[],[],[-245735069619243044414516705324276014240476266568300181362762601939568003931008488577631519934452784668831822366952031044919424498345836979591737707350561495538047368728487696861005808909659734528530501199979580690578835049203636034048227698953372378827841606005173812592795134383290197917626733898716065274645650582900164648960000000,10744536775708324842118660240308136736657642288687011970870056238884178016429480725926972480960408642093286348350333510532276926338158200452158815893632618467874405506527765680794408859514802186139929314465194515869089415587345785271284713706603335176643712524176736550598433729499293303203304369648491955522730499053041255936000000,-998992078588537753226266879512974889147949096485926271667531443787053551919126108251174933866125383485619204471400814486914820561458819580592608940319846007520421774717497817313205671168424237217375816947364046971014795232434005680345207005477186725972353240269988297463835879430126534456044295147244290973435967017544246200320000,0]],[[],[],[],[],[],[],[],[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 10).all fun c => (List.range 10).all fun i => good (Rpoly 9 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 10) : good (Rpoly 9 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 9 ≤ a → ∃ D : ℤ, ∃ L : Fin 10→Fin 10→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 9 a D L c i) :=
  all_certificates 9 d upper (by decide) (by decide) row_good

end AquilaCut9
end


/-! Development module AquilaKnownSmall. -/
section

namespace AquilaKnownSmall
/- The published polynomial certificates, kernel-verified for every gap at
 all smaller cuts k=2,…,9. -/
theorem all_small (k a : ℕ) (hk : 2 ≤ k) (hk9 : k ≤ 9) (ha : k ≤ a) :
    ∃ D : ℤ, ∃ L : Fin (k+1)→Fin (k+1)→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R k a D L c i) := by
  interval_cases k <;> first
    | exact AquilaCut2.exists_certificate a ha
    | exact AquilaCut3.exists_certificate a ha
    | exact AquilaCut4.exists_certificate a ha
    | exact AquilaCut5.exists_certificate a ha
    | exact AquilaCut6.exists_certificate a ha
    | exact AquilaCut7.exists_certificate a ha
    | exact AquilaCut8.exists_certificate a ha
    | exact AquilaCut9.exists_certificate a ha
end AquilaKnownSmall
end


/-! Development module AquilaFiniteCompact. -/
section
open BigOperators
namespace AquilaFiniteCompact

private def freeSkew {k : ℕ} (t : Fin (k+1)→Fin (k+1)→ℤ) (c b : Fin (k+1)) : ℤ :=
  if c < b then t c b else if b < c then -t b c else 0
lemma freeSkew_symm {k : ℕ} (t : Fin (k+1)→Fin (k+1)→ℤ) (c b : Fin (k+1)) : freeSkew t c b= -freeSkew t b c := by
  unfold freeSkew
  by_cases h : c < b
  · rw [if_pos h,if_neg (not_lt_of_ge h.le),if_pos h,neg_neg]
  · by_cases h' : b < c
    · rw [if_neg h,if_pos h',if_pos h']
    · simp [h,h']

private def Lzero {k : ℕ} (a : ℕ) (D : ℤ) (t : Fin (k+1)→Fin (k+1)→ℤ) (c : Fin (k+1)) : ℤ :=
  D*(if c=Fin.last k then 1 else 0)-∑ b : Fin (k+1), if b=0 then 0 else freeSkew t c b*AquilaGeneral.V k a c c b

private def L {k : ℕ} (a : ℕ) (D : ℤ) (t : Fin (k+1)→Fin (k+1)→ℤ) (c b : Fin (k+1)) : ℤ :=
  if c=0 then if b=0 then 0 else -Lzero a D t b else if b=0 then Lzero a D t c else freeSkew t c b
lemma skew {k : ℕ} (a : ℕ) (D : ℤ) (t : Fin (k+1)→Fin (k+1)→ℤ) (c b : Fin (k+1)) : L a D t c b= -L a D t b c := by
  unfold L
  by_cases hc:c=0 <;> by_cases hb:b=0 <;> simp [hc,hb,freeSkew_symm t c b]

end AquilaFiniteCompact
end


/-! Development module AquilaFiniteK10. -/
section
open BigOperators AquilaGeneral AquilaFiniteCompact
/-! Independently checked exact finite-cut certificates. The strictly upper triangle suffices; the remaining matrix is reconstructed by the proved rule. -/

namespace AquilaFiniteN20K10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 1788828874585284660786895677420693398144573300128042695445271379831283518019918342018446548903754492375210000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 11 → Fin 11 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 112818200776382283507681278499579750612030256815140893531348187587811758492182279902965559534353403408064, -47177246891446479839576974103572175499481778507446656908993803062178708613909707320044304786969611804604, 40810239988110321479439049557680012810338225461793722440793650737402029619073663244033927906588865518162, 15005260724244690718093674681779696168578675509192912444022478233531282806045493389445667389476558809880, 14812955398888276501674107551105437371719335963437397303725421396751589350715521832733861313155932560326, 9942202577072595757841103101946110590836176483107157245548462120693984136431441436157868941754534074970, 10462584264887471747033563364819727889913965747037574107755446757004832447315153234690333055906559636094, 13052040644871030145477200395198881563107105167305156982316470330727526876568595461379255313094659439620, 27312310274097657227455995201583711367065529053887159300441463401033058053728883012593532842758286233920],
    ![0, 0, 0, -23686602222534905850825524517825727561887907030421715082559630616548380334876534794089984572778669806292, -3677765277515087598826602271243817694557691276509358273159812961545393970831839312855959280089693968996, -3329767214615550041313110625491299877225286209584466229429489347577776082988811121519002344323022435080, -1397104158252977884837354664380585792362526856461745842211205509079419776529696966450349642685003490436, -849132337137616740379202154657108036593965334032963743239385070461834283204691723700026034612419289300, -1388809320088691270069434010075609957479094435852024954360109457580844842735012293465460613461091386328, 2692345027373681160805338908362349747766760743778838570635623633085557284331077904473072541194416043088, -21122833433243069956496702392746786568191327305941834229212347119531596410583779418184848862465419707480],
    ![0, 0, 0, 0, 1262217799631784806789232085668620396800730439179083652142480344521976220202829353574779135774127921712, 949954198040638535050248237200786310358653338168389455373351468521397832527443117620351562594068703480, 622873661716645795296042144293440094130055469502446032492621226091876423395494635643262665333138181760, 734855517073680469366265374266774805519335786373536164872711539098809919933707024503895244729540981640, 550347604695745863878223372533552533074023113740929071701694552593965067262098145625874115144855359918, 154441616862806485850649913327787737143343296567015672067155832278533215029430878665706908257549660266, 12416301877788658195835283035512823246647483532859701155977719866720842204073180341516376730006039577855],
    ![0, 0, 0, 0, 0, -332584940547212123686891306582005009958181807107409900448254252863870689574739935241607838914477433980, -127916634864446806050522169091132035360576416517636949279921220077876257199937458929626083276306231208, -52024695394126017428152334170673786902231189848691043563849908192898653798352190523030911423076672426, -499280009673554222565707662410753371103284662331111579972731963131914330504452860419690083256717360400, -239251119557820777839699295744033376825611473550511101517462489697132308222876475457507101102632480482, -9058375609520572591659367668857895860465076956381385500811783213285833778877518515927863448133965219820],
    ![0, 0, 0, 0, 0, 0, 285916842304590428182022363154881033449653110284327033437824777113055280908796044858106538965209094630, 99914749657761064139744128880150884320992667060638403558925735658875987438120207657593863543742014970, 629351687764475145231766358119363632475804818521616395564616033794928896994553564075377780807499500905, -229311764040918785727346920256744203755337712556143679536908993284102566031460395631096579825478492605, 8472589157761474357572288931155155401598875502931008695090727920691434717551629184769422603374041563375],
    ![0, 0, 0, 0, 0, 0, 0, -109845069933854452989674482257157583810821575669163740791872808420741941995811978027065999497516187600, -253564884724235492923632024087264222573431082348092821345723889923119246082671558520090668220588858590, -129055206528996629399015066456697397343826685173666825378481816307358745143699984886696600087643752560, -8861523443174491690890528685784197606403348677826731999654870924040747600500365109064090783844287920950],
    ![0, 0, 0, 0, 0, 0, 0, 0, 655679902070173308482393489960318935809500600862961479124692107572599208210319546974753373346890370000, 45425798266238768604797397505348271749834184492709704134664354680668205387452058488930265705829490000, 14042191822285590070275670449240303986505744415961731892987470294482790436864880683891680212852718476000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 330704412574840187311206076368072350845969492720291282493573390723991505008895479328775557483662930000, -15823696388554593427985945206780939758588052214185114588821775657436511380463709518545528841734183287500],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16457264707904815128863881844266493605408572864662490289589047447541033347240982712308608038052506859200],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 10 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 11→Fin 11→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 10 10 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 10 d T,by decide⟩
end AquilaFiniteN20K10

namespace AquilaFiniteN21K10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 8784350068055072948798616330836192332416445715258185154295543332583291565576394415829882800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 11 → Fin 11 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 612544526944902291367721145992959817654891851676780791957247549103568868676890837431824, -72745606133160228925411472968020937642533668632109510804290660300155185828138197398090, 176137067592386519978656032866090668359540405672672956218470160813792232973183700440306, 143139729616787152007708461612772635678398086124023229958481230032965220767214482573190, 87148963042806917530372716322576106502189720938045229264887763216949307533360868745030, 46241189552724083455082385854656637780425755225386698706591106803944278595643340376422, 42499040533678990134725640236416912755309073814068315099571271590840943483580909728756, 94798623945951584911716738947518400521123139705828725279902499597001484764244996832524, 112569710712024007884714896561038560151965270717322598363823449587579434049509683144340],
    ![0, 0, 0, -50727285768379363063018266287817134803378175320262796896475880623113769238495106481300, -21848782599519115754051879875733410275807036497039843300774697142889058290323431749160, -8099121661025339104081181934344978004165829963629176955307309706644397204952466114476, -2679550439804240048635665144815150087171171571274284331855936283722882371162551605488, -88948758735192432617143274807585696412284347216269198720777745426012398295570155456, -213798528432371293378889835897847059299319667025236407010048397954913408017255289216, -7962667125760260926600136876107732409289213827264050739112601556438894979708223894352, -39644104796200022881966208641175172949132026299175523682897551058956339153237513687584],
    ![0, 0, 0, 0, 4893580815690397452875455808837700696670708046924479679892507333846578756253210546084, 2333195422282470362395605869131653886365229231681456263039237192017065894990909595382, 1334309430157341191884350838093517034417922240618090084289700916379618847759689999076, 2125792578138636750386139879593064249768580810717806106918233049043791772805027549636, 2084475956980486924042174327868363492863648249626439086375420587178845875959725432388, 1059681104203382878388504601713504708402021130777472448472933644086654517283996057234, 23173990230049971871935002034141786879809088441293367172599672206361754055033901553428],
    ![0, 0, 0, 0, 0, -95892072325705216147274682973083460453552171638760924293164136420801778354551018672, -246433685407948916926765193917790193804870130856105314476245110097796154985748145380, -405836032709898598698691656455179221349358668398255662275634756959407797461091183193, -406571083254006510844645102721313782523716277151793481696098089227055494226730568060, 51572499510939283682667645118456341701445966358771034460847002973888594740798444066, -24111184377445430930886619231828952011875237827063714542103191680355440993424884706248],
    ![0, 0, 0, 0, 0, 0, 261680466038323903935379388437372488259454080264608467180676041323704844330706428710, 253168540299053224861408042576981629876081545621812143359473076409038599196197970874, 831597538093014505121309053682640858193609753391873145051442747325943183603122337502, 1434692245145163775521930481830857289203447763475372190020595504156838044390718144648, 25430027766528774335824441568675826164309262869276288277284365398782591558764470048000],
    ![0, 0, 0, 0, 0, 0, 0, -443672449574829041094528681341767204126432702355736189558437145485165899854494974140, -789081726423598021694568385402324344812153058269197230188973039861833472300495544572, -1913467073371682542483329232555790542033413151322189712333201028202725321382287994850, -24467812635537100737086565793816403964028141577969948843324025169204063146515042651520],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1489550392018663077562878369348312091455721541070187773815063145329746784811790007259, 582482354656214072331491047845189436869334973014097139673497342199191974894807380491, 24719928142464926353434476354103610199306575399068845728349770170904238857153636297824],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -637152371235517078518648329017552943426145457377338494485128817657305443653330327888, -28362050022941855470485723395962907444421387091966368699024167957462056133910388941408],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28227046911949017961638596478123767980877270577898248897173448318899658847132859479548],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 11 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 11→Fin 11→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 10 11 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 11 d T,by decide⟩
end AquilaFiniteN21K10

namespace AquilaFiniteN22K10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 823159717456572406117151244628924333215410459173440708131564183099085651620499491784000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 11 → Fin 11 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 66667466414387269907436738981776533399003128701614178088970180100134820078553711048, 9461560929196156503462065698425106277290472494142228516294201754252210427295138808, 14097039363548033359483724855942415379129233310002925933843029140199918960106456200, 9677448615729811798724936730681960103170437314001395549507719269964083008236109000, 8219092923170017043192444180130708291827390126574998220243105698710986058547235810, 4410588698350369308047175679484567417509867442932917320230067383052515840582865922, 2057751054293229282959876763717432367448566006454179940048112960291068529126295144, 3561775670412350249402982137271298811334496268931092196820693158742024969253367912, 4020164530191501139949639716010922154059943634660306835027174504075496170285335700],
    ![0, 0, 0, -3791684980889669848878517668787684751498327164196692534771936968599065633824035088, -2098710902340328547036142876414682559268673191572271889955784761180008709504295936, -659380761041140240114210001681455579229766190513102110503191995725502369356702500, -37299671282062287769766614522475328875998634643079335660650564344285766715079860, 94259659487400178879758110925366166189012176302097205595521143480843146214838512, -108762781560787531629707276567508443256821082380484323404856302817468869346954464, -775441234160864787189009697721432058510908078790416784166958671674780194346433836, -2517886052940356691484842639006655215872610283848530992322373999471381897171705600],
    ![0, 0, 0, 0, 181691941673870055438270737016498144290641112443449165468917414337121150668662979, 292184230226601125306762571897804564588947957980927141116015811852751499021467685, 253714707251257490972371254046196399893969424114143971375493059992011812548030559, 90068411081119240499690421262021946631938085404242418311907071138772109875014821, 89563840482915240741281151186865724781208372206121651316971498761286674129933930, 326594411760465343712706327297621388176427457219427871570920523052133879382265358, 1664429215903086219637434257998246243880693146913117551777897606975228241888785470],
    ![0, 0, 0, 0, 0, -12086690558526147988379622745990725300104013021908976707016337315218919240334490, 4908024895617571469629619139431466875214641726060573156310308026114702497975372, 6840993702888648498646292091276909135564048921421605409945898032130134687229199, -11098279336252153618270556815984165574428894138842405173154739880823753222252792, -62200436135176762524187103907189873694915527085357454428661575345437259434292188, -1282033857723222699539972797360542310540167366679319290388745548587314883037827440],
    ![0, 0, 0, 0, 0, 0, -1945684281366201835723339413296014122039840429712946853142212670535331835238040, 24813248262538193401277937189094970506360621343064545130202641483827860638408705, 38595384500857552945933677550389784032615345737822416295914990037688793810779660, 21384894865035099311117593627002612165493338943370592813399476206356786329735160, 1199866587338906055819288189007147727318478317696135286227960583495834292250736000],
    ![0, 0, 0, 0, 0, 0, 0, -51795631584669428863056258014335665935806737910097770136603315519296649434807785, -27055519104870298830672747810368209195787929697618286321155855280699048826193976, -61343874861422532605264413845265447821409377732618318467050980105707577388080840, -1262030435339712138413720759843044175839141274037237984642301963147306223137068000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 62695417955498717701384915974864096723724546504582166116061464767701045210360286, 143657383361840427121637642317003729341938840984418920314064152217558125797731652, 1311545551252994770938643856859350445592542073699119065860897521105748733390032650],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -101683141325788867098639431640449893956331409706852168622858323243226805052666528, -1206368506257543702320941222038562696225136454202943577386591583193507162680491520],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 811382641826755630981768304901934326394850384793622867800271012420839643709958540],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 12 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 11→Fin 11→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 10 12 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 12 d T,by decide⟩
end AquilaFiniteN22K10

namespace AquilaFiniteN23K10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 23156990553414784011217820153152809592811433140135720178712548013640461197889538770256804254600017531605760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 11 → Fin 11 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 3504056448308105511797363282785560004248769934513020530521193066076032126829939716127387430752279612800, 161257745863230921042401349055414981727284465130470901471158252677019061428926916749789606626960760936, 305694267495558559011468459571208434508427488283906993485164397850340757309724538651226834922219102480, 247579230445853947609337310591356365659087966993093004366368807015994812718947477285122399262552143772, 179002765109114431698796204592837057704156000481113077564444103679463803086664005329077110143282874632, 82672698550730231941934573836353859341146419839140987533045448302003194610715031969479831263354805988, 27965161060280102034803106508898640522517593022376506317595512725276425061267203682909519163422205888, 27326430765072125969955439497955554192822061659207372469887841329765035521157251157092972177367469960, 83343143139376383427391519334705839382313709266490488454677175378590012796263950696610943136272479440],
    ![0, 0, 0, -82613207378845294694841334421177564249256676842490323844538595493617483032851491745683420288211336368, -40750425268175005504600299482523134419213548020217821204685090639816562150438754596198114391458848960, -16207127047258074422139483452309316303010270422860145265374577561556438251629447557054697056135970592, -6626113540931052783431179193037756241563269742871742886502991435807812488806267314939058088483347760, -2632695019067788020960028918128229594479332097638314855148030189602268441195774567489957134147040964, -2649497486968960155914625669084553657865549290096945225187508129229163733305773495685552647353809728, -11423658328110108821381229830943957760408696586176420572292554294356065429734767141635441394762720352, -45848055812286090736886207978511372268734871453413131370028278318964481143652937140603356183533953088],
    ![0, 0, 0, 0, 9970391897645638302026947768112442248940034597398117870223356014526098494548954975804551794500694560, 5949495145642275129363858904749016306446770300939312951546170572689375068928191197756165181161683355, 5756159405287307023659149749025844731254419002916927102364779256926729633013627096403480958936465402, 1944738605409554369934455015382697777311790804514521819088997304628853831196512360628647648898222989, 3533663136449056037589575630390847527030372170625354277880429910966956390646333746926991493171960232, 3859929754274847621396241264904837809253297799361941301401290979119427839395147187909321661496722426, 28501994107236128243420151037099941449304205218398395918053188013283668473146114313518854528867648900],
    ![0, 0, 0, 0, 0, 45559452084885254868485027239029105821820807591644326770717016029470736640803819850952006236384080, -541718379805491670322788362651941785997116558982146715546793228655594521803479844309641782204089832, -571052437792247172663062673847177870812448356599761624017920674585810820570509183674321665790626466, -43003751593246259636719538918614918027052163849294931028753380909452307058536619084574071814058656, -548395709431396208905013174163610098261390500027822250584133924471813150494770946862143387557618512, -21873002129265562270854109067314872283500660876823548105780160618086747717516551902022640964572152640],
    ![0, 0, 0, 0, 0, 0, 582382663349199086669734920149927814263285455924784167198153040386953373390613596682415781804543092, 202912625568248453542071147314570351036859278062475825777278616500088390553127787856621563678650173, 837661725573759828370669451636403321400712655180417764188257540912460179582465230909316932660901200, 1424924639977817496582438134692578552255172351685238381064420457119491355483332719037775264474194420, 20734148171031210969041339632294657141387925349555864938096030503571343600210693062944493990278304520],
    ![0, 0, 0, 0, 0, 0, 0, -1884292574262329515520568546992884989647830192881843430632433777754199457204516702941852214461765948, -448745703842580232723895990632063558030316117934041838509515528133099078802320071844356293711473856, -2171490187452098578698198137552442054681362357436760092472264337559630626023286511816480803738678592, -20465450063503463320603438173456710941129402066866122882878057837254536291793912553808486987392287840],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1674220598954606854799722464327392808612268088188626737204246121922399018391577991455118189751155360, 1874897627565673890424678761454749098762786084369660276541281664728629773086167292832322657362147306, 18384008594705368614655575322161455428415546802951959568417853609372680075251656216737216307345281468],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1171699254026020498185742945850602278651149199168887763890315802871364293067178313568602300271217792, -13604698014596179580442192286605164925233857762522147148238577294547481477274231792612325680023778560],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6046871506807905130314765315407534442890704125740421841355761232345469262790870813565599223704219520],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 13 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 11→Fin 11→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 10 13 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 13 d T,by decide⟩
end AquilaFiniteN23K10

namespace AquilaFiniteN24K10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 2170870441768130437042021529379482678677532595797902406504599330578390225352676597922709527730348800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 11 → Fin 11 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 367146703353496289844316390002675199943577986568472248258000539240409072697067740556425898990160, 25919429183425475220019410294569437197236851598392651353813980056717629904468411537382378900100, 24215147564370972199993629688004918772528600253498462872935105445894024199931413278444621117456, 19361481974796670459186938016847706500149598900781331004401437913110416582381569533043756525080, 12772275878431239579194076126726534561226243709280708794257469171947976617207559497456059474960, 6082879602991078593503890794871371669089189509288587341025981465397516965452011501997899265340, 2872550287374904840369776652850550352863495982518357069466838000238919970345271251097682047300, -121620058577299082689287462627689706516031889713546084950758895637269801751894019721338569980, 3116028515633072477467179002015173587028921668918380264857686442720753432296678667069681693080],
    ![0, 0, 0, 86411794186128757878644244923862486169538026625774678880501513809992073962886199744567046800, -1509391841896288405745906010092698382594106414303663878562173445200401624055478900138678042144, -1010455954252892914711742704488357803077095903026024656080907923409096838779835758241036016640, -588306014357880482869974680915202581357488220875645910645570380590712446277084327646310765280, -466619777308813699747428306978102319213166667200069075633863049603700258177572276559613502030, -575069431656061061922379200992824509873519201290316889504758303396878766832270833033447135776, -917174855865541725614298209907839491788617922393245205995544449471884064214707734696655456664, -1636813359713299785490354609511438802167807839691730052963050137200689254626751444531190362880],
    ![0, 0, 0, 0, 1489459041891339297248198982045287916778581020730149081252044294902068509323282752810295723360, 657351451829904722479928438098103152369290229165474465802832997801032821498851144798905023280, 581736402205593958314368934094595093824731471466017819665742163108613151272230948046635659465, 285274903767365118761319517085047083595030070082562125106572389329465317336411369468779836983, 366313458625889022841034622529904418000772398592249826322516712414795147441275161964515230523, 72343124815716400325140773729354787372404465022938682989375033163401176340850697151568584945, 1447744816151942395507804914304905472475247309131688595333904795871296522499204684015575050200],
    ![0, 0, 0, 0, 0, -167582315671879526705714648743641505678128320463258899163754142755084241055070760590628328700, -31918586635767407276318289743377580807385520504877586921104607008026544026411632497185597128, -48600066172200620977210299909509888744869357353838807781452252535788696737908194787810851818, -73969376484117279303147111140574642617173505477810401656113063981324507527890704000833079536, 63106559713614169411802257941742552149148738598425515122680054538243591310220769566638000744, -1353772147684096018012891757708979843075598124760082636286869648166039159225021229065855179440],
    ![0, 0, 0, 0, 0, 0, 106949372486747340416038520019781103370136948940460768416801982446533162287706517488013165400, 4988403956813629004350818702943458607945955260993908723980823470420198241560950165440463420, 118606555370928599914340880529115766535586508842530526582464456900862074082319106626962669090, -22226393720159460118962667715820699745907314406383498768169177133179908204583392272109629030, 1220990880865316362763332970732250523581006993716948026700235120442043814284282703014436864600],
    ![0, 0, 0, 0, 0, 0, 0, -77485063481150174972741876734283765613281435692990321851406938439245097990259657797222946145, -49035675164626071178681316487365342034301869274046610904246469503112216967300613082270441920, -44160185310534932334262629077119649137159424421327987562437882333266532559455808956470651880, -1084066159521349396150795024899728270585709286119475150306561788185342477396321591629261955760],
    ![0, 0, 0, 0, 0, 0, 0, 0, 76126561934515841914576783207860014143077770583834937311322233823241974040094218389813310357, -14273526962152430893696397642871126097445156251281295988783187672117228909936492078155149353, 944279374593164604151899124181670328724883223082490183308386016313416904846827705958001198860],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 35574564963968758394857343240936162085496207293279966586502045751404662955977533617651098272, -829900430498098172668741104505552774519318266082718035111026177346997881367592959495473207200],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 735399832630937821849260441588455798942124302577039974511308478182916582451246929106111327080],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 14 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 11→Fin 11→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 10 14 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 14 d T,by decide⟩
end AquilaFiniteN24K10

namespace AquilaFiniteN25K10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 24715145068922647331098278481050067908007645492031642754251645673257452904115406627341570464934224517891856312320000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 11 → Fin 11 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 3523660034528754396999024976119621381251473269695003267784021614865171889897869906948849344084402971608162134760, 687410769491308639037616749496891193879044965704008477548296508047715061961199230608929160130333326874644197565, 254881146962209314082725075951788722669178786516101941096606330982122265164974641232018968272152326393470312000, 155355969609272506813680409399380972061641012648607933422180555557367908431812988682795976662490095000517367320, 105481855411592783432691706200111147633233606211229138041837617686719435297179708952287098329274770337290741300, 66748566809477224473726327976260155925636957847738228112861898138180768631467334230827164336383431804694973905, 42496940406586971573090200892064404943205655192874502013529752604256551382607049698256248788178274912527624480, 34506103300893466551140432528079276211015809856290370782968959745577037602996713651945202877389454501653263520, 26816033320885495989311460652139694124130814415259693506759408369514610393997241078577793524502248691914450720],
    ![0, 0, 0, 26728757147094659975442019752504079520986878618875309822928698566434695459853469880668196885456988506421614650, 5015202671976904220781412066047930500945609740883660180403629719142029295394628594892217149464947668115344816, -4164254939111395763191111698441287404039160082068245193409382907828528778327397825229023981072575358772464100, -6954002588380003889078585679687098370339119201486064395860544579537548000116348146828970010304070208930913280, -7280810175769444398769788839340815064624182458265253117855298680768087915160023248192827197129599146324989630, -7322150550090414264974733397462934768441227735182542579276569836130062861061822625425021796223899559038699760, -8611629386304611858721248753549940532710508978120111088171377488632428657209190028693003677744156775449964136, -13326899466485752717446193612867710423181063057557086647406459190729151821686647669942956701754224800609219200],
    ![0, 0, 0, 0, 15932556992139925937647117974907802657029730739103336769892819380754974380899047543637799950222876949583335326, 10103075118362155770640219029278907353348221715192804487822869770488706443299037458460290511889665950560843610, 6947337870466911472163984547520603421617854114124917904946078656826495900064790807050181726896535352327990950, 3091115369444650105398311327140068060298096867369986728912248635825814627692923458236368809291415101709054215, 1715696972587409481474824127896138035585003299247308560516951371780772656165334718764753542657619375930923554, 4302853638541903493241864782990565547331345134046047443559623448913179622965346411385668122233994395680215389, 9075484330988973484177967533446769920856714839662375503296247667637416454741546358708570243302863752584290400],
    ![0, 0, 0, 0, 0, -304004232093333120810466773426174695087306358313197012044972282830069439197708863823342913606136896761301840, 68579416473524514504213969970399393505007242046442617546682429535465557236675114289391156845273437932900040, 157646795583144919435434671826923913972095355778257586450997810704739479466250548292722562950702786797132386, 317179427739807605088418339111893771840975319918636777422317722166895381182723614462832589001890347104856256, 896298962431829874485389452051440630568926738863981853780518938858707426743650207682597362537970851756071760, -8205937338296235034767144811266906513213428969395335845654807134692792083636388257060036439535970167440163680],
    ![0, 0, 0, 0, 0, 0, 903510658495274932095473173459354968390845229564921524526005969853675171255418066035824576663030749507487820, -359576996841197427917259383054431479455621075459921134010340742826826440361979028688899641522945282516971345, 193099589907728765389936214885496301279656955247700503721864304867656226030676890980594662281583704461910800, -301079284428069613719383522811329081140621028753876351051704431111628905748890726915105579692436602516847930, 7948238157384317743402532613442727529217610191379265153815536290556082034863863079064736967318469518036190000],
    ![0, 0, 0, 0, 0, 0, 0, -694713999299641890230757996984432540552039896780168141433212994148887502094314951495306115832693830005238420, 80741014249564594994817614020183682872598551242703512260777044913884039617859910607072976198667505076351680, -176781525265245228802133628660981894602259625496778344185216204868398579573828162109046407328389019606070080, -7542589101340181136214118967235801093970982791232261823557053512041198339901553915093792865113398855119126720],
    ![0, 0, 0, 0, 0, 0, 0, 0, 27909379717551041301066362516560731958575126865607453528154130357987462974738603725835682213204291784650320, 70355151037139576070942313455581619447286731292379000876901726143865082660583045314170642446768719310534715, 7193888132235080762929772583209933799181678844938192100374103505832483958259064637428327975322538346784386800],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 173373343281183211253933625433682167236471004288679704719151291473508833704315997164128464350023764643075584, -6951000351399581696922033346554222605519040855268437700415833115772962365323965727904473718577940780855552000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5686298175830709864068115250849074435790138538802602514534241589391350653809315542840052092098930450039534080],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 15 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 11→Fin 11→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 10 15 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 15 d T,by decide⟩
end AquilaFiniteN25K10

namespace AquilaFiniteN26K10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 657403078868020531429461212944354464745020019716178520416056205343911122532175238382532962440000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 11 → Fin 11 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 113411870641445104962603005936150952731797064601299485632397263508603556489118342724751931120, 17002531672415500378360544929384088921296722024645251747079256029605172527723217781210688400, 5046607756926696456313645749134676730430598908049546393663926642118523639860377949896613240, 2937968821061915021721660291565686744301497858974214415035502001895958419168973738802939400, 2157866999174940452133988927911915551252778109956942879662385221701424963992443135408673980, 1380480090037429131157427667268222066249281573617110161315225172876889199475866560425714620, 921418716358100817433543196506078377220278013854658612629558877200125442419179885851245040, 926621117647299882599415700625437281328794177089633566825845266319260726414799284199575040, 770712328482704834866013068503043671031744840876166843556062156730255846554322936513118200],
    ![0, 0, 0, 1532270309300076230458405665030106677421973985297725115921559148428437456530838509264642760, 201260438722484420510984202074189406691743375495410992431889789261089185695993409664991440, -165127294680688665143406836180940664773235612408529052217767588520344264012841123180721100, -218894704265375185409075085383630328549220119083897265791976022780888532802442026829711080, -209833686508549270234293487290982667765877605057556977380568745351575292069775310365702500, -200531090522202615578782766468059108234962939182265849269855729888167279754988490527333760, -206553373770622077145568501818291990684133045140109788157901848920563442562821716524217240, -235778024513241434184886464281874321428388006480297007975455072044668203548634543014922000],
    ![0, 0, 0, 0, 312519402113159258114721555887180831957019438142515834449623800990263444772608729629225092, 180720557771691519950333968219575886906629515741358497704604672910694616087020285310088600, 129895231751689982282358898040973006367160574108570720859525132537505336261712750458551380, 58422909986105705207416295100385480378736207963727271496742598674263259895192959012207900, 54994912115541982953730085665744899211473245707718162420170575473061011370661442498460210, 36817568282038331381651256537036930714002457383374758022590458783271892354644776384380098, 116812459756447909366744391275614068642586436213808000184275755326422293518686257298068200],
    ![0, 0, 0, 0, 0, -5095427265056760287687137589067191933007923235219636656898070877457944930875420337374200, -3479779380654181652243767334894795320361337288656963443317573475649686644138880027914240, 210061103803413570105689383208944751754762859342559209542168267166573050684309510686835, 6694910274652447916463342407347248166344671858134443499032129204769922083432743778996320, 9701299632444216523456837057827843350915295104392089839437146419332185070300306801463484, -121225132747171945646194811172668106083313505714384084792989803965664196852951383285007600],
    ![0, 0, 0, 0, 0, 0, 13113631581371412503329654856549728332666682527460296090761307042551581839979103030525400, -7158176653532781650987701585211274613498983121903672861277856690974439244488974371442775, 6278082632757572865622546517618950289399198138166337588982387141373693660563935819829900, -1326886262945836706654751830469160798203744155023672987115138804937304896767467802461200, 133107627307783627644703707945682084056290435377216483702978768319256290571707295118486500],
    ![0, 0, 0, 0, 0, 0, 0, -7583069071960394982347566357608272187545064465853914498745968270814451216472585120284490, 661946157160153436251178608117991106910253216824004925158090169088553076456732201755040, 52722244464906159173211824811262840989921383730576138279943509627935169629576214035340, -124760660105930809692897470205284633953619474216036246578384132203653617913058002055304200],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1249475161546001710943739787080114661151884149892158378953920483909321434941310734839890, 3077899294032056734092589678112319232687527348203549716141318803168906456368434702450770, 115143925097992511348332888438565284424840409863566474563394674848419377021340643768501700],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 6263848547887988669832307101829219302771434848784804917479914209590329967145884133226040, -125711833828732054230156410058217227442295048666318582934672605245420554836234193171417600],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126704239031507940059980526296425608233165928304243246312750930344499914054665885165908000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 16 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 11→Fin 11→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 10 16 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 16 d T,by decide⟩
end AquilaFiniteN26K10

namespace AquilaFiniteN27K10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 1730705562663357389874468395487876762495659732419023264689941183003841464984213407883037044159410432000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 11 → Fin 11 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 360340656815458738294663724586370883156325159589360601743853122121024548917038819340447413996358144, 32646608893326970184976309552146633190079828359280474960263506554340992334222995264162231944252936, 9346656262885003036349210421557183849968685635117140279920526670640555262735827472342533279745232, 4398056106652619332296557528012298002085965410231529897069110687476891798308688804406860265107600, 4765459743804234085075576219547582863169892613713222103827769874206827982214497684499617671797520, 2957372866303285717610701274080389735471028703597453771350701766300875327169927027982958307192936, 1731554928004438519683917374879193444229898708809703604842363421061863407305100258844524965031296, 1460321779839816779659706512321466922443675779585096647846132246595637661016301821458582003378240, 2181784923867785724757151693859795718340831342888973657446683217438980441592157705420344832933120],
    ![0, 0, 0, 5056581620008404527826645357221753083310876622816101779493052436608333206590513584948145979164256, 578598248894154135725412577755595499126734864969037834082924243142996159324634513205954917210816, -593125550618246684061624184791121550436766429330364830947773394739195387653840884904836043792480, -697076603792659907857063180907166579031742386995771652049466953339221012405881037171619314487296, -597653372177087360163815833212808595244305983558230252927128501748810178175944171610454598481920, -501004818941431465485106914337341409732711531970558514411710852923117149317770749717829744394496, -443750998499465739209335517689796272936698203078625563960972219395453116743174900820393271718016, -428465368582245710384680005151943516527921681701297089413041188573718927230360450717521805341440],
    ![0, 0, 0, 0, 665112245146203611325577933322360840247142717785010856947717624181423331257284861053415018861830, 335248877505576250884348053269233751059880663796895773454740089954541897377084296531956642240155, 211175172953958556761479952773039627828524724921153145199379362094191538724652078033271555573520, 138694468331773763221952437927436875727911392922082702800598105287866578836378239059246668478252, 104695304320857383779517376595007111571981614767929623260466062746472519216112780520568906053280, 65184225904649131138888727411232800801648276906585361601093502279843245476353889717795581148108, 221357603814600553334952934121027075554569008675682187872819927254252164510694243679845904686880],
    ![0, 0, 0, 0, 0, -88721143558913871797140936806740337916480637351335899772339051605221234756822561682162537627240, 5889160939511029141747432889011745074808451374620198333822235014722264174207324101445562945936, -21300931341168580608358815250513631172863040059976475017485252293095369504118575378374427716752, -13913863307945211598572238142094869103733734457801999878461064867994467647198845550681688778688, 23449792545167724226844056594259876548737065335024857288191345377591269198111738616245345968064, -199761420853394017112892539684868578340856138421500591268266685231482714745114486994520001794560],
    ![0, 0, 0, 0, 0, 0, 12654007051765229628854661431854374003593898870351011296634841300086288488346160448854154223800, 12577746044327502873983045699607291935076254400744058923821265148182622181882809402280990817470, 4103502791439551209346131955091020194655895884543674462296614690529385647128544918401436927840, -10888515370234961671577063334603822288105430725470102115207782036031808262697117975177327523920, 229139252964205992670702846930367304011963828216617730921738303677255949099604984627825322867200],
    ![0, 0, 0, 0, 0, 0, 0, -2173301138112170782942433562159921275479983463235660443443281186394091156706388688346128093376, -1532509085794676622605659472904165753768771913298198767791617033008263918606837980212416557632, -10177207431343398170126925948232790639364592192900214453698307043479772000459601321411407703296, -210144834960565223362180899951582800147465092806922363733242368591269013742237674817047021688320],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1962110112397075059444737352769861116163192157514470035882909539950797479115365338560012435888, 4675268539539238003245984724831998485937225758400176776915719856195336089468305526412707618828, 187744852369604861013582848334097838790387604814474874207194355237665469478660536324277097828640],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 18949507435259600418877033104885483892712457299834589520685513579913910607759220566977367529984, -198673558910265190176896692317621731259689830208435263930486411293719988276215612030312808990720],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 207901513702644686461025490927263905004315898264662287280023090299535938304040016611779451243520],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 17 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 11→Fin 11→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 10 17 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 17 d T,by decide⟩
end AquilaFiniteN27K10

namespace AquilaFiniteN28K10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 379033328340415600486613803503500614138005468141418478689734518224109181459063804167184000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 11 → Fin 11 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 82807530722518804092012637001801245005458579568259148252024436762551002875863837914800, 7574986157283860002641549801417084375110749635665282015670317195846837859569270733192, 812543386423925091161435689676285629288981761220732374672890175530008547851287473592, 726081492143140197216387305330620240757186522687653138658830503312711467707160317320, 675199715469316501059825731141100776498788061119272685505414540668312743031933290000, 559111788000217951342141471975111389163653675452812166404685770386964289560951193880, 480619655084111678592394548894874743115914481856005296949266539996002041093426336960, 455297048795763949186106957163110066219095085941374097410245930858295500701567534080, 478898701328298618305979348702349330405580356648068081488929847792642835361927318320],
    ![0, 0, 0, 762707006325815552951906404895032140887370409962037899102972504849725500676761565886, 2465747837456211669244935233917973090897279649982329005604553609431664661397964656, -142795660246203174218434503792033063401722232935262596113607510712662004616743999040, -134592262973695481370801437000889388254947617673102836014656517844025952991524865200, -109276225457884923113858543245070700303173379702716959359101885988582960939426215094, -91533463279155899728494372544888629957345762412660078196380447255524967845414705024, -83334575613411852233174596947151942260027369859457042691875355384188157791016101040, -84062456975777894822860449061120086019507114852123678428973238004906506739214482240],
    ![0, 0, 0, 0, 79540175444968147715687566983369153304352434263358351020956226949249310117063906520, 55723201966719678763522292573988541020235129686569618287989845322783727495656007920, 37286742056063131643908518280992697773163444414389242351557746360665786962556585010, 20355016330381576135440564156354518088062127303526128429508037056596916178902642152, 19946006453773736134779333689348768655315039152361293051869075512418262974491355048, 17345464359719184519134306329276511025615347154261336505451917767746656949346789960, 29381205993895506295852811031515751411917476349219271192679253828299805355063932925],
    ![0, 0, 0, 0, 0, -2207063411066605945049598831965180121406704249348775193671251796008385096198612056, -2893823579510028403199998949775384529598367258850665496536812471760088677748759440, -530127637785495369809894726722676094426546381905057871455961278581181071712963448, 1805730293913347557150735511921587798842135147231756938957039254464438390234192800, 97228214438365963743922728201792859732919686019018084985851246944251373388422824, -21341728704218361551022411296782246300458449976643797813207258594398165361949877232],
    ![0, 0, 0, 0, 0, 0, 1368983846783161929595824531036600968221100573635654188914224901184018202527828900, -591696684609750340069680461780302324937700464167591817680916762850293341253366980, 1108886066210427856567266161321526530482581771526094742380015264858774875962772240, 2386670281493834856748154643801711889737305104443757524757861190530253592521382888, 31919376564498088431080635306940490580436282301446895796450990020177911884384561320],
    ![0, 0, 0, 0, 0, 0, 0, 6000069794914748374898515369807497441837584317692973522000387239721582572024675, -160422750623551627892737823959251516280347637117744355591121779759994825001007040, 81650727634042949149323499515340401099055008804238246137068810260642428973987860, -29592619842034558617911314610823753963206428009621974385702342457297005260060658800],
    ![0, 0, 0, 0, 0, 0, 0, 0, -394287425141559365577761394342332055429110446710689157109022769860875256477267784, 1745225194244561324073202208184148908925051670035731271223621351952238157053246764, 26505237794041189857646544061339751021391157865729852295828127697371012148469640090],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1112890570797014721843791886612914470613031258488552751976702284408423873660352320, -30382795209736526541201708930086034791694652269808097518449505879776720903972271680],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33815714518265292028521692845126708736727934466920417982865378665498661490500134568],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 18 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 11→Fin 11→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 10 18 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 18 d T,by decide⟩
end AquilaFiniteN28K10

namespace AquilaFiniteK10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_cuts (a : ℕ) (ha : 10 ≤ a) (hn : 10+a ≤ 28) :
    ∃ D : ℤ, ∃ L : Fin 11→Fin 11→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 10 a D L c i) := by
  have hm : a ≤ 18 := by omega
  interval_cases a <;> first | exact AquilaFiniteN20K10.cert | exact AquilaFiniteN21K10.cert | exact AquilaFiniteN22K10.cert | exact AquilaFiniteN23K10.cert | exact AquilaFiniteN24K10.cert | exact AquilaFiniteN25K10.cert | exact AquilaFiniteN26K10.cert | exact AquilaFiniteN27K10.cert | exact AquilaFiniteN28K10.cert
end AquilaFiniteK10
end


/-! Development module AquilaFiniteK11. -/
section
open BigOperators AquilaGeneral AquilaFiniteCompact
/-! Independently checked exact finite-cut certificates. The strictly upper triangle suffices; the remaining matrix is reconstructed by the proved rule. -/

namespace AquilaFiniteN22K11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 44451859928990961769490140976907825383156215617011137973788388581652698979312349930055597250599481345544600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 12 → Fin 12 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 2664004566261078200679719879592893099530937238671392368092510324481120804932610063138160096320852819405, -651196560009390860925199644407654123840585266899858034635084960493784329176272042989548985763790215655, 471821236371149604152897662349946697034710855896913924974611214224594038396744445000328872497879484715, 311809665419102029992793485215826658517530705536130970262880429693699996771059223790661664441376672475, 248022581216205878038402387319256171872863397248894776690270597024825640783748196303779149667549064900, 118540532414046510110811896928268781213132983728087011736036712456885420179574045301635482250152631050, 66189579666832724454766078402253133818149786564424758219126335166190205145971675381013461787962293325, 163336598898250488395305695146506280913418545802769301289539568407016966605705472726951070522445660315, 167092298839451438728797837872475212151386135341522067663494977392493072910407349538062338633146539650, 208996821073543934909127412887930733351853689315368667583528543070607195709622604399261275514327958700],
    ![0, 0, 0, -278451378260886405392071177805536218002261633273284993615024110742680108858339481176539969553636807477, -82035070467946155504624819245058426989345747886979832162648756338844335123954594469305933984393777653, -30806776175955222170891025496880836854391572310623219701855586015959520328019456479568782692355673475, -16758718355475490889392230072098237778913577298754204047485519615114170550879494241500626761615805975, -8949819403354603530854680618959530828277086469882657452782127290080855179524762386531565772521896663, 1370219629695975506224663122323187601944420576060511142871771351686433660014836823136681439945625436, -3178170771766875676617912250267341493652955635530037866002329844352110085069381756161133540211894205, -33225836182852712390169759331792760443134354277795957278323468515625649169852395558506994163315776450, -125082151934987232301343114985051668346929140638613848749854453367276616765510707484853284335121467925],
    ![0, 0, 0, 0, 9194875153671333803555522873262970969443062775874955760841146170674164953581726588748986895167880079, 5814275108553412252221693812900458337895812593338081780442358419877464820214110281360839529790749905, 1939598679889645502526360579281536345736459913052405239673376511856561111454494333889811649486573890, 2076164181830976367888224730416858180930735608595103681387101124816357037143604092386533933213954364, 2809669883773822153914361846993873319021508487434622626863289839827512173919353993908089819164616708, 177353318180273577402995793943268442566115166528825303507623057177392626178138699729292364129373451, -231478169529583027814402863883670516946688479522759533766298465674112127685834622828401070570716425, 77845504050106431666224129139146545208807829358832807337697050214738226847701386888012839362095694520],
    ![0, 0, 0, 0, 0, -19627012735201177787022694924960977392825670635069335484257624432904172865080802025736911815523625, -143903030354608549561004147131952113169127854829022526465871304654750646499474084823436140462168980, 163921525681186844032193873778238838531816351234256727055568115510732763762284639671951881883811995, -17583262045029811410632078095349309395970963163638660186478369916908656729147950900979812347483330, 382644863316021413486213832406633951260110144482788596540997295138886848238334127776414568871389968, 1330188603380081795114121478896396077029421142527729755594073052790950864941981559051428137670771655, -59897704155993064413980480652081323156544178327291249198097399381787923898289360283365463351052818775],
    ![0, 0, 0, 0, 0, 0, 1106775363914025484237384867787108632197962888666132768039118579170611929975148569985725763945343175, 1018483938663453035929959975722004228034380576147368340501464548325891387031662178591701312469574800, 460838048762031691169585769946658970576270844015573215851655393829051103986441849268631209049984255, 1425290817226402301672594212469593746292506175086378531260615964970448410757148418292318114330733915, 1677615872476880974371949666118560413873295111937140196585774277419178047878818920567246421222042600, 58449298875921116221346447834740134705415853994441373755666445146932328675745308849970105108246988550],
    ![0, 0, 0, 0, 0, 0, 0, -463959047890647383056181904620250537044288074004721984215443064438694360587566444268344698322937895, 444248723955964208908776650640165915055686862864182429370992943877585454594062154791643657536339730, -914693069751373708201421351234515682589174560819554212240331011295117179434105961183061603669900230, -1951030039610310383699206150612360783611496585904550315416422178769645409735441358947424814748951725, -63913516467829066107578563207758074967683337220869713414867195980197003028551269021202027846539932875],
    ![0, 0, 0, 0, 0, 0, 0, 0, 267337318428578612510536027414169363266202889741856886046209396208826697783374393834030992432636185, 9778250055146750344439401637785603163775069524536073173055922610273215741040177511086067416434921, 979667457775115060942009317298487245622015673060969279809391514755795331840635562714698054502263800, 67969521504560199264999884041720027885142734134183590138252821260359811904611927644892554351391558330],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1842904296672022316397047089188800250748837459750871321500527974456462669058627153345850816480509675, -447780750988703360566767891830697359069987346518742806073072426240035275437875960333115720684644325, -63623501582793533833028898440976101159448353841011369403566022142413204359215516426122280092079897995],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128631019818080519703746809858065579216844404049199156641652340408361819570319756488453800819700170, 46905764784689872261829546320782247600602092699961161178418787591055749129775930876123338157847638420],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8389951347271615784371030374198345686839018934673488428208950433808478378119127447982937124186403925],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 11 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 12→Fin 12→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 11 11 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 11 d T,by decide⟩
end AquilaFiniteN22K11

namespace AquilaFiniteN23K11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 141969425930471043156084195444986130720060074500416097338355932775298043191869221080185967287274897156844000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 12 → Fin 12 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 7743586486941208304209405054624546529571283129931193639045269714161535510837310300073777126776521896800, -57323307482775746864370503079566738406987113378868368577024231755410286764036832194177461044604418080, 1263241946043721642350783365272352342282593090508881550979590895749147833870644655353546370508462727600, 1003951443863253722259082141939308868756153945654837167645141302851670375974418478076929939001945800600, 710434622814033908080414929609328374681410342853787786850604576803143602843061145042912443251758482800, 369279287820405574644868910530592380962882012705341626907844575391691215432076489320606129778466106000, 235756462544028635996569916188703486320937263917604880178718621572425389586902268520970705581660139920, 177576193856822653266214708461019588584328112424282663160880121859695319359965125910169002110058530680, 490571752415102308321894703861300782805419220242922143255124880016581965036731064502911464430258616000, 568449079265524042869460252595787343216430864728167165785447178153641819287479874755165043323307287000],
    ![0, 0, 0, -455573680051175239415134807367485994962113157119413183486807908562810718555230499613439926097779946880, -195675354612112162084657600913115018862369826062225570976801743846507376956703197351341486773446861680, -63443325159907219145623918944486752190739731208386442108855833623829186319555857591385316494897976400, -19853802695400437488714332998494703346806148553905366884261305064707064846644935452605532205291012000, -4826971194946215914042146098068092209007013845143052604059684341262665268680893711809140630046211760, 376424119601431275988581721797889957361051736840875638744499917266336298007542036353470625806544480, -8122546575912159215329285000489346165190887344898579943022285800291193563391431061487785723201563360, -60086667669702145278829967887661778943123345784697719525679590750262402381470364542438842185953869200, -262720072901194177679910691831931428291884153830017645309789758523634114216358067938902169211913401200],
    ![0, 0, 0, 0, 22866180941836351580251711425895977407344989178621413784933906930450269973219965911512145577945051360, 18488953332419707914111825962328958769017580168623452151371351130076611478381598332459789592996822150, 11111400226864673263899444356010768493889921690343000310411228243501552922253886903648179638595506640, 9012930000985990467235362193165313153065043514814272159285507358067495963385623389767109997245776924, 8218527050513139845438656278799981892640796340932220486504733940661055125128595293810777316257341312, 6362463337703837444674320150287477629174395742146207421435418740286952565878718190681179471381267968, 17798140835217114547334432454352360326342492748281151860433253585931241588163625726950898802995210000, 140835175381756818781858554758920216898327034724249352660555480367662654765708517996520642260741242760],
    ![0, 0, 0, 0, 0, -1250935014862726346173909296235118343965028648927092135356461329744755666127859035806120945475741460, -590246591225704335146251124323546433201042389924083106615132553851245320872778536562953785290664540, 697763752529780992913372128613215462117559147329772860839757749469246765956772880270142476594214660, -80176775099854452881722506050750207287467007947255659434724602717079411120625848672010712984389480, -555550356488214134999897284138262884709549997221893500891889794375019561506573843570172205764261560, -1863112097611076415671747647557175077063656843469988415594518968955922824828986058642925907685335720, -104186068268256744250406765793978787404950814923513475043206580083506575462328528028091974925956258480],
    ![0, 0, 0, 0, 0, 0, 190612904578998179067305314646830853671525085260366683100549714852365932459962917487256218709236800, 533183078121749927888144927680225844518530560590867231418237983404093316793905790751731502483361785, 1360534926020449613348473576756673956728353466985798406873450102761508338280602483892480905118508720, 3007824516510969242986783731395255406663287489610093647541833881814009330171374851096933114955681740, 3410096707403933424882982345524664281637017655351244795400783831905487908523262382664546356355846600, 98579445234857455698975026641860248086982479295092585469528730239039818209155487346041871049401261500],
    ![0, 0, 0, 0, 0, 0, 0, -1214374040639953321538492116977108051723503777842799926814378899769677137910516482829991267218162500, -2792028751542634411322380267965297746583063253722532173285376819267110338555816761360087576705963080, -2746499178668552608845003210600486016266437223972194680062793325459724997571655740576343971455684320, -9669121496027034684659142921248210548288073303478587322919663573747588245179209291964097060896086800, -101150180613191753934324237370260167215498637038743785141591756187915623823149437609171586059988169000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2488974233084130933774922922232460161237385043974387446497169547469010453463031673139024070114388368, 1906425552628485697854827536345108370368527592539646276667622654447111869699091938501923867351691040, 7725896440496756775850409007167551805520329929892218222539179304096289280346131241068469750842033280, 107740766558163777677857655997193576478928536026183927312867378904510704972008626854452111439323915900],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -4472851396132137815715672605748223660172079582245093907812432158040040922767161751498499518790655616, -3886123159944756526740111239546492092988297752367256430379623089448567150865254854491386733927019840, -119115078660122384621230211798465541075334408736469637456454392270720215613802593784386298526750928560],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 998500128049716493260483943424925762429593777173985037566226759416203731408925498440312218065960320, 128726370295206076036213613655016974243655376063517605023827261093618325099381878380280396538501518480],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -109319595422059263718869612120364018465728682719519671510692153574969588777705262771083529926266836000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 12 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 12→Fin 12→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 11 12 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 12 d T,by decide⟩
end AquilaFiniteN23K11

namespace AquilaFiniteN24K11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 519466367542861623065538602859949005228075052601635865476931746399960334615613782738433875850010948519871839242775533246120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 12 → Fin 12 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 23327650629408062744033630788686228971966451168399787472208435903854769049843021229370511698171828479201719257033006300, 4014395997385838605121078888462532738517667485586654276273341803257450888784344365247736472780797752609193485979022500, 4578199983572021174247911581012186465459025727149481877632460812080728708128147907430466165520724689953967157019702786, 3280491055178296208124251131734268120049872027091687269237193657277853943599493417668317244942829516643253591961401830, 2181869619806257509088646377646771856142587194715443125257922011457977776048818605841872763108554201070865101754550840, 1212334257212865616507902070762815764720464305411608720430096379599814185528879186993902970977735533321764613081437060, 704362902586071219840664670195556886578241939368059000782506013502610645686896341475791557515217567500617986923336980, 447792047891603665372273002717162717968582759967846468835147654797688882739167553967758413366193995645812029216433924, 521532983590853063748279978221945897604631846697231797920948398375120088537225000503543886015671460955673614487990100, 2039668781509287468508067510391481650551580012196671756894985745812052177873324767624485611561990462611299171242793780],
    ![0, 0, 0, -2344157728757471795060398831726818767313885778517287522004258062872198510452726038224402060484164604919866505767704960, -445355095153816779759651790526606193105429337456553811670874716531333172015964278384566372757310215892116544941387670, -66755647724454496060947478893235461753193625660361194969174083760019122540256436079612222124456684958822231039176750, -81711701499398352381370152667999723199053351563923302353128692667871347725928661855964531985289810311626599713087400, -68975023822223615549457745662999557105125318397272753038785789877512051925421088083089121946943192020042657325930000, -1553557980378307366073638860983432390298070520759256201504176414632072345967347038135852884818663591968970704632940, 51360744333231474991887971714438637380249172774807644757055945160857211505644258408441052492402303427753715086654620, -75540832224441392830953147893567914622717198479439137016627767519739850085091375477108861069797603066599670634333700, -888159692727321141617587267572629563492079175518829104944759899114919705019815689176534074751605168451014881876975900],
    ![0, 0, 0, 0, 30258700980214459651853768056434835414825571650565861087286596735975265819011508120885560746505150508676655233573974, 64319632458367985864983271298377323619691014080320872162931529137512817428435825426793758912928641142291875382677130, 43297636905153091760583273961195454922831069815810069890722017381173943982333449946071702584723683239368300937081360, 20230427754675512914759481999101571974636134840296193233024986105813909175212642597483839105101716308441734012287982, 9193582749377782813437484088424001032646474810520700892668134889307336838269558073693591314449062835234752618858760, 19117359662088625808361019529268234099294827907042994373699074650567813140195776045521678180997617497652101689921968, 88050566484675784379479696996299523330982231227815869704637759529386664607570519835205051171502134746013955601626020, 367273364203301211550095058495957076648567785391567862363771106666513247173314809033822013671322432762075379131521280],
    ![0, 0, 0, 0, 0, 1314112093811209101291305174598104554829211785919786050902067343198907862189080462997567222543644112163746222092330, -773037650049698524473609500445610076339539092061096584627707676312633463321581421698290015069566732129895535436399, -1956251515727913888470863852066496895020009045556638901076931845676750810308630809045627006845615453740797193902513, -2467880961543974254656363816787817500448863651572833920791592340749336805384668562403163827194332922383097098175046, -4563825256606697956223513643318349377505845254133704103331014389531299365276026619919633058287299822415944549959742, -23772023782114239981422413987836111942043526970963632270630432362213099481853429991509707533322440503805112093881020, -194320446408053569994916736358886968049416998388722836578162195631116811567850328666863790609769193776475764481264716],
    ![0, 0, 0, 0, 0, 0, 2742376393032051220552974817089466265443649976174422943721599423427687764123571433877241166885322054356086863496485, 2944411456103778509638487352386457350540633364104104971075169934432908164826602779588534454388748513618461287771725, 3639157515064654302601147019369676931679171126639432734203378773414409306167695516376308563122529017579811233678370, 7749183307560108140124327294888216335157107995341919404042647701635132680701227209673676764045870654247290131544810, 13919251662982258309005160252618894608206364226035151165262854558420797613629935124613809544386688316075767275683760, 179795411357459046447980319800197827177288595874322291101752026379557587609789318161947909608108803870528593142580700],
    ![0, 0, 0, 0, 0, 0, 0, -5448874835984703841205067105246125513755991468840725581998448136207340404548566874490103820886664909869633355542420, -4125788089898522625220108681253163316370319235452747373171589799995981337070968715762345540016449982543035255997110, -9297991448098533016857989529478436071188766107503515658325420966796494812478687533032727188431583820939855388803358, -14929565685840902639558640412823210223816693850503388925793795133551799848664609713993752692607096851109591123063160, -209210336120662135077296172010892712286839300475241972197248639010773757507291462954623676205822183022815104591218240],
    ![0, 0, 0, 0, 0, 0, 0, 0, 6158607645271019302252852808247291407240766017302883804476648286812125878713548820267156662421767995355911115275002, 5052241527946929443724451953976009105368348026633645826631015689733318519788223821036304493381982026966368383122106, 22872163184859664497171082753899134617015809744942394064584374330744323100116258340205947929737897005122632804667310, 225628778463364122330239825966129755280921414313287086795004926622033841958084389860957425045596522706213614301591680],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -11520837967289212672978557553797434279996667717608218654471327950671209317693444389626344055122164652987769074642204, -22917976923416622882277175153555952873536859673002700961653152678237660875014250457284597273301144683390962046870820, -210449422153405212686328194354497897690542652838704402267917991707527208191435044864364827830445113694735002432431520],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36098548072952223944016897982476658194670106895096988691580233397156562826939397360507308435957480834221686536796120, 166523362716627990216004599910832451849813717861787517064803591719126361537859668561675094144519008650615406583955236],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -99521162855029878284917190446375793174655066185912253199914267755520399353029823364771252626149808626216011501398100],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 13 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 12→Fin 12→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 11 13 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 13 d T,by decide⟩
end AquilaFiniteN24K11

namespace AquilaFiniteN25K11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 3469608116358714410898095201785840986251869561070551213123115128003077454168170230627982436438727011499570090095139750705504467152000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 12 → Fin 12 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 511997838868341249103169382921654950465007323689694346652679358731040634223753036055337443521397780779824557449145591009556260960, -6984648394209987167972285394200590213132074945588865580795730002634200836402055845679622346982928482680002456012801113843279040, 21488314817549654862236754766831835729609956250838716941863951716063183012031223357892466463770400526528437371893533637738484480, 20388782719146608984819435688858521155457557228278619836948343421510174658950799927614144197865424677556110238664240325347669800, 10888019621672662971953547559301170663064371188303714732791664017517692830829263125459571881551713480101876234780988245270162000, 4806988193981077794115982732254146650698664013424603122887093553572101361942592270454928780709061663890279493493818804344988680, 2236566421058710789339973410745815125984670820758361214426693946822387367092742544540944240121376009263308302063765132202663520, 1458210177065581347597977313355979578386065956889028412355887982545696303186779769689640549105786073648873547325131116156584260, 1362467260574773691863440303086029884129182777456606477875105144530163625128616772106921831831412087588250328651673919518147400, 3689261737234110958120564461984802565712550004384975768010901017473711895165957309305244767316106474939334976964618660214447700],
    ![0, 0, 0, -7193612111862804290682474408841972838268175301117359978632188553741025475914574728352592556488978072664671206779723595915109120, -3141940622199691569577863643724272360073012529620251196024369651084154451532857306578867871801610312206076008631123112237240912, -1357114691219598027686622869396243804147794604336543960331539957285832355355247538680122205556002102644292896656238173242555600, -771253621612687650619456467393900678665305517595831738048245133923355687434996687438557398773732960979363371297817888405658560, -407983560238086684683143000048880841837926305575336756634450303977449862296962823463062010109219730362883570128892422463929440, -92290829180024482762409928691349276803466267953260542147364056985723327226726063740978772138244019139010808905498312273432160, 102431323633023625750474646273642058449323677808557733809523523058550879907330371970275599666675012639039200133258927760419552, -80205622429378454612983284249642296485311011409042614131950792019767799205049053801196019043067099512398381088034106046935200, -1409676257112961190141030592555444290086584228971831502788738770579130898825402289036081673180305882565268470440845908696356320],
    ![0, 0, 0, 0, 616411012870869832819667489893629832598978037185846678315522271930123459607504488430888326917821203306531350078228576879849376, 372765221061945440981295920593242434776147513353001034080358378343130116306686278041489729415106858425090497466530135277258480, 205238501507407292595555603400275247604630850655508784562403959491028224862160259546806108280068295195667609091482290705310800, 139822058219342053420224901061494699073210546627794984749764321470244715049052204937592231837614648904947399756744239640660645, 101888428535171542520293450326472563178891652263681755416122264782123233880414573021161512815302974914517087059373717746029620, 71766462233515692561546525091834665760609996816251409938514599818692800076770143142776117636289619052506922298934171123276254, 170840444000942697352354468247965839590848612359727176761724658562003175210689029097321889511600349850160428911077068697050000, 1226122395965678156749989081296047615563733313795481667321255869332440179564111963407629860331177612617856428190492703484989010],
    ![0, 0, 0, 0, 0, -17787511345715885465894340623892992307881712475211771478921496076077620024240608454099751803325146029945869134487243015362720, -2379262664242468085030327007719111765331872376623346431016917172040705343315079366212526327634143090052703114606608562192520, -16115848052879349351742875502020433478874276741284194573389166540101257729511615797221632660598554928713692808160241191573284, 1976555284554987023106264557074324937194382794095850436887603428292643255960886745560807480394953251063318154908974333309536, -10751038772577804468716518478671103445568732839381295981846222528714817000047960223956622798658480908036160068444972542651008, -36909859838790627789308650591446669649409162271235464877100040663588670804137497798257271824899201446884102116124071900014220, -940979584780998241329787041376997439440140010954790797767972543482812669914560323113038683217038414305859761601930737056324660],
    ![0, 0, 0, 0, 0, 0, 4713370643790278446473425585990434987457302578790681197885475762856391160140697709179189581268334712636665944969403612606600, 6327515693727301766849580582355230931633968120442487185579797996399327940743132287238993623032075999706795516267770159841970, 23623660218371934905307223957989621436058290763774380738862581073902632151454221744033556100911386150835069982606574244148600, 23162903214938867654281142092894469908745097359440426102421609090428778212628172355292214064791573988598662883265398342137230, 67258581771015114084384722052422181820766417344994408382915115018036640250428718928011972598916064263678080568052978595915200, 895478813203085813030973266857262382176188183172875463162940477616572248359328129363237483810504567640975753614594908683357600],
    ![0, 0, 0, 0, 0, 0, 0, -38874368007691124731933024520096576950305942140583770354295287243874325147983715119996110454602102150990373707508502854027480, -17239805970308378644624303034118188562000413463968297050987605900117553475362700314109149011253943928677115335222965696336580, -39347691788152877947393584101875352836031403222064342346969267602016129852656754558707119051129023470141161057996207602847180, -70539680266688886733361518208483746292520214571969169614555730201066859854746280979366099063890190098468306754025247015300300, -815757145832416158717267179201113041021299656376406607688927228963651221909513827419976694816644233637923245279664419492533300],
    ![0, 0, 0, 0, 0, 0, 0, 0, 38705216615888585363850232201582864349349572449929138577714458091710647978375327463856705686224848158483483847278043025935800, 9383144978536934201993600209405512566378874911656700551825423164409195140569525228002343508197772911683805238426189987045972, 83587273370316838699428503398724563917155066764908579827407033040640913030980912006215769717593124546966818880021741294478080, 688824940401115984115433067671559465911344482876056595568369615100036702380813332374617879186478558653233243671414011437374000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -45457781690642498013035603558984912382501917760631602814903779905053457544309764493839204946469223498411600137766218854014928, -39301919703719984103404441043026540147340188481654076394633999904338165551511145160777479551532246471281819587350014729284920, -565446763633118755800229174492256462963175235781552315847437123759987443308389314913008859622371686197381134235565853391557700],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 104985250839437021189695473679861312541331132336861146460446715765391771782656316615370643246936978105914877645761119543838920, 417308575077748646833556422332089405130623675173074381576896657845417215402354710435544178840661372731742726310251316151668330],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -984507525293339318656514140995095815936270122538641968794745352769631248549857449444766720499597385729657580935868855795501000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 14 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 12→Fin 12→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 11 14 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 14 d T,by decide⟩
end AquilaFiniteN25K11

namespace AquilaFiniteN26K11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 17798353778075753976083771973705925919806410750927519706507795638991898999605270049159837556061255979874531303109798926335625250597380078000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 12 → Fin 12 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 3038761853747751631302099187248074963724645696336465933328126385780371083294610752697098378043437429119910300858542015133930523813382160, 242926713778235094835225538409712579578901549538549653741433066948299973146712817127053017985004808118124068970320947140975051188012960, 67730656456594883457650623082850717704937594714995128458451781614932207548089791579356641456045495768602806081572250613604524759496050, 49010647445028629629378891722776941395452855617158916946398382888446277214601008201045514572942054803610642775768272880539543963754350, 41905692431992537085572338163040248417998289501093630236026162692628344435285417262182681941205593668517544965731697622360107251348700, 19816757333060286534014322306018811813646370182622422134370603748106717280635891768590275647937875657226413256698156909362129090381720, 10157917747115415381232306465785429096768366257486250390635260851157014645948794004739152878693527204834394116549491079128646301512680, 10923270463956043363500551819902963788720263108917094584959107670454244869731703180561356274856458670731659786377965633195482317934360, 7665287189321264256634033444913160866149469272464565906079552049683888762499784792404869648917369152765547837675068055592218572023550, 41427900852736342995368327921885671770378152484486879231491816802966495505454371639972197676634592492778328194489281394686638064198150],
    ![0, 0, 0, 4682937115675756042621461567392575104683521687097836511815396027470537232167933054873858797962400521898801780322819567726232806729240, 2889136299145811828909811790907241989036754189153255928444350900293638214611451786465144186517526882199190202377022355381340230150580, -1308765335571968585278882291921483017197933106554409375412506807692348541774761622340005443157899050561257020510362327838476147099080, -3058358713409948102336632679485252136591639876388748106365700211887909962366571632686591788893072607304176686256978918750697181276560, -3115143343735501773776227834876263635524507412818375905865176760556898980765215378885496456430943593807014701155379606915827325768740, -2415570526367916575462202872764952884446140975287109399797133588051446911656970443021239166421481400549691917411103689830901790139380, -2637609785453047496475277054617614390002266156943031942615685337502106013218053343915740453897025332108108749569136607900843014051020, -4685168363889418026955113505892522176165543251173322277722633698748631090206380108853103965639741760452354521347384975330198838369100, -12198981371803623492194733552937400410506601478578465516571015549728563143724761259000418825855204754964508153999369340005993302273060],
    ![0, 0, 0, 0, 3460030201845390665685768617319640732058794407490585347872451476480653855529120086283562400133024513647203764387353795263535999832988, 3159588850405502966906602849383323179896612255347170870382611363235994531877175406388493725696886509950480421126575008309594980299540, 1956563676647754756220433145006102183114938306060307242421575475989288537918314924939403621869128104870186040325290015382699804181500, 1020111004517422753727048422670284623753169770461001725725484289828990053716622713938780454750892459228437598120719352905145073812820, 522657104329349412972579655462648176819958709083316664476670675843007859433465588084749513678925487235005981249560931628733605993410, 460683391901596638746561486181270656121431764078518515054684750457113398083439937490035479313928834161164127709509895879149948267514, 985567163277798802032784448479310169985518895446590504587038654694696253889549865691580612108956821183815031576653331334648887063410, 2694840138182653599268595497508488557302866582613580408610052047846032074101380085429981281358580945240899980930383002408881976458810],
    ![0, 0, 0, 0, 0, -143609223415684693054836662614122275234437105054707915620921491817486858602701203570257504834974988008603244271276101502024789389080, 66774274411871773976172842733725800253741713310435944147804495426540252539195748600014557952026554615308333365192809033806484933760, 21558084877787385673612253977616510664783615895791879487147751003774574900534259574002123150375307507093629199636841475256585353240, 63066735803933181686707727289584062953329718366596381870497941837299738357664672158280237796625042704489999413907945000679671804358, -15089303851511025267623905488850279565140522504612796125691151222530549468594786967857124736689005212851230779976193574893005015310, 192004923088189722315113201470482311765314122594029483509140039366135241672840142761013159937879632773051108136004018851364931662840, -1501300952852267385230089977588948034044002437402072220021129155537632465041394836133728937991780719697797643537929354911953670010180],
    ![0, 0, 0, 0, 0, 0, 109824825195453403533498548135879930485916379961674594875915663523197656114620963306680378748756681839400162128498922426181381890125, 39079437433713580597101920336484211367331209558954074764005796430101796771748378717914607514212496874568336108345207746313695400835, 54426609422405294876210004950798845698435113635336437123291556000382840374125241106295230973232212353403016755156820084929697886770, 17561993998384471637144649017807726893964438857098521007689344605974210277152191709757962686968655400851821265610216623476248246310, -112827134466617438215915010564376476358166076265993735797547081609109533396180266564113007451196474340641867464608982842211156246450, 2306958674684820981391219756213868290054370624703435246842413884026363361950637345866622551092917918251056762792468322931362136092550],
    ![0, 0, 0, 0, 0, 0, 0, -198569505068309527872143217102709822073699254848438444993766007438818278899827098811549096970379444798800424232844626371455634986135, -2671875987231709198095418825008501325019578695800904609721489836318902462215426375636243437890936011733771506497866278363023802840, -107055375227160278250278210586298807894191653154048983597256423106786330220272454612830530350322469777476729830947717613219514089130, -140444771184547702002812708587388494982679283755560418601569332603226645540497680424541879442688587415876493556578906150683003250, -2589322478577652160866188588410906222340646385493898867573345542064383862708946284216490958674979225752648952364362265685962132688400],
    ![0, 0, 0, 0, 0, 0, 0, 0, 57536060314796107393201416129691166234267871666536312691543283266741837029601994009735365788475282380016707976493789402933060628330, -51736692066514012915986267847819627915462640442605553379234033924167900448361179250488243054948116979085440046481863832734956575120, 110717157209512533570683783478592588678374115270914068628682091285305640033302261557085670363342957094133844070058441838016094558740, 2186009668363108121836975369085141105927328625321743651156600850436811383664210524317440551918153146488437898042809341754342632876650],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -29219380098875901278847495921249273779992044886075645435923404514262295486442040412124591644945992052719459175415448000546875683544, 42871230243956902238508809449873871475637625942223023047494850392787077127014413271543388763673887078721140075484364568183531043480, -2022691519998606984752493134296795549000435655367528220334578721731374644680246414287751000570643052925917955564428108022022985569610],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -190173957295461094112604060633900831909783166371527537342183096427636007535569647021015760494237209553935620790104443873632860050690, 2730054653342175352047842201979209658280666872477348409160833604570276442342115957688207298269168223904351165346940564204975876117540],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3367150059143579666663654610078165228276640550799952533738518616308862735160499171581868707749486261742512103682833099015065844488150],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 15 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 12→Fin 12→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 11 15 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 15 d T,by decide⟩
end AquilaFiniteN26K11

namespace AquilaFiniteN27K11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 443463651744145099984178188724268147118049549610734181822885394765214001714271579112857101077796617622344877534350453611342654532085442458755368108241752027912065357504237084814832005908947494667916073174054588160664836430155556465110945643157460889683212778904055018569273112389546569420854180677421792239637584645280810956303700463082826138996014609837441247842412142836625014472385518113277691031225606523020527667664969250612902461351127075599541103558504676783909211110176537787658914043503915397053377455482420573395557658348003825359283712207388547699900804036115421050257493837453426648998091385716178541089152439582472723322767477093221474148765382542929890126553305521868819309015073832092544682803522864098014368000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 12 → Fin 12 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 47985830308988708539805517727726976274739942411188468611872976938023496009033530451795521210847856396953285374194089252101523045712643011763148262380575477910637364842262295172139536344565981114611549871856935619097013501600354719118986028636542244783092765558150595204444029015037917035408473792957171812329836986916892902248433030048254228729728406138653689330457425325302551884387596861939993071016280190108915880000455012854929938846119856587865678378450123950137746764006326792777914161817191534793492957208791941276950292400091930052484662905749063423916920192289512840152112221434931521391690029133587344548002925597713167974809046871624811959085114659261116315151402780505839044146806500266620553720010289310304000, 7958666844984436455336227477271554379232357817886201599719677550239059338473465542251311453162694821843726124412795800707753157125904234270055223308701415973102002469002831341482718754752212127398781852597966835053082918973958268341036903683711357676449416824497392012190101845785240842755803828884845014203398579889485978137341603666126477735738760544749239806593745411394152940634582798172965654431621623978395291291714288142818404953566357908067203956226977836245926122148383054751367323711314418638848931849595249868991902508005898825988936739705200199872573466671498688483784622978392677101169667334520953043180133099126108025078319103398484306255357891162616028270667582439880412052325834978314103382419892604191777, 2201536229160189152927570266878897290156781217512936364707842568716999886771742636266518865434127331816079473494610360168326690701606331323742696991496575675798173522987248328346685463577942142086334032955871935230630120680405714697072406161662206932892416184069646173610221566035556096740071781279677071524595140467551159607323937182499031693409530522873468367843209946884204493568483227672353371081819498766152658179342738729433484082749562959362784593982253642674060783920171984146259477942604491734114869524445218201823833658742128934705771046317197154222314863871978048330328193179033104630285739726653933202848124721360118812434198527993944988503774788436186229286196451118679677545927260978830777632275028836707250, 1268557540929673809926211858898228758072683487414371698547678818144879275731756575880683833466025173383342335627434203264005933409348497704710076906566499795405416648094633251271434788785459471778499421077453254696043017706169816498537135760671399949243434049605598722302413866142605036605084622383864875760429828442375195604009606693936084684856463853477974515135390233531463629800779547855410350833577736216816940191094104926344197301958756138328945273405861378313659512436959160733151255730115443601335802439554533024788620906497026419530426706500784023273912082029016544664896919150244753517043763208114194859007477059985086949402720399781825371667380700446666003944144106590278678559307954818890005931143878495328000, 808050922176884325987097122636698530361218853510305604145798640202710078489577543761128080219594434896580980871201340822838826852822269359213846809440795956155137077098795221747211671582083177385520903349185539813127020214140485006245810213428673258749425032984671737648957301012329630187885554227626433349866436345383150973482529997520569444375494684065937934313283032963914759978526593444082290791873617446060602326167787278437232044996634439384678496595380633836324236041752729521143073616442002820991777695458126712386094815297045331887702741208013830729024680148394361885506903653978380960086472863097348211275096754429393704154408319517142242558103325609304625392804592166269017017933232122388220892599801881824000, 492160934445211693931570617520858303155857727775123246306545498453966873296549781886100227962029908382765252814626664457451453061781632743786243254965109874980799060895305979063538134330443940789134137839404576085262092673251033845479222535462686132620609680680677836519254994104215763993101796995365071979158522455666403476781789459973355838627370259180959602185364216513810695570004018135807030990703766535247544112281051650693925937057970878716706103061223715757982949818033267653337868437266828611468298685018890983411392619553096775299110242922606990994136154368189313521929056469383845490128051500557526297256902872328276197367820901751146557463016648819860021517200530488947661013258310326189373700690556001907200, 292139357806795183930318271106546439593037448773768406184538252730480900312290338118355974684702521477324608302996801369792424872795655552767626572441110133909468045889421825715674996667835666440456975654551121306848916410700154903462240523942886314886388220391092392296120846053247836644301162523825221965645875065971659206492645029033783746434474988424755900281602453880646948251636057127662523897148470304146321305487654902023221319617178738486804612824919087225457463281515123348182298380342231336243715735937026573038176651170274733636416990541096797916453883302832101841056131255939992224876824377615903136991335448306178317769900604782326413539866005775076288866260282048549530877220933628614803643582658660384000, 175499007065644260906942663395562315591194865381598164189222396092540359058661722216763559530030944083951633065004989987797525182850346244718524928863996456700085293790646109762727635740135562767189076045438322824412008928297753568362111862410593306627439907807364905539127365658418990403250973074135169950396623181841423403930913725820499847526921416754738531269900529844333356472011204768007790765381014324267336794848385161015658092931103441709956573318286428184202103895970562271078314786925070009927541796354341603999208579277109054771896907628578566241218149634056052247345085235195939879437765365306174480867490958060198861775653572928023077246324286754393638670627442410794129634110310075487775969657033630254400, 116678332066669930932711846340216458500405256386105244040408918583937027185667749577605778552318894491474826927567617874157760511121051736131609303549927784194106399967436315807088282044549166172119500288800497480490753532350780038047503285761666196538699694881877558087367517088867911210564375120098773006939437783515344660598918184294324861708211159103296915130028356566539726298674442395247292560306797274676623803161758636037417856209704123476964563502023223178102296057009249391068935770997431213061306011785263270747004178219895648734881141148774147322437351866914238599772966289110816989206335048751680583989658899864409042390885736678016735709565569240854664383683892236870711220296978206501850510980018757728000, 106757633678343031700790458526075131342850030944991133083675363963404064104718796554742185985088448154467184424398671046684573290658243101775811260974849759373255192934950453394054738615080474493735354596939954450889529804706781196395105133333445988824384534523621558143301994719591678629223910487188648323517769520968665691554770498138627866736831785538726386899819429255229817080455409038780428786973576718885169706435203358877082119159983853394742562891380424521273357112590444294117941525871302162462476944269783328536344021915300619055802752308521911450742043804184842567500705653466917282406067557737241201704532660397750090384742716890222925249340721472220790628534082510460192691722065139045921325385168716947200],
    ![0, 0, 0, -323595283642192304813420435444199245912419251323332526008986642752621989821129385703992720410877100598255398361458209141790758469025403598604167452479128505919589491285987169420090354762363587595285531793051801417412801026607540228795336430633751524001610906938560567084122866674616893277555782394085925782506287065579751544219489224888869380859898755510317107196722693583976122936186246678608495272962321228169762433298015520256048236965968995074504607984197550936835780843529691022161082650905923062483652608127930503646675606864928731691615656551800770521999322312637995664863617241301631256573210108080922198006385267076663914005031352781318762827587537869475987063352319991817277102652062423736146290225290801600000, -22437938376844222585815778635235974463111576646455667163270431284631714740805208121115369135838035641055219752144115052307280350945586421342194435556556332900262672522334456879106924145343184481296666671939408201977738479003265353890591170404380946833167093712525560193956480199316404933688409892245810137489801840198928360790372570412182664666603337487603041002742965768816678604340850464538769271529366402825665742603554205790042958121633150578479255202554296126103705964759304468239684619027595412960680013927198246109373364685376091491465855649586474548670146460820108657310599417362439664639682989157201347314136380710257621485582206174037867594704446225903925362479215404131132505486239444620528583207203363168000, -13301946345250428686624597188327743826298320288752581350741167524377349079712984730067870429992199755806099273430522790519162111648194482586812054074208058617536534147708915977431948330985178994276334928400432998177653447712238206449862936172828999498276528964307117472899044241625157107859611178015536085809198983720349210225650437567799312209593461832723514430419780796619022444322828327669470509096589851379568557397833735948634259061739697894579998416563725268365910687563289414441603824954044158940065382196323588334217198947125821921302035476346350162765145479702216864614250111966756958541191802494373912015463490362066206911518532310912100197086029862032366285691760044072358904792448653823202795143784608400000, -43964857190212639878629893828310371334625562138349117811258600076802394468237440463967923938791042385962733955228185604302081094869813151502494408031300586770272288132622914820741641033213317298783174802884839582274194088516148158459725028624736613650570866217715156781463956068052789660918194496646597332106594158695890345558602576828532249632870767612353442575716873401158760808489339036361127347940411955483708099363166630826425527498284305083102737153216480490660252378863626764725862308822640324818562577143017764180526506802478110527432326443301424578912792516240680763571771320454783431511739391336147048689196992380949102426266037572987094241265883079466769041118074645460412918954371646051806025140899728732000, -49226300287451138567093423751493791845163493383940579820818030424729529119867617187958584195071356064043716173079635886899894402648312539716661417625211241732638955609925024863602587341937201694254017204210205020593181625665923171390267109348134238191106021767493383142395423117289797746346067736153061310031476511249910309511253553245393218891395816388027677451820572199313190417117153392003935330691511678828636271718187959193983092834746119448324655739827370922338722572860913637228932429089616951011240979950938024442223412232287929983001454095203487854620302625110568249735370661374231569067422343156127574894872616193012555643618763623259749450771755222431256237174128682636525007007976031254779139403474187984000, -39562729815719112511944008174566475527499098648717849309879985596610846300420183331361483395463320312497368577963535580540377370666317892422923403020411669873133063125123653525180584856370996806377762860389315631712729279386924366634293156137675397835545672566683536727988258859595878660786230055410294493642154379467535499856643329702886211111626401937368251338153392664883714557945190501086417901624259514302371286730179030901918853702956235587648787723194278675416258287093357930718452628791740980242120580082977923108036275558567485514360958972139783133120652543744145680341175615662839798468567566718374609950429966507680815537837291974150757848445739338608521041784272857461366005722987539525298931632494914392000, -29550239626862176526724433964571608031176464615811642870829709813852202858223127675719000225733324376651817257962363554396431529249037746549703074014672441493132129281727716144952217307506631938259248478220377605275585020891226951672247771183034812580304152195032408309451740123609118143187130553622805388133140718842150226200214534585433823683232884053859369576061067685562416481039671744142051581813659034948145485848299254708522529293593834958573934180971836200747154063904239307487825973420745347256883281882577225002102090915546530399596387809200877483391952888966435603234809868964310785813204827624626744843100108410156187072445942982445422032984553235279359358603555176764249735861525791280849389832384139872000, -31264607795249609766136620521360199482536537407647721381518141500568281070717482374984826516357359570428029966018922212356952031554727101956694114380053705150485435597236221715610177756454094108958114407664629774353672430294695616622444197898545346133007840046283955037923377038264033656527725080392232184565592955019552396729057020648910894095886709794836411185280440012893429132088407513937099653550533453033524263992212932413791975428137473925829484528474993546510030762453825392690545543827919487385287275371214974689131305762172399103696978841112785509105596384848238169107876558734032704349380460556722993117299100329024641511224403519170836373644218042707698049237768136747723795388138909177640017807054618000000, -64010458130996495346418860831810120567665028709346098451608868178723855102309422710487762058293933632338360956627489181814775765925913309333683368358461067850249845090540044507723846074021286407728260730049815889545349140253139501759807582416554243919645359266923270871305919970067020407866350879318871847222862433700743671760903183521989911469687641363130650849261904755508245493348961004421292579857824077021665126548700302497410117643015521251937014180327953207259449176164106893574078995844824515073111990975877916783070149828047459280931679472356444140154667696784486524810775450305356738720965824648093215640634784283024923693108701997582133612173402495170533386879357712236631019727228424426676498872641332920000],
    ![0, 0, 0, 0, 104529980948616238809502847520528738306071063989594485159012446849074669998830215589473200421604220060810893643319646186771061367693009519461866015591889481947544801772531657754863111897644019307521013215620782989502876124600958391876866925320239505544191836505338462830046029223874829932318329364523257272019079819227305752632940949538201771204207722384232180994823325310079901603297048613827231573688233700689809913084986536432901570220247583797349028845221872557049352990351056990667352604450475705430503011750878580103282695137771547950949950068545566672573485150112093999856074385930983434966693107634017092839229659146705595668172666661973315831626230149991884566412521558028188477678294598889715915233901464600000, 75756251280541021066864017680330714324475338092638945774687590819352563024044037890590920809556989963429595300873707012854429417826222909613365261515672559709542252810515770710415746580148585261962908096052945872453274077030033815558573424737691200705968720660056299783177077663005671884346475118522895269185532095618530905414819727177010732120455883210110222385054066424850040285609017740951918769475813487834639984248364121349320241713658892899975087855186227225891697804507774961016515512036300067496177831438534744119638984990716421407498182138334261013949109164981182891882471693176197168907325829132316123924033300889939504074513375617645023038751210114030204054680091184818116156951438796444431751886831545536000, 50001316385159857174430014244486412852557608108019176951625376011311028092450288676864712107278735820893483697927292114489835663760870707329068003105789804674669987610695753673259005532603846861616504955767540647694035375246559275328779067188195770548330109228899483345136789335523713648715940790648662340361065061652301802089491700880788081427518427141019385274642146963561057423789972459332868112467846079878917113344545438733910365029569464839818880509097543540872411980086206374247761668196990055630742938348485969864449511813707319186467709916563339459623330115025563258681275958254567905244218834195732604540043982900521831070775602699190169898484526529261041931223309048478380329405126210972804224881527103300000, 24903986911416049352305595318448643446198862708392751220742826115114688321508002419076377334718914140587174542655569126028291803061670599591045618774829921762745807806880162707437850829267137384418704724749113616063360083384860442213247855724148653275973401061067706025447387159106697550334208636571418250132134624174122682106623876326203216649542976922216529874515514224666989553958750017895553286306650070428585214908734657822223573699180890417083233335842772683958749151583173457246375057787249197275401246886025547553777241621246564082597664593489984686392117890955139779267376307689518274650950757912355213294158948197286276184739442781779329266924276083027898524955963050455350551883163452395022505671916726496000, 11994273440917712687637388613169219409083466599659526023566129593332045759134400856166624976575339997721399880343722295933514099542109474972394138202871806707057487995125136374322614167229095101475744636893505812012648423407260238171111257518031376065783183126698160378368527369140270722692809859855167515658508626254686942529139096335539039923519662120297995223966821294867302394223368814637089715859045286431608976677952011105206960078866423429876024931001527372301038660602647228328216157429138133234872956964238869993293158586099005424210343316354616647776151792902268526921990078502180772824428230968606804452382271208033249405689651523188744145900827811622209847035771899983966450312146470376546883740673902240000, 6467940556212489417405474336638802335484392699760395431374218345014862393185161626559887727535725595725090611303493698847140469781894772346909349416291750235093205291386723747134430415090217972071523716782269260597256423313378387467515841770922537620998781262280887127401627085287813605099682184093617798662855687732129699431085764792890523481998074750970903102526053512339253218094640362661377854284611234368821061597635426780528427462499913416388106923800552873816896954481776328527725598005227892225448467721745090846286620692355987191111221479734567798875563118062129500330412302504676125481697445435364710015445767039354969566666442363993635348164185830349821499352018308517314220424928071214380723789826651168000, 8763888492122251567894869266873874898486686988922633352637235696661371485557055376112319870654549010712712201174003269894175511129344991455293802001382077702326088063260318648472257986590475221691864480927814566823340549043757282424558639664288854485492809190502288901648827399067886017679415302659601851346218739276176383524464135300300257783725861677061563542444921495388561983557025909381539096116563858525155028196282195263798338649238271206156903898173803303982139255154446725416986776466886630024713982285792590677401280492717686501820542687365103436083189396242517180997065587265353745245109114797561529030228650505574679708238807812742498739721535493637632464332153548343008850844374539931853655932979225484800, 48602847064027590882547227233656089074809590321485829331837820294465824355350749454768069288703667706269638086193779636177253622207641248792903389852806396722788762832956698478903974362990079979155793733092108944223134568132809401748676219906514193918217611173569391200240913837685382821507689491326639683795534792075871401487392385112773696642237588154132565385074188093457472203640498694260142529765797986981446177917870122376992769500303092202084821044156780352185989254729499480555972962331426786585214469627003682459787411505674220252545048496493381516107969020759477438322547401527664807254730802424908338030485938871418660624643609317037416341982425613630786818856716897826118305184898479434837947014743638864000],
    ![0, 0, 0, 0, 0, -2657492861855076817603807759922562752149033081187261154673125423172554405795127633450457431772599811386145290356591764291385426419585858428632762053971984485552435654924499328163370576133669673470582676347474779316914827889529573984266241014657839401697073053305578139596017065330206395514918947346235337375246009689946717836949370218347599498609171027714169471118127548700979844895533253222644740878708294436263056709868940945268755013271149897211869277118883442066881645879087528629505198577404255405166079470522783080993368755994334290597696301587982868732256137998886846081923770043133045873290070140970534604809624758594275126074986886387743228990318971967759577432948551452899121259259026897107924265033881024000, 692183738174527235780654253115750625018868044919602442655893659786058030830113178787589215254688133987888749510657719513086333771577193862899945575274874813156686661454821483315377777220135069603731770787332232883822890723309213900461350648731455792052677093576393192672853952017752074762940876623458088154211449548883136064370820673231265152738613508888868946706504761573846137969459341874844972841407224086140363185750232841222545970314370926766913984903945118895515163357174277443338641964362712122557159912472134217528599688769816111048773876223700759883270609911706605980754667583737579146087230461653160305993615024381364614920788569275476035581613660871247095018160210384165677112893097659327749559626251808000, -1460513453907688211555928104489710573312323996493898881689517609763483091662387317103419554877748807440613803640430116821111565084849992821223158829258909926090417775762572028945409094143946186315684138702993140750763460887825486623540235895369033813077857707143470114675656010131438070807636808584327204885609605990159612917475127529617177321559074712091051194034205519501344188756555545666827486039479984270261861247018216000574830462073916148609472190067000659778185602083752578403738239235849340600406326094407021953225453765723894601913823014011909956280901349438697585558431013337727795119061533107313505114788962528566058299073527003173320340931859363731691997689732121422795007961725412058645586698429102008000, 1582154179094684674243777842792732169110010674480316885412755371050289638680775802297258183646462868391894428923577843304194509477825677119245437739001143226665566847680624484278551920200285257142500725944221521233215348991404495838591410131424599312961905271748259621713878707137905875790541146502662985992174082483647194927350355541283161099534226373176470649469079965259081365726082975684238954885144242143222964826723275749760568783336937404626530999164827085217008464810505943243399633267926555840373833008529271310632613765121557043469333605323061726582528678406815178825684540604223735726222759096261244861294375561633249737251551911699462898846497634154273266202515399877670457536836686410952321497045356853000, -217485082134274695001377269982538358238373892109637459440764293819823220469930843300110743231572877914330007317973980830113132465018149285188991519429612972750047878056646303628218903038467860322982666370491502660821897074914390958026517105081003570298651108421439333450144113379303067539584563652797846349441532980290747723594635798631736563554112929669410730726034403459937318463746301636587509720023105069516205006901482389433759643151670707981696913348704939860457713759795559417470804761308774309613646363900546072259391157809482722531219870933210174202575289447187552233200743773173096536825087107036878682990608471734381575952042709095996946450932882812386682834874409645051254586973256284697653059718532064000, 1328297188151917968667197688955724521398037959768463509034447218439344213290864384814746866723851939660062814020714446201299898675221659769776322398776436567870435850426204533205388948864323464450477268971331079707632326179696050323608378087260686258844753551419902434960504176855329822991212551629688104116490779489846372080862601668146976588088631513241891928792270995609013767059598353604281875090291610828767624257436341339842553495232388507052823183766106335185721718654402839413816285371033536013559243637448956115207678067969564001597681773139171955780069306887473787266096846550821184831251401898524007326411713450881474624919704743049516010527264728695789333848501990110151470807393950164083685039667439696000, -43710453105765566146334203717848253812294508982087647492810232811489026753027346556890224209070861109278575763068221965902041216083857687650634676299191740542886153374656676298941353761368799187119270004615200963553061126100319183952326188517642126953291548445955961615220762885865927007629630041528095693291487215639470158281864563546724588877470097497477643914752567114860813938906281743507945345842312681118697642276187281970824794633017612682487740097008878863540281403062484328489542950477267670952243454121422325869102638568802531276459691001910643147869114180385094251075561152579760114575083070145043352119505401058893382342904656572511958794746246024704450883155241499456901025579579221396669613275404935328000],
    ![0, 0, 0, 0, 0, 0, 1731495280694309698791193595370688299631536298459275280502600383913381112802518015926961697349744956863889284064063546505903328893120736383233508789341432455861983237104854867566583891004187742967273882933077864736660150915487097241316115672871680189000098456057418017702237738706536238796604907974235189909916946530584960258124595642516574072803761448446880424371169229081094498917197339996604145862615864617857657190554339392569232243712122910933271163836354468236799964803468815748861894387965814107032310919315041229062687342896464735314349150342295606590340712805087328859975301967223056124821584998772191980880082548832656039531426435887677843042045682373112429067838028395238701336281543831995555326682054976000, 498912072700197289803300767932302334294809397432513396298859321947690965912593255580248302740437082308361793935311446542415193174339982068304711295558825321731450560161785021830061610222761815991348090589358059210418931976222024538030703607780936105471564760780384134405570261094969905205758072719695409631686146271484853581858572532032405356898555237768012153865043420919857719370413196396237656495012549455930508939225237904620963135157524810214304865447980045964121564492953866579706841503549503825218512043800564296667773201318570968795386198093374901067756950266375998721021897717054287506340122471093482757424559876872501700409444775612132620207463549421134277955867618986284607002529848545152971979656988320000, 1176456651338189541136275600798581388237460275682176447911343847132507837170092418338020138480922215463661337916376560377832650822247677126534901697427287205451864922485657382275446059303807437408711100794515755725459778569469964201873138396805909925773076732163273722964591176783610739486569823338427043686047111169784492242164982637833817668262927506801392286926822087834813777944088474854626852508560768696706810725853302742226075917137927952535153523993048738330326194577079562486643322184652786937671177470863640885669704459010910482412031566259573784353104728041544308476496426632311524196900396498673127937320982016515105595577520725010322404470925070316780169222464712852999073403695807708367282743271764176000, -417303066371842966147265392878695093619090913529035687632669630117045597382043234635485291279975408131072092061517353025798751259365888362748014313169425574246048088640165741875895542270823166188475576737496470240037515771436416216851322015959276052599198048812024780761847529925098805642179017081395758917658951796775919600697611527076980532782190845703714407348527253703070152260249326909268882996803927801381580430085748464790079351258160758954350111905220841510637468313198086826192588744324831904003732007111052398666022074766812598203544692149664023302334526569552844675185665851094381349011131612745239514885574809610976989533778236662608851125423390671764906246203826672426190449069368235859842416069402464000, -708805453344060852341599384918438737352557153153486214685853752028035379521203661522903951938780383177036948416291181957873232467082873137462395779301686829906643669097727698816635428670762037525438275183451036193939149268819315207545704738264182226829683015042644012470337494862629836186895224671771423737522507502503298192158971710419877847877781313726321188112483132787088607334514022053074223148333389155605728575283931775808412314299974155866029235772872410784982926143638349659733960359486764601549149325767169914435967150783215670790839434622287903816531557799058381083439355316661554009211036494824426300953672467831020801213967852639783605981115232793757222886722914061747376734626911379673196420482084313600, 40645704025811525331185546164917739311496711219468018438689938539332183574382794097599413055499928868784312922984041508177971239633316427611636678465339271271963895139846831112033462266409272201258179048606547950426962176334714449693622827892814173865434657295719819617996037706240776068465552771149684410172015129436250402824509817883858187605657797480879653412859041567775952873499697723640440931082397326387096473247161630396120592326853178440156405491079650318284060676083613956846071795254125806962426109621740770369743645747932756144622528516115377861438995796719448672893484611742130442642645667059519467534421186686993468193313434442627145096145855626586258346619185221730929913806909967740148128404843746134400],
    ![0, 0, 0, 0, 0, 0, 0, -4307599430718203201066250633647485748378841326735465994452505594125321812243534125542485979636463509290442508795036219554573213770092967469694227190104436295105943458176323548856632753825273681475811142915772834662142177942992683257810888300212691753632764952660168355009634994379582300763656982844600890248296807076817424627069054919168646379608577920947922515640682017511300896831880598192014241777528587026208714817976064068179248234833144450250855538733874530981584630341535115624255276226937689418743558244363428809394180478346697468588610477306027207243064629143251553847020283568928052074532007663836437108160085609854317391585399557673660740916106038287944322837978917353117858154685699475092553627934597600000, 277161625541190242103129769990832046176426169296153289041499330096947022986889002364209486402875315965158483172333212914876336550878454976921281135025027839624087242711052822690334885667593312515355334005752785258406954233265188929127749515173283859951549863793676399598492792660647911244311607518779209677793023166174741621191394895308048797817572627934907484767944165844623886521496450820439560991360727454521494534869664304605994210606318191406051928611686442852717653264885111449793484433933729309804734562112159791473168686062768010847256997003785616251439887909557332849861274741605994528453550982522254036952058098134854301532507308714160265781103313161857168314369310217075775754434598060441281604654887940000, -139988831715350387080799466037312486645121430474259479835566331799225213600920009223185276369083722244545443124197631685954169016321758566099273323192581264619506849359947218627297809166969474429952154217685340364068696969871603627257505064170745772455528960177921235488536144810085292085174929019304132479581364011549399933545226307063212355675996659994384415535770060481705356610520621485810046677165499744098455782160674021813063376959759578076059391695314582980625626848535334158604118457806915718264590806834621753685945577864750733206103390335742422206374172752588625197932914914190292501953012194348377463520583606957441163831209045502681034421185219779936052709963495133481308608319382537384701713011020716800, 179971548507522601892323598874969953280162227020772610812647114940486170179633324776309669757067891017478953766960450162500531456060620020410204551660195137726705169897887504934448062942695384578074022583009154191676811938385786629430054533144212420245510335512791128670350454238968627869546066599409956312330622258106173698707294725900560112071291209904166632925093805730777928997114859235461771126125230587749776986969859567196725195729170841531850692258101885596569286468549811835760480308444037082977302851474923420301363122403636458220232894246800850895697583105470582064245839214873978592367358927162863875034535855251139203467804413019674300386250557794234155042357903696562064251661320968750572476833884672000, -36479360772630533381702475265976511342905685089787055502740230652139398234707345065969666565406855129589165678709051684659944039207072291796440544294172242819130993548023626413888792508786535910548684425696491838105922628063697381430048669525975153634056846439373381555402620690541610057718297420613772493523455733301583773242324270846556049732253222744250628956596460075693134663033625587248928179075312060251435461770427505725081836911759600018395568208461030269130815088839201194492646867488496805037473182960444262816375142942393093377948132667279181212262558478826857432555961417026068707046552881884159667983646964364901698086335410743205954535654330677437112940333103599412339043534409632250196015943639647648000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 511313517634052498139634498454761565868627577840303486250943741047773691901151115209750308698434770192155014763529778640252164347099804433245814958970327196506841292292749295345313381895146584554806397454672144501091548702590398420400768509912632110620726140956619030476069785055807903087090259145044391620274603314272022213207654659211708147254633106783699497243068326194434068216077221651303907007014702900468771257900965092764199736838117555115167584106823697553766279541499530901459774526601138735918052927019076779401814910016310645769426039067508398759304343781868298889800425688344955881486353441592382469770575559294440669822702572713311749408462219597276726552253989522480837844881014621408135700657918560000, -198251935895021055181452061697533670630372769528859884968433854114740784864690294500946890562314540704151666663603191945257222963881696849024654484765870017910079447936370150345243735610490785750630106768859353899550813263702482669157780036830384406989301292065247724171840602095949898841346876954454147022207375028559674693727364765236995925885368979097517023788957566034627123624804722739716763028419858549493975147740219244005545825262294615384502581040340490776099934367680666328614729755554363809893267156244980980335564905022086369986749331798970806711186389919827262854081319906147819187137125450841799052011645205393724535509805854779283923402026564101267370898884202143844316062321060448699324778966347520000, 736062813848690562511160924983534281592072944917890837847458979668540838983281094274203229420384541445109538583410638552122969489649996691517889670925077189693923267615406741531253114199500408689795517471592451454815317512073286791527563086677507801713764529817769113178278408017488180644578147885500169258240421258185451784761875426344569696619727877728588406194848831002427712224052681386204798622062808347638977801618499511221145209680802100151151416314823096787315534224599442521356840558348554209489246848081679724375340620165886888576615650898689109972681884140595640452484112109874482843691830880555435238133512864222479431279502826673828480392370293575254858355700720967671971409529986281548026710810917856000, 31649426306945368771057177819439510973704264398443277060365490703850237989593574476995644318982582734108575260488760161708996373601110756745231184499068861886094570461159369605022645430525034985587532038294719536894071066997399837347790639013214939633290579317767130719275806532802959257396314378490939652568939042937519995049447282469284434570165633742758929825769501205962224885734268783031223949267483180964198912083974172914444384044838992823705081920106370462167887050613384664934053053417529694442139770188947537608800056494294970148582715425866992038048133237625852746791504182848557534056076361227985584649683076115745431554122444660330716309549825409800273931564416474215155839270399971229134634991281450432000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -377711014387482284888290242907489549406393665412096204831265769602797204812251573480077041692188059935664498428357316233775190341402309175866565250668856065453231173617108357632520751782891389073725718579496431625365253966661361689685111819403716292921598064791624495975313570677115515795413507123722647408139021985868520958245722240365716011993651037324729863756542708784791803901681212769248128330387460258494182725955153086026568806639575688678135019623105177310603406470331064988113966385486731320638040560657452594860538279974551844062598570966718048003100382565666195073397320948350519545052717374041537631967489066459196970905977491613959047977722467585030628273632156687189663825036213218641225224239045280000, 48981557090735566273925378028105685898238361328431967950033124279223644473671529599201733305691115230541335604268390834273965277465734928347970921217230860726148400154944731416306550162354343603384456226629399219528653547017122803147449892792604176785382838680652703572108478501064578888494764449094686569402429474502317522338092081549149649831465895299859149956277115037012254928080934186492138252845533858150400281536678373230238952160990013160029743159719482455252403698901393062128736738533002137954671765311612181143537618342719815837139102359351846815220223361163429199707500978942665569538698286256088226655691283133238191018273919083445651305579213656541469045611761528092405587380112526203266057360510592000, -27645949642019885556102928161211093494488621075527563575762307254672103213390622032752050136994649633766332834841339520274728521837508691474920993379472209112217372347888851941621314414952041799066086680829014739928776503870471098623951839410930831181760480685805343177193778514705355235953864955405164757077291960882819339878073745149964040365753323648687278437117199960532197878850308591056396250605544843953101445193941094071032437161591752517929769545171630347111936068199092959137942618799218271050311584614782836826695784863960453672458386010382238854265860277842001465766083999477132218929310060519425739494796259943033700249212960221142636271500573795491399740299273265085248858595136613919631945060668276816000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1364109085497842665725273067806887584223939157691530764703808040513228933585589567279319158447718390097004240281851099646445801445509071750664210066500251455008985505739924170455243197112108512144825507477161374792101365959229942691853361434093949317420593727206850667608161422194661749595213847995993670364310573248139317567342113642542710535794437543015067218327274296694473263647627236389419184830878753461712525473505492596832556968189801767391776402389207032556551652911880739469053656022951159001724173060686120275886069479406879067817506065297704988698158502408265883972282092048073111236877892051342550757274238918747151745181516624945670219585246754287157105735236212657060623741311528360673925048097273568000, 24506091868447935790346276602806290063592499938412298404092718116430371955576493451294529925246537949720927748883524012570839090844736078244375048408116809967124455370097299749559805868435859178760418371898611186011801037866238341932461715714168547878984127855790718831557015575187787249823568350244811485149021937393036688041102954774330062191554158187828341750271824571280631954214328114623976743824985952123636948863081195111927451579372038320957822051813157742337111207721153292430816921054862804967272109320104727050649819388812004973488196749975711960330703154992704784800064223175469129493462363495837074290355054506396838218617801873531840877474988578702715557442522035794646599195395815794715439674511723872000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18562176199296553179827711287821378752426962188672802416870556525035391153065869878822003673003985761244168618520777625464554082243396049093008274761095817351994834975184210744541165120819409754507146082479279555366558290483497131801135597055042984200527706883995103846018148871397021696075558909577714040867076188776862563994548728620407737965729693365370649414789856963226065093000415170315888438968089525378241647825020288320356174587709140766275156522062459250756232260232028044065099255016444994107126187082407059651878921826381771182554013566049621063128077776751398487319107955793582005180135362087520637561395962707027851614000971392969950421947449800386895097695502489532989837566055423761410300023716437760000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 16 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 12→Fin 12→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 11 16 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 16 d T,by decide⟩
end AquilaFiniteN27K11

namespace AquilaFiniteN28K11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 71222024127784558756170004941192524504709448990424336812121474387636859185508660542395460374336679830814709969313619670760272000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 12 → Fin 12 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 11742963485796178092296948686498628764222338282744569814541207175927391979927701197088356050941287420873156451510686530017000, 1263163005505052284432516167667784505643355253944065625881990434092721919365072170559043763478600981486724246695176252901960, 99136310596741230993202764570626004145036592335495881451656607061727653045973215833656365398740913376394359456524005781680, 61405533635108102671336934251677859148270052624688343293871972781633380395312616890349557229900496329923052628384862786800, 74442862139218862500330226817281125818110555469826823492852971616366794565495418059842615027661996546708537658540371432400, 57165188944052281073582907233150156624837263586274574671446971696112693066644171134670051064982978177599492056214717122800, 40858020296704671285635526686676214870759579056386230101337675023753753688826270834277282576532840003379483859159023744400, 31553333988247094384189875622288325641824200871104143624681911578695244902380156261562793220568046084194842412295080448240, 22946505392841339732168697940263174689736603547743827204965371466344274874533357746518447999209639776251154939724337201000, 22632076245804560246412794196955490109176744015015637437543932392005624386298637338173101983552901866570839161984441090600],
    ![0, 0, 0, -22135718194591048764422317719205282627888917844880899031207642494711184593106084850473442399693311144239397998579139108976, -3990491556375162548059007882879729113722282786126846505260541078234864933717336039249588916276361044496884952561262600032, -5563103716276183892432372941140207677021099159068309806254669631222628888307061612733543782426973518728830836213597069000, -9497977486779693663770467196363971517491164216623065925672266780421941239518622487911832761890436193715544780868712358300, -9933802851664311197837933776280866766260480760044941556902198900382644986137443177545874525366613552687937783949061120500, -8433754231044970142509663352199862329822878361396786789779529496206672356715916000253486319822335391513750291306052576344, -6627018767803208163191591656089844631242447314670442653127777023005036666960378312663908089047774816370869717911329300488, -5435106975964168701542016027540169370837478973683310074200561745638234277168866123785154118719184424737587158956970539600, -5726406473159927531154455734991942512885372676136608143040659339900953868518171102717675144889324077782118816058488285600],
    ![0, 0, 0, 0, 9287099175281156739031225702490560006873269134575742867726966305506609739775055023122477073384647477860773038363151231904, 7775433848432584732158244595899504617337531788694363636831906688801768283905935151048656618362065555364908709227989699200, 5636228516671901340281302406266442745191282176458982349951489436338802487368254421368003647452098431227713870488975818780, 2718164846547810477461732011803571097726684690187013997503298358614471366575811505806072299876746384534068614235829178284, 1736288122951098680368956283734882950359552759525216582108267979255611737341738893599058007261813582188879731515805721960, 1128836350300327812055194969866642027625057136711690791043019670122129968074402093773347155530851326714043106659194841416, 1406841682839754728583172826012301596393391671670113103230920635944293356342831565028775335958997247827177116399534172100, 3776918982758663014243984657146875741335696676313082430339648444650430994000597692495656626173155837831694838169041133980],
    ![0, 0, 0, 0, 0, -564160333451296280603593172183164437834355269850588344966937017083739679308364960569494529223541277418091013755424503400, -36342213137448638765409453043251950156748467098054311023983203755452811232365451906073484601993404335964077702597870020, -165562244473928627276245584701591610114469640110626057001054316631561869637435187143999843662607158939732862413759111132, 78166153454750599459381343869402795195579827103817773804993789754412583003130262604612049260153334231414364393980053984, -71740528539269723534141474912171880873433020129210095180185908230316079949249840409713388925131454223194330760412015720, 242084117767797160556852097722127152659708990888587981825466853851666116327903313470059129464453885265169165765586545780, -2883102823426423239723599887386973493488671344480567865592691473453543179807970725588200511048260035997074705834499334660],
    ![0, 0, 0, 0, 0, 0, 387642569055258207681337242065575167891454056293908820958074735489177555597850781809109859396527536551439780186960891800, -27958761668699565833871341797316234149092394653026261936341394274467224047638351030136408947493450287648089505925872400, 103200144897365087458970238774605542781316750285770172332508049390375422418271332507139863921066264563358504479521776800, -37100657751817595877229952615863689533198753892660757956991681101778425317053133600020636607516644076231103982860510000, 39863204538687162193605626865356646767508360542059895784442838788924014825132108198923593427078771909898014421489220200, 3389052853814798125532429400397070800100409715646805473049416529133288681663515117479244736327661566991430538188239134200],
    ![0, 0, 0, 0, 0, 0, 0, -185324626444204513139228894946670037047012259881288058553113096155783626447939308134781675091791091221925371446758645525, 29402957418062363007386030017961794353177785615424593126193271609872317298829936501140525293142156242400098992084797310, -37723910445410797448241461915953447808315546419888472133009924011250878496640774641482645542766012846327408336900123070, 76838295342526185459528335153968975488351553674260746380165616512880550221456656210146772015994041728139653201065489350, -3409288800971579532032788742677394690390769660156174971708086748297035740899838065973426463024842613545596774666503920900],
    ![0, 0, 0, 0, 0, 0, 0, 0, 20769704931187750420724902870256601554940392252295112697656515780027651360926783565615159602736486485399935946555288782, -29667401234726325671254286194603377797102650272717614127721055992074801277679281568252522957053555513237773140483870646, 60774584272756132213083134769136233302389855582862705582774891480144648741058181176805487481068517755275988294582014950, 3227095618063590522520780292020895952662617694314628878474390280340260742919029055215937987584550373547621837993069445500],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -19003656729169637186105736774368877741897677392273458245734139269091665460719455340900122022273348978941845545517157888, -1206181441183154926746668784898402661846581396690930486943289270479995146900307112865709530027311613037968948436760700, -3289612252642501899110036235970330965398749107506973063020426471571471853742870603344745845636001296561221812844642173820],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -92698128935451943544082796449171653715434455411154545034852653096099593466518046003648206420017798893525818445987687980, 3501685352189492351989531101947792691266962110377264741913349220532282099213015954770218684511598248796114651529179964500],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3348456292459004823236904588960035810594439768624770391575583390492743955414528961619945917878187119004524538429481951700],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 17 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 12→Fin 12→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 11 17 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 17 d T,by decide⟩
end AquilaFiniteN28K11

namespace AquilaFiniteK11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_cuts (a : ℕ) (ha : 11 ≤ a) (hn : 11+a ≤ 28) :
    ∃ D : ℤ, ∃ L : Fin 12→Fin 12→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 11 a D L c i) := by
  have hm : a ≤ 17 := by omega
  interval_cases a <;> first | exact AquilaFiniteN22K11.cert | exact AquilaFiniteN23K11.cert | exact AquilaFiniteN24K11.cert | exact AquilaFiniteN25K11.cert | exact AquilaFiniteN26K11.cert | exact AquilaFiniteN27K11.cert | exact AquilaFiniteN28K11.cert
end AquilaFiniteK11
end


/-! Development module AquilaFiniteK12. -/
section
open BigOperators AquilaGeneral AquilaFiniteCompact
/-! Independently checked exact finite-cut certificates. The strictly upper triangle suffices; the remaining matrix is reconstructed by the proved rule. -/

namespace AquilaFiniteN24K12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 51821597025188264617201100667703301239831029839371856479171997212304041289668442679650912616931374851762922445883029512230728800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 13 → Fin 13 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 2241720992207732859634659282533353151053439116147176231023390143515289880189883633267726993878622615233425740498805808532000, -470825140415280886770185579676478114305240548246778910049629512410131163279785953452297104425406103845776172371885933489660, 287350849026636671532021923941040950939038756375205296242617563973991460595811447184579635004401859589126915114620710724200, 197582663069396782739148334825792637622269135593770344796170436308203375319200437089823751440419828080257713922999777931400, 134884028536324750769918829941671037220074157352912732270734913628534444774061971130285228138602416940611318257119384469300, 69831667014318935302773261439688723363676870167385587622717460258227287703147503912471247099283354526432575192377238451700, 41598712340330662618519276390248539495246964976537705641681381535848637103854497607018221942463799923808141166068565794910, 29612567513111883570322291483459057651926718189560004003440705239119516607955153291404686158423239296301829553895003695050, 54596891692956294298297722379258263276195864484970526147294533633669685495368367456584521820756100229996407997315462466400, 96621594486726475934810654402616591586248027258594709576983088507172855278937729111792398087261424057639918739781005018300, 80807059804041142595395195948833619149867396494363109514740589263202894486700221537289860823838190512574623056031319014450],
    ![0, 0, 0, -158864231200337155306814359669730937136539490069374530376868000059742212515913878670128515147530698543470398440187872436720, -50326759385470330056380372118938105819554500054004150158834137241329311717293539954520467783703850990540529172372090747040, -15684393168185669067206561246641253235305014370457771348879535568274744851387475085311378473768700621603297234999398474100, -7288150010536004049989714548231936761751317723336993170292369664188665317393472289672217328719083403026009355150630671000, -3381825977728089563386429664139505505104935592205203413357993784215184931247297196706025897875089560724311812361857186725, -556298305212764655311800809559296960076318126792282237230451463574360590194953094455716538573406397098291914600429753960, 286243497244277667631551179126117779513186705433593406907544676595958956836494192524858475837549746353583481942366261620, -3217638167651959014987893378132128149829056305128157246193202930167099410008632558240032861633674768103155108712894202600, -15856145612766029966022518827013749035616314228943151298980862213617279477239226085435746223561676187008450655653733615250, -46282262065587293057632214262032502709109744779456074974423404084160431740705851149976647035496912664062977035530628887800],
    ![0, 0, 0, 0, 4108109200544061837540698630196763439129596285247133885227708341468098215430300881120675854584571513894427345133510940560, 3320668245816065374751098792536558746288177955376578561247436371072666399178537112269243387610754252710590708780718503760, 1451049600958920120910253705484091678275824905326101843378228034054815925295781085385625599817635606221315449939341358070, 948930930340583194136766921808171654101781135610120144132696308494370346357492955716539202857564984880411493981176957610, 1053056886485598134487879858763787713669051251152881278104489091126843687345516421992128587521311730682455743598613410858, 801591749083310108704534672815043462216373684893420051545883300628743427713681679057090055731508955911479972179130605686, 10874798177651630886988758128315470779172539105738067419557839611245817162933005155880899440609823042400755876747405770, 1969969764243319908952984196992020869908448837041267859489724114166505817507134074285361913079565512891079445144241461450, 29112708586083862242321898798651179003340406270000797808969198167891506881731122968356027314542795838650372503722840074880],
    ![0, 0, 0, 0, 0, -146411540848953096688160353743754128017605147045397561027484972868698983596111552577080989362850616217861179364569966665, -182812537925297842162958567042721197955829011200250568179240731310460945402131033587957546329046418515250856046581761120, 118363647767064355582509268459064945308153687731290226436347177717541987866737482876682099444607082392189966796893658255, 184274961592197260881675406446177918080398706034305950861971278003904838760190895067563532331058227722634757945838533920, -4266674331288901438721051755018524129190781574067172470664912220532143374275214852568450314065853067671417356422485190, 103241702689626021236472132520088968298699044683699460193970028561800564632181721793383344651995822072208735300324636320, -276065311318521366422588884738810564223584658957208304046770040672573195790360390822114213022299118038678896530132052710, -21059820720463047848247279035588475012360970142084633733990248856841874898898928608918842575002314250798229656500736514400],
    ![0, 0, 0, 0, 0, 0, 48497142314690186345871783715370216571562507754516133223199515765066947181933339472714521639082472420053922788891436000, 106466922911285501965482840394646973823196147399218601513852747097492692076834319657921984247788247880272238933128200925, 71373366008212531565134445284270186510212905023852691213998174003198916956969510461839934432808774167673876503621758030, 163951573533042584275937323533598914578810545065987189635216861608423517069213269623464037111164359238910365172666441930, 375132979204692886384423501456638646161932442003166622923646344666160927833174626241621859473228853150610386647490230775, 414167720206341538481648268884249655882228441091234394696646302246488682373929885749416123789701006355768890161765888675, 17984392703926947134165409487820375764906191773310462320928988808132956014439200496064354724311580032568626414013274860150],
    ![0, 0, 0, 0, 0, 0, 0, -84507845209309757315323822423871970907533038258073452704977808988665880074675624786493046430213898927712377667887079825, -20242321957213791683324733771032939858940180043733614110442000371640403394276381425876462011445548952008928996483957880, -215675822018510425475955348812120971367059786054076375534038842407132318812181701308642679853699275696279625399590116900, -411638586818643403601505816835813324897077352254765984700863449108879728989961537456205308442518475347603787810864677800, -857322833351162555844933214167108472335688476569284230512129006526698399568651183323043614546452480017627175594215546600, -17871493809564955047667596103542560493113133628208217137066943297642430335008419934663568485467911730247303176062468963000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 59231252890972437794541566977547445866286173656727198049300272137892851382591578891146389217654652852799352903203829010, 182738175279566389187421080206824810909839167485318178601071524136464314934739811206298656588296189047008997394876308670, 72342128331077277977516005254360821169204925986521021218968780171570202151972758880289198378987610898472119948368943900, 1070630199033061019348317013217699464565406775088139312402255506375128827625632807206526137148597303435345034272060386425, 18905952233426749898959588544169021013973687840545072305685635934277637536956748530502533895400596391342363044473882992900],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -213786944335210581318954095923483134413183716261903826136961676175942453272990915734256393807901345179753573563064935692, -337197471858324891475219653550627913675875072470902922187893259525874283347450694990277891323191849550244439883304287960, -763689487985695263118018708663380190981152232678662756955550826058391097204127502308469060930292915947641709655911631920, -21354719769902984732981416333620041492062568883599708929112375937208172986104543979939059909750799485605825378248131116880],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 503898682580080213108188635380937313385335279086310121700844784253953303143435878599313268416778364282219579326461223090, 77824903905739937346428420060206780569708787543272189004050994629937607402666019525368950540877336328608120788088430840, 25684507136344595957287552709034218676809320899888048665674470858633291617965844280246000798091654984012072238409377821050],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1283999638470278218903852359415654635971314090108675526844772381514689750890722215555389392996665485453095117311403863050, -34486300087989817668266722340769843521045795118853067169538320869508508252481236309167953645557503271759148165634844788600],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54450457260346783522281674937262365026537008971453263950700481455465002942698347752357936530692322651645755424857926417800],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 12 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 13→Fin 13→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 12 12 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 12 d T,by decide⟩
end AquilaFiniteN24K12

namespace AquilaFiniteN25K12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 227885157135750072051074658893239448745566629747867502799149107979618194043212359017060599586799099989540500853860719568263567049053674719626192000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 13 → Fin 13 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 8719521308697676936879932413002903825336903535684342174583636561571032713425649675603012184003733054224238978840018678682921168534865425327940, 383704931466509067891939445506038932670346622695144883394583193203520119057732288350355701813045420916971275517012833098790509728842308596700, 1225212742594716857295961774350136975794875492312990457403279530357218808936107806114771264287213986898628120472796164185601527923575113248800, 673989519283361068395220975602028644219771909755623475989009922011989549768196607059042222199798625188985446286564572870450747226760060841075, 535661644712272783052497994522046215654185712230295377230968338532684059277789830060284347465936348318172488172744653438178203701735592804760, 270223533841174735001554304573293759098116836263808719143373809503330992773924506870815434348303597835579699099277293121593681643306812783225, 213813343715690032640005278369347754127461257695312633482089695412486316409717771168906206238195303023948558853642729517259801275574306531360, 93417085256105675289972315279175055059054071972454806782120222163894577467980552626544335967879656161906663041631324192384953050048214627790, 33053955386172687124737662336962264360427078448510009634814520814649925543080314806712696396086821908856081145873955487636307696244171955520, 164724074919668141803492977130104548173666109543674134138475445018335178780793049147204188075231237299712884404543217554234931516947284692370, 385232480863308178098723361710193096917747092112935792101850584979012864927037107544441625840082410011865619575244025691637305701092057278920],
    ![0, 0, 0, -694114075344796523859347394115832835425877355087993993883410780401490225306556480506681775342559442001747052611753698181640602332556675817960, -169338018856208873457840969706206469659425371993791858810723748489560444984130247465649186639288804268715750708402130202537458542903127419008, -40738282354127295206386446894096417590051560147676923961050728774834268048646667007678142986675622199754477705511901684861138767994142333000, -13108400818978198246165098445224252660939137731492150007356736961813568047582293444953506649199775486550495094465218737471392850839220091860, -16722442097391465095087666548513413964326540630947373691836401960131730424609595377295043301401865687101330579248248386203825748251820621990, -6895394645280611900219406910690369436813562917422755969061725877048905877864772841342507668308392501345530513420710734181698852893857556480, 5911518576132648796097810866936034744513285861803534204309322848730681171882313196331920518195482958239138700312100757119021379340446455968, -972379794701205462510598357948290568675862854664308340125109182331823696414841643571660990807758743987474275477942453381985260501934241040, -29869130667484691638268088450228605148408065941102976207586468261956426266830280565690355364686374446967816744157900438753696450274070454120, -230772569929148341109071637731154394079405239194052437825083941029581469688665585251537447980149810551038345544472419628123027310312158634240],
    ![0, 0, 0, 0, 9152614127610676586058865239555448539730403449144433428673150818189921783949029795146259390775137977138653466671313031608013811466597390048, 11768247837103955282905270402592173875336784073470856990696993922257475241004452099271882999731012736227793393903537074549067393293636978515, 6720758644310598151961682805869812179994867767797087094720333588382668897235175885804974226368318548859777545320958238889206157988793212350, 4009920412181124570526361621476354151982501315889178281541536079659586446654764591735408242243019411520406153299541278109434697807899680285, 2807334651982936252091169579184836039927277673794569829617581263789300176173684618146882812765681682298913248060521283835637292733350595312, 1602275844077644990659211239499595239130502694615832890950119050102698462044971961750098616711232625911810324937493247690381667922537991489, 2076982800505725922669454339869130442341127862856814234879875560260966757040173430392999979340278893683665446761335559849107299307037815430, 17031068180717392408863033058692600262176663259536112605728713396262914871380676501684879521550950269407402526059000772551946816727976265375, 106210442691650807718414940475832078988226074480398469674647784762807591811515025727434535535285891231381060959759089340592693622498324532820],
    ![0, 0, 0, 0, 0, -397699346280458028333708504806871866308398412519345734384212187280330300459968214940974576916242029311449587250715773811090116956289044360, -305100682248269370231758025912314800570365513845478445457309272744456053229781171855915409567453705977812296016808785502805461010329619960, 368008072184296890104146523891361569620623411964918228772547176411882839890245549886054203327711505476208479624245553470493977337388107772, 371310030554204831558779052602107598098278740404783460910840681314556623163654886096730611015985222966197960911815031389798529435000639808, -171545291652697062888264875329836636543224502810989084102947930629430187792275418841759447733161434028975562577501669630525565427753362240, -499904951742715787930309550169549305004301112008859694386331003203051234896872688413179189085993898789794108055819730586014987677704996240, -4017343522987787219809073808124643193339088260681567892887771964903892352340241355587998151806528330548572907241968004885198795497445549480, -50585692289448527793173033137752517864468118896612160251560680099752151378349964705896134783816497746452938911216990165203739566531301183552],
    ![0, 0, 0, 0, 0, 0, -97217191334476995277456471753754494710568771852516635891399096914243002795279882546120316962539866759329726665758920274965271671110601785, 80076584747808167897699134929800609647924042741692924244928536454304437538519261651587947518414582723901820810363656190479980870920742695, 219067775621750111085816823810412466070409531419412261859862446783940547937691644458079170330761954405894069299451359885837083436662252480, 574561110899539596115124837049352330000283674593339829238786348220236130254316215919618494160251910715724217555852743296517069066701860150, 886579278171791422320759671132573076175328513953635145002036595430954182973914847297837819869216725310233240648754539439366156396538563750, 1544890838475710785287193686754540636013792539627655681819330954837600600994666222599040478343039597964180176163093597379620954472981604110, 36875196664843203140903848386289752215929821500028122687918377443602439103652541026245949384160228059146830092651497062259488785737336468680],
    ![0, 0, 0, 0, 0, 0, 0, -157168484434357621182279267046011486054021226493160911625675135681890553737196423394974641727630826811343954304086164818715243097898592820, -265790156696469337737689370372314280281496595387770420438810663228346219890928358576779503333815593925504567062170435200321455306641070080, -602811056967759908951839710333364316762435052887691004369053742729148527543844597436514718693020293098881186373038273275073749285129273420, -1192092398022257723899188307055412444915771554201964896306322421171413210654474725069243179860793361353631739430296699280071345245559914520, -2662941192218747107931350368583895782231008430078530901540587783810171263855897085918847305889143411322483529283080196373871586266483783280, -38460645620672403497620374398464067735185339646001525235708428151814566286916292679500980226534372128911588462041779757711752722893643597760],
    ![0, 0, 0, 0, 0, 0, 0, 0, 319498005385882680197887614557438539412062103005869956526320240912129359990124355645051582816340859135317683708865872058595607976406370800, 344220064897667243372627379179099086242276011389201411587448656843324408417971735209111152338637976837584322850009967355199775112904197389, 923088767802550750348003080560085436095067557976926007383941563450146313874630295613970381536693324009630453505402684222370533964251722190, 2587266626042334194394872008222512447571022482008756444971600413246858694144442852839279312864187799369711972327952703159408465058159191315, 45343424730180627748894351543909857708047514568504583414720447035670014850043564492323820605283538310565547588953297076297913348002994213820],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -790186469850419396233909320212537794650998249892242281984535089329608378530193246307085766220236792208686491063481839366403987723111749888, -613299435327631500110202254576394185316393119309149964211444604655162537837551816842178700025086547505581586690220693383295235388418628200, -3333854462876481353495018197604208514774626525481587660982498655796368454264973716928772286141211880955600521697734182885881934642641434660, -53382880906081799752631351267481571642192486981891119699752279270792275863812587779464206153015991398987488090730136137492995251878321096320],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1855559632934189486482934631534294893633418094077089488190748055171600358963675280219344275646341348563133986002878246121747496550899308100, 5693820377607908091946492353095945268143989312494156488818920525867684947721069216926831933215782152084882077785745320614749630955890683195, 48905720170172442809295756178544241565912397097012330969651774120555864335490086664903707622789812955915452814322588609158250861706227386312],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 550941517335426142407903296954588739206529092268106497338611878409913897453565241072208675176746171876180901977335555236890056330316853350, -9629945189700020646043449336273696922313463558235683607486031535250762469944492569544616385997980105062781119654679479287951646085761620800],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -55150464625348669304368001313417285733709378516197185010446533359078229758179894135237293227316704073334147287765719864495979964390289170300],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 13 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 13→Fin 13→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 12 13 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 13 d T,by decide⟩
end AquilaFiniteN25K12

namespace AquilaFiniteN26K12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 117491233761293105458372154162315576977091468390967296842953166018417897194536101141653609179112176511068572597306130957064596962080000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 13 → Fin 13 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 10635769864416455058663148915838691861409725450075502395368598139789000797077799950002081207613086827064357260640617613300079953440, 20372859369966732807654142158896685250903821856830106893046851048339800361009565853082179210296278870265776349470893422387186728, 325621222862117882042190245570884535675749341006188543695756321131774836383224306369582005492569753430109678111481024047261688320, 389376638267910683971248554064107129161306384787804017078252723969337041266653280105526347734416094813070526373063758463469362120, 230802985000314933132399400468606770155648879423006289780502634878605665712132899524442659442673444833638246844315708183697057420, 96885075546115053431477205172359596639201948590180843946345768144212549543123089052591768372909454778515406478939020878517821520, 40514453714428293772844535757852388238373450863656950167544255934247363291533262027966358768521507756041426295575481252916949312, 20025353539881096750899540461755128472651246505108445261959825137983726468053432172855875531757432137427991091473584691508161360, 41071504298870285669273448907396640685756432579416447251365387765125998554615956534759938406263239677359214895561673017215237160, 79010392225653274289030690384413507995416230921134398497420170716818946308503893063434004867322132729355456878282222937378843560, 163448067786807077893330849688660602113916205554607234281242584553051567487477281610542525212407461560767306477046574086642485920],
    ![0, 0, 0, -175567971881712089071316958723939295910875933787712165257441326961231076171998076712219463240487852603167481250307066880616594848, -44192329575877354043779463568410341811913583606374340056746215777905046487426264999475174918802520792427964504396545214791255360, -12565124116553238683014499330184292100570137133011844152073848589005886709687072160893847259904800242244773935950471423104365490, -10644726401099949220402623619333972560627559772085575271812517818179485710385320721629326632645748721766534542346347582458921920, -8630089469095561844978456472740223112266895129702795396017277612563558064556477901790190471727420334302693957239104007150806250, -4043053955473448551797661441522848615460933459962950647402082396371737750026148613884118514681806753505164766280973638098300192, 691882397337373171042484348819449081614896965277067902679800042165807891704497695332156690538563315653279359001126695715051270, 1998253923631554047795019070155294331517405607206103616626244735299572065329626638902096750804482825755195444179833112606139440, -8049652092220970606015365863656252175049577130187352777604328196920539462707611664231699239530157279255751499170974504524205770, -52742573142794201605038163281477685260184080594740230764737424263618010413697235651536903228498013598614856035271260970888679600],
    ![0, 0, 0, 0, 3646052797833984689297680316795835954999286731922319381002374767419261652375113955107148523273939340670740681560564778571170800, 7372293992214019352362369313742849034474080139544645184799817123134974549948918312609924903360458163432504907228289569791021750, 6176673172512698524956047846202861883716138538608847886133439357039273407644885676877687128248379793957056985601329308403833540, 3088860715319323892711552734380572012852915896899479192322510007612881925609073049559786331824858988926156993004555224148242950, 1175313842860692026542421017270333385193229812627429953701058998073668530872441647418756460959806538906779780530771992470638312, 542351396983189807374779448860575552437621084421925711362907487803424726624888560002151553756340235164354561524824129353655028, 1214110377039711831887455010108151104726766562897393441000985662149356974036964123028256579644846965674503507894237999042620352, 6480323020048983486629853306670069182299385475981725772490936021657797623811804362753988781317354384773605132161331344513241388, 19811910450898531899986159439131662981209875082105115192534218803468157636673360577953023143705602605790049648715783042453638112],
    ![0, 0, 0, 0, 0, 300308660920956457937776839627296125055261310289673394733688611059444882556937600618316176016108523114836010354456393062106960, 24211289099619084511175277323258402555629682586573143423073755387336884958560325659101652527562286786243477221042196948746080, -59159057999268685274234732907799963235646793280676752743060531336415277982077260946834496357848967727073243446744264110263540, -61130498895322464625544257744523042762603465989223721563029040368949078814119211541144053109404749174390877567590944809518560, -14765126368777000792295548579844779753334151089682499633242906431969126674638521984863497234739836315483639399589558812170640, 4009724076380517038436088746316399451694400674930146142637837013698861285229005522508021527062464365230591958361930080674720, -1012365147514933313034538425988959668660811993762954077612417949278454559235340223421765779887149174078810411072369553036150840, -9392695179173413631520016478609619808022617062605206358428612088926213073882082104882017105308831988556703309422717255792126880],
    ![0, 0, 0, 0, 0, 0, 58119173639794349954946195292192445924417771766893416492318123332351842753693963257521916841420553414017904258300191047103145, 38892496289308190314285123660920283976048973699046387828322009873176009125147930494390913435109619640925106888445905495649785, 240379770386629546045225767607333664316051946729660962757577096441309077787783076718215311214207846544617239068867423054490380, 242406287491125548684830169615730688747610873925670041989991475658929037940091778992819054817419774479486805803088078073815320, 408447596692595062593761274086439515719458246630625236690524280885273658588089699406154954654216483022055305031251067095133475, 1100445230514747572207013307812273091839955574589602489735878986626779525103939593850340124008431175543438422950110298777321055, 13024742802115441497503462506774613005990578783958136107007235140943586066920554205755732564875788626765172601177456690349613840],
    ![0, 0, 0, 0, 0, 0, 0, -293023482875112916425624106591564037641213588574723760236869304742972724295512978163216636953226451575128500637707324578299455, -287682199949824281325601520241233729908722628026604789724665233096090185587213787845756978274849591646550926067977887174433440, -330637129817014264678349713779331504776428598151854810634285355082835520746182662965603581090306226070229720954986853434050350, -340669895153988267188275403056710692791732589579929735662563375762587345176836328861084798804689306837803773971135895591739680, -415951533176841530307745814259772979476107147107574737860446151927897903286874622394416784874650521137068471189103256838369610, -13480145780450115319882569908603191979273209493066533597091404254375077772585185599505715390997264560111353435037415442956360800],
    ![0, 0, 0, 0, 0, 0, 0, 0, 319568792238161162811491669113465195017798031012116186263754333662458421957550247517326196889002008907648785273858228109764020, 58302203377925039994470646938277700506686033692482106117512647707803011574899640258972119135788545744127589527177097098589160, 420749299461575298583128901236643916960037114727889499602447404059489778353235243470636681582734029440155815293531823455054225, 172950861518185719568600548039249558720845566366692485006325937005768495398155100582894472797233116882074853340782052753961325, 11751025141200361046508516705036154318256867554994704970475843041869873972173073269222889567431918666233827506832099593679683600],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -416255336227187051924455326913342593224516615139300935833681423758930482606816286442415068215871460542406069292094447608139776, -146170798291836137231183619956725672424704731673487634115920792799010555910336089569952879874715050245820851494176848074779344, -1136922212716246466220166239911337320156613837277449018272787754769755601654093328788126087039285951541885927610876668850583956, -10068829659537356615504029861182524559357085251827247024619133061512880177954061910617894556809823308392354453691765481899662864],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 661422164332212054113951909465036200557493140209509627385105662953834121111213788853653668708158483609731316109385510364293510, 1606022540228483240754832999098296960522069910863897762585331421960472897305472160233784827346950156559061402721211966580693020, 11001021455097825946674229402582073959916421864258044787124438899892117945918630767971679122844980196183385021457661838759024320],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1420986459579487121983440259515983211926530469627139738522432518140693074657123705737246914119864845693114380937652464000755170, -16259304741717166516982535051268114814661259726503285726397106907667730665398484454098589747888859485666542188490970098309660560],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4780181511235451043864062751384176306227043087918180133990301483242463219253822435587172964023888466920801402755629170544436680],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 14 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 13→Fin 13→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 12 14 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 14 d T,by decide⟩
end AquilaFiniteN26K12

namespace AquilaFiniteN27K12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 23437043918197832541874092806260829620685649571455116598016339444583125779396489946282266453084583688975180664193243183000445130647180673758661651974400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 13 → Fin 13 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 2722433855102529378906930641130337017919566493877606678041520026322353033755130164316919016590887436073133837799679340380478141071718336715536783680, 150501194030772831288675764175548870104475427572736414697990227443709326072003174393479014541096125825410044789877143599108188583716622236716237152, 42639266212579006397737368957826712702190987913139733149909003958312605657541337749751109297231653588940216322956710582544687166253578293287173936, 47149742826350893439244577979080898055681160317822190967095589696445522371935878562978951080881311011549068533209720512476121922061199852551007820, 31714454603089593547375503061142850337701396029189229842833114461129537666763575749093753532614790526731458425978847638161224154002010447334482240, 17327051845778057484438157360260763743136157677794305506808785698332406939327495817093872336123552749224296027585301117012222467876139628697306390, 8267449800523141428685238538147547052902506566607429071257781292856102117730319471025525802188119917833800602845795396763033068641539371181195808, 2829339512314842501058155350947573657422553113599449083078288123575500928804453082286316214634764092857192139410929379674691032844016440859526096, -873530291359476288255718631223046061726157255487943493933154100872693431626732789188302891056600721691338144356757841595384285086880660031707520, -4063325816762345193599463537850158490756247212732812588546504394887005854274051392137094230236432991888825791258122065378415676658594671216100810, -7376965768691071184016007461295226367288906492967795401010224312401191623127402262592389490148493453152026888146712247086692302793570469636960360],
    ![0, 0, 0, -18577541259793702385020046406056431709561599434461668914678901702634011020327408768955818926309336558046968532360527442399519218094381966464275584, -5118422014154526441700453206108317475007869973723166554766305956307481055387165321726993422783951190512261994445451376644453463062326864010282112, -738101657226348274435992529068460727402692501807121385525949872939914269240812342843745818633899612883870592116424312371619507534023336838205200, -828484326083337815616522757089287562443633316645214297355905727384025109490107435087111232312332238111031187649356670553073968989575434589316640, -1313908638793380188338806672798409988213192733977923111253167831020644927387089143690836578180149994166680910856890897650149286694230528699482960, -1468475807863216813277360745481025168439469900003824591670538160804703712862743670288169026886053567030369676428637092982376331925019375981188096, -1397171767009521864699691562858422058441494073922965511840733778125924004202596552648324636518424332228006382566712977338502055515738450047602688, -1280980473381490404690420391750176368148173893587221704315234688782583859350990793963590074750084086957341333590140461233184856482366398229894400, -1323626625968797973041536186830653243492641623947150630209096367207903355934838706622794852520701519449239504742786353942206435538462642996915840, -1948815851081994254009902114414398905877708754884308242632318022418777982777194791388862795089396381703327214296340070170345234969862968443156480],
    ![0, 0, 0, 0, 1484377687500454572320741197068879780197046094977084595259137365203832841081554107223994069146320566163984313656336140443065531564382197583580320, 1674372480064704961403288837374974565085586523889077888636302318575737009681706040751289720836397054370301693876129846516094181114790951443829074, 1237075942131723819127359155659030902035197753120404092103922791023137448411690618399943641847869844117268298360697719074133398021173072150225072, 657781209042737016432275540346638726150618370793746710308064078129883988969367426387321510140166579091097286841109871279049300981773647145973738, 399803671748428265208403980171244975959562377834455750341141574955524265154037670177519767390098940894054715482398819878595765936859895248430336, 131798439424366193160494115109507334861003352231384197987066552430705976121700809997241850319381300009928394794506138648651524918812172980011906, 184718607893462972052924915333699316154999907397192954973165072607754699775109874721992635969347463348629374799790862956225728634202271882981376, 397250526351109053614986339662609505977471708274125512633870613939628856249134556543490737202691021066474113737054161687099085042136968874519090, 1649201856000651732995643060999894864284716500258026176143029741262288373643759231686603235169461062709324724895723569752178425387992476493701168],
    ![0, 0, 0, 0, 0, -141154665548316771155225053364557335567074856137558722895105274131538570516561678549954812464473558931907093710757338275843688558203359757725376, -26976423920513731744839988335272812194318320757772478470237695997626508978019954399316817051000675332577122095554270402296071839392712036076544, 10188622268141503138489419995816042760807340368452161722121610571898539612793676031656907006402584466863024719690186368420988069362559671404928, 5531782967332889070450328089901317955941385559342373997795242161539629073221602706630781020379385666257980465991818566383457602487067469341120, -18947067257511612445926170406129942516174778170549770980818301536515509277455171022348246037929987615006231320903552658496440747738960782227024, -41069258458788384011800823475507942131726302514004545202816904246007108463133554877819332444720853231182300108214260382358845352366248882698240, 1149203998148582367575986918768682001274231934409529302771641783944423540190337773535750304579381960055564219365640421725770960152924039988320, -1163177141902365257956548338814158611376675952957254018676020956237839642405744205283443034131417385250514456606253383874956399952146760176556544],
    ![0, 0, 0, 0, 0, 0, 82159005438323074981528530856903802512413037935827622124887020406452850855979550453239314987689082566590659412291878474201769701419700714052320, 15607948496396093279380241609662664186183148036326487275372011922688664853695356097145814009344743520844531871162854505666066298025955322341515, 61044854999198677602753546386461541521618472098640571196068320030372216043512142153207692907729956431292946773434635533070199241731313585291168, 6706102064683515173898059985204386706449045633893357864998457086557010519916413422061100572514273018244076471101890881627117772350402057591516, 76382721640220137744211698196120916967353740008961165740241249874358643131212161263495121502888807795415421363367629231746217406821923954811760, -25172765466922294853410049047208610463304681459853137237508884631354450665405098759098050176755111096766401669377880401424073252749698802254170, 1397381066900923507345919705829134494763206044721270719046853789775933439977200277071449753113585990889798246993603230828851616245353011725894280],
    ![0, 0, 0, 0, 0, 0, 0, -56699741086573428562130755492522849765675798672772210032829284550597055657365833090805832853355508472600079427971350782072803963987306096758080, -33309803628167137697773440148428600265504796173471647544303574608884021186429301547563915626138313493614574006523080764290201427675809931454016, -33414753060894563711359260377298071579433352121850240798846883547665539957185331654794057545755829295141110951344607539139196561326178939611152, -60658783694191420133772960541593951110213795271877103154233634718254347736056330256107423296263594828021448999917636467709206690795128130727840, 18234634859381554115405174119901204727616075736665655295772031950442997247964700149327903201273144018623209144557768423553594242937397206069840, -1354515267085921730523710537529820641197541460033247474249153748469142197526713313361753872529006890332252866226973173580922551878185163705186560],
    ![0, 0, 0, 0, 0, 0, 0, 0, 48459732227796994457021228178633437222559908373096954972452887113027192092778392625336625699276283633427231549228701678663150956887357476944704, -10067528615060078316975135422595886053498767241268653261127594152132318507505077162024441049726925894622837848833263398971463316857560928737776, 50760929757195542369908223682400598162181191909249922183001027164828135757381284560175355075100407954650131345152424333202012540699828616397040, 10405515241625121360086091216070351580298262572066984770311354164881372148589951862974324500267920823097204870923058430075224786234740051727530, 1342103280998537879199734225756235591888619231722284767418761213958790699030521470315583329624632560743823161282672314015899746232125543126584000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -31985609326817005695876808441208714019396724760195596352594863093558605384460147934481075434925866804060886716970004927207842427563422760532992, -5543685405607050891779270715743657955725315466961327644002573797019269792889639322749956876668696116335025289301980739306671270615465332220096, -26418417853306972495904860510491894563604764743846069951119623218201125000042511718555646234581112411442907698676734262070268142849397965487712, -1322627195373114108348960444567337401513475795248074871922219739419594138960403104068845232002728762620253324663840356732660110621388637380980160],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36432616993949649573330628900760949087676503936261657348675426511115210931597234464647940800613469515586133587695138772228082082534033830822896, -23276059461556068709650647941069228083863526902346484102123671742970694330896810024644637022531278660067661304423091633316093551606961221384012, 1397583865920125083659186287285714347790022784944006985380420072796176143227439861242249567682153965108492704560189069888660329100499738095232744],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 77385158563835188796094090880242129892663185828572343300145646286051069575009508588015665983233094038917020398470350951061262667025056681081440, -1436501770800143310997749120162600818717031357277627663916151719500662904058818853169261850559963149799162731585444139699801480831642924866212480],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 547767877816789615750873963555535762146862981157184463117967960220337867783352155589960919570242579729474942447727435212337769783134491960701040],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 15 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 13→Fin 13→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 12 15 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 15 d T,by decide⟩
end AquilaFiniteN27K12

namespace AquilaFiniteN28K12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 16862238884237121271251459910892556515415852623996166031323344956231374282595093188783213228371448403865193893729586297663237167025147173428800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 13 → Fin 13 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1732858091699780931439206653380471182374581109477019908844714918228878041280881839168287500173219887865256801626689037336184999920202668600, 167706695275129854912064490997152649473304577853135299572649667634206195380504781170223222074105947030540334069887916836814178288573431320, 30496565204237641866744772084027361391529416876355550822811877471756535586436763478375133071661329835544295272413865983680707355820003896, 21849809080343665476599774760868904980946842493008182404147153401610587531520661773256566555670303496084468072326841620670874562159020760, 15638941120570437588571400501013984149795888818704708716656442586052783338186019607357670512723868731056125329496797414207253055548010680, 9611288133324019952193727521149727652426394490651055205794907399660289233525683219216213527537133747328320177429489077674559548729567480, 5025875627254400127115186450864353278602299597029570953395305450482454677988123291976269538240732268542427520550502964357500063693805264, 1834938561955380293433367187611289462763209828337044567506473001689613541483251750714479524600854711076152183145816765638411372960712688, -134923610269640205531898493773449665479200245820588632237713355168312003072863357292625246321324522476671421951148860797604732258586840, -570074909541767199090208619615773556479865080782182162915315024582907199729074970116330382945777897653823663436317704032109724965703320, 2090513146160181267666028645119091553762515621512679808795083013203746888368128250688135512311282132325522196292588941181742305823413320],
    ![0, 0, 0, -21988985439102287616238243062404580779503722688339078827662151617694456742485510104589701399981174728762468795355457329955088893293245272, -3537684343178712972348975025497525188113492009806318104370863769456609987681952271409469790181959186135905329496083951852468754287396288, -148833219960654882950973729611004022341271969480932236165901598966394223887136592324497166904664812213865303185468744669416797960585720, -659145129840505245541269012150029925471273000029737412630888813074835398777110234035929286054950807213148691181222320147974766345197280, -977977413273255045961516374377363677740770387471431587612830453856195135993030426696683568336198188869781607036085561573088452249270360, -854478882714721052313403939092741638568360140276178134954463012451109056174803064238951018765752252256786965209562008598662808107631360, -574651480071884070139653112017570352623873555103863401643838751427917072137009894471951377950370337985777522128757136155310376428581976, -360260835995387208809519945934053698666388982729293946810880161093084675861408563529732282586516280181666345229479087163704943678279680, -433383781458127680086992959311458282102174652512155233564798739263137113925156062129385401232546556105879535668599996316580706758660120, -1254156520533483811071659625573889537432094409922953636230308635048769997945340486196722945433681767555149642904863278364082734326447680],
    ![0, 0, 0, 0, 1559531606922045719483217575042919877821771752944371741384710442703520224302166381140397179874317902569128549036636799839514820252389944, 1391003406064484226871140087901844028247149239217614575182077257110906562008304548347833526172280877678666457808032398755568868937504608, 893134841494322825900452660102955918565021575540693669811725692597338365775413242916509653461461375988950875340539456963886865992851708, 474598911966181890869807941145155877865039710012235469073165714766514026861893248300836679158525448649666049526568677363228625512418028, 277765337188464884684690214095453157144508268796987929585319566078073542654017383569762088400964786388954411150039264162677988422854928, 92531592860966252978759118720033150457268702323428425766454736307867070922914048434770595669138859416494798420835063015674305185932664, 64014207577910275579986554413085161797874163555719290390223683218860679156103546208600210387670558126567524162683412759433072681495604, 196352019209631217268546859398764313516441781856726992428818948039931776172323622200767034447886597179129036797286913659454048734163076, 1064439437729393922850183713328810322625584282439815712589262106206029600933786541244330920860596292799201625694776993728923393966416708],
    ![0, 0, 0, 0, 0, 10555131775240807014521310223608425105416546622949232792648446561878181311057763753964930227853626882809881804399648651744545093846744, -2550851504253619604165382028059449055521459469993743413457217205828456314843043439267564158676386257394482311519402411065444199395968, -7542757132360642499150873320343466480033127487525614557659179082153493677042398651421370557009626297037113895975357100982366327119528, 5082537419134292481860036860110447820270065646549936845339024379301078067171683909741811661398911384175761577044510186867134169262400, 5735398594714467774586853491388436843229219098368316227262557728596845626506707849867770198426786515148546230518150696237677669747476, 28606565863745232449868325012379195930028445829439032783701532381376787700541966162510540365570839022050489660303756063969442464622016, -31318401912341560287818451779947670365246777227128736844676679987902271833821108558466127434397617804930206918112343805903360120940076, -682964621158619938563974349447946991004660235403994353835934095069537049120976745807047826542604499933699400079086289691285179207682272],
    ![0, 0, 0, 0, 0, 0, 24211990126985450202777175975419607950989247790755861869154119359427790845338107366257106399573653727432636688012407077512110695985720, 2119893729765688550571127621346103218263580348618702212759015783661252384286086989886416967220519790749169556273692146914226934499280, 26318861136422937425860042113241768299047997638523012126299113452091232826346073864994051193191404355280688548480667509255418184144268, -2233233592754031118176179933843423563148533440224200388636579907714819571644566653589575302260624007175506622327511315667544406485692, 9528561299166844947815383631081376320469087399379235333848856375772624591875107056403394775814441596446013868647058031929190361633390, -1994252666279106185881038179673103513425960256594919817982775466715667709825653022433330101772867322284354149929637291976122729512850, 652321108432022954767874845813334393549500335682165850387874206994086794483607323073196539006587972916001513037832682506062871721097440],
    ![0, 0, 0, 0, 0, 0, 0, -38485323987877283898595103306203826719903704650768640992510640863075913972768273003669550208445938903745971682600330145116250749201775, -13485120106116817334670185369525253505843052515976794047232860435376476763068539942672157267859677346078978300399523436450590703369056, -16205986889997987918070200854578619195321223119514761786511062868304709107094426643145399660207179582291415706776256391249416058326304, 6031861059730536823408171652253725070500226631675014282106199685292947898044985978200725965557292860139474715363019755401518944503320, 10429009752323772630595480141528598104488980136593458298700596843147518185870934738418131511912985749217662512227486414592817021462730, -588225838714162196085643738208591153502973686943123110350036636114832152208082634329138201104601272905218587290874065486026595842462320],
    ![0, 0, 0, 0, 0, 0, 0, 0, 22140269168234326512470664708507601699689516699450096707124183261944908693305798622512961508328478104386308122490006932025530646347236, -7068483361724065041494371028467276674156038339842226940188031850311344655843002173636412545502914252273581589712865612531638689838640, 5724806018545719444106945924190518098540858907975989798890257543967732523441314255660943970607575461782653305184189003847898313391850, -2364595064608669239231659362987457650746412592918661215608758681829204883450706079708574229202641037765961552960870765857791562065420, 554271430220193987524467279895818736222392725150769234644699656565746290025946166981599846844513969820192009982339796277516681389515180],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -12344048326004804065392851140156813539050459674701574720190344635777395443618447334792189331196597392070867641368874580519621966652568, 6222299182392366563348451586583118580585955572674995361871921456668901542362662058297174281194576996416564813908276520379899669654496, -7079117028501098914211995899457742859495500204410197747857478705981666853512849333726550745460818224721866569482399099487153702807144, -502343650189057109031360051406438814507838348904234848978107706535672314010382055857109321296127520889157195802016118013333367908555776],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5970592894383062662671715399811205993264928098876773283664215587437919598279785838775138447044231420768379277089498156154842169992908, 1553619651587120128805962278746330401855928564153996485525035547782365468698971663143446322509508260324407711216649739050317981292644, 427265377470772642320536055072925498941542557799287631800356759816404486763931955916294959774331644668130638377449025246191696377137468],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -914513482309093058803620796368897247354590550640853642209128011631408562080676154325132868781830388186036993271256731766245278421740, -365188147367013270688470563843697606501586905626907808696299354854604741100349362905680330613970022787898769420698961144073043045947600],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 107707306304712817715154371150629187853198398797259208416281034905945570064182931202165360163327180461381784095132027223385701311613200],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 16 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 13→Fin 13→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 12 16 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 16 d T,by decide⟩
end AquilaFiniteN28K12

namespace AquilaFiniteK12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_cuts (a : ℕ) (ha : 12 ≤ a) (hn : 12+a ≤ 28) :
    ∃ D : ℤ, ∃ L : Fin 13→Fin 13→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 12 a D L c i) := by
  have hm : a ≤ 16 := by omega
  interval_cases a <;> first | exact AquilaFiniteN24K12.cert | exact AquilaFiniteN25K12.cert | exact AquilaFiniteN26K12.cert | exact AquilaFiniteN27K12.cert | exact AquilaFiniteN28K12.cert
end AquilaFiniteK12
end


/-! Development module AquilaFiniteK13. -/
section
open BigOperators AquilaGeneral AquilaFiniteCompact
/-! Independently checked exact finite-cut certificates. The strictly upper triangle suffices; the remaining matrix is reconstructed by the proved rule. -/

namespace AquilaFiniteN26K13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 5502489266658262815645200381341205039000202106074078098926988092028466935066356340941457701205026450007085971610371664503876042558530032229782617929067250000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 14 → Fin 14 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 109843222604584763031281157365247177871831639624703734267080367765669718907992408320716821281171648890693202046196556477532446087606410037948998040399200, -17893735914360138507448560999683745084206362328334831059064903495375186122637994659907969977680152672256449282587673259651849092751440662016828163659200, 14826269577495657486925344526441778454380989253494668236169519616836866052448631674110781891313966214958665736852255916637389761985053800606043482396000, 8565187994047566896346175286117708645984935125861268263616142642730808700355381333415073641960552171084172822709807973318945253071286822297415896124000, 6823067007097808710502308087380635390567366788926145655041297414827941455650775851207679208900992434692050325526958583872609656853054810288000282462800, 3544747591917101424820131412611627700888026735340016552300243172700973605137135067526203213345296217893763926232782948253863916475295648635733038097000, 1846547409422680162539562459131950954665183715193115864070442582484400368881403584767272004208001560783492669541065807940626371436614166404456306383200, 770783618756303668918938581915572444310379951926610619251234080847525780258512959611443367348469587292528131570812658155230080074974448031598529661600, 724411481616032868685085532148257124762628274732133738919260746984407121800545251560026530671812272332853049023983572114127972543668537523818428786000, 2572277329651953832209891670362440339403660846821594539529039475034425087185554034932610232197123909929039338448584724289379687032348853397154166304200, 3033829004227450878445984838147807932651726970371138884861161578842241665391290215507253932131249903786918951948562857913116345739278325517555364603200, 9710053064860333330709025239698752572031013105853546235653491893743045495344999238013549743793868712931138527483371238260529393392046856396022367545200],
    ![0, 0, 0, -11405853604536309421192475321837840169188950727841175974921967878575928305003475489437017473470161467241998471561101402720460067980182530082760484984800, -2342553081917221714820472073580367134129799214009628287831100589516463419436867297310508270220132762289217414960687070357203702365533770239684866117200, -488768937451282735220360384165719699600181409488486607307477714275213962450634763730568190303571927039648304996210887823513682449805052661299678996400, -239124408033013100999322561001250878326043341902485577523981741565415899142398431393457809032007255550026799738831888301172035554507237234634148226800, -165318705461429576975956321853609186026218182957673586826743819272849532964275435730045088351440168391053773789023877833654537040345426411034889978000, -101326255339916471972401818947308771244785985136718378394128332451492652947126158226250073536984188505619631485737444602889120459788132515052867465200, -44184184246614000266067696401429896129195663408021668180286462999536914914363750865341928263080126706263329469780252017984650776389332047022312813800, 32921107547866702017520865351897065767558992493242659656900976872539449811793402159666818741833702821138590139764214381779213270841412063325024431650, 68207514700170823754092459847989256457520321091687725844669879205598089633490057131565858209839059831329740387635321752907456158774675897273195844050, -324741163276225197836575440592016371431728455862162146130502410509646484246513639713403822428102767772279750788329596316512905032259124369718068563500, -3186751867138077511809757645339285901281842553691032372169716038743286090878526498205595979441026923108018614937107081230777814454238029750475157573300],
    ![0, 0, 0, 0, 143436144865447075501850627055896868703465494005186172838909867448405773684373910942309215137046951196590361054998211542066178562297141829501170930800, 214000929292042958344569700245986564667785010439749276185300735103009007108823098634024395506511673272119689469745838700230277670971140746985575302000, 133372526633382200050949136185628648454450459519750475068017129750100770022042292622940077775478365172011008885122704497213065215053589159996911982200, 78872876417219553877647702745090933373587269831880668067019552066598800750654152101114849505596123391075199206623907725156418746367942299106973767800, 53984621205746669971734002907938830833865778431697978959156098807485556700624256980305793569656531195132439033786992704208338458553861063461133397700, 37335260798902005182664788890191701370163290296173148946592490111288793206870883082240971213981505342403578069411085676883507722548116891253337492300, 21495478112925750128539002237422319946829801324483035550094402948261839337266175577576896105999256599191583017488963005590401678739083847718905558700, 37110590429698539534850699012915631640979179459688525110507914331725242487856336226799352409074886107944060109101172508678738595583461727015625182900, 256782341784439665597646320494648238763418353841856573424689220874608164291534214019883696649512804850456516897491774261872714476758580017826826531100, 1461364673716274781849275797717012403634808883935089311695575900012341769203150477066467284504969545811525793504419097132423229867741608078417050674100],
    ![0, 0, 0, 0, 0, -18622039012181291820471301439337610042881537678915975062389902287786183053997016901084876072253815425101980241006923360574297030053478507486019359520, -11133764781983267397880998966300524628600836920198621725764282266947675966021374415373312839547844942070117521586004062003543165059224227262656052740, 1988240404017417000167938505832063082970458397406474474820678538229917808972352175979710783572352845732964393241750752607333419730146254038696046860, 7049936235989969035841010726978127821327109593993070412809897633712253306304473022982435024415642544504302470932738545963991705290470426402566428600, 4440740265682797015624170246761871371757432603378066015858556483081530493364632838041570569102591935985257620422071247299815898519647618067357494888, -2512314068983870477074367635234926883776824464715882203977800065650235592427559812348411156552387477666281582490551044552124794361636963470401777760, -6473790550824779759905171284002256072885750504603036480814128629131784047335219381050945489424537710571271537528050480764614988774046173440689369120, -27960801296229818981492444808897778434554545528884476147895204548649353547799263910388057467225680009552968592933260995527855384619124240444234547120, -579044986124716529516333991521257482772293727296028556954464674591719972489830808724291124117153047089363343880033785449733392050801155280267531344720],
    ![0, 0, 0, 0, 0, 0, -4815888558847207733948884649602391915890540466237049487419833736879779333310089679032052859365169371971368863757673532331070632510840015410034708500, -998972544993033675968126802254920569005481195393935096838161236612729401226494874339866603998519667671090389409689945517569705637553371516104429200, 481568169406023847691362190082815621067463218649520276906491856651987311067337156274436065674660746026632220854563175113393544056133655519683924800, 2949418064800868564439414352447540985664327051680794731553420764859315745408400433501087357979213169257235303866782622594795886392659271317966907640, 10153887410648307311502121730447096300941335018341812785820633228729114424700406734734142989911571810289276709920011073318510626384607899462115412500, 13071787623323390309211253161582009939073912165117529300841440642754362100210247249077196195198564029812046578986827278781684062129946521233439251500, 1055194046225626577786598107675390596307109230019505938007370011563989875573580542522156034871458873957072598267446722435293257281174187520718474800, 479186843907607596795654576161400655043333599846117877788990660927819879247038046497656203505562633272256304157036256194644118436437684062716759560600],
    ![0, 0, 0, 0, 0, 0, 0, -2549564549841123931276514409332438386481759320558385893167795464431885458449839786003020063981806720044190956015427392033040286542804354515457898000, -1318618157505309953267534532723101787455723528125336702573795555120618764436861966517485990760048168517636767849308109412196889231976137091460696500, -5828044879725363519942485966841011262757683784285280562026488714963267472949034528853662671486130384151882886219419438931993156788364150019703421120, -9936616793144717414466251063021289758184795299348465233766687646513262255940876860350530257325382890504645574235574576522658890454987739992414812625, -15583511968472545378589971806706774020864718660069634470001970943877757670437661608040271731608475855647252748294628300942144682604043043651675678525, -9418448292149153241892863779957869365880632145670881261508371945761487331846051695507159602041823924137408757951119272699485985983845266062859860600, -499657903698501624417463620869557988778380932739631535920182893664364779079018372259144545665745924612971373191194739598495731953475420452984368741600],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2813750253322956412370072379542584679581935231756365681552430745108463676726058129868263406339016528319999079709183878037396135972394744572136414200, 2843861772447311136652785250107238247626975378462490253874938218607837298505161180420833809401069686846011739159736468882634155126742277859073663880, 8093538001493780509414235646707395987804339105516925206756586446334726371509054993523263885228868447208445719410404024281565840885637950820154351700, 11103905918417589902564464111509830529674996730371586259345053438955252657535430953484509390479821916206267396645229972302695504762853496194803001900, 14612296387050807744223310914818487634054914964152908325417011485775717687673858460883141859047396013073065104945350012210872833193994029378057084500, 498882358455343784852874954766338525821930317230748918976487514949367092772979833177316884475906891715212953122659115553845769263986105631939522391600],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -5540147107508188550129679351007840879514572251866223579047309972515537159867055895062314158539681081804066817609981589258132323883247069140613719440, -7935212599319716964993786695043721809714105462592659159055230886429320358336196335901955773975771634868423280953998980655106811539962177863730513400, -15473681691030590710251851580418222092266906638792485613400447535486821118150151735184741569141127681393273749093669929843324946817589416891236088100, -18567266013189007767121639652382802003813270222293629841396990624114708551295785987152583508501832919858993709498566958122799808351611568864799113800, -571460600919249211704964220124771955711564284181412535319136952227235849264638888535571407224428950515634827723401197990647358468534047412719299995600],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13397656726658178713056409123980026631964989435369950287872410039545459688938299056252214452953450550665970988353878821626747404956357911902954656020, 10802572920287169096103806464504623530044535159606721074868201368287179832608926969606320529085495481728640266169994516652743170007123858666546096240, 27232040505364700991550612091608814234711561103232894331230364994196616995413629467659995116084602471540062689023403982194092193566990577299806225040, 632061392241941620165593014257182388839672719903620628898806253232720347874742882575684805653438881275703887461976462238044333694716109620337636607920],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -20931667254543751550474997716033522326959545911771728214347705632274112618018141600985092525064306172709237965979544847413098974904487514015152094000, -24786269516554212324054815178798084481287720404644819856332414465564507870996315165342253568696160101868064552723400380149100968970742481163323310400, -731018116836015720794859958995675491687278264230412116730436290165162575997098433288248588379747008217272783408710900426489245762720160705077099006200],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -112999782291476522705273662903365563381633660727229086491534360144077185000777005402941868297911992561033469133436881588408971850745486210195701890200, 443145993145692886505617805021167576420632546351398499712696277002599067098587903458985938762291780285633151479465012410174908537419561630708037144400],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2361485627480164031428049370299330449606889306623494780410227563180795380589053639233571660229333538764299172830088131177780047806672574099708604260200],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 13 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 14→Fin 14→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 13 13 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 13 d T,by decide⟩
end AquilaFiniteN26K13

namespace AquilaFiniteN27K13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 49639642149405378940043114357315274375180750397860677032797542715820568673146596727963632527632020203773947461760757709665482554246672338672930677913167741560000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 14 → Fin 14 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1099373875345376978311051261031281948333437270948800225568719969857234478128862122686613557321758636863049316576951673361620525810672440164562831960710197440, 61942780422553059533986552187681090732694721526215918298838322845771686982285765865691889605556735662251354944205032243868861956680570035147215751877605200, 93752743857281387260361178125070009141637063124525944762168401630587664892351197326020876886590305953048334437580540698881948975447703416898852792296822176, 87983045157290677246057716681524002786372028394289448736949814696753606321577194932272003712733875293087423614349806813687375537301148324110263884542108720, 55680105404967398705709046167574887785426169749358269373107511150740152071330357482326385149795694128271459841865010502541511058600292213881279220527085440, 26992173990274961540881505724991376772855832190838146077906435566336802650491448018336870217311333529383076211564925276764591963858042324443325032014728640, 13135839442891580765622293839264418588252148819505057875242539041977607565712130851219437127906517974724645903095342694785714416425265250848512684470437920, 4758788610408879133229680400538935098867699475981593635074818331844089340101303658756863356145226313917208596760332226558651713001820637809605994511479904, 5919531371167840107446395982650508135333490568610984295403615554904963591451397359254927695119893343772892045193139362968975933168070823781087679782188960, 10450920120880132139660801259384325603538125714988790996818961081241723615686900385035378222708782683740075581140172323810832263045187220274869385350812520, 28822304756085661620533418159490694335415558382003541972086984928759280862004648248550700528772685447986277787212428586206199335924413437266357186552416880, 66946687640001285013517080374891220769874325741721037243339411211574578823914640744098437328354219790264526995159784275516029545312895168902513102875211960],
    ![0, 0, 0, -135192908100733839939935176309745534829955488314805507778339987390258236698336852240824005700806808580136105231028377738885044425621744510867905737093041440, -18083964540325228446758516158115741037413562238612382133520155604685801125504690442510278141984174125379955571736399163257579193508056804120551400500584576, -2076716037011979234339728553775049293163492947091732325696320780017908926495448054448100757515349809723469466624940163242622652585097472256908785709884480, -2235152774753891010748796263303842813715323780094406802052318855485558230184035735183448326818400465384328348831079440746889714762442009072984899423802080, -1846130917367616739261477491312254918512569727068676875799932260149698937028578420382939032984617724774072627523960439500303699020090099347712724908744320, -897717597591862747881985241378540702400381752894933529597083415343469662766893067947067063362774878489341565066376441941773966565507603638965987332093440, -61844956672360389062261973519671313589961298835661130076522571551475509631385123574562920813236086866345778325946197789185288221793250003294844362647424, 500266693783344888331228911292366491197941918324174676335116698706700058431734671306861628835984752966420234598936283163932167369943783782355079013538760, 419892386878334100291815447155102822981206929929910652586137941297160022468503676918100376978041781975227575466680212956275535248592115063145244340955800, -2441019925721213427971072151699464088053870177866025426160751845657000516026952937233754940633513017717456892598242880841955911663248161215104996042400560, -17543445881988184148821249134174818491710518962247127703488774287426514199488378439305954257247583140158021034923091734427734543452050874351712374137184080],
    ![0, 0, 0, 0, 2000112755830819317455043105746190541475881348421255001651589749005102954811453192940963374107256509876912568413126391674847738619762751798054629438491072, 923637830222674848299769257131337306980763081140282377994561242338042199760686093727642818374675133875530796020820293733833858092719914503892366881492960, 876762459424956208911001900499148220889384340278636766268874324626502201500556241226604147100322747374209728767135808223114197680599081590880182761094920, 635428124762506098200354844470964073106143515442620861449193970696270437699978966992527904710023971951547794117080664531556176708159222682793671630433020, 296913196399921692486999449221971912349956509196129836218433056550433176232532403534753759250178526231560869270748916160574248629239084922493833316245760, 90302470551782477419031652810008781386094915747339545570958817286932917580026359748380093431017261778328082767519183644322932027593870138903014001977268, 190013517654026206149634945215237823920492853294064850492711431232846252800224703626276470569613561617822162655950434261581286211943960583966508393160180, 300494590228408822018725842318101064417530057781180383666440008623640704277419579857424543328120557880724073103957129809387000040029641594252014203273950, 1081117103435625448362468001993605087189091392194170766989460733470474916166936974661188061939887704390074461728045104435504128600204879513114329021393280, 10340397644922292088972617410668856915789024689734610295695618693821732720910805071983198320332809617570337330440626792128725466287566432378633904854698920],
    ![0, 0, 0, 0, 0, -8887876820311206950720670921314320319452261417263706652065461362124820733319450401287329346925125840319434413613540822702299327215299494958348905394944, 28616086635249753327903857466712238756368008587356286625356589883845602303395721321901024264357500160067950351280021500046550478324588323633929325269152, -39391709423698830169573788595528494796607542973285416349007856534696159657121028111124944402963159042818634040974747911075473710336089988047675572848096, 46996814163084203616075475100713196512016760971212913931924667269022462354396647247264684703401986839058260546951816432754976017741953861289087705100320, -27020455731699242673849128992691569160383501886326945588640337949671124141601501623255077586930026247227534014699215964137352003870129036094980358722016, 27956660662700985171304436758769156130696912655284257956149632762525764228223454661260468418875968621379979332831692626053886055233965823657665006348528, 30340504566888835556319786482572175988263013843403043769394064711493851176601314343679220064894763470242890127385515496372855970710456640963415917579696, -175262801406634927026861385097669953290212840619335732668435334328363123235511848702982644846617450210009890442179035067219371815564103860298422867314208, -3010027083654142167573315940376946342390305301208628853914371225752321397893736517674519406286466447262202229838309352814325429823097125692428421322033504],
    ![0, 0, 0, 0, 0, 0, 1028692014483941384473025301484528960844497046827862399630969344233814016381317214963354242804611835357924834828230866230568835562137837658406533188960, 12762358117008720640277782957585392404705494855975402536389054041923946525362325269541756080595309802894302327840523319032463704056935200609657655836790, 16639460192213580849819013122739151806027049819387403654763067335810729250945195084098190431902393213708394270940724255679303497623852781401783842932520, 25530747644662520423066570361201103565985346100837299947158008467647795117571561520872032342813248793605680847838645902287134089629507308568276501626412, 50493119190084438502768335975461820811930907011209707554733679886314566808795847007003294864592011322534309119961686451232525352619839073499726122379440, 90154152822189493322324691655820087941744033102413532992948951396026423352161190114748080904744338290830544674092806043307905973086845992181910883201480, 237996199359525767852644366521357400003444049704315989716822608985993620161514470034239866768862146016861848874575435849574346617215847259779682224645360, 2131727853274339366610697702145245681493026888434689283869847398153600437932856287028295143887577141852819592633932792332809690833878370787584272456567640],
    ![0, 0, 0, 0, 0, 0, 0, -29535643215390503331075212790033983271390254472116861784712919878043349418366322630288847158240836534560487818228177219589758405383044041088493458950750, -7914161660176531307042647109754216253556778611328355458323277594312590985552299276693890296440364269957205686979376993360315976445536350533491943678780, -43195751724344604192237939711487710574596716675933038990436065952524692916148053048997206751111147525143040906808437845166228113611999458130676732779468, -32381876082027048930916118074288995908215161435628385911327758146178299490620118019925724216700220036840571561966227719775083398051612677728046790610380, -62028576921244891541687128696446672800557007481061173881535065822110595112256676557618670899923392498304204137749611073553698115045083647045417308790840, -152947894022934981065367513338275359643887054526877541323628153468691441539467140136344180260269595731333918610754014100110742426293111550589613858896220, -2455476475496864373792599662927738296477099915629717571444073450544437435041298242637641725306174904119958041913468752446996979354511566626299391348261740],
    ![0, 0, 0, 0, 0, 0, 0, 0, 24253192713592267727559533096457236908606215817461553098528314684015165032167933384475069182789111270685361740812539279053309805037071859155594893959540, 16716602735183144656303864851473904457332479984050703445006655378307255866626850458644649781726620179071181118748541013711166596593029630475804040862185, 34621751575710528251813445719607874731985228472800089215353300084571700225569337478323219916524371245417101337062282124052000757808818198999236555497620, 69316643238721559353015160126224111199949765772694827820756937630671558611422810688666403390421407543324483048011849346041254627934768380589860884683170, 55094667937244050153427183380642606800741425952381775833241052303871149519599637992022196657383767739508083989566446038670609318465383651733400336231240, 2500626103080576756098637051420432912871418245720678197091520788417904355518113871906004992544530205584227638289318329859868227791864991967169095871342480],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -37902917798254581049243420091079234943513787751080342500416697053793105866713090340898186600911027097365977825491846378652016158091009556209044520095760, -26260762984258226064949467284061572535983953744320170503749213855066587037787747612688289075575000202138244074168997307027906611693116842282130777342960, -64251179933477240940101001868108777494888183586891199923836879690406352730830532329096414101829154672872980131292898782708921181212883543179113321468080, -140007177175712548504474887560079975514958033702315839442505813690802648236975656731534116036260319127145536579732716981455704961462077020789344164991280, -2378141151345194914095101709106775525093215443813719788768617605724960503872210410294229229054904115808324763955566249106368911363764548496158139783266360],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52201099533120865181565573535306026313887207514862793625144310852508783079853995802494292429426755698635580658481397806083102951649611668659634700458144, 54967927783965555991496960950861423823292346689274364842739008573834125660234575655053328965956583603751196562568025350464482039647701548400122983596058, 274202432667381527132349841466293957330008488428455678581733550525106998266247252121514898333998961962839360850047562238638890168164876278573347960448288, 2029910823983991441851075912361904930250213946908001098209466388967561330737626888557624247996692880969758770986795377071127516278316675160160151289481540],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -106944433238771565679872376078608767745049194444314064509482326653415952028464722437485778952702954183126104143914923284392145511518379131590529167124860, -337201025809619053253248090791828087887065457085136779044592625926802836969391172028963847932939795864120382330409146165732372681503561527247133391318880, -3485559468065684293235556884674975759598352466383976530056850196999266098193732356265190075251893675914353670904430000900737495138147057667279273877839120],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 371457135960086271658601300455100669024655136785852605644640074712061093666175956648197934387033723247510994737505304030379931882760574601282750688682200, 9678825395289494916155381266000558586114420045213203344667015156227102618835339860866200745119934653039836584740328538480179898407094083323607545985032890],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24252460030181242750401422496311381431656304141022835378759454784840485340432004100657346238559175361966675028161494740038208346133939626558798092326988800],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 14 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 14→Fin 14→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 13 14 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 14 d T,by decide⟩
end AquilaFiniteN27K13

namespace AquilaFiniteN28K13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 298670825732126114044147320028822045797428704483609897652757557408651442031738907509389404794939709634183313922965281961463697396079500858115171573768121916201443687838022130495362082001600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 14 → Fin 14 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 22073308599450927839635376742207993937914504619704222314493275089439185581988743540680742338645737497183505841209078761481753071029620573930469078639919588602110380906575077285587811200, 636009975822045944548380806663460310533374743359969938152267125294323773936995970377304697518496448796652076087024941572803995354271746742392016325276803089677323281855569032802515360, 399665999387559437994631896823770481631484948312663428573340578431188142591053906368913006930738189440045195558050498997558990355462765753695579685266567112000186066859941714771409512, 425336029199265525332482581292093379589977813243819178591454695001130751177349281210409490756981617968775230880752305392257279721937371086624344005453211624878099358134963054756344840, 243803309403289340614659557656461495971737722605870863891064558043635937826196335147924157749325836991268138956831195217381356064069363677110715995826101418246911892808033294652293930, 118478940272913726170839869346176938131659623255032099927487373226671885777745775775723191557368431655838303242377508168155106990804505757460645887726989295597938880781355886180271210, 59792336003519290962456936142476305663902007670494145660869705927760760098518383220695140797667326379602599576948605737509091154379002163848184593435770157036994782005212229827043760, 34397275642995658978582152351408696170141780860734408584790218637158291734342816344228269374488205875867043556190241287575727714762265906157139945648953214926999379351997476989740848, 17947433581039369048409291723187262647965726014153145013929536047016870355617959302222488912619503705207998129676115685348329203371575976374032917663181688876067952537906230329608680, -7287678978624327392805026715841724641504985996751480770551597105594191243619028396291456576171353720219731789908372001824565079190266970252981452886691569104562311257233504008171320, -64428973515897367215107219886902932853061919907188614490306431950835265637977451456782644918602931545339345637120866395958800275411217102628643122701526084526502352095055330430704160, -202926717861680605515336835991010105161338642764495493569088999740169096955837462765292115032177093571290436690168264382398710404149578504595371233591590248230037308918691116031332640],
    ![0, 0, 0, -376054888642109795730074475477797592947866293910683433722130054819339556865310312237217901650347521635144514267980429977535230252175949797725506948685894276637895533826675657348498480, -72237635897278645504678275074791751965654199862522047690628023897721313006857927378969085268463481821954405912951563770465801100024883479996071403230321944283621554036964337846396784, -2770817943718466386114353337625411868560444275011482164479914130343185867752680921366543014855328386153702634237050332628661225121610796777025207153188837389799231694769639381979440, -1724665198277248944152384917700526514909500728797799937584862213239663936252325531014981268686999401040086245847319180339268382550584676954598720755561538961189829059012893919694190, -9507877978048096957343919776363634337082193739567449464244117203002492491631052226476596356450203899974731258193903701856255954532692585190950181813239743708121163584402666218782830, -7450605395373930637578512198070569131401951304900345950425504974469324931687444618294568552465780328897343549004846255898115643638206773898231734251160882272821135096467909415671320, -7277277192717614365603752563580674374641664581600730978495052395950033043522407493466966484614502112176285343089833637726923297398272627735991936080590986314829182290778553445188536, -1767102723491979030048342550847083283718080091114270283453022292446889673807878217576904179373081608026169388031646367237635034405189330158752513032169815291451477826574944659785520, -2516150857256707278365438105086687710181116021454023411965023960350175573514142402912719396570045239399025292684059189612789237520600734699549097643400421286031134239908030886813720, -3612168266482454869498496796346182375759224065399727946329553715200340677090053490779092494339525710592377661355721525710209682001025551490316064976781033794720109317466492659145140, -24840196087809671529104857636980375488881678839676089287769829822500782606403776582159423328831197626823121288486666644038857855772899591838084204154251382775055038526376799559849980],
    ![0, 0, 0, 0, 7121544970995298288544734795303249463778541202281181286665950411030863360603988483758981349876177285274906376461875403015612487227507994436263583425055455531193303804361855508921456, 8504142523389610169432231098035818421626349947224153272951492063856950290570786142563327927213816348905551692485123898061473017675776205307993629541282629660444225181105369007941040, 7076095093993765305430212791637220068283151360147099636432453936445986515458510166363365677518222691213406923154022916130963707522855972646529347410676956982338024431026498782895030, 4466317519870643030311744448439541224470500494311735601791238847686750213858477431109279940317202829861905129252610277198392299434437263834760620285937343143927520432012041303460690, 2154380726899245752459881951256384516662384234625551869479963228006793549643416729794024511086629703337469096944262795130883770129597034740031092682229884781028354705679573081492120, 870814708491502418935894204314531286069351649026174353434622093802236670137900061372838796872535171811984433987426216158798369410991379693805469505764844667309828977454350459341224, 518586404615998998085012385582022007850482650511174281483223457336278564131256001230149107287138663912702133854435112474858309220599301378317516100865327217956145563496222665650645, 751432951453133174447922564678987418573084872477096366574654165281598883703975117709548945130478278607250482160094710505924719198880238189637402023877958148392624889663273631304695, 2715707314121202851720971466592125316892279436339298032293799801875660657935881604530489325999005518264498511980197000733646304595004541116355036883885004788733501475556863182429250, 17773082116323639096529906244227696002759994792721876213363661309744216638919027854650549242303621029193649812598432000594213280244987677870556467561463304058172342550455095808667470],
    ![0, 0, 0, 0, 0, -475123408174733507478769512411520171934081684448473158311101784749473455291384205003796591747584679145845412282381863416440965349869347445287145865389596445677465932778433662008912, 12802549191344429343136754767106020572212619126059817378389055207143518861936306480863535185362812996676014758861708477338275302057020376371639962239169813765983713038358540753190, -127284399500935486249640078358584585229627454016519561763825009596510791258078583383028306446735767935130242565928816823558394339130302903689040328672529368381854276506911145445498, 357586047063019627939670627944240839837899333434961662327125362828899419994177366010450187412465465131096359380309282441090826559193879495363019661356549410616722515974290812883816, -198448426122192599694168796637733276045996154788674652113727377157771852981159813540006856966641838743558800526331715775018004727416168766814964457320066113665654182112314269673776, 146589212096279391913794778498064527454299351001040265562033893797251953591528079962543899727383218399470382464297398145536276108059806536926413099296855019945790177242903626442734, -235298995749433214402281295329762224621985855971288915834798874561074580447928242345392778498887707791053545455076693030061034221852785606189777166782179681807063657882043156888178, -512871809144081822607025165751645881670750521259034113655518327071550376892445602644738298422447459545013796443166226737698333433657563360852225711708779361392672703125530321403628, -8499382833770740731034229676839423475262576847627673975450181836295368369694733878697123773141886111181415128068091489730588496482316415551774091117092824508457979011279427344570036],
    ![0, 0, 0, 0, 0, 0, 106028145966270084273479951445636822498183891940051099248984136572378030096391963036397972293435628418419033492579038692426072788394468090654848822191510683337813397949163033894250, -17200759395873499038414529134332492395607187800299194626278027048756464210996198839664894604333712881837948134758301698037738463934664952162039515343777260373168030470729894208790, 113705463955159801893555429555619281426488749657984413645675913245730849631203276750425678949512664684453280964573970297335009031404435377374129643946516087355697871359558410843840, 186036293630567716225607819270641083790602151452917202515736508366169629841791829799660814810428876413794683652193478857633083185886229278969296470714137452946189452494065666944384, 112156832949848132027249586319274788606604709236176427029264971499990523701850498295520551381587673831659211318254316528016999503227640041990840931289800283980120389873631761788920, 268310845273482824109700832192288853737889085654373559972719280401881482921492425989063853489719028248843214131969649978367415342947197222128424180634302117637465822691402667041080, 214794340225710262950671549239792731010386749650377810061588722506529817697957976053664653637723622798611225922475787055378485347534155355213644863594361276701673053576185787627480, 7287007543752952383066500788322138934273770905606558219352625416535702828759456371174204850152604415522383690592599409323258364874305456712229219643144263463515499027840148627919720],
    ![0, 0, 0, 0, 0, 0, 0, -259113179474148632739007491985933407160003823610156312548959839826459711742169318184366603377934824578361109991089086083367977734423807515383013962983192814626903866975385409539860, -41285261865969556375267545039201963906888728001693586152938400824721151354559451604132483538558323812837483693277320721350284788142545035101206597356335968082195910193194282929950, -307157763945398516561483419829654384430586753141321776205963037020332606929796966500747724604353463821059888020358221260495244265649221681224434180087898811826628390182890879039490, -99267255400002269438766126787038506432211883892538415973299492190839530596468380371475317435210672748461616658228818583782381746936762468197439203758389411148552977021255881886870, -276661804365453880241921460771776058037028578904183686206427328460907832475544316174882203101924802620201421443573905324668970598491415150595988314275867489026806473338428521393030, -130027296987005879981767658729313450378778288755297805681964765908376165165394765616954062033008791943582111520182540525892377074110854402407473812903890760826389220867603632814360, -7524626782274763666921880328250126563349790830303215499716281113403347726061240225659497720107934288250422885238786510291311930141608961689726607016597306808011654861862178039543880],
    ![0, 0, 0, 0, 0, 0, 0, 0, 143539987571616871645584816142554524698976791335142314037400637694232040582078639062915704242358438619996130171030363902614344376869646770336279288387516865082597641473792210343610, 147364918792395649304141360503574601230480242720085247060766461799894751319485686985151586499938677437949565230751556302774349375183654811555927986632382972143529731395749930873526, 85486644653024366253481404145851754462170043705077574732713222653306640327931393625430918095462535948531418326512190308691691001851431454067217170062169853176632228331093501884485, 182407459142536324484973827420181185850014087574205127226334257149644308786101866481992963817246594376989448354611224793492165190814404645614181494186835270489074665017957398554215, 14341120605482168960354891554455699097806905550201349641093681370989650551048541783394051716312097337047857758751837169184155530854962429506253406130746118961307979028027557177250, 8362192183219638280097634956729534798511273437949298897368698273760100238531223680541548629634780080125445095039870272884227883862581055646502818635677581717667555975167872124403470],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -189948321298296746249492270209773557491822317665978373366712920345235972784005388924321215495797778414722012755179845695284230903491043793027180189174891865383732096195663007485872, -45241962298183352057366210627772195292187814070868866589830470955993464427955875272627501770769538957038582702674576742676191329982696463331935058594839320167159352007813683032760, -151470048436861425657545054638150688490288857238983889855684553941493716564788557316864948771751264813789955961140475386898851835344585659919495614594649149246716178564925707106680, -297094687819351655721654032858899749331377001739462731223743238530954829838431414625504147516827961889337932577965441097901255078260194286147452099016453523659665311362897530459560, -8005119359757555241284850910034852667966173769828141959910700657470499926901688930552063349183812319705715668755910709355419169025944947648364453149926953674909259604196414169087760],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 156396492727767426672291567230418936965590743536674256080100263730447546913413616014095405936159585901623136941325831501978971005933677018827368560646855293674342349609052236211396, 47809529089747112335587604159007117429424531237362563065398199854175874564197898236338951825706922174659424220827701938664358357650147183741833098529756361283475628894831612252036, 299964800933425842491957172672018449016732992065797020982432243740127137743634513850617145261643727724124338798432578613488889209285652088422822512942533893084758581392338201112912, 8577672098746099305801567009567944310779450265422724404807069705570977460928768736273446393478267719983885564914148319404922509864562181306843988511625789476095741361806144045987760],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -116691673553280657309199026873954638541174589589255684249170756379261458893600737122924886559852083771887324774510671145455899014282141500193617859238413446578895897231451748098275, -153520068788392874716552300157956808366828944366051295906745501833676191176089372681376369703997559308609442353876626046827141628655911810417796225144242180181188822253142961310110, -6262965074998033218142362352545209163780258648334012655176794420035769563194801458021096432289164324486973531068858997511143265636284088487826445711821192755320114984971424510306040],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -550952970093054636828495091958716362534199973579967230102632300538313805708006942888439163659511034569845392377394631880385386379726555611416924783685624468623583201860334950898900, 3754849122537247978653895020044243864792142281546314002587862318066762366273161801043470554899882562697686169422655422510447340291102388985259147483717422553316786370947865377274350],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3249256597074221055740377467025866567426266723192638512527643449967557324355283219623171501024944282316682980410943933742035405568055254393558348602565587827317254876595561718273700],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 15 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 14→Fin 14→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 13 15 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 15 d T,by decide⟩
end AquilaFiniteN28K13

namespace AquilaFiniteK13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_cuts (a : ℕ) (ha : 13 ≤ a) (hn : 13+a ≤ 28) :
    ∃ D : ℤ, ∃ L : Fin 14→Fin 14→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 13 a D L c i) := by
  have hm : a ≤ 15 := by omega
  interval_cases a <;> first | exact AquilaFiniteN26K13.cert | exact AquilaFiniteN27K13.cert | exact AquilaFiniteN28K13.cert
end AquilaFiniteK13
end


/-! Development module AquilaFiniteK14. -/
section
open BigOperators AquilaGeneral AquilaFiniteCompact
/-! Independently checked exact finite-cut certificates. The strictly upper triangle suffices; the remaining matrix is reconstructed by the proved rule. -/

namespace AquilaFiniteN28K14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 56725229776899017938550074606276877834361426264692325015254270027274274194183843022380086546421842638054756770388657745854785016989041191432676100746143854579122769756449813759707693926167049873075840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 15 → Fin 15 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 972584160417216270676868356264291888361414931806274402574004573510574921574941239963428575547151739089930062166244760311032345124057982017576563841082039652166487094800440306212553633034654032480, -253890678449985757686692078597098384950830650619128176286693022694277497911196282743977069732758980180189807609101641541084778387194569735316571051701772938113690166242430764972269324311655587200, 97938510609447199537315563708687468162519045645997198945945959006062661496246205124842504119122044143451482585089562483275038066364046865074005618878388399641831693270590342419587065114875327360, 61471271419273304581293546678894403689185535615993030430892022536910373332065221559184705043573403775230189266363922320639056613161635038329150827525968933670378096439453159862331001209650587168, 32383588725273979540418300532475049699501574377793251771080851763109516868872764894523752411687960807060419239816430421823102238174570103690829973639662670581107095675797902868771918547009410688, 13425838029367844839577251922013971203596633553284905117421963911771064031971375096300050727530424555079091828321153266657955247172945525230718491930898684666110125819248397175097432994084559648, 8524862276954495374896742857668351896806958156442314031876986755662954722942525871585381748731044743230395696158955334879966114232756672971001417110254427989018067600130490043609848569731785008, 4848554092434840255611578729579135628242162228237115498403257683399038325997403865334028550399257107862294313200530005760511697256978379879686894815449177105066930560188534091032835336195746800, 3873196935901721817799571733920917135032621315362172290204826597887219297655166404118649558910975251192927051303755212654639826296188479670655389415163290188671835626341957027465193286460450480, 4977901610021504495254223565699811134804004640678317671154889276144909996951069645448911053815832690039122674512371206421168181180271024582073266071776370453444060080630978407591954563562783088, 523232660285944917450380403160750214652780949481047078406688408093099769250145030306567920791866791589296557912707157198466014171671860156236061544401756247499176356889147526316811487144640100, 8272585645567927580721373057086088775499935293183794494076998042864194807577037869430570245691050089046623921910918659807306225876740622356365093264111437097898669187544669756361703570166926908, 55551200038932609123540503233437319409187360147687289696627311241136733236777268266483513376372270601519930488243405318703928530836442536501756913052617542921155785426865959391711540711488640196],
    ![0, 0, 0, -120847872254881541432431317371048099697825786921042519930166048195019686468931760100760248409925390058888332569885858097007342147584959726451967955346521231892405637553497345316268138186445761888, -18050272995914481934810909292281503137027605147305012651236718994356048749906368460785077956066160912044262778807929265553185618098308741041178192780407320999519105370467095177543288146258963008, -3470073673476884074541959121752459317785032108516300198639524787758920505110749162775185466525714369879519198552097509011595438225745421637124156129417924571933083307062101792022450279265638624, -1412163751858868650557638550462528543260635464026313543585202806974805769684139704298160523226442010893391774379481121362666134827752971472091028152772029482249604980609411801354730497854313216, -1294796275034726610576705117891708426946333912331974541613077079403291642084639801449528179899078702234036599190577737263998355351028567770031563888939559296725168840633084832201585734489978976, -437418337053709757149147965053889707172364390652679273033818467614595045895358802452659412063388161440041648707577876711989079607973968205250156069596030732566869440474944618757310309956213312, -424830302507009233608306873340671031987332071543388947325568198005969303688856001632359729727772280535647270080086293509385433196923164954713541459263377482537412483888229013828670704844228448, -77412588584099652156013855044870430119542695693900096332591949558990324572901958049735350750110515691122565271290341953174094899559317618325412534244278864873900286317489850490144471631444992, 421261385699146020960693441152300549751614518209766373986649315799583800689759204554203814701712926523854152472455577386286814038288413681525925211869915739352022589139676252313862564804840352, 431079616912198630035864453166788779265211631387774374890486825660191597187590879599710198128590438077101958219468950873844212118389420077808539353030526892879328116356663092227011762186579392, -1944458145648013056860277155073203776893918135847724605159232139370678027200421366781956069768733359931563635927933612132503155976270830565673810265631009600414891240151664238679732625351431648, -21041170757947235873240848600380475434798319959554044071327579497060771379293102965329058410910377083430696658650977106183458485215361863259400294135059847516857801129684469626982081169603338496],
    ![0, 0, 0, 0, 1781333622094340507871552569942947917737183718669841437815320427476011902645193922475192379211950002290410668822400858027460127006558475616849011449553614759919056395991608232643912138422706048, 506396843465416788058444681109227881291253563299090782855739452439138919697727531804606514588951663586150353991591364533191292750332561425613297550839108693631949564069346933857050463366217888, 557339989283734714722236169535373367578791617823283604533635861461089829716064885439518582623741063800677514165531756549066549623113002819210224812875083204153517781571965002564545195665383968, 266626308131220888880579970965172417440452493178505145298970998888022186904385593985561994860337733920232490705923999268564128525776329562608686869204009822930902477547466330617033018977618496, 214673629435933403535559627235573227970053694690652999756201425141366767971660524204703064231139101021456730853279673559530024557500876894179511509659478150887936269112304009263934842063031776, 1139535350730895563547596003442718487206279586141169279581889019791674837835856924176251405079058946752190900222711454110292754981781854613173558012690132762937504408638759717519085778819824, 27416874018194035031058829795011369554603090015397455276372049731561405265188241999450795922735606052584851433306420300942814386095896777043758033310858117742097704938159008665537537911660579, 107997144516295284953579833254742433806623035321040273087179862886855721613482063535369159390248081770719957424349113865999398304527180611086287059371850693702766337135459796748536345024084111, 166042340955626142203473025162962967980372210195914093446466235111138130812421698464486697438580181138726029883333158574764244599680942518051133188069798846730816103531935663606130271586784406, 869819672949096930039358913329631944067902049428792480484852710415566339714991846467380090745765866476930358672023270382409788066198460491345692121248345560162526688854163767638529486748849534, 7468484365452263624325048377635912483148720474342282257903301103071187147032831793486869736096598767102676533060934171935165818736118905076972545281946552067035567969502052573331751806542511741],
    ![0, 0, 0, 0, 0, -27844121942376702783501122892683619581262888888320149350052278598511597550196326218358734732031258778891896403736377716787437615984658023149397931890837787587462669482682263717867294338848000, 22318756724243748068821680683818487639456264399535930285623155194142521372174575398918300858674462622863727569892701193879037697734020827782669866875941132170937023484674523052009364590470592, -16091417466692303137816341978013067244914805857139029102047819995234222128763167726953652397112935218165110140470187277739613449723110333558188423974688322940001089967472969585782227774757312, 6792636725616799810561785263861908245488343428811545723477701853959818535817720529127788505055725965209049745643624601536152994179883612906032722071977997926841422258297389068804861506750080, 9583480616254212970974986178180626626325468949899838397776205366133569032126555120964370762922743331596906271454917743958554539441357838704986376213246175041647975130057950236472369799842960, -6548599290242978545175329435193770477288443523883152948573583292574644562154565019689597220673454676125485826813026274402897425926669707500856182399715812514806864820341415608469342938110560, 17043184039743998050405208499518955900235901989263493000656263659973977887471962621735771001025265511955027264150399053606485328568524512349782829014892243742376048291500004977123055944158576, 20239888962861311495780881923275117292506802732011365673733338553085520906115217625485314955533841323663833990795480226139696061790800486717947476836549291258571411543355209519247974244593216, -172519670259327854159387419960747796961110196811335438064482709095532759528140063521525399102342314596015292382732692221018996668668302231313241758776971457283263098792503094423634399514412112, -2491998099393449634905746112287431536309135855187729870828174231610134953349886723538217207741925869369427240568967797802342715065934153551636352302121542148928163687138086517513958778348147040],
    ![0, 0, 0, 0, 0, 0, 196041180123683728362422959695584058303700486133362582603038042670495543127580061307600107279592218162142379058613370797587051567822367843227205625981705968405891829585283104837041079402112, -4379513769392565778513678766296098524977199961421609485926991282219746554981526982227415483649603578800774200203235333797408516231453689932849146687654430328170089276291465008355108510874752, 5921865161006052395952347932913667963540823536083050501240777973390373562432890206994372810255255416262443370822762097061584714088526843720386655873979196281009570047371829916343396496251276, 2251891696896357321804577679983642382206005831662498858182243964665131306114286082871281434205493326557432717639822101404174707948465298831073483829367147582919425722086030148440525965802828, 16615511456268969966672365610820933698869777881628497414556048736120693333505397533475578120631285840128098517113089429304659757413984018838250477435242309537786766072302499672040154385139784, 18919214024378929151674705444139224497138151824817185771522623422839946472701285702586198747499522364758285332831556466374860607591940618506565373589200992891529163565018106823935459200813608, 44809184424773840312768547669509740530075464263495152936876986704893638035994087903152045708330878109372032124477952099024526390798171605267442762817200672129699537511070349857837305595687112, 152173724913543207678520733562128548157743992505891938835758473591395142223722912109258184617944887817198633348108865876352752970037206591279291064501208580160116097766558391449495185631665136, 1473994410644377281895326462608714451055182427267969742380962247880020901461801579852984617646386086793162744828873384405626208085983022861096439784015615281211176465320383242773091875993159260],
    ![0, 0, 0, 0, 0, 0, 0, -8149203409531136720551246701973769420434972863660882467628179292875528839275679793676457555475005570445006148186469465101693722407735315948594238939760464563049223722530505789167580058513288, -5814088342576315702084611418714476158700219083146813407109129853929715457215126121513620763289061439138941987416398686386264011661901490168170062481265166385813176587314379915919117719075808, -7975523739592171537154715588503041095625163195902423360650650328008804914977679069918004819179688513682343598037439913571694224477448231710023456109746487510318417807453528434756366603702208, -14746639836709817784393548129592150737513378190242676132362837042013961430257397182879057156580241768431633677734247016511682210914691962132996797966948386788872424016244883328411463692598496, -14050323669562606848675265775309760658594260228645988580055341341860065999210712231089783640656199185762802193109930299264766485875636133637914249321664277403031023101671332335888275445644112, -23608954409623898443098124609552868078162522647076407758561766778801801479191522115239424101596563847113967106779964248378572540198043726165261413740480804889762095205781713000121937797003040, -59914618406010791147918424750894549085669612874166862292384498289127939240334291196390853221808046656819488228376736115266370028730396379095673896167394827031695301938427851297097579298740736, -1310361120799649201201968685890508996961773986046050495958399649798430140771992333301464880942792460506606869525215361473148866069115537647553459260837680696964901592901283744210289914431632032],
    ![0, 0, 0, 0, 0, 0, 0, 0, 7099378619629724119391928952595099776200336251025973262962692640488428741964564527034330338104704233334798255407561988876120737784677695495216246340636622092281483982796128687556165258430416, 1473278720466088882805736116720159307080592630491908274626061805504534456128188328611178170896982576034617179866693649502881284041915626137166098999081721671553653400374891652990171183004692, 11224919702571649456542862082086322098599989399534679179360666854249968628317336611087044726243972734573880085039871562288349027307238208649562110444105103259296433594205082627424920850487063, 9805568562176843506007600135862522784660351530806910025530222347052942564202559623304530417623270586595503825967612754048021782957715972681697413035328742029095727666201901077663726600259167, 26373100123689577626217464904995191984103538159580991311319401007225937750492595793026401107004893667108050927014762254606488401653735090355948042640141714611692624039067432185050049623028698, 20021754110612702871505443278834013849103148646128072745600889391204260228234407722038678101936691186954063881849995742041688858876670871305792166488984728735697133675361047729243390713334414, 1233811004047937364315003855253556454277647209363214982949365889338534292230932427518648960749500700032494718778977981147741925818035127204863935834751094034849858645001899595086268231983160185],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -6016359741794083293622722165667428918319202816279810070704471050070541567190850790877759562622076709719972992710526523865039520392334503059571831205306839595631224185968542625635280483334520, -9839019464728331867856607976715604355493419855234250228906236228633130626357074544806409524848404181830216119897861000054261337673558119877758759160874007161910869878215904534091945065253632, -16196152925527309173732797200119595521390725937456936200154043472287450807256089982727941984512435146887256764254243503618320121950255748628961302659005318098812229856499596443403025032137824, -32273590977600098325481165985820844479900847163018211646125480510308647521449187461576606178550130238509765125956809715754590067073588066273757138247390427695449054238818440230197343691826240, -38283271961877688112597924171127164557805650674348899220829719169779011549186984381866138123636948751329901443482472811633631064561930971540513541955240312314926461551721165721639450357331396, -1261620486884252418487438068240755283874170287622395044732015736680640021212850567175201191754138512901397531867275303681605011712714025544194720744531591646508232869531923105695564299730156368],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11800782221396466658000914920634078845275923634736952123317577486017908538286715581393484212251396049285712042881371277699457082977354115773431396209564515895225372301870841972484122085358456, 7965253164196089595882659236123723800989623495991343633424112766867202458471773725209895670883517093873515338215042180124744446180428356457844190019591317767306610012099507518886672499250736, 22073543428583887542806123512642203179984660561001016712166773850451785430915201809235363009965728083778022705640485960055002027399058957410732641453126186350268038580544552136528520574734340, 120710027731775253169707437871868383974905987464485428917073676989279910548749425462507793176049179367385585470269200158474077857640355205112055255296651240548260555581605861154387419879548768, 1594544991510129278750004583438177561065438039369432344830945728966068427605093871492690612162772224564095643039908028766668699432731013927565429697521510643579350537436005124532217577332024620],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -20988386811636228370528219127059741549429858072620569185362020030298842052971483901279340698317306842923039226891348149766990870513098992975273655231915741755897280094893449791909702006343769, -33528143922449248360335599727857046901696424142042506429304403485956575582925948634810166140046616720149850339590063855098383644855232589076057940271590170182789164860142210359778461111382208, -213545881591292945345065171027906595861739535642748208963909527300353354628714672785898023000132958493300918134130668214847273275709910135595864457652275228729347512020093318461434068640723376, -2482773067194355230206689468090487348613548421585366046413347972673735543305337154431355657429842977179560773716328942150843424938831016634920419419698028189559138599144899104371119859583601408],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26494256546078460245820456153247553200830974842991273408547415019739181046157375620936726322749815789150521801712964936008532121726136038653010619287894924730951362019704134562060691888560570, 120700929145069024470419432565796827799653212306002535543279907655181036586396902796224250651329740314387417481343556541607898306848576658212072035186430060452606791393753547581359561626795026, 3713378698656060867006252943387476293158814868343876174100913174276019559514915004630852782560703603757694556742425714301103228889690839414125633836878197485324903315735002322368758279152134853],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -377417001971840993787566161917502619374411804558623693070815494345628974707131321895768123265559809807450383035233659898997506933508506757407986625097162587352838874546010851359472108394908784, -5583586080431962383138012720341071299458163745653585526677074465305674342973243738776921936079988840148678128179448095155181445993768313188242291695199662836960098620293736192187941013349066784],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9607713274588781094881250143811524599751448332972153797092179557716094100852684418845842225770217870226658805268760415644314127349822345236763000360051513724954522277225255124245136443271681860],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 14 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 15→Fin 15→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 14 14 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 14 d T,by decide⟩
end AquilaFiniteN28K14

namespace AquilaFiniteK14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_cuts (a : ℕ) (ha : 14 ≤ a) (hn : 14+a ≤ 28) :
    ∃ D : ℤ, ∃ L : Fin 15→Fin 15→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 14 a D L c i) := by
  have hm : a ≤ 14 := by omega
  interval_cases a <;> first | exact AquilaFiniteN28K14.cert
end AquilaFiniteK14
end


/-! Development module AquilaKnownFinite. -/
section
namespace AquilaKnownFinite
/- New exact finite certificates, for every previously unresolved smaller cut
 up to a total of 28 particles. -/
theorem all_finite (k a : ℕ) (hk : 10 ≤ k) (ha : k ≤ a) (hn : k+a ≤ 28) :
    ∃ D : ℤ, ∃ L : Fin (k+1)→Fin (k+1)→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R k a D L c i) := by
  have hk14 : k ≤ 14 := by omega
  interval_cases k <;> first
    | exact AquilaFiniteK10.all_cuts a ha hn
    | exact AquilaFiniteK11.all_cuts a ha hn
    | exact AquilaFiniteK12.all_cuts a ha hn
    | exact AquilaFiniteK13.all_cuts a ha hn
    | exact AquilaFiniteK14.all_cuts a ha hn
end AquilaKnownFinite
end


/-! Development module FermionTightReduction. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionComplement FermionPauli
namespace OMA.R_fermionic_k_body_purity_slater_maximal_R1

/- Remaining smaller cuts with moderately many particles, beyond the checked
 finite certificates. Find a nonnegative row certificate. -/
def H1 : Prop := ∀ k a : ℕ, 10 ≤ k → k ≤ a → 28 < k+a → a < 4096*k^5 →
    ∃ D : ℤ, ∃ L : Fin (k+1)→Fin (k+1)→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R k a D L c i)

/- Large-complement regime, for which Aquila's section 9 gives a separate
 binomial-inversion argument. This is solely a finite real linear inequality;
 no fermionic states or tensor contractions remain. -/
def H2 : Prop := ∀ k a : ℕ, 10 ≤ k → k ≤ a → 4096*k^5 ≤ a →
    ∀ u : Fin (k+1)→Fin (k+1)→ℝ,
      (∀ c i,0 ≤ u c i) →
      (∀ c b,(∑ i,u c i*(AquilaGeneral.V k a c i b:ℝ))=∑ i,u b i*(AquilaGeneral.V k a b i c:ℝ)) →
      u (Fin.last k) (Fin.last k) ≤ ∑ i,u 0 i

/- Complete physical contraction reduction, all k≤9 and all totals ≤28
 discharged; only the two pure arithmetic regimes above remain. -/
theorem main : H1 → H2 → type_of% @OMA.S_fermionic_k_body_purity_slater_maximal.main := by
  intro h1 h2
  apply FermionReduction.reduction_basic
  intro d k a hk hka hd Ψ ha hn
  let C : ℝ := ((k+a).choose k:ℝ)
  let P : ℝ := C^2*purity Ψ
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Nat.choose_pos (by omega : k ≤ k+a)
  obtain ⟨u,hu,hs,hP,hQ⟩ := FermionH1.H1_proof d k a hk hka hd Ψ ha hn
  have hbound : u (Fin.last k) (Fin.last k) ≤ ∑ i,u 0 i := by
    by_cases hk9 : k ≤ 9
    · obtain ⟨D,L,hD,hsk,hR⟩ := AquilaKnownSmall.all_small k a hk hk9 hka
      exact AquilaGeneral.certificate_bound D L hD hsk hR u hu hs
    by_cases hn28 : k+a ≤ 28
    · obtain ⟨D,L,hD,hsk,hR⟩ := AquilaKnownFinite.all_finite k a (by omega) hka hn28
      exact AquilaGeneral.certificate_bound D L hD hsk hR u hu hs
    by_cases hlarge : 4096*k^5 ≤ a
    · exact h2 k a (by omega) hka hlarge u hu hs
    · obtain ⟨D,L,hD,hsk,hR⟩ := h1 k a (by omega) hka (by omega) (by omega)
      exact AquilaGeneral.certificate_bound D L hD hsk hR u hu hs
  change P=∑ i,u 0 i at hP
  change P^2/C ≤ u (Fin.last k) (Fin.last k) at hQ
  rw [← hP] at hbound
  have hle : P^2/C ≤ P := hQ.trans hbound
  have hp : 0 ≤ P := by rw [hP]; exact Finset.sum_nonneg (fun i _=>hu 0 i)
  have hh := (div_le_iff₀ hC).mp hle
  have hPC : P ≤ C := by
    by_contra! hbad
    nlinarith [mul_pos (sub_pos.mpr hbad) (lt_trans hC hbad)]
  change purity Ψ ≤ 1/C
  apply (le_div_iff₀ hC).2
  have he : 0 ≤ C*(1-purity Ψ*C) := by dsimp [P] at hPC; nlinarith only [hPC]
  have hh' := nonneg_of_mul_nonneg_right he hC
  linarith

end OMA.R_fermionic_k_body_purity_slater_maximal_R1
end

