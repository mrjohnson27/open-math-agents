import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
/-! Credit: @eetswa7 with OpenAI Dot agents. Exact norm classification, including the elementary depressed-cubic norm/color contradiction. -/

/- Credit @eetswa7. Classical geometry: Colliot-Thélène and Salberger, Arithmetic on some singular cubic hypersurfaces, Propositions 1.4–1.6 (norm-form normal form). https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/CTSalberger.pdf . Actual finite-field plane-contained contradiction via two trace-linear constraints, formalized chart and cap reduction. Child only after prerequisite accepted. -/


namespace Green68ThreeSingularLine
open MvPolynomial Finset
variable {K E : Type*} [Field K] [Field E]

theorem line_restriction_degree {d : ℕ} (i : K →+* E)
    (x y : Fin 5 → K) (G : MvPolynomial (Fin 5) K)
    (hG : G.totalDegree ≤ d) :
    (eval₂ (Polynomial.C.comp i)
      (fun j => Polynomial.C (i (x j)) + Polynomial.X * Polynomial.C (i (y j))) G).natDegree ≤ d := by
  classical
  rw [eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  refine Polynomial.natDegree_mul_le.trans ?_
  simp only [RingHom.comp_apply, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  exact (Finset.sum_le_sum fun j hj => by
    have hl : (Polynomial.C (i (x j)) + Polynomial.X * Polynomial.C (i (y j))).natDegree ≤ 1 := by
      refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
      exact Polynomial.natDegree_mul_le.trans (by simp)
    simpa using (Polynomial.natDegree_pow_le_of_le (m j) hl)).trans
      ((MvPolynomial.le_totalDegree hm).trans hG)

theorem line_restriction_eval (i : K →+* E)
    (x y : Fin 5 → K) (G : MvPolynomial (Fin 5) K) (t : E) :
    Polynomial.eval t (eval₂ (Polynomial.C.comp i)
      (fun j => Polynomial.C (i (x j)) + Polynomial.X * Polynomial.C (i (y j))) G) =
    eval₂ i (fun j => i (x j) + t * i (y j)) G := by
  rw [eval₂_eq, eval₂_eq]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_pow, RingHom.comp_apply, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X]

theorem three_zeros_line (i : K →+* E) (x y : Fin 5 → K)
    (G : MvPolynomial (Fin 5) K) (hG : G.totalDegree ≤ 2)
    (a b c : E) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : eval₂ i (fun j => i (x j) + a * i (y j)) G = 0)
    (hb : eval₂ i (fun j => i (x j) + b * i (y j)) G = 0)
    (hc : eval₂ i (fun j => i (x j) + c * i (y j)) G = 0) :
    ∀ t : E, eval₂ i (fun j => i (x j) + t * i (y j)) G = 0 := by
  classical
  let P := eval₂ (Polynomial.C.comp i)
      (fun j => Polynomial.C (i (x j)) + Polynomial.X * Polynomial.C (i (y j))) G
  have hP : P.natDegree ≤ 2 := line_restriction_degree i x y G hG
  have hzero : P = 0 := by
    by_contra hn
    let S : Finset E := {a,b,c}
    have hs : S.card = 3 := by simp [S,hab,hac,hbc]
    have hsub : S ⊆ P.roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hn]
      change Polynomial.eval t P = 0
      rw [show Polynomial.eval t P = eval₂ i (fun j => i (x j) + t * i (y j)) G from
        line_restriction_eval i x y G t]
      simp only [S,mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have hcard := (Finset.card_le_card hsub).trans
       ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
    omega
  intro t
  rw [← line_restriction_eval i x y G t]
  change Polynomial.eval t P = 0
  simp [hzero]

theorem three_singular_slopes_rational_singular (i : K →+* E)
    (hchar : (3 : K) ≠ 0) (F : MvPolynomial (Fin 5) K)
    (hF : F.IsHomogeneous 3) (x y : Fin 5 → K)
    (a b c : E) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : ∀ j, eval₂ i (fun k => i (x k) + a * i (y k)) (pderiv j F) = 0)
    (hb : ∀ j, eval₂ i (fun k => i (x k) + b * i (y k)) (pderiv j F) = 0)
    (hc : ∀ j, eval₂ i (fun k => i (x k) + c * i (y k)) (pderiv j F) = 0) :
    eval x F = 0 ∧ ∀ j, eval x (pderiv j F) = 0 := by
  have hgrad (j : Fin 5) : eval x (pderiv j F) = 0 := by
    have hdeg : (pderiv j F).totalDegree ≤ 2 := (hF.pderiv (i := j)).totalDegree_le
    have hz := three_zeros_line i x y (pderiv j F) hdeg a b c hab hac hbc
      (ha j) (hb j) (hc j) 0
    have he : eval₂ i (fun k => i (x k) + 0 * i (y k)) (pderiv j F) =
        i (eval x (pderiv j F)) := by
      simp only [zero_mul,add_zero]
      exact (eval₂_comp i x _).symm
    rw [he] at hz
    exact i.injective (by simpa using hz)
  refine ⟨?_,hgrad⟩
  have h := congrArg (eval x) hF.sum_X_mul_pderiv
  simp only [map_sum,map_mul,eval_X,hgrad,mul_zero,sum_const_zero,nsmul_eq_mul,map_natCast] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hchar

theorem no_three_singular_slopes_on_rational_line (i : K →+* E)
    (hchar : (3 : K) ≠ 0) (F : MvPolynomial (Fin 5) K)
    (hF : F.IsHomogeneous 3)
    (hn : ∀ x : Fin 5 → K, x ≠ 0 → eval x F = 0 →
      ∃ j, eval x (pderiv j F) ≠ 0)
    (x y : Fin 5 → K) (hx : x ≠ 0)
    (a b c : E) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ((∀ j, eval₂ i (fun k => i (x k) + a * i (y k)) (pderiv j F) = 0) ∧
       (∀ j, eval₂ i (fun k => i (x k) + b * i (y k)) (pderiv j F) = 0) ∧
       (∀ j, eval₂ i (fun k => i (x k) + c * i (y k)) (pderiv j F) = 0)) := by
  rintro ⟨ha,hb,hc⟩
  obtain ⟨hz,hgrad⟩ := three_singular_slopes_rational_singular i hchar F hF x y a b c hab hac hbc ha hb hc
  obtain ⟨j,hj⟩ := hn x hx hz
  exact hj (hgrad j)

-- Rational descent by normalizing at a coordinate shared by three conjugates.
theorem conjugate_affine_line_descends (i : K →+* E) (σ : E ≃+* E)
    (hfixed : ∀ a : E, σ a = a → ∃ b : K, i b = a)
    (v w z : Fin 5 → E) (r s : Fin 5)
    (hvr : v r = 1) (hwr : w r = 1)
    (hv : ∀ j, σ (v j) = w j) (hw : ∀ j, σ (w j) = z j)
    (hvs : v s ≠ w s) (hzs : z s ≠ v s)
    (hline : ∃ a : E, ∀ j, z j = v j + a * (w j - v j)) :
    ∃ x y : Fin 5 → K, x ≠ 0 ∧
      ∀ j, v j = i (x j) + v s * i (y j) ∧
        w j = i (x j) + w s * i (y j) ∧
        z j = i (x j) + z s * i (y j) := by
  classical
  have hws : w s ≠ z s := by
    intro h
    apply hvs
    exact σ.injective (by rwa [hv,hw])
  obtain ⟨a,ha⟩ := hline
  have hd : w s - v s ≠ 0 := sub_ne_zero.mpr hvs.symm
  have hd' : z s - w s ≠ 0 := sub_ne_zero.mpr hws.symm
  let Y := fun j => (w j - v j) / (w s - v s)
  let X := fun j => v j - v s * Y j
  have hY (j : Fin 5) : σ (Y j) = Y j := by
    dsimp [Y]
    rw [map_div₀,map_sub,map_sub,hv,hw,hv,hw]
    field_simp [hd,hd']
    rw [ha j,ha s]
    ring
  have hX (j : Fin 5) : σ (X j) = X j := by
    dsimp [X]
    rw [map_sub,map_mul,hv,hv,hY]
    dsimp [Y]
    field_simp [hd]
    ring
  choose x hx using fun j => hfixed (X j) (hX j)
  choose y hy using fun j => hfixed (Y j) (hY j)
  refine ⟨x,y,?_,?_⟩
  · intro h
    have hxr := hx r
    rw [h] at hxr
    simp [X,Y,hvr,hwr] at hxr
  · intro j
    rw [hx,hy]
    dsimp [X,Y]
    refine ⟨?_,?_,?_⟩
    · ring
    · field_simp [hd]
      ring
    · rw [ha j,ha s]
      field_simp [hd]
      ring

theorem no_collinear_normalized_conjugate_singular_triple (i : K →+* E)
    (σ : E ≃+* E) (hfixed : ∀ a : E, σ a = a → ∃ b : K, i b = a)
    (hchar : (3 : K) ≠ 0)
    (F : MvPolynomial (Fin 5) K) (hF : F.IsHomogeneous 3)
    (hn : ∀ x : Fin 5 → K, x ≠ 0 → eval x F = 0 →
      ∃ j, eval x (pderiv j F) ≠ 0)
    (v w z : Fin 5 → E) (r s : Fin 5)
    (hvr : v r = 1) (hwr : w r = 1)
    (hv : ∀ j, σ (v j) = w j) (hw : ∀ j, σ (w j) = z j)
    (hvs : v s ≠ w s) (hzs : z s ≠ v s)
    (hgv : ∀ j, eval₂ i v (pderiv j F) = 0)
    (hgw : ∀ j, eval₂ i w (pderiv j F) = 0)
    (hgz : ∀ j, eval₂ i z (pderiv j F) = 0) :
    ¬ ∃ a : E, ∀ j, z j = v j + a * (w j - v j) := by
  intro hl
  obtain ⟨x,y,hxn,hxyz⟩ := conjugate_affine_line_descends i σ hfixed v w z r s hvr hwr hv hw hvs hzs hl
  have hws : w s ≠ z s := by
    intro h
    apply hvs
    exact σ.injective (by rwa [hv,hw])
  have ev : v = fun j => i (x j) + v s * i (y j) := funext fun j => (hxyz j).1
  have ew : w = fun j => i (x j) + w s * i (y j) := funext fun j => (hxyz j).2.1
  have ez : z = fun j => i (x j) + z s * i (y j) := funext fun j => (hxyz j).2.2
  apply no_three_singular_slopes_on_rational_line i hchar F hF hn x y hxn (v s) (w s) (z s) hvs hzs.symm hws
  exact ⟨fun j => by simpa only [← ev] using hgv j,
    fun j => by simpa only [← ew] using hgw j,
    fun j => by simpa only [← ez] using hgz j⟩

theorem normalized_conjugate_triple_independent (i : K →+* E)
    (σ : E ≃+* E) (hfixed : ∀ a : E, σ a = a → ∃ b : K, i b = a)
    (horder : ∀ a : E, σ (σ (σ a)) = a)
    (hmap : ∀ a : K, σ (i a) = i a)
    (hchar : (3 : K) ≠ 0) (F : MvPolynomial (Fin 5) K) (hF : F.IsHomogeneous 3)
    (hn : ∀ x : Fin 5 → K, x ≠ 0 → eval x F = 0 →
      ∃ j, eval x (pderiv j F) ≠ 0)
    (v : Fin 5 → E) (r : Fin 5) (hvr : v r = 1)
    (hnon : ∃ j, σ (v j) ≠ v j)
    (hgv : ∀ j, eval₂ i v (pderiv j F) = 0) :
    ∀ a b c : E, (∀ j, a * v j + b * σ (v j) + c * σ (σ (v j)) = 0) →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  classical
  let w := fun j => σ (v j)
  let z := fun j => σ (w j)
  have hwr : w r = 1 := by simp [w,hvr]
  have hzr : z r = 1 := by simp [z,hwr]
  obtain ⟨s,hs⟩ := hnon
  have hvs : v s ≠ w s := hs.symm
  have hzs : z s ≠ v s := by
    intro h
    have h' := congrArg σ h
    change σ (σ (σ (v s))) = σ (v s) at h'
    rw [horder] at h'
    exact hs h'.symm
  have he (G : MvPolynomial (Fin 5) K) (u : Fin 5 → E) :
      σ (eval₂ i u G) = eval₂ i (fun j => σ (u j)) G := by
    change σ.toRingHom (eval₂Hom i u G) = eval₂Hom i _ G
    rw [map_eval₂Hom]
    have hi : σ.toRingHom.comp i = i := by ext a; exact hmap a
    rw [hi]
    rfl
  have hgw (j : Fin 5) : eval₂ i w (pderiv j F) = 0 := by
    rw [show eval₂ i w (pderiv j F) = σ (eval₂ i v (pderiv j F)) from (he _ _).symm,
      hgv j,map_zero]
  have hgz (j : Fin 5) : eval₂ i z (pderiv j F) = 0 := by
    rw [show eval₂ i z (pderiv j F) = σ (eval₂ i w (pderiv j F)) from (he _ _).symm,
      hgw j,map_zero]
  have hnl := no_collinear_normalized_conjugate_singular_triple i σ hfixed hchar F hF hn
    v w z r s hvr hwr (fun _ => rfl) (fun _ => rfl) hvs hzs hgv hgw hgz
  intro a b c h
  change ∀ j, a * v j + b * w j + c * z j = 0 at h
  have hr := h r
  rw [hvr,hwr,hzr] at hr
  simp only [mul_one] at hr
  have hc : c = 0 := by
    by_contra hc
    apply hnl
    refine ⟨-b/c, fun j => ?_⟩
    field_simp [hc]
    linear_combination h j - hr * v j
  subst c
  have hab : a = -b := by linear_combination hr
  have hb : b = 0 := by
    have hh := h s
    rw [hab,zero_mul,add_zero] at hh
    have hprod : b * (w s - v s) = 0 := by linear_combination hh
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hvs.symm)
  exact ⟨by simp [hab,hb],hb,rfl⟩

end Green68ThreeSingularLine

namespace Green68CubicFrobeniusDescent
open Finset Polynomial
variable (p : ℕ) [Fact p.Prime] {E : Type*} [Field E] [Fintype E] [CharP E p]

theorem cubic_frobenius (i : ZMod p →+* E) (hc : Fintype.card E = p^3) :
    ∃ σ : E ≃+* E,
      (∀ a : E, σ (σ (σ a)) = a) ∧
      (∀ a : ZMod p, σ (i a) = i a) ∧
      (∀ a : E, σ a = a → ∃ b : ZMod p, i b = a) := by
  classical
  have hord (x : E) : frobenius E p (frobenius E p (frobenius E p x)) = x := by
    simp only [frobenius_def,←pow_mul]
    rw [show p*p*p=p^3 by ring,←hc,FiniteField.pow_card]
  have hinj : Function.Injective (frobenius E p) := (frobenius E p).injective
  have hsurj : Function.Surjective (frobenius E p) := fun x =>
    ⟨frobenius E p (frobenius E p x),hord x⟩
  let σ : E ≃+* E := RingEquiv.ofBijective (frobenius E p) ⟨hinj,hsurj⟩
  have hσ (a : E) : σ a = a^p := rfl
  have hσi (a : ZMod p) : σ (i a) = i a := by
    rw [hσ,←map_pow,ZMod.pow_card]
  let R := (univ : Finset E).filter fun a=>σ a=a
  let I := (univ : Finset (ZMod p)).image i
  have hI : I.card=p := by
    rw [show I.card=(univ : Finset (ZMod p)).card from card_image_of_injective _ i.injective]
    simp [ZMod.card]
  have hIR : I⊆R := by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,hσi x⟩
  have hR : R.card≤p := by
    let P : E[X] := X^p-X
    have hp1 : 1<p := (Fact.out : p.Prime).one_lt
    have hP : P≠0 := FiniteField.X_pow_card_sub_X_ne_zero E hp1
    have hdeg : P.natDegree=p := FiniteField.X_pow_card_sub_X_natDegree_eq E hp1
    rw [←hdeg]
    apply card_le_degree_of_subset_roots
    intro x hx
    have hx' : x∈R := hx
    have hh := (mem_filter.mp hx').2
    apply (mem_roots hP).mpr
    change P.eval x=0
    simp [P,←hσ,hh]
  have hRI : R=I := eq_of_subset_of_card_le hIR (hR.trans_eq hI.symm) |>.symm
  have hfixed (a:E) (ha:σ a=a) : ∃ b:ZMod p,i b=a := by
    have h : a∈R := mem_filter.mpr ⟨mem_univ _,ha⟩
    rw [hRI] at h
    obtain ⟨b,_,hb⟩:=mem_image.mp h
    exact ⟨b,hb⟩
  exact ⟨σ,hord,hσi,hfixed⟩

end Green68CubicFrobeniusDescent
namespace Green68CubicSingularOrbit
open MvPolynomial Finset
variable {K E : Type*} [Field K] [Field E]

theorem homogeneous_eval₂_scale (i : K →+* E) (G : MvPolynomial (Fin 5) K) {n : ℕ}
    (hn : G.IsHomogeneous n) (a : E) (v : Fin 5 → E) :
    eval₂ i (a • v) G = a^n * eval₂ i v G := by
  rw [eval₂_eq',eval₂_eq',Finset.mul_sum]
  apply sum_congr rfl
  intro m hm
  have hdeg : m.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact hn (mem_support_iff.mp hm)
  have hsum : (∑ j : Fin 5, m j) = n := by
    rw [← Finsupp.degree_eq_sum]
    exact hdeg
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,hsum]
  ring

theorem cubic_extension_singular_three_independent (p : ℕ) [Fact p.Prime]
    [Fintype E] [CharP E p] (i : ZMod p →+* E) (hc : Fintype.card E = p^3)
    (hp : 3 < p) (F : MvPolynomial (Fin 5) (ZMod p)) (hF : F.IsHomogeneous 3)
    (hn : ∀ x : Fin 5 → ZMod p, x ≠ 0 → eval x F = 0 →
      ∃ j, eval x (pderiv j F) ≠ 0)
    (v : Fin 5 → E) (hv : v ≠ 0) (hz : eval₂ i v F = 0)
    (hg : ∀ j, eval₂ i v (pderiv j F) = 0) :
    ∃ (r : Fin 5) (σ : E ≃+* E),
      v r ≠ 0 ∧
      (∀ a : E, σ (σ (σ a)) = a) ∧
      (∀ a : ZMod p, σ (i a) = i a) ∧
      (∀ a : E, σ a = a → ∃ b : ZMod p, i b = a) ∧
      ∀ a b c : E,
        (∀ j, a * (v j / v r) + b * σ (v j / v r) + c * σ (σ (v j / v r)) = 0) →
        a = 0 ∧ b = 0 ∧ c = 0 := by
  classical
  obtain ⟨r,hr⟩ : ∃ r, v r ≠ 0 := by
    by_contra! h
    apply hv
    funext j
    exact h j
  obtain ⟨σ,hord,hmap,hfixed⟩ := Green68CubicFrobeniusDescent.cubic_frobenius p i hc
  let u : Fin 5 → E := fun j => v j / v r
  have hu : u r = 1 := div_self hr
  have hscale : u = (v r)⁻¹ • v := by
    funext j
    simp [u,div_eq_mul_inv,mul_comm]
  have huz : eval₂ i u F = 0 := by
    rw [hscale,homogeneous_eval₂_scale i F hF,hz,mul_zero]
  have hug (j : Fin 5) : eval₂ i u (pderiv j F) = 0 := by
    rw [hscale,homogeneous_eval₂_scale i _ hF.pderiv,hg j,mul_zero]
  have hnon : ∃ j, σ (u j) ≠ u j := by
    by_contra! hh
    choose x hx using fun j => hfixed (u j) (hh j)
    have hxn : x ≠ 0 := by
      intro h
      have hr' := hx r
      rw [h,hu] at hr'
      simpa using hr'
    have hu' : u = fun j => i (x j) := funext fun j => (hx j).symm
    have hxz : eval x F = 0 := by
      apply i.injective
      rw [map_zero,eval₂_comp]
      simpa [hu',Function.comp_def] using huz
    obtain ⟨j,hj⟩ := hn x hxn hxz
    apply hj
    apply i.injective
    rw [map_zero,eval₂_comp]
    simpa [hu',Function.comp_def] using hug j
  have hchar : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (CharP.cast_eq_zero_iff (ZMod p) p 3).mp h
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)
  refine ⟨r,σ,hr,hord,hmap,hfixed,?_⟩
  exact Green68ThreeSingularLine.normalized_conjugate_triple_independent i σ hfixed hord hmap hchar
    F hF hn u r hu hnon hug

end Green68CubicSingularOrbit

namespace Green68CubicOrbitRationalPlane
variable {K E : Type*} [Field K] [Field E]

theorem quadratic_three_roots (a b c x y z : E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a+b*x+c*x^2=0) (hy : a+b*y+c*y^2=0) (hz : a+b*z+c*z^2=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h1 : (x-y)*(b+c*(x+y))=0 := by linear_combination hx-hy
  have h2 : (x-z)*(b+c*(x+z))=0 := by linear_combination hx-hz
  have h1' := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hxy)
  have h2' := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hxz)
  have hc : c*(y-z)=0 := by linear_combination h1'-h2'
  have hc' := (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr hyz)
  subst c
  simp only [zero_mul,add_zero] at h1' hx
  exact ⟨by simpa [h1'] using hx,h1',rfl⟩

theorem trace_plane (i : K →+* E) (σ : E ≃+* E)
    (horder : ∀ a : E, σ (σ (σ a)) = a)
    (hfixed : ∀ a : E, σ a = a → ∃ b : K, i b = a)
    (hmap : ∀ b : K, σ (i b) = i b)
    (θ : E) (hθ : θ ≠ σ θ)
    (v : Fin 5 → E)
    (hind : ∀ a b c : E, (∀ j, a*v j+b*σ (v j)+c*σ (σ (v j))=0) →
      a=0 ∧ b=0 ∧ c=0) :
    ∃ X Y Z : Fin 5 → K,
      (∀ j, i (X j)=v j+σ (v j)+σ (σ (v j))) ∧
      (∀ j, i (Y j)=θ*v j+σ θ*σ (v j)+σ (σ θ)*σ (σ (v j))) ∧
      (∀ j, i (Z j)=θ^2*v j+(σ θ)^2*σ (v j)+(σ (σ θ))^2*σ (σ (v j))) ∧
      (∀ a b c : E, (∀ j,a*i (X j)+b*i (Y j)+c*i (Z j)=0) → a=0 ∧ b=0 ∧ c=0) ∧
      ∀ a b c : K, (a,b,c) ≠ (0,0,0) →
       i a+i b*θ+i c*θ^2 ≠ 0 := by
  classical
  have hθ' : σ θ ≠ σ (σ θ) := fun h => hθ (σ.injective h)
  have hθ'' : θ ≠ σ (σ θ) := by
    intro h
    have hh := congrArg σ h
    rw [horder] at hh
    exact hθ hh.symm
  let X' := fun j => v j+σ (v j)+σ (σ (v j))
  let Y' := fun j => θ*v j+σ θ*σ (v j)+σ (σ θ)*σ (σ (v j))
  let Z' := fun j => θ^2*v j+(σ θ)^2*σ (v j)+(σ (σ θ))^2*σ (σ (v j))
  have hX (j : Fin 5) : σ (X' j)=X' j := by dsimp [X']; rw [map_add,map_add,horder]; ring
  have hY (j : Fin 5) : σ (Y' j)=Y' j := by
    dsimp [Y']; simp only [map_add,map_mul,horder]; ring
  have hZ (j : Fin 5) : σ (Z' j)=Z' j := by
    dsimp [Z']; simp only [map_add,map_mul,map_pow,horder]; ring
  choose X hX using fun j => hfixed (X' j) (hX j)
  choose Y hY using fun j => hfixed (Y' j) (hY j)
  choose Z hZ using fun j => hfixed (Z' j) (hZ j)
  refine ⟨X,Y,Z,hX,hY,hZ,?_,?_⟩
  · intro a b c h
    obtain ⟨hx,hy,hz⟩ := hind (a+b*θ+c*θ^2) (a+b*σ θ+c*(σ θ)^2)
        (a+b*σ (σ θ)+c*(σ (σ θ))^2) (fun j => by
          have hh := h j
          rw [hX,hY,hZ] at hh
          dsimp [X',Y',Z'] at hh
          linear_combination hh)
    exact quadratic_three_roots a b c θ (σ θ) (σ (σ θ)) hθ hθ'' hθ' hx hy hz
  · intro a b c hne hzero
    have h1 := congrArg σ hzero
    simp only [map_add,map_mul,map_pow,hmap,map_zero] at h1
    have h2 := congrArg σ h1
    simp only [map_add,map_mul,map_pow,hmap,map_zero] at h2
    obtain ⟨ha,hb,hc⟩ := quadratic_three_roots (i a) (i b) (i c) θ (σ θ) (σ (σ θ))
      hθ hθ'' hθ' hzero h1 h2
    have ha' : a=0 := i.injective (by simpa using ha)
    have hb' : b=0 := i.injective (by simpa using hb)
    have hc' : c=0 := i.injective (by simpa using hc)
    exact hne (by simp [ha',hb',hc'])

theorem trace_coordinate_surjective [Fintype E] [Fintype K]
    (i : K →+* E) (σ : E ≃+* E)
    (horder : ∀ a : E, σ (σ (σ a)) = a)
    (hmap : ∀ a : K, σ (i a) = i a)
    (θ : E) (hθ : θ ≠ σ θ)
    (hc : Fintype.card E = Fintype.card K ^ 3) :
    ∀ u : E, ∃ a b c : K, i a+i b*θ+i c*θ^2=u := by
  classical
  have hθ' : σ θ ≠ σ (σ θ) := fun h => hθ (σ.injective h)
  have hθ'' : θ ≠ σ (σ θ) := by
    intro h
    have hh := congrArg σ h
    rw [horder] at hh
    exact hθ hh.symm
  let f : K × K × K → E := fun z => i z.1+i z.2.1*θ+i z.2.2*θ^2
  have hi : Function.Injective f := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
    dsimp [f] at h
    have hz : i (a-a')+i (b-b')*θ+i (c-c')*θ^2=0 := by
      simp only [map_sub]
      linear_combination h
    have h1 := congrArg σ hz
    simp only [map_add,map_mul,map_pow,hmap,map_zero] at h1
    have h2 := congrArg σ h1
    simp only [map_add,map_mul,map_pow,hmap,map_zero] at h2
    obtain ⟨ha,hb,hc⟩ := quadratic_three_roots _ _ _ θ (σ θ) (σ (σ θ)) hθ hθ'' hθ' hz h1 h2
    have ha' : a=a' := sub_eq_zero.mp (i.injective (by simpa using ha))
    have hb' : b=b' := sub_eq_zero.mp (i.injective (by simpa using hb))
    have hc' : c=c' := sub_eq_zero.mp (i.injective (by simpa using hc))
    simp [ha',hb',hc']
  have hcard : Fintype.card (K × K × K) = Fintype.card E := by simp [hc,pow_succ,mul_assoc]
  have hs := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hcard⟩).2
  intro u
  obtain ⟨⟨a,b,c⟩,h⟩ := hs u
  exact ⟨a,b,c,h⟩

end Green68CubicOrbitRationalPlane

namespace Green68CubicOrbitAnnihilator
open Finset
variable {K E : Type*} [Field K] [Field E]

theorem two_complement_vectors [Fintype K] (i : K →+* E) (X Y Z : Fin 5 → K)
    (hind : ∀ a b c : E, (∀ j,a*i (X j)+b*i (Y j)+c*i (Z j)=0) → a=0 ∧ b=0 ∧ c=0) :
    ∃ U W : Fin 5 → K, ∀ q : Fin 5 → E,
      (∑ j, i (X j)*q j)=0 →
      (∑ j, i (Y j)*q j)=0 →
      (∑ j, i (Z j)*q j)=0 →
      (∑ j, i (U j)*q j)=0 →
      (∑ j, i (W j)*q j)=0 →
      q=0 := by
  classical
  let f : Fin 3 → (Fin 5 → K) := ![X,Y,Z]
  have hlin : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    obtain ⟨h0,h1,h2⟩ := hind (i (g 0)) (i (g 1)) (i (g 2)) (fun k => by
      have hh := congrFun hg k
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        Pi.zero_apply] at hh
      change g 0*X k+(g 1*Y k+(g 2*Z k+0))=0 at hh
      have hh' := congrArg i hh
      simp only [map_add,map_mul,map_zero,add_zero] at hh'
      simpa [add_assoc] using hh')
    fin_cases j
    · exact i.injective (by simpa using h0)
    · exact i.injective (by simpa using h1)
    · exact i.injective (by simpa using h2)
  let J := Module.Basis.sumExtendIndex hlin
  letI : Fintype J := Fintype.ofFinite J
  let b := Module.Basis.sumExtend hlin
  have hcard : Fintype.card J = 2 := by
    have hc := Module.finrank_eq_card_basis b
    change Module.finrank K (Fin 5→K)=Fintype.card (Fin 3⊕J) at hc
    rw [Module.finrank_fintype_fun_eq_card] at hc
    simp only [Fintype.card_fin,Fintype.card_sum] at hc
    omega
  let e : J ≃ Fin 2 := Fintype.equivOfCardEq (by simpa using hcard)
  have hb (a : Fin 3) : b (Sum.inl a)=f a := by
    simp only [b,Module.Basis.sumExtend,Module.Basis.reindex_apply,Module.Basis.coe_extend]
    rfl
  refine ⟨b (Sum.inr (e.symm 0)),b (Sum.inr (e.symm 1)),?_⟩
  intro q hX hY hZ hU hW
  have hall (a : Fin 3 ⊕ J) : ∑ j, i (b a j)*q j = 0 := by
    rcases a with a | a
    · rw [hb]
      fin_cases a
      · exact hX
      · exact hY
      · exact hZ
    · have he : a=e.symm (e a) := (e.symm_apply_apply a).symm
      rw [he]
      generalize h : e a = k
      fin_cases k
      · exact hU
      · exact hW
  funext k
  let v : Fin 5 → K := Pi.single k 1
  have hr := b.sum_repr v
  have hr' (j : Fin 5) : ∑ a : Fin 3 ⊕ J, (b.repr v) a * b a j = v j := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hr j
  calc
    q k = ∑ j : Fin 5, i (v j)*q j := by
      rw [sum_eq_single k]
      · simp [v]
      · intro j hj hjk
        simp [v,Pi.single_apply,hjk]
      · simp
    _ = ∑ j : Fin 5, i (∑ a : Fin 3 ⊕ J, (b.repr v) a * b a j)*q j := by
      apply sum_congr rfl
      intro j hj
      rw [hr']
    _ = ∑ a : Fin 3 ⊕ J, i ((b.repr v) a) * (∑ j : Fin 5, i (b a j)*q j) := by
      simp only [map_sum,map_mul,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro j hj
      ring
    _ = 0 := by simp [hall]

end Green68CubicOrbitAnnihilator

namespace Green68CubicOrbitTraceKernel
open Finset
variable {E K : Type*} [Field E] [Field K]

theorem trace_fixed (σ : E ≃+* E) (horder : ∀ a, σ (σ (σ a)) = a)
    (a : E) : σ (a + σ a + σ (σ a)) = a + σ a + σ (σ a) := by
  simp only [map_add,horder]
  ring

-- Two trace constraints always have a common nonzero kernel vector in a
-- cubic finite field extension; no choice of finite-field basis is required.
theorem two_trace_kernel [Fintype E] [Fintype K]
    (i : K →+* E) (σ : E ≃+* E) (horder : ∀ a, σ (σ (σ a)) = a)
    (hfixed : ∀ a : E, σ a = a → ∃ b : K, i b = a)
    (hc : Fintype.card K ^ 2 < Fintype.card E) (α β : E) :
    ∃ w : E, w ≠ 0 ∧
      α*w + σ (α*w) + σ (σ (α*w)) = 0 ∧
      β*w + σ (β*w) + σ (σ (β*w)) = 0 := by
  classical
  let tr : E → E := fun a => a + σ a + σ (σ a)
  choose r hr using fun a : E => hfixed (tr a) (trace_fixed σ horder a)
  let f : E → K × K := fun w => (r (α*w),r (β*w))
  have hni : ¬ Function.Injective f := by
    intro hi
    have h := Fintype.card_le_of_injective f hi
    rw [Fintype.card_prod,←pow_two] at h
    omega
  obtain ⟨u,v,he,hne⟩ := Function.not_injective_iff.mp hni
  refine ⟨u-v,sub_ne_zero.mpr hne,?_,?_⟩
  · have h := congrArg Prod.fst he
    change r (α*u) = r (α*v) at h
    have h' := congrArg i h
    rw [hr,hr] at h'
    dsimp [tr] at h'
    simp only [mul_sub,map_sub]
    linear_combination h'
  · have h := congrArg Prod.snd he
    change r (β*u) = r (β*v) at h
    have h' := congrArg i h
    rw [hr,hr] at h'
    dsimp [tr] at h'
    simp only [mul_sub,map_sub]
    linear_combination h'

-- Inverse of a conjugate converts the pairwise-product quadratic form
-- to a trace-linear constraint, since the norm factor is nonzero.
theorem conjugate_pairwise_quad_trace (σ : E ≃+* E)
    (horder : ∀ a, σ (σ (σ a)) = a) (α u : E) (hu : u ≠ 0) :
    α*u*σ u + σ α*σ u*σ (σ u) + σ (σ α)*σ (σ u)*u =
    (u*σ u*σ (σ u)) *
      (α/(σ (σ u)) + σ (α/(σ (σ u))) + σ (σ (α/(σ (σ u))))) := by
  simp only [map_div₀,horder]
  field_simp [hu, (map_ne_zero σ).mpr hu,(map_ne_zero σ).mpr ((map_ne_zero σ).mpr hu)] <;> ring

theorem two_pairwise_quads_have_nonzero_zero [Fintype E] [Fintype K]
    (i : K →+* E) (σ : E ≃+* E) (horder : ∀ a, σ (σ (σ a)) = a)
    (hfixed : ∀ a : E, σ a = a → ∃ b : K, i b = a)
    (hc : Fintype.card K ^ 2 < Fintype.card E) (α β : E) :
    ∃ u : E, u ≠ 0 ∧
      α*u*σ u + σ α*σ u*σ (σ u) + σ (σ α)*σ (σ u)*u = 0 ∧
      β*u*σ u + σ β*σ u*σ (σ u) + σ (σ β)*σ (σ u)*u = 0 := by
  obtain ⟨w,hw,ha,hb⟩ := two_trace_kernel i σ horder hfixed hc α β
  let u := σ w⁻¹
  have hu : u ≠ 0 := (map_ne_zero σ).mpr (inv_ne_zero hw)
  have hwu : (σ (σ u))⁻¹ = w := by
    dsimp [u]
    rw [horder,inv_inv]
  refine ⟨u,hu,?_,?_⟩
  · rw [conjugate_pairwise_quad_trace σ horder α u hu]
    simp only [div_eq_mul_inv,hwu,ha,mul_zero]
  · rw [conjugate_pairwise_quad_trace σ horder β u hu]
    simp only [div_eq_mul_inv,hwu,hb,mul_zero]

end Green68CubicOrbitTraceKernel
namespace Green68CubicOrbitAnnihilatorKernel
open Finset
variable {K E : Type*} [Field K] [Field E] [Fintype K] [Fintype E]

theorem trace_quad_sum (i : K →+* E) (σ : E ≃+* E)
    (hmap : ∀ a : K, σ (i a)=i a)
    (U : Fin 5 → K) (α : Fin 5 → E) (u : E) :
    let A := ∑ j, i (U j)*α j
    (∑ j, i (U j)*(α j*u*σ u+σ (α j)*σ u*σ (σ u)+
      σ (σ (α j))*σ (σ u)*u)) =
    A*u*σ u+σ A*σ u*σ (σ u)+σ (σ A)*σ (σ u)*u := by
  dsimp only
  simp only [map_sum,map_mul,hmap,sum_mul,Finset.sum_add_distrib,mul_add]
  simp only [mul_assoc]

theorem trace_quad_vector_kernel (i : K →+* E) (σ : E ≃+* E)
    (horder : ∀ a, σ (σ (σ a))=a)
    (hmap : ∀ a : K, σ (i a)=i a)
    (hfixed : ∀ a : E, σ a=a → ∃ b : K, i b=a)
    (hc : Fintype.card K ^ 2 < Fintype.card E)
    (X Y Z : Fin 5 → K)
    (hind : ∀ a b c : E, (∀ j,a*i (X j)+b*i (Y j)+c*i (Z j)=0) →
      a=0 ∧ b=0 ∧ c=0)
    (α : Fin 5 → E)
    (hplane : ∀ u : E,
      let q := fun j => α j*u*σ u+σ (α j)*σ u*σ (σ u)+σ (σ (α j))*σ (σ u)*u
      (∑ j, i (X j)*q j)=0 ∧ (∑ j, i (Y j)*q j)=0 ∧ (∑ j, i (Z j)*q j)=0) :
    ∃ u : E, u≠0 ∧ ∀ j : Fin 5,
      α j*u*σ u+σ (α j)*σ u*σ (σ u)+σ (σ (α j))*σ (σ u)*u=0 := by
  classical
  obtain ⟨U,W,hcomp⟩ := Green68CubicOrbitAnnihilator.two_complement_vectors i X Y Z hind
  let A := ∑ j, i (U j)*α j
  let B := ∑ j, i (W j)*α j
  obtain ⟨u,hu,hA,hB⟩ := Green68CubicOrbitTraceKernel.two_pairwise_quads_have_nonzero_zero
    i σ horder hfixed hc A B
  let q : Fin 5 → E := fun j=>α j*u*σ u+σ (α j)*σ u*σ (σ u)+σ (σ (α j))*σ (σ u)*u
  obtain ⟨hX,hY,hZ⟩ := hplane u
  have hU : ∑ j, i (U j)*q j = 0 := (trace_quad_sum i σ hmap U α u).trans hA
  have hW : ∑ j, i (W j)*q j = 0 := (trace_quad_sum i σ hmap W α u).trans hB
  have hq := hcomp q hX hY hZ hU hW
  exact ⟨u,hu,fun j=>congrFun hq j⟩

end Green68CubicOrbitAnnihilatorKernel

namespace Green68CubicOrbitRestriction
open MvPolynomial Finset
variable {K E : Type*} [Field K] [Field E]

theorem eval_single_coeff {n : ℕ} (G : MvPolynomial (Fin 3) E)
    (hG : G.IsHomogeneous n) (k : Fin 3) :
    eval (Pi.single k 1) G = G.coeff (Finsupp.single k n) := by
  classical
  change eval₂ (RingHom.id E) (Pi.single k 1) G = _
  rw [eval₂_eq']
  have hpure : ∏ j : Fin 3, (Pi.single k (1:E) : Fin 3 → E) j ^ (Finsupp.single k n) j = 1 := by
    apply prod_eq_one
    intro j hj
    by_cases h : j=k
    · subst j
      simp
    · simp [Finsupp.single_apply,h,Pi.single_apply]
  have hz (m : Fin 3 →₀ ℕ) (hm : m ∈ G.support)
      (hne : m ≠ Finsupp.single k n) :
      G.coeff m * ∏ j : Fin 3, (Pi.single k (1:E) : Fin 3 → E) j ^ m j = 0 := by
    have hd : (∑ j : Fin 3, m j) = n := by
      rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
      exact hG (mem_support_iff.mp hm)
    have he : ∃ j : Fin 3, j ≠ k ∧ m j ≠ 0 := by
      by_contra! h
      apply hne
      ext j
      by_cases hj : j=k
      · subst j
        rw [Finsupp.single_eq_same]
        rw [sum_eq_single k] at hd
        · exact hd
        · intro i hi hik
          exact h i hik
        · simp
      · rw [Finsupp.single_eq_of_ne hj]
        exact h j hj
    obtain ⟨j,hjk,hj⟩ := he
    rw [prod_eq_zero (mem_univ j)]
    · simp
    · simp [Pi.single_apply,hjk,hj]
  by_cases hm : Finsupp.single k n ∈ G.support
  · rw [sum_eq_single (Finsupp.single k n)]
    · simp [hpure]
    · intro m hm hne
      simpa using hz m hm hne
    · simp [hm]
  · have hc : G.coeff (Finsupp.single k n) = 0 := by simpa [mem_support_iff] using hm
    rw [hc]
    apply sum_eq_zero
    intro m hs
    have hne : m ≠ Finsupp.single k n := fun h => hm (h ▸ hs)
    simpa using hz m hs hne

set_option maxHeartbeats 3000000 in
theorem cubic_axis_product (G : MvPolynomial (Fin 3) E)
    (hG : G.IsHomogeneous 3) (h3 : (3:E) ≠ 0)
    (hg : ∀ k j : Fin 3, eval (Pi.single k 1) (pderiv j G) = 0) :
    G = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 1)
      (G.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 1)) := by
  classical
  ext m
  rw [coeff_monomial]
  split
  next h => rw [h]
  next h =>
    by_contra hn
    have hm : m∈G.support := mem_support_iff.mpr hn
    have hd : (∑ j : Fin 3,m j)=3 := by
      rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
      exact hG (mem_support_iff.mp hm)
    have hd' : m 0+m 1+m 2=3 := by simpa [Fin.sum_univ_succ,add_assoc] using hd
    have he : ∃ k j : Fin 3, m=Finsupp.single k 2+Finsupp.single j 1 := by
      have h' : ¬ (m 0=1 ∧ m 1=1 ∧ m 2=1) := by
        intro hh
        apply h
        ext k
        fin_cases k <;> simp [hh.1,hh.2.1,hh.2.2]
      have hcases :
          (m 0=3 ∧ m 1=0 ∧ m 2=0) ∨
          (m 0=2 ∧ m 1=1 ∧ m 2=0) ∨
          (m 0=2 ∧ m 1=0 ∧ m 2=1) ∨
          (m 0=1 ∧ m 1=2 ∧ m 2=0) ∨
          (m 0=0 ∧ m 1=3 ∧ m 2=0) ∨
          (m 0=0 ∧ m 1=2 ∧ m 2=1) ∨
          (m 0=1 ∧ m 1=0 ∧ m 2=2) ∨
          (m 0=0 ∧ m 1=1 ∧ m 2=2) ∨
          (m 0=0 ∧ m 1=0 ∧ m 2=3) := by omega
      rcases hcases with hh | hh | hh | hh | hh | hh | hh | hh | hh
      · exact ⟨0,0,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨0,1,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨0,2,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨1,0,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨1,1,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨1,2,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨2,0,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨2,1,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
      · exact ⟨2,2,by ext k; fin_cases k <;> simp [Finsupp.single_apply,hh.1,hh.2.1,hh.2.2]⟩
    obtain ⟨k,j,rfl⟩ := he
    have hh := hg k j
    rw [eval_single_coeff _ hG.pderiv,coeff_pderiv] at hh
    simp only [show (3:ℕ)-1=2 by decide] at hh
    by_cases hkj : k=j
    · subst j
      have hm3 : ((Finsupp.single k (2:ℕ) k : ℕ) : E)+1=3 := by
        rw [Finsupp.single_eq_same]
        norm_num
      rw [hm3] at hh
      exact hn ((mul_eq_zero.mp hh).resolve_right h3)
    · have hkj' : j≠k := Ne.symm hkj
      have hh' : G.coeff (Finsupp.single k 2+Finsupp.single j 1)=0 := by
        simpa [Finsupp.single_apply,hkj'] using hh
      exact hn hh'


theorem cubic_axis_eval_product (G : MvPolynomial (Fin 3) E)
    (hG : G.IsHomogeneous 3) (h3 : (3:E) ≠ 0)
    (hg : ∀ k j : Fin 3, eval (Pi.single k 1) (pderiv j G) = 0) :
    ∃ A : E, G = C A * X 0 * X 1 * X 2 ∧
       ∀ x : Fin 3 → E, eval x G = A*x 0*x 1*x 2 := by
  let d : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1
  refine ⟨G.coeff d,?_,?_⟩
  · calc
      G = monomial d (G.coeff d) := cubic_axis_product G hG h3 hg
      _ = C (G.coeff d) * X 0 * X 1 * X 2 := by
        rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [d,Fin.prod_univ_succ]
        ring
  · intro x
    calc
      eval x G = eval x (monomial d (G.coeff d)) :=
        congrArg (eval x) (cubic_axis_product G hG h3 hg)
      _ = G.coeff d*x 0*x 1*x 2 := by
        rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [d,Fin.prod_univ_succ]
        ring

end Green68CubicOrbitRestriction
/- Rectangular restriction of a homogeneous cubic to a conjugate plane.
Credit @eetswa7 with OpenAI Dot agents. Local future reduction support. -/
namespace Green68RectangularConjugatePlane
open MvPolynomial Finset
variable {K E:Type*} [Field K] [Field E]

theorem rectForm_hom (V:Fin 3→Fin 5→E) (j:Fin 5) :
    (∑ a:Fin 3,C (V a j)*X a : MvPolynomial (Fin 3) E).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro a ha
  exact isHomogeneous_C_mul_X _ _

theorem rectSub_hom (i:K→+*E) (V:Fin 3→Fin 5→E) (F:MvPolynomial (Fin 5) K)
    {n:ℕ} (hF:F.IsHomogeneous n) :
    (bind₁ (fun j=>∑ a:Fin 3,C (V a j)*X a) (map i F)).IsHomogeneous n := by
  change (aeval (fun j=>∑ a:Fin 3,C (V a j)*X a) (map i F)).IsHomogeneous n
  simpa using (hF.map i).aeval _ (rectForm_hom V)

theorem rectForm_eval (V:Fin 3→Fin 5→E) (x:Fin 3→E) (j:Fin 5):
    eval x (∑ a:Fin 3,C (V a j)*X a)=∑ a:Fin 3,V a j*x a := by simp

theorem rectSub_eval_base (V:Fin 3→Fin 5→E)
    (P:MvPolynomial (Fin 5) E) (x:Fin 3→E):
    eval x (bind₁ (fun j=>∑ a:Fin 3,C (V a j)*X a) P)=
      eval (fun j=>∑ a:Fin 3,V a j*x a) P := by
  change eval₂Hom (RingHom.id E) x _=_
  rw [eval₂Hom_bind₁]
  change eval (fun j=>eval x (∑ a:Fin 3,C (V a j)*X a)) P=_
  simp only [rectForm_eval]

theorem rectSub_eval (i:K→+*E) (V:Fin 3→Fin 5→E)
    (F:MvPolynomial (Fin 5) K) (x:Fin 3→E):
    eval x (bind₁ (fun j=>∑ a:Fin 3,C (V a j)*X a) (map i F))=
      eval₂ i (fun j=>∑ a:Fin 3,V a j*x a) F := by
  rw [rectSub_eval_base,eval₂_eq_eval_map]

theorem rectSub_deriv_base (V:Fin 3→Fin 5→E)
    (P:MvPolynomial (Fin 5) E) (x:Fin 3→E) (j:Fin 3):
    eval x (pderiv j (bind₁ (fun k=>∑ a:Fin 3,C (V a k)*X a) P)) =
      ∑ k:Fin 5,V j k*eval (fun k=>∑ a:Fin 3,V a k*x a) (pderiv k P) := by
  classical
  let g (k:Fin 5):MvPolynomial (Fin 3) E:=∑ a:Fin 3,C (V a k)*X a
  let y : Fin 5→E:=fun k=>∑ a:Fin 3,V a k*x a
  have he (k:Fin 5):eval x (g k)=y k := rectForm_eval V x k
  have hb (Q:MvPolynomial (Fin 5) E):eval x (bind₁ g Q)=eval y Q := rectSub_eval_base V Q x
  change eval x (pderiv j (bind₁ g P))=∑ k:Fin 5,V j k*eval y (pderiv k P)
  induction P using MvPolynomial.induction_on with
  | C c=>simp
  | add f g' hf hg'=>simp [map_add,mul_add,sum_add_distrib] at hf hg' ⊢;rw [hf,hg']
  | mul_X f k hf=>
    have h:bind₁ g (f*X k)=bind₁ g f*g k:=by simp
    rw [h,pderiv_mul,map_add,map_mul,map_mul,hf,he,hb]
    have hd:pderiv j (g k)=C (V j k):=by
      simp only [g,map_sum,pderiv_C_mul,pderiv_X]
      rw [sum_eq_single j]
      · simp
      · intro a ha haj;simp [haj]
      · simp
    rw [hd,eval_C]
    simp only [pderiv_mul,map_add,map_mul,eval_X,mul_add,sum_add_distrib]
    rw [sum_mul]
    have hs:∑ l:Fin 5,V j l*(eval y f*eval y (pderiv l (X k)))=
        V j k*eval y f:=by
      rw [sum_eq_single k]
      · simp
      · intro a ha hak;simp [pderiv_X_of_ne (Ne.symm hak)]
      · simp
    rw [hs]
    congr 1
    · apply sum_congr rfl;intro a ha;ring
    · ring

theorem rectSub_deriv (i:K→+*E) (V:Fin 3→Fin 5→E)
    (F:MvPolynomial (Fin 5) K) (x:Fin 3→E) (j:Fin 3):
    eval x (pderiv j (bind₁ (fun k=>∑ a:Fin 3,C (V a k)*X a) (map i F))) =
      ∑ k:Fin 5,V j k*eval₂ i (fun k=>∑ a:Fin 3,V a k*x a) (pderiv k F) := by
  rw [rectSub_deriv_base]
  simp only [pderiv_map,←eval₂_eq_eval_map]

theorem rectSub_axis_singular (i:K→+*E) (V:Fin 3→Fin 5→E)
    (F:MvPolynomial (Fin 5) K) (a:Fin 3)
    (hV : eval₂ i (V a) F=0 ∧ ∀ k,eval₂ i (V a) (pderiv k F)=0) :
    eval (Pi.single a 1) (bind₁ (fun k=>∑ b:Fin 3,C (V b k)*X b) (map i F))=0 ∧
      ∀ j,eval (Pi.single a 1) (pderiv j (bind₁ (fun k=>∑ b:Fin 3,C (V b k)*X b) (map i F)))=0 := by
  classical
  have he:(fun k:Fin 5=>∑ b:Fin 3,V b k*(Pi.single a 1 : Fin 3→E) b)=V a := by
    funext k
    rw [sum_eq_single a]
    · simp
    · intro b hb hba;simp [Pi.single_eq_of_ne hba]
    · simp
  constructor
  · rw [rectSub_eval,he];exact hV.1
  · intro j
    rw [rectSub_deriv,he];simp [hV.2]
end Green68RectangularConjugatePlane
namespace Green68ConjugateQuadratic
open MvPolynomial Finset
open scoped BigOperators
variable {K E : Type*} [Field K] [Field E]

theorem vectors_nodup : ([![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![0,1,1], ![1,0,1]] : List (Fin 3 → Fin 3)).Nodup := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem vectors_cover (v : Fin 3 → Fin 3)
    (hv : (v 0).val+(v 1).val+(v 2).val=2) :
    v ∈ ([![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![0,1,1], ![1,0,1]] : List (Fin 3 → Fin 3)) := by
  revert v
  decide

theorem encode_apply (v : Fin 3 → Fin 3) (j : Fin 3) :
    (fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) v j = (v j).val := rfl

theorem encode_inj : Function.Injective (fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) := by
  intro v w h
  funext j
  apply Fin.ext
  exact congrArg (fun f : Fin 3 →₀ ℕ => f j) h

theorem term_eq (F : MvPolynomial (Fin 3) K) (v : Fin 3 → Fin 3) :
    (fun v : Fin 3 → Fin 3 => C (F.coeff (Finsupp.equivFunOnFinite.symm (fun j => (v j).val))) * X 0^(v 0).val * X 1^(v 1).val * X 2^(v 2).val) v = monomial ((fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) v) (F.coeff ((fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) v)) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_succ,encode_apply]
  ring

theorem support_covered (F : MvPolynomial (Fin 3) K)
    (hF : F.IsHomogeneous 2) :
    F.support ⊆ ([![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![0,1,1], ![1,0,1]] : List (Fin 3 → Fin 3)).toFinset.map ⟨(fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)),encode_inj⟩ := by
  classical
  intro m hm
  have hd := hF.degree_eq_sum_deg_support hm
  change 2 = m.sum (fun _ e => e) at hd
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)] at hd
  simp [Fin.sum_univ_succ] at hd
  have hmle : ∀ j : Fin 3, m j < 3 := by
    intro j
    fin_cases j
    · change m 0 < 3
      omega
    · change m 1 < 3
      omega
    · change m 2 < 3
      omega
  let v : Fin 3 → Fin 3 := fun j => ⟨m j,hmle j⟩
  have hv : v ∈ ([![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![0,1,1], ![1,0,1]] : List (Fin 3 → Fin 3)) := vectors_cover v (by
    change m 0+m 1+m 2=2
    omega)
  refine Finset.mem_map.mpr ⟨v,List.mem_toFinset.mpr hv,?_⟩
  ext j
  rfl

theorem expansion (F : MvPolynomial (Fin 3) K) (hF : F.IsHomogeneous 2) :
    F = (([![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![0,1,1], ![1,0,1]] : List (Fin 3 → Fin 3)).map ((fun v : Fin 3 → Fin 3 => C (F.coeff (Finsupp.equivFunOnFinite.symm (fun j => (v j).val))) * X 0^(v 0).val * X 1^(v 1).val * X 2^(v 2).val))).sum := by
  classical
  rw [← List.sum_toFinset _ vectors_nodup]
  calc
    F = ∑ m ∈ F.support, monomial m (F.coeff m) := (F.support_sum_monomial_coeff).symm
    _ = ∑ m ∈ ([![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![0,1,1], ![1,0,1]] : List (Fin 3 → Fin 3)).toFinset.map ⟨(fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)),encode_inj⟩,
        monomial m (F.coeff m) := by
      apply Finset.sum_subset (support_covered F hF)
      intro m hm hnot
      simp [MvPolynomial.notMem_support_iff.mp hnot]
    _ = ∑ v ∈ ([![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![0,1,1], ![1,0,1]] : List (Fin 3 → Fin 3)).toFinset, monomial ((fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) v) (F.coeff ((fun v : Fin 3 → Fin 3 => Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) v)) := by
      rw [Finset.sum_map]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v hv
      exact (term_eq F v).symm


set_option maxHeartbeats 2000000 in
theorem expansion_six (G : MvPolynomial (Fin 3) K) (hG : G.IsHomogeneous 2) :
    G = C ((G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![2,0,0] : Fin 3 → Fin 3) j).val)))) * X 0^2 + C ((G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,2,0] : Fin 3 → Fin 3) j).val)))) * X 1^2 +
        C ((G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,0,2] : Fin 3 → Fin 3) j).val)))) * X 2^2 + C ((G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![1,1,0] : Fin 3 → Fin 3) j).val)))) * X 0 * X 1 +
        C ((G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,1,1] : Fin 3 → Fin 3) j).val)))) * X 1 * X 2 + C ((G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![1,0,1] : Fin 3 → Fin 3) j).val)))) * X 0 * X 2 := by
  conv_lhs => rw [expansion G hG]
  simp
  ring

theorem eval_six (G : MvPolynomial (Fin 3) K) (hG : G.IsHomogeneous 2) (x : Fin 3 → K) :
    eval x G = (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![2,0,0] : Fin 3 → Fin 3) j).val))) * (x 0)^2 + (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,2,0] : Fin 3 → Fin 3) j).val))) * (x 1)^2 +
        (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,0,2] : Fin 3 → Fin 3) j).val))) * (x 2)^2 + (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![1,1,0] : Fin 3 → Fin 3) j).val))) * x 0 * x 1 +
        (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,1,1] : Fin 3 → Fin 3) j).val))) * x 1 * x 2 + (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![1,0,1] : Fin 3 → Fin 3) j).val))) * x 0 * x 2 := by
  conv_lhs => rw [expansion_six G hG]
  simp

theorem axis_zero_cross_form (G : MvPolynomial (Fin 3) K) (hG : G.IsHomogeneous 2)
    (h0 : eval ![1,0,0] G = 0) (h1 : eval ![0,1,0] G = 0)
    (h2 : eval ![0,0,1] G = 0) :
    G = C (eval ![1,1,0] G) * X 0 * X 1 +
        C (eval ![0,1,1] G) * X 1 * X 2 +
        C (eval ![1,0,1] G) * X 2 * X 0 := by
  have hc0 : (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![2,0,0] : Fin 3 → Fin 3) j).val))) = 0 := by simpa [eval_six G hG] using h0
  have hc1 : (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,2,0] : Fin 3 → Fin 3) j).val))) = 0 := by simpa [eval_six G hG] using h1
  have hc2 : (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,0,2] : Fin 3 → Fin 3) j).val))) = 0 := by simpa [eval_six G hG] using h2
  have h01 : eval ![1,1,0] G = (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![1,1,0] : Fin 3 → Fin 3) j).val))) := by simp [eval_six G hG, hc0,hc1,hc2]
  have h12 : eval ![0,1,1] G = (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![0,1,1] : Fin 3 → Fin 3) j).val))) := by simp [eval_six G hG, hc0,hc1,hc2]
  have h20 : eval ![1,0,1] G = (G.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => ((![1,0,1] : Fin 3 → Fin 3) j).val))) := by simp [eval_six G hG, hc0,hc1,hc2]
  rw [h01,h12,h20]
  conv_lhs => rw [expansion_six G hG,hc0,hc1,hc2]
  simp
  ring

theorem axis_zero_cross_eval (G : MvPolynomial (Fin 3) K) (hG : G.IsHomogeneous 2)
    (h0 : eval ![1,0,0] G = 0) (h1 : eval ![0,1,0] G = 0)
    (h2 : eval ![0,0,1] G = 0) (x : Fin 3 → K) :
    eval x G = (eval ![1,1,0] G) * x 0 * x 1 +
        (eval ![0,1,1] G) * x 1 * x 2 +
        (eval ![1,0,1] G) * x 2 * x 0 := by
  conv_lhs => rw [axis_zero_cross_form G hG h0 h1 h2]
  simp

/- The evaluations at pairwise sums cycle under an automorphism fixing all
coefficients of the original polynomial. -/
theorem pair_values_cycle {ι : Type*} (i : K →+* E) (σ : E ≃+* E)
    (hfix : ∀ a : K, σ (i a) = i a) (Q : MvPolynomial ι K)
    (v₀ v₁ v₂ : ι → E)
    (h01 : ∀ j, σ (v₀ j) = v₁ j)
    (h12 : ∀ j, σ (v₁ j) = v₂ j)
    (h20 : ∀ j, σ (v₂ j) = v₀ j) :
    σ (eval₂ i (v₀ + v₁) Q) = eval₂ i (v₁ + v₂) Q ∧
    σ (eval₂ i (v₁ + v₂) Q) = eval₂ i (v₂ + v₀) Q ∧
    σ (eval₂ i (v₂ + v₀) Q) = eval₂ i (v₀ + v₁) Q := by
  have hcomp : σ.toRingHom.comp i = i := by ext a; exact hfix a
  have H (a b c d : ι → E) (ha : ∀ j, σ (a j)=c j)
      (hb : ∀ j, σ (b j)=d j) :
      σ (eval₂ i (a+b) Q) = eval₂ i (c+d) Q := by
    change σ.toRingHom (eval₂ i (a+b) Q) = _
    rw [eval₂_comp_left,hcomp]
    congr 1
    funext j
    simp [Function.comp_apply,Pi.add_apply,ha j,hb j]
  exact ⟨H _ _ _ _ h01 h12,H _ _ _ _ h12 h20,H _ _ _ _ h20 h01⟩

/- Restriction to the conjugate orbit plane of the original polynomial.
Pair-value links follow from linear substitution, and are left explicit
to allow the caller to use any coordinate realization of that plane. -/
theorem conjugate_cross_eval {ι : Type*} (i : K →+* E) (σ : E ≃+* E)
    (hfix : ∀ a : K, σ (i a) = i a) (Q : MvPolynomial ι K)
    (v₀ v₁ v₂ : ι → E)
    (h01 : ∀ j, σ (v₀ j) = v₁ j)
    (h12 : ∀ j, σ (v₁ j) = v₂ j)
    (h20 : ∀ j, σ (v₂ j) = v₀ j)
    (G : MvPolynomial (Fin 3) E) (hG : G.IsHomogeneous 2)
    (h0 : eval ![1,0,0] G = 0) (h1 : eval ![0,1,0] G = 0)
    (h2 : eval ![0,0,1] G = 0)
    (hpair01 : eval ![1,1,0] G = eval₂ i (v₀+v₁) Q)
    (hpair12 : eval ![0,1,1] G = eval₂ i (v₁+v₂) Q)
    (hpair20 : eval ![1,0,1] G = eval₂ i (v₂+v₀) Q)
    (x : Fin 3 → E) :
    let a := eval₂ i (v₀+v₁) Q
    eval x G = a*x 0*x 1 + σ a*x 1*x 2 + σ (σ a)*x 2*x 0 := by
  have hcycle := pair_values_cycle i σ hfix Q v₀ v₁ v₂ h01 h12 h20
  dsimp only
  rw [axis_zero_cross_eval G hG h0 h1 h2,hpair01,hpair12,hpair20,
    ←hcycle.2.1,←hcycle.1]

theorem conjugate_cross_of_restriction {ι : Type*} (i : K →+* E) (σ : E ≃+* E)
    (hfix : ∀ a : K, σ (i a) = i a) (Q : MvPolynomial ι K)
    (v₀ v₁ v₂ : ι → E)
    (h01 : ∀ j, σ (v₀ j) = v₁ j)
    (h12 : ∀ j, σ (v₁ j) = v₂ j)
    (h20 : ∀ j, σ (v₂ j) = v₀ j)
    (G : MvPolynomial (Fin 3) E) (hG : G.IsHomogeneous 2)
    (hz0 : eval₂ i v₀ Q = 0) (hz1 : eval₂ i v₁ Q = 0)
    (hz2 : eval₂ i v₂ Q = 0)
    (hlink : ∀ x : Fin 3 → E, eval x G =
      eval₂ i (fun j => x 0 * v₀ j + x 1 * v₁ j + x 2 * v₂ j) Q)
    (x : Fin 3 → E) :
    let a := eval₂ i (v₀+v₁) Q
    eval x G = a*x 0*x 1 + σ a*x 1*x 2 + σ (σ a)*x 2*x 0 := by
  apply conjugate_cross_eval i σ hfix Q v₀ v₁ v₂ h01 h12 h20 G hG _ _ _ _ _ _ x
  · simpa [hlink] using hz0
  · simpa [hlink] using hz1
  · simpa [hlink] using hz2
  · rw [hlink]
    congr 1
    funext j
    simp
  · rw [hlink]
    congr 1
    funext j
    simp
  · rw [hlink]
    congr 1
    funext j
    simp [Pi.add_apply,add_comm]

end Green68ConjugateQuadratic


namespace Green68CubicOrbitNormPlane
open MvPolynomial Finset
variable {K E : Type*} [Field K] [Field E] [Fintype K] [Fintype E]

-- If a cubic with no rational singular point has a three-element noncollinear
-- singular orbit, the rational plane spanned by it has anisotropic norm cubic
-- restriction. A zero restriction would force a rational singular point.
set_option maxHeartbeats 4000000 in
theorem conjugate_plane_anisotropic
    (i : K →+* E) (σ : E ≃+* E)
    (horder : ∀ a, σ (σ (σ a))=a)
    (hmap : ∀ a : K, σ (i a)=i a)
    (hfixed : ∀ a : E, σ a=a → ∃ b : K, i b=a)
    (hc : Fintype.card E = Fintype.card K ^ 3)
    (h3 : (3:K) ≠ 0)
    (θ : E) (hθ : θ ≠ σ θ)
    (F : MvPolynomial (Fin 5) K) (hF : F.IsHomogeneous 3)
    (hn : ∀ x : Fin 5 → K, x ≠ 0 → eval x F = 0 →
      ∃ j, eval x (pderiv j F) ≠ 0)
    (v : Fin 5 → E)
    (hv : eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0)
    (hind : ∀ a b c : E, (∀ j,a*v j+b*σ (v j)+c*σ (σ (v j))=0) →
      a=0 ∧ b=0 ∧ c=0) :
    ∃ X Y Z : Fin 5 → K, (∀ a b c : E, (∀ j,a*i (X j)+b*i (Y j)+c*i (Z j)=0) →
      a=0 ∧ b=0 ∧ c=0) ∧
      ∀ a b c : K, (a,b,c) ≠ (0,0,0) → eval (a • X + b • Y + c • Z) F ≠ 0 := by
  classical
  let w := fun j => σ (v j)
  let z := fun j => σ (w j)
  let V : Fin 3 → Fin 5 → E := ![v,w,z]
  let G : MvPolynomial (Fin 3) E := bind₁ (fun j=>∑ a:Fin 3,C (V a j)*X a) (map i F)
  have he (P : MvPolynomial (Fin 5) K) (x : Fin 5 → E) :
      σ (eval₂ i x P) = eval₂ i (fun j=>σ (x j)) P := by
    change σ.toRingHom (eval₂Hom i x P) = eval₂Hom i _ P
    rw [map_eval₂Hom]
    have hi : σ.toRingHom.comp i = i := by ext a; exact hmap a
    rw [hi]
    rfl
  have hw : eval₂ i w F=0 ∧ ∀ j,eval₂ i w (pderiv j F)=0 := by
    refine ⟨?_,?_⟩
    · rw [show eval₂ i w F=σ (eval₂ i v F) from (he F v).symm,hv.1,map_zero]
    · intro j
      rw [show eval₂ i w (pderiv j F)=σ (eval₂ i v (pderiv j F)) from (he _ _).symm,hv.2 j,map_zero]
  have hz : eval₂ i z F=0 ∧ ∀ j,eval₂ i z (pderiv j F)=0 := by
    refine ⟨?_,?_⟩
    · rw [show eval₂ i z F=σ (eval₂ i w F) from (he F w).symm,hw.1,map_zero]
    · intro j
      rw [show eval₂ i z (pderiv j F)=σ (eval₂ i w (pderiv j F)) from (he _ _).symm,hw.2 j,map_zero]
  have hV (a : Fin 3) : eval₂ i (V a) F=0 ∧ ∀ j,eval₂ i (V a) (pderiv j F)=0 := by
    fin_cases a
    · exact hv
    · exact hw
    · exact hz
  have hG := Green68RectangularConjugatePlane.rectSub_hom i V F hF
  have hGa (a b : Fin 3) : eval (Pi.single a 1) (pderiv b G)=0 :=
    (Green68RectangularConjugatePlane.rectSub_axis_singular i V F a (hV a)).2 b
  have h3E : (3:E)≠0 := by
    intro h
    apply h3
    apply i.injective
    simpa only [map_ofNat,map_zero] using h
  obtain ⟨A,hA,hAval⟩ := Green68CubicOrbitRestriction.cubic_axis_eval_product G hG h3E hGa
  obtain ⟨P,Q,R,hP,hQ,hR,hPQR,hcoef⟩ :=
    Green68CubicOrbitRationalPlane.trace_plane i σ horder hfixed hmap θ hθ v hind
  let S : E → Fin 5 → E := fun u j => v j*u+w j*σ u+z j*σ (σ u)
  have hs_eval (L : MvPolynomial (Fin 5) K) (u : E) :
      eval ![u,σ u,σ (σ u)] (bind₁ (fun j=>∑ a:Fin 3,C (V a j)*X a) (map i L)) =
      eval₂ i (S u) L := by
    rw [Green68RectangularConjugatePlane.rectSub_eval]
    congr 1
    funext j
    simp [S,V,Fin.sum_univ_succ,add_assoc]
  have hS_rational (a b c : K) :
      S (i a+i b*θ+i c*θ^2) = fun j => i ((a • P+b • Q+c • R) j) := by
    funext j
    simp only [S,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,map_pow,hmap,hP,hQ,hR]
    dsimp [w,z]
    ring
  have hAval' (u : E) : eval₂ i (S u) F = A*u*σ u*σ (σ u) := by
    rw [←hs_eval F u]
    exact hAval _
  have hAne : A ≠ 0 := by
    intro hAz
    have hGz : G = 0 := by simp [hA,hAz]
    let α : Fin 5 → E := fun j => eval₂ i (v+w) (pderiv j F)
    let T (k : Fin 5) : MvPolynomial (Fin 3) E :=
      bind₁ (fun j=>∑ a:Fin 3,C (V a j)*X a) (map i (pderiv k F))
    have ht (u : E) (k : Fin 5) :
        eval₂ i (S u) (pderiv k F) =
        α k*u*σ u+σ (α k)*σ u*σ (σ u)+σ (σ (α k))*σ (σ u)*u := by
      rw [←hs_eval (pderiv k F) u]
      change eval ![u,σ u,σ (σ u)] (T k) = _
      apply Green68ConjugateQuadratic.conjugate_cross_of_restriction i σ hmap (pderiv k F)
        v w z (fun _=>rfl) (fun _=>rfl) (fun j=>horder (v j)) (T k)
      · exact Green68RectangularConjugatePlane.rectSub_hom i V _ hF.pderiv
      · exact hv.2 k
      · exact hw.2 k
      · exact hz.2 k
      · intro x
        change eval x (bind₁ _ _) = _
        rw [Green68RectangularConjugatePlane.rectSub_eval]
        congr 1
        funext j
        simp [V,Fin.sum_univ_succ,mul_comm,add_assoc]
    have hgrad_plane (u : E) (a : Fin 3) :
        ∑ j, V a j * eval₂ i (S u) (pderiv j F)=0 := by
      have hh := Green68RectangularConjugatePlane.rectSub_deriv i V F ![u,σ u,σ (σ u)] a
      change eval ![u,σ u,σ (σ u)] (pderiv a G) = _ at hh
      rw [hGz] at hh
      simp only [map_zero] at hh
      have hS : (fun j=>∑ a:Fin 3,V a j*(![u,σ u,σ (σ u)] : Fin 3→E) a)=S u := by
        funext j
        simp [V,S,Fin.sum_univ_succ,add_assoc]
      rw [hS] at hh
      exact hh.symm
    have hplane (u : E) :
        let q := fun j => α j*u*σ u+σ (α j)*σ u*σ (σ u)+σ (σ (α j))*σ (σ u)*u
        (∑ j, i (P j)*q j)=0 ∧ (∑ j, i (Q j)*q j)=0 ∧ (∑ j, i (R j)*q j)=0 := by
      dsimp only
      simp_rw [←ht]
      have h0 := hgrad_plane u 0
      have h1 := hgrad_plane u 1
      have h2 := hgrad_plane u 2
      change (∑ j, v j*eval₂ i (S u) (pderiv j F))=0 at h0
      change (∑ j, w j*eval₂ i (S u) (pderiv j F))=0 at h1
      change (∑ j, z j*eval₂ i (S u) (pderiv j F))=0 at h2
      dsimp [w,z] at h1 h2
      refine ⟨?_,?_,?_⟩
      · simp only [hP,add_mul,sum_add_distrib,h0,h1,h2,add_zero]
      · simp only [hQ,add_mul,sum_add_distrib,mul_assoc,←mul_sum,h0,h1,h2,mul_zero,add_zero]
      · simp only [hR,add_mul,sum_add_distrib,mul_assoc,←mul_sum,h0,h1,h2,mul_zero,add_zero]
    have hcard : Fintype.card K^2 < Fintype.card E := by
      rw [hc]
      have h2 : 1<Fintype.card K := Fintype.one_lt_card
      nlinarith
    obtain ⟨u,hu,hq⟩ := Green68CubicOrbitAnnihilatorKernel.trace_quad_vector_kernel
      i σ horder hmap hfixed hcard P Q R hPQR α hplane
    obtain ⟨a,b,c,habc⟩ := Green68CubicOrbitRationalPlane.trace_coordinate_surjective
      i σ horder hmap θ hθ hc u
    let x := a • P+b • Q+c • R
    have hsx : S u = fun j=>i (x j) := by rw [←habc,hS_rational]
    have hxn : x ≠ 0 := by
      intro h
      obtain ⟨h0,_,_⟩ := hind u (σ u) (σ (σ u)) (fun j=>by
        have hh := congrFun hsx j
        change S u j=i (x j) at hh
        rw [h] at hh
        simp only [Pi.zero_apply,map_zero] at hh
        dsimp [S,w,z] at hh
        linear_combination hh)
      exact hu h0
    have hxz : eval x F=0 := by
      apply i.injective
      rw [map_zero,eval₂_comp]
      have hh := hAval' u
      rw [hAz,zero_mul,zero_mul,zero_mul,hsx] at hh
      simpa only [Function.comp_def] using hh
    obtain ⟨j,hj⟩ := hn x hxn hxz
    apply hj
    apply i.injective
    rw [map_zero,eval₂_comp]
    have hh := (ht u j).trans (hq j)
    rw [hsx] at hh
    simpa only [Function.comp_def] using hh
  refine ⟨P,Q,R,hPQR,?_⟩
  intro a b c habc hzero
  let u := i a+i b*θ+i c*θ^2
  have hu : u ≠ 0 := hcoef a b c habc
  have hh := hAval' u
  rw [show S u=fun j=>i ((a • P+b • Q+c • R) j) from hS_rational a b c] at hh
  have heval : eval₂ i (fun j=>i ((a • P+b • Q+c • R) j)) F=0 := by
    simpa only [Function.comp_def,hzero,map_zero] using
      (eval₂_comp i (a • P+b • Q+c • R) F).symm
  rw [heval] at hh
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hAne hu) ((map_ne_zero σ).mpr hu))
    ((map_ne_zero σ).mpr ((map_ne_zero σ).mpr hu))) hh.symm

end Green68CubicOrbitNormPlane
namespace Green68CubicOrbitNormPlaneActual
open MvPolynomial Finset
variable {E : Type*} [Field E] [Fintype E]

theorem cubic_extension_singular_anisotropic_plane (p : ℕ) [Fact p.Prime] [CharP E p]
    (i : ZMod p →+* E) (hc : Fintype.card E=p^3) (hp : 3<p)
    (F : MvPolynomial (Fin 5) (ZMod p)) (hF : F.IsHomogeneous 3)
    (hn : ∀ x : Fin 5 → ZMod p, x≠0 → eval x F=0 →
      ∃ j,eval x (pderiv j F)≠0)
    (v : Fin 5 → E) (hv : v≠0) (hz : eval₂ i v F=0)
    (hg : ∀ j,eval₂ i v (pderiv j F)=0) :
    ∃ X Y Z : Fin 5 → ZMod p,
      (∀ a b c : E, (∀ j,a*i (X j)+b*i (Y j)+c*i (Z j)=0) →
        a=0 ∧ b=0 ∧ c=0) ∧
      ∀ a b c : ZMod p,(a,b,c)≠(0,0,0) → eval (a • X+b • Y+c • Z) F≠0 := by
  classical
  obtain ⟨r,σ,hr,horder,hmap,hfixed,hind⟩ :=
    Green68CubicSingularOrbit.cubic_extension_singular_three_independent p i hc hp F hF hn v hv hz hg
  let u : Fin 5 → E := fun j=>v j/v r
  have hscale : u = (v r)⁻¹ • v := by
    funext j
    simp [u,div_eq_mul_inv,mul_comm]
  have huz : eval₂ i u F=0 := by
    rw [hscale,Green68CubicSingularOrbit.homogeneous_eval₂_scale i F hF,hz,mul_zero]
  have hug (j : Fin 5) : eval₂ i u (pderiv j F)=0 := by
    rw [hscale,Green68CubicSingularOrbit.homogeneous_eval₂_scale i _ hF.pderiv,hg j,mul_zero]
  obtain ⟨θ,hθ⟩ : ∃ θ : E,θ ≠ σ θ := by
    by_contra! h
    have h' := hind (-1) 1 0 (fun j=>by
      have hh := h (v j/v r)
      rw [←hh]
      ring)
    exact neg_ne_zero.mpr one_ne_zero h'.1
  have hchar : (3:ZMod p)≠0 := by
    intro h
    have hd : p∣3 := (CharP.cast_eq_zero_iff (ZMod p) p 3).mp h
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)
  exact Green68CubicOrbitNormPlane.conjugate_plane_anisotropic i σ horder hmap hfixed
    (by simpa using hc) hchar θ hθ F hF hn u ⟨huz,hug⟩ hind

end Green68CubicOrbitNormPlaneActual


namespace Green68OfficialAnisotropicTernaryChart
open Finset MvPolynomial Green68GeneralProjectiveChart
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma eval_line (F : MvPolynomial (ι) K) (x v : ι → K) (t : K) :
    ((fun (F : MvPolynomial ι K) (x v : ι → K) => MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F) F x v).eval t = (MvPolynomial.eval <| x + t • v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [ MvPolynomial.eval₂_add] at hf hg ⊢; rw [hf,hg]
  | mul_X f i hf =>
    simp [ MvPolynomial.eval₂_mul] at hf ⊢
    rw [hf]
    congr 1
    simp [mul_comm]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma linear_degree (x v : K) : (Polynomial.C x + Polynomial.C v * Polynomial.X).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact (Polynomial.natDegree_C_mul_le ..).trans (by simp)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma linear_coeff (x v : K) : (Polynomial.C x + Polynomial.C v * Polynomial.X).coeff 1 = v := by
  simp

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_product (x v : ι → K) (m : ι →₀ ℕ) (s : Finset (ι)) :
    (∏ i ∈ s, (Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X)^m i).natDegree ≤
      ∑ i ∈ s, m i ∧
    (∏ i ∈ s, (Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X)^m i).coeff (∑ i ∈ s, m i) =
      ∏ i ∈ s, v i ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    have hdeg : ((Polynomial.C (x i)+Polynomial.C (v i)*Polynomial.X)^m i).natDegree ≤ m i := by
      simpa using Polynomial.natDegree_pow_le_of_le (m i) (linear_degree (x i) (v i))
    constructor
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdeg ih.1)
    · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg ih.1, ih.2]
      congr 1
      simpa [linear_coeff] using
        (Polynomial.coeff_pow_of_natDegree_le (m := m i) (linear_degree (x i) (v i)))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_degree_le (F : MvPolynomial (ι) K) (x v : ι → K) (h : F.totalDegree ≤ 3) :
    ((fun (F : MvPolynomial ι K) (x v : ι → K) => MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F) F x v).natDegree ≤ 3 := by
  classical
  dsimp only
  rw [MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hmdeg := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdeg
  exact (Polynomial.natDegree_C_mul_le ..).trans ((line_product x v m univ).1.trans (hmdeg.trans h))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_coeff_three (F : MvPolynomial (ι) K) (x v : ι → K) (h : F.totalDegree ≤ 3) :
    ((fun (F : MvPolynomial ι K) (x v : ι → K) => MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F) F x v).coeff 3 = MvPolynomial.eval v (MvPolynomial.homogeneousComponent 3 F) := by
  classical
  dsimp only
  rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff,
    MvPolynomial.homogeneousComponent_apply, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.coeff_C_mul]
  have hmdeg := (MvPolynomial.le_totalDegree hm).trans h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdeg
  rw [Finsupp.degree_eq_sum]
  by_cases heq : (∑ i : ι, m i) = 3
  · rw [if_pos heq]
    have hh := (line_product x v m univ).2
    rw [heq] at hh
    rw [hh]
    simp [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  · rw [if_neg heq, Polynomial.coeff_eq_zero_of_natDegree_lt]
    · simp
    · exact (line_product x v m univ).1.trans_lt (lt_of_le_of_ne hmdeg heq)


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem extend_triple_basis [Fintype K] (f : Fin 3 → (Fin 5 → K))
    (hf : LinearIndependent K f) :
    ∃ U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K), ∀ j : Fin 3,
      U (Pi.single (Fin.natAdd 2 j) 1) = f j := by
  classical
  let J:=Module.Basis.sumExtendIndex hf
  let b:=Module.Basis.sumExtend hf
  have hcard:Fintype.card J=2:=by
    have hc:=Module.finrank_eq_card_basis b
    change Module.finrank K (Fin 5→K)=Fintype.card (Fin 3⊕J) at hc
    rw [Module.finrank_fintype_fun_eq_card] at hc
    simp only [Fintype.card_fin,Fintype.card_sum] at hc
    omega
  let e:J ≃ Fin 2:=Fintype.equivOfCardEq (by simpa using hcard)
  let E:(Fin 3⊕J)≃Fin 5:=(Equiv.sumComm _ _).trans
    ((Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv)
  let b':Module.Basis (Fin 5) K (Fin 5→K):=b.reindex E
  let U: (Fin 5→K) ≃ₗ[K] (Fin 5→K):=b'.equivFun.symm
  have hb (j:Fin 3):b (Sum.inl j)=f j:=by
    simp only [b,Module.Basis.sumExtend,Module.Basis.reindex_apply,Module.Basis.coe_extend]
    rfl
  refine ⟨U,?_⟩
  intro j
  have hE:E (Sum.inl j)=Fin.natAdd 2 j:=by
    change (finSumFinEquiv : Fin 2⊕Fin 3≃Fin 5) (Sum.inr j) = _
    rw [finSumFinEquiv_apply_right]
  change b'.equivFun.symm (Pi.single (Fin.natAdd 2 j) 1) = f j
  rw [Module.Basis.equivFun_symm_apply]
  simp [b',←hE,hb]

/- Coordinate interpolation for any rational linear map. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem expand (U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (z : (Fin 5 → K)) (j : Fin 5) :
    U z j = ∑ k : Fin 5, z k * U (Pi.single k 1) j := by
  classical
  have hz : ∑ k : Fin 5,z k • (Pi.single k 1 : (Fin 5 → K))=z := by
    funext l
    rw [Finset.sum_apply,Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · simp
  conv_lhs => rw [←hz]
  simp [map_sum]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem affineForm_degree (U:(Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j:Fin 5) :
    ((fun (U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j : Fin 5) => (C (U (Pi.single 0 1) j) + ∑ k : Fin 4,C (U (Pi.single k.succ 1) j)*X k : MvPolynomial (Fin 4) K)) U j).totalDegree≤1 := by
  apply (totalDegree_add _ _).trans
  refine max_le (by simp) ?_
  apply totalDegree_finsetSum_le
  intro k hk
  exact (totalDegree_mul _ _).trans (by simp)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem ternaryForm_hom (U:(Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j:Fin 5) :
    ((fun (U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) K)) U j).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro k hk
  exact isHomogeneous_C_mul_X _ _

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem affineForm_eval (U:(Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (x:(Fin 4 → K)) (j:Fin 5) :
    eval x ((fun (U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j : Fin 5) => (C (U (Pi.single 0 1) j) + ∑ k : Fin 4,C (U (Pi.single k.succ 1) j)*X k : MvPolynomial (Fin 4) K)) U j) = U ((Fin.cons 1) x) j := by
  rw [expand,Fin.sum_univ_succ]
  simp [mul_comm]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem ternaryForm_eval (U:(Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (x:Fin 3→K) (j:Fin 5) :
    eval x ((fun (U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) K)) U j) = U ![0,0,x 0,x 1,x 2] j := by
  rw [expand]
  simp [Fin.sum_univ_succ,Fin.natAdd,mul_comm]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem eval_bind (F:MvPolynomial (Fin 5) K) {n:ℕ}
    (g:Fin 5→MvPolynomial (Fin n) K) (x:Fin n→K) :
    eval x (bind₁ g F) = eval (fun j=>eval x (g j)) F := by
  change eval₂Hom (RingHom.id _) x (bind₁ g F)=_
  rw [eval₂Hom_bind₁]
  rfl

/- The slope polynomial commutes with the affine chart substitution. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem line_affine (F:MvPolynomial (Fin 5) K)
    (U:(Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (x v:(Fin 4 → K)) :
    (fun (F : MvPolynomial (Fin 4) K) (x v : Fin 4 → K) => MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F) (bind₁ ((fun (U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j : Fin 5) => (C (U (Pi.single 0 1) j) + ∑ k : Fin 4,C (U (Pi.single k.succ 1) j)*X k : MvPolynomial (Fin 4) K)) U) F) x v = (fun (F : MvPolynomial (Fin 5) K) (x v : Fin 5 → K) => MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F) F (U ((Fin.cons 1) x)) (U ((Fin.cons 0) v)) := by
  dsimp only
  change eval₂Hom Polynomial.C _ (bind₁ ((fun (U : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (j : Fin 5) => (C (U (Pi.single 0 1) j) + ∑ k : Fin 4,C (U (Pi.single k.succ 1) j)*X k : MvPolynomial (Fin 4) K)) U) F) = _
  rw [eval₂Hom_bind₁]
  change eval₂ Polynomial.C _ F = _
  congr 1
  funext j
  have hx : U ((Fin.cons 1) x) j = U (Pi.single 0 1) j +
      ∑ k:Fin 4,x k * U (Pi.single k.succ 1) j := by
    rw [expand,Fin.sum_univ_succ]
    simp
  have hv : U ((Fin.cons 0) v) j = ∑ k:Fin 4,v k * U (Pi.single k.succ 1) j := by
    rw [expand,Fin.sum_univ_succ]
    simp
  rw [hx,hv]
  simp only [ map_add,map_mul,map_sum,eval₂Hom_C,eval₂Hom_X',Fin.sum_univ_four]
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem actual_anisotropic_chart (p:ℕ) [Fact p.Prime]
    (F:MvPolynomial (Fin 5) (ZMod p)) (hF:F.IsHomogeneous 3)
    (f:Fin 3→(Fin 5 → (ZMod p))) (hind:LinearIndependent (ZMod p) f)
    (han:∀ a:Fin 3→ZMod p,a≠0→ eval (∑ k:Fin 3,a k • f k) F≠0)
    (S:Finset ((Fin 4 → (ZMod p))))
    (cap:∀ W⊆S,W.card=3→¬Collinear (ZMod p) (W:Set ((Fin 4 → (ZMod p)))))
    (hz:∀ x∈S,eval ((Fin.cons 1) x) F=0) :
    ∃ (V:Finset ((Fin 4 → (ZMod p)))) (G:MvPolynomial (Fin 4) (ZMod p))
      (P:MvPolynomial (Fin 3) (ZMod p)),
      S.card≤V.card+2*p^2 ∧
      (∀ W⊆V,W.card=3→¬Collinear (ZMod p) (W:Set ((Fin 4 → (ZMod p))))) ∧
      G.totalDegree≤3 ∧ P.IsHomogeneous 3 ∧
      (∀ a:Fin 3→ZMod p,a≠0→eval a P≠0) ∧
      (∀ a:Fin 3→ZMod p,eval ![0,a 0,a 1,a 2] (homogeneousComponent 3 G)=eval a P) ∧
      (∀ x∈V,eval x G=0) := by
  classical
  obtain ⟨U,hU⟩:=extend_triple_basis f hind
  let S' := S.filter fun x=>(fun x => U.symm (Fin.cons 1 x) 0) x≠0
  let V := S'.image ((fun x (i : Fin 4) => U.symm (Fin.cons 1 x) i.succ / U.symm (Fin.cons 1 x) 0))
  have hd : ∀ x∈S',(fun x => U.symm (Fin.cons 1 x) 0) x≠0 :=fun x hx=>(mem_filter.mp hx).2
  have hVcard : V.card=S'.card :=chart_card U.symm S' hd
  have hcap' : ∀ W⊆S',W.card=3→¬Collinear (ZMod p) (W:Set ((Fin 4 → (ZMod p)))) :=
    fun W hW hcard=>cap W (hW.trans (filter_subset _ _)) hcard
  have hVcap : ∀ W⊆V,W.card=3→¬Collinear (ZMod p) (W:Set ((Fin 4 → (ZMod p)))) :=
    chart_cap U.symm S' hd hcap'
  have hlose := Green68ProjectiveChartLossBound.common_chart_discard_bound U.symm S cap
  have hS : S.card≤V.card+2*p^2 :=by
    have hsplit:=card_filter_add_card_filter_not (s:=S) (p:=fun x=>(fun x => U.symm (Fin.cons 1 x) 0) x=0)
    rw [←hVcard] at hsplit
    simp [ZMod.card] at hlose
    change (S.filter fun x=>(fun x => U.symm (Fin.cons 1 x) 0) x=0).card≤2*p^2 at hlose
    omega
  let G:=bind₁ ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (C (U (Pi.single 0 1) j) + ∑ k : Fin 4,C (U (Pi.single k.succ 1) j)*X k : MvPolynomial (Fin 4) (ZMod p))) U) F
  let P:=bind₁ ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) (ZMod p))) U) F
  have hG:G.totalDegree≤3 := (Green68OfficialConjugateCapModel.conic_bind_affine_degree_le
    _ (affineForm_degree U) F).trans hF.totalDegree_le
  have hP:P.IsHomogeneous 3 := by
    change (aeval ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) (ZMod p))) U) F).IsHomogeneous 3
    simpa using hF.aeval ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) (ZMod p))) U) (ternaryForm_hom U)
  refine ⟨V,G,P,hS,hVcap,hG,hP,?_,?_,?_⟩
  · intro a ha
    rw [show eval a P=eval (fun j=>eval a ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) (ZMod p))) U j)) F from eval_bind F _ a]
    have he : (fun j=>eval a ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) (ZMod p))) U j))=∑ k:Fin 3,a k • f k := by
      funext j
      simp [ hU, mul_comm]
    rw [he]
    exact han a ha
  · intro a
    let v:(Fin 4 → (ZMod p)) := ![0,a 0,a 1,a 2]
    have hv : (Fin.cons 0) v=![0,0,a 0,a 1,a 2] := by
      funext j;fin_cases j <;>rfl
    rw [←line_coeff_three G 0 v hG,show G=bind₁ ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (C (U (Pi.single 0 1) j) + ∑ k : Fin 4,C (U (Pi.single k.succ 1) j)*X k : MvPolynomial (Fin 4) (ZMod p))) U) F from rfl,
      line_affine,line_coeff_three F _ _ hF.totalDegree_le,homogeneousComponent_eq_self hF]
    rw [show eval a P=eval (fun j=>eval a ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) (ZMod p))) U j)) F from eval_bind F _ a]
    have he : U ((Fin.cons 0) v) = (fun j=>eval a ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (∑ k : Fin 3,C (U (Pi.single (Fin.natAdd 2 k) 1) j)*X k : MvPolynomial (Fin 3) (ZMod p))) U j)) := by
      funext j
      rw [ternaryForm_eval,hv]
    rw [he]
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    rw [show eval ((fun x (i : Fin 4) => U.symm (Fin.cons 1 x) i.succ / U.symm (Fin.cons 1 x) 0) x) G=eval (fun j=>eval ((fun x (i : Fin 4) => U.symm (Fin.cons 1 x) i.succ / U.symm (Fin.cons 1 x) 0) x) ((fun (U : (Fin 5 → ZMod p) ≃ₗ[ZMod p] (Fin 5 → ZMod p)) (j : Fin 5) => (C (U (Pi.single 0 1) j) + ∑ k : Fin 4,C (U (Pi.single k.succ 1) j)*X k : MvPolynomial (Fin 4) (ZMod p))) U j)) F from eval_bind F _ _]
    simp_rw [affineForm_eval]
    have he : (fun j=>U ((Fin.cons 1) ((fun x (i : Fin 4) => U.symm (Fin.cons 1 x) i.succ / U.symm (Fin.cons 1 x) 0) x)) j)=U ((Fin.cons 1) ((fun x (i : Fin 4) => U.symm (Fin.cons 1 x) i.succ / U.symm (Fin.cons 1 x) 0) x)) :=rfl
    rw [he,hom_chart U.symm x (hd x hx),map_smul,U.apply_symm_apply,
      Green68OfficialConjugateCapModel.cubic_scale F hF,hz x (mem_filter.mp hx).1,mul_zero]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem anisotropic_slice_linefree (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (G : MvPolynomial (Fin 4) (ZMod p)) (hG : G.totalDegree≤3)
    (P : MvPolynomial (Fin 3) (ZMod p))
    (han : ∀ a:Fin 3→ZMod p,a≠0→eval a P≠0)
    (hlead : ∀ a:Fin 3→ZMod p,eval ![0,a 0,a 1,a 2] (homogeneousComponent 3 G)=eval a P)
    (x:Fin 4→ZMod p) (a:Fin 3→ZMod p) (ha:a≠0) :
    ¬ (∀ t:ZMod p,eval (x+t • (![0,a 0,a 1,a 2]:Fin 4→ZMod p)) G=0) := by
  intro hz
  let v:Fin 4→ZMod p := ![0,a 0,a 1,a 2]
  let Q:=(MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X) G)
  have hQ : Q.natDegree≤3 := line_degree_le G x v hG
  have hcoeff : Q.coeff 3≠0 := by
    change ((MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X) G)).coeff 3≠0
    rw [line_coeff_three G x v hG,show eval v (homogeneousComponent 3 G)=eval a P from hlead a]
    exact han a ha
  have hQzero : Q=0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q
      (Function.injective_id (α:=ZMod p))
    · intro t
      exact (eval_line G x v t).trans (hz t)
    · simpa [ZMod.card] using hQ.trans_lt hp
  simp [hQzero] at hcoeff


end Green68OfficialAnisotropicTernaryChart



namespace Green68OfficialCubicOrbitAnisotropicChartActualFC
open MvPolynomial Finset Green68GeneralProjectiveChart
variable {E : Type*} [Field E] [Fintype E]

set_option maxHeartbeats 1000000 in
theorem cubic_extension_singular_chart (p : ℕ) [Fact p.Prime] [CharP E p]
    (i : ZMod p →+* E) (hc : Fintype.card E=p^3) (hp : 3<p)
    (F : MvPolynomial (Fin 5) (ZMod p)) (hF : F.IsHomogeneous 3)
    (hn : ∀ x : Fin 5 → ZMod p, x≠0 → eval x F=0 →
      ∃ j,eval x (pderiv j F)≠0)
    (v : Fin 5 → E) (hv : v≠0) (hz : eval₂ i v F=0)
    (hg : ∀ j,eval₂ i v (pderiv j F)=0)
    (S:Finset (Fin 4 → ZMod p)) (cap:Green68.MeetsLinesInAtMost 2 S)
    (hS:∀ x∈S,eval (Fin.cons 1 x) F=0) :
    ∃ (V:Finset (Fin 4 → ZMod p)) (G:MvPolynomial (Fin 4) (ZMod p))
      (P:MvPolynomial (Fin 3) (ZMod p)),
      S.card≤V.card+2*p^2 ∧ Green68.MeetsLinesInAtMost 2 V ∧
      G.totalDegree≤3 ∧ P.IsHomogeneous 3 ∧
      (∀ a:Fin 3→ZMod p,a≠0→eval a P≠0) ∧
      (∀ a:Fin 3→ZMod p,eval ![0,a 0,a 1,a 2] (homogeneousComponent 3 G)=eval a P) ∧
      (∀ x∈V,eval x G=0) := by
  classical
  obtain ⟨X,Y,Z,hind,han⟩ :=
    Green68CubicOrbitNormPlaneActual.cubic_extension_singular_anisotropic_plane p i hc hp F hF hn v hv hz hg
  let f : Fin 3 → (Fin 5 → ZMod p) := ![X,Y,Z]
  have hlin : LinearIndependent (ZMod p) f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha k
    have hsum : a 0 • X + a 1 • Y + a 2 • Z=0 := by
      simpa [f,Fin.sum_univ_succ,add_assoc] using ha
    have he := hind (i (a 0)) (i (a 1)) (i (a 2)) (fun j=>by
      have hj := congrFun hsum j
      change a 0*X j+a 1*Y j+a 2*Z j=0 at hj
      simpa using congrArg i hj)
    fin_cases k
    · exact i.injective (by simpa using he.1)
    · exact i.injective (by simpa using he.2.1)
    · exact i.injective (by simpa using he.2.2)
  have hani : ∀ a : Fin 3 → ZMod p, a≠0 → eval (∑ k:Fin 3,a k • f k) F≠0 := by
    intro a ha
    have ht : (a 0,a 1,a 2)≠(0,0,0) := by
      intro h
      apply ha
      funext k
      have h0 := congrArg Prod.fst h
      have h1 := congrArg (fun x=>x.2.1) h
      have h2 := congrArg (fun x=>x.2.2) h
      fin_cases k <;> assumption
    simpa [f,Fin.sum_univ_succ,add_assoc] using han (a 0) (a 1) (a 2) ht
  exact Green68OfficialAnisotropicTernaryChart.actual_anisotropic_chart p F hF f hlin hani S cap hS

end Green68OfficialCubicOrbitAnisotropicChartActualFC
/- Verified source: Green68PolynomialSquarePeeling.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). A nonzero polynomial over a field
has a squarefree residual factor after peeling off square divisors.
The proof uses strong induction on degree; no factorization algorithm
or extra algebraic hypotheses are required. -/
namespace Green68PolynomialSquarePeeling
open Polynomial
variable {K:Type*} [Field K]

theorem squarefree_residual (f:Polynomial K) (hf:f≠0) :
    ∃ s g:Polynomial K,f=s^2*g ∧ s≠0 ∧ g≠0 ∧ Squarefree g ∧ g.natDegree≤f.natDegree := by
  suffices h:∀ n:ℕ,∀ f:Polynomial K,f.natDegree=n→f≠0→
      ∃ s g:Polynomial K,f=s^2*g ∧ s≠0 ∧ g≠0 ∧ Squarefree g ∧ g.natDegree≤f.natDegree by
    exact h f.natDegree f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hn hf
    by_cases hsf:Squarefree f
    · exact ⟨1,f,by simp,one_ne_zero,hf,hsf,le_rfl⟩
    · unfold Squarefree at hsf
      push_neg at hsf
      obtain ⟨H,hdiv,hunit⟩:=hsf
      obtain ⟨L,hfac⟩:=hdiv
      have hH:H≠0:=by intro he;apply hf;rw [hfac,he];simp
      have hL:L≠0:=by intro he;apply hf;rw [hfac,he];simp
      have hHp:0<H.natDegree:=by
        by_contra! h
        have hd:H.natDegree=0:=by omega
        have he:H=C (H.coeff 0):=eq_C_of_natDegree_eq_zero hd
        have hc:H.coeff 0≠0:=by intro h;apply hH;rw [he,h,C_0]
        apply hunit
        rw [he]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
      have hd : f.natDegree=2*H.natDegree+L.natDegree := by
        rw [hfac,natDegree_mul (mul_ne_zero hH hH) hL,natDegree_mul hH hH]
        omega
      have hlt : L.natDegree<n := by omega
      obtain ⟨s,g,hsg,hs,hg,hsgfree,hgd⟩:=ih L.natDegree hlt L rfl hL
      refine ⟨H*s,g,?_,mul_ne_zero hH hs,hg,hsgfree,hgd.trans (by omega)⟩
      rw [hfac,hsg]
      ring

end Green68PolynomialSquarePeeling


/- Verified source: Green68SquarePolynomialEverywhere6Conditional.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). Every degree-at-most-six polynomial
that is everywhere nonzero-square-valued over a prime field of
characteristic at least 230 is a square polynomial. This module uses the separately verified degree-six Stepanov estimate as an exact callback to keep imports small. -/
namespace Green68CubicDiscriminantPolynomial
open Finset Polynomial
open scoped Classical
open Green68PolynomialSquarePeeling
variable {p:ℕ} [Fact p.Prime]

private def SquareUpperSix (p:ℕ) [Fact p.Prime] : Prop :=
  ∀ g:Polynomial (ZMod p),0 < g.natDegree → g.natDegree ≤ 6 → Squarefree g →
    11*((univ.filter fun t:ZMod p=>g.eval t≠0 ∧ IsSquare (g.eval t))).card≤10*p+108

theorem square_polynomial_of_everywhere_square_conditional (hp:230≤p) (hupper:SquareUpperSix p)
    (f:Polynomial (ZMod p)) (hdegree:f.natDegree≤6)
    (hval:∀ t:ZMod p,f.eval t≠0 ∧ IsSquare (f.eval t)) : IsSquare f := by
  classical
  have hf:f≠0:=by
    intro he
    exact (hval 0).1 (by rw [he,eval_zero])
  obtain ⟨s,g,hfac,hs,hg,hsf,hgd⟩:=squarefree_residual f hf
  have hgd6:=hgd.trans hdegree
  have hgsq (t:ZMod p):g.eval t≠0∧IsSquare (g.eval t):=by
    have he:f.eval t=(s.eval t)^2*g.eval t:=by rw [hfac,eval_mul,eval_pow]
    have hs0:s.eval t≠0:=by
      intro hz
      apply (hval t).1
      simp [he,hz]
    have hg0:g.eval t≠0:=by
      intro hz
      apply (hval t).1
      simp [he,hz]
    obtain ⟨w,hw⟩:=(isSquare_iff_exists_sq _).mp (hval t).2
    refine ⟨hg0,(isSquare_iff_exists_sq _).mpr ⟨w/s.eval t,?_⟩⟩
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero 2 hs0)).2
    rw [mul_comm,←he,hw]
  have hgdeg:g.natDegree=0:=by
    by_contra hn
    have hpdeg:0<g.natDegree:=Nat.pos_of_ne_zero hn
    have hcount:=hupper g hpdeg hgd6 hsf
    have hset:(univ.filter fun t:ZMod p=>g.eval t≠0 ∧ IsSquare (g.eval t))=univ:=by
      ext t
      simp [hgsq]
    rw [hset,card_univ,ZMod.card] at hcount
    omega
  have hconst:g=C (g.coeff 0):=eq_C_of_natDegree_eq_zero hgdeg
  obtain ⟨w,hw⟩:=(isSquare_iff_exists_sq _).mp (hgsq 0).2
  have hw' : g.coeff 0=w^2:=by
    simpa only [←coeff_zero_eq_eval_zero] using hw
  have hconst':g=C (w^2):=hconst.trans (congrArg C hw')
  refine (isSquare_iff_exists_sq _).mpr ⟨s*C w,?_⟩
  rw [hfac,hconst',map_pow,mul_pow]

end Green68CubicDiscriminantPolynomial



/- Verified source: Green68CubicDiscriminantSquare.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). A rootless monic cubic whose three
roots form a Frobenius orbit has nonzero-square discriminant. The
argument is by explicit differences of the three root equations. -/
namespace Green68CubicDiscriminantSquare

private def cubicDisc {K:Type*} [CommRing K] (b c d:K):K :=
  b^2*c^2-4*c^3-4*b^3*d-27*d^2+18*b*c*d

variable {E K:Type*} [Field E] [Field K]

theorem disc_vandermonde (b c d r s t:E)
    (hrs:r≠s) (hrt:r≠t) (hst:s≠t)
    (hr:r^3+b*r^2+c*r+d=0)
    (hs:s^3+b*s^2+c*s+d=0)
    (ht:t^3+b*t^2+c*t+d=0) :
    cubicDisc b c d=((r-s)*(s-t)*(t-r))^2 := by
  have h1 : (r-s)*(r^2+r*s+s^2+b*(r+s)+c)=0 := by
    linear_combination hr-hs
  have h2 : (r-t)*(r^2+r*t+t^2+b*(r+t)+c)=0 := by
    linear_combination hr-ht
  have h1' := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hrs)
  have h2' := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hrt)
  have h3 : (s-t)*(r+s+t+b)=0 := by
    linear_combination h1'-h2'
  have h3' := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hst)
  have hb : b=-(r+s+t) := by linear_combination h3'
  have hc : c=r*s+s*t+t*r := by
    rw [hb] at h1'
    linear_combination h1'
  have hd : d=-(r*s*t) := by
    rw [hb,hc] at hr
    linear_combination hr
  rw [hb,hc,hd]
  unfold cubicDisc
  ring

theorem cubicDisc_of_cyclic_root (i:K→+*E) (σ:E≃+*E)
    (hfix:∀ a:K,σ (i a)=i a)
    (hdesc:∀ a:E,σ a=a→∃ x:K,i x=a)
    (hord:∀ a:E,σ (σ (σ a))=a)
    (b c d:K) (hno:∀ x:K,x^3+b*x^2+c*x+d≠0)
    (r:E) (hr:r^3+i b*r^2+i c*r+i d=0) :
    cubicDisc b c d≠0 ∧ IsSquare (cubicDisc b c d) := by
  have hn : σ r≠r := by
    intro he
    obtain ⟨x,hx⟩:=hdesc r he
    apply hno x
    apply i.injective
    simp only [map_add,map_mul,map_pow,map_zero,hx]
    exact hr
  have hns : σ r≠σ (σ r) := fun h=>hn (σ.injective h).symm
  have hnt : r≠σ (σ r) := by
    intro he
    apply hn
    have hh:=congrArg σ he
    rw [hord] at hh
    exact hh
  have hs : (σ r)^3+i b*(σ r)^2+i c*σ r+i d=0 := by
    simpa only [map_add,map_mul,map_pow,hfix,map_zero] using congrArg σ hr
  have ht : (σ (σ r))^3+i b*(σ (σ r))^2+i c*σ (σ r)+i d=0 := by
    simpa only [map_add,map_mul,map_pow,hfix,map_zero] using congrArg σ hs
  let δ := (r-σ r)*(σ r-σ (σ r))*(σ (σ r)-r)
  have hδ : σ δ=δ := by
    simp only [δ,map_mul,map_sub,hord]
    ring
  have hδ0 : δ≠0 := mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr (Ne.symm hn)) (sub_ne_zero.mpr hns)) (sub_ne_zero.mpr (Ne.symm hnt))
  obtain ⟨w,hw⟩:=hdesc δ hδ
  have hdisc : i (cubicDisc b c d)=δ^2 := by
    simp only [cubicDisc,map_add,map_sub,map_mul,map_pow,map_ofNat]
    exact disc_vandermonde (i b) (i c) (i d) r (σ r) (σ (σ r)) (Ne.symm hn) hnt hns hr hs ht
  refine ⟨?_,?_⟩
  · intro h
    rw [h,map_zero] at hdisc
    exact (pow_ne_zero 2 hδ0) hdisc.symm
  · refine ⟨w,?_⟩
    apply i.injective
    rw [map_mul,hw,hdisc,pow_two]

end Green68CubicDiscriminantSquare


/- Verified source: Green68CubicDiscriminantFiniteField.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). Explicit finite-field specialization
of the Vandermonde argument. The Frobenius descent proof is adapted
from the previously verified Green68CubicSingularOrbit source. -/
namespace Green68CubicDiscFrob
open Finset Polynomial
variable (p : ℕ) [Fact p.Prime] {E : Type*} [Field E] [Fintype E] [CharP E p]

theorem cubic_frobenius (i : ZMod p →+* E) (hc : Fintype.card E = p^3) :
    ∃ σ : E ≃+* E,
      (∀ a : E, σ (σ (σ a)) = a) ∧
      (∀ a : ZMod p, σ (i a) = i a) ∧
      (∀ a : E, σ a = a → ∃ b : ZMod p, i b = a) := by
  classical
  have hord (x : E) : frobenius E p (frobenius E p (frobenius E p x)) = x := by
    simp only [frobenius_def,←pow_mul]
    rw [show p*p*p=p^3 by ring,←hc,FiniteField.pow_card]
  have hinj : Function.Injective (frobenius E p) := (frobenius E p).injective
  have hsurj : Function.Surjective (frobenius E p) := fun x =>
    ⟨frobenius E p (frobenius E p x),hord x⟩
  let σ : E ≃+* E := RingEquiv.ofBijective (frobenius E p) ⟨hinj,hsurj⟩
  have hσ (a : E) : σ a = a^p := rfl
  have hσi (a : ZMod p) : σ (i a) = i a := by
    rw [hσ,←map_pow,ZMod.pow_card]
  let R := (univ : Finset E).filter fun a=>σ a=a
  let I := (univ : Finset (ZMod p)).image i
  have hI : I.card=p := by
    rw [show I.card=(univ : Finset (ZMod p)).card from card_image_of_injective _ i.injective]
    simp [ZMod.card]
  have hIR : I⊆R := by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,hσi x⟩
  have hR : R.card≤p := by
    let P : E[X] := X^p-X
    have hp1 : 1<p := (Fact.out : p.Prime).one_lt
    have hP : P≠0 := FiniteField.X_pow_card_sub_X_ne_zero E hp1
    have hdeg : P.natDegree=p := FiniteField.X_pow_card_sub_X_natDegree_eq E hp1
    rw [←hdeg]
    apply card_le_degree_of_subset_roots
    intro x hx
    have hx' : x∈R := hx
    have hh := (mem_filter.mp hx').2
    apply (mem_roots hP).mpr
    change P.eval x=0
    simp [P,←hσ,hh]
  have hRI : R=I := eq_of_subset_of_card_le hIR (hR.trans_eq hI.symm) |>.symm
  have hfixed (a:E) (ha:σ a=a) : ∃ b:ZMod p,i b=a := by
    have h : a∈R := mem_filter.mpr ⟨mem_univ _,ha⟩
    rw [hRI] at h
    obtain ⟨b,_,hb⟩:=mem_image.mp h
    exact ⟨b,hb⟩
  exact ⟨σ,hord,hσi,hfixed⟩

end Green68CubicDiscFrob

namespace Green68CubicDiscriminantSquare
open Polynomial
variable {p:ℕ} [Fact p.Prime]

theorem cubicDisc_rootless (b c d:ZMod p)
    (hno:∀ x:ZMod p,x^3+b*x^2+c*x+d≠0) :
    cubicDisc b c d≠0 ∧ IsSquare (cubicDisc b c d) := by
  classical
  let f : Polynomial (ZMod p) := X^3+C b*X^2+C c*X+C d
  have hd : f.natDegree=3 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · unfold f
      apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · apply natDegree_add_le_of_degree_le
          · simp
          · exact (natDegree_C_mul_X_pow_le b 2).trans (by decide)
        · exact (natDegree_C_mul_le c X).trans (by simp)
      · simp
    · simp [f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
  have hf : Irreducible f := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
    intro x hx
    exact hno x (by simpa [f,IsRoot.def] using hx)
  letI : Fact (Irreducible f) := ⟨hf⟩
  let E := AdjoinRoot f
  letI : Field E := inferInstanceAs (Field (AdjoinRoot f))
  letI : Module.Finite (ZMod p) E := Module.Finite.of_basis (AdjoinRoot.powerBasis hf.ne_zero).basis
  letI : Finite E := Module.finite_of_finite (ZMod p)
  letI : Fintype E := Fintype.ofFinite E
  let i : ZMod p→+*E := AdjoinRoot.of f
  letI : CharP E p := charP_of_injective_ringHom i.injective p
  have hfr : Module.finrank (ZMod p) E=3 := by
    rw [(AdjoinRoot.powerBasis hf.ne_zero).finrank]
    exact hd
  have hc : Fintype.card E=p^3 := by
    rw [Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card,hfr]
  obtain ⟨σ,hord,hfix,hdesc⟩ := Green68CubicDiscFrob.cubic_frobenius p i hc
  let r := AdjoinRoot.root f
  have hr : r^3+i b*r^2+i c*r+i d=0 := by
    have he := AdjoinRoot.eval₂_root f
    change f.eval₂ i r=0 at he
    simpa [f] using he
  exact cubicDisc_of_cyclic_root i σ hfix hdesc hord b c d hno r hr

end Green68CubicDiscriminantSquare


/- Verified source: Green68CubicDiscriminantPolynomial.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). Every degree-at-most-six polynomial
that is everywhere nonzero-square-valued over a prime field of
characteristic at least 230 is a square polynomial. In particular,
a rootless monic cubic family of coefficient degrees 1,2,3 has square
discriminant polynomial, not merely square discriminant values. -/
namespace Green68CubicDiscriminantPolynomial
open Finset Polynomial
open Green68PolynomialSquarePeeling Green68CubicDiscriminantSquare
variable {p:ℕ} [Fact p.Prime]

lemma cubicDisc_degree (b c d:Polynomial (ZMod p))
    (hb:b.natDegree≤1) (hc:c.natDegree≤2) (hd:d.natDegree≤3) :
    (cubicDisc b c d).natDegree≤6 := by
  have hmul (P Q:Polynomial (ZMod p)) (i j:ℕ)
      (hP:P.natDegree ≤ i) (hQ:Q.natDegree ≤ j) :
      (P*Q).natDegree ≤ i+j := (natDegree_mul_le).trans (Nat.add_le_add hP hQ)
  have hp2:=natDegree_pow_le_of_le 2 hb
  have hq2:=natDegree_pow_le_of_le 2 hc
  have hc3:=natDegree_pow_le_of_le 3 hc
  have hb3:=natDegree_pow_le_of_le 3 hb
  have hd2:=natDegree_pow_le_of_le 2 hd
  have h4:((4:Polynomial (ZMod p))).natDegree≤0:=by simp
  have h27:((27:Polynomial (ZMod p))).natDegree≤0:=by simp
  have h18:((18:Polynomial (ZMod p))).natDegree≤0:=by simp
  have h1 := hmul (b^2) (c^2) 2 4 (by simpa using hp2) (by simpa using hq2)
  have h2 := hmul 4 (c^3) 0 6 h4 (by simpa using hc3)
  have h3 := hmul (4*b^3) d 3 3 (by simpa using hmul 4 (b^3) 0 3 h4 (by simpa using hb3)) hd
  have h4' := hmul 27 (d^2) 0 6 h27 (by simpa using hd2)
  have h5 := hmul (18*b*c) d 3 3
    (by simpa using hmul (18*b) c 1 2 (by simpa using hmul 18 b 0 1 h18 hb) hc) hd
  unfold cubicDisc
  apply natDegree_add_le_of_degree_le
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (natDegree_sub_le _ _).trans
      apply max_le
      · apply (natDegree_sub_le _ _).trans
        apply max_le
        · simpa using h1
        · simpa using h2
      · simpa using h3
    · simpa using h4'
  · simpa using h5

theorem rootless_cubic_family_square_discriminant (hp:230≤p) (hupper:SquareUpperSix p)
    (b c d:Polynomial (ZMod p)) (hb:b.natDegree≤1) (hc:c.natDegree≤2) (hd:d.natDegree≤3)
    (hno:∀ t x:ZMod p,x^3+b.eval t*x^2+c.eval t*x+d.eval t≠0) :
    IsSquare (cubicDisc b c d) := by
  apply square_polynomial_of_everywhere_square_conditional hp hupper _ (cubicDisc_degree b c d hb hc hd)
  intro t
  simpa [cubicDisc] using
    cubicDisc_rootless (b.eval t) (c.eval t) (d.eval t) (hno t)

end Green68CubicDiscriminantPolynomial


/- Verified source: Green68AnisotropicTernaryDiscriminant.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). Dehomogenize an anisotropic ternary
cubic at the first coordinate 1. Its monic cubic family has a
square discriminant polynomial for prime p>=230. This is a necessary
arithmetic restriction, not the complete norm classification. -/
namespace Green68AnisotropicTernaryDiscriminant
open Finset
variable {K:Type*} [Field K]

private noncomputable def sliceCoeff (H:MvPolynomial (Fin 3) K) (j:ℕ) : Polynomial K :=
  ∑ m ∈ H.support.filter (fun m=>m 2=j),
    Polynomial.C (H.coeff m)*Polynomial.X^(m 1)

lemma support_sum (H:MvPolynomial (Fin 3) K) (hH:H.IsHomogeneous 3)
    (m:Fin 3→₀ℕ) (hm:m∈H.support) : m 0+m 1+m 2=3 := by
  have hd : (∑ j:Fin 3,m j)=3 := by
    rw [←Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
    exact hH (MvPolynomial.mem_support_iff.mp hm)
  simpa [Fin.sum_univ_succ,add_assoc] using hd

lemma slice_degree (H:MvPolynomial (Fin 3) K) (hH:H.IsHomogeneous 3) (j:ℕ):
    (sliceCoeff H j).natDegree≤3-j := by
  classical
  unfold sliceCoeff
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have ⟨hmh,hmj⟩:=mem_filter.mp hm
  have hs:=support_sum H hH m hmh
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma slice_eval (H:MvPolynomial (Fin 3) K) (hH:H.IsHomogeneous 3) (t z:K) :
    MvPolynomial.eval ![1,t,z] H =
      (sliceCoeff H 0).eval t+(sliceCoeff H 1).eval t*z+
      (sliceCoeff H 2).eval t*z^2+(sliceCoeff H 3).eval t*z^3 := by
  classical
  have hfilter (j:ℕ) :
      (∑ m∈H.support, if m 2=j then H.coeff m*t^(m 1)*z^j else 0)=
        (sliceCoeff H j).eval t*z^j := by
    rw [←sum_filter]
    simp only [sliceCoeff,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,sum_mul]
  calc
    _ = ∑ m∈H.support,H.coeff m*t^(m 1)*z^(m 2) := by
      change MvPolynomial.eval₂ (RingHom.id K) ![1,t,z] H=_
      rw [MvPolynomial.eval₂_eq']
      apply sum_congr rfl
      intro m hm
      simp [Fin.prod_univ_succ]
      ring
    _ = ∑ m∈H.support,(
        (if m 2=0 then H.coeff m*t^(m 1)*z^0 else 0)+
        (if m 2=1 then H.coeff m*t^(m 1)*z^1 else 0)+
        (if m 2=2 then H.coeff m*t^(m 1)*z^2 else 0)+
        (if m 2=3 then H.coeff m*t^(m 1)*z^3 else 0)) := by
      apply sum_congr rfl
      intro m hm
      have hs:=support_sum H hH m hm
      have hc:m 2=0∨m 2=1∨m 2=2∨m 2=3:=by omega
      rcases hc with he|he|he|he <;> simp [he]
    _ = _ := by
      simp only [sum_add_distrib]
      rw [hfilter 0,hfilter 1,hfilter 2,hfilter 3]
      simp

lemma axis_eval (H:MvPolynomial (Fin 3) K) (hH:H.IsHomogeneous 3):
    MvPolynomial.eval ![0,0,1] H=(sliceCoeff H 3).eval 0 := by
  classical
  change MvPolynomial.eval₂ (RingHom.id K) ![0,0,1] H=_
  rw [MvPolynomial.eval₂_eq']
  simp only [sliceCoeff,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,sum_filter]
  apply sum_congr rfl
  intro m hm
  have hs:=support_sum H hH m hm
  by_cases he:m 2=3
  · have h0:m 0=0:=by omega
    have h1:m 1=0:=by omega
    simp [Fin.prod_univ_succ,h0,h1,he]
  · have hh:m 0≠0∨m 1≠0:=by omega
    rcases hh with hh|hh <;> simp [Fin.prod_univ_succ,he,hh]

variable {p:ℕ} [Fact p.Prime]

theorem anisotropic_square_discriminant (hp:230≤p)
    (hupper:Green68CubicDiscriminantPolynomial.SquareUpperSix p)
    (H:MvPolynomial (Fin 3) (ZMod p)) (hH:H.IsHomogeneous 3)
    (hani:∀ a:Fin 3→ZMod p,a≠0→MvPolynomial.eval a H≠0) :
    ∃ (A:ZMod p) (b c d:Polynomial (ZMod p)),
      A≠0 ∧ b.natDegree≤1 ∧ c.natDegree≤2 ∧ d.natDegree≤3 ∧
      (∀ t z:ZMod p,MvPolynomial.eval ![1,t,z] H=
        A*(z^3+b.eval t*z^2+c.eval t*z+d.eval t)) ∧
      IsSquare (Green68CubicDiscriminantSquare.cubicDisc b c d) := by
  let A := (sliceCoeff H 3).eval 0
  have hA:A≠0:=by
    rw [show A=(sliceCoeff H 3).eval 0 from rfl,←axis_eval H hH]
    apply hani
    intro h
    have he:=congrArg (fun a:Fin 3→ZMod p=>a 2) h
    simpa using he
  have hp3:(sliceCoeff H 3).natDegree=0:=le_antisymm
    (by simpa using slice_degree H hH 3) (Nat.zero_le _)
  have hconst:(sliceCoeff H 3)=Polynomial.C ((sliceCoeff H 3).coeff 0):=
    Polynomial.eq_C_of_natDegree_eq_zero hp3
  have hP3 (t:ZMod p):(sliceCoeff H 3).eval t=A:=by
    dsimp [A]
    rw [hconst,Polynomial.eval_C,Polynomial.eval_C]
  let b := Polynomial.C A⁻¹*sliceCoeff H 2
  let c := Polynomial.C A⁻¹*sliceCoeff H 1
  let d := Polynomial.C A⁻¹*sliceCoeff H 0
  have hb:b.natDegree≤1:=(Polynomial.natDegree_C_mul_le ..).trans (by simpa using slice_degree H hH 2)
  have hc:c.natDegree≤2:=(Polynomial.natDegree_C_mul_le ..).trans (by simpa using slice_degree H hH 1)
  have hd:d.natDegree≤3:=(Polynomial.natDegree_C_mul_le ..).trans (by simpa using slice_degree H hH 0)
  have he (t z:ZMod p): MvPolynomial.eval ![1,t,z] H=
      A*(z^3+b.eval t*z^2+c.eval t*z+d.eval t) := by
    rw [slice_eval H hH,hP3 t]
    simp only [b,c,d,Polynomial.eval_mul,Polynomial.eval_C]
    field_simp [hA]
    <;> ring
  refine ⟨A,b,c,d,hA,hb,hc,hd,he,?_⟩
  apply Green68CubicDiscriminantPolynomial.rootless_cubic_family_square_discriminant hp hupper b c d hb hc hd
  intro t z hz
  apply hani ![1,t,z]
  · intro h
    have hh:=congrArg (fun a:Fin 3→ZMod p=>a 0) h
    simpa using hh
  · rw [he,hz,mul_zero]

end Green68AnisotropicTernaryDiscriminant


/- Verified source: Green68StepanovDerivative.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Derivative recurrence for the elementary Stepanov point-count approach.
The auxiliary coefficients stay in low polynomial degree even when their
original terms have huge exponents. Credit @eetswa7 with OpenAI Dot agents. -/
namespace Green68StepanovDerivative
open Polynomial
variable {K:Type*} [Field K]

private noncomputable def T (f:Polynomial K) (s i:ℕ) : ℕ→Polynomial K
  | 0 => X^i
  | k+1 => f*(T f s i k).derivative+C ((s:K)-(k:K))*f.derivative*T f s i k

lemma mul_derivative_pow (f:Polynomial K) (n:ℕ) :
    f*(f^n).derivative=C (n:K)*f^n*f.derivative := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow]
    simp [pow_succ,C_eq_natCast]
    ring

theorem derivative_recurrence (f:Polynomial K) (s i k:ℕ) :
    f^k*(derivative^[k]) (X^i*f^s)=f^s*T f s i k := by
  induction k with
  | zero => simp [T,mul_comm]
  | succ k ih =>
    let U:Polynomial K:=(derivative^[k]) (X^i*f^s)
    let V:Polynomial K:=T f s i k
    have hi:f^k*U=f^s*V:=ih
    have hd:=congrArg derivative hi
    rw [derivative_mul,derivative_mul] at hd
    rw [Function.iterate_succ_apply']
    change f^(k+1)*derivative U=f^s*(f*derivative V+C ((s:K)-(k:K))*derivative f*V)
    have h1:f*(derivative (f^k)*U)=C (k:K)*f.derivative*(f^k*U):=by
      rw [←mul_assoc,mul_derivative_pow]
      ring
    have h2:f*(derivative (f^s)*V)=C (s:K)*f.derivative*(f^s*V):=by
      rw [←mul_assoc,mul_derivative_pow]
      ring
    have h3:f*(f^k*derivative U)=f*(derivative (f^s)*V)+f*(f^s*derivative V)-f*(derivative (f^k)*U):=by
      linear_combination f*hd
    rw [h1,h2,hi] at h3
    calc
      _=f*(f^k*derivative U):=by rw [pow_succ];ring
      _=_:=by rw [h3,map_sub];ring

theorem recurrence_degree (f:Polynomial K) (s i k:ℕ) (hf:0<f.natDegree) :
    (T f s i k).natDegree ≤ i+k*(f.natDegree-1) := by
  induction k with
  | zero => simp [T]
  | succ k ih =>
    rw [T]
    rw [Nat.add_mul,one_mul]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · by_cases hT:(T f s i k).natDegree=0
      · rw [derivative_of_natDegree_zero hT,mul_zero,natDegree_zero]
        exact Nat.zero_le _
      · apply (natDegree_mul_le).trans
        have hle:=natDegree_derivative_le (T f s i k)
        omega
    · apply (natDegree_mul_le).trans
      have hd:((C ((s:K)-(k:K)))*f.derivative).natDegree≤f.natDegree-1:=
        (natDegree_C_mul_le ..).trans (natDegree_derivative_le _)
      omega

/- At a nonzero square label a derivative-vanishing constraint may be
checked by evaluating its low-degree recurrence polynomial. -/
theorem evaluated_recurrence (f:Polynomial K) (s i k:ℕ) (x:K)
    (hf:f.eval x≠0) (hs:(f.eval x)^s=1) :
    ((derivative^[k]) (X^i*f^s)).eval x=0 ↔ (T f s i k).eval x=0 := by
  have hh:=congrArg (fun p:Polynomial K=>p.eval x) (derivative_recurrence f s i k)
  simp only [eval_mul,eval_pow,hs,one_mul] at hh
  rw [←hh]
  exact ⟨fun h=>by simp [h],fun h=>(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hf)⟩

end Green68StepanovDerivative

/- Verified source: Green68StepanovKernel6.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Degree-six variant of the verified Stepanov finite linear system count:
1792 unknowns, 1584 coefficient constraints. Credit @eetswa7 with OpenAI
Dot agents. -/
namespace Green68StepanovKernel6
open Finset

private abbrev Input := Fin 2 × Fin 112 × Fin 8
private abbrev Output := Σ k:Fin 11, Fin (119+5*k.val)

theorem input_card : Fintype.card Input=1792 := by
  norm_num [Input,Fintype.card_prod]

theorem output_card : Fintype.card Output=1584 := by
  norm_num [Output,Fintype.card_sigma,Fin.sum_univ_succ]

theorem homogeneous_system_nontrivial (p:ℕ) [Fact p.Prime]
    (M:Output→Input→ZMod p) :
    ∃ c:Input→ZMod p,c≠0 ∧ ∀ q:Output,∑ x:Input,c x*M q x=0 := by
  classical
  let F:(Input→ZMod p)→(Output→ZMod p):=fun a q=>∑ x:Input,a x*M q x
  have hc:Fintype.card (Output→ZMod p)<Fintype.card (Input→ZMod p):=by
    simp only [Fintype.card_fun,ZMod.card,input_card,output_card]
    exact Nat.pow_lt_pow_right (Fact.out:p.Prime).one_lt (by decide)
  obtain ⟨a,b,hn,he⟩:=Fintype.exists_ne_map_eq_of_card_lt F hc
  refine ⟨a-b,sub_ne_zero.mpr hn,?_⟩
  intro q
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun he q)

end Green68StepanovKernel6

/- Verified source: Green68StepanovShiftedSupport.lean; credit @eetswa7 with OpenAI Dot agents. -/
/- Stepanov auxiliary polynomial nonvanishing: block support modulo the
characteristic is preserved under shifts, giving disjoint valuation
classes after multiplication by an odd half-power of a squarefree
polynomial at a simple root. Credit @eetswa7 with OpenAI Dot agents. -/
namespace Green68StepanovShiftedSupport
open Polynomial Finset
variable {K:Type*} [Field K]

/- All exponents of nonzero coefficients have residue below A mod p. -/
private def Blocked (p A:ℕ) (P:Polynomial K):Prop :=
  ∀ n, A≤n%p→P.coeff n=0

lemma blocked_small (p A:ℕ) (P:Polynomial K) (h:P.natDegree<A):
    Blocked p A P := by
  intro n hn
  apply coeff_eq_zero_of_natDegree_lt
  exact h.trans_le (hn.trans (Nat.mod_le n p))

lemma blocked_C_mul (p A:ℕ) (P:Polynomial K) (h:Blocked p A P) (c:K):
    Blocked p A (C c*P) := by
  intro n hn
  rw [coeff_C_mul,h n hn,mul_zero]

lemma blocked_mul_Xp_add_C (p A:ℕ) (P:Polynomial K) (h:Blocked p A P) (c:K) :
    Blocked p A (P*(X^p+C c)) := by
  intro n hn
  rw [mul_add,coeff_add,coeff_mul_X_pow',coeff_mul_C,h n hn,zero_mul,add_zero]
  split_ifs with hp
  · apply h
    have he:(n-p)%p=n%p := by
      conv_rhs => rw [←Nat.sub_add_cancel hp]
      simp
    simpa [he] using hn
  · rfl

lemma blocked_mul_Xp_add_C_pow (p A:ℕ) (P:Polynomial K) (h:Blocked p A P)
    (c:K) (q:ℕ) : Blocked p A (P*(X^p+C c)^q) := by
  induction q with
  | zero => simpa using h
  | succ q ih =>
    rw [pow_succ,←mul_assoc]
    exact blocked_mul_Xp_add_C p A _ ih c

lemma blocked_shifted_monomial (p A:ℕ) [Fact p.Prime] [CharP K p]
    (a c:K) (n:ℕ) (hn:n%p<A) :
    Blocked p A (C c*(X+C a)^n) := by
  apply blocked_C_mul
  rw [add_pow_eq_mul_pow_add_pow_div_char (p:=p)]
  rw [←map_pow]
  apply blocked_mul_Xp_add_C_pow
  apply blocked_small
  exact (natDegree_pow_le_of_le _ (by rw [natDegree_X_add_C])).trans_lt (by simpa using hn)

/- Shifting X↦X+a preserves the allowed exponent residue classes. -/
theorem blocked_comp_shift (p A:ℕ) [Fact p.Prime] [CharP K p]
    (P:Polynomial K) (h:Blocked p A P) (a:K) :
    Blocked p A (P.comp (X+C a)) := by
  classical
  intro n hn
  rw [comp_eq_sum_left,sum_def,finsetSum_coeff]
  apply sum_eq_zero
  intro m hm
  have hm':m%p<A:=by
    by_contra! hbad
    exact (mem_support_iff.mp hm) (h m hbad)
  exact blocked_shifted_monomial p A a (P.coeff m) m hm' n hn

/- At every root, the multiplicity of a nonzero blocked polynomial has
residue class below A modulo the characteristic. -/
theorem blocked_rootMultiplicity (p A:ℕ) [Fact p.Prime] [CharP K p]
    (P:Polynomial K) (h:Blocked p A P) (hP:P≠0) (a:K) :
    P.rootMultiplicity a % p < A := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  let Q:=P.comp (X+C a)
  have hQ:Q≠0:=by
    intro hzero
    exact hP (comp_X_add_C_eq_zero_iff.mp hzero)
  have hB:Blocked p A Q:=blocked_comp_shift p A P h a
  by_contra! hn
  exact (coeff_natTrailingDegree_ne_zero.mpr hQ) (hB _ hn)

lemma rootMultiplicity_pow_aux (P:Polynomial K) (hP:P≠0) (a:K) (s:ℕ):
    (P^s).rootMultiplicity a=s*P.rootMultiplicity a := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hP) hP),ih,Nat.succ_mul]

/- The Stepanov auxiliary polynomial cannot vanish identically when the
two input blocks are not both zero and the multiplicity shifts are disjoint. -/
theorem aux_ne_zero (p A s:ℕ) [Fact p.Prime] [CharP K p]
    (hAs : A ≤ s) (hsp : s + A ≤ p)
    (P0 P1 f:Polynomial K)
    (h0:Blocked p A P0) (h1:Blocked p A P1)
    (h01:P0≠0∨P1≠0)
    (a:K) (hf:f.rootMultiplicity a=1) :
    P0+P1*f^s≠0 := by
  intro hz
  have hf0:f≠0:=by intro h; simp [h] at hf
  have hP1:P1≠0:=by
    intro h
    have hP0:P0=0:=by simpa [h] using hz
    exact h01.elim (fun hh=>hh hP0) (fun hh=>hh h)
  have hprod:P1*f^s≠0:=mul_ne_zero hP1 (pow_ne_zero _ hf0)
  have hP0:P0≠0:=by intro h; apply hprod; simpa [h] using hz
  have eq:P0=C (-1)* (P1*f^s):=by
    rw [C_neg,C_1,neg_mul,one_mul]
    exact eq_neg_of_add_eq_zero_left hz
  have hm:P0.rootMultiplicity a=P1.rootMultiplicity a+s:=by
    rw [eq,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)) hprod),
      rootMultiplicity_C,zero_add,rootMultiplicity_mul hprod,rootMultiplicity_pow_aux f hf0 a s,hf,mul_one]
  have hm0:=blocked_rootMultiplicity p A P0 h0 hP0 a
  have hm1:=blocked_rootMultiplicity p A P1 h1 hP1 a
  have hs:p≠0:=(Fact.out:Nat.Prime p).ne_zero
  have hlt:P1.rootMultiplicity a%p+s<p:=by omega
  have hslt:s<p:=by omega
  rw [hm,Nat.add_mod,Nat.mod_eq_of_lt hslt,Nat.mod_eq_of_lt hlt] at hm0
  omega

end Green68StepanovShiftedSupport

/- Verified source: Green68StepanovBlockCoefficients.lean; credit @eetswa7 with OpenAI Dot agents. -/
/- Stepanov block-polynomial construction. The coefficient array embeds
injectively because the residues i<A are distinct modulo p. Credit
@eetswa7 with OpenAI Dot agents. -/
namespace Green68StepanovBlockCoefficients
open Polynomial Finset Green68StepanovShiftedSupport
variable {K:Type*} [Field K]

private noncomputable def block (p A B:ℕ) (c:Fin A→Fin B→K):Polynomial K :=
  ∑ i : Fin A, ∑ j : Fin B, Polynomial.C (c i j) * Polynomial.X ^ (i.val + p*j.val)

theorem block_blocked (p A B:ℕ) (c:Fin A→Fin B→K) :
    Blocked p A (block p A B c) := by
  classical
  intro n hn
  rw [block,finsetSum_coeff]
  apply sum_eq_zero
  intro i hi
  rw [finsetSum_coeff]
  apply sum_eq_zero
  intro j hj
  rw [coeff_C_mul,coeff_X_pow]
  by_cases he:i.val+p*j.val=n
  · rw [←he,Nat.add_mul_mod_self_left] at hn
    exact False.elim ((not_lt_of_ge hn) ((Nat.mod_le i.val p).trans_lt i.isLt))
  · simp [Ne.symm he]

lemma index_injective (p A B:ℕ) (hp:0<p) (hA:A≤p)
    (i i':Fin A) (j j':Fin B) (h:i.val+p*j.val=i'.val+p*j'.val):
    i=i'∧j=j' := by
  have hi:i.val<p:=i.isLt.trans_le hA
  have hi':i'.val<p:=i'.isLt.trans_le hA
  have hm:=congrArg (fun n:ℕ=>n%p) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hi'] at hm
  have hie:i=i':=Fin.ext hm
  subst i'
  have hj:p*j.val=p*j'.val:=Nat.add_left_cancel h
  exact ⟨rfl,Fin.ext (Nat.eq_of_mul_eq_mul_left hp hj)⟩

theorem block_coeff (p A B:ℕ) (hp:0<p) (hA:A≤p)
    (c:Fin A→Fin B→K) (i:Fin A) (j:Fin B) :
    (block p A B c).coeff (i.val+p*j.val)=c i j := by
  classical
  rw [block,finsetSum_coeff]
  rw [sum_eq_single i]
  · rw [finsetSum_coeff,sum_eq_single j]
    · simp only [coeff_C_mul,coeff_X_pow,ite_true,mul_one]
    · intro j' hj' hne
      rw [coeff_C_mul,coeff_X_pow,if_neg]
      · simp
      · intro he
        exact hne (index_injective p A B hp hA i i j' j he.symm).2
    · simp
  · intro i' hi' hne
    rw [finsetSum_coeff]
    apply sum_eq_zero
    intro j' hj'
    rw [coeff_C_mul,coeff_X_pow,if_neg]
    · simp
    · intro he
      exact hne (index_injective p A B hp hA i' i j' j he.symm).1
  · simp

theorem block_injective (p A B:ℕ) (hp:0<p) (hA:A≤p):
    Function.Injective (block (K:=K) p A B) := by
  intro c d he
  funext i j
  have hc:=congrArg (fun P:Polynomial K=>P.coeff (i.val+p*j.val)) he
  simpa [block_coeff p A B hp hA] using hc

end Green68StepanovBlockCoefficients

/- Verified source: Green68StepanovSquarefreeNonzero.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Connect the verified Stepanov shifted-support nonvanishing lemma to
a squarefree polynomial over a prime field, by passing to its algebraic
closure and using a simple root. Credit @eetswa7 with OpenAI Dot agents. -/
namespace Green68StepanovSquarefreeNonzero
open Polynomial Green68StepanovShiftedSupport
variable {K L:Type*} [Field K] [Field L]

lemma blocked_map (p A:ℕ) (P:Polynomial K) (h:Blocked p A P) (g:K→+*L):
    Blocked p A (P.map g) := by
  intro n hn
  rw [coeff_map,h n hn,map_zero]

theorem aux_ne_zero_squarefree (p A s:ℕ) [Fact p.Prime]
    (hAs : A ≤ s) (hsp : s + A ≤ p)
    (P0 P1 f:Polynomial (ZMod p))
    (h0:Blocked p A P0) (h1:Blocked p A P1)
    (h01:P0≠0∨P1≠0)
    (hfp:0<f.natDegree) (hsf:Squarefree f) :
    P0+P1*f^s≠0 := by
  let L:=AlgebraicClosure (ZMod p)
  let g:ZMod p→+*L:=algebraMap _ _
  have hg:Function.Injective g:=g.injective
  have hdegree:(f.map g).degree≠0:=by
    rw [degree_map_eq_of_injective hg]
    exact ne_of_gt (natDegree_pos_iff_degree_pos.mp hfp)
  obtain ⟨a,ha⟩:=IsAlgClosed.exists_root (f.map g) hdegree
  have hf: f≠0:=by intro h; simp [h] at hfp
  have hsep:(f.map g).Separable :=
    (PerfectField.separable_iff_squarefree.mpr hsf).map
  have hm:(f.map g).rootMultiplicity a=1:=by
    apply le_antisymm (rootMultiplicity_le_one_of_separable hsep a)
    exact (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff hg).mpr hf)).mpr ha
  have h01':P0.map g≠0∨P1.map g≠0:=h01.imp
    (Polynomial.map_ne_zero_iff hg).mpr (Polynomial.map_ne_zero_iff hg).mpr
  have haux:=aux_ne_zero p A s hAs hsp (P0.map g) (P1.map g) (f.map g)
    (blocked_map p A P0 h0 g) (blocked_map p A P1 h1 g) h01' a hm
  intro h
  apply haux
  simpa using congrArg (Polynomial.map g) h

end Green68StepanovSquarefreeNonzero

/- Verified source: Green68StepanovAuxiliaryConstruction6.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Elementary weak Stepanov estimate for squarefree polynomials of degree
at most six: the finite homogeneous system has a nonzero auxiliary
polynomial Ψ of degree at most 10p+108, with its first eleven derivatives
vanishing at every nonzero-square label. All constants are explicit.
Credit @eetswa7 with OpenAI Dot agents. -/
namespace Green68StepanovAuxiliaryConstruction6
open Polynomial Finset
open Green68StepanovDerivative Green68StepanovKernel6
open Green68StepanovBlockCoefficients Green68StepanovSquarefreeNonzero
open Green68StepanovShiftedSupport
variable (p:ℕ) [Fact p.Prime]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private def halfExp : ℕ := (p-1)/2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private noncomputable def auxiliary (f:Polynomial (ZMod p)) (c:Input→ZMod p) :
    Polynomial (ZMod p) :=
  block p 112 8 (fun i j=>c (0,i,j))+
    block p 112 8 (fun i j=>c (1,i,j))*f^(halfExp p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private noncomputable def constraint (f:Polynomial (ZMod p)) (c:Input→ZMod p) (k:ℕ):
    Polynomial (ZMod p) :=
  ∑ x:Input,C (c x)*(X^x.2.2.val*T f (x.1.val*halfExp p) x.2.1.val k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block_degree (c:Fin 112→Fin 8→ZMod p) :
    (block p 112 8 c).natDegree≤111+7*p := by
  classical
  unfold block
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le ..).trans
  rw [natDegree_X_pow]
  have hj' := Nat.mul_le_mul_left p (show j.val≤7 by omega)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem auxiliary_degree (f:Polynomial (ZMod p)) (c:Input→ZMod p)
    (hf:f.natDegree≤6) :
    (auxiliary p f c).natDegree≤10*p+108 := by
  unfold auxiliary
  have hp0:0<p:=(Fact.out:Nat.Prime p).pos
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact (block_degree p _).trans (by omega)
  · apply (natDegree_mul_le).trans
    have h1:=block_degree p (fun i j=>c (1,i,j))
    have h2:=natDegree_pow_le_of_le (halfExp p) hf
    unfold halfExp at h2 ⊢
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem auxiliary_nonzero (hp:230≤p) (f:Polynomial (ZMod p))
    (c:Input→ZMod p) (hc:c≠0)
    (hf:0<f.natDegree) (hsf:Squarefree f) :
    auxiliary p f c≠0 := by
  let P0:=block p 112 8 (fun i j=>c (0,i,j))
  let P1:=block p 112 8 (fun i j=>c (1,i,j))
  have h01:P0≠0∨P1≠0:=by
    by_contra! h
    apply hc
    funext x
    rcases x with ⟨s,i,j⟩
    fin_cases s
    · have he:=block_coeff p 112 8 (by omega) (by omega) (fun i j=>c (0,i,j)) i j
      change P0.coeff (i.val+p*j.val)=c (0,i,j) at he
      rw [h.1,coeff_zero] at he
      exact he.symm
    · have he:=block_coeff p 112 8 (by omega) (by omega) (fun i j=>c (1,i,j)) i j
      change P1.coeff (i.val+p*j.val)=c (1,i,j) at he
      rw [h.2,coeff_zero] at he
      exact he.symm
  exact aux_ne_zero_squarefree p 112 (halfExp p) (by unfold halfExp;omega)
    (by unfold halfExp;omega) P0 P1 f
    (block_blocked p 112 8 _) (block_blocked p 112 8 _) h01 hf hsf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem constraint_degree (f:Polynomial (ZMod p)) (c:Input→ZMod p) (k:ℕ)
    (hpos:0<f.natDegree) (hdeg:f.natDegree≤6) :
    (constraint p f c k).natDegree≤118+5*k := by
  classical
  unfold constraint
  apply natDegree_sum_le_of_forall_le
  intro x hx
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_mul_le).trans
  rw [natDegree_X_pow]
  have hd:=recurrence_degree f (x.1.val*halfExp p) x.2.1.val k hpos
  have hm:=Nat.mul_le_mul_left k (show f.natDegree-1≤5 by omega)
  have hi:=x.2.1.isLt
  have hj:=x.2.2.isLt
  omega

/- The 1584 scalar equations make eleven complete recurrence-constraint
polynomials vanish, because higher coefficients vanish by degree. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem exists_constraint_kernel (f:Polynomial (ZMod p))
    (hpos:0<f.natDegree) (hdeg:f.natDegree≤6) :
    ∃ c:Input→ZMod p,c≠0 ∧ ∀ k:ℕ,k<11→constraint p f c k=0 := by
  classical
  let M:Output→Input→ZMod p:=fun q x=>
    (X^x.2.2.val*T f (x.1.val*halfExp p) x.2.1.val q.1.val).coeff q.2.val
  obtain ⟨c,hc,hker⟩:=homogeneous_system_nontrivial p M
  refine ⟨c,hc,?_⟩
  intro k hk
  ext m
  rw [coeff_zero]
  by_cases hm:m<119+5*k
  · rw [constraint,finsetSum_coeff]
    simp only [coeff_C_mul]
    exact hker ⟨⟨k,hk⟩,⟨m,hm⟩⟩
  · exact coeff_eq_zero_of_natDegree_lt ((constraint_degree p f c k hpos hdeg).trans_lt (by omega))

/- Expand the auxiliary in the same finite input index used by the kernel. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem auxiliary_sum (f:Polynomial (ZMod p)) (c:Input→ZMod p) :
    auxiliary p f c=
      ∑ x:Input,C (c x)*X^(x.2.1.val+p*x.2.2.val)*f^(x.1.val*halfExp p) := by
  classical
  simp [auxiliary,block,Fintype.sum_prod_type,Fin.sum_univ_two,Finset.sum_mul]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
lemma iter_derivative_sum {ι:Type*} (m:ℕ) (s:Finset ι) (F:ι→Polynomial (ZMod p)) :
    (derivative^[m]) (∑ i∈s,F i)=∑ i∈s,(derivative^[m]) (F i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,map_sum]
    apply sum_congr rfl
    intro i hi
    rw [Function.iterate_succ_apply']

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
lemma iter_derivative_factor (m:ℕ) (G F:Polynomial (ZMod p)) (hG:G.derivative=0) :
    (derivative^[m]) (G*F)=G*(derivative^[m]) F := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,derivative_mul,hG,zero_mul,zero_add,
      Function.iterate_succ_apply']

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
lemma derivative_constant_factor (a:ZMod p) (j:ℕ) :
    (C a*X^(p*j)).derivative=0 := by
  rw [derivative_mul,derivative_C,zero_mul,zero_add,derivative_pow]
  have hz:(p:ZMod p)=0:=CharP.cast_eq_zero (ZMod p) p
  simp [Nat.cast_mul,hz]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
lemma pow_p (t:ZMod p) : t^p=t := by
  by_cases ht:t=0
  · simp [ht,(Fact.out:Nat.Prime p).ne_zero]
  · have hp:(p-1)+1=p:=by have hp0:0<p:=(Fact.out:Nat.Prime p).pos;omega
    calc
      t^p=t^((p-1)+1):=congrArg (fun n:ℕ=>t^n) hp.symm
      _=t:=by rw [pow_succ,ZMod.pow_card_sub_one_eq_one ht,one_mul]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
lemma square_half_power (hp:230≤p) (a:ZMod p) (ha:a≠0) (hs:IsSquare a):
    a^(halfExp p)=1 := by
  obtain ⟨y,hy⟩:=hs
  have hy0:y≠0:=by intro h; apply ha; simp [hy,h]
  have hodd:Odd p:=(Fact.out:Nat.Prime p).odd_of_ne_two (by omega)
  obtain ⟨q,hq⟩:=hodd
  have hpn:2*halfExp p=p-1:=by unfold halfExp;omega
  rw [hy,←sq,←pow_mul,hpn,ZMod.pow_card_sub_one_eq_one hy0]

/- Evaluate the complete auxiliary derivative against f(t)^k. On a square
label its p-th-power factors reduce to ordinary powers, giving exactly the
constraint polynomial evaluation. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem weighted_derivative_eval (f:Polynomial (ZMod p)) (c:Input→ZMod p)
    (k:ℕ) (t:ZMod p) (hs:(f.eval t)^(halfExp p)=1) :
    (f.eval t)^k*((derivative^[k]) (auxiliary p f c)).eval t=
      (constraint p f c k).eval t := by
  classical
  rw [auxiliary_sum,iter_derivative_sum,eval_finsetSum,mul_sum,constraint,eval_finsetSum]
  apply sum_congr rfl
  intro x hx
  let i:=x.2.1.val
  let j:=x.2.2.val
  let s:=x.1.val*halfExp p
  have he:(C (c x)*X^(i+p*j)*f^s:Polynomial (ZMod p))=
      (C (c x)*X^(p*j))*(X^i*f^s):=by rw [pow_add];ring
  change (f.eval t)^k*((derivative^[k]) (C (c x)*X^(i+p*j)*f^s)).eval t=
    (C (c x)*(X^j*T f s i k)).eval t
  rw [he,iter_derivative_factor p k _ _ (derivative_constant_factor p (c x) j)]
  have hpj:t^(p*j)=t^j:=by rw [pow_mul,pow_p]
  have hfs:(f.eval t)^s=1:=by dsimp [s]; rw [mul_comm,pow_mul,hs,one_pow]
  have hrec:=congrArg (fun Q:Polynomial (ZMod p)=>Q.eval t)
    (derivative_recurrence f s i k)
  simp only [eval_mul,eval_pow,hfs,one_mul] at hrec
  simp only [eval_mul,eval_C,eval_pow,eval_X,hpj]
  rw [←hrec]
  ring

/- The complete Stepanov auxiliary exists, nonzero, with eleven vanishing
derivatives at all nonzero-square labels. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem exists_auxiliary (hp:230≤p) (f:Polynomial (ZMod p))
    (hpos:0<f.natDegree) (hdeg:f.natDegree≤6) (hsf:Squarefree f) :
    ∃ Ψ:Polynomial (ZMod p),Ψ≠0 ∧ Ψ.natDegree≤10*p+108 ∧
      ∀ t:ZMod p,f.eval t≠0→IsSquare (f.eval t)→
        ∀ k:ℕ,k<11→((derivative^[k]) Ψ).eval t=0 := by
  obtain ⟨c,hc,hker⟩:=exists_constraint_kernel p f hpos hdeg
  refine ⟨auxiliary p f c,auxiliary_nonzero p hp f c hc hpos hsf,auxiliary_degree p f c hdeg,?_⟩
  intro t ht hs k hk
  have hpow:=square_half_power p hp (f.eval t) ht hs
  have he:=weighted_derivative_eval p f c k t hpow
  rw [hker k hk,eval_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ht)

end Green68StepanovAuxiliaryConstruction6

/- Verified source: Green68StepanovSquareLabelBound6.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- A self-contained weak quadratic-character estimate for nonconstant
squarefree polynomials of degree at most six over prime fields. The
auxiliary construction gives eleven-fold roots at the nonzero-square
labels, and the degree bound supplies the exact inequality.
Credit @eetswa7 with OpenAI Dot agents. -/
namespace Green68StepanovSquareLabelBound6
open Polynomial Finset
open Green68StepanovAuxiliaryConstruction6
variable (p:ℕ) [Fact p.Prime]

private noncomputable def nonzeroSquareLabels (f:Polynomial (ZMod p)):Finset (ZMod p) :=
  univ.filter fun t=>f.eval t≠0 ∧ IsSquare (f.eval t)

/- Explicit weak Stepanov estimate, uniform for nonconstant squarefree
polynomials of degree at most six. -/
theorem stepanov_square_labels_upper (hp:230≤p) (f:Polynomial (ZMod p))
    (hpos:0<f.natDegree) (hdeg:f.natDegree≤6) (hsf:Squarefree f) :
    11*(nonzeroSquareLabels p f).card≤10*p+108 := by
  classical
  obtain ⟨Ψ,hΨ,hΨdeg,hderiv⟩:=exists_auxiliary p hp f hpos hdeg hsf
  let S:=nonzeroSquareLabels p f
  have hmult(t:ZMod p)(ht:t∈S):11≤Ψ.rootMultiplicity t := by
    have ht':f.eval t≠0 ∧ IsSquare (f.eval t):=(mem_filter.mp ht).2
    have hm:10<Ψ.rootMultiplicity t:=by
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hΨ
      · intro m hm
        exact hderiv t ht'.1 ht'.2 m (by omega)
      · intro m hm hm0
        rw [mem_nonZeroDivisors_iff_ne_zero]
        intro hcast
        have hd:= (ZMod.natCast_eq_zero_iff m p).mp hcast
        have hle:=Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd
        omega
    omega
  calc
    11*(nonzeroSquareLabels p f).card=
        ∑ _t∈S,11:=by simp [S,mul_comm]
    _≤∑ t∈S,Ψ.rootMultiplicity t:=sum_le_sum (fun t ht=>hmult t ht)
    _≤∑ t:ZMod p,Ψ.rootMultiplicity t:=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
    _=Ψ.roots.card:=by
      simp only [←count_roots]
      exact Multiset.sum_count_eq_card (fun _ _=>mem_univ _)
    _≤Ψ.natDegree:=card_roots' Ψ
    _≤10*p+108:=hΨdeg

end Green68StepanovSquareLabelBound6

/- Verified source: Green68AnisotropicDiscriminantIntegration.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). Direct integration of the verified
degree-six Stepanov estimate and the verified anisotropic chart theorem. -/
namespace Green68CubicDiscriminantPolynomial

theorem squareUpperSix_of_stepanov (p:ℕ) [Fact p.Prime] (hp:230≤p) :
    SquareUpperSix p := by
  intro f hf hdeg hsf
  simpa [Green68StepanovSquareLabelBound6.nonzeroSquareLabels] using
    Green68StepanovSquareLabelBound6.stepanov_square_labels_upper p hp f hf hdeg hsf

end Green68CubicDiscriminantPolynomial

namespace Green68AnisotropicTernaryDiscriminant

theorem anisotropic_square_discriminant_full {p:ℕ} [Fact p.Prime] (hp:230≤p)
    (H:MvPolynomial (Fin 3) (ZMod p)) (hH:H.IsHomogeneous 3)
    (hani:∀ a:Fin 3→ZMod p,a≠0→MvPolynomial.eval a H≠0) :
    ∃ (A:ZMod p) (b c d:Polynomial (ZMod p)),
      A≠0 ∧ b.natDegree≤1 ∧ c.natDegree≤2 ∧ d.natDegree≤3 ∧
      (∀ t z:ZMod p,MvPolynomial.eval ![1,t,z] H=
        A*(z^3+b.eval t*z^2+c.eval t*z+d.eval t)) ∧
      IsSquare (Green68CubicDiscriminantSquare.cubicDisc b c d) :=
  anisotropic_square_discriminant hp (Green68CubicDiscriminantPolynomial.squareUpperSix_of_stepanov p hp) H hH hani

end Green68AnisotropicTernaryDiscriminant

/- Verified source: Green68ConjugateRatioNorm.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI-assisted). Conjugate Möbius ratios in a quadratic field,
and elementary cube avoidance for conjugate Cardano resolvents. -/
namespace Green68ConjugateRatioNorm

variable {K E : Type*} [Field K] [Field E]
variable (i : K →+* E) (σ : E ≃+* E)
variable (hfix : ∀ t : K, σ (i t) = i t)
variable (hinv : ∀ x : E, σ (σ x) = x)
variable (hfixed : ∀ x : E, σ x = x → ∃ t : K, i t = x)

private def ratio (a b : E) (t : K) : E := (i t-a)/(i t-b)

include hfix in
theorem denom_ne (a : E) (ha : σ a ≠ a) (t : K) : i t - a ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  apply ha
  rw [←he, hfix t]

include hinv in
theorem sigma_ne (a : E) (ha : σ a ≠ a) : σ (σ a) ≠ σ a := by
  rw [hinv a]
  exact Ne.symm ha

include hfix hinv in
theorem ratio_norm (a : E) (ha : σ a ≠ a) (t : K) :
    ratio i a (σ a) t * σ (ratio i a (σ a) t) = 1 := by
  have h1 := denom_ne i σ hfix a ha t
  have h2 := denom_ne i σ hfix (σ a) (sigma_ne σ hinv a ha) t
  simp only [ratio, map_div₀, map_sub, hfix, hinv]
  field_simp

include hfix hinv in
theorem ratio_ne_one (a : E) (ha : σ a ≠ a) (t : K) :
    ratio i a (σ a) t ≠ 1 := by
  intro h
  have h2 := denom_ne i σ hfix (σ a) (sigma_ne σ hinv a ha) t
  unfold ratio at h
  have he := (div_eq_iff h2).mp h
  apply ha
  linear_combination he

include hfix hinv in
theorem ratio_injective (a : E) (ha : σ a ≠ a) :
    Function.Injective (ratio i a (σ a)) := by
  intro x y h
  have hx := denom_ne i σ hfix (σ a) (sigma_ne σ hinv a ha) x
  have hy := denom_ne i σ hfix (σ a) (sigma_ne σ hinv a ha) y
  have he : (i x - a)*(i y - σ a)=(i y-a)*(i x-σ a) := by
    apply (div_eq_div_iff hx hy).mp
    exact h
  have he' : (i x-i y)*(σ a-a)=0 := by linear_combination -he
  exact i.injective (sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_right (sub_ne_zero.mpr ha)))

include hfix hinv hfixed in
theorem ratio_surjective_norm_one (a r : E) (ha : σ a ≠ a)
    (hn : r * σ r = 1) (hr : r ≠ 1) :
    ∃ t : K, ratio i a (σ a) t = r := by
  have hr0 : r ≠ 0 := by intro h; rw [h,zero_mul] at hn; exact zero_ne_one hn
  have hs : σ r = r⁻¹ := by
    apply mul_right_cancel₀ hr0
    rw [inv_mul_cancel₀ hr0]
    simpa [mul_comm] using hn
  let x : E := (r*σ a-a)/(r-1)
  have hxr : x*(r-1)=r*σ a-a := by
    dsimp [x]
    field_simp
  have hxf : σ x = x := by
    apply (mul_right_cancel₀ (sub_ne_zero.mpr hr))
    have hh := congrArg σ hxr
    simp only [map_mul,map_sub,map_one,hinv,hs] at hh
    field_simp [hr0] at hh
    linear_combination -hh - hxr
  obtain ⟨t,ht⟩ := hfixed x hxf
  have ht' := denom_ne i σ hfix (σ a) (sigma_ne σ hinv a ha) t
  refine ⟨t,?_⟩
  apply (div_eq_iff ht').mpr
  rw [ht]
  linear_combination -hxr

theorem norm_one_mul (x y : E) (hx : x * σ x = 1) (hy : y * σ y = 1) :
    (x*y)*σ (x*y) = 1 := by
  rw [map_mul,show x*y*(σ x*σ y)=(x*σ x)*(y*σ y) by ring,hx,hy,mul_one]

theorem norm_one_pow (x : E) (hx : x*σ x=1) (n : ℕ) :
    x^n*σ (x^n)=1 := by
  rw [map_pow,←mul_pow,hx,one_pow]

include hinv in
/- In Frobenius-conjugation case p ≡ 2 mod 3, for every nonzero α there
is a norm-one r ≠ 1 making αr a cube, provided the unit circle has a
nontrivial cube. This is the only finite-field group input required. -/
theorem cube_norm_coset (p n : ℕ) (hp : p=3*n+2)
    (hfrob : ∀ x : E, σ x = x^p)
    (hnontriv : ∃ q : E, q*σ q=1 ∧ q^3≠1)
    (α : E) (hα : α≠0) :
    ∃ r : E, r*σ r=1 ∧ r≠1 ∧ ∃ u : E, u^3=α*r := by
  let r0 := α / σ α
  have hsα : σ α≠0 := (map_ne_zero σ).2 hα
  have hn0 : r0*σ r0=1 := by
    simp only [r0,map_div₀,hinv]
    field_simp
  have hcube : (α^n)⁻¹ ^ 3 = α*r0 := by
    dsimp [r0]
    rw [hfrob α,hp,pow_add,pow_mul]
    field_simp
    ring
  by_cases h0 : r0 = 1
  · obtain ⟨q,hq,hq1⟩:=hnontriv
    refine ⟨q^3,norm_one_pow σ q hq 3,hq1,(α^n)⁻¹*q,?_⟩
    rw [h0,mul_one] at hcube
    rw [mul_pow,hcube]
  · exact ⟨r0,hn0,h0,(α^n)⁻¹,hcube⟩

include hfix hinv hfixed in
theorem conjugate_mixed_cube (p n : ℕ) (hp : p=3*n+2)
    (hfrob : ∀ x : E, σ x = x^p)
    (hnontriv : ∃ q : E, q*σ q=1 ∧ q^3≠1)
    (α a : E) (hα : α≠0) (ha : σ a≠a) :
    ∃ t : K, ∃ u : E, u^3 = α*(i t-a)*(i t-σ a)^2 ∧ u≠0 := by
  obtain ⟨r,hn,hr,v,hv⟩:=cube_norm_coset σ hinv p n hp hfrob hnontriv α hα
  obtain ⟨t,ht⟩:=ratio_surjective_norm_one i σ hfix hinv hfixed a r ha hn hr
  have h1:=denom_ne i σ hfix a ha t
  have h2:=denom_ne i σ hfix (σ a) (sigma_ne σ hinv a ha) t
  refine ⟨t,v*(i t-σ a),?_,?_⟩
  · rw [mul_pow,hv,←ht]
    unfold ratio
    field_simp
  · intro h
    have hv0 := (mul_eq_zero.mp h).resolve_right h2
    rw [hv0,zero_pow (by decide : 3≠0)] at hv
    exact (mul_ne_zero hα (by intro he;rw [he,zero_mul] at hn;exact zero_ne_one hn)) hv.symm

end Green68ConjugateRatioNorm

/- Verified source: Green68NormOneFinite.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI-assisted). Explicit finite-field specialization of
the conjugate-ratio/cube argument, plus irreducible cubic rootlessness
under a quadratic extension. -/
namespace Green68NormOneFinite
open Finset Polynomial

variable (K E : Type*) [Field K] [Field E] [Algebra K E]
  [Fintype K] [Fintype E] [FiniteDimensional K E]

private noncomputable def sigma : E ≃+* E :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic K E).toRingEquiv

theorem sigma_apply (x:E) : sigma K E x = x ^ Fintype.card K := rfl

theorem sigma_fixes (x:K) : sigma K E (algebraMap K E x) = algebraMap K E x :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic K E).commutes x

theorem sigma_invol (hdeg:Module.finrank K E=2) (x:E) :
    sigma K E (sigma K E x)=x := by
  have hc : Fintype.card E = Fintype.card K ^ 2 := by
    rw [Module.card_eq_pow_finrank (K:=K) (V:=E),hdeg]
  rw [sigma_apply,sigma_apply,←pow_mul,←pow_two,←hc]
  exact FiniteField.pow_card x

theorem sigma_fixed (x:E) (hx:sigma K E x=x) :
    ∃ t:K, algebraMap K E t=x := by
  classical
  let f : Polynomial E := X^(Fintype.card K)-X
  have hf:f≠0:=FiniteField.X_pow_card_sub_X_ne_zero E Fintype.one_lt_card
  have hfd:f.natDegree=Fintype.card K :=
    FiniteField.X_pow_card_sub_X_natDegree_eq E Fintype.one_lt_card
  let S : Finset E := univ.image (algebraMap K E)
  have hcard:S.card=Fintype.card K:=by
    simp [S,card_image_of_injective _ (algebraMap K E).injective]
  have hroots : ∀ y ∈ S, y ∈ f.roots := by
    intro y hy
    obtain ⟨t,_,rfl⟩:=mem_image.mp hy
    apply (mem_roots hf).mpr
    rw [IsRoot.def,show f=X^(Fintype.card K)-X by rfl]
    simp [←map_pow,FiniteField.pow_card]
  have hxroot:x∈f.roots:=by
    apply (mem_roots hf).mpr
    have h:=hx
    rw [sigma_apply] at h
    simpa [f,IsRoot.def,h]
  by_contra! hnot
  have hxn:x∉S:=by
    intro h
    obtain ⟨t,_,ht⟩:=mem_image.mp h
    exact hnot t ht
  have hsub:(insert x S).val⊆f.roots:=by
    intro y hy
    change y∈insert x S at hy
    exact (mem_insert.mp hy).elim (fun h=>h▸hxroot) (hroots y)
  have hh:=card_le_degree_of_subset_roots hsub
  rw [card_insert_of_notMem hxn,hcard,hfd] at hh
  omega

theorem nonfixed_exists (hdeg:Module.finrank K E=2) (hp:3<Fintype.card K) :
    ∃ a:E, sigma K E a≠a := by
  classical
  by_contra! h
  let f : Polynomial E := X^(Fintype.card K)-X
  have hf:f≠0:=FiniteField.X_pow_card_sub_X_ne_zero E Fintype.one_lt_card
  have hfd:f.natDegree=Fintype.card K:=
    FiniteField.X_pow_card_sub_X_natDegree_eq E Fintype.one_lt_card
  have hsub:(univ:Finset E).val⊆f.roots:=by
    intro x hx
    apply (mem_roots hf).mpr
    have hh:=h x
    rw [sigma_apply] at hh
    simpa [f,IsRoot.def,hh]
  have hcard:=card_le_degree_of_subset_roots hsub
  rw [show (univ:Finset E).card=Fintype.card E by simp,
    hfd,Module.card_eq_pow_finrank (K:=K) (V:=E),hdeg] at hcard
  nlinarith

theorem norm_one_noncube_identity (hdeg:Module.finrank K E=2) (hp:3<Fintype.card K) :
    ∃ q:E, q*sigma K E q=1 ∧ q^3≠1 := by
  classical
  obtain ⟨a,ha⟩:=nonfixed_exists K E hdeg hp
  let i := algebraMap K E
  let σ := sigma K E
  let S : Finset E := univ.image (Green68ConjugateRatioNorm.ratio i a (σ a))
  have hcard:S.card=Fintype.card K:=by
    dsimp only [S]
    rw [card_image_of_injective _ (Green68ConjugateRatioNorm.ratio_injective i σ
      (sigma_fixes K E) (sigma_invol K E hdeg) a ha),card_univ]
  by_contra! h
  let f : Polynomial E := X^3-C 1
  have hf:f≠0:=X_pow_sub_C_ne_zero (by decide : 0<3) 1
  have hs:S.val⊆f.roots:=by
    intro x hx
    change x∈S at hx
    obtain ⟨t,_,rfl⟩:=mem_image.mp hx
    have hn:=Green68ConjugateRatioNorm.ratio_norm i σ
      (sigma_fixes K E) (sigma_invol K E hdeg) a ha t
    apply (mem_roots hf).mpr
    simp [f,IsRoot.def,h _ hn]
  have hc:=card_le_degree_of_subset_roots hs
  rw [hcard,show f.natDegree=3 from natDegree_X_pow_sub_C] at hc
  omega

theorem conjugate_mixed_cube_finite (hdeg:Module.finrank K E=2) (hp:3<Fintype.card K)
    (n:ℕ) (hmod:Fintype.card K=3*n+2)
    (α a:E) (hα:α≠0) (ha:sigma K E a≠a) :
    ∃ t:K, ∃ u:E, u^3=α*(algebraMap K E t-a)*(algebraMap K E t-sigma K E a)^2 ∧ u≠0 :=
  Green68ConjugateRatioNorm.conjugate_mixed_cube (algebraMap K E) (sigma K E)
    (sigma_fixes K E) (sigma_invol K E hdeg) (sigma_fixed K E)
    (Fintype.card K) n hmod (sigma_apply K E)
    (norm_one_noncube_identity K E hdeg hp) α a hα ha

theorem rootless_cubic_quadratic_extension (hdeg:Module.finrank K E=2)
    (f:Polynomial K) (hfd:f.natDegree=3)
    (hn:∀ t:K,¬f.IsRoot t) : ∀ x:E, f.aeval x≠0 := by
  intro x hx
  have hir:Irreducible f:= irreducible_of_degree_le_three_of_not_isRoot
    (by simp [hfd]) hn
  have he := minpoly.Irreducible.eq_minpoly hir hx
  have hmin:(minpoly K x).natDegree=3:=by
    calc
      _ = (C f.leadingCoeff * minpoly K x).natDegree :=
        (natDegree_C_mul (leadingCoeff_ne_zero.mpr hir.ne_zero)).symm
      _ = f.natDegree := congrArg natDegree he.symm
      _ = 3 := hfd
  have hle := minpoly.natDegree_le (A:=K) x
  rw [hmin,hdeg] at hle
  omega

end Green68NormOneFinite

/- Verified source: Green68CubicResidualClassification.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). Elementary low-degree
non-squarefree polynomial classification. A nonzero polynomial of
degree at most three that is not squarefree is either a scalar cube
of a linear factor, has a simple base-field root, or is a scalar
square of a linear factor, which takes a nonzero cube value. -/
namespace Green68CubicResidualClassification
open Polynomial
variable {K:Type*} [Field K]

lemma linear_factor (f:Polynomial K) (hf:f.natDegree=1) :
    ∃ a r:K,a≠0 ∧ f=C a*(X-C r) := by
  obtain ⟨a,b,he⟩:=exists_eq_X_add_C_of_natDegree_le_one hf.le
  have ha:a≠0:=by intro hz;rw [he,hz,C_0,zero_mul,zero_add,natDegree_C] at hf;omega
  refine ⟨a,-b/a,ha,?_⟩
  rw [he,mul_sub,←C_mul]
  have h:a*(-b/a)=-b:=by field_simp
  rw [h,C_neg,sub_neg_eq_add]

theorem nonsquarefree_cubic_classification (f:Polynomial K) (hf:f≠0)
    (hd:f.natDegree≤3) (hsf:¬Squarefree f) :
    (∃ a r:K,a≠0 ∧ f=C a*(X-C r)^3) ∨
    (∃ r:K,f.rootMultiplicity r=1) ∨
    (∃ t u:K,f.eval t≠0 ∧ u^3=f.eval t) := by
  classical
  unfold Squarefree at hsf
  push_neg at hsf
  obtain ⟨H,hdiv,hunit⟩:=hsf
  obtain ⟨L,hfac⟩:=hdiv
  have hH:H≠0:=by intro he;apply hf;rw [hfac,he];simp
  have hL:L≠0:=by intro he;apply hf;rw [hfac,he];simp
  have hHp:0<H.natDegree:=by
    by_contra! h
    have hh:H.natDegree=0:=by omega
    have he:H=C (H.coeff 0):=eq_C_of_natDegree_eq_zero hh
    have hc:H.coeff 0≠0:=by intro h;apply hH;rw [he,h,C_0]
    apply hunit
    rw [he]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hdeg:f.natDegree=2*H.natDegree+L.natDegree:=by
    rw [hfac,natDegree_mul (mul_ne_zero hH hH) hL,natDegree_mul hH hH]
    omega
  have hH1:H.natDegree=1:=by omega
  have hL1:L.natDegree≤1:=by omega
  obtain ⟨a,r,ha,heH⟩:=linear_factor H hH1
  by_cases heL0:L.natDegree=0
  · let b:=L.coeff 0
    have heL:L=C b:=eq_C_of_natDegree_eq_zero heL0
    have hb:b≠0:=by intro he;apply hL;rw [heL,he,C_0]
    let c:=a^2*b
    have hc:c≠0:=mul_ne_zero (pow_ne_zero _ ha) hb
    have heF:f=C c*(X-C r)^2:=by
      calc
        f=(C a)^2*C b*(X-C r)^2:=by rw [hfac,heH,heL];ring
        _=C c*(X-C r)^2:=by dsimp [c];rw [map_mul,map_pow]
    right;right
    refine ⟨r+c,c,?_,?_⟩
    · rw [heF]
      simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_X,add_sub_cancel_left]
      exact mul_ne_zero hc (pow_ne_zero _ hc)
    · rw [heF]
      simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_X,add_sub_cancel_left]
      ring
  · obtain ⟨b,t,hb,heL⟩:=linear_factor L (by omega)
    by_cases hrt:r=t
    · subst t
      left
      refine ⟨a^2*b,r,mul_ne_zero (pow_ne_zero _ ha) hb,?_⟩
      calc
        f=(C a)^2*C b*(X-C r)^3:=by rw [hfac,heH,heL];ring
        _=C (a^2*b)*(X-C r)^3:=by rw [map_mul,map_pow]
    · right;left
      refine ⟨t,?_⟩
      have hmH:H.rootMultiplicity t=0:=by
        rw [heH,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) (X_sub_C_ne_zero _)),
          rootMultiplicity_C,zero_add,rootMultiplicity_X_sub_C,if_neg (Ne.symm hrt)]
      have hmL:L.rootMultiplicity t=1:=by
        rw [heL,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hb) (X_sub_C_ne_zero _)),
          rootMultiplicity_C,zero_add,rootMultiplicity_X_sub_C_self]
      rw [hfac,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hH hH) hL),
        rootMultiplicity_mul (mul_ne_zero hH hH),hmH,hmL]

theorem nonsquarefree_noncube_valued_is_scalar_cube (f:Polynomial K)
    (hf:f≠0) (hd:f.natDegree≤3) (hsf:¬Squarefree f)
    (hnoSimple:∀ r:K,f.rootMultiplicity r≠1)
    (hnoCube:∀ t:K,f.eval t≠0→¬∃ u:K,u^3=f.eval t) :
    ∃ a r:K,a≠0 ∧ f=C a*(X-C r)^3 := by
  rcases nonsquarefree_cubic_classification f hf hd hsf with h|h|h
  · exact h
  · obtain ⟨r,hr⟩:=h
    exact False.elim (hnoSimple r hr)
  · obtain ⟨t,u,ht,hu⟩:=h
    exact False.elim (hnoCube t ht ⟨u,hu⟩)

end Green68CubicResidualClassification


/- Verified source: Green68ConjugateScalarCubes.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI-assisted). Nonzero Cardano product classification
in the quadratic conjugate resolvent case, using only root multiplicities
and the finite-field Möbius cube lemma. -/
namespace Green68ConjugateScalarCubes
open Polynomial Green68CubicResidualClassification Green68NormOneFinite

variable {E:Type*} [Field E]

theorem rm_pow (W:Polynomial E) (hW:W≠0) (x:E) (n:ℕ) :
    (W^n).rootMultiplicity x=n*W.rootMultiplicity x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hW) hW),ih,Nat.succ_mul]

theorem rm_mixed [DecidableEq E] (α a b x:E) (hα:α≠0) :
    (C α*(X-C a)^2*(X-C b)).rootMultiplicity x=
       2*(if x=a then 1 else 0)+(if x=b then 1 else 0) := by
  classical
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hα)
      (pow_ne_zero _ (X_sub_C_ne_zero _))) (X_sub_C_ne_zero _)),
      rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero _ (X_sub_C_ne_zero _))),
      rootMultiplicity_C,zero_add,rm_pow _ (X_sub_C_ne_zero _) _ _,
      rootMultiplicity_X_sub_C,rootMultiplicity_X_sub_C]

theorem distinct_mixed_conjugates (σ:E≃+*E) (hinv:∀ x:E, σ (σ x)=x)
    (U W:Polynomial E) (hW:W≠0) (α a b:E) (hα:α≠0) (hab:a≠b)
    (hU:U=C α*(X-C a)^2*(X-C b))
    (hprod:U*(U.map σ.toRingHom)=W^3) :
    σ a=b ∧ σ b=a ∧ σ a≠a := by
  classical
  have hV : U.map σ.toRingHom=C (σ α)*(X-C (σ a))^2*(X-C (σ b)):=by
    rw [hU]
    simp
  have hU0:U≠0:=by rw [hU];exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hα)
      (pow_ne_zero _ (X_sub_C_ne_zero _))) (X_sub_C_ne_zero _)
  have hV0:U.map σ.toRingHom≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr hU0
  have h := congrArg (rootMultiplicity a) hprod
  rw [rootMultiplicity_mul (mul_ne_zero hU0 hV0),rm_pow W hW a 3,
    hV,rm_mixed _ _ _ _ ((map_ne_zero σ).2 hα),hU,rm_mixed _ _ _ _ hα] at h
  simp only [if_pos rfl,if_neg hab,mul_one,add_zero] at h
  by_cases ha : a=σ a <;> by_cases hb:a=σ b
  · exfalso
    exact hab (σ.injective (ha.symm.trans hb))
  · simp only [if_true,if_pos ha,if_neg hb,mul_one,mul_zero,add_zero,zero_add] at h
    omega
  · refine ⟨?_,hb.symm,Ne.symm ha⟩
    simpa only [hinv] using congrArg σ hb
  · simp only [if_true,if_neg ha,if_neg hb,mul_one,mul_zero,add_zero,zero_add] at h
    omega

/- A nonsquarefree cubic splits into a scalar cube or a two-root mixed cubic. -/
theorem nonsquarefree_degree_three (U:Polynomial E) (hU:U≠0) (hd:U.natDegree=3)
    (hsf:¬Squarefree U) :
    ∃ α a b:E,α≠0 ∧ U=C α*(X-C a)^2*(X-C b) := by
  classical
  unfold Squarefree at hsf
  push_neg at hsf
  obtain ⟨H,⟨L,hfac⟩,hunit⟩:=hsf
  have hH:H≠0:=by intro he;apply hU;rw [hfac,he];simp
  have hL:L≠0:=by intro he;apply hU;rw [hfac,he];simp
  have hHp:0<H.natDegree:=by
    by_contra! h
    have hh:H.natDegree=0:=by omega
    have he:H=C (H.coeff 0):=eq_C_of_natDegree_eq_zero hh
    have hc:H.coeff 0≠0:=by intro h;apply hH;rw [he,h,C_0]
    apply hunit
    rw [he]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hdeg:U.natDegree=2*H.natDegree+L.natDegree:=by
    rw [hfac,natDegree_mul (mul_ne_zero hH hH) hL,natDegree_mul hH hH]
    omega
  have hH1:H.natDegree=1:=by omega
  have hL1:L.natDegree=1:=by omega
  obtain ⟨a,r,ha,heH⟩:=linear_factor H hH1
  obtain ⟨b,t,hb,heL⟩:=linear_factor L hL1
  refine ⟨a^2*b,r,t,mul_ne_zero (pow_ne_zero _ ha) hb,?_⟩
  rw [hfac,heH,heL,map_mul,map_pow]
  ring

variable (K E : Type*) [Field K] [Field E] [Algebra K E]
  [Fintype K] [Fintype E] [FiniteDimensional K E]

theorem scalar_cube_of_conjugate_product (hdeg:Module.finrank K E=2)
    (hp:3<Fintype.card K) (n:ℕ) (hmod:Fintype.card K=3*n+2)
    (U W:Polynomial E) (hW:W≠0) (hWdeg:W.natDegree≤2)
    (hprod:U*(U.map (sigma K E).toRingHom)=W^3)
    (hno:∀ t:K,U.eval (algebraMap K E t)≠0→¬∃ u:E,u^3=U.eval (algebraMap K E t)) :
    ∃ α:E, ∃ L:Polynomial E, α≠0 ∧ L≠0 ∧ L.natDegree≤1 ∧ U=C α*L^3 := by
  classical
  letI : GCDMonoid (Polynomial E) := EuclideanDomain.gcdMonoid (Polynomial E)
  have hU:U≠0:=by intro hz;apply pow_ne_zero 3 hW;rw [←hprod,hz,zero_mul]
  have hV:U.map (sigma K E).toRingHom≠0:=(Polynomial.map_ne_zero_iff (sigma K E).injective).mpr hU
  have hdegEq:2*U.natDegree=3*W.natDegree:=by
    have h:=congrArg natDegree hprod
    rw [natDegree_mul hU hV,natDegree_map_eq_of_injective (f:=(sigma K E).toRingHom) (sigma K E).injective,natDegree_pow] at h
    omega
  by_cases hU0:U.natDegree=0
  · have he:U=C (U.coeff 0):=eq_C_of_natDegree_eq_zero hU0
    have hc:U.coeff 0≠0:=by intro hz;apply hU;rw [he,hz,C_0]
    exact ⟨U.coeff 0,1,hc,one_ne_zero,by simp,by simpa using he⟩
  have hU3:U.natDegree=3:=by omega
  have hnsf:¬Squarefree U:=by
    intro hsf
    have hdiv:U∣W^3:=⟨_,hprod.symm⟩
    have hdivW:U∣W:=(hsf.dvd_pow_iff_dvd (by decide:3≠0)).mp hdiv
    have hle:=natDegree_le_of_dvd hdivW hW
    omega
  obtain ⟨α,a,b,hα,he⟩:=nonsquarefree_degree_three U hU hU3 hnsf
  by_cases hab:a=b
  · subst b
    refine ⟨α,X-C a,hα,X_sub_C_ne_zero _,by simp,?_⟩
    rw [he]
    ring
  · have hconj:=distinct_mixed_conjugates (sigma K E) (sigma_invol K E hdeg)
      U W hW α a b hα hab he hprod
    have hba:sigma K E b≠b:=by rw [hconj.2.1];exact hab
    obtain ⟨t,u,hu,hu0⟩:=conjugate_mixed_cube_finite K E hdeg hp n hmod α b hα hba
    have hval:u^3=U.eval (algebraMap K E t):=by
      rw [hu,he]
      simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_X,hconj.2.1]
      ring
    exact False.elim (hno t (by rw [←hval];exact pow_ne_zero _ hu0) ⟨u,hval⟩)

end Green68ConjugateScalarCubes

/- Verified source: Green68CardanoResolvent.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). Denominator-cleared Cardano
resolvent identities and rootlessness obstruction. These algebraic
lemmas apply to the anisotropic ternary-cubic chart once its
discriminant is square. -/
namespace Green68CardanoResolvent
open Green68CubicDiscriminantSquare

private def depP {R:Type*} [CommRing R] (b c:R):R := 3*c-b^2
private def depQ {R:Type*} [CommRing R] (b c d:R):R := 27*d-9*b*c+2*b^3

theorem depressed_identity {R:Type*} [CommRing R] (b c d z:R) :
    (3*z+b)^3+3*depP b c*(3*z+b)+depQ b c d=
      27*(z^3+b*z^2+c*z+d) := by
  unfold depP depQ
  ring

theorem discriminant_relation {R:Type*} [CommRing R] (b c d:R) :
    (depQ b c d)^2+4*(depP b c)^3=-27*cubicDisc b c d := by
  unfold depP depQ cubicDisc
  ring

private def resolventU {R:Type*} [CommRing R] (b c d s δ r2:R):R :=
  r2*(-depQ b c d+3*s*δ)
private def resolventV {R:Type*} [CommRing R] (b c d s δ r2:R):R :=
  r2*(-depQ b c d-3*s*δ)

theorem resolvent_sum {R:Type*} [CommRing R] (b c d s δ r2:R) (h2:2*r2=1) :
    resolventU b c d s δ r2+resolventV b c d s δ r2=-depQ b c d := by
  unfold resolventU resolventV
  calc
    _ = (2*r2)*(-depQ b c d) := by ring
    _ = _ := by rw [h2,one_mul]

theorem resolvent_product {R:Type*} [CommRing R] (b c d s δ r2:R)
    (h2:2*r2=1) (hs:s^2=-3) (hδ:δ^2=cubicDisc b c d) :
    resolventU b c d s δ r2*resolventV b c d s δ r2=(-depP b c)^3 := by
  unfold resolventU resolventV
  calc
    _ = r2^2*((depQ b c d)^2-(3*s*δ)^2) := by ring
    _ = r2^2*((depQ b c d)^2+27*cubicDisc b c d) := by
      rw [mul_pow,mul_pow,hs,hδ]
      ring
    _ = r2^2*(-4*(depP b c)^3) := by
      have h := discriminant_relation b c d
      rw [show (depQ b c d)^2+27*cubicDisc b c d=-4*(depP b c)^3 by
        linear_combination h]
    _ = -(depP b c)^3*(2*r2)^2 := by ring
    _ = _ := by rw [h2]; ring

theorem depressed_root_of_noncube_violation {K:Type*} [Field K]
    (P Q U V:K) (hsum:U+V=-Q) (hprod:U*V=(-P)^3) (hU:U≠0)
    (hcube:∃ u:K,u^3=U) :
    ∃ y:K,y^3+3*P*y+Q=0 := by
  obtain ⟨u,hu⟩:=hcube
  have hu0:u≠0:=by intro h;apply hU;rw [←hu,h];simp
  let v:=(-P)/u
  have hv:v^3=V:=by
    dsimp [v]
    rw [div_pow,hu,←hprod]
    exact mul_div_cancel_left₀ V hU
  have huv:u*v=(-P):=by dsimp [v];field_simp
  refine ⟨u+v,?_⟩
  calc
    _ = (u^3+v^3+Q)+3*(u+v)*(u*v+P) := by ring
    _ = 0 := by rw [hu,hv,hsum,huv];ring

theorem original_root_of_depressed {K:Type*} [Field K] (b c d y:K)
    (h3:(3:K)≠0) (hy:y^3+3*depP b c*y+depQ b c d=0) :
    ((y-b)/3)^3+b*((y-b)/3)^2+c*((y-b)/3)+d=0 := by
  have hlin:3*((y-b)/3)+b=y:=by field_simp;ring
  have h := depressed_identity b c d ((y-b)/3)
  rw [hlin,hy] at h
  have h27:(27:K)≠0:=by convert pow_ne_zero 3 h3 using 1 <;> norm_num
  exact (mul_eq_zero.mp h.symm).resolve_left h27

theorem resolvents_noncubes {K:Type*} [Field K] (b c d s δ r2:K)
    (h2:2*r2=1) (h3:(3:K)≠0) (hs:s^2=-3) (hδ:δ^2=cubicDisc b c d)
    (hno:∀ z:K,z^3+b*z^2+c*z+d≠0) :
    (resolventU b c d s δ r2≠0→¬∃ u:K,u^3=resolventU b c d s δ r2) ∧
    (resolventV b c d s δ r2≠0→¬∃ u:K,u^3=resolventV b c d s δ r2) := by
  have hsum:=resolvent_sum b c d s δ r2 h2
  have hprod:=resolvent_product b c d s δ r2 h2 hs hδ
  constructor
  · intro hU hc
    obtain ⟨y,hy⟩:=depressed_root_of_noncube_violation _ _ _ _ hsum hprod hU hc
    exact hno _ (original_root_of_depressed b c d y h3 hy)
  · intro hV hc
    rw [add_comm] at hsum
    rw [mul_comm] at hprod
    obtain ⟨y,hy⟩:=depressed_root_of_noncube_violation _ _ _ _ hsum hprod hV hc
    exact hno _ (original_root_of_depressed b c d y h3 hy)

end Green68CardanoResolvent


/- Verified source: Green68CardanoPolynomialCore.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). Polynomial Cardano restrictions for
rootless cubic families with square discriminant, including the p=1
modulo 3 case in which a square root of -3 exists in the base field. -/
namespace Green68CardanoPolynomial
open Polynomial Green68CardanoResolvent Green68CubicDiscriminantSquare
variable {K:Type*} [Field K]

lemma depQ_degree (b c d:Polynomial K) (hb:b.natDegree≤1)
    (hc:c.natDegree≤2) (hd:d.natDegree≤3) : (depQ b c d).natDegree≤3 := by
  have h27 : ((27:Polynomial K)*d).natDegree≤3 :=
    (natDegree_mul_le).trans (by
      have h0:(27:Polynomial K).natDegree=0:=by simp
      omega)
  have h9b : ((9:Polynomial K)*b).natDegree≤1 :=
    (natDegree_mul_le).trans (by
      have h0:(9:Polynomial K).natDegree=0:=by simp
      omega)
  have h9bc : ((9:Polynomial K)*b*c).natDegree≤3 :=
    (natDegree_mul_le).trans (by omega)
  have hb3 : (b^3).natDegree≤3:=by simpa using natDegree_pow_le_of_le 3 hb
  have h2b3 : ((2:Polynomial K)*b^3).natDegree≤3 :=
    (natDegree_mul_le).trans (by
      have h0:(2:Polynomial K).natDegree=0:=by simp
      omega)
  unfold depQ
  exact natDegree_add_le_of_degree_le
    ((natDegree_sub_le _ _).trans (max_le h27 h9bc)) h2b3

theorem rootless_family_resolvents (b c d:Polynomial K)
    (hb:b.natDegree≤1) (hc:c.natDegree≤2) (hd:d.natDegree≤3)
    (δ:Polynomial K) (hδdeg:δ.natDegree≤3) (hδ:δ^2=cubicDisc b c d)
    (s:K) (hs:s^2=-3) (h2:(2:K)≠0) (h3:(3:K)≠0)
    (hno:∀ t z:K,z^3+b.eval t*z^2+c.eval t*z+d.eval t≠0) :
    ∃ U V:Polynomial K,U.natDegree≤3 ∧ V.natDegree≤3 ∧
      U+V=-depQ b c d ∧ U*V=(-depP b c)^3 ∧
      (∀ t:K,U.eval t≠0→¬∃ u:K,u^3=U.eval t) ∧
      (∀ t:K,V.eval t≠0→¬∃ u:K,u^3=V.eval t) := by
  let r2:K := (2:K)⁻¹
  let U := resolventU b c d (C s) δ (C r2)
  let V := resolventV b c d (C s) δ (C r2)
  have hr2:2*r2=1:=mul_inv_cancel₀ h2
  have hr2P:(2:Polynomial K)*C r2=1:=by
    rw [←C_ofNat (R:=K) 2,←C_mul,hr2,C_1]
  have hsP:(C s)^2=(-3:Polynomial K):=by rw [←map_pow,hs,map_neg,C_ofNat]
  have hQ:=depQ_degree b c d hb hc hd
  have hterm:((3:Polynomial K)*C s*δ).natDegree≤3 := by
    apply (natDegree_mul_le).trans
    have h0 : ((3:Polynomial K)*C s).natDegree≤0:=by
      apply (natDegree_mul_le).trans
      simp
    omega
  have hU:U.natDegree≤3:=by
    unfold U resolventU
    apply (natDegree_C_mul_le ..).trans
    apply natDegree_add_le_of_degree_le
    · simpa using hQ
    · exact hterm
  have hV:V.natDegree≤3:=by
    unfold V resolventV
    apply (natDegree_C_mul_le ..).trans
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simpa using hQ) hterm
  have hsum:U+V=-depQ b c d:=resolvent_sum b c d (C s) δ (C r2) hr2P
  have hprod:U*V=(-depP b c)^3:=resolvent_product b c d (C s) δ (C r2) hr2P hsP hδ
  have hh (t:K):
      (U.eval t≠0→¬∃ u:K,u^3=U.eval t) ∧
      (V.eval t≠0→¬∃ u:K,u^3=V.eval t) := by
    have hδt:(δ.eval t)^2=cubicDisc (b.eval t) (c.eval t) (d.eval t):=by
      have h:=congrArg (Polynomial.eval t) hδ
      simpa [cubicDisc] using h
    have h := resolvents_noncubes (b.eval t) (c.eval t) (d.eval t) s (δ.eval t) r2
      hr2 h3 hs hδt (hno t)
    simpa [U,V,resolventU,resolventV,depQ] using h
  exact ⟨U,V,hU,hV,hsum,hprod,fun t=>(hh t).1,fun t=>(hh t).2⟩

end Green68CardanoPolynomial


/- Verified source: Green68QuadraticCardanoBase.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI-assisted). Base-field rootless cubic family
for p ≡ 2 mod 3 yields scalar-cube Cardano resolvents in the quadratic
extension; no cubic-character estimate or norm classification assumed. -/
namespace Green68QuadraticCardanoBase
open Polynomial Green68ConjugateScalarCubes Green68NormOneFinite Green68CardanoResolvent Green68CubicDiscriminantSquare

variable {p:ℕ} [Fact p.Prime]

theorem ncast_ne_zero (n:ℕ) (hn:0<n) (hp:n<p) : (n:ZMod p)≠0 := by
  intro h
  exact (Nat.not_dvd_of_pos_of_lt hn hp) ((ZMod.natCast_eq_zero_iff n p).mp h)

theorem neg_three_nonsquare_mod_two (hp:3<p) (n:ℕ) (hmod:p=3*n+2) :
    ∀ s:ZMod p,s^2≠-3 := by
  intro s hs
  have h2:(2:ZMod p)≠0 := by exact_mod_cast ncast_ne_zero 2 (by decide) (by omega)
  have h3:(3:ZMod p)≠0 := by exact_mod_cast ncast_ne_zero 3 (by decide) hp
  let w:ZMod p := (s-1)/2
  have hq:w^2+w+1=0:=by
    dsimp [w]
    field_simp
    linear_combination hs
  have hw:w^3=1:=by linear_combination (w-1)*hq
  have hw0:w≠0:=by intro h;rw [h,zero_pow (by decide:3≠0)] at hw;exact zero_ne_one hw
  have hw1:w=1:=by
    have h : w^(3*n+2)=w := (congrArg (fun m:ℕ=>w^m) hmod.symm).trans (ZMod.pow_card w)
    rw [pow_add,pow_mul,hw,one_pow,one_mul] at h
    exact mul_right_cancel₀ hw0 (by simpa [pow_two] using h)
  rw [hw1] at hq
  norm_num at hq
  exact h3 hq

theorem monic_cubic_degree {K:Type*} [Field K] (b c d:K) :
    (X^3+C b*X^2+C c*X+C d:Polynomial K).natDegree=3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · simp
        · exact (natDegree_C_mul_X_pow_le b 2).trans (by decide)
      · exact (natDegree_C_mul_le c X).trans (by simp)
    · simp
  · simp [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]

theorem depP_degree {K:Type*} [Field K] (b c:Polynomial K)
    (hb:b.natDegree≤1) (hc:c.natDegree≤2) : (depP b c).natDegree≤2 := by
  unfold depP
  apply natDegree_sub_le _ _ |>.trans
  apply max_le
  · exact natDegree_mul_le.trans (by simpa using hc)
  · exact natDegree_pow_le_of_le 2 hb

variable (K E:Type*) [Field K] [Field E] [Algebra K E]
  [Fintype K] [Fintype E] [FiniteDimensional K E]

theorem poly_map_fixed (P:Polynomial K) :
    (P.map (algebraMap K E)).map ((sigma K E)).toRingHom=P.map (algebraMap K E) := by
  rw [Polynomial.map_map]
  have he:((sigma K E)).toRingHom.comp (algebraMap K E)=(algebraMap K E):=by
    ext x
    exact sigma_fixes K E x
  rw [he]

theorem mapped_cubic_rootless (hdeg:Module.finrank K E=2)
    (b c d:K) (hno:∀ t:K,t^3+b*t^2+c*t+d≠0) :
    ∀ z:E,z^3+(algebraMap K E) b*z^2+(algebraMap K E) c*z+(algebraMap K E) d≠0 := by
  let f:Polynomial K:=X^3+C b*X^2+C c*X+C d
  have hf:f.natDegree=3:=monic_cubic_degree b c d
  have hno':∀ x:K,¬ f.IsRoot x:=by intro x hx; exact hno x (by simpa [f,IsRoot.def] using hx)
  intro z hz
  exact rootless_cubic_quadratic_extension K E hdeg f hf hno' z (by simpa [f] using hz)

theorem conjugate_resolvent_scalar
    (hdeg:Module.finrank K E=2) (hp:3<Fintype.card K)
    (n:ℕ) (hmod:Fintype.card K=3*n+2)
    (s:E) (hs:s^2=-3) (hsσ:(sigma K E) s=-s)
    (h2:(2:K)≠0) (h3:(3:K)≠0)
    (b c d δ:Polynomial K)
    (hb:b.natDegree≤1) (hc:c.natDegree≤2) (hd:d.natDegree≤3)
    (hδ:δ^2=cubicDisc b c d)
    (hP:depP b c≠0)
    (hno:∀ t z:K,z^3+b.eval t*z^2+c.eval t*z+d.eval t≠0) :
    let B:=b.map (algebraMap K E); let Cc:=c.map (algebraMap K E); let D:=d.map (algebraMap K E)
    ∃ U V:Polynomial E, U+V=-depQ B Cc D ∧ U*V=(-depP B Cc)^3 ∧
      V=U.map ((sigma K E)).toRingHom ∧ U.natDegree≤3 ∧ V.natDegree≤3 ∧
      (∃ α:E,∃ L:Polynomial E,α≠0 ∧ L≠0 ∧ L.natDegree≤1 ∧ U=C α*L^3) ∧
      (∀ t:K,U.eval ((algebraMap K E) t)≠0→¬∃ u:E,u^3=U.eval ((algebraMap K E) t)) := by
  classical
  let B:=b.map (algebraMap K E)
  let Cc:=c.map (algebraMap K E)
  let D:=d.map (algebraMap K E)
  let S:=δ.map (algebraMap K E)
  let r2:K:=(2:K)⁻¹
  let U:=resolventU B Cc D (C s) S (C ((algebraMap K E) r2))
  let V:=resolventV B Cc D (C s) S (C ((algebraMap K E) r2))
  have hr2:2*(algebraMap K E) r2=1:=by rw [←map_ofNat (algebraMap K E) 2,←map_mul];simp [r2,h2]
  have hr2P:(2:Polynomial E)*C ((algebraMap K E) r2)=1:=by rw [←C_ofNat (R:=E) 2,←C_mul,hr2,C_1]
  have hsP:(C s)^2=(-3:Polynomial E):=by rw [←map_pow,hs,map_neg,C_ofNat]
  have hSP:S^2=cubicDisc B Cc D:=by
    have h:=congrArg (Polynomial.map (algebraMap K E)) hδ
    simpa [S,B,Cc,D,cubicDisc] using h
  have hsum:U+V=-depQ B Cc D:=resolvent_sum B Cc D (C s) S _ hr2P
  have hprod:U*V=(-depP B Cc)^3:=resolvent_product B Cc D (C s) S _ hr2P hsP hSP
  have hf:U.map ((sigma K E)).toRingHom=V:=by
    simp [U,V,resolventU,resolventV,depQ,
      sigma_fixes,hsσ,B,Cc,D,S]
    left
    have hfix (P:Polynomial K) : (P.map (algebraMap K E)).map ((sigma K E : E →+* E))=P.map (algebraMap K E) := poly_map_fixed K E P
    rw [hfix b,hfix c,hfix d,hfix δ]
    ring
  have W0 : -depP B Cc≠0 :=by
    have hmap:(depP b c).map (algebraMap K E)=depP B Cc:=by simp [B,Cc,depP]
    rw [←hmap,neg_ne_zero]
    exact (Polynomial.map_ne_zero_iff ((algebraMap K E)).injective).mpr hP
  have Wdeg:(-depP B Cc).natDegree≤2:=by
    rw [natDegree_neg]
    exact depP_degree B Cc (by simpa [B,natDegree_map_eq_of_injective ((algebraMap K E)).injective] using hb)
      (by simpa [Cc,natDegree_map_eq_of_injective ((algebraMap K E)).injective] using hc)
  have hN:∀ t:K,U.eval ((algebraMap K E) t)≠0→¬∃ u:E,u^3=U.eval ((algebraMap K E) t):=by
    intro t
    have hδt:(S.eval ((algebraMap K E) t))^2=cubicDisc (B.eval ((algebraMap K E) t)) (Cc.eval ((algebraMap K E) t)) (D.eval ((algebraMap K E) t)):=by
      have h:=congrArg (Polynomial.eval ((algebraMap K E) t)) hSP
      simpa [cubicDisc] using h
    have h3E:(3:E)≠0:=by rw [←map_ofNat (algebraMap K E) 3];exact (map_ne_zero_iff (algebraMap K E) ((algebraMap K E)).injective).2 h3
    have hn:=mapped_cubic_rootless K E hdeg (b.eval t) (c.eval t) (d.eval t) (hno t)
    have hn':∀ z:E,z^3+B.eval ((algebraMap K E) t)*z^2+Cc.eval ((algebraMap K E) t)*z+D.eval ((algebraMap K E) t)≠0:=by
      intro z; simpa [B,Cc,D,eval_map_algebraMap,aeval_def] using hn z
    have h:=(resolvents_noncubes (B.eval ((algebraMap K E) t)) (Cc.eval ((algebraMap K E) t)) (D.eval ((algebraMap K E) t)) s
      (S.eval ((algebraMap K E) t)) ((algebraMap K E) r2) hr2 h3E hs hδt hn').1
    simpa [U,resolventU,depQ] using h
  have hu:=scalar_cube_of_conjugate_product K E hdeg hp n hmod U (-depP B Cc) W0 Wdeg
    (by rw [hf];exact hprod) hN
  obtain ⟨α,L,hα,hL,hLd,hUL⟩:=hu
  have hUd:U.natDegree≤3:=by
    rw [hUL,natDegree_C_mul hα,natDegree_pow]
    omega
  have hVd:V.natDegree≤3:=by
    rw [←hf,natDegree_map_eq_of_injective (f:=((sigma K E)).toRingHom) ((sigma K E)).injective]
    exact hUd
  exact ⟨U,V,hsum,hprod,hf.symm,hUd,hVd,⟨α,L,hα,hL,hLd,hUL⟩,hN⟩

end Green68QuadraticCardanoBase

/- Verified source: Green68CardanoScalarCubes.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). Elementary scalar-cube classification
for the nonzero Cardano product branch. No cubic-character estimate
is needed: squarefree factors divide the small cube root, and a mixed
linear square times a distinct linear factor takes a nonzero cube
value by a fractional-linear change of variable. -/
namespace Green68CardanoScalarCubes
open Polynomial Green68CubicResidualClassification
variable {K:Type*} [Field K]

private def CubeChoice (K:Type*) [Field K] : Prop :=
    ∀ A:K,A≠0→∃ w:K,w≠0 ∧ w^3≠A

theorem mixed_linear_cube_value (A r t:K) (hA:A≠0) (hrt:r≠t)
    (hchoice:CubeChoice K) :
    ∃ x u:K,(C A*(X-C r)^2*(X-C t)).eval x≠0 ∧
      u^3=(C A*(X-C r)^2*(X-C t)).eval x := by
  obtain ⟨w,hw,hwd⟩:=hchoice A hA
  let c:=w^3
  have hc:c≠A:=hwd
  let x:K:=(A*t-c*r)/(A-c)
  have hx:(A-c)*x=A*t-c*r:=by
    dsimp [x]
    field_simp [sub_ne_zero.mpr (Ne.symm hc)]
  have hrel:A*(x-t)=c*(x-r):=by linear_combination hx
  have hxr:x≠r:=by
    intro he
    rw [he,sub_self,mul_zero] at hrel
    exact (mul_ne_zero hA (sub_ne_zero.mpr hrt)) hrel
  have heval:(C A*(X-C r)^2*(X-C t)).eval x=(w*(x-r))^3:=by
    simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_X]
    calc
      A*(x-r)^2*(x-t)=(x-r)^2*(A*(x-t)):=by ring
      _=(x-r)^2*(c*(x-r)):=by rw [hrel]
      _=(w*(x-r))^3:=by dsimp [c];ring
  refine ⟨x,w*(x-r),?_,heval.symm⟩
  rw [heval]
  exact pow_ne_zero _ (mul_ne_zero hw (sub_ne_zero.mpr hxr))

theorem nonsquarefree_noncube_scalar_cube (f:Polynomial K) (hf:f≠0)
    (hd:f.natDegree≤3) (hsf:¬Squarefree f) (hchoice:CubeChoice K)
    (hno:∀ t:K,f.eval t≠0→¬∃ u:K,u^3=f.eval t) :
    ∃ a r:K,a≠0 ∧ f=C a*(X-C r)^3 := by
  classical
  unfold Squarefree at hsf
  push_neg at hsf
  obtain ⟨H,hdiv,hunit⟩:=hsf
  obtain ⟨L,hfac⟩:=hdiv
  have hH:H≠0:=by intro he;apply hf;rw [hfac,he];simp
  have hL:L≠0:=by intro he;apply hf;rw [hfac,he];simp
  have hHp:0<H.natDegree:=by
    by_contra! h
    have hh:H.natDegree=0:=by omega
    have he:H=C (H.coeff 0):=eq_C_of_natDegree_eq_zero hh
    have hc:H.coeff 0≠0:=by intro h;apply hH;rw [he,h,C_0]
    apply hunit
    rw [he]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hdeg:f.natDegree=2*H.natDegree+L.natDegree:=by
    rw [hfac,natDegree_mul (mul_ne_zero hH hH) hL,natDegree_mul hH hH]
    omega
  have hH1:H.natDegree=1:=by omega
  have hL1:L.natDegree≤1:=by omega
  obtain ⟨a,r,ha,heH⟩:=linear_factor H hH1
  by_cases heL0:L.natDegree=0
  · let b:=L.coeff 0
    have heL:L=C b:=eq_C_of_natDegree_eq_zero heL0
    have hb:b≠0:=by intro he;apply hL;rw [heL,he,C_0]
    let c:=a^2*b
    have hc:c≠0:=mul_ne_zero (pow_ne_zero _ ha) hb
    have heF:f=C c*(X-C r)^2:=by
      calc
        f=(C a)^2*C b*(X-C r)^2:=by rw [hfac,heH,heL];ring
        _=C c*(X-C r)^2:=by dsimp [c];rw [map_mul,map_pow]
    have heval:f.eval (r+c)=c^3:=by
      rw [heF]
      simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_X,add_sub_cancel_left]
      ring
    exact False.elim (hno (r+c) (by rw [heval];exact pow_ne_zero 3 hc) ⟨c,heval.symm⟩)
  · obtain ⟨b,t,hb,heL⟩:=linear_factor L (by omega)
    by_cases hrt:r=t
    · subst t
      refine ⟨a^2*b,r,mul_ne_zero (pow_ne_zero _ ha) hb,?_⟩
      calc
        f=(C a)^2*C b*(X-C r)^3:=by rw [hfac,heH,heL];ring
        _=C (a^2*b)*(X-C r)^3:=by rw [map_mul,map_pow]
    · have heF:f=C (a^2*b)*(X-C r)^2*(X-C t):=by
        rw [hfac,heH,heL,map_mul,map_pow]
        ring
      obtain ⟨x,u,hx,hu⟩:=mixed_linear_cube_value (a^2*b) r t
        (mul_ne_zero (pow_ne_zero _ ha) hb) hrt hchoice
      rw [←heF] at hx hu
      exact False.elim (hno x hx ⟨u,hu⟩)

/- In the nonzero Cardano product branch, each of the two resolvents
must be a scalar cube, provided its nonzero values are all noncubes. -/
theorem scalar_cube_of_product (U V W:Polynomial K)
    (hW:W≠0) (hUdeg:U.natDegree≤3) (hVdeg:V.natDegree≤3)
    (hWdeg:W.natDegree≤2) (hprod:U*V=W^3)
    (hchoice:CubeChoice K) (hno:∀ t:K,U.eval t≠0→¬∃ u:K,u^3=U.eval t) :
    ∃ a L:Polynomial K, (∃ c:K,c≠0 ∧ a=C c) ∧
      L.natDegree≤1 ∧ L≠0 ∧ U=a*L^3 := by
  classical
  letI : GCDMonoid (Polynomial K) := EuclideanDomain.gcdMonoid (Polynomial K)
  have hU:U≠0:=by intro he;apply pow_ne_zero 3 hW;rw [←hprod,he,zero_mul]
  have hV:V≠0:=by intro he;apply pow_ne_zero 3 hW;rw [←hprod,he,mul_zero]
  by_cases hU0:U.natDegree=0
  · have he:U=C (U.coeff 0):=eq_C_of_natDegree_eq_zero hU0
    have hc:U.coeff 0≠0:=by intro h;apply hU;rw [he,h,C_0]
    exact ⟨C (U.coeff 0),1,⟨_,hc,rfl⟩,by simp,one_ne_zero,by simpa using he⟩
  · by_cases hsf:Squarefree U
    · have hdiv:U∣W^3:=⟨V,hprod.symm⟩
      have hdivW:U∣W:=(hsf.dvd_pow_iff_dvd (by decide:3≠0)).mp hdiv
      have hle:=natDegree_le_of_dvd hdivW hW
      have heq:U.natDegree+V.natDegree=3*W.natDegree:=by
        have he:=congrArg Polynomial.natDegree hprod
        rw [natDegree_mul hU hV,natDegree_pow] at he
        omega
      have hU1:U.natDegree=1:=by omega
      obtain ⟨a,r,ha,he⟩:=linear_factor U hU1
      let x:=r+a⁻¹
      have hv:U.eval x=1:=by
        rw [he]
        simp only [eval_mul,eval_C,eval_sub,eval_X,x,add_sub_cancel_left]
        exact mul_inv_cancel₀ ha
      exact False.elim (hno x (by rw [hv];exact one_ne_zero) ⟨1,by simp [hv]⟩)
    · obtain ⟨a,r,ha,he⟩:=nonsquarefree_noncube_scalar_cube U hU hUdeg hsf hchoice hno
      refine ⟨C a,X-C r,⟨a,ha,rfl⟩,?_,X_sub_C_ne_zero _,he⟩
      simp

end Green68CardanoScalarCubes


/- Verified source: Green68CardanoLinearFactor.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). If one Cardano resolvent is a scalar
cube of a linear polynomial L, the product cube root W factors as LJ
with J also linear. This uses a base-field root of L, not a
unique-factorization classification of the second resolvent. -/
namespace Green68CardanoLinearRoot
open Polynomial Green68CubicResidualClassification

variable {K:Type*} [Field K]

theorem linear_divides_product_cube (U V W L:Polynomial K) (a:K)
    (hW:W≠0) (hL:L≠0) (ha:a≠0)
    (hWdeg:W.natDegree≤2) (hLdeg:L.natDegree≤1) (hVdeg:V.natDegree≤3)
    (hU:U=C a*L^3) (hprod:U*V=W^3) :
    ∃ J:Polynomial K,J≠0 ∧ J.natDegree≤1 ∧ W=L*J ∧ C a*V=J^3 := by
  have hU0:U≠0:=by rw [hU];exact mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 3 hL)
  have hV0:V≠0:=by intro h;apply pow_ne_zero 3 hW;rw [←hprod,h,mul_zero]
  have hfactor:∃ J:Polynomial K,W=L*J:=by
    by_cases hL0:L.natDegree=0
    · let k:=L.coeff 0
      have he:L=C k:=eq_C_of_natDegree_eq_zero hL0
      have hk:k≠0:=by intro h;apply hL;rw [he,h,C_0]
      refine ⟨C k⁻¹*W,?_⟩
      rw [he,←mul_assoc,←C_mul,mul_inv_cancel₀ hk,C_1,one_mul]
    · have hL1:L.natDegree=1:=by omega
      obtain ⟨k,r,hk,heL⟩:=linear_factor L hL1
      have hWr:W.eval r=0:=by
        have hh:=congrArg (Polynomial.eval r) hprod
        rw [hU,heL] at hh
        simp at hh
        by_contra he
        exact (pow_ne_zero 3 he) hh.symm
      obtain ⟨J0,hJ0⟩:=(dvd_iff_isRoot.mpr hWr : X-C r∣W)
      refine ⟨C k⁻¹*J0,?_⟩
      calc
        W=(X-C r)*J0:=hJ0
        _=(C k*(C k⁻¹))*((X-C r)*J0):=by rw [←C_mul,mul_inv_cancel₀ hk,C_1,one_mul]
        _=L*(C k⁻¹*J0):=by rw [heL];ring
  obtain ⟨J,hWJ⟩:=hfactor
  have hJ:J≠0:=by intro he;apply hW;rw [hWJ,he,mul_zero]
  have hdeg:W.natDegree=L.natDegree+J.natDegree:=by rw [hWJ,natDegree_mul hL hJ]
  have hJdeg:J.natDegree≤1:=by
    by_cases hL0:L.natDegree=0
    · have hUd:U.natDegree=0:=by rw [hU,natDegree_C_mul ha,natDegree_pow,hL0] <;> simp
      have hh:=congrArg Polynomial.natDegree hprod
      rw [natDegree_mul hU0 hV0,natDegree_pow,hUd,zero_add] at hh
      omega
    · omega
  have he:L^3*(C a*V)=L^3*J^3:=by
    calc
      _=U*V:=by rw [hU];ring
      _=W^3:=hprod
      _=_:=by rw [hWJ,mul_pow]
  exact ⟨J,hJ,hJdeg,hWJ,mul_left_cancel₀ (pow_ne_zero _ hL) he⟩

end Green68CardanoLinearRoot


/- Verified source: Green68CardanoLinearExtension.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). Given one scalar-linear-cube Cardano
resolvent in the nonzero product branch, construct a linear root
over a degree-three finite field extension. This is the key algebraic
reconstruction step toward the ternary norm form. -/
namespace Green68CardanoLinearRoot
open Polynomial Green68CardanoResolvent
variable {K:Type} [Field K] [Fintype K]

lemma eval_linear (f:Polynomial K) (hf:f.natDegree≤1) (t:K) :
    f.eval t=f.coeff 1*t+f.coeff 0 := by
  calc
    f.eval t=(C (f.coeff 1)*X+C (f.coeff 0)).eval t:=congrArg (Polynomial.eval t) (eq_X_add_C_of_natDegree_le_one hf)
    _=_:=by simp

theorem linear_root_of_scalar_resolvents
    (b c d U V L:Polynomial K) (a:K)
    (hb:b.natDegree≤1) (hLdeg:L.natDegree≤1) (hVdeg:V.natDegree≤3)
    (hWdeg:(-depP b c).natDegree≤2)
    (hL:L≠0) (ha:a≠0) (h3:(3:K)≠0)
    (hW:(-depP b c)≠0)
    (hU:U=C a*L^3)
    (hsum:U+V=-depQ b c d) (hprod:U*V=(-depP b c)^3)
    (hnoU:∀ t:K,U.eval t≠0→¬∃ u:K,u^3=U.eval t) :
    ∃ (E:Type) (hE:Field E) (hfin:Fintype E),
      letI : Field E := hE
      letI : Fintype E := hfin
      ∃ (i:K→+*E) (r0 r1:E),
        Fintype.card E=(Fintype.card K)^3 ∧
        ∀ t:K,
          (r0+r1*i t)^3+i (b.eval t)*(r0+r1*i t)^2+
            i (c.eval t)*(r0+r1*i t)+i (d.eval t)=0 := by
  classical
  obtain ⟨J,hJ,hJdeg,hWJ,hJV⟩:=linear_divides_product_cube U V (-depP b c) L a hW hL ha hWdeg hLdeg hVdeg hU hprod
  have hLt:∃ t:K,L.eval t≠0:=by
    by_contra! h
    apply hL
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero L Function.injective_id h
      (hLdeg.trans_lt Fintype.one_lt_card)
  have hanocube:¬∃ u:K,u^3=a:=by
    rintro ⟨u,hu⟩
    obtain ⟨t,ht⟩:=hLt
    apply hnoU t
    · rw [hU,eval_mul,eval_C,eval_pow]
      exact mul_ne_zero ha (pow_ne_zero 3 ht)
    · refine ⟨u*L.eval t,?_⟩
      rw [mul_pow,hu,hU,eval_mul,eval_C,eval_pow]
  let f:Polynomial K:=X^3-C a
  have hfdeg:f.natDegree=3:=natDegree_X_pow_sub_C
  have hf:Irreducible f:=by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hfdeg];decide)
    intro t ht
    apply hanocube
    refine ⟨t,?_⟩
    have hh:t^3-a=0:=by simpa [f,IsRoot.def] using ht
    exact sub_eq_zero.mp hh
  letI : Fact (Irreducible f) := ⟨hf⟩
  let E:=AdjoinRoot f
  letI : Field E:=inferInstanceAs (Field (AdjoinRoot f))
  letI : Module.Finite K E:=Module.Finite.of_basis (AdjoinRoot.powerBasis hf.ne_zero).basis
  letI : Finite E:=Module.finite_of_finite K
  letI : Fintype E:=Fintype.ofFinite E
  let i:K→+*E:=AdjoinRoot.of f
  let α:E:=AdjoinRoot.root f
  have hα:α^3=i a:=by
    have hh:=AdjoinRoot.eval₂_root f
    change f.eval₂ i α=0 at hh
    exact sub_eq_zero.mp (by simpa [f] using hh)
  have hia:i a≠0:=fun h=>ha (i.injective (h.trans (map_zero i).symm))
  have hα0:α≠0:=by intro h;apply hia;rw [←hα,h];simp
  let β:E:=α⁻¹
  have hβ:β^3=(i a)⁻¹:=by dsimp [β];rw [inv_pow,hα]
  have hαβ:α*β=1:=mul_inv_cancel₀ hα0
  have hfr:Module.finrank K E=3:=by
    rw [(AdjoinRoot.powerBasis hf.ne_zero).finrank]
    exact hfdeg
  have hcard:Fintype.card E=(Fintype.card K)^3:=by
    rw [Module.card_eq_pow_finrank (K:=K),hfr]
  have h3E:(3:E)≠0:=by
    intro h
    apply h3
    apply i.injective
    simpa only [map_ofNat,map_zero] using h
  let r0:E:=(α*i (L.coeff 0)+β*i (J.coeff 0)-i (b.coeff 0))/3
  let r1:E:=(α*i (L.coeff 1)+β*i (J.coeff 1)-i (b.coeff 1))/3
  refine ⟨E,inferInstance,inferInstance,i,r0,r1,hcard,?_⟩
  intro t
  let u:E:=α*i (L.eval t)
  let v:E:=β*i (J.eval t)
  have hu:u^3=i (U.eval t):=by
    dsimp [u]
    rw [mul_pow,hα,←map_pow,hU,eval_mul,eval_C,eval_pow,map_mul,map_pow]
  have hv:v^3=i (V.eval t):=by
    have hh:=congrArg (fun F:Polynomial K=>i (F.eval t)) hJV
    have hh':i a*i (V.eval t)=(i (J.eval t))^3:=by simpa [map_pow] using hh
    dsimp [v]
    rw [mul_pow,hβ,←hh',←mul_assoc,inv_mul_cancel₀ hia,one_mul]
  have hsumt:i (U.eval t)+i (V.eval t)=-depQ (i (b.eval t)) (i (c.eval t)) (i (d.eval t)):=by
    have hh:=congrArg (fun F:Polynomial K=>i (F.eval t)) hsum
    simpa [depQ,map_ofNat] using hh
  have huv:u*v=-depP (i (b.eval t)) (i (c.eval t)):=by
    have hh:=congrArg (fun F:Polynomial K=>i (F.eval t)) hWJ
    have hh':-depP (i (b.eval t)) (i (c.eval t))=
        i (L.eval t)*i (J.eval t):=by simpa [depP,map_ofNat] using hh
    dsimp [u,v]
    rw [hh']
    calc
      _ = α*β*(i (L.eval t)*i (J.eval t)):=by ring
      _ = _ :=by rw [hαβ,one_mul]
  have hy:(u+v)^3+3*depP (i (b.eval t)) (i (c.eval t))*(u+v)+
      depQ (i (b.eval t)) (i (c.eval t)) (i (d.eval t))=0:=by
    calc
      _ = (u^3+v^3+depQ (i (b.eval t)) (i (c.eval t)) (i (d.eval t)))+
        3*(u+v)*(u*v+depP (i (b.eval t)) (i (c.eval t))):=by ring
      _=0:=by rw [hu,hv,hsumt,huv];ring
  have hlin:r0+r1*i t=((u+v)-i (b.eval t))/3:=by
    dsimp [r0,r1,u,v]
    rw [eval_linear L hLdeg,eval_linear J hJdeg,eval_linear b hb]
    simp only [map_add,map_mul,div_eq_mul_inv]
    ring
  rw [hlin]
  exact original_root_of_depressed _ _ _ _ h3E hy

end Green68CardanoLinearRoot


/- Verified source: Green68CubicFrobeniusDescent.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI-assisted). Descent of linear norm coordinates from
a larger finite extension to the cubic Frobenius fixed subfield. -/
namespace Green68CubicFrobeniusDescent
open Polynomial Finset

theorem monic_cubic_degree {K:Type*} [Field K] (b c d:K) :
    (X^3+C b*X^2+C c*X+C d:Polynomial K).natDegree=3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · simp
        · exact (natDegree_C_mul_X_pow_le b 2).trans (by decide)
      · exact (natDegree_C_mul_le c X).trans (by simp)
    · simp
  · simp [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]


variable (K F:Type*) [Field K] [Field F] [Algebra K F]
  [Fintype K] [Fintype F] [FiniteDimensional K F]

theorem cubic_root_frob3 (b c d:K) (hno:∀ x:K,x^3+b*x^2+c*x+d≠0)
    (z:F) (hz:z^3+algebraMap K F b*z^2+algebraMap K F c*z+algebraMap K F d=0) :
    z^(Fintype.card K)^3=z := by
  let f:Polynomial K:=X^3+C b*X^2+C c*X+C d
  have hdeg:f.natDegree=3:=monic_cubic_degree b c d
  have hir:Irreducible f:=by
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg])
    intro x hx
    exact hno x (by simpa [f,IsRoot.def] using hx)
  have hza:f.aeval z=0:=by simpa [f] using hz
  have hdvd:f∣(X^(Nat.card K)^3-X:Polynomial K):=
    (hir.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mp (by rw [hdeg])
  have he:aeval z (X^(Nat.card K)^3-X:Polynomial K)=0:=
    (hir.dvd_iff_aeval_eq_zero hza).mpr hdvd
  simpa [Nat.card_eq_fintype_card,sub_eq_zero] using he

/- If an affine linear root of the cubic family exists in a larger
finite extension, its two coefficients lie in the cubic fixed subfield. -/
theorem linear_root_coefficients_fixed (b c d:Polynomial K) (a β:F)
    (hno:∀ t z:K,z^3+b.eval t*z^2+c.eval t*z+d.eval t≠0)
    (hroot:∀ t:K,(a+β*algebraMap K F t)^3+
      algebraMap K F (b.eval t)*(a+β*algebraMap K F t)^2+
      algebraMap K F (c.eval t)*(a+β*algebraMap K F t)+
      algebraMap K F (d.eval t)=0) :
    a^(Fintype.card K)^3=a ∧ β^(Fintype.card K)^3=β := by
  let σ := (FiniteField.frobeniusAlgEquivOfAlgebraic K F)^3
  have hσ(x:F):σ x=x^(Fintype.card K)^3:=by
    change (((FiniteField.frobeniusAlgEquivOfAlgebraic K F)^3) x)=_
    rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  have ha:=cubic_root_frob3 K F (b.eval 0) (c.eval 0) (d.eval 0)
    (hno 0) a (by simpa using hroot 0)
  have hab:=cubic_root_frob3 K F (b.eval 1) (c.eval 1) (d.eval 1)
    (hno 1) (a+β) (by simpa using hroot 1)
  have ha':σ a=a:=(hσ a).trans ha
  have hab':σ (a+β)=a+β:=(hσ _).trans hab
  rw [map_add,ha'] at hab'
  have hb':σ β=β:=add_left_cancel hab'
  exact ⟨ha,(hσ β).symm.trans hb'⟩

private noncomputable def fixed3 : Subfield F :=
  (((FiniteField.frobeniusAlgEquivOfAlgebraic K F)^3).toRingHom).eqLocusField (RingHom.id F)

theorem mem_fixed3 (x:F) :
    x∈fixed3 K F ↔ x^(Fintype.card K)^3=x := by
  rw [fixed3,RingHom.mem_eqLocusField]
  change (((FiniteField.frobeniusAlgEquivOfAlgebraic K F)^3) x)=x ↔ _
  rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

private noncomputable def fixedMap : K→+*fixed3 K F :=
  (algebraMap K F).codRestrict (fixed3 K F)
    (by
      intro x
      rw [fixed3,RingHom.mem_eqLocusField]
      exact (((FiniteField.frobeniusAlgEquivOfAlgebraic K F)^3).commutes x))

theorem fixed3_card_le :
    letI : Fintype (fixed3 K F) := Fintype.ofFinite _
    Fintype.card (fixed3 K F)≤Fintype.card K^3 := by
  classical
  letI : Fintype (fixed3 K F) := Fintype.ofFinite _
  let f:Polynomial F:=X^(Fintype.card K)^3-X
  have hf:f≠0:=FiniteField.X_pow_card_pow_sub_X_ne_zero F (by decide : 3≠0) Fintype.one_lt_card
  let S : Finset F:=univ.image (fun x:fixed3 K F=>(x:F))
  have hcard:S.card=Fintype.card (fixed3 K F):=by
    simp [S,card_image_of_injective _ Subtype.val_injective]
  have hsub:S.val⊆f.roots:=by
    intro x hx
    change x∈S at hx
    obtain ⟨y,_,rfl⟩:=mem_image.mp hx
    have hh: (y:F)^(Fintype.card K)^3=y := (mem_fixed3 K F y).mp y.property
    apply (mem_roots hf).mpr
    simp [f,IsRoot.def,hh]
  have hc:=card_le_degree_of_subset_roots hsub
  rw [hcard,show f.natDegree=Fintype.card K^3 from
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq F (by decide : 3≠0) Fintype.one_lt_card] at hc
  exact hc

/- Descent requires only that a three-dimensional linear map has its
coefficients in the cubic fixed field and is injective. -/
theorem linear_norm_fixed_coordinates
    (a β:F) (ha:a^(Fintype.card K)^3=a) (hb:β^(Fintype.card K)^3=β)
    (A:K) (hA:A≠0) (H:(Fin 3→K)→K)
    (hani:∀ x:Fin 3→K,x≠0→H x≠0)
    (hnorm:∀ x:Fin 3→K,
      let l:=algebraMap K F (x 2)-a*algebraMap K F (x 0)-β*algebraMap K F (x 1)
      algebraMap K F (H x)=algebraMap K F A*l*l^(Fintype.card K)*l^(Fintype.card K)^2) :
    letI : Fintype (fixed3 K F) := Fintype.ofFinite _
    ∃ L:(Fin 3→K)→fixed3 K F,
      Function.Bijective L ∧ Fintype.card (fixed3 K F)=Fintype.card K^3 ∧
      (∀ x y,L (x+y)=L x+L y) ∧
      (∀ (c:K) x,L (c•x)=fixedMap K F c*L x) ∧
      (∀ x,fixedMap K F (H x)=fixedMap K F A*L x*(L x)^(Fintype.card K)*(L x)^(Fintype.card K)^2) := by
  classical
  letI : Fintype (fixed3 K F) := Fintype.ofFinite _
  let a' : fixed3 K F:=⟨a,(mem_fixed3 K F a).mpr ha⟩
  let b' : fixed3 K F:=⟨β,(mem_fixed3 K F β).mpr hb⟩
  let L : (Fin 3→K)→fixed3 K F:=fun x=>fixedMap K F (x 2)-a'*fixedMap K F (x 0)-b'*fixedMap K F (x 1)
  have hadd (x y:Fin 3→K):L (x+y)=L x+L y:=by
    simp [L,map_add]
    ring
  have hsub (x y:Fin 3→K):L (x-y)=L x-L y:=by
    simp [L,map_sub]
    ring
  have hn (x:Fin 3→K):fixedMap K F (H x)=fixedMap K F A*L x*(L x)^(Fintype.card K)*(L x)^(Fintype.card K)^2:=by
    apply Subtype.ext
    exact hnorm x
  have hinj:Function.Injective L:=by
    intro x y he
    by_contra hne
    have hxy:x-y≠0:=sub_ne_zero.mpr hne
    have hzero:L (x-y)=0:=by rw [hsub,he,sub_self]
    have h:=hn (x-y)
    rw [hzero,mul_zero,zero_mul,zero_mul] at h
    exact hani _ hxy ((fixedMap K F).injective (by simpa using h))
  have hle:=Fintype.card_le_of_injective L hinj
  have hcard0:Fintype.card (Fin 3→K)=Fintype.card K^3:=by simp
  rw [hcard0] at hle
  have hcard:=le_antisymm (fixed3_card_le K F) hle
  refine ⟨L,⟨hinj,?_⟩,hcard,hadd,?_,hn⟩
  · exact ((Fintype.bijective_iff_injective_and_card L).mpr ⟨hinj,hcard0.trans hcard.symm⟩).2
  · intro c x
    simp [L,Pi.smul_apply,map_mul]
    ring

end Green68CubicFrobeniusDescent

/- Verified source: Green68AnisotropicTernaryLineCore.lean; credit @eetswa7 with OpenAI Dot agents. -/

namespace Green68AnisotropicTernaryChart
open Finset MvPolynomial
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private noncomputable def line (F : MvPolynomial (ι) K) (x v : ι → K) : Polynomial K :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma eval_line (F : MvPolynomial (ι) K) (x v : ι → K) (t : K) :
    (line F x v).eval t = (MvPolynomial.eval <| x + t • v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [line]
  | add f g hf hg => simp [line, MvPolynomial.eval₂_add] at hf hg ⊢; rw [hf,hg]
  | mul_X f i hf =>
    simp [line, MvPolynomial.eval₂_mul] at hf ⊢
    rw [hf]
    congr 1
    simp [mul_comm]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma linear_degree (x v : K) : (Polynomial.C x + Polynomial.C v * Polynomial.X).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact (Polynomial.natDegree_C_mul_le ..).trans (by simp)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma linear_coeff (x v : K) : (Polynomial.C x + Polynomial.C v * Polynomial.X).coeff 1 = v := by
  simp

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_product (x v : ι → K) (m : ι →₀ ℕ) (s : Finset (ι)) :
    (∏ i ∈ s, (Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X)^m i).natDegree ≤
      ∑ i ∈ s, m i ∧
    (∏ i ∈ s, (Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X)^m i).coeff (∑ i ∈ s, m i) =
      ∏ i ∈ s, v i ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    have hdeg : ((Polynomial.C (x i)+Polynomial.C (v i)*Polynomial.X)^m i).natDegree ≤ m i := by
      simpa using Polynomial.natDegree_pow_le_of_le (m i) (linear_degree (x i) (v i))
    constructor
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdeg ih.1)
    · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg ih.1, ih.2]
      congr 1
      simpa [linear_coeff] using
        (Polynomial.coeff_pow_of_natDegree_le (m := m i) (linear_degree (x i) (v i)))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_degree_le (F : MvPolynomial (ι) K) (x v : ι → K) (h : F.totalDegree ≤ 3) :
    (line F x v).natDegree ≤ 3 := by
  classical
  rw [line,MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hmdeg := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdeg
  exact (Polynomial.natDegree_C_mul_le ..).trans ((line_product x v m univ).1.trans (hmdeg.trans h))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_coeff_three (F : MvPolynomial (ι) K) (x v : ι → K) (h : F.totalDegree ≤ 3) :
    (line F x v).coeff 3 = MvPolynomial.eval v (MvPolynomial.homogeneousComponent 3 F) := by
  classical
  rw [line,MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff,
    MvPolynomial.homogeneousComponent_apply, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.coeff_C_mul]
  have hmdeg := (MvPolynomial.le_totalDegree hm).trans h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdeg
  rw [Finsupp.degree_eq_sum]
  by_cases heq : (∑ i : ι, m i) = 3
  · rw [if_pos heq]
    have hh := (line_product x v m univ).2
    rw [heq] at hh
    rw [hh]
    simp [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  · rw [if_neg heq, Polynomial.coeff_eq_zero_of_natDegree_lt]
    · simp
    · exact (line_product x v m univ).1.trans_lt (lt_of_le_of_ne hmdeg heq)



set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem anisotropic_slice_linefree (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (G : MvPolynomial (Fin 4) (ZMod p)) (hG : G.totalDegree≤3)
    (P : MvPolynomial (Fin 3) (ZMod p))
    (han : ∀ a:Fin 3→ZMod p,a≠0→eval a P≠0)
    (hlead : ∀ a:Fin 3→ZMod p,eval ![0,a 0,a 1,a 2] (homogeneousComponent 3 G)=eval a P)
    (x:Fin 4→ZMod p) (a:Fin 3→ZMod p) (ha:a≠0) :
    ¬ (∀ t:ZMod p,eval (x+t • (![0,a 0,a 1,a 2]:Fin 4→ZMod p)) G=0) := by
  intro hz
  let v:Fin 4→ZMod p := ![0,a 0,a 1,a 2]
  let Q:=line G x v
  have hQ : Q.natDegree≤3 := line_degree_le G x v hG
  have hcoeff : Q.coeff 3≠0 := by
    change (line G x v).coeff 3≠0
    rw [line_coeff_three G x v hG,show eval v (homogeneousComponent 3 G)=eval a P from hlead a]
    exact han a ha
  have hQzero : Q=0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q
      (Function.injective_id (α:=ZMod p))
    · intro t
      exact (eval_line G x v t).trans (hz t)
    · simpa [ZMod.card] using hQ.trans_lt hp
  simp [hQzero] at hcoeff

end Green68AnisotropicTernaryChart


/- Verified source: Green68RootlessCubicQuadraticExtension.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- A rootless ternary homogeneous cubic over K has no projective zero in
a quadratic extension. A nonrational quadratic point and its conjugate
would force a K-rational intersection of their secant line with the cubic.
This is an algebraic obstruction, not a Hasse-Weil theorem. Credit @eetswa7
with OpenAI Dot agents. -/
namespace Green68RootlessCubicQuadraticExtension
open Finset MvPolynomial Green68AnisotropicTernaryChart
variable {K E:Type*} [Field K] [Field E] [Algebra K E]

theorem aeval_line (P:MvPolynomial (Fin 3) K) (a b:Fin 3→K) (α:E) :
    Polynomial.aeval α (line P a b) =
    eval₂ (algebraMap K E) (fun i=>algebraMap K E (a i)+α*algebraMap K E (b i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [line]
  | add f g hf hg => simp [line,MvPolynomial.eval₂_add] at hf hg ⊢; rw [hf,hg]
  | mul_X f i hf =>
    simp [line,MvPolynomial.eval₂_mul] at hf ⊢
    rw [hf]
    ring

lemma eval2_map (P:MvPolynomial (Fin 3) K) (b:Fin 3→K) :
    eval₂ (algebraMap K E) (fun i=>algebraMap K E (b i)) P=algebraMap K E (eval b P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [MvPolynomial.eval₂_add,hf,hg,map_add]
  | mul_X f i hf => simp [MvPolynomial.eval₂_mul,hf,map_mul]

lemma eval2_scale (P:MvPolynomial (Fin 3) K) (hP:P.IsHomogeneous 3)
    (s:E) (b:Fin 3→K) :
    eval₂ (algebraMap K E) (fun i=>s*algebraMap K E (b i)) P =
      s^3 * algebraMap K E (eval b P) := by
  classical
  rw [MvPolynomial.eval₂_eq',MvPolynomial.eval_eq',map_sum,mul_sum]
  apply sum_congr rfl
  intro m hm
  have hd : m 0+m 1+m 2=3 := by
    have he:=hP (mem_support_iff.mp hm)
    simp only [Finsupp.weight_apply,Pi.one_apply,smul_eq_mul,mul_one] at he
    change m.sum (fun _ n=>n)=3 at he
    simpa [Finsupp.sum_fintype,Fin.sum_univ_three] using he
  simp only [Fin.prod_univ_three,map_mul,map_pow,mul_pow]
  calc
    _ = s^(m 0+m 1+m 2) * (algebraMap K E (P.coeff m) *
      (algebraMap K E (b 0))^(m 0) * (algebraMap K E (b 1))^(m 1) * (algebraMap K E (b 2))^(m 2)) := by
      simp only [pow_add]; ring
    _ = _ := by rw [hd]; ring

theorem line_natDegree_three (P:MvPolynomial (Fin 3) K) (hP:P.IsHomogeneous 3)
    (a b:Fin 3→K) (hb:eval b P≠0) :
    (line P a b).natDegree=3 := by
  have hle:=line_degree_le P a b hP.totalDegree_le
  have hc:(line P a b).coeff 3≠0:=by
    rw [line_coeff_three P a b hP.totalDegree_le,homogeneousComponent_eq_self hP]
    exact hb
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)

lemma line_linear_quotient_root (P:MvPolynomial (Fin 3) K) (hP:P.IsHomogeneous 3)
    (a b:Fin 3→K) (hb:eval b P≠0) (α:E)
    (hα:(minpoly K α).natDegree=2)
    (h:Polynomial.aeval α (line P a b)=0) :
    ∃ r:K,eval (a+r•b) P=0 := by
  obtain ⟨Q,hQ⟩:=minpoly.dvd K α h
  have hd:=line_natDegree_three P hP a b hb
  have hn : line P a b≠0:=by intro he; rw [he,Polynomial.natDegree_zero] at hd; omega
  have hmin:(minpoly K α)≠0:=by intro he; rw [he,Polynomial.natDegree_zero] at hα; omega
  have hQ0:Q≠0:=by intro he; apply hn; rw [hQ,he,mul_zero]
  have hdeg:Q.natDegree=1:=by
    rw [hQ,Polynomial.natDegree_mul hmin hQ0,hα] at hd
    omega
  obtain ⟨u,v,he⟩:=Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg.le
  have hu:u≠0:=by
    intro hu
    rw [he,hu] at hdeg
    simp at hdeg
  let r:= -v/u
  have hr:Q.eval r=0:=by
    rw [he]
    simp [r]
    field_simp [hu]
    ring
  refine ⟨r,?_⟩
  rw [←eval_line P a b r,hQ,Polynomial.eval_mul,hr,mul_zero]

/- No zero whose coordinates lie in the K-span of 1 and an element
of minimal degree 2. -/
theorem no_root_repr (P:MvPolynomial (Fin 3) K) (hP:P.IsHomogeneous 3)
    (hr:∀ v:Fin 3→K,v≠0→eval v P≠0)
    (α:E) (hα:(minpoly K α).natDegree=2) (a b:Fin 3→K)
    (hv:(fun i=>algebraMap K E (a i)+α*algebraMap K E (b i))≠(0:Fin 3→E)) :
    eval₂ (algebraMap K E) (fun i=>algebraMap K E (a i)+α*algebraMap K E (b i)) P≠0 := by
  intro he
  by_cases hb:b=0
  · have ha:a≠0:=by intro ha; apply hv; funext i; simp [ha,hb]
    have hEval : eval₂ (algebraMap K E) (fun i=>algebraMap K E (a i)) P=0:=by simpa [hb] using he
    rw [eval2_map P a] at hEval
    exact hr a ha ((algebraMap K E).injective (by simpa using hEval))
  · have hL:Polynomial.aeval α (line P a b)=0:=(aeval_line P a b α).trans he
    obtain ⟨r,hroot⟩:=line_linear_quotient_root P hP a b (hr b hb) α hα hL
    have hac:a+r•b=0:=by
      by_contra hne
      exact hr _ hne hroot
    have hcoords(i:Fin 3):a i= -r*b i := by
      have hi:=congrFun hac i
      change a i+r*b i=0 at hi
      linear_combination hi
    have hmap : (fun i=>algebraMap K E (a i)+α*algebraMap K E (b i)) =
        fun i=>(α-algebraMap K E r)*algebraMap K E (b i) := by
      funext i; rw [hcoords]; simp; ring
    rw [hmap,eval2_scale P hP] at he
    have hs:α-algebraMap K E r≠0:=by
      intro hs
      have hh:α∈(algebraMap K E).range:=⟨r,(sub_eq_zero.mp hs).symm⟩
      have ho: (minpoly K α).natDegree=1:=minpoly.natDegree_eq_one_iff.mpr hh
      omega
    have hmap0:algebraMap K E (eval b P)≠0:=by
      intro hz; exact hr b hb ((algebraMap K E).injective (by simpa using hz))
    exact (mul_ne_zero (pow_ne_zero _ hs) hmap0) he

theorem quadratic_extension_no_root [FiniteDimensional K E]
    (hE:Module.finrank K E=2)
    (P:MvPolynomial (Fin 3) K) (hP:P.IsHomogeneous 3)
    (hr:∀ v:Fin 3→K,v≠0→eval v P≠0)
    (x:Fin 3→E) (hx:x≠0) :
    eval₂ (algebraMap K E) x P ≠0 := by
  classical
  by_cases hall:∀ i,x i∈(algebraMap K E).range
  · choose a ha using hall
    have ha':x=fun i=>algebraMap K E (a i):=funext (fun i=>(ha i).symm)
    have ha0:a≠0:=by intro h;apply hx;rw [ha',h];funext i;simp
    rw [ha',eval2_map P a]
    intro hz; exact hr a ha0 ((algebraMap K E).injective (by simpa using hz))
  · push_neg at hall
    obtain ⟨i,hi⟩:=hall
    let α:=x i
    have hα:α∉(algebraMap K E).range:=hi
    have hdeg:(minpoly K α).natDegree=2:=by
      apply le_antisymm ((minpoly.natDegree_le α).trans hE.le)
      exact (minpoly.two_le_natDegree_iff (Algebra.IsIntegral.isIntegral α)).2 hα
    have hli:LinearIndependent K ![(1:E),α]:=by
      rw [LinearIndependent.pair_iff' (by exact one_ne_zero)]
      intro r hh
      apply hα
      exact ⟨r,by simpa [Algebra.smul_def] using hh⟩
    let B:=basisOfLinearIndependentOfCardEqFinrank' (K:=K) ![(1:E),α] hli (by simpa using hE.symm)
    let a:Fin 3→K:=fun i=>B.repr (x i) 0
    let b:Fin 3→K:=fun i=>B.repr (x i) 1
    have hrepr: (fun i=>algebraMap K E (a i)+α*algebraMap K E (b i))=x:=by
      funext i
      have hh:=B.sum_repr (x i)
      simp [Fin.sum_univ_two,B,Algebra.smul_def] at hh
      simpa [a,b,B,Algebra.smul_def,mul_comm] using hh
    rw [←hrepr]
    exact no_root_repr P hP hr α hdeg a b (by rw [hrepr];exact hx)

end Green68RootlessCubicQuadraticExtension

/- Verified source: Green68LinearRootNormChart.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI-assisted). A linear root over a finite extension
of a rootless homogeneous ternary cubic determines its norm expression
on the entire base projective plane, including the missing infinity line. -/
namespace Green68LinearRootNormChart
open Polynomial Finset Green68CubicFrobeniusDescent
open Green68RootlessCubicQuadraticExtension
open Green68AnisotropicTernaryChart

variable {F:Type*} [Field F]

theorem three_cubic_roots_factor (b c d r s t:F)
    (hrs:r≠s) (hrt:r≠t) (hst:s≠t)
    (hr:r^3+b*r^2+c*r+d=0)
    (hs:s^3+b*s^2+c*s+d=0)
    (ht:t^3+b*t^2+c*t+d=0) (z:F) :
    z^3+b*z^2+c*z+d=(z-r)*(z-s)*(z-t) := by
  have h1 : (r-s)*(r^2+r*s+s^2+b*(r+s)+c)=0 := by linear_combination hr-hs
  have h2 : (r-t)*(r^2+r*t+t^2+b*(r+t)+c)=0 := by linear_combination hr-ht
  have h1' := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hrs)
  have h2' := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hrt)
  have h3 : (s-t)*(r+s+t+b)=0 := by linear_combination h1'-h2'
  have h3' := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hst)
  have hb : b=-(r+s+t) := by linear_combination h3'
  have hc : c=r*s+s*t+t*r := by rw [hb] at h1'; linear_combination h1'
  have hd : d=-(r*s*t) := by rw [hb,hc] at hr; linear_combination hr
  rw [hb,hc,hd]
  ring

variable (K F:Type*) [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F]
  [FiniteDimensional K F]

theorem cubic_norm_factor (b c d:K) (hno:∀ t:K,t^3+b*t^2+c*t+d≠0)
    (r:F) (hr:r^3+(algebraMap K F) b*r^2+(algebraMap K F) c*r+(algebraMap K F) d=0) (z:K) :
    (algebraMap K F) (z^3+b*z^2+c*z+d)=((algebraMap K F) z-r)*((algebraMap K F) z-r)^(Fintype.card K)*((algebraMap K F) z-r)^(Fintype.card K)^2 := by
  have hfix:=Green68NormOneFinite.sigma_fixes K F
  have hord:(Green68NormOneFinite.sigma K F) ((Green68NormOneFinite.sigma K F) ((Green68NormOneFinite.sigma K F) r))=r:=by
    simp only [Green68NormOneFinite.sigma_apply,←pow_mul]
    rw [show Fintype.card K*Fintype.card K*Fintype.card K=Fintype.card K^3 by ring]
    exact cubic_root_frob3 K F b c d hno r hr
  have hns:(Green68NormOneFinite.sigma K F) r≠r:=by
    intro he
    obtain ⟨x,hx⟩:=Green68NormOneFinite.sigma_fixed K F r he
    apply hno x
    apply ((algebraMap K F)).injective
    simpa [hx] using hr
  have hnt:r≠(Green68NormOneFinite.sigma K F) ((Green68NormOneFinite.sigma K F) r):=by
    intro hh
    exact hns ((congrArg (Green68NormOneFinite.sigma K F) hh).trans hord)
  have hst:(Green68NormOneFinite.sigma K F) r≠(Green68NormOneFinite.sigma K F) ((Green68NormOneFinite.sigma K F) r):=fun h=>hns (((Green68NormOneFinite.sigma K F)).injective h).symm
  have hs:((Green68NormOneFinite.sigma K F) r)^3+(algebraMap K F) b*((Green68NormOneFinite.sigma K F) r)^2+(algebraMap K F) c*(Green68NormOneFinite.sigma K F) r+(algebraMap K F) d=0:=by
    simpa only [map_add,map_mul,map_pow,hfix,map_zero] using congrArg (Green68NormOneFinite.sigma K F) hr
  have ht:((Green68NormOneFinite.sigma K F) ((Green68NormOneFinite.sigma K F) r))^3+(algebraMap K F) b*((Green68NormOneFinite.sigma K F) ((Green68NormOneFinite.sigma K F) r))^2+(algebraMap K F) c*(Green68NormOneFinite.sigma K F) ((Green68NormOneFinite.sigma K F) r)+(algebraMap K F) d=0:=by
    simpa only [map_add,map_mul,map_pow,hfix,map_zero] using congrArg (Green68NormOneFinite.sigma K F) hs
  have hh:=three_cubic_roots_factor ((algebraMap K F) b) ((algebraMap K F) c) ((algebraMap K F) d) r ((Green68NormOneFinite.sigma K F) r) ((Green68NormOneFinite.sigma K F) ((Green68NormOneFinite.sigma K F) r))
    (Ne.symm hns) hnt hst hr hs ht ((algebraMap K F) z)
  have hp1:((algebraMap K F) z-r)^Fintype.card K=(algebraMap K F) z-(Green68NormOneFinite.sigma K F) r:=by
    rw [←Green68NormOneFinite.sigma_apply,map_sub,hfix]
  have hp2:((algebraMap K F) z-r)^(Fintype.card K)^2=(algebraMap K F) z-(Green68NormOneFinite.sigma K F) ((Green68NormOneFinite.sigma K F) r):=by
    rw [pow_two,pow_mul,hp1,←Green68NormOneFinite.sigma_apply,map_sub,hfix]
  simpa [hp1,hp2] using hh

theorem homogeneous_scale (H:MvPolynomial (Fin 3) K) (hH:H.IsHomogeneous 3)
    (t:K) (x:Fin 3→K) : (algebraMap K F) (MvPolynomial.eval (t•x) H)=((algebraMap K F) t)^3*(algebraMap K F) (MvPolynomial.eval x H) := by
  rw [←eval2_map]
  have he:(fun j=>(algebraMap K F) ((t•x) j))=fun j=>(algebraMap K F) t*(algebraMap K F) (x j):=by funext j; simp [Pi.smul_apply,map_mul]
  rw [he,eval2_scale H hH]

theorem norm_at_nonzero_first
    (H:MvPolynomial (Fin 3) K) (hH:H.IsHomogeneous 3)
    (A:K) (b c d:Polynomial K) (a β:F)
    (hchart:∀ t z:K,MvPolynomial.eval ![1,t,z] H=A*(z^3+b.eval t*z^2+c.eval t*z+d.eval t))
    (hno:∀ t z:K,z^3+b.eval t*z^2+c.eval t*z+d.eval t≠0)
    (hroot:∀ t:K,(a+β*(algebraMap K F) t)^3+(algebraMap K F) (b.eval t)*(a+β*(algebraMap K F) t)^2+(algebraMap K F) (c.eval t)*(a+β*(algebraMap K F) t)+(algebraMap K F) (d.eval t)=0)
    (x:Fin 3→K) (hx:x 0≠0) :
    let l:=(algebraMap K F) (x 2)-a*(algebraMap K F) (x 0)-β*(algebraMap K F) (x 1)
    (algebraMap K F) (MvPolynomial.eval x H)=(algebraMap K F) A*l*l^(Fintype.card K)*l^(Fintype.card K)^2 := by
  let t:=x 1/x 0
  let z:=x 2/x 0
  let r:=a+β*(algebraMap K F) t
  let g:=(algebraMap K F) z-r
  have hx' : x=(x 0) • (![1,t,z]:Fin 3→K) := by
    funext j
    fin_cases j
    · simp
    · simp [t,Pi.smul_apply,mul_div_cancel₀,mul_comm,hx]
    · simp [z,Pi.smul_apply,mul_div_cancel₀,mul_comm,hx]
  have hs:=homogeneous_scale K F H hH (x 0) (![1,t,z]:Fin 3→K)
  have hn:=cubic_norm_factor K F (b.eval t) (c.eval t) (d.eval t) (hno t) r (hroot t) z
  have hL:(algebraMap K F) (x 2)-a*(algebraMap K F) (x 0)-β*(algebraMap K F) (x 1)=(algebraMap K F) (x 0)*g:=by
    dsimp [g,r,t,z]
    simp only [map_div₀]
    have h0:((algebraMap K F) (x 0))≠0:=(map_ne_zero_iff (algebraMap K F) ((algebraMap K F)).injective).mpr hx
    field_simp
    ring
  rw [←hx',hchart,map_mul,hn] at hs
  dsimp only
  rw [hL,hs]
  have hf (u:K): ((algebraMap K F) u)^Fintype.card K=(algebraMap K F) u:=by rw [←map_pow,FiniteField.pow_card]
  have hf2 (u:K): ((algebraMap K F) u)^(Fintype.card K)^2=(algebraMap K F) u:=by rw [pow_two,pow_mul,hf,hf]
  rw [mul_pow,mul_pow,hf,hf2]
  ring

end Green68LinearRootNormChart

/- Verified source: Green68LinearRootNormFull.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI-assisted). Extend the verified affine norm chart
across x₀=0 by an exact degree-three root-count argument. -/
namespace Green68LinearRootNormFull
open Polynomial Finset Green68CubicFrobeniusDescent
open Green68LinearRootNormChart Green68AnisotropicTernaryChart

variable (K F:Type*) [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F]
  [FiniteDimensional K F]

theorem polynomial_zero_nonzero_labels (hp:4<Fintype.card K) (Q:Polynomial F)
    (hdeg:Q.natDegree≤3) (heval:∀ t:K,t≠0→Q.eval ((algebraMap K F) t)=0) : Q=0 := by
  classical
  by_contra hQ
  let R : Finset F := (univ.erase (0:K)).image (algebraMap K F)
  have hcard:R.card=Fintype.card K-1:=by
    dsimp [R]
    rw [card_image_of_injective _ ((algebraMap K F)).injective, card_erase_of_mem (mem_univ _),card_univ]
  have hsub:R.val⊆Q.roots:=by
    intro x hx
    change x∈R at hx
    obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
    exact (mem_roots hQ).mpr (heval t (mem_erase.mp ht).1)
  have hc:=card_le_degree_of_subset_roots hsub
  rw [hcard] at hc
  omega

theorem norm_all_points
    (hp:4<Fintype.card K)
    (H:MvPolynomial (Fin 3) K) (hH:H.IsHomogeneous 3)
    (A:K) (b c d:Polynomial K) (a β:F)
    (hchart:∀ t z:K,MvPolynomial.eval ![1,t,z] H=A*(z^3+b.eval t*z^2+c.eval t*z+d.eval t))
    (hno:∀ t z:K,z^3+b.eval t*z^2+c.eval t*z+d.eval t≠0)
    (hroot:∀ t:K,(a+β*(algebraMap K F) t)^3+(algebraMap K F) (b.eval t)*(a+β*(algebraMap K F) t)^2+(algebraMap K F) (c.eval t)*(a+β*(algebraMap K F) t)+(algebraMap K F) (d.eval t)=0)
    (x:Fin 3→K) :
    let l:=(algebraMap K F) (x 2)-a*(algebraMap K F) (x 0)-β*(algebraMap K F) (x 1)
    (algebraMap K F) (MvPolynomial.eval x H)=(algebraMap K F) A*l*l^(Fintype.card K)*l^(Fintype.card K)^2 := by
  by_cases hx:x 0≠0
  · exact norm_at_nonzero_first K F H hH A b c d a β hchart hno hroot x hx
  · have hx0:x 0=0:=not_ne_iff.mp hx
    let v:Fin 3→K:=![1,0,0]
    let P:Polynomial F:=(line H x v).map (algebraMap K F)
    let L:Polynomial F:=C ((algebraMap K F) (x 2)-β*(algebraMap K F) (x 1))-C a*X
    let L1:=L.map ((Green68NormOneFinite.sigma K F) : F→+*F)
    let L2:=L1.map ((Green68NormOneFinite.sigma K F) : F→+*F)
    let Q:=P-C ((algebraMap K F) A)*L*L1*L2
    have hPd:P.natDegree≤3:=by
      dsimp only [P]
      rw [natDegree_map_eq_of_injective ((algebraMap K F)).injective]
      exact line_degree_le H x v hH.totalDegree_le
    have hLd:L.natDegree≤1:=by
      dsimp [L]
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · rw [natDegree_C]; decide
      · exact (natDegree_C_mul_le ..).trans (by simp)
    have hL1d:L1.natDegree≤1:=by
      dsimp [L1]
      rw [natDegree_map_eq_of_injective (f:=((Green68NormOneFinite.sigma K F) : F→+*F)) ((Green68NormOneFinite.sigma K F)).injective]
      exact hLd
    have hL2d:L2.natDegree≤1:=by
      dsimp [L2]
      rw [natDegree_map_eq_of_injective (f:=((Green68NormOneFinite.sigma K F) : F→+*F)) ((Green68NormOneFinite.sigma K F)).injective]
      exact hL1d
    have hQd:Q.natDegree≤3:=by
      dsimp [Q]
      apply (natDegree_sub_le _ _).trans
      apply max_le hPd
      apply natDegree_mul_le.trans
      have h0: (C ((algebraMap K F) A)*L).natDegree≤1 := (natDegree_C_mul_le ..).trans hLd
      have h1: (C ((algebraMap K F) A)*L*L1).natDegree≤2 := natDegree_mul_le.trans (by omega)
      omega
    have hP (t:K):P.eval ((algebraMap K F) t)=(algebraMap K F) (MvPolynomial.eval (x+t•v) H):=by
      dsimp only [P]
      rw [eval_map_apply,eval_line]
    have hL (t:K):L.eval ((algebraMap K F) t)=(algebraMap K F) ((x+t•v) 2)-a*(algebraMap K F) ((x+t•v) 0)-β*(algebraMap K F) ((x+t•v) 1):=by
      simp [L,v,Pi.add_apply,Pi.smul_apply,hx0]
      ring
    have hL1 (t:K): L1.eval ((algebraMap K F) t)=(L.eval ((algebraMap K F) t))^(Fintype.card K):=by
      dsimp only [L1]
      have he:=eval_map_apply (f:=((Green68NormOneFinite.sigma K F) : F→+*F)) (p:=L) ((algebraMap K F) t)
      change eval ((Green68NormOneFinite.sigma K F) ((algebraMap K F) t)) (Polynomial.map ((Green68NormOneFinite.sigma K F) : F→+*F) L)=(Green68NormOneFinite.sigma K F) (eval ((algebraMap K F) t) L) at he
      rw [Green68NormOneFinite.sigma_fixes K F t,Green68NormOneFinite.sigma_apply] at he
      exact he
    have hL2 (t:K): L2.eval ((algebraMap K F) t)=(L.eval ((algebraMap K F) t))^(Fintype.card K)^2:=by
      dsimp only [L2]
      have he:=eval_map_apply (f:=((Green68NormOneFinite.sigma K F) : F→+*F)) (p:=L1) ((algebraMap K F) t)
      change eval ((Green68NormOneFinite.sigma K F) ((algebraMap K F) t)) (Polynomial.map ((Green68NormOneFinite.sigma K F) : F→+*F) L1)=(Green68NormOneFinite.sigma K F) (eval ((algebraMap K F) t) L1) at he
      rw [Green68NormOneFinite.sigma_fixes K F t,Green68NormOneFinite.sigma_apply,hL1,←pow_mul,←pow_two] at he
      exact he
    have hQ0 : Q=0 := by
      apply polynomial_zero_nonzero_labels K F hp Q hQd
      intro t ht
      have hxt : (x+t•v) 0≠0:=by simpa [v,Pi.add_apply,Pi.smul_apply,hx0] using ht
      have he:=norm_at_nonzero_first K F H hH A b c d a β hchart hno hroot (x+t•v) hxt
      dsimp only [Q]
      simp only [eval_sub,eval_mul,eval_C,hP,hL2,hL1,hL]
      exact sub_eq_zero.mpr he
    have he := congrArg (Polynomial.eval ((algebraMap K F) (0:K))) hQ0
    dsimp only [Q] at he
    simp only [eval_sub,eval_mul,eval_C,eval_zero,hP,hL2,hL1,hL,zero_smul,add_zero] at he
    exact sub_eq_zero.mp he

end Green68LinearRootNormFull

/- Verified source: Green68NormFromLinearRoot.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI-assisted). Exact ternary cubic norm-form descent
from a linear root over any finite field extension. -/
namespace Green68NormFromLinearRoot
open Polynomial Green68LinearRootNormFull Green68CubicFrobeniusDescent

private def TernaryNorm (p:ℕ) [Fact p.Prime] (H:MvPolynomial (Fin 3) (ZMod p)) : Prop :=
  ∃ (E:Type) (hE:Field E) (hEfin:Fintype E),
    letI : Field E := hE
    letI : Fintype E := hEfin
    ∃ (_:CharP E p) (i:ZMod p→+*E),
      Fintype.card E=p^3 ∧
      ∃ L:(Fin 3→ZMod p)→E,
        Function.Bijective L ∧
        (∀ x y,L (x+y)=L x+L y) ∧
        (∀ (a:ZMod p) x,L (a • x)=i a*L x) ∧
        ∃ A:ZMod p,A≠0 ∧
          ∀ x:Fin 3→ZMod p,
            i (MvPolynomial.eval x H) = i A*L x*(L x)^p*(L x)^(p^2)

theorem norm_from_linear_root (p:ℕ) [Fact p.Prime] (hp:4<p)
    (H:MvPolynomial (Fin 3) (ZMod p)) (hH:H.IsHomogeneous 3)
    (hani:∀ x:Fin 3→ZMod p,x≠0→MvPolynomial.eval x H≠0)
    (A:ZMod p) (hA:A≠0) (b c d:Polynomial (ZMod p))
    (hchart:∀ t z:ZMod p,MvPolynomial.eval ![1,t,z] H=A*(z^3+b.eval t*z^2+c.eval t*z+d.eval t))
    (F:Type) [Field F] [Fintype F] (i:ZMod p→+*F) (a β:F)
    (hroot:∀ t:ZMod p,(a+β*i t)^3+i (b.eval t)*(a+β*i t)^2+i (c.eval t)*(a+β*i t)+i (d.eval t)=0) :
    TernaryNorm p H := by
  classical
  letI : Algebra (ZMod p) F:=i.toAlgebra
  letI : FiniteDimensional (ZMod p) F:=Module.Finite.of_finite
  have hno:∀ t z:ZMod p,z^3+b.eval t*z^2+c.eval t*z+d.eval t≠0:=by
    intro t z hz
    have hn: (![1,t,z]:Fin 3→ZMod p)≠0:=by
      intro he
      have h0:=congrFun he 0
      simp at h0
    exact hani _ hn (by rw [hchart,hz,mul_zero])
  have hroot' : ∀ t:ZMod p,(a+β*algebraMap (ZMod p) F t)^3+
      algebraMap (ZMod p) F (b.eval t)*(a+β*algebraMap (ZMod p) F t)^2+
      algebraMap (ZMod p) F (c.eval t)*(a+β*algebraMap (ZMod p) F t)+
      algebraMap (ZMod p) F (d.eval t)=0 := hroot
  have ⟨ha,hb⟩:=linear_root_coefficients_fixed (ZMod p) F b c d a β hno hroot'
  have hcard:4<Fintype.card (ZMod p):=by simpa [ZMod.card] using hp
  have hnorm:=norm_all_points (ZMod p) F hcard H hH A b c d a β hchart hno hroot'
  let E:=fixed3 (ZMod p) F
  letI : Fintype E:=Fintype.ofFinite _
  let j : ZMod p→+*E := fixedMap (ZMod p) F
  letI : CharP E p:=charP_of_injective_ringHom j.injective p
  obtain ⟨L,hL,hEc,hadd,hsmul,hn⟩:=linear_norm_fixed_coordinates (ZMod p) F a β ha hb A hA
    (fun x=>MvPolynomial.eval x H) hani hnorm
  refine ⟨E,inferInstance,inferInstance,inferInstance,j,?_,L,hL,hadd,hsmul,A,hA,?_⟩
  · simpa [ZMod.card] using hEc
  · simpa [ZMod.card] using hn

end Green68NormFromLinearRoot

/- Verified source: Green68ModTwoLinearRoot.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI-assisted). Explicit p ≡ 2 mod 3
linear-root construction via conjugate quadratic Cardano resolvents. -/
namespace Green68ModTwoLinearRoot
open Polynomial Green68QuadraticCardanoBase Green68CardanoResolvent
open Green68NormOneFinite Green68CardanoLinearRoot Green68CubicDiscriminantSquare

variable {p:ℕ} [Fact p.Prime]

theorem cube_surjective_mod_two (n:ℕ) (hmod:p=3*n+2) (a:ZMod p) :
    ∃ u:ZMod p,u^3=a := by
  by_cases ha:a=0
  · exact ⟨0,by simp [ha]⟩
  · refine ⟨(a^n)⁻¹,?_⟩
    have hh:3*n+1=p-1:=by omega
    have h:=ZMod.pow_card_sub_one_eq_one ha
    have h' : a^ (3*n+1)=1 := by rw [hh];exact h
    rw [show 3*n+1=n*3+1 by omega,pow_add,pow_mul,pow_one] at h'
    rw [inv_pow]
    apply mul_right_cancel₀ (pow_ne_zero 3 (pow_ne_zero n ha))
    rw [inv_mul_cancel₀ (pow_ne_zero 3 (pow_ne_zero n ha))]
    simpa [mul_comm] using h'.symm

theorem depP_nonzero (hp:3<p) (n:ℕ) (hmod:p=3*n+2)
    (b c d:Polynomial (ZMod p)) (hno:∀ t z:ZMod p,z^3+b.eval t*z^2+c.eval t*z+d.eval t≠0) :
    depP b c≠0 := by
  intro hp0
  have hP:depP (b.eval 0) (c.eval 0)=0:=by
    have h:=congrArg (Polynomial.eval 0) hp0
    simpa [depP] using h
  obtain ⟨y,hy⟩:=cube_surjective_mod_two n hmod (-depQ (b.eval 0) (c.eval 0) (d.eval 0))
  have hy':y^3+3*depP (b.eval 0) (c.eval 0)*y+depQ (b.eval 0) (c.eval 0) (d.eval 0)=0:=by
    rw [hy,hP,mul_zero,zero_mul,add_zero,neg_add_cancel]
  have h3:(3:ZMod p)≠0:=by exact_mod_cast ncast_ne_zero 3 (by decide) hp
  exact hno 0 _ (original_root_of_depressed _ _ _ _ h3 hy')

theorem mod_two_linear_root (hp:4<p) (n:ℕ) (hmod:p=3*n+2)
    (b c d δ:Polynomial (ZMod p))
    (hb:b.natDegree≤1) (hc:c.natDegree≤2) (hd:d.natDegree≤3)
    (hδ:δ^2=cubicDisc b c d)
    (hno:∀ t z:ZMod p,z^3+b.eval t*z^2+c.eval t*z+d.eval t≠0) :
    ∃ (F:Type) (hF:Field F) (hfin:Fintype F),
      letI : Field F := hF
      letI : Fintype F := hfin
      ∃ (i:ZMod p→+*F) (a β:F),
        ∀ t:ZMod p,(a+β*i t)^3+i (b.eval t)*(a+β*i t)^2+i (c.eval t)*(a+β*i t)+i (d.eval t)=0 := by
  classical
  let K:=ZMod p
  let f:Polynomial K:=X^2-C (-3)
  have hfd:f.natDegree=2:=natDegree_X_pow_sub_C
  have hf:Irreducible f:=by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hfd];decide)
    intro x hx
    exact neg_three_nonsquare_mod_two (by omega) n hmod x (sub_eq_zero.mp (by simpa [f,IsRoot.def] using hx))
  letI : Fact (Irreducible f):=⟨hf⟩
  let E:=AdjoinRoot f
  letI : Field E:=inferInstanceAs (Field (AdjoinRoot f))
  letI : Module.Finite K E:=Module.Finite.of_basis (AdjoinRoot.powerBasis hf.ne_zero).basis
  letI : Finite E:=Module.finite_of_finite K
  letI : Fintype E:=Fintype.ofFinite E
  let s:E:=AdjoinRoot.root f
  let i:K→+*E:=algebraMap K E
  have hfr:Module.finrank K E=2:=by
    rw [(AdjoinRoot.powerBasis hf.ne_zero).finrank]
    exact hfd
  have hi3:i (3:K)=(3:E):=map_ofNat i 3
  have hs:s^2=-3:=by
    have hh:=AdjoinRoot.eval₂_root f
    change f.eval₂ i s=0 at hh
    have hs0:s^2+3=0:=by simpa [f,hi3] using hh
    linear_combination hs0
  let σ:=sigma K E
  have hsn:σ s≠s:=by
    intro he
    obtain ⟨x,hx⟩:=sigma_fixed K E s he
    apply neg_three_nonsquare_mod_two (by omega) n hmod x
    apply i.injective
    rw [map_pow,map_neg,hi3,hx]
    exact hs
  have hsσ:σ s=-s:=by
    have hss:(σ s)^2=-3:=by
      have he:=congrArg σ hs
      simpa only [map_pow,map_neg,map_ofNat] using he
    have he:(σ s-s)*(σ s+s)=0:=by linear_combination hss-hs
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hsn))
  have h2:(2:K)≠0:=by exact_mod_cast ncast_ne_zero 2 (by decide) (by omega)
  have h3:(3:K)≠0:=by exact_mod_cast ncast_ne_zero 3 (by decide) (by omega)
  have hpK:3<Fintype.card K:=by simpa [K,ZMod.card] using (show 3<p by omega)
  have hmodK:Fintype.card K=3*n+2:=by simpa [K,ZMod.card] using hmod
  have hP:=depP_nonzero (by omega) n hmod b c d hno
  obtain ⟨U,V,hsum,hprod,hV,hUd,hVd,⟨α,L,hα,hL,hLd,hUL⟩,hn⟩:=
    conjugate_resolvent_scalar K E hfr hpK n hmodK s hs hsσ h2 h3 b c d δ hb hc hd hδ hP hno
  have hLt:∃ t:K,L.eval (i t)≠0:=by
    by_contra! h
    apply hL
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero L i.injective h (hLd.trans_lt (by omega))
  have hαnc:¬∃ u:E,u^3=α:=by
    rintro ⟨u,hu⟩
    obtain ⟨t,ht⟩:=hLt
    apply hn t
    · rw [hUL,eval_mul,eval_C,eval_pow]
      exact mul_ne_zero hα (pow_ne_zero 3 ht)
    · refine ⟨u*L.eval (i t),?_⟩
      rw [mul_pow,hu,hUL,eval_mul,eval_C,eval_pow]
  have hnAll:∀ t:E,U.eval t≠0→¬∃ u:E,u^3=U.eval t:=by
    intro t ht
    rintro ⟨u,hu⟩
    have hLt:L.eval t≠0:=by intro he;apply ht; rw [hUL,eval_mul,eval_C,eval_pow,he];simp
    apply hαnc
    refine ⟨u/L.eval t,?_⟩
    rw [div_pow,hu,hUL,eval_mul,eval_C,eval_pow,mul_div_cancel_right₀ _ (pow_ne_zero 3 hLt)]
  have h3E:(3:E)≠0:=by
    rw [←map_ofNat i 3]
    exact (map_ne_zero_iff i i.injective).mpr h3
  have W0 : -depP (b.map i) (c.map i)≠0:=by
    have hmap:(depP b c).map i=depP (b.map i) (c.map i):=by simp [depP]
    rw [←hmap,neg_ne_zero]
    exact (Polynomial.map_ne_zero_iff i.injective).mpr hP
  have Wdeg:(-depP (b.map i) (c.map i)).natDegree≤2:=by
    rw [natDegree_neg]
    apply depP_degree
    · simpa [natDegree_map_eq_of_injective i.injective] using hb
    · simpa [natDegree_map_eq_of_injective i.injective] using hc
  have hbE:(b.map i).natDegree≤1:=by simpa [natDegree_map_eq_of_injective i.injective] using hb
  obtain ⟨F,hF,hfin,j,a,β,_,hroot⟩:=linear_root_of_scalar_resolvents
    (b.map i) (c.map i) (d.map i) U V L α hbE hLd hVd Wdeg hL hα h3E W0 hUL hsum hprod hnAll
  letI : Field F:=hF
  letI : Fintype F:=hfin
  refine ⟨F,hF,hfin,j.comp i,a,β,?_⟩
  intro t
  simpa only [RingHom.comp_apply,eval_map_apply] using hroot (i t)

end Green68ModTwoLinearRoot

/- Verified source: Green68AnisotropicModTwoNorm.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI-assisted). Full cubic norm classification of
anisotropic homogeneous ternary cubics for prime p≥230, p≡2 (mod 3).
The discriminant step, conjugate resolvents, linear root and Frobenius
descent are individually verified. -/
namespace Green68AnisotropicModTwoNorm
open Polynomial Green68NormFromLinearRoot Green68ModTwoLinearRoot
open Green68AnisotropicTernaryDiscriminant

theorem anisotropic_mod_two_norm (p:ℕ) [Fact p.Prime] (hp:230≤p)
    (n:ℕ) (hmod:p=3*n+2)
    (H:MvPolynomial (Fin 3) (ZMod p)) (hH:H.IsHomogeneous 3)
    (hani:∀ x:Fin 3→ZMod p,x≠0→MvPolynomial.eval x H≠0) : TernaryNorm p H := by
  obtain ⟨A,b,c,d,hA,hb,hc,hd,hchart,hsq⟩:=anisotropic_square_discriminant_full hp H hH hani
  obtain ⟨δ,hδ⟩:=(isSquare_iff_exists_sq _).mp hsq
  have hno:∀ t z:ZMod p,z^3+b.eval t*z^2+c.eval t*z+d.eval t≠0:=by
    intro t z hz
    have hn: (![1,t,z]:Fin 3→ZMod p)≠0:=by
      intro he
      have h0:=congrFun he 0
      simp at h0
    exact hani _ hn (by rw [hchart,hz,mul_zero])
  obtain ⟨F,hF,hfin,i,a,β,hroot⟩:=mod_two_linear_root (by omega : 4<p) n hmod b c d δ hb hc hd hδ.symm hno
  letI : Field F:=hF
  letI : Fintype F:=hfin
  exact norm_from_linear_root p (by omega) H hH hani A hA b c d hchart F i a β hroot

end Green68AnisotropicModTwoNorm

/- Verified source: Green68CardanoPolynomial.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Private modular integration of Cardano polynomial core and
prime-field square root of -3. Unverified draft. Credit @eetswa7. -/
namespace Green68CardanoPolynomial
open Polynomial Green68CardanoResolvent Green68CubicDiscriminantSquare

theorem sqrt_neg_three_of_mod_one (p:ℕ) [Fact p.Prime] (hp:3∣p-1):
    ∃ s:ZMod p,s^2=-3 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdvd:3∣Fintype.card (ZMod p)ˣ:=by rwa [ZMod.card_units]
  obtain ⟨u,hu⟩:=exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3 hdvd
  let w : ZMod p := u
  have hw : w^3=1:=by
    have he:=pow_orderOf_eq_one u
    rw [hu] at he
    have hh := congrArg (fun a:(ZMod p)ˣ=>(a:ZMod p)) he
    simpa [w] using hh
  have hw1:w≠1:=by
    intro he
    have hu1:u=1:=Units.ext he
    simp [hu1] at hu
  have hfac:(w-1)*(w^2+w+1)=0:=by linear_combination hw
  have hq: w^2+w+1=0:=(mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw1)
  exact ⟨2*w+1,by linear_combination 4*hq⟩

theorem rootless_mod_one_resolvents (p:ℕ) [Fact p.Prime] (hp:230≤p)
    (hupper:Green68CubicDiscriminantPolynomial.SquareUpperSix p) (hpmod:3∣p-1)
    (b c d:Polynomial (ZMod p)) (hb:b.natDegree≤1) (hc:c.natDegree≤2) (hd:d.natDegree≤3)
    (hno:∀ t z:ZMod p,z^3+b.eval t*z^2+c.eval t*z+d.eval t≠0) :
    ∃ U V:Polynomial (ZMod p),U.natDegree≤3 ∧ V.natDegree≤3 ∧
      U+V=-depQ b c d ∧ U*V=(-depP b c)^3 ∧
      (∀ t:ZMod p,U.eval t≠0→¬∃ u:ZMod p,u^3=U.eval t) ∧
      (∀ t:ZMod p,V.eval t≠0→¬∃ u:ZMod p,u^3=V.eval t) := by
  have hsq := Green68CubicDiscriminantPolynomial.rootless_cubic_family_square_discriminant hp hupper b c d hb hc hd hno
  obtain ⟨δ,hδ⟩ := (isSquare_iff_exists_sq _).mp hsq
  have hdeg:=Green68CubicDiscriminantPolynomial.cubicDisc_degree b c d hb hc hd
  rw [hδ,natDegree_pow] at hdeg
  have hδdeg:δ.natDegree≤3:=by omega
  obtain ⟨s,hs⟩:=sqrt_neg_three_of_mod_one p hpmod
  have hn (n:ℕ) (hnp:0<n) (hlt:n<p):(n:ZMod p)≠0:=by
    intro he
    exact (Nat.not_dvd_of_pos_of_lt hnp hlt) ((ZMod.natCast_eq_zero_iff n p).mp he)
  have h2:(2:ZMod p)≠0:=by exact_mod_cast hn 2 (by decide) (by omega)
  have h3:(3:ZMod p)≠0:=by exact_mod_cast hn 3 (by decide) (by omega)
  exact rootless_family_resolvents b c d hb hc hd δ hδdeg hδ.symm s hs h2 h3 hno

end Green68CardanoPolynomial


/- Verified source: Green68CardanoModOneLinear.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). For p=1 mod3 and p>=230, every
rootless monic cubic family of degrees 1,2,3 with nonzero depressed
linear coefficient has a linear root over a cubic field extension.
The pure depressed branch is excluded and handled separately. -/
namespace Green68CardanoModOneLinear
open Polynomial Green68CardanoResolvent Green68CardanoScalarCubes
open Green68CardanoPolynomial Green68CardanoLinearRoot

theorem cube_choice_prime (p:ℕ) [Fact p.Prime] (hp:7<p) :
    CubeChoice (ZMod p) := by
  intro A hA
  by_cases h:A=1
  · have h2:(2:ZMod p)≠0:=by
      intro he
      have hd:= (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast he)
      exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hd
    refine ⟨2,h2,?_⟩
    intro he
    rw [h] at he
    have hh:(7:ZMod p)=0:=by linear_combination he
    have hd:= (ZMod.natCast_eq_zero_iff 7 p).mp (by exact_mod_cast hh)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) hd
  · refine ⟨1,one_ne_zero,?_⟩
    intro he
    apply h
    simpa using he.symm

theorem depP_degree {K:Type*} [Field K] (b c:Polynomial K)
    (hb:b.natDegree≤1) (hc:c.natDegree≤2) :
    (-depP b c).natDegree≤2 := by
  rw [natDegree_neg]
  unfold depP
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply (natDegree_mul_le).trans
    have h0:(3:Polynomial K).natDegree=0:=by simp
    omega
  · simpa using natDegree_pow_le_of_le 2 hb

theorem rootless_mod_one_linear_root (p:ℕ) [Fact p.Prime] (hp:230≤p)
    (hupper:Green68CubicDiscriminantPolynomial.SquareUpperSix p) (hpmod:3∣p-1)
    (b c d:Polynomial (ZMod p)) (hb:b.natDegree≤1) (hc:c.natDegree≤2) (hd:d.natDegree≤3)
    (hno:∀ t z:ZMod p,z^3+b.eval t*z^2+c.eval t*z+d.eval t≠0)
    (hP:depP b c≠0) :
    ∃ (E:Type) (hE:Field E) (hfin:Fintype E),
      letI : Field E := hE
      letI : Fintype E := hfin
      ∃ (i:ZMod p→+*E) (r0 r1:E),Fintype.card E=p^3 ∧
        ∀ t:ZMod p,
          (r0+r1*i t)^3+i (b.eval t)*(r0+r1*i t)^2+
            i (c.eval t)*(r0+r1*i t)+i (d.eval t)=0 := by
  obtain ⟨U,V,hUdeg,hVdeg,hsum,hprod,hnoU,hnoV⟩:=
    rootless_mod_one_resolvents p hp hupper hpmod b c d hb hc hd hno
  have hW:(-depP b c)≠0:=neg_ne_zero.mpr hP
  have hWdeg:=depP_degree b c hb hc
  obtain ⟨A,L,⟨a,ha,rfl⟩,hLdeg,hL,hU⟩:=
    scalar_cube_of_product U V (-depP b c) hW hUdeg hVdeg hWdeg hprod
      (cube_choice_prime p (by omega)) hnoU
  have h3:(3:ZMod p)≠0:=by
    intro he
    have hh:((3:ℕ):ZMod p)=0:=by exact_mod_cast he
    have hdiv:=(ZMod.natCast_eq_zero_iff 3 p).mp hh
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hdiv
  obtain ⟨E,hE,hfin,hrest⟩:=
    linear_root_of_scalar_resolvents b c d U V L a hb hLdeg hVdeg hWdeg hL ha h3 hW hU hsum hprod hnoU
  letI : Field E := hE
  letI : Fintype E := hfin
  obtain ⟨i,r0,r1,hcard,hroot⟩:=hrest
  exact ⟨E,hE,hfin,i,r0,r1,by simpa [ZMod.card] using hcard,hroot⟩

end Green68CardanoModOneLinear


/- Verified source: Green68AnisotropicNormPartial.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI-assisted). Norm classification verified except
possibly the p≡1 mod3 pure depressed branch. -/
namespace Green68AnisotropicNormPartial
open Polynomial Green68NormFromLinearRoot Green68CardanoResolvent
open Green68AnisotropicTernaryDiscriminant Green68AnisotropicModTwoNorm

theorem mod_one_nonzero_linear_norm (p:ℕ) [Fact p.Prime] (hp:230≤p) (hmod:3∣p-1)
    (H:MvPolynomial (Fin 3) (ZMod p)) (hH:H.IsHomogeneous 3)
    (hani:∀ x:Fin 3→ZMod p,x≠0→MvPolynomial.eval x H≠0)
    (A:ZMod p) (hA:A≠0) (b c d:Polynomial (ZMod p))
    (hb:b.natDegree≤1) (hc:c.natDegree≤2) (hd:d.natDegree≤3)
    (hchart:∀ t z:ZMod p,MvPolynomial.eval ![1,t,z] H=A*(z^3+b.eval t*z^2+c.eval t*z+d.eval t))
    (hP:depP b c≠0) : TernaryNorm p H := by
  have hno:∀ t z:ZMod p,z^3+b.eval t*z^2+c.eval t*z+d.eval t≠0:=by
    intro t z hz
    have hn: (![1,t,z]:Fin 3→ZMod p)≠0:=by
      intro he
      have h0:=congrFun he 0
      simp at h0
    exact hani _ hn (by rw [hchart,hz,mul_zero])
  obtain ⟨F,hF,hfin,i,a,β,_,hroot⟩:=
    Green68CardanoModOneLinear.rootless_mod_one_linear_root p hp
    (Green68CubicDiscriminantPolynomial.squareUpperSix_of_stepanov p hp) hmod b c d hb hc hd hno hP
  letI : Field F:=hF
  letI : Fintype F:=hfin
  exact norm_from_linear_root p (by omega) H hH hani A hA b c d hchart F i a β hroot

theorem norm_or_pure_mod_one (p:ℕ) [Fact p.Prime] (hp:230≤p)
    (H:MvPolynomial (Fin 3) (ZMod p)) (hH:H.IsHomogeneous 3)
    (hani:∀ x:Fin 3→ZMod p,x≠0→MvPolynomial.eval x H≠0) :
    TernaryNorm p H ∨
      (3∣p-1 ∧ ∃ A:ZMod p,∃ b c d:Polynomial (ZMod p),A≠0 ∧ b.natDegree≤1 ∧
        c.natDegree≤2 ∧ d.natDegree≤3 ∧ depP b c=0 ∧
        ∀ t z:ZMod p,MvPolynomial.eval ![1,t,z] H=A*(z^3+b.eval t*z^2+c.eval t*z+d.eval t)) := by
  have hpr : p.Prime:=Fact.out
  have hnd : ¬3∣p := by
    intro h
    rcases (Nat.dvd_prime hpr).mp h with h|h
    · omega
    · omega
  have hn0:p%3≠0:=by intro he;exact hnd (Nat.dvd_iff_mod_eq_zero.mpr he)
  by_cases hm:p%3=2
  · left
    exact anisotropic_mod_two_norm p hp (p/3) (by omega) H hH hani
  · have hmod:3∣p-1:=by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      omega
    obtain ⟨A,b,c,d,hA,hb,hc,hd,hchart,hsq⟩:=anisotropic_square_discriminant_full hp H hH hani
    by_cases hP:depP b c=0
    · exact Or.inr ⟨hmod,A,b,c,d,hA,hb,hc,hd,hP,hchart⟩
    · exact Or.inl (mod_one_nonzero_linear_norm p hp hmod H hH hani A hA b c d hb hc hd hchart hP)

end Green68AnisotropicNormPartial

/- Verified source: Green68TernaryLeadingNormBridge.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI-assisted). Exact bridge from the projected
ternary leading form of a four-variable cubic to the norm classification. -/
namespace Green68TernaryLeadingNormBridge
open MvPolynomial Green68NormFromLinearRoot

variable (p:ℕ) [Fact p.Prime]

private noncomputable def selector : Fin 4→MvPolynomial (Fin 3) (ZMod p) :=
  ![0,X 0,X 1,X 2]

private noncomputable def leading (F:MvPolynomial (Fin 4) (ZMod p)) :
    MvPolynomial (Fin 3) (ZMod p) :=
  bind₁ (selector p) (homogeneousComponent 3 F)

theorem leading_homogeneous (F:MvPolynomial (Fin 4) (ZMod p)) :
    (leading p F).IsHomogeneous 3 := by
  have hh:(homogeneousComponent 3 F).IsHomogeneous 3:=homogeneousComponent_isHomogeneous _ _
  have hs:∀ j:Fin 4,(selector p j).IsHomogeneous 1:=by
    intro j
    fin_cases j <;> simp [selector, isHomogeneous_X, isHomogeneous_zero]
  change (aeval (selector p) (homogeneousComponent 3 F)).IsHomogeneous 3
  exact hh.aeval _ hs

theorem leading_eval (F:MvPolynomial (Fin 4) (ZMod p)) (x:Fin 3→ZMod p) :
    eval x (leading p F)=eval ![0,x 0,x 1,x 2] (homogeneousComponent 3 F) := by
  rw [leading]
  change eval₂Hom (RingHom.id _) x (bind₁ (selector p) (homogeneousComponent 3 F))=_
  rw [eval₂Hom_bind₁]
  change eval (fun j=>eval x (selector p j)) (homogeneousComponent 3 F)=_
  have he : (fun j=>eval x (selector p j)) = ![0,x 0,x 1,x 2] := by
    funext j
    fin_cases j <;> simp [selector]
  rw [he]

theorem norm_or_pure_leading (hp:230≤p) (F:MvPolynomial (Fin 4) (ZMod p))
    (hani:∀ x:Fin 3→ZMod p,x≠0→eval ![0,x 0,x 1,x 2] (homogeneousComponent 3 F)≠0) :
    TernaryNorm p (leading p F) ∨
      (3∣p-1 ∧ ∃ A:ZMod p,∃ b c d:Polynomial (ZMod p),A≠0 ∧
        b.natDegree≤1 ∧ c.natDegree≤2 ∧ d.natDegree≤3 ∧
        Green68CardanoResolvent.depP b c=0 ∧
        ∀ t z:ZMod p,eval ![1,t,z] (leading p F)=A*(z^3+b.eval t*z^2+c.eval t*z+d.eval t)) :=
  Green68AnisotropicNormPartial.norm_or_pure_mod_one p hp (leading p F) (leading_homogeneous p F)
    (fun x hx=>by rw [leading_eval];exact hani x hx)

end Green68TernaryLeadingNormBridge

/- Verified source: Green68PureDepressedLineCore.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7. Exact helper declarations copied from the previously
verified Green68AnisotropicTernaryLineCore with a separate namespace
to avoid colliding with the larger projective-chart module. -/
namespace Green68PureDepressedLineCore
open Finset MvPolynomial
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private noncomputable def line (F : MvPolynomial (ι) K) (x v : ι → K) : Polynomial K :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma eval_line (F : MvPolynomial (ι) K) (x v : ι → K) (t : K) :
    (line F x v).eval t = (MvPolynomial.eval <| x + t • v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [line]
  | add f g hf hg => simp [line, MvPolynomial.eval₂_add] at hf hg ⊢; rw [hf,hg]
  | mul_X f i hf =>
    simp [line, MvPolynomial.eval₂_mul] at hf ⊢
    rw [hf]
    congr 1
    simp [mul_comm]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma linear_degree (x v : K) : (Polynomial.C x + Polynomial.C v * Polynomial.X).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact (Polynomial.natDegree_C_mul_le ..).trans (by simp)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma linear_coeff (x v : K) : (Polynomial.C x + Polynomial.C v * Polynomial.X).coeff 1 = v := by
  simp

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_product (x v : ι → K) (m : ι →₀ ℕ) (s : Finset (ι)) :
    (∏ i ∈ s, (Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X)^m i).natDegree ≤
      ∑ i ∈ s, m i ∧
    (∏ i ∈ s, (Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X)^m i).coeff (∑ i ∈ s, m i) =
      ∏ i ∈ s, v i ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    have hdeg : ((Polynomial.C (x i)+Polynomial.C (v i)*Polynomial.X)^m i).natDegree ≤ m i := by
      simpa using Polynomial.natDegree_pow_le_of_le (m i) (linear_degree (x i) (v i))
    constructor
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdeg ih.1)
    · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg ih.1, ih.2]
      congr 1
      simpa [linear_coeff] using
        (Polynomial.coeff_pow_of_natDegree_le (m := m i) (linear_degree (x i) (v i)))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_degree_le (F : MvPolynomial (ι) K) (x v : ι → K) (h : F.totalDegree ≤ 3) :
    (line F x v).natDegree ≤ 3 := by
  classical
  rw [line,MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hmdeg := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdeg
  exact (Polynomial.natDegree_C_mul_le ..).trans ((line_product x v m univ).1.trans (hmdeg.trans h))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_coeff_three (F : MvPolynomial (ι) K) (x v : ι → K) (h : F.totalDegree ≤ 3) :
    (line F x v).coeff 3 = MvPolynomial.eval v (MvPolynomial.homogeneousComponent 3 F) := by
  classical
  rw [line,MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff,
    MvPolynomial.homogeneousComponent_apply, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.coeff_C_mul]
  have hmdeg := (MvPolynomial.le_totalDegree hm).trans h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdeg
  rw [Finsupp.degree_eq_sum]
  by_cases heq : (∑ i : ι, m i) = 3
  · rw [if_pos heq]
    have hh := (line_product x v m univ).2
    rw [heq] at hh
    rw [hh]
    simp [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  · rw [if_neg heq, Polynomial.coeff_eq_zero_of_natDegree_lt]
    · simp
    · exact (line_product x v m univ).1.trans_lt (lt_of_le_of_ne hmdeg heq)



end Green68PureDepressedLineCore


/- Verified source: Green68PureDepressedInfinity.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). The pure depressed ternary cubic
branch produces a genuinely degree-three binary polynomial with
no cube value, including its leading coefficient at infinity.
The line coefficient identity extends the affine chart without
assuming a root at infinity or an unverified projective identity. -/
namespace Green68PureDepressedInfinity
open Polynomial Green68CardanoResolvent Green68CardanoPolynomial
open Green68PureDepressedLineCore
variable {p:ℕ} [Fact p.Prime]

lemma eval_linear (f:Polynomial (ZMod p)) (hf:f.natDegree≤1) (t:ZMod p) :
    f.eval t=f.coeff 1*t+f.coeff 0 := by
  calc
    f.eval t=(C (f.coeff 1)*X+C (f.coeff 0)).eval t:=congrArg (Polynomial.eval t) (eq_X_add_C_of_natDegree_le_one hf)
    _=_:=by simp

theorem pure_depressed_binary_noncubes (hp:4<p)
    (H:MvPolynomial (Fin 3) (ZMod p)) (hH:H.IsHomogeneous 3)
    (hani:∀ x:Fin 3→ZMod p,x≠0→MvPolynomial.eval x H≠0)
    (A:ZMod p) (b c d:Polynomial (ZMod p))
    (hb:b.natDegree≤1) (hc:c.natDegree≤2) (hd:d.natDegree≤3)
    (hchart:∀ t z:ZMod p,MvPolynomial.eval ![1,t,z] H=
      A*(z^3+b.eval t*z^2+c.eval t*z+d.eval t))
    (hP:depP b c=0) :
    let f:= -depQ b c d
    f.natDegree=3 ∧ (∀ t:ZMod p,¬∃ u:ZMod p,u^3=f.eval t) ∧
      (¬∃ u:ZMod p,u^3=f.leadingCoeff) := by
  classical
  have h3:(3:ZMod p)≠0:=by
    intro h
    have hh:((3:ℕ):ZMod p)=0:=by exact_mod_cast h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) ((ZMod.natCast_eq_zero_iff 3 p).mp hh)
  have h27:(27:ZMod p)≠0:=by convert pow_ne_zero 3 h3 using 1 <;> norm_num
  have hPe (t:ZMod p):depP (b.eval t) (c.eval t)=0:=by
    have he:=congrArg (Polynomial.eval t) hP
    simpa [depP] using he
  have hQe (t:ZMod p):(depQ b c d).eval t=depQ (b.eval t) (c.eval t) (d.eval t):=by simp [depQ]
  have hQd:=depQ_degree b c d hb hc hd
  let f:= -depQ b c d
  have hfd:f.natDegree≤3:=by dsimp [f];rwa [natDegree_neg]
  have hfinite (t:ZMod p):¬∃ u:ZMod p,u^3=f.eval t:=by
    rintro ⟨y,hy⟩
    have hy0:y^3+3*depP (b.eval t) (c.eval t)*y+
        depQ (b.eval t) (c.eval t) (d.eval t)=0:=by
      rw [hy,hPe,mul_zero,zero_mul,add_zero]
      dsimp [f]
      rw [eval_neg,hQe,neg_add_cancel]
    let z:ZMod p:=(y-b.eval t)/3
    have hz:=original_root_of_depressed (b.eval t) (c.eval t) (d.eval t) y h3 hy0
    have hx:(![1,t,z]:Fin 3→ZMod p)≠0:=by
      intro he
      have he0:=congrFun he 0
      simp at he0
    exact hani _ hx (by rw [hchart,show z^3+b.eval t*z^2+c.eval t*z+d.eval t=0 from hz,mul_zero])
  have hinf:¬∃ y:ZMod p,y^3=f.coeff 3:=by
    rintro ⟨y,hy⟩
    let u:Fin 3→ZMod p:=![1,0,-b.coeff 0/3]
    let v:Fin 3→ZMod p:=![0,1,(y-b.coeff 1)/3]
    let P:=line H u v
    let Q:=C (27:ZMod p)*P-C A*(C (y^3)*X^3+depQ b c d)
    have hPd:P.natDegree≤3:=line_degree_le H u v hH.totalDegree_le
    have hQd:Q.natDegree≤3:=by
      dsimp [Q]
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · exact (natDegree_C_mul_le ..).trans hPd
      · apply (natDegree_C_mul_le ..).trans
        exact natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ _) hQd
    have hQzero:Q=0:=by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q Function.injective_id
      · intro t
        let z:ZMod p:=(y*t-b.eval t)/3
        have hvec:u+t•v=(![1,t,z]:Fin 3→ZMod p):=by
          funext j
          fin_cases j
          · simp [u,v,Pi.add_apply,Pi.smul_apply]
          · simp [u,v,Pi.add_apply,Pi.smul_apply]
          · change -b.coeff 0/3+t*((y-b.coeff 1)/3)=(y*t-b.eval t)/3
            rw [eval_linear b hb]
            field_simp [h3]
            <;> ring
        have hlin:3*z+b.eval t=y*t:=by dsimp [z];field_simp [h3];ring
        have heq:=depressed_identity (b.eval t) (c.eval t) (d.eval t) z
        rw [hlin,hPe,mul_zero,zero_mul,add_zero] at heq
        dsimp [Q,P]
        simp only [eval_sub,eval_mul,eval_C,eval_add,eval_pow,eval_X,id_eq]
        rw [eval_line,hvec,hchart,hQe]
        linear_combination (-A)*heq
      · simpa [ZMod.card] using hQd.trans_lt (by omega:3<p)
    have hcoef:=congrArg (fun q:Polynomial (ZMod p)=>q.coeff 3) hQzero
    dsimp [Q,P] at hcoef
    simp only [coeff_sub,coeff_C_mul,coeff_add,coeff_C_mul_X_pow,if_pos rfl,coeff_zero] at hcoef
    rw [line_coeff_three H u v hH.totalDegree_le,MvPolynomial.homogeneousComponent_eq_self hH] at hcoef
    have hy': y^3=-(depQ b c d).coeff 3:=by simpa [f] using hy
    simp only [coeff_X_pow,if_true,mul_one] at hcoef
    rw [hy',neg_add_cancel,mul_zero,sub_zero] at hcoef
    have hv:v≠0:=by
      intro he
      have he1:=congrFun he 1
      simp [v] at he1
    exact (mul_ne_zero h27 (hani v hv)) hcoef
  have hcoeff:f.coeff 3≠0:=by
    intro he
    exact hinf ⟨0,by simp [he]⟩
  have hdegree:f.natDegree=3:=natDegree_eq_of_le_of_coeff_ne_zero hfd hcoeff
  exact ⟨hdegree,hfinite,by rw [←coeff_natDegree,hdegree];exact hinf⟩

end Green68PureDepressedInfinity


/- Verified source: Green68BinaryCubicFrob.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). Lightweight cubic finite-field norm
factorization for a rootless monic cubic. Uses the previously verified
root differences and Frobenius fixed-point count, without the full
projective chart import. -/
namespace Green68BinaryCubicFrob
open Polynomial Finset
variable {p:ℕ} [Fact p.Prime] {E:Type*} [Field E] [Fintype E] [CharP E p]

lemma fixed_descends (i:ZMod p→+*E) (a:E) (ha:a^p=a) :
    ∃ b:ZMod p,i b=a := by
  classical
  let R:Finset E:=univ.filter fun x=>x^p=x
  let I:Finset E:=(univ:Finset (ZMod p)).image i
  have hI:I.card=p:=by
    rw [show I.card=(univ:Finset (ZMod p)).card from card_image_of_injective _ i.injective]
    simp [ZMod.card]
  have hIR:I⊆R:=by
    intro x hx
    obtain ⟨b,_,rfl⟩:=mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,by rw [←map_pow,ZMod.pow_card]⟩
  have hR:R.card≤p:=by
    let P:Polynomial E:=X^p-X
    have hp1:1<p:=(Fact.out:p.Prime).one_lt
    have hP:P≠0:=FiniteField.X_pow_card_sub_X_ne_zero E hp1
    have hd:P.natDegree=p:=FiniteField.X_pow_card_sub_X_natDegree_eq E hp1
    rw [←hd]
    apply card_le_degree_of_subset_roots
    intro x hx
    have hh: x^p=x:=(mem_filter.mp hx).2
    exact (mem_roots hP).mpr (by simp [P,IsRoot.def,hh])
  have he:R=I:=(eq_of_subset_of_card_le hIR (hR.trans_eq hI.symm)).symm
  have hm:a∈R:=mem_filter.mpr ⟨mem_univ _,ha⟩
  rw [he] at hm
  obtain ⟨b,_,hb⟩:=mem_image.mp hm
  exact ⟨b,hb⟩

lemma three_roots_factor (b c d r s t:E)
    (hrs:r≠s) (hrt:r≠t) (hst:s≠t)
    (hr:r^3+b*r^2+c*r+d=0)
    (hs:s^3+b*s^2+c*s+d=0)
    (ht:t^3+b*t^2+c*t+d=0) (z:E) :
    z^3+b*z^2+c*z+d=(z-r)*(z-s)*(z-t) := by
  have h1:(r-s)*(r^2+r*s+s^2+b*(r+s)+c)=0:=by linear_combination hr-hs
  have h2:(r-t)*(r^2+r*t+t^2+b*(r+t)+c)=0:=by linear_combination hr-ht
  have h1':=(mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hrs)
  have h2':=(mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hrt)
  have h3:(s-t)*(r+s+t+b)=0:=by linear_combination h1'-h2'
  have h3':=(mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hst)
  have hb:b=-(r+s+t):=by linear_combination h3'
  have hc:c=r*s+s*t+t*r:=by rw [hb] at h1';linear_combination h1'
  have hd:d=-(r*s*t):=by rw [hb,hc] at hr;linear_combination hr
  rw [hb,hc,hd]
  ring

theorem rootless_cubic_norm (i:ZMod p→+*E) (hcard:Fintype.card E=p^3)
    (b c d:ZMod p) (hno:∀ t:ZMod p,t^3+b*t^2+c*t+d≠0)
    (r:E) (hr:r^3+i b*r^2+i c*r+i d=0) (t:ZMod p) :
    i (t^3+b*t^2+c*t+d)=(i t-r)*(i t-r)^p*(i t-r)^(p^2) := by
  let F:=frobenius E p
  have hF (x:E):F x=x^p:=rfl
  have hfix (x:ZMod p):F (i x)=i x:=by rw [hF,←map_pow,ZMod.pow_card]
  have hord:F (F (F r))=r:=by
    simp only [hF,←pow_mul]
    rw [show p*p*p=p^3 by ring,←hcard,FiniteField.pow_card]
  have hns:F r≠r:=by
    intro he
    obtain ⟨a,ha⟩:=fixed_descends i r (by simpa [hF] using he)
    apply hno a
    apply i.injective
    simp only [map_add,map_mul,map_pow,map_zero,ha]
    exact hr
  have hnt:r≠F (F r):=by
    intro h
    apply hns
    have hh:=congrArg F h
    rwa [hord] at hh
  have hst:F r≠F (F r):=fun h=>hns ((F.injective h).symm)
  have hs:(F r)^3+i b*(F r)^2+i c*(F r)+i d=0:=by
    simpa only [map_add,map_mul,map_pow,hfix,map_zero] using congrArg F hr
  have ht:(F (F r))^3+i b*(F (F r))^2+i c*(F (F r))+i d=0:=by
    simpa only [map_add,map_mul,map_pow,hfix,map_zero] using congrArg F hs
  have he:=three_roots_factor (i b) (i c) (i d) r (F r) (F (F r))
    (Ne.symm hns) hnt hst hr hs ht (i t)
  have h1:(i t-r)^p=i t-F r:=by rw [←hF,map_sub,hfix]
  have h2:(i t-r)^(p^2)=i t-F (F r):=by
    rw [pow_two,pow_mul,h1,←hF,map_sub,hfix]
  simpa only [map_add,map_mul,map_pow,h1,h2] using he

end Green68BinaryCubicFrob


/- Verified source: Green68BinaryCubicNormPlane.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). A rootless binary cubic whose affine
values and leading coefficient are all noncubes produces a
two-dimensional subspace of a cubic extension on which a scalar
norm never takes a nonzero cube value. This is the algebraic link
to the finite three-color ratio contradiction. -/
namespace Green68BinaryCubicNormPlane
open Polynomial Finset
variable (p:ℕ) [Fact p.Prime]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem binary_rootless_norm_plane
    (f:Polynomial (ZMod p)) (hdeg:f.natDegree=3)
    (hno:∀ t:(ZMod p),¬∃ u:(ZMod p),u^3=f.eval t)
    (hinf:¬∃ u:(ZMod p),u^3=f.leadingCoeff) :
    ∃ (E:Type) (hE:Field E) (hfin:Fintype E) (hAlg:Algebra (ZMod p) E),
      letI : Field E := hE
      letI : Fintype E := hfin
      letI : Algebra (ZMod p) E := hAlg
      Module.finrank (ZMod p) E=3 ∧
      ∃ W:Submodule (ZMod p) E,Module.finrank (ZMod p) W=2 ∧
      ∃ A:(ZMod p),A≠0 ∧
      ∀ w∈W,w≠0→¬∃ u:(ZMod p),(algebraMap (ZMod p) E u)^3=
        algebraMap (ZMod p) E A*w*w^p*w^(p^2) := by
  classical
  have hf:f≠0:=by intro h;simp [h] at hdeg
  let A:=f.leadingCoeff
  have hA:A≠0:=leadingCoeff_ne_zero.mpr hf
  have hAcoeff:f.coeff 3=A:=by dsimp [A];rw [←coeff_natDegree,hdeg]
  let b:=f.coeff 2/A
  let c:=f.coeff 1/A
  let d:=f.coeff 0/A
  have hchart (t:(ZMod p)):f.eval t=A*(t^3+b*t^2+c*t+d):=by
    rw [eval_eq_sum_range' (by omega : f.natDegree<4)]
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,mul_one,zero_add]
    rw [hAcoeff]
    dsimp [b,c,d]
    field_simp [hA]
    <;> ring
  have hn (t:(ZMod p)):t^3+b*t^2+c*t+d≠0:=by
    intro h
    apply hno t
    exact ⟨0,by rw [hchart,h,mul_zero];simp⟩
  let g:Polynomial (ZMod p):=X^3+C b*X^2+C c*X+C d
  have hgdeg:g.natDegree=3:=by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · unfold g
      apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · apply natDegree_add_le_of_degree_le
          · simp
          · exact (natDegree_C_mul_X_pow_le b 2).trans (by decide)
        · exact (natDegree_C_mul_le c X).trans (by simp)
      · simp
    · simp [g,coeff_add,coeff_C_mul,coeff_X_pow]
  have hg:Irreducible g:=by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hgdeg];decide)
    intro t ht
    exact hn t (by simpa [g,IsRoot.def] using ht)
  letI : Fact (Irreducible g):=⟨hg⟩
  let E:=AdjoinRoot g
  letI : Field E:=inferInstanceAs (Field (AdjoinRoot g))
  letI : Algebra (ZMod p) E:=inferInstanceAs (Algebra (ZMod p) (AdjoinRoot g))
  letI : Module.Finite (ZMod p) E:=Module.Finite.of_basis (AdjoinRoot.powerBasis hg.ne_zero).basis
  letI : Finite E:=Module.finite_of_finite (ZMod p)
  letI : Fintype E:=Fintype.ofFinite E
  let i:=algebraMap (ZMod p) E
  letI : CharP E p := charP_of_injective_ringHom i.injective p
  let r:E:=AdjoinRoot.root g
  have hr:r^3+i b*r^2+i c*r+i d=0:=by
    change r^3+AdjoinRoot.of g b*r^2+AdjoinRoot.of g c*r+AdjoinRoot.of g d=0
    have he:=AdjoinRoot.eval₂_root g
    change g.eval₂ (AdjoinRoot.of g) r=0 at he
    simpa [g] using he
  have hfr:Module.finrank (ZMod p) E=3:=by
    rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank]
    exact hgdeg
  have hcard:Fintype.card E=p^3:=by
    calc
      Fintype.card E=Fintype.card (ZMod p)^Module.finrank (ZMod p) E:=Module.card_eq_pow_finrank
      _=_:=by rw [ZMod.card,hfr]
  let F:((ZMod p)×(ZMod p))→ₗ[(ZMod p)] E :=
    { toFun:=fun z=>i z.2-i z.1*r
      map_add':=by intro x y;simp [map_add] <;> ring
      map_smul':=by intro k x;simp [Algebra.smul_def,map_mul] <;> ring }
  have hFi:Function.Injective F:=by
    intro x y h
    have he:i (x.2-y.2)=i (x.1-y.1)*r:=by
      change i x.2-i x.1*r=i y.2-i y.1*r at h
      rw [map_sub,map_sub]
      linear_combination h
    by_cases h0:x.1-y.1=0
    · have h1:x.1=y.1:=sub_eq_zero.mp h0
      have h2:x.2=y.2:=by
        apply sub_eq_zero.mp
        apply i.injective
        simpa [h0] using he
      exact Prod.ext h1 h2
    · have hi0:i (x.1-y.1)≠0:=fun h=>h0 (i.injective (h.trans (map_zero i).symm))
      let t:(ZMod p):=(x.2-y.2)/(x.1-y.1)
      have hri:i t=r:=by
        dsimp [t]
        rw [map_div₀]
        apply (div_eq_iff hi0).mpr
        exact he.trans (mul_comm _ _)
      exfalso
      apply hn t
      apply i.injective
      simpa only [map_add,map_mul,map_pow,map_zero,hri] using hr
  let W:=LinearMap.range F
  have hW:Module.finrank (ZMod p) W=2:=by
    rw [show W=LinearMap.range F from rfl,LinearMap.finrank_range_of_inj hFi,Module.finrank_prod,Module.finrank_self]
  refine ⟨E,inferInstance,inferInstance,inferInstance,hfr,W,hW,A,hA,?_⟩
  intro w hw hw0
  obtain ⟨x,he⟩:=hw
  have hwform:w=i x.2-i x.1*r:=he.symm
  have hpow (z:(ZMod p)):(i z)^p=i z:=by rw [←map_pow,ZMod.pow_card]
  have hpow2 (z:(ZMod p)):(i z)^(p^2)=i z:=by rw [pow_two,pow_mul,hpow,hpow]
  rintro ⟨u,hu⟩
  by_cases hx:x.1=0
  · have hwform':w=i x.2:=by rw [hwform,hx,map_zero,zero_mul,sub_zero]
    have hy:x.2≠0:=by intro h;apply hw0;rw [hwform',h,map_zero]
    have heq:u^3=A*x.2^3:=by
      apply i.injective
      rw [map_pow,map_mul,map_pow]
      rw [hwform',hpow,hpow2] at hu
      calc
        _=i A*i x.2*i x.2*i x.2:=hu
        _=_:=by ring
    apply hinf
    refine ⟨u/x.2,?_⟩
    rw [div_pow]
    exact (div_eq_iff (pow_ne_zero 3 hy)).mpr heq
  · let t:=x.2/x.1
    have hwexpr:w=i x.1*(i t-r):=by
      rw [hwform]
      dsimp [t]
      rw [map_div₀]
      have hi0:i x.1≠0:=fun h=>hx (i.injective (h.trans (map_zero i).symm))
      field_simp [hi0]
      <;> ring
    have hnorm:=Green68BinaryCubicFrob.rootless_cubic_norm i hcard b c d hn r hr t
    have hfNorm:i (f.eval t)=i A*(i t-r)*(i t-r)^p*(i t-r)^(p^2):=by
      rw [hchart,map_mul,hnorm]
      ring
    have heq:u^3=x.1^3*f.eval t:=by
      apply i.injective
      rw [map_pow,map_mul,map_pow,hfNorm]
      rw [hwexpr,mul_pow,mul_pow,hpow,hpow2] at hu
      calc
        _=i A*(i x.1*(i t-r))*(i x.1*(i t-r)^p)*(i x.1*(i t-r)^(p^2)):=hu
        _=_:=by ring
    apply hno t
    refine ⟨u/x.1,?_⟩
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 3 hx)).mpr
    simpa [mul_comm] using heq

end Green68BinaryCubicNormPlane


/- Verified source: Green68CyclicCubeColor.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI-assisted). Surjective three-color character
on a cyclic group of order divisible by three, with zero color
exactly the cubes and uniform cardinality of the color fibres. -/
namespace Green68CyclicCubeColor
open Finset
variable {G : Type*} [Group G] [Fintype G]

theorem cyclic_cube_color [IsCyclic G] (hdiv:3∣Nat.card G) :
    ∃ χ:G→*Multiplicative (ZMod 3), Function.Surjective χ ∧
      ∀ g:G, (χ g=1 ↔ ∃ u:G,u^3=g) := by
  classical
  let n:=Nat.card G
  letI : NeZero n := ⟨Nat.card_pos.ne'⟩
  let e:=zmodCyclicMulEquiv (G:=G) (inferInstance : IsCyclic G)
  let f:ZMod n→+*ZMod 3:=ZMod.castHom hdiv (ZMod 3)
  let ψ:Multiplicative (ZMod n)→*Multiplicative (ZMod 3):=
    AddMonoidHom.toMultiplicative f.toAddMonoidHom
  let χ:=ψ.comp e.symm.toMonoidHom
  have hψ (x:ZMod n): ψ (Multiplicative.ofAdd x)=Multiplicative.ofAdd (f x):=rfl
  have hsurj:Function.Surjective χ:=by
    intro y
    obtain ⟨x,hx⟩:=ZMod.castHom_surjective hdiv (Multiplicative.toAdd y)
    refine ⟨e (Multiplicative.ofAdd x),?_⟩
    change ψ (e.symm (e (Multiplicative.ofAdd x)))=y
    rw [e.symm_apply_apply,hψ]
    exact congrArg Multiplicative.ofAdd hx
  refine ⟨χ,hsurj,?_⟩
  intro g
  constructor
  · intro hg
    let z:ZMod n:=Multiplicative.toAdd (e.symm g)
    have hz:f z=0:=by
      change ψ (e.symm g)=1 at hg
      rw [show e.symm g=Multiplicative.ofAdd z by rfl,hψ] at hg
      exact Multiplicative.ofAdd.injective hg
    have hv:3∣z.val:=by
      apply (ZMod.natCast_eq_zero_iff z.val 3).mp
      rw [←map_natCast f,ZMod.natCast_zmod_val,hz]
    obtain ⟨m,hm⟩:=hv
    refine ⟨e (Multiplicative.ofAdd (m:ZMod n)),?_⟩
    apply e.symm.injective
    rw [map_pow,e.symm_apply_apply,←ofAdd_nsmul]
    change Multiplicative.ofAdd (3 • (m:ZMod n))=Multiplicative.ofAdd z
    have he:(3 • (m:ZMod n))=z:=by
      calc
        _ = ((3*m:ℕ):ZMod n):=by simp [nsmul_eq_mul,Nat.cast_mul]
        _ = z:=by rw [←hm,ZMod.natCast_zmod_val]
    exact congrArg Multiplicative.ofAdd he
  · rintro ⟨u,rfl⟩
    rw [map_pow]
    change (Multiplicative.ofAdd (Multiplicative.toAdd (χ u)))^3=Multiplicative.ofAdd (0:ZMod 3)
    rw [←ofAdd_nsmul,nsmul_eq_mul,show ((3:ℕ):ZMod 3)=0 by decide,zero_mul]

theorem color_fiber_card (χ:G→*Multiplicative (ZMod 3)) (hs:Function.Surjective χ)
    (c:Multiplicative (ZMod 3)) :
    3*((univ.filter fun g:G=>χ g=c).card)=Fintype.card G := by
  classical
  have h (y:Multiplicative (ZMod 3)):
      (univ.filter fun g:G=>χ g=y).card=(univ.filter fun g:G=>χ g=c).card:=
    MonoidHom.card_fiber_eq_of_mem_range χ (hs y) (hs c)
  -- Partition all group elements into the three character fibres.
  have hsum: Fintype.card G = ∑ y:Multiplicative (ZMod 3), (univ.filter fun g:G=>χ g=y).card:=by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (s:=(univ:Finset G)) (t:=(univ:Finset (Multiplicative (ZMod 3))))
      (f:=χ) (by simp))
  rw [show (∑ y:Multiplicative (ZMod 3), (univ.filter fun g:G=>χ g=y).card)
      =∑ _y:Multiplicative (ZMod 3), (univ.filter fun g:G=>χ g=c).card from sum_congr rfl (fun y _=>h y),
    sum_const_nat (fun _ _=>rfl)] at hsum
  have hc:Fintype.card (Multiplicative (ZMod 3))=3:=by
    exact ZMod.card 3
  rw [card_univ,hc] at hsum
  omega

end Green68CyclicCubeColor

/- Verified source: Green68CubicSubspaceRatios.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). Finite cubic-extension rank-two
subspace has p²−1 nonzero units, and every unit ratio occurs at least
p−1 times. Supplies the geometric hypotheses of the three-color
ratio counting contradiction. -/
namespace Green68CubicSubspaceRatios
open Finset
open scoped Classical
variable (K E:Type*) [Field K] [Field E] [Algebra K E]
    [Fintype K] [Fintype E] [Fintype Kˣ] [Fintype Eˣ] [FiniteDimensional K E]

private noncomputable def unitsIn (W:Submodule K E):Finset Eˣ :=
  univ.filter fun u=> (u:E) ∈ W

theorem unitsIn_card (W:Submodule K E) (hW:Module.finrank K W=2):
    (unitsIn K E W).card=(Fintype.card K)^2-1 := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  let T:Finset W:=univ.erase 0
  let f:W→Eˣ:=fun x=>if h:(x:E)≠0 then Units.mk0 (x:E) h else 1
  have hmap:T.image f=unitsIn K E W:=by
    ext u
    constructor
    · intro hu
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
      have hx0:(x:E)≠0:=by
        intro he
        exact (mem_erase.mp hx).1 (Subtype.ext he)
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [show f x=Units.mk0 (x:E) hx0 by simp only [f,dif_pos hx0]]
      exact x.property
    · intro hu
      have hmem:(u:E)∈W:=(mem_filter.mp hu).2
      let x:W:=⟨u,hmem⟩
      have hx:x≠0:=by intro he;exact Units.ne_zero u (congrArg Subtype.val he)
      have hx0:(x:E)≠0:=Units.ne_zero u
      exact mem_image.mpr ⟨x,mem_erase.mpr ⟨hx,mem_univ _⟩,by
        simp only [f,dif_pos hx0];apply Units.ext;rfl⟩
  have hi:Function.Injective (fun x:{x:W // x∈T}=>f x.val) := by
    intro x y he
    have hx0:(x.val:E)≠0:=by intro h;exact (mem_erase.mp x.property).1 (Subtype.ext h)
    have hy0:(y.val:E)≠0:=by intro h;exact (mem_erase.mp y.property).1 (Subtype.ext h)
    have hh:=congrArg (fun u:Eˣ=>(u:E)) he
    change (↑(f x.val):E)=(↑(f y.val):E) at hh
    rw [show f x.val=Units.mk0 (x.val:E) hx0 by simp only [f,dif_pos hx0],
      show f y.val=Units.mk0 (y.val:E) hy0 by simp only [f,dif_pos hy0]] at hh
    exact Subtype.ext (Subtype.ext hh)
  have hiOn:Set.InjOn f (T:Set W):=by
    intro x hx y hy he
    exact congrArg Subtype.val (hi (show f (⟨x,hx⟩:{x:W // x∈T}).val=f (⟨y,hy⟩:{x:W // x∈T}).val from he))
  rw [←hmap,card_image_of_injOn hiOn,card_erase_of_mem (mem_univ _),card_univ,
    Module.card_eq_pow_finrank (K:=K),hW]

theorem unit_ratio_lower (W:Submodule K E) (hW:Module.finrank K W=2)
    (hE:Module.finrank K E=3) (q:Eˣ):
    Fintype.card K-1≤((unitsIn K E W).filter fun y=>q*y∈unitsIn K E W).card := by
  classical
  let φ:=q.mulLeftLinearEquiv K E
  let T:=W ⊓ W.map φ.toLinearMap
  have hm:Module.finrank K (W.map φ.toLinearMap)=2:=
    (LinearEquiv.finrank_map_eq φ W).trans hW
  have hs:=Submodule.finrank_sup_add_finrank_inf_eq W (W.map φ.toLinearMap)
  have hu:=Submodule.finrank_le (W ⊔ W.map φ.toLinearMap)
  have hT:0<Module.finrank K T:=by dsimp [T];omega
  letI : Nontrivial T := Module.nontrivial_of_finrank_pos hT
  obtain ⟨x,hx⟩:=exists_ne (0:T)
  have hx0:(x:E)≠0:=by intro he;exact hx (Subtype.ext he)
  have hxW:(x:E)∈W:=x.property.1
  obtain ⟨y,hy,hxy⟩:=Submodule.mem_map.mp x.property.2
  have he:(q:E)*y=x:=hxy
  have hy0:y≠0:=by intro h;apply hx0;rw [←he,h,mul_zero]
  let f:Kˣ→Eˣ:=fun k=>Units.map (algebraMap K E).toMonoidHom k*Units.mk0 y hy0
  have hf:Function.Injective f:=by
    intro k l h
    have hh:=congrArg (fun z:Eˣ=>(z:E)) h
    change algebraMap K E (k:K)*y=algebraMap K E (l:K)*y at hh
    exact Units.ext ((algebraMap K E).injective (mul_right_cancel₀ hy0 hh))
  have hsub:univ.image f⊆(unitsIn K E W).filter fun y=>q*y∈unitsIn K E W:=by
    intro z hz
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hz
    apply mem_filter.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change algebraMap K E (k:K)*y∈W
      rw [←Algebra.smul_def]
      exact W.smul_mem _ hy
    · apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change (q:E)*(algebraMap K E (k:K)*y)∈W
      rw [show (q:E)*(algebraMap K E (k:K)*y)=algebraMap K E (k:K)*(x:E) by rw [←he];ring,
        ←Algebra.smul_def]
      exact W.smul_mem _ hxW
  have h:=card_le_card hsub
  have hcard:Fintype.card Kˣ=Fintype.card K-1:=by
    rw [←Nat.card_eq_fintype_card,Nat.card_units,Nat.card_eq_fintype_card]
  rw [card_image_of_injective _ hf,card_univ,hcard] at h
  exact h

end Green68CubicSubspaceRatios


/- Verified source: Green68ThreeColorRatio.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). A finite-group ratio counting
obstruction to a two-color set of p²−1 units inside a cubic field.
The hypotheses isolate exactly the counts supplied by a rank-two
linear subspace in a cubic extension. -/
namespace Green68ThreeColorRatio
open Finset

variable {G:Type*} [Group G] [Fintype G] [DecidableEq G]

lemma color_trichotomy (x c:ZMod 3):x=c∨x=c+1∨x=c+2:=by
  have hv:(x-c).val<3:=(x-c).val_lt
  have hc:(x-c).val=0∨(x-c).val=1∨(x-c).val=2:=by omega
  have he:=ZMod.natCast_zmod_val (x-c)
  rcases hc with h|h|h
  · left
    rw [h,Nat.cast_zero] at he
    exact sub_eq_zero.mp he.symm
  · right;left
    rw [h,Nat.cast_one] at he
    exact (sub_eq_iff_eq_add.mp he.symm).trans (add_comm _ _)
  · right;right
    rw [h,Nat.cast_ofNat] at he
    exact (sub_eq_iff_eq_add.mp he.symm).trans (add_comm _ _)

theorem not_two_colors (p:ℕ) (hp:1<p) (χ:G→ZMod 3)
    (hχ:∀ q y:G,χ (q*y)=χ q+χ y)
    (X:Finset G) (hX:X.card=p^2-1) (c:ZMod 3)
    (hno:∀ x∈X,χ x≠c)
    (hR:3*((univ.filter fun q:G=>χ q=1)).card=p^3-1)
    (hlower:∀ q:G, χ q=1→p-1≤(X.filter fun y=>q*y∈X).card) :
    False := by
  classical
  let X1:=X.filter fun x=>χ x=c+1
  let X2:=X.filter fun x=>χ x=c+2
  let R:Finset G:=univ.filter fun q=>χ q=1
  have hpart:X1∪X2=X:=by
    ext x
    simp only [X1,X2,mem_union,mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hx
      rcases color_trichotomy (χ x) c with h|h|h
      · exact False.elim (hno x hx h)
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
  have hdis:Disjoint X1 X2:=by
    apply disjoint_left.mpr
    intro x hx hx'
    have he:(c+1:ZMod 3)=c+2:=(mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2
    exact (by decide:(1:ZMod 3)≠2) (add_left_cancel he)
  have hsum:X1.card+X2.card=p^2-1:=by
    rw [←card_union_of_disjoint hdis,hpart,hX]
  let S:Finset (Σ q:G,G):=R.sigma (fun q=>X.filter fun y=>q*y∈X)
  have hS:(p-1)*R.card≤S.card:=by
    rw [show S.card=∑ q∈R,(X.filter fun y=>q*y∈X).card by
      exact card_sigma R _]
    calc
      _=∑ _q∈R,(p-1):=by rw [sum_const_nat (fun _ _=>rfl)]; exact Nat.mul_comm _ _
      _≤_:=by
        apply sum_le_sum
        intro q hq
        exact hlower q (mem_filter.mp hq).2
  let f:(Σ q:G,G)→G×G:=fun z=>(z.1*z.2,z.2)
  have hf:Function.Injective f:=by
    rintro ⟨q,y⟩ ⟨q',y'⟩ h
    have hy:y=y':=congrArg Prod.snd h
    subst y'
    have hq:q=q':=mul_right_cancel (congrArg Prod.fst h)
    subst q'
    rfl
  have hsub:S.image f⊆X2.product X1:=by
    intro z hz
    obtain ⟨⟨q,y⟩,hmem,rfl⟩:=mem_image.mp hz
    have ⟨hq,hy⟩:=mem_sigma.mp hmem
    have hq1:χ q=1:=(mem_filter.mp hq).2
    have ⟨hyX,hqyX⟩:=mem_filter.mp hy
    have hy1:χ y=c+1:=by
      rcases color_trichotomy (χ y) c with h|h|h
      · exact False.elim (hno y hyX h)
      · exact h
      · have he:χ (q*y)=c:=by
          rw [hχ,hq1,h]
          calc
            _=c+3:=by ring
            _=c:=by rw [show (3:ZMod 3)=0 from CharP.cast_eq_zero (ZMod 3) 3,add_zero]
        exact False.elim (hno (q*y) hqyX he)
    have hqy:χ (q*y)=c+2:=by rw [hχ,hq1,hy1];ring
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hqyX,hqy⟩,mem_filter.mpr ⟨hyX,hy1⟩⟩
  have hab:(p-1)*R.card≤X1.card*X2.card:=by
    have hi:=card_le_card hsub
    rw [card_image_of_injective _ hf] at hi
    change S.card≤(X2 ×ˢ X1).card at hi
    rw [card_product,Nat.mul_comm X2.card X1.card] at hi
    exact hS.trans hi
  have hR':3*R.card+1=p^3:=by
    change 3*R.card=p^3-1 at hR
    have hp3:0<p^3:=Nat.pow_pos (by omega)
    omega
  have hX':X1.card+X2.card+1=p^2:=by
    have hp2:0<p^2:=Nat.pow_pos (by omega)
    omega
  have hRz:3*(R.card:ℤ)+1=(p:ℤ)^3:=by exact_mod_cast hR'
  have hXz:(X1.card:ℤ)+(X2.card:ℤ)+1=(p:ℤ)^2:=by exact_mod_cast hX'
  have hpz:(1:ℤ)<p:=by exact_mod_cast hp
  have habz:((p:ℤ)-1)*(R.card:ℤ)≤(X1.card:ℤ)*(X2.card:ℤ):=by
    have hh:((p-1:ℕ):ℤ)*(R.card:ℤ)≤(X1.card:ℤ)*(X2.card:ℤ):=by exact_mod_cast hab
    rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_one] at hh
    exact hh
  have hbound:4*((p:ℤ)-1)*((p:ℤ)^3-1)≤3*((p:ℤ)^2-1)^2:=by
    calc
      _=12*((p:ℤ)-1)*(R.card:ℤ):=by rw [show (p:ℤ)^3-1=3*(R.card:ℤ) by omega];ring
      _≤12*(X1.card:ℤ)*(X2.card:ℤ):=by nlinarith only [habz]
      _≤3*((X1.card:ℤ)+(X2.card:ℤ))^2:=by
        nlinarith only [sq_nonneg ((X1.card:ℤ)-(X2.card:ℤ))]
      _=_:=by rw [show (X1.card:ℤ)+(X2.card:ℤ)=(p:ℤ)^2-1 by omega]
  have he:4*((p:ℤ)-1)*((p:ℤ)^3-1)-3*((p:ℤ)^2-1)^2=((p:ℤ)-1)^4:=by ring
  have hp4:0<((p:ℤ)-1)^4:=pow_pos (by omega) _
  omega

end Green68ThreeColorRatio


/- Verified source: Green68CubicNormColorContradiction.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI-assisted). A two-dimensional subspace of a cubic finite
field extension cannot have its nonzero norms confined to two cubic residue
classes, even after a fixed scalar multiplication. -/
namespace Green68CubicNormColorContradiction
open Finset Green68CyclicCubeColor Green68CubicSubspaceRatios
open Green68ThreeColorRatio
variable {p:ℕ} [Fact p.Prime]

theorem algebraMap_norm_three (E:Type*) [Field E] [Fintype E] [Algebra (ZMod p) E]
    [FiniteDimensional (ZMod p) E] (hE:Module.finrank (ZMod p) E=3) (w:E) :
    algebraMap (ZMod p) E (Algebra.norm (ZMod p) w)=w*w^p*w^(p^2) := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow,hE,Nat.card_eq_fintype_card,ZMod.card]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,pow_zero,pow_one,one_mul]

theorem subspace_norm_has_cube (hp:1<p) (hmod:3∣p-1)
    (E:Type*) [Field E] [Fintype E] [Algebra (ZMod p) E]
    [FiniteDimensional (ZMod p) E] (hE:Module.finrank (ZMod p) E=3)
    (W:Submodule (ZMod p) E) (hW:Module.finrank (ZMod p) W=2)
    (A:(ZMod p)) (hA:A≠0) :
    ∃ w:E,w∈W ∧ w≠0 ∧ ∃ u:(ZMod p),
      (algebraMap (ZMod p) E u)^3=algebraMap (ZMod p) E A*w*w^p*w^(p^2) := by
  classical
  letI : Fintype Eˣ:=Fintype.ofFinite _
  letI : Fintype (ZMod p)ˣ:=Fintype.ofFinite _
  have hcardK:Nat.card (ZMod p)ˣ=p-1:=by
    rw [Nat.card_units,Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨χ,hs,hχ⟩:=cyclic_cube_color (G:=(ZMod p)ˣ) (by rwa [hcardK])
  let N:Eˣ→*(ZMod p)ˣ:=Units.map (Algebra.norm (ZMod p) (S:=E))
  let ψ:Eˣ→*Multiplicative (ZMod 3):=χ.comp N
  have hψ:Function.Surjective ψ:=hs.comp (FiniteField.unitsMap_norm_surjective (ZMod p) E)
  let χE:Eˣ→ZMod 3:=fun x=>Multiplicative.toAdd (ψ x)
  have hmul(q y:Eˣ):χE (q*y)=χE q+χE y:=by
    dsimp only [χE]; rw [map_mul]; rfl
  have hcardE:Fintype.card E=p^3:=by
    have hc : Fintype.card E = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) E := Module.card_eq_pow_finrank
    rw [hc,hE,ZMod.card]
  have hcardU:Fintype.card Eˣ=p^3-1:=by
    rw [←Nat.card_eq_fintype_card,Nat.card_units,Nat.card_eq_fintype_card,hcardE]
  let X:=unitsIn (ZMod p) E W
  have hX:X.card=p^2-1:=by
    rw [show X.card=(unitsIn (ZMod p) E W).card by rfl,unitsIn_card (ZMod p) E W hW,ZMod.card]
  have hR:3*((univ.filter fun q:Eˣ=>χE q=1)).card=p^3-1:=by
    rw [←hcardU]
    exact color_fiber_card ψ hψ (Multiplicative.ofAdd (1:ZMod 3))
  have hlower(q:Eˣ) (_:χE q=1):p-1≤(X.filter fun y=>q*y∈X).card:=by
    simpa only [ZMod.card] using unit_ratio_lower (ZMod p) E W hW hE q
  let Au:(ZMod p)ˣ:=Units.mk0 A hA
  let c:ZMod 3:=-Multiplicative.toAdd (χ Au)
  by_contra! hn
  have hcno:∀ w∈X,χE w≠c:=by
    intro w hw he
    have hχprod:χ (Au*N w)=1:=by
      rw [map_mul]
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (χ Au)+χE w=0
      rw [he]
      exact add_neg_cancel _
    obtain ⟨u,hu⟩:=(hχ (Au*N w)).mp hχprod
    have hev:(u:(ZMod p))^3=A*Algebra.norm (ZMod p) (w:E):=by
      exact congrArg (fun x:(ZMod p)ˣ=>(x:(ZMod p))) hu
    have hwe:(w:E)∈W:=(mem_filter.mp hw).2
    apply hn (w:E) hwe (Units.ne_zero w) (u:(ZMod p))
    rw [←map_pow,hev,map_mul,algebraMap_norm_three E hE]
    ring
  exact not_two_colors p hp χE hmul X hX c hcno hR hlower

end Green68CubicNormColorContradiction

/- Verified source: Green68PureDepressedExcluded.lean; credit @eetswa7 with OpenAI Dot agents. -/

/- Credit @eetswa7 (AI assisted). Exclude the pure depressed-cubic
anisotropic ternary chart for p=1 mod3 by the noncube binary norm-plane
and verified finite norm-color contradiction. -/
namespace Green68PureDepressedExcluded
open Green68CardanoResolvent
open Green68PureDepressedInfinity Green68BinaryCubicNormPlane
open Green68CubicNormColorContradiction
open MvPolynomial

theorem pure_excluded (p:ℕ) [Fact p.Prime] (hp:230≤p) (hmod:3∣p-1)
    (H:MvPolynomial (Fin 3) (ZMod p)) (hH:H.IsHomogeneous 3)
    (hani:∀ x:Fin 3→ZMod p,x≠0→eval x H≠0)
    (A:ZMod p) (b c d:Polynomial (ZMod p)) (_hA:A≠0)
    (hb:b.natDegree≤1) (hc:c.natDegree≤2) (hd:d.natDegree≤3)
    (hP:depP b c=0)
    (hchart:∀ t z:ZMod p,eval ![1,t,z] H=A*(z^3+b.eval t*z^2+c.eval t*z+d.eval t)) :
    False := by
  let f:Polynomial (ZMod p):= -depQ b c d
  have hbin:=pure_depressed_binary_noncubes (by omega:4<p) H hH hani A b c d hb hc hd hchart hP
  change f.natDegree=3 ∧ (∀ t:ZMod p,¬∃ u:ZMod p,u^3=f.eval t) ∧
    (¬∃ u:ZMod p,u^3=f.leadingCoeff) at hbin
  obtain ⟨hdeg,hno,hinf⟩:=hbin
  obtain ⟨E,hE,hfin,hAlg,hrest⟩:=binary_rootless_norm_plane p f hdeg hno hinf
  letI : Field E := hE
  letI : Fintype E := hfin
  letI : Algebra (ZMod p) E:=hAlg
  obtain ⟨hfr,W,hW,a,ha,hnorm⟩:=hrest
  letI : FiniteDimensional (ZMod p) E:=Module.finite_of_finrank_pos (by rw [hfr];decide)
  obtain ⟨w,hw,hw0,u,hu⟩:=subspace_norm_has_cube (by omega:1<p) hmod E hfr W hW a ha
  exact hnorm w hw hw0 ⟨u,hu⟩

end Green68PureDepressedExcluded


namespace Green68FullAnisotropicNormClassification
open MvPolynomial Green68NormFromLinearRoot Green68CardanoResolvent
theorem classify (p:ℕ) [Fact p.Prime] (hp:230≤p)
    (H:MvPolynomial (Fin 3) (ZMod p)) (hH:H.IsHomogeneous 3)
    (hani:∀ x:Fin 3→ZMod p,x≠0→eval x H≠0) : TernaryNorm p H := by
  rcases Green68AnisotropicNormPartial.norm_or_pure_mod_one p hp H hH hani with h|h
  · exact h
  · obtain ⟨hmod,A,b,c,d,hA,hb,hc,hd,hP,hchart⟩:=h
    exact False.elim (Green68PureDepressedExcluded.pure_excluded p hp hmod H hH hani
      A b c d hA hb hc hd hP hchart)

theorem leading_classify (p:ℕ) [Fact p.Prime] (hp:230≤p)
    (F:MvPolynomial (Fin 4) (ZMod p))
    (hani:∀ x:Fin 3→ZMod p,x≠0→eval ![0,x 0,x 1,x 2] (homogeneousComponent 3 F)≠0) :
    TernaryNorm p (Green68TernaryLeadingNormBridge.leading p F) :=
  classify p hp _ (Green68TernaryLeadingNormBridge.leading_homogeneous p F)
    (fun x hx=>by rw [Green68TernaryLeadingNormBridge.leading_eval];exact hani x hx)
end Green68FullAnisotropicNormClassification

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1_H2_R2
open MvPolynomial Finset
def H1 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],230≤p→
    ∀ B:Finset (Fin 4→ZMod p), Green68.MeetsLinesInAtMost 2 B→
    ∀ F:MvPolynomial (Fin 4) (ZMod p),F.totalDegree≤3→
    Green68NormFromLinearRoot.TernaryNorm p (Green68TernaryLeadingNormBridge.leading p F)→
    (∀ x∈B,eval x F=0)→(B.card:ℝ) ≤ C*(p:ℝ)^(2+ε)

def H2 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ B:Finset (Fin 4→ZMod p), Green68.MeetsLinesInAtMost 2 B→
    ∀ F:MvPolynomial (Fin 4) (ZMod p),Irreducible F→F.totalDegree=3→
      (¬∃ a:Fin 4→ZMod p,eval a F=0 ∧ ∀ j,eval a (pderiv j F)=0)→
      (¬∃ v:Fin 4→ZMod p,v≠0 ∧ eval v (homogeneousComponent 3 F)=0 ∧
        (∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0) ∧
        eval v (homogeneousComponent 2 F)=0)→
      (let G : MvPolynomial (Fin 5) (ZMod p) :=
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^3*rename Fin.succ (homogeneousComponent 0 F) +
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^2*rename Fin.succ (homogeneousComponent 1 F) +
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))*rename Fin.succ (homogeneousComponent 2 F) +
         rename Fin.succ (homogeneousComponent 3 F);
       ¬∃ (E:Type) (hE:Field E) (hEfin:Fintype E),
        letI : Field E := hE
        letI : Fintype E := hEfin
        ∃ (_:CharP E p) (i:ZMod p→+*E), (Fintype.card E=p^2 ∨ Fintype.card E=p^3) ∧
          ∃ v:Fin 5→E,v≠0 ∧ eval₂ i v G=0 ∧ ∀ j,eval₂ i v (pderiv j G)=0)→
      (∀ x∈B,eval x F=0)→(B.card:ℝ) ≤ C*(p:ℝ)^(2+ε)

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1.H2 := by
  classical
  intro h1 h2 ε he
  obtain ⟨C1,hC1⟩:=h1 ε he
  obtain ⟨C2,hC2⟩:=h2 ε he
  let M := max (max C1 C2) ((230:ℝ)^2)
  have hM1:C1≤M:=(le_max_left _ _).trans (le_max_left _ _)
  have hM2:C2≤M:=(le_max_right _ _).trans (le_max_left _ _)
  refine ⟨M+2,?_⟩
  intro p hp hp3 B hB F hirr hdeg ha hi hq2 hz
  have hpos : 0 ≤ (p:ℝ)^(2+ε) := by positivity
  have hp2 : (p:ℝ)^2 ≤ (p:ℝ)^(2+ε) := by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤p by omega)) (by linarith)
  by_cases hpL:230≤p
  swap
  · have hBcard:B.card≤p^4:=by simpa [Fintype.card_fun,ZMod.card] using B.card_le_univ
    have hp0:0≤(p:ℝ):=by positivity
    have hp230:(p:ℝ)≤230:=by exact_mod_cast (show p≤230 by omega)
    calc
      (B.card:ℝ)≤(p:ℝ)^4:=by exact_mod_cast hBcard
      _=(p:ℝ)^2*(p:ℝ)^2:=by ring
      _≤(230:ℝ)^2*(p:ℝ)^2:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp0 hp230 2) (by positivity)
      _≤(230:ℝ)^2*(p:ℝ)^(2+ε):=mul_le_mul_of_nonneg_left hp2 (by positivity)
      _≤(M+2)*(p:ℝ)^(2+ε):=mul_le_mul_of_nonneg_right
        (by dsimp [M]; linarith [le_max_right (max C1 C2) ((230:ℝ)^2)]) hpos
  let G : MvPolynomial (Fin 5) (ZMod p) :=
    (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^3*rename Fin.succ (homogeneousComponent 0 F) +
    (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^2*rename Fin.succ (homogeneousComponent 1 F) +
    (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))*rename Fin.succ (homogeneousComponent 2 F) +
    rename Fin.succ (homogeneousComponent 3 F)
  by_cases hq : ∃ (E:Type) (hE:Field E) (hEfin:Fintype E),
    letI : Field E := hE
    letI : Fintype E := hEfin
    ∃ (_:CharP E p) (i:ZMod p→+*E), Fintype.card E=p^3 ∧
      ∃ v:Fin 5→E,v≠0 ∧ eval₂ i v G=0 ∧ ∀ j,eval₂ i v (pderiv j G)=0
  · obtain ⟨E,hE,hEfin,hrest⟩:=hq
    letI : Field E := hE
    letI : Fintype E := hEfin
    obtain ⟨hchar,i,hEc,v,hv,hvs,hgrad⟩:=hrest
    letI : CharP E p := hchar
    have hA : ∀ x:Fin 4→ZMod p,¬(eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0) :=
      fun x hx=>ha ⟨x,hx⟩
    have hI : ∀ v:Fin 4→ZMod p,v≠0→¬(eval v (homogeneousComponent 3 F)=0 ∧
      (∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0) ∧ eval v (homogeneousComponent 2 F)=0) :=
      fun v hv hs=>hi ⟨v,hv,hs⟩
    have hG : G.IsHomogeneous 3 := Green68OfficialHomogenizeCore.homogenize3_hom F
    have hn : ∀ x:Fin 5→ZMod p,x≠0→eval x G=0→∃ j,eval x (pderiv j G)≠0 := by
      intro x hx hzero
      by_contra! hh
      exact Green68OfficialHomogenizeCore.homogenize3_nonsingular F hdeg.le hA hI x hx ⟨hzero,hh⟩
    have hBz : ∀ x∈B,eval (Fin.cons 1 x) G=0 := by
      intro x hx
      exact (Green68OfficialHomogenizeCore.homogenize3_affine_eval F hdeg.le x).trans (hz x hx)
    obtain ⟨V,J,T,hcard,hV,hJ,hT,hTnonzero,hJT,hzV⟩ :=
      Green68OfficialCubicOrbitAnisotropicChartActualFC.cubic_extension_singular_chart
        p i hEc hp3 G hG hn v hv hvs hgrad B hB hBz
    have hani:∀ a:Fin 3→ZMod p,a≠0→eval ![0,a 0,a 1,a 2] (homogeneousComponent 3 J)≠0:=
      fun a ha=>by rw [hJT];exact hTnonzero a ha
    have hJL:=Green68FullAnisotropicNormClassification.leading_classify p hpL J hani
    have hVb := hC1 p hpL V hV J hJ hJL hzV
    have hb : (B.card:ℝ) ≤ (V.card:ℝ)+2*(p:ℝ)^2 := by exact_mod_cast hcard
    calc
      _ ≤ (V.card:ℝ)+2*(p:ℝ)^2 := hb
      _ ≤ M*(p:ℝ)^(2+ε)+2*(p:ℝ)^(2+ε) :=
        add_le_add (hVb.trans (mul_le_mul_of_nonneg_right hM1 hpos))
          (mul_le_mul_of_nonneg_left hp2 (by norm_num))
      _ = _ := by ring
  · have hcomb : ¬∃ (E:Type) (hE:Field E) (hEfin:Fintype E),
        letI : Field E := hE
        letI : Fintype E := hEfin
        ∃ (_:CharP E p) (i:ZMod p→+*E), (Fintype.card E=p^2 ∨ Fintype.card E=p^3) ∧
          ∃ v:Fin 5→E,v≠0 ∧ eval₂ i v G=0 ∧ ∀ j,eval₂ i v (pderiv j G)=0 := by
      rintro ⟨E,hE,hEfin,hrest⟩
      letI : Field E := hE
      letI : Fintype E := hEfin
      obtain ⟨hchar,i,hcard,v,hv,hvs,hgrad⟩:=hrest
      rcases hcard with hcard | hcard
      · apply hq2
        exact ⟨E,hE,hEfin,hchar,i,hcard,v,hv,hvs,hgrad⟩
      · exact hq ⟨E,hE,hEfin,hchar,i,hcard,v,hv,hvs,hgrad⟩
    exact (hC2 p hp3 B hB F hirr hdeg ha hi hcomb hz).trans
      (mul_le_mul_of_nonneg_right (by linarith [hM2]) hpos)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1_H2_R2
