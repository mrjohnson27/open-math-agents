import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/-!
# An isolated regular coefficient branch

Choose a minimal positive degree relation over the parameter ring.
Characteristic zero gives a simple root in the coefficient direction.
Lift the finitely many coefficients to polynomials in the parameter
and apply the complex implicit function theorem. The minimal degree
and implicit function arguments adapt @drdedge's earlier proof of
wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H1.
-/
section
open Set MvPolynomial
namespace Orbit
noncomputable def pt (L : Type) [CommRing L] [Algebra L ℂ] (t a : ℂ) :
    MvPolynomial Bool L →+* ℂ := eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then t else a)
end Orbit
end
open Filter Topology Set Polynomial
open scoped ContDiff
namespace Orbit
variable {L : Type} [CommRing L] [Algebra L ℂ] {t : ℂ}
lemma simple_relation (R : Type) [CommRing R] [Algebra R ℂ]
    (inj : Function.Injective (algebraMap R ℂ))
    (a : ℂ) (alg : IsAlgebraic R a) :
    ∃ p : R[X], (p.map (algebraMap R ℂ)).eval a = 0 ∧
      ((p.map (algebraMap R ℂ)).derivative).eval a ≠ 0 := by
  classical
  let f := algebraMap R ℂ
  let P := fun n : ℕ => ∃ p : R[X], p ≠ 0 ∧ p.eval₂ f a = 0 ∧ p.natDegree = n
  have h : ∃ n, P n := by
    obtain ⟨p,hp,hc⟩ := alg
    exact ⟨_,p,hp,hc,rfl⟩
  obtain ⟨p,hp,hc,deg⟩ := Nat.find_spec h
  have low (q : R[X]) (hq : q ≠ 0) (qz : q.eval₂ f a = 0) : p.natDegree ≤ q.natDegree :=
    deg.trans_le (Nat.find_min' h ⟨q,hq,qz,rfl⟩)
  have pos : p.natDegree ≠ 0 := by
    intro h0
    have eq := eq_C_of_natDegree_eq_zero h0
    rw [eq,eval₂_C] at hc
    exact hp (eq.trans (by rw [inj (hc.trans (map_zero f).symm),map_zero]))
  have hd : ((p.map f).derivative).eval a ≠ 0 := by
    have nz : p.derivative ≠ 0 := by
      intro bad
      have ne : (p.map f).derivative ≠ 0 :=
        derivative_ne_zero.mpr (by rwa [natDegree_map_eq_of_injective inj])
      exact ne (by rw [derivative_map,bad,Polynomial.map_zero])
    rw [derivative_map,← eval₂_eq_eval_map]
    exact fun hz => (natDegree_derivative_lt pos).not_ge (low _ nz hz)
  exact ⟨p,by rwa [← eval₂_eq_eval_map],hd⟩

lemma plane_relation (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (a : ℂ) : ∃ Q : MvPolynomial Bool L, ∃ P : ℂ[X],
      (∀ b : ℂ, pt L t b Q = P.eval b) ∧
      P.eval a = 0 ∧ P.derivative.eval a ≠ 0 := by
  let R := Algebra.adjoin L ({t} : Set ℂ)
  obtain ⟨p,hp,dp⟩ := simple_relation R (fun _ _ h => Subtype.ext h) a (ha.1 a)
  choose q hq using fun r : R => Algebra.adjoin_mem_exists_aeval L t r.property
  let f := fun r : R => (q r).eval₂ MvPolynomial.C (MvPolynomial.X true)
  have hf (r : R) (b : ℂ) : pt L t b (f r) = algebraMap R ℂ r := by
    have e : (pt L t b).comp (MvPolynomial.C : L →+* MvPolynomial Bool L) = algebraMap L ℂ :=
      RingHom.ext fun c => MvPolynomial.eval₂Hom_C _ _ _
    unfold f
    rw [hom_eval₂,e]
    have et : pt L t b (MvPolynomial.X true) = t := by simp [pt]
    rw [et]
    exact hq r
  let Q := ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * (MvPolynomial.X false) ^ i
  refine ⟨Q,p.map (algebraMap R ℂ),?_,hp,dp⟩
  intro b
  rw [← eval₂_eq_eval_map,eval₂_eq_sum_range]
  have eb : pt L t b (MvPolynomial.X false) = b := by simp [pt]
  simp only [Q,map_sum,map_mul,map_pow,hf,eb]

lemma plane_analytic (Q : MvPolynomial Bool L) :
    ContDiff ℂ ω (fun x : ℂ × ℂ => pt L x.1 x.2 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [pt,MvPolynomial.eval₂Hom_C]; exact contDiff_const
  | add x y dx dy => simp only [map_add]; exact dx.add dy
  | mul_X x i dx =>
    simp only [map_mul]
    apply dx.mul
    cases i
    · simp [pt]; exact contDiff_snd
    · simp [pt]; exact contDiff_fst
theorem branch_unique (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (a : ℂ) : ∃ (Q : MvPolynomial Bool L) (β : ℂ → ℂ),
      ContDiffAt ℂ ω β t ∧ β t = a ∧ pt L t a Q = 0 ∧ deriv (fun b => pt L t b Q) a ≠ 0 ∧
      ∀ᶠ x : ℂ × ℂ in 𝓝 (t,a), pt L x.1 x.2 Q = 0 ↔ β x.1 = x.2 := by
  obtain ⟨Q,P,eq,hc,hd⟩ := plane_relation ha a
  let F := fun x : ℂ × ℂ => pt L x.1 x.2 Q
  have dc : ContDiffAt ℂ ω F (t,a) := (plane_analytic Q).contDiffAt
  let u := P.derivative.eval a
  have ds : fderiv ℂ F (t,a) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      ContinuousLinearMap.toSpanSingleton ℂ u := by
    have e : HasFDerivAt (fun w => F (t,w))
        (ContinuousLinearMap.toSpanSingleton ℂ u) a := by
      simp_rw [F,eq]
      exact (P.hasDerivAt a).hasFDerivAt
    exact (((dc.differentiableAt (by simp)).hasFDerivAt).comp a
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) t a)).unique e
  have inv : (fderiv ℂ F (t,a) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [ds]
    refine ⟨ContinuousLinearEquiv.ofBijective (ContinuousLinearMap.toSpanSingleton ℂ u) (LinearMap.ker_eq_bot.mpr ?_)
      (LinearMap.range_eq_top.mpr ?_), rfl⟩
    · exact fun x y hxy => mul_right_cancel₀ hd hxy
    · exact fun y => ⟨y / u, div_mul_cancel₀ y hd⟩
  have ne : (ω : ℕ∞ω) ≠ 0 := by simp
  have h : F (t,a) = 0 := (eq a).trans hc
  refine ⟨Q,dc.implicitFunction ne inv,dc.contDiffAt_implicitFunction ne inv,
    dc.implicitFunction_apply_self ne inv,h,?_,?_⟩
  · simp_rw [eq]
    rwa [(P.hasDerivAt a).deriv]
  simpa only [h] using dc.eventually_apply_eq_iff_implicitFunction ne inv
end Orbit
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro t a K L ha
  obtain ⟨Q,β,_,_,h,d,loc⟩ := Orbit.branch_unique ha a
  obtain ⟨U,hU,W,hW,eq⟩ := mem_nhds_prod_iff.mp loc
  refine ⟨Q,h,d,U,hU,W,hW,?_⟩
  intro u hu b hb c hc h₁ h₂
  have eb : β u = b := (eq (a := (u,b)) ⟨hu,hb⟩).mp h₁
  have ec : β u = c := (eq (a := (u,c)) ⟨hu,hc⟩).mp h₂
  exact eb.symm.trans ec
