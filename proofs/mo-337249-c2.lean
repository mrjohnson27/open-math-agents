import OMAStatements.S_mo_337249_c2
import Mathlib

/-
Proof of the corrected edition mo-337249-c2, the form a(u, v) = ∫ u v' on H¹₀(Ω) for a nonempty
open Ω ⊆ ℝ. The facts were stated in writing before, without Lean, in the MathOverflow comments
(Pietro Majer, Leo Monsaingeon) and on the upstream repository (ckpxgfnksd-max, pull request
230944; Cameron-Lyons, issue 237629); only this Lean proof is new. Route. The weak relation
∫ u φ' + ∫ u' φ = 0 holds for every compactly supported C¹ function φ on ℝ (integration by parts on
the graphs, then closure). It gives a(u, v) + a(v, u) = 0. If a(k, ·) = 0 then k' = 0 by the
fundamental lemma of the calculus of variations; then k is a constant on ℝ (primitives of test
functions of integral zero) that lies in L²(ℝ), hence zero, which is uniqueness. If every bounded
functional were some a(u, ·), the open mapping theorem would give ‖ψ'‖ ≤ C ‖ψ‖ for all test
functions ψ in Ω, which the bumps ψ(n(x - x0)) contradict. On an interval (a, b) the Poincaré
inequality ‖u‖ ≤ (b - a) ‖u'‖ (Cauchy-Schwarz on test functions, then closure) makes the range of
u ↦ u' closed; test functions are dense in L² (their orthogonal complement is zero by the
fundamental lemma), and test functions of integral zero have test primitives, so every L² function
of integral zero is some u'. Then a(u, ·) = ∫ (-u') v by (1) and the characterization follows.
-/

namespace OMA.P_mo_337249_c2

open OMA.S_mo_337249_c2
open MeasureTheory

open scoped ContDiff InnerProductSpace

section H1

variable {Ω : Set ℝ}

/-- A continuous compactly supported function as an element of `L²(Ω)`. -/
noncomputable def toL2 (Ω : Set ℝ) (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    L2 Ω :=
  ((hf.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).restrict Ω).toLp f

lemma toL2_ae (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    ((toL2 Ω f hf hc : L2 Ω) : ℝ → ℝ) =ᵐ[volume.restrict Ω] f :=
  MemLp.coeFn_toLp _

lemma inner_L2 (f g : L2 Ω) : ⟪f, g⟫_ℝ = ∫ x in Ω, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def]
  congr 1; funext x
  simp [real_inner_eq_re_inner, mul_comm]

lemma inner_toL2 (f : L2 Ω) (g : ℝ → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ⟪f, toL2 Ω g hg hc⟫_ℝ = ∫ x in Ω, (f : ℝ → ℝ) x * g x := by
  rw [inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae (Ω := Ω) g hg hc] with x hx
  rw [hx]

/-- The functional `p ↦ ∫_Ω p.1 φ' + ∫_Ω p.2 φ`. -/
noncomputable def Gφ (Ω : Set ℝ) (φ : ℝ → ℝ) (h1 : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    L2 Ω × L2 Ω →L[ℝ] ℝ :=
  ((innerSL ℝ (toL2 Ω (deriv φ) (h1.continuous_deriv le_rfl) hc.deriv)).comp
      (ContinuousLinearMap.fst ℝ (L2 Ω) (L2 Ω))) +
    ((innerSL ℝ (toL2 Ω φ h1.continuous hc)).comp (ContinuousLinearMap.snd ℝ (L2 Ω) (L2 Ω)))

lemma Gφ_apply (φ : ℝ → ℝ) (h1 : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (p : L2 Ω × L2 Ω) :
    Gφ Ω φ h1 hc p = (∫ x in Ω, (p.1 : ℝ → ℝ) x * deriv φ x) +
      ∫ x in Ω, (p.2 : ℝ → ℝ) x * φ x := by
  simp only [Gφ, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [real_inner_comm, inner_toL2, real_inner_comm, inner_toL2]

/-- Integration by parts for a test function supported in `Ω` against any `C¹` compactly
supported `φ`. -/
lemma ibp (ψ φ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    (∫ x in Ω, ψ x * deriv φ x) + ∫ x in Ω, deriv ψ x * φ x = 0 := by
  have hψ' : HasCompactSupport (deriv ψ) := hψc.deriv
  have e1 : (∫ x in Ω, ψ x * deriv φ x) = ∫ x, ψ x * deriv φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hψΩ h))
    rw [this, zero_mul]
  have e2 : (∫ x in Ω, deriv ψ x * φ x) = ∫ x, deriv ψ x * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : deriv ψ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (hψΩ (tsupport_deriv_subset h)))
    rw [this, zero_mul]
  rw [e1, e2]
  have hd : ∀ x, HasDerivAt ψ (deriv ψ x) x := fun x =>
    ((hψ.differentiable one_ne_zero) x).hasDerivAt
  have hd' : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    ((hφ.differentiable one_ne_zero) x).hasDerivAt
  have i1 : MeasureTheory.Integrable (ψ * deriv φ) :=
    (hψ.continuous.mul (hφ.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      (hψc.mul_right)
  have i2 : MeasureTheory.Integrable (deriv ψ * φ) :=
    ((hψ.continuous_deriv le_rfl).mul hφ.continuous).integrable_of_hasCompactSupport
      (hψ'.mul_right)
  have i3 : MeasureTheory.Integrable (ψ * φ) :=
    (hψ.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hψc.mul_right
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hd x) (fun x _ => hd' x)
    i1 i2 i3
  rw [this]; ring

lemma testGraph_le (φ : ℝ → ℝ) (h1 : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    testGraph Ω ⊆ (LinearMap.ker (Gφ Ω φ h1 hc : L2 Ω × L2 Ω →ₗ[ℝ] ℝ) : Set (L2 Ω × L2 Ω)) := by
  rintro p ⟨ψ, hψ, hψc, hψΩ, h1p, h2p⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Gφ_apply]
  have e1 : (∫ x in Ω, (p.1 : ℝ → ℝ) x * deriv φ x) = ∫ x in Ω, ψ x * deriv φ x := by
    refine integral_congr_ae ?_
    filter_upwards [h1p] with x hx; rw [hx]
  have e2 : (∫ x in Ω, (p.2 : ℝ → ℝ) x * φ x) = ∫ x in Ω, deriv ψ x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [h2p] with x hx; rw [hx]
  rw [e1, e2]
  exact ibp ψ φ (hψ.of_le (by exact_mod_cast le_top)) hψc hψΩ h1 hc

/-- The weak derivative relation on `H¹₀(Ω)`, against every `C¹` compactly supported `φ` on `ℝ`. -/
lemma weak (u : H10 Ω) (φ : ℝ → ℝ) (h1 : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x in Ω, ((u : L2 Ω × L2 Ω).1 : ℝ → ℝ) x * deriv φ x) +
      ∫ x in Ω, ((u : L2 Ω × L2 Ω).2 : ℝ → ℝ) x * φ x = 0 := by
  have hle : H10 Ω ≤ LinearMap.ker (Gφ Ω φ h1 hc : L2 Ω × L2 Ω →ₗ[ℝ] ℝ) := by
    refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · exact (Submodule.span_le).2 (testGraph_le φ h1 hc)
    · exact ContinuousLinearMap.isClosed_ker _
  have := hle u.2
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Gφ_apply] at this
  exact this

end H1

section Form

variable {Ω : Set ℝ}

instance H10_complete : CompleteSpace (H10 Ω) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The bilinear form `(u, v) ↦ ⟪u.1, v.2⟫` on `H¹₀(Ω)`. -/
noncomputable def Bf (Ω : Set ℝ) : H10 Ω →L[ℝ] H10 Ω →L[ℝ] ℝ :=
  (innerSL ℝ : L2 Ω →L[ℝ] L2 Ω →L[ℝ] ℝ).bilinearComp
    ((ContinuousLinearMap.fst ℝ (L2 Ω) (L2 Ω)).comp (H10 Ω).subtypeL)
    ((ContinuousLinearMap.snd ℝ (L2 Ω) (L2 Ω)).comp (H10 Ω).subtypeL)

lemma Bf_apply (u v : H10 Ω) : Bf Ω u v = formA Ω u v := by
  simp only [Bf, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, formA]
  rw [inner_L2]

lemma norm_Bf_le (u : H10 Ω) : ‖Bf Ω u‖ ≤ ‖(u : L2 Ω × L2 Ω).1‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [Bf, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply]
  calc ‖⟪(u : L2 Ω × L2 Ω).1, (v : L2 Ω × L2 Ω).2⟫_ℝ‖
      ≤ ‖(u : L2 Ω × L2 Ω).1‖ * ‖(v : L2 Ω × L2 Ω).2‖ := norm_inner_le_norm _ _
    _ ≤ ‖(u : L2 Ω × L2 Ω).1‖ * ‖v‖ := by
        gcongr
        exact (norm_snd_le _).trans (le_of_eq rfl)

/-- The graph `(ψ, ψ')` of a test function as an element of `H¹₀(Ω)`. -/
noncomputable def gr (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hΩ : tsupport ψ ⊆ Ω) : H10 Ω :=
  ⟨(toL2 Ω ψ hψ.continuous hc,
      toL2 Ω (deriv ψ) (hψ.continuous_deriv (by exact_mod_cast le_top)) hc.deriv),
    subset_closure (Submodule.subset_span ⟨ψ, hψ, hc, hΩ, toL2_ae ψ hψ.continuous hc,
      toL2_ae (deriv ψ) (hψ.continuous_deriv (by exact_mod_cast le_top)) hc.deriv⟩)⟩

lemma locInt (f : L2 Ω) (hΩ : IsOpen Ω) : LocallyIntegrableOn (f : ℝ → ℝ) Ω volume := by
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
  intro k hk hkc
  have hf : MemLp (f : ℝ → ℝ) 2 ((volume.restrict Ω).restrict k) :=
    (Lp.memLp f).restrict k
  have : (volume.restrict Ω).restrict k = volume.restrict k := by
    rw [Measure.restrict_restrict' hΩ.measurableSet, Set.inter_eq_left.2 hk]
  rw [this] at hf
  have : IsFiniteMeasure (volume.restrict k) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hkc.measure_lt_top⟩
  exact hf.integrable (by norm_num)

/-- If `a(k, ·) = 0` then the weak derivative of `k` vanishes. -/
lemma kernel_snd (hΩ : IsOpen Ω) (k : H10 Ω) (hk : ∀ v, formA Ω k v = 0) :
    (k : L2 Ω × L2 Ω).2 = 0 := by
  set f : ℝ → ℝ := ((k : L2 Ω × L2 Ω).2 : ℝ → ℝ)
  have hint : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, φ x • f x = 0 := by
    intro φ hφ hc hsub
    have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    have hφ' : ContDiff ℝ (⊤ : ℕ∞) φ := hφ
    have hw := weak k φ h1 hc
    have hA := hk (gr φ hφ' hc hsub)
    have e : formA Ω k (gr φ hφ' hc hsub) = ∫ x in Ω, ((k : L2 Ω × L2 Ω).1 : ℝ → ℝ) x * deriv φ x := by
      unfold formA
      refine integral_congr_ae ?_
      filter_upwards [toL2_ae (Ω := Ω) (deriv φ) (hφ'.continuous_deriv (by exact_mod_cast le_top))
        hc.deriv] with x hx
      simp only [gr]
      rw [hx]
    rw [e] at hA
    rw [hA, zero_add] at hw
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsub h)), zero_smul]]
    simp only [smul_eq_mul]
    rw [← hw]
    congr 1; funext x; ring
  have := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (locInt _ hΩ) hint
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [ae_restrict_of_ae this, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  exact hx hxΩ

end Form

section NoExist

variable {Ω : Set ℝ}

lemma sq_norm_toL2 (g : ℝ → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ‖(toL2 Ω g hg hc : L2 Ω)‖ ^ 2 = ∫ x in Ω, g x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toL2]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae (Ω := Ω) g hg hc] with x hx
  rw [hx, sq]

/-- If every functional were represented, the open mapping theorem would bound `‖ψ'‖` by
`‖ψ‖` on test functions. -/
lemma deriv_bound (hΩ : IsOpen Ω)
    (h : ∀ F : H10 Ω →L[ℝ] ℝ, ∃ u : H10 Ω, ∀ v, formA Ω u v = F v) :
    ∃ C : ℝ, ∀ ψ : ℝ → ℝ, ∀ (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ),
      tsupport ψ ⊆ Ω → ∫ x in Ω, deriv ψ x ^ 2 ≤ C * ∫ x in Ω, ψ x ^ 2 := by
  have hs : Function.Surjective (Bf Ω) := by
    intro F
    obtain ⟨u, hu⟩ := h F
    exact ⟨u, ContinuousLinearMap.ext fun v => by rw [Bf_apply, hu]⟩
  obtain ⟨C, hC0, hC⟩ := @ContinuousLinearMap.exists_preimage_norm_le ℝ ℝ _ _ (RingHom.id ℝ)
    (H10 Ω) _ _ (H10 Ω →L[ℝ] ℝ) _ _ (Bf Ω) (RingHom.id ℝ) _ _ _ _ _ hs
  refine ⟨C ^ 2, fun ψ hψ hc hΩψ => ?_⟩
  obtain ⟨x, hx, hxn⟩ := hC (Bf Ω (gr ψ hψ hc hΩψ))
  generalize hu : gr ψ hψ hc hΩψ = u at hx hxn
  have hk : ∀ v, formA Ω (x - u) v = 0 := by
    intro v; rw [← Bf_apply, map_sub, hx, sub_self, ContinuousLinearMap.zero_apply]
  have h2 := kernel_snd hΩ (x - u) hk
  have heq : (x : L2 Ω × L2 Ω).2 = (u : L2 Ω × L2 Ω).2 := by
    rw [Submodule.coe_sub, Prod.snd_sub, sub_eq_zero] at h2; exact h2
  have key : ‖(u : L2 Ω × L2 Ω).2‖ ≤ C * ‖(u : L2 Ω × L2 Ω).1‖ := by
    calc ‖(u : L2 Ω × L2 Ω).2‖ = ‖(x : L2 Ω × L2 Ω).2‖ := by rw [heq]
      _ ≤ ‖(x : L2 Ω × L2 Ω)‖ := norm_snd_le _
      _ = ‖x‖ := rfl
      _ ≤ C * ‖Bf Ω u‖ := hxn
      _ ≤ C * ‖(u : L2 Ω × L2 Ω).1‖ := by gcongr; exact norm_Bf_le u
  have e1 : ‖(u : L2 Ω × L2 Ω).1‖ ^ 2 = ∫ x in Ω, ψ x ^ 2 := by
    rw [← hu]; exact sq_norm_toL2 ψ hψ.continuous hc
  have e2 : ‖(u : L2 Ω × L2 Ω).2‖ ^ 2 = ∫ x in Ω, deriv ψ x ^ 2 := by
    rw [← hu]
    exact sq_norm_toL2 (deriv ψ) (hψ.continuous_deriv (by exact_mod_cast le_top)) hc.deriv
  rw [← e1, ← e2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) key 2

lemma bump_facts (r : ℝ) (hr : 0 < r) :
    ∃ b : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧
      tsupport b ⊆ Metric.closedBall 0 (r / 2) ∧ 0 < ∫ y, deriv b y ^ 2 := by
  let c : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hc1 : ContDiff ℝ 1 c := c.contDiff
  refine ⟨c, c.contDiff, c.hasCompactSupport, c.tsupport_eq.le, ?_⟩
  have hne : ∃ y, deriv c y ≠ 0 := by
    by_contra hh
    push Not at hh
    have h0 := is_const_of_deriv_eq_zero (hc1.differentiable one_ne_zero) hh 0 r
    have e0 : c 0 = 1 := c.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_self]; positivity)
    have er : c r = 0 := c.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr]; show r / 2 ≤ r; linarith)
    rw [e0, er] at h0
    exact one_ne_zero h0
  obtain ⟨y, hy⟩ := hne
  have hcont : Continuous fun y => deriv c y ^ 2 := (hc1.continuous_deriv le_rfl).pow 2
  have hcs : HasCompactSupport fun y => deriv c y ^ 2 :=
    c.hasCompactSupport.deriv.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs
    (fun _ => sq_nonneg _) (pow_ne_zero 2 hy)

end NoExist

section NoExist2

variable {Ω : Set ℝ}

lemma noexist (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ F : H10 Ω →L[ℝ] ℝ, ∀ u : H10 Ω, ∃ v : H10 Ω, formA Ω u v ≠ F v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := deriv_bound hΩ hcon
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x0 hx0
  obtain ⟨b, hb, hbc, hbt, hB⟩ := bump_facts r hr
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by exact_mod_cast le_top)
  obtain ⟨n, hn⟩ := exists_nat_gt (C * (∫ y, b y ^ 2) / ∫ y, deriv b y ^ 2)
  have hm0 : (0 : ℝ) < n + 1 := by positivity
  have hm1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hφ : ContDiff ℝ (⊤ : ℕ∞) fun x => b ((n + 1 : ℝ) * (x - x0)) :=
    hb.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hts : tsupport (fun x => b ((n + 1 : ℝ) * (x - x0))) ⊆ Metric.closedBall x0 (r / 2) := by
    refine (tsupport_comp_subset_preimage b (by fun_prop :
      Continuous fun x : ℝ => (n + 1 : ℝ) * (x - x0))).trans ?_
    intro y hy
    have hy' := hbt hy
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
      abs_of_pos hm0] at hy'
    rw [Metric.mem_closedBall, Real.dist_eq]
    nlinarith [abs_nonneg (y - x0)]
  have hcφ : HasCompactSupport fun x => b ((n + 1 : ℝ) * (x - x0)) :=
    (isCompact_closedBall x0 (r / 2)).of_isClosed_subset (isClosed_tsupport _) hts
  have hΩφ : tsupport (fun x => b ((n + 1 : ℝ) * (x - x0))) ⊆ Ω :=
    hts.trans ((Metric.closedBall_subset_ball (by linarith)).trans hball)
  have hd : ∀ y, deriv (fun x => b ((n + 1 : ℝ) * (x - x0))) y =
      (n + 1 : ℝ) * deriv b ((n + 1 : ℝ) * (y - x0)) := by
    intro y
    have h1 : HasDerivAt (fun x : ℝ => (n + 1 : ℝ) * (x - x0)) ((n + 1 : ℝ) * 1) y :=
      ((hasDerivAt_id y).sub_const x0).const_mul (n + 1 : ℝ)
    have h2 := ((hb1.differentiable one_ne_zero) ((n + 1 : ℝ) * (y - x0))).hasDerivAt.comp y h1
    exact h2.deriv.trans (by ring)
  have off : ∀ g : ℝ → ℝ,
      (∀ y, y ∉ tsupport (fun x => b ((n + 1 : ℝ) * (x - x0))) → g y = 0) →
      ∫ y in Ω, g y = ∫ y, g y := by
    intro g hg
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hg y fun h => hy (hΩφ h)
  have scale : ∀ g : ℝ → ℝ, ∫ y, g ((n + 1 : ℝ) * (y - x0)) = (n + 1 : ℝ)⁻¹ * ∫ y, g y := by
    intro g
    rw [integral_sub_right_eq_self (fun y => g ((n + 1 : ℝ) * y)) x0, Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.2 hm0), smul_eq_mul]
  have hA : ∫ y in Ω, (fun x => b ((n + 1 : ℝ) * (x - x0))) y ^ 2 =
      (n + 1 : ℝ)⁻¹ * ∫ y, b y ^ 2 := by
    rw [off _ (fun y hy => by
      have h0 := image_eq_zero_of_notMem_tsupport hy
      simp only at h0 ⊢; rw [h0]; norm_num)]
    exact scale (fun y => b y ^ 2)
  have hBφ : ∫ y in Ω, deriv (fun x => b ((n + 1 : ℝ) * (x - x0))) y ^ 2 =
      (n + 1 : ℝ) * ∫ y, deriv b y ^ 2 := by
    rw [off _ (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (tsupport_deriv_subset h))]; norm_num)]
    simp_rw [hd, mul_pow]
    rw [integral_const_mul, scale (fun y => deriv b y ^ 2)]
    field_simp
  have key := hC _ hφ hcφ hΩφ
  rw [hA, hBφ] at key
  rw [div_lt_iff₀ hB] at hn
  have : (n + 1 : ℝ) * ((n + 1 : ℝ) * ∫ y, deriv b y ^ 2) ≤ C * ∫ y, b y ^ 2 := by
    have := mul_le_mul_of_nonneg_left key hm0.le
    rwa [show (n + 1 : ℝ) * (C * ((n + 1 : ℝ)⁻¹ * ∫ y, b y ^ 2)) = C * ∫ y, b y ^ 2 by
      field_simp] at this
  have hsq : (n : ℝ) * ∫ y, deriv b y ^ 2 ≤ (n + 1 : ℝ) * ((n + 1 : ℝ) * ∫ y, deriv b y ^ 2) := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 + n + 1) hB.le]
  linarith

end NoExist2

section Uniq

variable {Ω : Set ℝ}

/-- `a(u, v) + a(v, u) = 0` on `H¹₀(Ω)`. -/
lemma form_antisymm (u v : H10 Ω) : formA Ω u v + formA Ω v u = 0 := by
  let L : L2 Ω × L2 Ω →L[ℝ] ℝ :=
    ((innerSL ℝ (u : L2 Ω × L2 Ω).1).comp (ContinuousLinearMap.snd ℝ (L2 Ω) (L2 Ω))) +
      ((innerSL ℝ (u : L2 Ω × L2 Ω).2).comp (ContinuousLinearMap.fst ℝ (L2 Ω) (L2 Ω)))
  have hL : ∀ p : L2 Ω × L2 Ω, L p = (∫ x in Ω, ((u : L2 Ω × L2 Ω).1 : ℝ → ℝ) x * (p.2 : ℝ → ℝ) x) +
      ∫ x in Ω, ((u : L2 Ω × L2 Ω).2 : ℝ → ℝ) x * (p.1 : ℝ → ℝ) x := by
    intro p
    simp only [L, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [inner_L2, inner_L2]
  have hle : H10 Ω ≤ LinearMap.ker (L : L2 Ω × L2 Ω →ₗ[ℝ] ℝ) := by
    refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
    refine Submodule.span_le.2 ?_
    rintro p ⟨ψ, hψ, hψc, hψΩ, h1p, h2p⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL]
    have e1 : (∫ x in Ω, ((u : L2 Ω × L2 Ω).1 : ℝ → ℝ) x * (p.2 : ℝ → ℝ) x) =
        ∫ x in Ω, ((u : L2 Ω × L2 Ω).1 : ℝ → ℝ) x * deriv ψ x := by
      refine integral_congr_ae ?_
      filter_upwards [h2p] with x hx; rw [hx]
    have e2 : (∫ x in Ω, ((u : L2 Ω × L2 Ω).2 : ℝ → ℝ) x * (p.1 : ℝ → ℝ) x) =
        ∫ x in Ω, ((u : L2 Ω × L2 Ω).2 : ℝ → ℝ) x * ψ x := by
      refine integral_congr_ae ?_
      filter_upwards [h1p] with x hx; rw [hx]
    rw [e1, e2]
    exact weak u ψ (hψ.of_le (by exact_mod_cast le_top)) hψc
  have := hle v.2
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL] at this
  unfold formA
  rw [← this]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [mul_comm]

lemma form_self (u : H10 Ω) : formA Ω u u = 0 := by
  have := form_antisymm u u
  linarith

lemma form_sub (u u' v : H10 Ω) : formA Ω (u - u') v = formA Ω u v - formA Ω u' v := by
  rw [← Bf_apply, ← Bf_apply, ← Bf_apply, map_sub, ContinuousLinearMap.sub_apply]

/-- A compactly supported smooth function of integral zero has a compactly supported primitive. -/
lemma primitive (h : ℝ → ℝ) (hh : Continuous h) (hc : HasCompactSupport h)
    (h0 : ∫ x, h x = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, deriv φ x = h x := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  set S := max R 0
  have hS : 0 ≤ S := le_max_right _ _
  have hz : ∀ t, S < |t| → h t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport (fun h' => by
    have := hR h'
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith [le_max_left R 0])
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in (-(S + 1))..x, h t) (h x) x :=
    fun x => (hh.integral_hasStrictDerivAt _ x).hasDerivAt
  refine ⟨fun x => ∫ t in (-(S + 1))..x, h t, ?_, ?_, fun x => (hd x).deriv⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt, ?_⟩
    have : deriv (fun x => ∫ t in (-(S + 1))..x, h t) = h := funext fun x => (hd x).deriv
    rw [this]; exact hh
  · refine HasCompactSupport.intro (isCompact_Icc (a := -(S + 1)) (b := S + 1)) fun x hx => ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · show (∫ t in (-(S + 1))..x, h t) = 0
      rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le hx.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hz t ?_
      rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
    · show (∫ t in (-(S + 1))..x, h t) = 0
      rw [intervalIntegral.integral_of_le (by linarith), ← h0]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hz t ?_
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with ht | ht
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith

end Uniq

section Uniq2

variable {Ω : Set ℝ}

/-- If the weak derivative of `k ∈ H¹₀(Ω)` vanishes, then `k = 0`. -/
lemma fst_zero (hΩ : IsOpen Ω) (k : H10 Ω) (h2 : (k : L2 Ω × L2 Ω).2 = 0) :
    (k : L2 Ω × L2 Ω).1 = 0 := by
  have hw : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x in Ω, ((k : L2 Ω × L2 Ω).1 : ℝ → ℝ) x * deriv φ x = 0 := by
    intro φ h1 hc
    have := weak k φ h1 hc
    have e : (∫ x in Ω, ((k : L2 Ω × L2 Ω).2 : ℝ → ℝ) x * φ x) = 0 := by
      rw [h2]
      have : ∫ x in Ω, ((0 : L2 Ω) : ℝ → ℝ) x * φ x = ∫ x in Ω, (0 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
      rw [this, integral_zero]
    rwa [e, add_zero] at this
  have hf2 : MemLp (Ω.indicator ((k : L2 Ω × L2 Ω).1 : ℝ → ℝ)) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).2 (Lp.memLp _)
  have hind : ∀ g : ℝ → ℝ, (∫ x in Ω, ((k : L2 Ω × L2 Ω).1 : ℝ → ℝ) x * g x) =
      ∫ x, Ω.indicator ((k : L2 Ω × L2 Ω).1 : ℝ → ℝ) x * g x := by
    intro g
    rw [← integral_indicator hΩ.measurableSet]
    congr 1; funext x
    by_cases hx : x ∈ Ω
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hint : ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
      Integrable fun x => Ω.indicator ((k : L2 Ω × L2 Ω).1 : ℝ → ℝ) x * g x := by
    intro g hg hc
    exact hf2.integrable_mul (q := 2) (hg.memLp_of_hasCompactSupport hc)
  let c : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hθ : ContDiff ℝ (⊤ : ℕ∞) (c.normed volume) := c.contDiff_normed
  have hθc : HasCompactSupport (c.normed volume) := c.hasCompactSupport_normed
  have hθ1 : ∫ x, c.normed volume x = 1 := c.integral_normed
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      ∫ x, Ω.indicator ((k : L2 Ω × L2 Ω).1 : ℝ → ℝ) x * g x =
        (∫ x, g x) * ∫ x, Ω.indicator ((k : L2 Ω × L2 Ω).1 : ℝ → ℝ) x * c.normed volume x := by
    intro g hg hgc
    have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
    have hθi : Integrable (c.normed volume) := hθ.continuous.integrable_of_hasCompactSupport hθc
    have hcont : Continuous fun x => g x - (∫ y, g y) * c.normed volume x :=
      hg.continuous.sub (continuous_const.mul hθ.continuous)
    have hcs : HasCompactSupport fun x => g x - (∫ y, g y) * c.normed volume x :=
      hgc.sub hθc.mul_left
    have h0 : ∫ x, (g x - (∫ y, g y) * c.normed volume x) = 0 := by
      rw [integral_sub hgi (hθi.const_mul _), integral_const_mul, hθ1, mul_one, sub_self]
    obtain ⟨φ, hφ1, hφc, hφd⟩ := primitive _ hcont hcs h0
    have := hw φ hφ1 hφc
    simp_rw [hφd] at this
    rw [hind] at this
    simp_rw [mul_sub] at this
    rw [integral_sub (hint g hg.continuous hgc)] at this
    · simp_rw [mul_left_comm _ (∫ y, g y)] at this
      rw [integral_const_mul] at this
      linarith
    · simp_rw [mul_left_comm _ (∫ y, g y)]
      exact (hint _ hθ.continuous hθc).const_mul _
  set K := ∫ x, Ω.indicator ((k : L2 Ω × L2 Ω).1 : ℝ → ℝ) x * c.normed volume x
  have hloc : LocallyIntegrableOn (fun x => Ω.indicator ((k : L2 Ω × L2 Ω).1 : ℝ → ℝ) x - K)
      Set.univ volume :=
    ((hf2.locallyIntegrable (by norm_num)).sub (locallyIntegrable_const K)).locallyIntegrableOn _
  have hae := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun g hg hgc _ => by
    have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub, integral_mul_const]
    · have := key g hg hgc
      simp_rw [mul_comm (g _)]
      rw [this]; ring
    · simp_rw [mul_comm (g _)]; exact hint g hg.continuous hgc
    · exact hgi.mul_const _)
  have hae' : Ω.indicator ((k : L2 Ω × L2 Ω).1 : ℝ → ℝ) =ᵐ[volume] fun _ => K := by
    filter_upwards [hae] with x hx
    exact sub_eq_zero.1 (hx (Set.mem_univ x))
  have hK : K = 0 := by
    have := hf2.ae_eq hae'
    rw [memLp_const_iff (by norm_num) (by norm_num), Real.volume_univ] at this
    simpa using this
  rw [hK] at hae'
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [ae_restrict_of_ae hae', ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  rw [Set.indicator_of_mem hxΩ] at hx
  exact hx

lemma uniq (hΩ : IsOpen Ω) (u u' : H10 Ω) (h : ∀ v, formA Ω u v = formA Ω u' v) : u = u' := by
  have hk : ∀ v, formA Ω (u - u') v = 0 := fun v => by rw [form_sub, h, sub_self]
  have h2 := kernel_snd hΩ _ hk
  have h1 := fst_zero hΩ _ h2
  rw [← sub_eq_zero]
  ext1
  exact Prod.ext h1 h2

end Uniq2

section Interval

variable {Ω : Set ℝ}

lemma cd1 {φ : ℝ → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ 1 φ :=
  h.of_le (by exact_mod_cast le_top)

/-- The graphs of test functions already form a subspace. -/
noncomputable def tgSub (Ω : Set ℝ) : Submodule ℝ (L2 Ω × L2 Ω) where
  carrier := testGraph Ω
  zero_mem' := by
    refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, by simp, ?_, ?_⟩
    · exact Lp.coeFn_zero ℝ 2 _
    · simp only [deriv_const']
      exact Lp.coeFn_zero ℝ 2 _
  add_mem' := by
    rintro p q ⟨φ, h1, h2, h3, h4, h5⟩ ⟨ψ, k1, k2, k3, k4, k5⟩
    refine ⟨φ + ψ, h1.add k1, h2.add k2, (tsupport_add φ ψ).trans (Set.union_subset h3 k3),
      ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add p.1 q.1, h4, k4] with x hx h4 k4
      simp only [Prod.fst_add]; rw [hx, Pi.add_apply, h4, k4, Pi.add_apply]
    · have hd : deriv (φ + ψ) = deriv φ + deriv ψ := funext fun x =>
        deriv_add ((cd1 h1).differentiable one_ne_zero x) ((cd1 k1).differentiable one_ne_zero x)
      filter_upwards [Lp.coeFn_add p.2 q.2, h5, k5] with x hx h5 k5
      simp only [Prod.snd_add]; rw [hx, Pi.add_apply, h5, k5, hd, Pi.add_apply]
  smul_mem' := by
    rintro c p ⟨φ, h1, h2, h3, h4, h5⟩
    refine ⟨c • φ, h1.const_smul c, h2.smul_left, (tsupport_smul_subset_right (fun _ => c) φ).trans h3,
      ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c p.1, h4] with x hx h4
      simp only [Prod.smul_fst]; rw [hx, Pi.smul_apply, h4, Pi.smul_apply]
    · have hd : deriv (c • φ) = c • deriv φ := funext fun x =>
        deriv_const_smul c ((cd1 h1).differentiable one_ne_zero x)
      filter_upwards [Lp.coeFn_smul c p.2, h5] with x hx h5
      simp only [Prod.smul_snd]; rw [hx, Pi.smul_apply, h5, hd, Pi.smul_apply]

lemma span_testGraph : (Submodule.span ℝ (testGraph Ω) : Set (L2 Ω × L2 Ω)) ⊆ testGraph Ω :=
  (Submodule.span_le (p := tgSub Ω)).2 le_rfl

/-- Cauchy-Schwarz on an interval. -/
lemma cs_interval (f : ℝ → ℝ) (hf : Continuous f) {a x : ℝ} (hax : a ≤ x) :
    (∫ t in a..x, f t) ^ 2 ≤ (x - a) * ∫ t in a..x, f t ^ 2 := by
  have key : ∀ s : ℝ, 0 ≤ (∫ t in a..x, f t ^ 2) - 2 * s * (∫ t in a..x, f t) +
      s ^ 2 * (x - a) := by
    intro s
    have h0 : 0 ≤ ∫ t in a..x, (f t - s) ^ 2 :=
      intervalIntegral.integral_nonneg hax fun t _ => sq_nonneg _
    have e : (∫ t in a..x, (f t - s) ^ 2) = (∫ t in a..x, f t ^ 2) -
        2 * s * (∫ t in a..x, f t) + s ^ 2 * (x - a) := by
      have i1 : IntervalIntegrable (fun t => f t ^ 2) MeasureTheory.volume a x :=
        (hf.pow 2).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun t => 2 * s * f t) MeasureTheory.volume a x :=
        (continuous_const.mul hf).intervalIntegrable _ _
      have : (fun t => (f t - s) ^ 2) = fun t => (f t ^ 2 - 2 * s * f t) + s ^ 2 := by
        funext t; ring
      rw [this, intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
        intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  rcases eq_or_lt_of_le hax with h | h
  · subst h; simp
  · have hL : 0 < x - a := by linarith
    have := key ((∫ t in a..x, f t) / (x - a))
    have e : (∫ t in a..x, f t ^ 2) - 2 * ((∫ t in a..x, f t) / (x - a)) * (∫ t in a..x, f t) +
        ((∫ t in a..x, f t) / (x - a)) ^ 2 * (x - a) =
        ((x - a) * (∫ t in a..x, f t ^ 2) - (∫ t in a..x, f t) ^ 2) / (x - a) := by
      field_simp; ring
    rw [e] at this
    have := (div_nonneg_iff.1 this)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

end Interval

section Interval2

variable {Ω : Set ℝ}

lemma sq_norm_of_ae (f : L2 Ω) (φ : ℝ → ℝ) (h : (f : ℝ → ℝ) =ᵐ[volume.restrict Ω] φ) :
    ‖f‖ ^ 2 = ∫ x in Ω, φ x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx, sq]

/-- The Poincaré inequality for test functions on an interval. -/
lemma poinc_test {a b : ℝ} (hab : a < b) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hΩ : tsupport ψ ⊆ Set.Ioo a b) :
    ∫ x in Set.Ioo a b, ψ x ^ 2 ≤ (b - a) ^ 2 * ∫ x in Set.Ioo a b, deriv ψ x ^ 2 := by
  have h1 := cd1 hψ
  have hdc : Continuous (deriv ψ) := h1.continuous_deriv le_rfl
  have hd : ∀ t, HasDerivAt ψ (deriv ψ t) t := fun t =>
    ((h1.differentiable one_ne_zero) t).hasDerivAt
  have hψa : ψ a = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have := hΩ h; exact lt_irrefl a this.1
  set J := ∫ t in a..b, deriv ψ t ^ 2
  have hJ : J = ∫ x in Set.Ioo a b, deriv ψ x ^ 2 := by
    show (∫ t in a..b, deriv ψ t ^ 2) = _
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have pt : ∀ x ∈ Set.Ioo a b, ψ x ^ 2 ≤ (b - a) * J := by
    intro x hx
    have e : ψ x = ∫ t in a..x, deriv ψ t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hdc.intervalIntegrable _ _), hψa, sub_zero]
    rw [e]
    have h2 := cs_interval (deriv ψ) hdc hx.1.le
    have h3 : (∫ t in a..x, deriv ψ t ^ 2) ≤ J :=
      intervalIntegral.integral_mono_interval le_rfl hx.1.le hx.2.le
        (Filter.Eventually.of_forall fun t => sq_nonneg _) ((hdc.pow 2).intervalIntegrable _ _)
    have h4 : 0 ≤ ∫ t in a..x, deriv ψ t ^ 2 :=
      intervalIntegral.integral_nonneg hx.1.le fun t _ => sq_nonneg _
    calc (∫ t in a..x, deriv ψ t) ^ 2 ≤ (x - a) * ∫ t in a..x, deriv ψ t ^ 2 := h2
      _ ≤ (b - a) * J := by
        apply mul_le_mul (by linarith [hx.2]) h3 h4 (by linarith)
  have hint : IntegrableOn (fun x => ψ x ^ 2) (Set.Ioo a b) volume :=
    (h1.continuous.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  calc ∫ x in Set.Ioo a b, ψ x ^ 2 ≤ ∫ x in Set.Ioo a b, (b - a) * J :=
        setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioo pt
    _ = (b - a) ^ 2 * ∫ x in Set.Ioo a b, deriv ψ x ^ 2 := by
        rw [setIntegral_const, ← hJ]
        simp [Real.volume_real_Ioo_of_le hab.le]
        ring

lemma poinc {a b : ℝ} (hab : a < b) (u : H10 (Set.Ioo a b)) :
    ‖(u : L2 (Set.Ioo a b) × L2 (Set.Ioo a b)).1‖ ≤
      (b - a) * ‖(u : L2 (Set.Ioo a b) × L2 (Set.Ioo a b)).2‖ := by
  have hS : IsClosed {p : L2 (Set.Ioo a b) × L2 (Set.Ioo a b) | ‖p.1‖ ≤ (b - a) * ‖p.2‖} :=
    isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
  have hT : testGraph (Set.Ioo a b) ⊆
      {p : L2 (Set.Ioo a b) × L2 (Set.Ioo a b) | ‖p.1‖ ≤ (b - a) * ‖p.2‖} := by
    rintro p ⟨ψ, hψ, hψc, hψΩ, h1p, h2p⟩
    show ‖p.1‖ ≤ (b - a) * ‖p.2‖
    have e1 := sq_norm_of_ae p.1 ψ h1p
    have e2 := sq_norm_of_ae p.2 (deriv ψ) h2p
    have := poinc_test hab ψ hψ hψΩ
    rw [← e1, ← e2] at this
    have hba : 0 ≤ b - a := by linarith
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow]
    exact this
  have hu : (u : L2 (Set.Ioo a b) × L2 (Set.Ioo a b)) ∈ closure (Submodule.span ℝ
      (testGraph (Set.Ioo a b)) : Set (L2 (Set.Ioo a b) × L2 (Set.Ioo a b))) := by
    rw [← Submodule.topologicalClosure_coe]; exact u.2
  exact closure_minimal (span_testGraph.trans hT) hS hu

/-- The weak derivative map `H¹₀(Ω) → L²(Ω)`. -/
noncomputable def pi2 (Ω : Set ℝ) : H10 Ω →L[ℝ] L2 Ω :=
  (ContinuousLinearMap.snd ℝ (L2 Ω) (L2 Ω)).comp (H10 Ω).subtypeL

lemma pi2_apply (u : H10 Ω) : pi2 Ω u = (u : L2 Ω × L2 Ω).2 := rfl

lemma range_closed {a b : ℝ} (hab : a < b) : IsClosed (Set.range (pi2 (Set.Ioo a b))) := by
  have hm : 0 ≤ max (b - a) 1 := le_trans zero_le_one (le_max_right _ _)
  have hK : ∀ u, ‖u‖ ≤ (Real.toNNReal (max (b - a) 1) : ℝ) * ‖pi2 (Set.Ioo a b) u‖ := by
    intro u
    rw [Real.coe_toNNReal _ hm, pi2_apply]
    show ‖(u : L2 (Set.Ioo a b) × L2 (Set.Ioo a b))‖ ≤ _
    rw [Prod.norm_def]
    refine max_le ((poinc hab u).trans ?_) ?_
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
  exact ((pi2 (Set.Ioo a b)).antilipschitz_of_bound hK).isClosed_range
    (pi2 (Set.Ioo a b)).uniformContinuous

end Interval2

section Interval3

variable {Ω : Set ℝ}

/-- Test functions, as elements of `L²(Ω)`. -/
noncomputable def testL2 (Ω : Set ℝ) : Submodule ℝ (L2 Ω) :=
  Submodule.span ℝ {f | ∃ (h : ℝ → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h),
    tsupport h ⊆ Ω ∧ f = toL2 Ω h hh.continuous hc}

lemma testL2_dense (hΩ : IsOpen Ω) : (testL2 Ω).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal'] at hf
  have hint : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, φ x • (f : ℝ → ℝ) x = 0 := by
    intro φ hφ hc hsub
    have h0 := hf _ (Submodule.subset_span ⟨φ, hφ, hc, hsub, rfl⟩)
    rw [inner_toL2] at h0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsub h)), zero_smul]]
    simp only [smul_eq_mul]
    rw [← h0]
    congr 1; funext x; ring
  have := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (locInt f hΩ) hint
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [ae_restrict_of_ae this, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  exact hx hxΩ

lemma exists_inner {a b : ℝ} (hab : a < b) {K : Set ℝ} (hK : IsCompact K)
    (hKs : K ⊆ Set.Ioo a b) : ∃ c d, a < c ∧ c < d ∧ d < b ∧ K ⊆ Set.Ioo c d := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨a + (b - a) / 3, b - (b - a) / 3, by linarith, by linarith, by linarith, by simp [h]⟩
  · have h1 := hKs (hK.sInf_mem h)
    have h2 := hKs (hK.sSup_mem h)
    have h3 : sInf K ≤ sSup K := csInf_le hK.bddBelow (hK.sSup_mem h)
    refine ⟨(a + sInf K) / 2, (sSup K + b) / 2, by linarith [h1.1], by linarith [h1.1, h2.2],
      by linarith [h2.2], ?_⟩
    intro x hx
    have l := csInf_le hK.bddBelow hx
    have u := le_csSup hK.bddAbove hx
    constructor <;> linarith [h1.1, h2.2]

lemma primitive_in (h : ℝ → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) {c d : ℝ} (hcd : c < d)
    (hz : ∀ t, t ≤ c ∨ d ≤ t → h t = 0) (h0 : ∫ x, h x = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ tsupport φ ⊆ Set.Icc c d ∧ deriv φ = h := by
  have hcont := hh.continuous
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in c..x, h t) (h x) x :=
    fun x => (hcont.integral_hasStrictDerivAt _ x).hasDerivAt
  have hD : deriv (fun x => ∫ t in c..x, h t) = h := funext fun x => (hd x).deriv
  refine ⟨fun x => ∫ t in c..x, h t, ?_, ?_, hD⟩
  · rw [contDiff_infty_iff_deriv, hD]
    exact ⟨fun x => (hd x).differentiableAt, hh⟩
  · refine closure_minimal ?_ isClosed_Icc
    intro x hx
    by_contra hx'
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx'
    apply hx
    rcases hx' with hx' | hx'
    · show (∫ t in c..x, h t) = 0
      rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le hx'.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hz t (Or.inl ht.2)
    · show (∫ t in c..x, h t) = 0
      rw [intervalIntegral.integral_of_le (by linarith), ← h0]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hz t ?_
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with ht | ht
      · exact Or.inl ht
      · exact Or.inr (by linarith)

lemma mem_range_of_test {a b : ℝ} (hab : a < b) (h : ℝ → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hc : HasCompactSupport h) (hs : tsupport h ⊆ Set.Ioo a b) (h0 : ∫ x, h x = 0) :
    toL2 (Set.Ioo a b) h hh.continuous hc ∈ Set.range (pi2 (Set.Ioo a b)) := by
  obtain ⟨c, d, hac, hcd, hdb, hK⟩ := exists_inner hab hc hs
  obtain ⟨φ, hφ, hφs, hφd⟩ := primitive_in h hh hcd (fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h' => by
      have := hK h'
      rcases ht with ht | ht <;> linarith [this.1, this.2]) h0
  have hφc : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hφs
  have hφΩ : tsupport φ ⊆ Set.Ioo a b := hφs.trans (Set.Icc_subset_Ioo hac hdb)
  refine ⟨gr φ hφ hφc hφΩ, ?_⟩
  rw [pi2_apply]
  subst hφd
  rfl

end Interval3

section Interval4

/-- The constant `1` in `L²(a, b)`. -/
noncomputable def oneL (a b : ℝ) : L2 (Set.Ioo a b) :=
  indicatorConstLp 2 MeasurableSet.univ
    (by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top.ne) (1 : ℝ)

lemma inner_oneL (a b : ℝ) (g : L2 (Set.Ioo a b)) :
    ⟪oneL a b, g⟫_ℝ = ∫ x in Set.Ioo a b, (g : ℝ → ℝ) x := by
  rw [inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
    (μ := volume.restrict (Set.Ioo a b))
    (hμs := by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top.ne) (c := (1 : ℝ))]
    with x hx
  rw [oneL, hx, Set.indicator_of_mem (Set.mem_univ x), one_mul]

lemma setInt_of_support {a b : ℝ} (h : ℝ → ℝ) (hs : tsupport h ⊆ Set.Ioo a b) :
    ∫ x in Set.Ioo a b, h x = ∫ x, h x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hs h')

/-- Every mean-zero `L²` function on `(a, b)` is the weak derivative of an element of `H¹₀`. -/
lemma range_contains {a b : ℝ} (hab : a < b) (g : L2 (Set.Ioo a b))
    (hg : ⟪oneL a b, g⟫_ℝ = 0) : g ∈ Set.range (pi2 (Set.Ioo a b)) := by
  -- a fixed test function of integral one
  let e : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  set θ : ℝ → ℝ := e.normed volume
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := e.contDiff_normed
  have hθc : HasCompactSupport θ := e.hasCompactSupport_normed
  have hθs : tsupport θ ⊆ Set.Ioo a b := by
    rw [e.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -((b - a) / 4) ≤ x - (a + b) / 2 ∧ x - (a + b) / 2 ≤ (b - a) / 4 at hx
    constructor <;> linarith [hx.1, hx.2]
  have hθ1 : ∫ x, θ x = 1 := e.integral_normed
  let θL := toL2 (Set.Ioo a b) θ hθ.continuous hθc
  let P : L2 (Set.Ioo a b) →L[ℝ] L2 (Set.Ioo a b) :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ (oneL a b)).smulRight θL
  have hP : ∀ f, P f = f - ⟪oneL a b, f⟫_ℝ • θL := fun f => by
    simp only [P, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  let R := LinearMap.range (pi2 (Set.Ioo a b) : H10 (Set.Ioo a b) →ₗ[ℝ] L2 (Set.Ioo a b))
  have hR : (R : Set (L2 (Set.Ioo a b))) = Set.range (pi2 (Set.Ioo a b)) := LinearMap.coe_range _
  have hgen : testL2 (Set.Ioo a b) ≤ R.comap (P : L2 (Set.Ioo a b) →ₗ[ℝ] L2 (Set.Ioo a b)) := by
    refine Submodule.span_le.2 ?_
    rintro f ⟨h, hh, hc, hs, rfl⟩
    show P (toL2 (Set.Ioo a b) h hh.continuous hc) ∈ (R : Set (L2 (Set.Ioo a b)))
    rw [hR, hP, inner_oneL]
    set s := ∫ x in Set.Ioo a b, ((toL2 (Set.Ioo a b) h hh.continuous hc : L2 _) : ℝ → ℝ) x
    have hk : ContDiff ℝ (⊤ : ℕ∞) fun x => h x - s * θ x := hh.sub (contDiff_const.mul hθ)
    have hkc : HasCompactSupport fun x => h x - s * θ x := hc.sub hθc.mul_left
    have hks : tsupport (fun x => h x - s * θ x) ⊆ Set.Ioo a b :=
      (tsupport_sub h _).trans (Set.union_subset hs
        ((tsupport_mul_subset_right (f := fun _ => s)).trans hθs))
    have hs' : s = ∫ x, h x := by
      rw [← setInt_of_support h hs]
      refine integral_congr_ae ?_
      exact toL2_ae h hh.continuous hc
    have hk0 : ∫ x, (h x - s * θ x) = 0 := by
      rw [integral_sub (hh.continuous.integrable_of_hasCompactSupport hc)
        ((hθ.continuous.integrable_of_hasCompactSupport hθc).const_mul s),
        integral_const_mul, hθ1, mul_one, hs', sub_self]
    have heq : toL2 (Set.Ioo a b) h hh.continuous hc - s • θL =
        toL2 (Set.Ioo a b) (fun x => h x - s * θ x) hk.continuous hkc := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (toL2 (Set.Ioo a b) h hh.continuous hc) (s • θL),
        Lp.coeFn_smul s θL, toL2_ae (Ω := Set.Ioo a b) h hh.continuous hc,
        toL2_ae (Ω := Set.Ioo a b) θ hθ.continuous hθc,
        toL2_ae (Ω := Set.Ioo a b) (fun x => h x - s * θ x) hk.continuous hkc]
        with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h5, smul_eq_mul]
      simp only [θL] at h4 ⊢
      rw [h4]
    rw [heq]
    exact mem_range_of_test hab _ hk hkc hks hk0
  have hcl : closure (testL2 (Set.Ioo a b) : Set (L2 (Set.Ioo a b))) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, testL2_dense isOpen_Ioo]; rfl
  have hgP : P g = g := by rw [hP, hg, zero_smul, sub_zero]
  have h1 : P g ∈ closure (P '' (testL2 (Set.Ioo a b) : Set (L2 (Set.Ioo a b)))) :=
    image_closure_subset_closure_image P.continuous ⟨g, by rw [hcl]; trivial, rfl⟩
  have h2 : P '' (testL2 (Set.Ioo a b) : Set (L2 (Set.Ioo a b))) ⊆
      Set.range (pi2 (Set.Ioo a b)) := by
    rintro _ ⟨f, hf, rfl⟩
    rw [← hR]; exact hgen hf
  rw [← hgP]
  exact closure_minimal h2 (range_closed hab) h1

/-- Elements of `H¹₀(a, b)` have weak derivative of mean zero. -/
lemma mean_zero {a b : ℝ} (hab : a < b) (u : H10 (Set.Ioo a b)) :
    ∫ x in Set.Ioo a b, ((u : L2 (Set.Ioo a b) × L2 (Set.Ioo a b)).2 : ℝ → ℝ) x = 0 := by
  let e : ContDiffBump ((a + b) / 2) := ⟨b - a, 2 * (b - a), by linarith, by linarith⟩
  have he : ContDiff ℝ 1 e := e.contDiff
  have hin : ∀ x ∈ Set.Ioo a b, x ∈ Metric.ball ((a + b) / 2) e.rIn := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change -(b - a) < x - (a + b) / 2 ∧ x - (a + b) / 2 < b - a
    constructor <;> linarith [hx.1, hx.2]
  have hw := weak u e he e.hasCompactSupport
  have e1 : (∫ x in Set.Ioo a b, ((u : L2 (Set.Ioo a b) × L2 (Set.Ioo a b)).1 : ℝ → ℝ) x *
      deriv e x) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ)) fun x hx => by
      simp only
      rw [(e.eventuallyEq_one_of_mem_ball (hin x hx)).deriv_eq]
      simp]
    simp
  have e2 : (∫ x in Set.Ioo a b, ((u : L2 (Set.Ioo a b) × L2 (Set.Ioo a b)).2 : ℝ → ℝ) x * e x) =
      ∫ x in Set.Ioo a b, ((u : L2 (Set.Ioo a b) × L2 (Set.Ioo a b)).2 : ℝ → ℝ) x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [e.one_of_mem_closedBall (Metric.ball_subset_closedBall (hin x hx)), mul_one]
  rw [e1, e2, zero_add] at hw
  exact hw

lemma solvable {a b : ℝ} (hab : a < b) (F : H10 (Set.Ioo a b) →L[ℝ] ℝ) :
    (∃ u : H10 (Set.Ioo a b), ∀ v, formA (Set.Ioo a b) u v = F v) ↔
    ∃ g : L2 (Set.Ioo a b), (∫ x in Set.Ioo a b, (g : ℝ → ℝ) x = 0) ∧
      ∀ v : H10 (Set.Ioo a b), F v = ∫ x in Set.Ioo a b,
        (g : ℝ → ℝ) x * ((v : L2 (Set.Ioo a b) × L2 (Set.Ioo a b)).1 : ℝ → ℝ) x := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨-(u : L2 (Set.Ioo a b) × L2 (Set.Ioo a b)).2, ?_, fun v => ?_⟩
    · rw [integral_congr_ae (Lp.coeFn_neg _)]
      simp only [Pi.neg_apply]
      rw [integral_neg, mean_zero hab u, neg_zero]
    · rw [← hu v]
      have h := form_antisymm u v
      have e : formA (Set.Ioo a b) v u = -∫ x in Set.Ioo a b,
          ((-(u : L2 (Set.Ioo a b) × L2 (Set.Ioo a b)).2 : L2 (Set.Ioo a b)) : ℝ → ℝ) x *
            ((v : L2 (Set.Ioo a b) × L2 (Set.Ioo a b)).1 : ℝ → ℝ) x := by
        unfold formA
        rw [← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_neg ((u : L2 (Set.Ioo a b) × L2 (Set.Ioo a b)).2)] with x hx
        rw [hx, Pi.neg_apply]; ring
      linarith
  · rintro ⟨g, hg0, hg⟩
    have hm : ⟪oneL a b, -g⟫_ℝ = 0 := by
      rw [inner_oneL, integral_congr_ae (Lp.coeFn_neg g)]
      simp only [Pi.neg_apply]
      rw [integral_neg, hg0, neg_zero]
    obtain ⟨u, hu⟩ := range_contains hab (-g) hm
    refine ⟨u, fun v => ?_⟩
    rw [pi2_apply] at hu
    have h := form_antisymm u v
    rw [hg v]
    have e : formA (Set.Ioo a b) v u = -∫ x in Set.Ioo a b, (g : ℝ → ℝ) x *
        ((v : L2 (Set.Ioo a b) × L2 (Set.Ioo a b)).1 : ℝ → ℝ) x := by
      unfold formA
      rw [hu, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg g] with x hx
      rw [hx, Pi.neg_apply]; ring
    linarith

end Interval4

end OMA.P_mo_337249_c2

theorem OMA.solution : type_of% @OMA.S_mo_337249_c2.main :=
  ⟨fun _ hΩ hne => ⟨fun u => OMA.P_mo_337249_c2.form_self u,
    fun u u' h => OMA.P_mo_337249_c2.uniq hΩ u u' h, OMA.P_mo_337249_c2.noexist hΩ hne⟩,
    fun _ _ hab F => OMA.P_mo_337249_c2.solvable hab F⟩
