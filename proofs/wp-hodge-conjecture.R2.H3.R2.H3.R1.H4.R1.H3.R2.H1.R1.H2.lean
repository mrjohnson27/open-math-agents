import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R2_H1_R1
import Mathlib

-- Credit: @drdedge. Support of the entire orbit of a complex projective image.
-- The projection estimates and the analytic image theorem are from
-- @William7743 (#400606, #402251). Adapted for Lean 4.34.
-- The analytic germ field selection is from @drdedge (#413950).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402251
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400606
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413950

/-!
Smooth projective models for the homological image of an algebraic support.
Finite tests for wp-hodge-conjecture.R2.H3.R2.H2.R1.H1.
Credit: @William7743. Statement by @Hennyrick. Parent by @William7743.
The smooth cover, descent, padding and analytic tools below are adapted
from @William7743, PR #400606. We use the lift in arbitrary positive
degree. The new argument in SmallHodge.FiniteSources keeps the entire
map regular on the source while raising dimension, and preselects a
finite list of geometric tests by taking the span in a quotient.
-- Source: https://github.com/William7743/open-math-agents/blob/68116499be04dd5569910ca5bdd781d0716784a8/proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H1.lean

The analytic argument uses a closed and dᶜ-closed representative of every
functional and a finite part of a tower of smooth covers. Vanishing on
the bottom term propagates through the tower. Rational separation gives
the required equality of homological images inside the ambient variety.

For the geometric input, project to a hypersurface and work over roots
of the discriminant. Separate colliding sections by successive blowups.
Orders along arcs through the boundary control termination. The final
product construction puts every branch in the requested dimension, and
the projection maps preserve the support bound.

Adaptations include the chain and analytic arguments of @scipher888
(#366223), the common-projection argument of @zxcipo753 and @William7743,
and the argument for two generators in Mathlib/FieldTheory/PrimitiveElement.lean
at 0df444a360eaa60ab8c11dca51a86af692955474. Sources are identified below.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Uniform bound for a scalar family, using the directional Cauchy
-- argument of @scipher888, PR #366223. The radius and sup bound
-- here are independent of the chosen cochain.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- The one-dimensional Cauchy bounds below adapt @scipher888, PR #366223.
-- Keep the complex derivative. We need continuity and a local Lipschitz
-- estimate on this derivative itself in the tangent incidence argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/reductions/wp-hodge-conjecture.R2.H3.R2.lean
-- Credit: @William7743. Git blob e38dc31754be1de08b49089995469873308b2fc8.
-- The concluding witness is retained, with a specified evaluation at the original matrix.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/reductions/wp-hodge-conjecture.R2.H1.R1.H2.R1.lean
-- Credit: @William7743 with earlier sources marked below. Only elementary
-- scaling and homogenization facts are duplicated to isolate dependencies.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.H3.R1.lean
-- Adapted from the common-projection argument of @zxcipo753 and
-- @William7743, reductions/wp-hodge-conjecture.R2.H3.R2.lean, lines 254–273.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/reductions/wp-hodge-conjecture.R2.H1.R1.H2.R1.lean#L275-L278
-- Countability argument from @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Reused from @scipher888, PR #366223.
-- Modified convexity to star convexity. Extracted and adapted the retraction chain map.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Reused from @scipher888, PR #366223.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Reused from @scipher888, PR #366223.
-- Expose the subdivision operators and their carrier identities.
-- The two-open-sets bound below is strengthened to arbitrary chains,
-- simultaneously with the iteration count. No cycle is assumed.

noncomputable section

-- From #402251, source 3702
namespace SmallHodge
open Set Filter Metric
open scoped Topology

theorem bounded_local_derivative {d : ℕ} {u₀ : Fin d → ℂ} {r₀ M : ℝ}
    (hr₀pos : 0 < r₀) (hpos : 0 ≤ M) {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hr₀sub : closedBall u₀ r₀ ⊆ U)
    {g : (Fin d → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U)
    (hM : ∀ w ∈ closedBall u₀ r₀, ‖g w‖ ≤ M)
    (u) (hu : u ∈ Metric.closedBall u₀ (r₀ / 2)) : ‖fderiv ℂ g u‖ ≤ 2 * M / r₀ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let v₁ : Fin d → ℂ := (‖v‖⁻¹ : ℝ) • v
    have hv₁ : ‖v₁‖ = 1 := by
      simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
    let γ : ℂ → ℂ := fun z => g (u + z • v₁)
    have hmaps : ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 2), u + z • v₁ ∈ Metric.closedBall u₀ r₀ := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
      calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
        _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
        _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
        _ ≤ r₀ / 2 + r₀ / 2 := by linarith
        _ = r₀ := by ring
    have hγ_on : DifferentiableOn ℂ γ (Metric.closedBall 0 (r₀ / 2)) :=
      hg.comp ((differentiable_const u).add (differentiable_id.smul_const v₁)).differentiableOn
        (fun z hz => hr₀sub (hmaps z hz))
    have hγ_diff : DiffContOnCl ℂ γ (Metric.ball 0 (r₀ / 2)) := by
      refine ⟨hγ_on.mono Metric.ball_subset_closedBall, ?_⟩
      rw [closure_ball (0 : ℂ) (by positivity)]
      exact hγ_on.continuousOn
    have hderiv_γ : HasDerivAt γ ((fderiv ℂ g u) v₁) 0 := by
      have hgu : HasFDerivAt g (fderiv ℂ g u) (u + (0 : ℂ) • v₁) := by
        have h1 : HasFDerivAt g (fderiv ℂ g u) u :=
          (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall
            (by linarith : r₀ / 2 ≤ r₀) hu)))).hasFDerivAt
        have h0eq : u + (0 : ℂ) • v₁ = u := by simp
        rwa [h0eq]
      have hline : HasDerivAt (fun z : ℂ => u + z • v₁) v₁ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u
      exact hgu.comp_hasDerivAt 0 hline
    have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 2)
      (C := M) (by positivity) hγ_diff (fun z hz => hM _ (hmaps z (Metric.sphere_subset_closedBall hz)))
    rw [hderiv_γ.deriv] at hca
    have hscale : (fderiv ℂ g u) v = (‖v‖ : ℂ) • (fderiv ℂ g u) v₁ := by
      rw [← map_smul]; congr 1
      rw [Complex.coe_smul]
      simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
    rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
    have hle : M / (r₀ / 2) = 2 * M / r₀ := by ring
    rw [hle] at hca
    nlinarith

theorem bounded_local_variation {d : ℕ} {u₀ : Fin d → ℂ} {r₀ M : ℝ}
    (hr₀pos : 0 < r₀) (hpos : 0 ≤ M) {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hr₀sub : closedBall u₀ r₀ ⊆ U)
    {g : (Fin d → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U)
    (hM : ∀ w ∈ closedBall u₀ r₀, ‖g w‖ ≤ M)
    {u : Fin d → ℂ} (hu : u ∈ closedBall u₀ (r₀/2)) :
    dist (g u) (g u₀) ≤ (2*M/r₀) * dist u u₀ := by
  have hfd_bound := bounded_local_derivative hr₀pos hpos hU hr₀sub hg hM
  have hg_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 2), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 2),
      ‖g u₁ - g u₂‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hhf : ∀ w ∈ Metric.closedBall u₀ (r₀ / 2),
        HasFDerivWithinAt g (fderiv ℂ g w) (Metric.closedBall u₀ (r₀ / 2)) w := fun w hw =>
      ((hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hw)))).hasFDerivAt).hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhf hfd_bound
      (convex_closedBall u₀ (r₀ / 2)) hu₂ hu₁
  rw [dist_eq_norm,dist_eq_norm]
  exact hg_lip u hu u₀ (mem_closedBall_self (by positivity))
end SmallHodge

-- From #402251, source 3779
namespace SmallHodge
open Set Filter Metric
open scoped Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ}
    {F : ℕ → (Fin d → ℂ) → ℂ} {f : (Fin d → ℂ) → ℂ}

theorem cauchy_uniform_differences
    (op : IsOpen U) {r : ℝ} (pos : 0 < r) (sub : closedBall x r ⊆ U)
    (diff : ∀ n, DifferentiableOn ℂ (F n) U) (lim : TendstoUniformlyOn F f atTop U)
    (ε : ℝ) (hp : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N, dist (fderiv ℂ (F n) x) (fderiv ℂ (F m) x) < ε ∧
      ∀ y ∈ closedBall x (r/2), dist (F n y - F m y) (F n x - F m x) ≤ ε * dist y x := by
  obtain ⟨N,bound⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.1 lim (ε*r/8) (by positivity))
  refine ⟨N,fun n hn m hm => ?_⟩
  have h : ∀ y ∈ closedBall x r, ‖(F n - F m) y‖ ≤ ε*r/4 := by
    intro y hy
    rw [Pi.sub_apply,← dist_eq_norm]
    linarith [bound n hn y (sub hy),bound m hm y (sub hy),
      dist_triangle_left (F n y) (F m y) (f y)]
  have small : 2 * (ε*r/4) / r < ε := by rw [div_lt_iff₀ pos]; nlinarith
  have hx := op.mem_nhds (sub (mem_closedBall_self pos.le))
  constructor
  · rw [dist_eq_norm,← fderiv_sub ((diff n).differentiableAt hx) ((diff m).differentiableAt hx)]
    exact lt_of_le_of_lt (bounded_local_derivative pos (by positivity) op sub
      ((diff n).sub (diff m)) h _ (mem_closedBall_self (by positivity))) small
  intro y hy
  exact (bounded_local_variation pos (by positivity) op sub
    ((diff n).sub (diff m)) h hy).trans (mul_le_mul_of_nonneg_right small.le dist_nonneg)

theorem uniform_analytic (op : IsOpen U) (diff : ∀ n, DifferentiableOn ℂ (F n) U)
    (lim : TendstoUniformlyOn F f atTop U) (hx : x ∈ U) : DifferentiableAt ℂ f x := by
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (op.mem_nhds hx)
  have estimates := cauchy_uniform_differences op pos sub diff lim
  have c : CauchySeq (fun n => fderiv ℂ (F n) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,h⟩ := estimates ε hε
    exact ⟨N,fun n hn m hm => (h n hn m hm).1⟩
  obtain ⟨D,hd⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨D,hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)⟩
  intro ε he
  have part : 0 < ε/3 := by positivity
  obtain ⟨N,bd⟩ := estimates _ part
  obtain ⟨n,hn,near⟩ := ((eventually_ge_atTop N).and (Metric.tendsto_nhds.mp hd _ part)).exists
  have slope := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp
    ((diff n).differentiableAt (op.mem_nhds hx)).hasFDerivAt) part
  filter_upwards [closedBall_mem_nhds x (half_pos pos),slope] with y hy inc
  have limy := lim.tendsto_at (sub (closedBall_subset_closedBall (by linarith : r/2 ≤ r) hy))
  have delta : dist (f y - F n y) (f x - F n x) ≤ ε/3 * dist y x := by
    apply le_of_tendsto ((limy.sub tendsto_const_nhds).dist ((lim.tendsto_at hx).sub tendsto_const_nhds))
    exact (eventually_ge_atTop N).mono (fun m hm => (bd m hm n hn).2 y hy)
  rw [dist_eq_norm,dist_eq_norm] at delta
  rw [dist_eq_norm] at near
  have rest := ContinuousLinearMap.le_of_opNorm_le _ near.le (y - x)
  change ‖f y - f x - D (y - x)‖ ≤ ε * ‖y - x‖
  change ‖F n y - F n x - (fderiv ℂ (F n) x) (y - x)‖ ≤ ε / 3 * ‖y - x‖ at inc
  rw [show f y - f x - D (y - x) =
    (f y - F n y - (f x - F n x)) +
    (F n y - F n x - (fderiv ℂ (F n) x) (y - x)) +
    (fderiv ℂ (F n) x - D) (y - x) by rw [ContinuousLinearMap.sub_apply]; abel]
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add delta inc) rest).trans (by linarith)))
end SmallHodge

-- From #402251, source 3845
namespace SmallHodge
open Set Filter Metric
open scoped Topology
variable {X : Type} [TopologicalSpace X] {d : ℕ} {x : X} {f g : X → ℂ} {U V : Set X}

structure ComplexCharts (X : Type) [TopologicalSpace X] (d : ℕ) where
  patches : Set (OpenPartialHomeomorph X (Fin d → ℂ))
  cover : ∀ x, ∃ e ∈ patches, x ∈ e.source

def ComplexCharts.HolAt (A : ComplexCharts X d) (f : X → ℂ) (x : X) : Prop :=
  ∀ e ∈ A.patches, x ∈ e.source → DifferentiableAt ℂ (f ∘ e.symm) (e x)

def ComplexCharts.Hol (A : ComplexCharts X d) (U : Set X) (f : X → ℂ) : Prop :=
  ∀ x ∈ U, A.HolAt f x
variable {A : ComplexCharts X d}

theorem ComplexCharts.HolAt.const (A : ComplexCharts X d) (x : X) (c : ℂ) :
    A.HolAt (fun _ => c) x :=
  fun _ _ _ => differentiableAt_const _

theorem ComplexCharts.HolAt.add (hf : A.HolAt f x) (hg : A.HolAt g x) :
    A.HolAt (fun y => f y + g y) x :=
  fun e he hx => (hf e he hx).add (hg e he hx)

theorem ComplexCharts.HolAt.mul (hf : A.HolAt f x) (hg : A.HolAt g x) :
    A.HolAt (fun y => f y * g y) x :=
  fun e he hx => (hf e he hx).mul (hg e he hx)

theorem ComplexCharts.HolAt.congr (hf : A.HolAt f x) (h : f =ᶠ[𝓝 x] g) : A.HolAt g x := by
  intro e he hx
  have hlim : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa [ContinuousAt,e.left_inv hx] using e.continuousAt_symm (e.map_source hx)
  exact (hf e he hx).congr_of_eventuallyEq (h.symm.comp_tendsto hlim)

theorem ComplexCharts.Hol.pull (h : A.Hol U f)
    {e : OpenPartialHomeomorph X (Fin d → ℂ)} (he : e ∈ A.patches) :
    DifferentiableOn ℂ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) := by
  intro y hy
  have a := h _ hy.2 e he (e.map_target hy.1)
  rw [e.right_inv hy.1] at a
  exact a.differentiableWithinAt

theorem ComplexCharts.Hol.limit {F : ℕ → X → ℂ} (h : ∀ n, A.Hol U (F n)) (op : IsOpen U)
    (lim : TendstoUniformlyOn F f atTop U) : A.Hol U f := by
  intro x hx e he hs
  have ul : TendstoUniformlyOn (fun n => F n ∘ e.symm) (f ∘ e.symm)
      atTop (e.target ∩ e.symm ⁻¹' U) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε pos
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim ε pos] with n hn
    exact fun y hy => hn _ hy.2
  exact uniform_analytic (e.isOpen_inter_preimage_symm op) (fun n => (h n).pull he) ul
    ⟨e.map_source hs,by rwa [mem_preimage,e.left_inv hs]⟩
end SmallHodge

-- From #402251, source 3901
namespace SmallHodge
open Set Filter Metric BoundedContinuousFunction
open scoped Topology

structure TableEntry (I X : Type) where
  row : I
  pt : X
variable {I X : Type} [TopologicalSpace X] {d : ℕ} {A : ComplexCharts X d}
instance (I X : Type) : TopologicalSpace (TableEntry I X) := ⊥
instance (I X : Type) : DiscreteTopology (TableEntry I X) := ⟨rfl⟩

abbrev Entries (I X : Type) := TableEntry I X →ᵇ ℂ

def table (p : Entries I X) (i : I) (x : X) := p ⟨i,x⟩

structure AnalyticTables (A : ComplexCharts X d) (I : Type) where
  U : I → Set X
  op : ∀ i, IsOpen (U i)
  law : Submodule ℂ (I → X → ℂ)
  closed : IsClosed (law : Set (I → X → ℂ))
  congr : ∀ {f g : I → X → ℂ}, f ∈ law → (∀ i, EqOn (f i) (g i) (U i)) → g ∈ law
variable (R : AnalyticTables A I)

def AnalyticTables.space : Submodule ℂ (Entries I X) where
  carrier := {p | table p ∈ R.law ∧ (∀ i, A.Hol (R.U i) (table p i)) ∧
    ∀ i x, x ∉ R.U i → table p i x = 0}
  zero_mem' := ⟨R.law.zero_mem,fun _ x _ => ComplexCharts.HolAt.const A x 0,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro p q ⟨lp,hp,zp⟩ ⟨lq,hq,zq⟩
    refine ⟨R.law.add_mem lp lq,fun i x h => (hp i x h).add (hq i x h),?_⟩
    intro i x hx
    change table p i x + table q i x = 0
    rw [zp i x hx,zq i x hx,add_zero]
  smul_mem' := by
    rintro c p ⟨l,h,z⟩
    refine ⟨R.law.smul_mem c l,fun i x hx =>
      (ComplexCharts.HolAt.const A x c).mul (h i x hx),?_⟩
    intro i x hx
    change c * table p i x = 0
    rw [z i x hx,mul_zero]

abbrev AnalyticTables.B := ↥R.space

theorem AnalyticTables.space_closed : IsClosed (R.space : Set (Entries I X)) := by
  refine isClosed_of_closure_subset (fun p hp => ?_)
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp hp
  have eq (i : I) : TendstoUniformlyOn (fun n => table (u n) i) (table p i) atTop univ := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp lim ε he] with n hn
    rw [dist_comm] at hn
    exact fun x _ => lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := p) (g := u n) ⟨i,x⟩) hn
  have pt (i : I) (x : X) := (eq i).tendsto_at (mem_univ x)
  have hlim : Tendsto (fun n => table (u n)) atTop (𝓝 (table p)) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (pt i))
  refine ⟨R.closed.mem_of_tendsto hlim (Eventually.of_forall fun n => (hu n).1),
    fun i => ComplexCharts.Hol.limit (fun n => (hu n).2.1 i) (R.op i)
      ((eq i).mono (subset_univ _)),?_⟩
  intro i x hx
  exact tendsto_nhds_unique (pt i x) (tendsto_const_nhds.congr
    (fun n => ((hu n).2.2 i x hx).symm))

instance AnalyticTables.complete : CompleteSpace R.B := R.space_closed.completeSpace_coe
variable {R}

def AnalyticTables.atRow (b : R.B) := table b.val

theorem AnalyticTables.hol_of (b : R.B) (i) : A.Hol (R.U i) (AnalyticTables.atRow b i) :=
  b.property.2.1 i

theorem AnalyticTables.zero_of (b : R.B) (i x) (h : x ∉ R.U i) :
    AnalyticTables.atRow b i x = 0 := b.property.2.2 i x h

theorem AnalyticTables.norm_row (b : R.B) (i x) :
    ‖AnalyticTables.atRow b i x‖ ≤ ‖b‖ := norm_coe_le_norm b.val ⟨i,x⟩

theorem AnalyticTables.dist_rows {b c : R.B} {r : ℝ} (pos : 0 ≤ r)
    (h : ∀ i, ∀ x ∈ R.U i, dist (AnalyticTables.atRow b i x) (AnalyticTables.atRow c i x) ≤ r) :
    dist b c ≤ r := by
  apply (BoundedContinuousFunction.dist_le pos).mpr
  rintro ⟨i,x⟩
  change dist (AnalyticTables.atRow b i x) (AnalyticTables.atRow c i x) ≤ r
  by_cases hx : x ∈ R.U i
  · exact h i x hx
  rwa [AnalyticTables.zero_of b _ _ hx,AnalyticTables.zero_of c _ _ hx,dist_self]
end SmallHodge

-- From #402251, source 3989
namespace SmallHodge
open Set Filter Metric BoundedContinuousFunction
open scoped Topology
open AnalyticTables
variable {I J X : Type} [TopologicalSpace X] {d : ℕ}
    {A : ComplexCharts X d} {R : AnalyticTables A I} {S : AnalyticTables A J}

theorem AnalyticTables.pack {f : I → X → ℂ} (law : f ∈ R.law)
    (hol : ∀ i, A.Hol (R.U i) (f i)) {C : ℝ} (pos : 0 ≤ C)
    (bd : ∀ i, ∀ x ∈ R.U i, ‖f i x‖ ≤ C) :
    ∃ b : R.B, ∀ i, EqOn (atRow b i) (f i) (R.U i) := by
  classical
  let g : TableEntry I X → ℂ := fun a => if a.pt ∈ R.U a.row then f a.row a.pt else 0
  have bounded (a : TableEntry I X) : ‖g a‖ ≤ C := by
    unfold g
    split
    · exact bd _ _ ‹_›
    simpa using pos
  let p : Entries I X := ofNormedAddCommGroupDiscrete g C bounded
  have ok (i) : EqOn (table p i) (f i) (R.U i) := fun x hx => if_pos hx
  have hp : p ∈ R.space := by
    refine ⟨R.congr law (fun i => (ok i).symm),?_,fun i x hx => if_neg hx⟩
    intro i x hx
    exact (hol i x hx).congr ((ok i).symm.eventuallyEq_of_mem ((R.op i).mem_nhds hx))
  exact ⟨⟨p,hp⟩,ok⟩
end SmallHodge

-- From #402251, source 4017
namespace SmallHodge
open Set Filter Metric AnalyticTables
open scoped Topology
variable {d : ℕ}

def modelCharts (d : ℕ) : ComplexCharts (Fin d → ℂ) d where
  patches := {OpenPartialHomeomorph.refl _}
  cover := fun _ => ⟨_,rfl,mem_univ _⟩

theorem model_hol {f : (Fin d → ℂ) → ℂ} {x} :
    (modelCharts d).HolAt f x ↔ DifferentiableAt ℂ f x := by
  constructor
  · exact fun h => h _ rfl (mem_univ _)
  intro h e he _
  change e = OpenPartialHomeomorph.refl _ at he
  subst e
  exact h

def ballTables (x : Fin d → ℂ) (r : ℝ) : AnalyticTables (modelCharts d) Unit where
  U := fun _ => ball x r
  op := fun _ => isOpen_ball
  law := ⊤
  closed := isClosed_univ
  congr := fun _ _ => Submodule.mem_top

def rowEval {I X : Type} [TopologicalSpace X] {A : ComplexCharts X d}
    (R : AnalyticTables A I) (i : I) (x : X) : R.B →L[ℂ] ℂ :=
  let L : R.B →ₗ[ℂ] ℂ := {
    toFun b := atRow b i x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  L.mkContinuous 1 (fun b => by rw [one_mul]; exact norm_row b i x)

theorem ball_family {x : Fin d → ℂ} {r : ℝ} {J : Set ℝ} (compact : IsCompact J)
    (F : ℝ → (Fin d → ℂ) → ℂ)
    (cont : ContinuousOn (Function.uncurry F) (J ×ˢ closedBall x r))
    (hol : ∀ t ∈ J, ∀ y ∈ ball x r, DifferentiableAt ℂ (F t) y) :
    ∃ g : ℝ → (ballTables x r).B, ContinuousOn g J ∧
      ∀ t ∈ J, ∀ y ∈ ball x r, rowEval (ballTables x r) () y (g t) = F t y := by
  have K := compact.prod (isCompact_closedBall x r)
  obtain ⟨C,bd⟩ := K.exists_bound_of_continuousOn cont
  have pack_one (t : ℝ) (ht : t ∈ J) :
      ∃ b : (ballTables x r).B, ∀ y ∈ ball x r, atRow b () y = F t y := by
    obtain ⟨b,eq⟩ := pack (R := ballTables x r) (f := fun _ => F t)
      Submodule.mem_top (fun _ y hy => model_hol.mpr (hol t ht y hy))
      (C := max C 0) (le_max_right _ _)
      (fun _ y hy => (bd (t,y) ⟨ht,ball_subset_closedBall hy⟩).trans (le_max_left _ _))
    exact ⟨b,fun y hy => eq () hy⟩
  choose! g hg using pack_one
  refine ⟨g,?_,hg⟩
  have uc := K.uniformContinuousOn_of_continuous cont
  apply UniformContinuousOn.continuousOn
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,s⟩ := Metric.uniformContinuousOn_iff.mp uc _ (half_pos he)
  refine ⟨δ,hδ,fun u hu v hv near => lt_of_le_of_lt (dist_rows (half_pos he).le ?_) (half_lt_self he)⟩
  rintro ⟨⟩ y hy
  rw [hg u hu y hy,hg v hv y hy]
  have hy' : y ∈ closedBall x r := ball_subset_closedBall hy
  apply le_of_lt
  apply s (u,y) ⟨hu,hy'⟩ (v,y) ⟨hv,hy'⟩
  simpa [Prod.dist_eq] using near
end SmallHodge

-- From #402251, source 4082
namespace SmallHodge
open Set Filter Metric AnalyticTables MeasureTheory
open scoped Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ} {a b r : ℝ}

theorem analytic_integral_ball (F : ℝ → (Fin d → ℂ) → ℂ) (pos : 0 < r)
    (cont : ContinuousOn (Function.uncurry F) (uIcc a b ×ˢ closedBall x r))
    (hol : ∀ t ∈ uIcc a b, ∀ y ∈ ball x r, DifferentiableAt ℂ (F t) y) :
    DifferentiableAt ℂ (fun y => ∫ t in a..b, F t y) x := by
  obtain ⟨g,cg,rep⟩ := ball_family isCompact_uIcc F cont hol
  have int : IntervalIntegrable g volume a b := cg.intervalIntegrable
  let G := ∫ t in a..b, g t
  have dg := model_hol.mp (hol_of G () x (mem_ball_self pos))
  apply dg.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x pos] with y hy
  change (∫ t in a..b, F t y) = rowEval (ballTables x r) () y (∫ t in a..b, g t)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ int]
  exact intervalIntegral.integral_congr fun t ht => (rep t ht y hy).symm

theorem analytic_interval (F : ℝ → (Fin d → ℂ) → ℂ) (op : IsOpen U) (hx : x ∈ U)
    (cont : ContinuousOn (Function.uncurry F) (uIcc a b ×ˢ U))
    (hol : ∀ t ∈ uIcc a b, ∀ y ∈ U, DifferentiableAt ℂ (F t) y) :
    DifferentiableAt ℂ (fun y => ∫ t in a..b, F t y) x := by
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  exact analytic_integral_ball F pos (cont.mono (Set.prod_mono Subset.rfl sub))
    (fun t ht y hy => hol t ht y (sub (ball_subset_closedBall hy)))
end SmallHodge

-- From #402251, source 4111
namespace SmallHodge
open Set Filter Metric Complex
open scoped Topology Real
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ} {c : ℂ} {r : ℝ}

theorem analytic_circle (F : ℂ → (Fin d → ℂ) → ℂ) (op : IsOpen U) (hx : x ∈ U)
    (pos : 0 ≤ r)
    (cont : ∀ z ∈ sphere c r, ∀ y ∈ U, ContinuousAt (Function.uncurry F) (z,y))
    (hol : ∀ z ∈ sphere c r, ∀ y ∈ U, DifferentiableAt ℂ (F z) y) :
    DifferentiableAt ℂ (fun y => ∮ z in C(c,r), F z y) x := by
  let G : ℝ → (Fin d → ℂ) → ℂ := fun t y => deriv (circleMap c r) t • F (circleMap c r t) y
  refine analytic_interval (a := 0) (b := 2*π) G op hx ?_ ?_
  · rintro ⟨t,y⟩ ⟨_,hy⟩
    have h : ContinuousAt (fun p : ℝ × (Fin d → ℂ) => deriv (circleMap c r) p.1) (t,y) := by
      simp_rw [deriv_circleMap]
      exact ((continuous_circleMap _ _).continuousAt.comp continuousAt_fst).mul continuousAt_const
    let k : ℝ × (Fin d → ℂ) → ℂ × (Fin d → ℂ) := fun p => (circleMap c r p.1,p.2)
    have hk : ContinuousAt k (t,y) :=
      ((continuous_circleMap _ _).continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
    have hF : ContinuousAt (Function.uncurry F) (k (t,y)) :=
      cont _ (circleMap_mem_sphere c pos t) _ hy
    exact (h.smul (hF.comp (f := k) hk)).continuousWithinAt
  intro t _ y hy
  exact (differentiableAt_const (deriv (circleMap c r) t)).smul
    (hol _ (circleMap_mem_sphere c pos t) _ hy)

theorem analytic_dslope (F : ℂ → (Fin d → ℂ) → ℂ) (v : (Fin d → ℂ) → ℂ)
    (op : IsOpen U) (hx : x ∈ U) (pos : 0 < r)
    (into : ∀ y ∈ U, v y ∈ ball (0 : ℂ) r) (dv : ∀ y ∈ U, DifferentiableAt ℂ v y)
    (cont : ∀ z ∈ sphere (0 : ℂ) r, ∀ y ∈ U, ContinuousAt (Function.uncurry F) (z,y))
    (hol : ∀ z ∈ sphere (0 : ℂ) r, ∀ y ∈ U, DifferentiableAt ℂ (F z) y)
    (base : ∀ y ∈ U, DifferentiableAt ℂ (F 0) y)
    (line : ∀ y ∈ U, DifferentiableOn ℂ (fun z => F z y) (closedBall (0 : ℂ) r)) :
    DifferentiableAt ℂ (fun y => dslope (fun z => F z y) 0 (v y)) x := by
  let G : ℂ → (Fin d → ℂ) → ℂ := fun z y => (z - v y)⁻¹ • dslope (fun w => F w y) 0 z
  have eq (y) (hy : y ∈ U) :
      ((2 * π * I : ℂ)⁻¹ • ∮ z in C(0,r), G z y) = dslope (fun z => F z y) 0 (v y) := by
    have h₀ := closedBall_mem_nhds (0 : ℂ) pos
    have hc := (continuousOn_dslope h₀).2 ⟨(line y hy).continuousOn,(line y hy).differentiableAt h₀⟩
    apply Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (countable_singleton 0) (into y hy) hc
    intro z hz
    apply (differentiableAt_dslope_of_ne (show z ≠ 0 from hz.2)).mpr
    exact (line y hy).differentiableAt (closedBall_mem_nhds_of_mem hz.1)
  have nz (z) (hz : z ∈ sphere (0 : ℂ) r) : z ≠ 0 :=
    sphere_disjoint_ball.ne_of_mem hz (mem_ball_self pos)
  have nd (z) (hz : z ∈ sphere (0 : ℂ) r) (y) (hy : y ∈ U) : z - v y ≠ 0 :=
    sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz (into y hy))
  have cg (z) (hz : z ∈ sphere (0 : ℂ) r) (y) (hy : y ∈ U) :
      ContinuousAt (Function.uncurry G) (z,y) := by
    have p : ContinuousAt (fun a : ℂ × (Fin d → ℂ) => a.1 - v a.2) (z,y) :=
      continuousAt_fst.sub ((dv _ hy).continuousAt.comp continuousAt_snd)
    have d : ContinuousAt (fun a : ℂ × (Fin d → ℂ) =>
        a.1⁻¹ • (F a.1 a.2 - F 0 a.2)) (z,y) :=
      (continuousAt_fst.inv₀ (nz _ hz)).smul ((cont _ hz _ hy).sub
        ((base _ hy).continuousAt.comp continuousAt_snd))
    apply ((p.inv₀ (nd _ hz _ hy)).smul d).congr
    filter_upwards [continuousAt_fst.eventually_ne (nz _ hz)] with a ha
    simp only [Function.uncurry,G,dslope_of_ne _ ha,slope,sub_zero,vsub_eq_sub]
    rfl
  have hg (z) (hz : z ∈ sphere (0 : ℂ) r) (y) (hy : y ∈ U) : DifferentiableAt ℂ (G z) y := by
    simp only [G,dslope_of_ne _ (nz _ hz),slope,sub_zero,vsub_eq_sub]
    exact ((differentiableAt_const z |>.sub (dv _ hy)).inv (nd _ hz _ hy)).smul
      (differentiableAt_const z⁻¹ |>.smul ((hol _ hz _ hy).sub (base _ hy)))
  have dg := analytic_circle G op hx pos.le cg hg
  exact ((differentiableAt_const ((2 * π * I : ℂ)⁻¹)).smul dg).congr_of_eventuallyEq
    (eventually_of_mem (op.mem_nhds hx) fun y hy => (eq y hy).symm)
end SmallHodge

-- From #402251, source 4181
namespace SmallHodge
open Set Filter Metric
open scoped Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → ℂ}

theorem directional_hol (op : IsOpen U) (diff : DifferentiableOn ℂ f U) (v : Fin d → ℂ) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y v) U := by
  intro x hx
  let k : ℂ × (Fin d → ℂ) → (Fin d → ℂ) := fun p => p.2 + p.1 • v
  let F (z : ℂ) (y) := f (y + z • v)
  have dk : Differentiable ℂ k := by
    unfold k
    fun_prop
  have nb : k ⁻¹' U ∈ 𝓝 ((0 : ℂ),x) :=
    dk.continuous.continuousAt.preimage_mem_nhds
      (op.mem_nhds (show k (0,x) ∈ U by simpa [k] using hx))
  obtain ⟨r,pos,into⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nb
  have joint (z) (hz : z ∈ closedBall (0 : ℂ) r) (y) (hy : y ∈ ball x r) :
      DifferentiableAt ℂ (Function.uncurry F) (z,y) := by
    have inn : (z,y) ∈ closedBall ((0 : ℂ),x) r :=
      mem_closedBall.mpr (max_le (mem_closedBall.mp hz) (mem_ball.mp hy).le)
    exact (diff.differentiableAt (op.mem_nhds (into inn))).comp (z,y) (dk _)
  have param (z) (hz : z ∈ closedBall (0 : ℂ) r) (y) (hy : y ∈ ball x r) :
      DifferentiableAt ℂ (F z) y :=
    (joint z hz y hy).comp y ((differentiableAt_const z).prodMk differentiableAt_id)
  have line (y) (hy : y ∈ ball x r) :
      DifferentiableOn ℂ (fun z => F z y) (closedBall (0 : ℂ) r) :=
    fun z hz => ((joint z hz y hy).comp z (f := fun w => (w,y))
      (differentiableAt_id.prodMk (differentiableAt_const y))).differentiableWithinAt
  have h := analytic_dslope F (fun _ => 0) isOpen_ball (mem_ball_self (x := x) pos) pos
    (fun _ _ => mem_ball_self pos) (fun _ _ => differentiableAt_const _)
    (fun z hz y hy => (joint z (sphere_subset_closedBall hz) y hy).continuousAt)
    (fun z hz => param z (sphere_subset_closedBall hz))
    (param 0 (mem_closedBall_self pos.le)) line
  apply DifferentiableAt.differentiableWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hx] with y hy
  rw [dslope_same]
  have dl : HasDerivAt (fun z : ℂ => y + z • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
  have der : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
    simpa using (diff.differentiableAt (op.mem_nhds hy)).hasFDerivAt
  exact (der.comp_hasDerivAt 0 dl).deriv.symm
end SmallHodge

-- From #402251, source 4227
namespace SmallHodge
open Set
open scoped ContDiff Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)}

theorem scalar_smooth (op : IsOpen U) {f : (Fin d → ℂ) → ℂ}
    (diff : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero => simpa using diff.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen op,contDiffOn_clm_apply]
    exact ⟨diff,by simp,fun v => ih (directional_hol op diff v)⟩

theorem finite_hol_smooth {I : Type} [Fintype I] (op : IsOpen U)
    {f : (Fin d → ℂ) → (I → ℂ)} (diff : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ ∞ f U := by
  have h : ContDiffOn ℂ ∞ f U := by
    apply contDiffOn_pi.mpr
    intro i
    exact scalar_smooth op (differentiableOn_pi.mp diff i)
  exact h.restrict_scalars ℝ
end SmallHodge

-- From #402251, source 4253
namespace SupportDimension
open Module LinearMap
variable {𝕜 E F W : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

def splitProjection (V : Submodule 𝕜 E) : E →L[𝕜] V :=
  V.subtype.leftInverse.toContinuousLinearMap

theorem splitProjection_fix (V : Submodule 𝕜 E) (x : V) : splitProjection V x.val = x :=
  LinearMap.leftInverse_apply_of_inj V.ker_subtype x

theorem splitProjection_zero (V : Submodule 𝕜 E) (x : E) (hx : x ∈ V)
    (hz : splitProjection V x = 0) : x = 0 := by
  let y : V := ⟨x,hx⟩
  have h : y = 0 := (splitProjection_fix V y).symm.trans hz
  exact congrArg Subtype.val h

theorem adapted_equiv (A : E →L[𝕜] F) :
    ∃ e : E ≃L[𝕜] (ker A.toLinearMap × LinearMap.range A.toLinearMap),
      (e : E →L[𝕜] _) = (splitProjection (ker A.toLinearMap)).prod
        ((splitProjection (LinearMap.range A.toLinearMap)).comp A) := by
  let K := ker A.toLinearMap
  let R := LinearMap.range A.toLinearMap
  let T := (splitProjection K).prod ((splitProjection R).comp A)
  have inj : Function.Injective T.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change (splitProjection K x,splitProjection R (A x)) = (0,0) at hx
    apply splitProjection_zero K x _ (congrArg Prod.fst hx)
    exact splitProjection_zero R (A x) ⟨x,rfl⟩ (congrArg Prod.snd hx)
  have eq : finrank 𝕜 E = finrank 𝕜 (K × R) := by
    rw [finrank_prod,add_comm]
    exact A.toLinearMap.finrank_range_add_finrank_ker.symm
  exact ⟨(LinearMap.linearEquivOfInjective T.toLinearMap inj eq).toContinuousLinearEquiv,rfl⟩
end SupportDimension

-- From #402251, source 4309
namespace SupportDimension
open Set Filter
open scoped Topology
variable {𝕜 E F : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem inverse_patch {f : E → F} {x : E} {e : E ≃L[𝕜] F}
    (smooth : ContDiffAt 𝕜 1 f x) (diff : HasFDerivAt f (e : E →L[𝕜] F) x) :
    ∃ g : F → E, g (f x) = x ∧ ContDiffAt 𝕜 1 g (f x) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ u in 𝓝 x, g (f u) = u) := by
  let : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have st := smooth.hasStrictFDerivAt' diff one_ne_zero
  let h := st.toOpenPartialHomeomorph f
  have pt : h.symm (f x) = x := st.localInverse_apply_image
  refine ⟨h.symm,pt,?_,st.eventually_right_inverse,st.eventually_left_inverse⟩
  apply h.contDiffAt_symm (f₀' := e) st.image_mem_toOpenPartialHomeomorph_target
  · rw [pt]
    exact diff
  · rw [pt]
    exact smooth
end SupportDimension

-- From #402251, source 4333
namespace SupportDimension
open Set Filter
open scoped Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem immersion_inverse {f : E → F} {u : E} (smooth : ContDiffAt ℂ 1 f u)
    (inj : Function.Injective (fderiv ℂ f u)) :
    ∃ g : F → E, DifferentiableAt ℂ g (f u) ∧ (∀ᶠ v in 𝓝 u, g (f v) = v) := by
  let A := fderiv ℂ f u
  let P := A.toLinearMap.leftInverse.toContinuousLinearMap
  have iden : P.comp A = ContinuousLinearMap.id ℂ E :=
    ContinuousLinearMap.ext (fun x => LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (show Function.Injective A.toLinearMap from inj)) x)
  have der : HasFDerivAt (P ∘ f) ((ContinuousLinearEquiv.refl ℂ E) : E →L[ℂ] E) u := by
    have h := P.hasFDerivAt.comp u (smooth.differentiableAt one_ne_zero).hasFDerivAt
    change HasFDerivAt (P ∘ f) (P.comp A) u at h
    rw [iden] at h
    exact h
  obtain ⟨g,_,reg,_,ret⟩ := inverse_patch (P.contDiff.contDiffAt.comp u smooth) der
  exact ⟨g ∘ P,(reg.differentiableAt one_ne_zero).comp (f u) P.differentiableAt,ret⟩
end SupportDimension

-- From #402251, source 4414
namespace SupportDimension
open OMA.S_wp_hodge_conjecture
open scoped Topology NNReal

lemma complex_derivative_lipschitz {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u₀ : HChartSpace d} (hu₀ : u₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall u₀ r ⊆ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℂ g) (Metric.closedBall u₀ r) := by
  obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let r₀ : ℝ := R / 2
  have hr₀pos : 0 < r₀ := by positivity
  have hr₀sub : Metric.closedBall u₀ r₀ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith : r₀ < R)).trans hRsub
  have hcomp : IsCompact (Metric.closedBall u₀ r₀) := isCompact_closedBall u₀ r₀
  have hcont : ContinuousOn g (Metric.closedBall u₀ r₀) :=
    (hg.continuousOn).mono hr₀sub
  obtain ⟨M₀, hM₀⟩ := (hcomp.image_of_continuousOn hcont.norm).bddAbove
  let M : ℝ := max M₀ 0
  have hMnn : 0 ≤ M := le_max_right _ _
  have hM : ∀ w ∈ Metric.closedBall u₀ r₀, ‖g w‖ ≤ M := fun w hw =>
    le_trans (hM₀ ⟨w, hw, rfl⟩) (le_max_left _ _)
  have hfd_bound : ∀ u ∈ Metric.closedBall u₀ (r₀ / 2), ‖fderiv ℂ g u‖ ≤ 2 * M / r₀ := by
    intro u hu
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let γ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u + z • v₁)
      have hmaps : ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 2), u + z • v₁ ∈ Metric.closedBall u₀ r₀ := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 2 + r₀ / 2 := by linarith
          _ = r₀ := by ring
      have hγ_on : DifferentiableOn ℂ γ (Metric.closedBall 0 (r₀ / 2)) :=
        hg.comp ((differentiable_const u).add (differentiable_id.smul_const v₁)).differentiableOn
          (fun z hz => hr₀sub (hmaps z hz))
      have hγ_diff : DiffContOnCl ℂ γ (Metric.ball 0 (r₀ / 2)) := by
        refine ⟨hγ_on.mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact hγ_on.continuousOn
      have hderiv_γ : HasDerivAt γ ((fderiv ℂ g u) v₁) 0 := by
        have hgu : HasFDerivAt g (fderiv ℂ g u) (u + (0 : ℂ) • v₁) := by
          have h1 : HasFDerivAt g (fderiv ℂ g u) u :=
            (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall
              (by linarith : r₀ / 2 ≤ r₀) hu)))).hasFDerivAt
          have h0eq : u + (0 : ℂ) • v₁ = u := by simp
          rwa [h0eq]
        have hline : HasDerivAt (fun z : ℂ => u + z • v₁) v₁ 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u
        exact hgu.comp_hasDerivAt 0 hline
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 2)
        (C := M) (by positivity) hγ_diff (fun z hz => hM _ (hmaps z (Metric.sphere_subset_closedBall hz)))
      rw [hderiv_γ.deriv] at hca
      have hscale : (fderiv ℂ g u) v = (‖v‖ : ℂ) • (fderiv ℂ g u) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]
        simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hle : M / (r₀ / 2) = 2 * M / r₀ := by ring
      rw [hle] at hca
      nlinarith
  have hg_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 2), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 2),
      ‖g u₁ - g u₂‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hhf : ∀ w ∈ Metric.closedBall u₀ (r₀ / 2),
        HasFDerivWithinAt g (fderiv ℂ g w) (Metric.closedBall u₀ (r₀ / 2)) w := fun w hw =>
      ((hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hw)))).hasFDerivAt).hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhf hfd_bound
      (convex_closedBall u₀ (r₀ / 2)) hu₂ hu₁
  have hfd_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 4), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 4),
      ‖fderiv ℂ g u₁ - fderiv ℂ g u₂‖ ≤ (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let δ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u₁ + z • v₁) - g (u₂ + z • v₁)
      have hmaps : ∀ u ∈ Metric.closedBall u₀ (r₀ / 4), ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 4),
          u + z • v₁ ∈ Metric.closedBall u₀ (r₀ / 2) := by
        intro u hu z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 4 + r₀ / 4 := by linarith
          _ = r₀ / 2 := by ring
      have hδ_diff : DiffContOnCl ℂ δ (Metric.ball 0 (r₀ / 4)) := by
        have h1 : DifferentiableOn ℂ (fun z : ℂ => g (u₁ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₁).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₁ hu₁ z hz)))
        have h2 : DifferentiableOn ℂ (fun z : ℂ => g (u₂ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₂).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₂ hu₂ z hz)))
        refine ⟨(h1.sub h2).mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact (h1.sub h2).continuousOn
      have hderiv_δ : HasDerivAt δ ((fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁) 0 := by
        have h1 : HasDerivAt (fun z : ℂ => g (u₁ + z • v₁)) ((fderiv ℂ g u₁) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₁) (u₁ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₁)))).hasFDerivAt
            have h0eq : u₁ + (0 : ℂ) • v₁ = u₁ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₁ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₁
          exact hgu.comp_hasDerivAt 0 hline
        have h2 : HasDerivAt (fun z : ℂ => g (u₂ + z • v₁)) ((fderiv ℂ g u₂) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₂) (u₂ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₂)))).hasFDerivAt
            have h0eq : u₂ + (0 : ℂ) • v₁ = u₂ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₂ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₂
          exact hgu.comp_hasDerivAt 0 hline
        exact h1.sub h2
      have hbd_sph : ∀ z ∈ Metric.sphere (0 : ℂ) (r₀ / 4), ‖δ z‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
        intro z hz
        have h1 := hg_lip (u₁ + z • v₁) (hmaps u₁ hu₁ z (Metric.sphere_subset_closedBall hz))
          (u₂ + z • v₁) (hmaps u₂ hu₂ z (Metric.sphere_subset_closedBall hz))
        have hsub : (u₁ + z • v₁) - (u₂ + z • v₁) = u₁ - u₂ := by abel
        simpa [δ, hsub] using h1
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 4)
        (C := (2 * M / r₀) * ‖u₁ - u₂‖) (by positivity) hδ_diff hbd_sph
      rw [hderiv_δ.deriv] at hca
      have hscale : (fderiv ℂ g u₁ - fderiv ℂ g u₂) v = (‖v‖ : ℂ) • (fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]; simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hEq : (2 * M / r₀) * ‖u₁ - u₂‖ / (r₀ / 4) = (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by field_simp; ring
      rw [hEq] at hca
      nlinarith
  refine ⟨r₀ / 4, by positivity,
    (Metric.closedBall_subset_closedBall (by linarith : r₀ / 4 ≤ r₀)).trans hr₀sub,
    ⟨8 * M / r₀ ^ 2,by positivity⟩,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm]
  exact hfd_lip u hu v hv

theorem complex_c1 {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u : HChartSpace d} (hu : u ∈ U) : ContDiffAt ℂ 1 g u := by
  obtain ⟨r,hr,sub,K,lip⟩ := complex_derivative_lipschitz hU hg hu
  refine contDiffAt_one_iff.mpr ⟨fderiv ℂ g,_,Metric.closedBall_mem_nhds u hr,
    lip.continuousOn,?_⟩
  exact fun v hv => (hg.differentiableAt (hU.mem_nhds (sub hv))).hasFDerivAt
end SupportDimension

-- From #402251, source 4715
namespace SupportDimension
open Set Filter
open scoped Topology NNReal ENNReal

lemma pointwise_dim {E F : Type} [MetricSpace E] [MetricSpace F] [SecondCountableTopology E]
    {s : Set E} (h : E → F) (bound : ∀ x ∈ s, ∃ C : ℝ,
      ∀ᶠ y in 𝓝[s] x, dist (h y) (h x) ≤ C * dist y x) :
    dimH (h '' s) ≤ dimH s := by
  let A (i : ℕ × ℕ) := {x ∈ s | ∀ y ∈ s, dist y x < 1 / ((i.2 : ℝ)+1) →
    dist (h y) (h x) ≤ i.1 * dist y x}
  have cover : s ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨C,b⟩ := bound _ hx
    obtain ⟨k,hk⟩ := exists_nat_gt C
    obtain ⟨r,hr,near⟩ := Metric.mem_nhdsWithin_iff.mp b
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hr
    apply mem_iUnion.mpr
    refine ⟨(k,j),hx,fun y hy dist_lt => ?_⟩
    exact (near ⟨Metric.mem_ball.mpr (dist_lt.trans hj),hy⟩).trans
      (mul_le_mul_of_nonneg_right hk.le dist_nonneg)
  refine (dimH_mono (image_mono cover)).trans ?_
  rw [image_iUnion,dimH_iUnion]
  refine iSup_le fun i => le_trans ?_ (dimH_mono (show A i ⊆ s from fun _ h => h.1))
  apply dimH_image_le_of_locally_lipschitzOn
  intro x hx
  let r := 1 / ((i.2 : ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  let V := Metric.ball x (r/2) ∩ A i
  have near : V ∈ 𝓝[A i] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hr))) self_mem_nhdsWithin
  refine ⟨(i.1 : ℝ≥0),V,near,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  rintro u ⟨hu,au⟩ v ⟨hv,av⟩
  have lut : dist u x < r/2 := Metric.mem_ball.mp hu
  have lvt : dist x v < r/2 := by rw [dist_comm]; exact Metric.mem_ball.mp hv
  have lt : dist u v < r := (dist_triangle _ x _).trans_lt (by linarith)
  simpa only [NNReal.coe_natCast] using av.2 u au.1 lt
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]

end SupportDimension

-- From #402251, source 4784
namespace SupportDimension
open MvPolynomial Cardinal Set
variable {I J F K : Type} [Field F] [Field K] [Algebra F K]

lemma span_tuple (t : J → K) :
    let S := Algebra.adjoin F (range t)
    let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
    Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := by
  intro S v
  constructor
  intro x
  have mem : x ∈ Algebra.adjoin F (range v) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨q,hq⟩ := (Algebra.adjoin_range_eq_range_aeval F t).le x.property
    refine ⟨q, Subtype.ext ?_⟩
    change S.val (aeval v q) = x.val
    rw [comp_aeval_apply]
    exact hq
  exact isAlgebraic_algebraMap (⟨x,mem⟩ : Algebra.adjoin F (range v))

lemma algebraic_tuple [Finite J] (t : J → K) (ht : ¬ AlgebraicIndependent F t)
    (y : I → K) (hy : ∀ i, IsAlgebraic (Algebra.adjoin F (range t)) (y i))
    (u : J → MvPolynomial I F) :
    ¬ AlgebraicIndependent F ((aeval y) ∘ u) := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let B := Subalgebra.algebraicClosure S K
  have : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).mpr
    (fun a b h => Subtype.ext (congrArg (Subtype.val : B → K) h))
  have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := span_tuple t
  have inside (p : MvPolynomial I F) : aeval y p ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C]
      exact (B.restrictScalars F).algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact B.mul_mem hp (hy i)
  intro hi
  let w : J → B := fun j => ⟨aeval y (u j), inside (u j)⟩
  have hw : AlgebraicIndependent F w :=
    AlgebraicIndependent.of_comp (B.val.restrictScalars F) hi
  have bound := hw.cardinalMk_le_trdeg
  rw [← trdeg_add_eq F S, trdeg_eq_zero (R := S), add_zero] at bound
  have indep := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v bound).1
  exact ht (indep.map (f := S.val) Subtype.val_injective.injOn)

lemma algebraic_from_scale (t : J → K) (p : MvPolynomial J F)
    (hp : aeval (0 : J → K) p = 1) (z : K) (h : aeval (fun i => t i / z) p = 0) :
    IsAlgebraic (Algebra.adjoin F (range t)) z := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let w : J → Polynomial S := fun j => Polynomial.C (v j) * Polynomial.X
  let r : Polynomial S := aeval w p
  have eq (u : K) : Polynomial.aeval u r = aeval (fun j => t j * u) p := by
    let φ := (Polynomial.aeval u : Polynomial S →ₐ[S] K).restrictScalars F
    change φ (aeval w p) = _
    rw [comp_aeval_apply]
    have e : (fun j => φ (w j)) = fun j => t j * u := by
      funext j
      change Polynomial.aeval u (Polynomial.C (v j) * Polynomial.X) = _
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    rw [e]
  have hr : r ≠ 0 := by
    intro hz
    have e := eq 0
    rw [hz, map_zero, show (fun j => t j * (0 : K)) = 0 from funext fun _ => mul_zero _, hp] at e
    exact zero_ne_one e
  apply IsAlgebraic.inv_iff.mp
  exact ⟨r,hr, by rw [eq]; simpa only [div_eq_mul_inv] using h⟩

lemma countable_equations [Finite I] (P : I → MvPolynomial J K) :
    ∃ F : Subfield K, Countable F ∧
      ∃ Q : I → MvPolynomial J F, ∀ i, ∀ y : J → K, aeval y (Q i) = aeval y (P i) := by
  classical
  let S : Set K := ⋃ i, ((P i).coeffs : Set K)
  have finite : S.Finite := finite_iUnion fun i => Finset.finite_toSet _
  let F := Subfield.closure S
  have ct : Countable F := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr finite.countable) le_rfl))
  have lift (i : I) : P i ∈ range (MvPolynomial.map (algebraMap F K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, Subfield.subset_closure (mem_iUnion.mpr ⟨i,hc⟩)⟩,rfl⟩
  choose Q hQ using show ∀ i, ∃ q : MvPolynomial J F,
      MvPolynomial.map (algebraMap F K) q = P i from lift
  refine ⟨F,ct,Q,?_⟩
  intro i y
  rw [← hQ i, aeval_map_algebraMap]
end SupportDimension

-- From #402251, source 4877
namespace SupportDimension
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
section Avoidance
open MvPolynomial
open scoped Pointwise
variable {σ τ : Type}

theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh

theorem cone_certificate [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (L₀ : τ × σ → ℂ)
    (good : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
      ∃ j, (∑ i : σ, L₀ (j,i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (τ × σ) ℂ, eval L₀ p = 1 ∧
      ∀ L : τ × σ → ℂ, eval L p ≠ 0 →
        ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
          ∃ j, (∑ i : σ, L (j,i) * z i) ≠ 0 := by
  let row := fun j : τ => ∑ i : σ, C (L₀ (j,i)) * X i
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ A ∪ Set.range row, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨j,hj⟩ := good z hn (fun f hf => hz f (.inl hf))
    apply hj
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using hz (row j) (.inr (Set.mem_range_self j))
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  let R := MvPolynomial (τ × σ) ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let U := fun j : τ => ∑ i : σ, C (X (j,i) : R) * X i
  let J := Ideal.span (F '' A ∪ Set.range U)
  let I := RingHom.ker (eval L₀)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · obtain ⟨d,hd⟩ := hom f hf
      exact ⟨d,hd.map C⟩
    · exact ⟨1,IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      simp only [Function.comp_def, F, map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro f (hf | ⟨j, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f,hf,rfl⟩))
    change F (row j) ∈ J ⊔ B
    have ht : U j ∈ J := Ideal.subset_span (.inr (Set.mem_range_self j))
    have hd : F (row j) - U j ∈ B := by
      simp only [row, F, U, map_sum, map_mul, map_C, map_X, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul, ← map_sub]
      apply Ideal.mul_mem_right
      have hker : C (L₀ (j,i)) - X (j,i) ∈ I := by
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hker
    exact (sub_add_cancel (F (row j)) (U j)) ▸
      (show F (row j) - U j + U j ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left ht))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval L₀) at hp
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro L hLp z hn hz
  by_contra bad
  have bad' : ∀ j, (∑ i : σ, L (j,i) * z i) = 0 := by
    intro j
    by_contra hj
    exact bad ⟨j,hj⟩
  have van : J ≤ RingHom.ker (eval₂Hom (eval L) z) := by
    rw [show J = Ideal.span (F '' A ∪ Set.range U) from rfl, Ideal.span_le]
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, F, eval₂Hom_map_hom]
      have hcomp : (eval L).comp (C : ℂ →+* R) = RingHom.id ℂ :=
        RingHom.ext fun r => eval_C r
      rw [hcomp]
      exact hz f hf
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simpa only [U, map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X'] using bad' j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h := van (kill i)
  rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
  exact (mul_ne_zero hLp (pow_ne_zero N hi)) h

theorem row_certificate {n k : ℕ} {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (p : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ)
      (L : Fin (k+1) × Fin (n+1) → ℂ), eval L p = 1 ∧
      ∀ T : Fin (k+1) × Fin (n+1) → ℂ, eval T p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ r, (∑ i, T (r,i) * z i) ≠ 0 := by
  obtain ⟨⟨A,hom,hy⟩,M,hM⟩ := hY
  let L : Fin (k+1) × Fin (n+1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p,hp,good⟩ := cone_certificate A hom L
    (fun z hn hz => hM z hn ((hy _).2 ⟨z,hn,rfl,hz⟩))
  refine ⟨p,L,hp,?_⟩
  intro T hT z _ hz
  obtain ⟨w,hw,he,hwA⟩ := (hy _).1 hz
  obtain ⟨r,hr⟩ := good T hT w hw hwA
  exact ⟨r,fun h => hr (dot_eq_zero_of_projPt_eq hw he.symm (fun i => T (r,i)) h)⟩
end Avoidance
end SupportDimension

-- From #402251, source 5036
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {n k : ℕ}

lemma column_equations {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (L : Fin (k+1) × Fin (n+1) → ℂ) (P : Fin (n+1) → MvPolynomial (Fin (k+1)) ℂ),
      (∀ b, aeval (0 : Fin (k+1) → ℂ) (P b) = 1) ∧
      ∀ y, y ≠ 0 → projPt y ∈ Y →
      ∀ b, y b ≠ 0 → aeval (fun r => (∑ i, L (r,i) * y i) / y b) (P b) = 0 := by
  obtain ⟨p,L,one,good⟩ := row_certificate hY
  let V (b : Fin (n+1)) (ij : Fin (k+1) × Fin (n+1)) : MvPolynomial (Fin (k+1)) ℂ :=
    C (L ij) - if ij.2 = b then X ij.1 else 0
  let T (b : Fin (n+1)) (u : Fin (k+1) → ℂ) (ij : Fin (k+1) × Fin (n+1)) :=
    L ij - if ij.2 = b then u ij.1 else 0
  let P (b) := aeval (V b) p
  have e (b) (u : Fin (k+1) → ℂ) : aeval u (P b) = eval (T b u) p := by
    unfold P
    rw [comp_aeval_apply, aeval_eq_eval]
    have eq : (fun ij => aeval u (V b ij)) = T b u := by
      funext ij
      by_cases h : ij.2 = b <;> simp [V,T,h,aeval_eq_eval]
    rw [eq]
  refine ⟨L,P,?_,?_⟩
  · intro b
    rw [e, show T b 0 = L by funext ij; simp [T]]
    exact one
  intro y hy hmem b hb
  rw [e]
  by_contra nz
  obtain ⟨r,hr⟩ := good _ nz y hy hmem
  apply hr
  simp only [T, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, div_mul_cancel₀ _ hb, sub_self]
end SupportDimension

-- From #402251, source 5072
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {n k : ℕ}

theorem coordinates_of_small {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ F : Subfield ℂ, Countable F ∧
      ∀ z, z ≠ 0 → projPt z ∈ Y →
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v) := by
  obtain ⟨L,P,one,eq⟩ := column_equations hY
  obtain ⟨F,ct,Q,hQ⟩ := countable_equations P
  have unit (i) : aeval (0 : Fin (k+1) → ℂ) (Q i) = 1 := by rw [hQ,one]
  refine ⟨F,ct,?_⟩
  intro z hz hy b hb
  let y := fun i => z i / z b
  let t := fun r => ∑ i, L (r,i) * y i
  have yb : y b = 1 := div_self hb
  have ny : y ≠ 0 := by
    intro h
    rw [h,Pi.zero_apply] at yb
    exact zero_ne_one yb
  have my : projPt y ∈ Y := by
    have e : y = (z b)⁻¹ • z := by funext i; simp [y,div_eq_mul_inv,mul_comm]
    rwa [e,projPt_smul _ (inv_ne_zero hb)]
  have rel (i) (hi : y i ≠ 0) : aeval (fun j => t j / y i) (Q i) = 0 := by
    rw [hQ]
    exact eq y ny my i hi
  have dep : ¬ AlgebraicIndependent F t := by
    intro ht
    have h := rel b (yb.symm ▸ one_ne_zero)
    rw [yb, show (fun j => t j / 1) = t by funext; simp] at h
    have zero := ht.eq_zero_of_aeval_eq_zero _ h
    have impossible := unit b
    rw [zero, map_zero] at impossible
    exact zero_ne_one impossible
  have alg (i) : IsAlgebraic (Algebra.adjoin F (range t)) (y i) := by
    by_cases zero : y i = 0
    · rw [zero]; exact isAlgebraic_zero
    exact algebraic_from_scale t (Q i) (unit i) _ (rel i zero)
  exact algebraic_tuple t dep y alg
end SupportDimension

-- From #402251, source 5115
namespace SupportDimension
open MvPolynomial
variable {F : Type} [Field F] {K : Type} [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

lemma eval_derivative (x : Fin n → K) (i : Fin n) (p : MvPolynomial (Fin n) F) :
    ∃ L : (Fin n → K) →L[K] K,
      HasStrictFDerivAt (fun y => aeval y p) L x ∧
      L (Pi.single i 1) = aeval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, ?_⟩
    · simp only [aeval_C]
      exact hasStrictFDerivAt_const _ _
    · simp
  | add p q hp hq =>
    obtain ⟨P, dP, eP⟩ := hp
    obtain ⟨Q, dQ, eQ⟩ := hq
    refine ⟨P + Q, ?_, ?_⟩
    · simp only [map_add]
      exact dP.add dQ
    · simp only [_root_.add_apply, eP, eQ, map_add]
  | mul_X p j hp =>
    obtain ⟨P, dP, eP⟩ := hp
    let J : (Fin n → K) →L[K] K := ContinuousLinearMap.proj j
    have dJ : HasStrictFDerivAt (fun y : Fin n → K => y j) J x := J.hasStrictFDerivAt
    refine ⟨aeval x p • J + x j • P, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact dP.mul dJ
    · rw [_root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, eP, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : j = i
      · subst j
        simp [J, mul_comm, add_comm]
      · simp [J, h, Pi.single_eq_of_ne, mul_comm]
end SupportDimension

-- From #402251, source 5152
namespace SupportDimension
open MvPolynomial
variable {F K : Type} [Field F] [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

lemma replace_bijective (i : Fin (n+1)) (x : Fin (n+1) → K)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → K) →L[K] ((Fin n → K) × K),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p)) L x ∧ Function.Bijective L := by
  obtain ⟨P, dP, eP⟩ := eval_derivative x i p
  let D : (Fin (n+1) → K) →L[K] (Fin n → K) :=
    ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (i.succAbove j))
  let T := (D.prod P).toLinearMap
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).2
    intro u hu
    have h₁ : D u = 0 := congrArg Prod.fst hu
    have h₂ : P u = 0 := congrArg Prod.snd hu
    have he : u = u i • (Pi.single i 1 : Fin (n+1) → K) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
        exact congrFun h₁ a
    have hui : u i = 0 := by
      have hzero : P (u i • (Pi.single i 1 : Fin (n+1) → K)) = 0 :=
        (congrArg P he.symm).trans h₂
      rw [map_smul, eP, smul_eq_mul] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right hi
    exact he.trans (by rw [hui, zero_smul])
  have eqdim : Module.finrank K (Fin (n+1) → K) =
      Module.finrank K ((Fin n → K) × K) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self]
  have sur : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim (f := T)).mp inj
  exact ⟨D.prod P,D.hasStrictFDerivAt.prodMk dP,inj,sur⟩
end SupportDimension

-- From #402251, source 5193
section
open MvPolynomial

namespace SupportDimension
variable {F : Type} [Field F] [CharZero F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
omit [CharZero F] in
lemma partial_lower {p : MvPolynomial (Fin n) F} {i : Fin n}
    (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _
    (MvPolynomial.support_nonempty.mpr hp) (fun u => u.sum fun _ a => a)
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  have h := MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at h
  change (pderiv i p).support.sup (fun u => u.sum fun _ a => a) < _
  rw [he]
  exact h

lemma nonzero_partial (x : Fin n → K) (p : MvPolynomial (Fin n) F)
    (hp : p ≠ 0) (hz : aeval x p = 0) :
    ∃ i, pderiv i p ≠ 0 := by
  classical
  have h : ∃ m ∈ p.support, m ≠ 0 := by
    by_contra h
    have hmono : p = C (coeff 0 p) :=
      MvPolynomial.eq_monomial_of_support_subset_singleton
        (fun m hm => Classical.byContradiction fun hn => h ⟨m, hm, hn⟩)
    rw [hmono, aeval_C] at hz
    have hz' := (map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp hz
    exact hp (hmono.trans (by rw [hz', map_zero]))
  obtain ⟨m, hm, hn⟩ := h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hi' : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let u := m - Finsupp.single i 1
  have hu : u + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hi'
  have hnat : (u i : F) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hnz : coeff u (pderiv i p) ≠ 0 := by
    rw [coeff_pderiv, hu]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hnat
  exact ⟨i, fun he => hnz (by rw [he, coeff_zero])⟩

lemma regular_relation (x : Fin n → K) (hx : ¬ AlgebraicIndependent F x) :
    ∃ p : MvPolynomial (Fin n) F, ∃ i : Fin n,
      aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ p : MvPolynomial (Fin n) F,
      p.totalDegree = d ∧ p ≠ 0 ∧ aeval x p = 0 := by
    by_contra h
    apply hx
    rw [algebraicIndependent_iff]
    intro p hp
    exact Classical.byContradiction fun hne => h ⟨_, p, rfl, hne, hp⟩
  obtain ⟨p, hd, hp, hz⟩ := Nat.find_spec hex
  obtain ⟨i, hi⟩ := nonzero_partial x p hp hz
  refine ⟨p, i, hz, fun he => ?_⟩
  have lower := partial_lower hi
  rw [hd] at lower
  exact Nat.find_min hex lower ⟨_, rfl, hi, he⟩
end SupportDimension
end

-- From #402251, source 5260
section
open Set MvPolynomial Filter
open scoped Topology NNReal

namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}

lemma local_lipschitz_cover {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    ∀ x ∈ s, ∃ (K : ℝ≥0) (g : V → U) (v : Set V), v ⊆ t ∧
      LipschitzOnWith K g v ∧ g '' v ∈ 𝓝[s] x := by
  intro x hx
  obtain ⟨L, hL⟩ := regular x hx
  let g := hL.localInverse f L x
  obtain ⟨K, v, hv, hvL⟩ := hL.to_localInverse.exists_lipschitzOnWith
  have hvf : ∀ᶠ y in 𝓝 x, f y ∈ v := hL.continuousAt.preimage_mem_nhds hv
  have hm : g '' (v ∩ t) ∈ 𝓝[s] x := by
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨{y | f y ∈ v ∧ g (f y) = y}, hvf.and hL.eventually_left_inverse, ?_⟩
    rintro y ⟨⟨hy, e⟩, hys⟩
    exact ⟨f y, ⟨hy, maps hys⟩, e⟩
  exact ⟨K,g,v ∩ t,inter_subset_right,hvL.mono inter_subset_left,hm⟩

lemma replace_regular (i : Fin (n+1)) (x : Fin (n+1) → ℂ)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p))
        (L : (Fin (n+1) → ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ)) x := by
  obtain ⟨L,hL,bij⟩ := replace_bijective i x p hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquivOfContinuous L.continuous,hL⟩
end SupportDimension
end

-- From #402251, source 5297
section
open Set MvPolynomial Filter
open scoped Topology ENNReal

namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}

lemma dim_le_of_regular {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    [SecondCountableTopology U] (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    dimH s ≤ dimH t := by
  by_contra! h
  obtain ⟨x, hx, hd⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  obtain ⟨_, _, _, sub, lip, mem⟩ := local_lipschitz_cover s t f maps regular x hx
  exact (hd _ mem).not_ge (lip.dimH_image_le.trans (dimH_mono sub))

lemma dim_regular_piece (s : Set (Fin (n+1) → ℂ)) (i : Fin (n+1))
    (p : MvPolynomial (Fin (n+1)) F) :
    dimH {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0} ≤
      dimH ((fun x : Fin (n+1) → ℂ => x ∘ i.succAbove) '' s) := by
  refine le_trans ?_ ((LipschitzWith.prodMk_right (0 : ℂ)).dimH_image_le _)
  apply dim_le_of_regular _ _ (fun y => (y ∘ i.succAbove, aeval y p))
  · rintro y ⟨hy, he, _⟩
    exact ⟨y ∘ i.succAbove, ⟨y, hy, rfl⟩, by simp [he]⟩
  · rintro y ⟨_, _, hn⟩
    exact replace_regular i y p hn

lemma affine_bound (F : Type) [Field F] [CharZero F] [Algebra F ℂ]
    [Countable F] (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (s : Set (Fin n → ℂ))
    (h : ∀ x ∈ s, ∀ e : Fin (k+1) → Fin n, ¬ AlgebraicIndependent F (x ∘ e)) :
    dimH s ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  induction n with
  | zero =>
    rw [dimH_subsingleton (show s.Subsingleton from fun _ _ _ _ => Subsingleton.elim _ _)]
    exact bot_le
  | succ n ih =>
    by_cases hnk : n + 1 ≤ k
    · apply le_trans (dimH_mono (subset_univ s))
      rw [Real.dimH_univ_eq_finrank, finrank_real_of_complex, Module.finrank_pi,
        Fintype.card_fin]
      exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ hnk)
    have hk : k + 1 ≤ n + 1 := lt_of_not_ge hnk
    let := polys (n+1)
    let U (p : MvPolynomial (Fin (n+1)) F) (i : Fin (n+1)) :=
      {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0}
    have cover : s ⊆ ⋃ p, ⋃ i, U p i := by
      intro x hx
      have dep : ¬ AlgebraicIndependent F x :=
        fun hxi => h x hx (Fin.castLE hk) (hxi.comp _ (Fin.castLE_injective hk))
      obtain ⟨p, i, hp⟩ := regular_relation x dep
      exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨i, hx, hp⟩⟩
    refine (dimH_mono cover).trans ?_
    rw [dimH_iUnion]
    apply iSup_le
    intro p
    rw [dimH_iUnion]
    apply iSup_le
    intro i
    refine (dim_regular_piece s i p).trans (ih _ ?_)
    rintro _ ⟨x, hx, rfl⟩ e
    exact h x hx (i.succAbove ∘ e)
end SupportDimension
end

-- From #402251, source 5365
section
open Set MvPolynomial
open scoped Topology ENNReal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2

namespace SupportDimension

lemma proj_smooth {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 projPt z := by
  have ev (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => w i) :=
    (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℝ] ℂ).contDiff
  have cv (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => star (w i)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (ev i)
  have den : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => ∑ j, w j * star (w j)) :=
    ContDiff.sum fun j _ => (ev j).mul (cv j)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((ev ij.1).mul (cv ij.2)).contDiffAt.mul
    (den.contDiffAt.inv (normSum_ne_zero' hz))

lemma projective_bound (F : Subfield ℂ) [Countable F]
    (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (S : Set (HSpace n))
    (h : ∀ x ∈ S, ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = x ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)) :
    dimH S ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  let s := {y : Fin (n+1) → ℂ | y ≠ 0 ∧
    ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)}
  have hsub : S ⊆ projPt '' s := by
    intro x hx
    obtain ⟨y, hy, he, hdep⟩ := h x hx
    exact ⟨y, ⟨hy, hdep⟩, he⟩
  refine (dimH_mono hsub).trans (le_trans ?_ (affine_bound F polys k (n+1)
    s (fun _ hy => hy.2)))
  apply dimH_image_le_of_locally_lipschitzOn
  intro y hy
  obtain ⟨K, V, hV, lip⟩ := (proj_smooth hy.1).exists_lipschitzOnWith
  exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, lip⟩

lemma normalized_lift {n k : ℕ} {F : Subfield ℂ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0)
    (h : ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v)) :
    ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = projPt z ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e) := by
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! hzero
    exact hz (funext hzero)
  let y := fun i => z i / z b
  have hy : y = (z b)⁻¹ • z := by
    funext i
    simp [y, div_eq_mul_inv, mul_comm]
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [hy]
    exact smul_ne_zero (inv_ne_zero hb) hz
  · rw [hy, projPt_smul z (inv_ne_zero hb)]
  · intro e he
    apply h b hb (fun j => X (e j))
    simpa only [Function.comp_def, aeval_X, y] using he
end SupportDimension
end

-- From #402251, source 5428
namespace SupportDimension
open Set Filter MvPolynomial
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma differentiable_eval {I : Type} [Fintype I] {U : Set E} {g : E → I → ℂ}
    (hg : DifferentiableOn ℂ g U) (p : MvPolynomial I ℂ) :
    DifferentiableOn ℂ (fun u => eval (g u) p) U := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact differentiableOn_const c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (differentiableOn_pi.mp hg i)
end SupportDimension

-- From #402251, source 5513
namespace SupportDimension
open Set
variable {E H : Type} [TopologicalSpace E] [TopologicalSpace H]

lemma relative_open_image {S V : Set H} {U B : Set E}
    {f : E → H} {h : H → E} (op : IsOpen V) (ran : f '' U = S ∩ V)
    (cont : ContinuousOn h (S ∩ V)) (ret : ∀ u ∈ U, h (f u) = u)
    (ob : IsOpen B) (sub : B ⊆ U) :
    ∃ W, IsOpen W ∧ f '' B = S ∩ W := by
  obtain ⟨T,ot,eq⟩ := continuousOn_iff'.mp cont B ob
  refine ⟨V ∩ T,op.inter ot,?_⟩
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    have mem : f u ∈ S ∩ V := ran ▸ Set.mem_image_of_mem f (sub hu)
    have pre : f u ∈ h ⁻¹' B := by rw [Set.mem_preimage,ret u (sub hu)]; exact hu
    have hT : f u ∈ T ∩ (S ∩ V) := eq ▸ (show f u ∈ h ⁻¹' B ∩ (S ∩ V) from ⟨pre,mem⟩)
    exact ⟨mem.1,mem.2,hT.1⟩
  · rintro ⟨sx,vx,tx⟩
    have mem : x ∈ S ∩ V := ⟨sx,vx⟩
    have pre : x ∈ h ⁻¹' B ∩ (S ∩ V) := by rw [eq]; exact ⟨tx,mem⟩
    obtain ⟨u,hu,rfl⟩ := (show x ∈ f '' U from ran.symm ▸ mem)
    refine ⟨u,?_,rfl⟩
    rw [← ret u hu]
    exact pre.1
end SupportDimension

-- From #402251, source 5541
namespace SupportDimension
open MvPolynomial
variable {K J : Type} [Field K]

def radial : MvPolynomial J K →+* Polynomial (MvPolynomial J K) :=
  eval₂Hom (Polynomial.C.comp C) (fun j => Polynomial.C (X j) * Polynomial.X)

lemma radial_zero (p : MvPolynomial J K) :
    (radial p).coeff 0 = C (eval (0 : J → K) p) := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction p using MvPolynomial.induction_on with
  | C c => simp [radial]
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul,eval_X]
    simp [radial]

lemma radial_eval (p : MvPolynomial J K) (t : J → K) (x : K) :
    Polynomial.eval₂ (eval t) x (radial p) = eval (fun j => t j * x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [radial]
  | add p q hp hq => rw [map_add,Polynomial.eval₂_add,hp,hq,map_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval₂_mul,hp,map_mul,eval_X]
    simp [radial,Polynomial.eval₂_mul]

def reciprocal (p : MvPolynomial J K) : Polynomial (MvPolynomial J K) :=
  Polynomial.X * (radial p).reverse

theorem reciprocal_monic (p : MvPolynomial J K) (h : eval (0 : J → K) p = 1) :
    (reciprocal p).Monic := by
  have hc : (radial p).coeff 0 = 1 := by rw [radial_zero,h,map_one]
  apply Polynomial.monic_X.mul
  rw [Polynomial.Monic,Polynomial.reverse_leadingCoeff,
    Polynomial.trailingCoeff_eq_coeff_zero (by rw [hc]; exact one_ne_zero),hc]

theorem reciprocal_root (p : MvPolynomial J K) (t : J → K) (y : K)
    (root : y ≠ 0 → eval (fun j => t j / y) p = 0) :
    Polynomial.eval₂ (eval t) y (reciprocal p) = 0 := by
  rw [reciprocal,Polynomial.eval₂_mul,Polynomial.eval₂_X]
  by_cases hy : y = 0
  · rw [hy,zero_mul]
  have : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy)
  have he := (Polynomial.eval₂_reverse_eq_zero_iff (eval t) y⁻¹ (radial p)).mpr
    (by rw [radial_eval]; simpa only [div_eq_mul_inv] using root hy)
  rw [invOf_eq_inv,inv_inv] at he
  rw [he,mul_zero]
end SupportDimension

-- From #402251, source 5599
namespace SupportDimension
open MvPolynomial
variable {K I J : Type} [Field K]

def rowValues (g : J → MvPolynomial I K) (x : I → K) (j : J) := eval x (g j)

lemma eval_row_poly (g : J → MvPolynomial I K) (x : I → K)
    (p : MvPolynomial I K) (q : Polynomial (MvPolynomial J K)) :
    eval x (Polynomial.eval₂ (bind₁ g).toRingHom p q) =
      Polynomial.eval₂ (eval (rowValues g x)) (eval x p) q := by
  rw [Polynomial.hom_eval₂]
  have eq : (eval x).comp (bind₁ g).toRingHom = eval (rowValues g x) := by
    apply RingHom.ext
    intro u
    exact eval₂Hom_bind₁ (RingHom.id K) x g u
  rw [eq]

end SupportDimension

-- From #402251, source 5696
namespace SupportDimension.Facts
open MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      OMA.R_wp_hodge_conjecture_R2.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]
variable {I J F : Type} [Field F] [Algebra F ℂ]

lemma homogeneous_chart (p : MvPolynomial I F) (b : J) (e : I → J) :
    ∃ N : ℕ, ∃ q : MvPolynomial J F, q.IsHomogeneous N ∧
      ∀ z : J → ℂ, z b ≠ 0 → aeval z q = z b ^ N * aeval ((fun i => z i / z b) ∘ e) p := by
  have hx (n : ℕ) : (X b ^ n : MvPolynomial J F).IsHomogeneous n := by
    simpa only [one_mul] using (isHomogeneous_X F b).pow n
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,isHomogeneous_C _ _,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,P,hm,ep⟩ := hp
    obtain ⟨n,Q,hn,eq⟩ := hq
    refine ⟨m+n,_,(hm.mul (hx n)).add ((hx m).mul hn),?_⟩
    intro z hz
    simp only [map_add,map_mul,map_pow,aeval_X,ep z hz,eq z hz,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m,P,hm,ep⟩ := hp
    refine ⟨m+1,_,hm.mul (isHomogeneous_X F (e i)),?_⟩
    intro z hz
    simp only [map_mul,aeval_X,ep z hz,pow_succ,Function.comp_apply]
    field_simp
end SupportDimension.Facts

-- From #402251, source 5762
namespace SupportDimension
open MvPolynomial
variable {K I L M : Type} [Field K]

def fibreMatrix [DecidableEq M] {R : Type} [CommRing R] (e : L → I → M) (y : I → R)
    (a : (L × I × I) × M) : R :=
  (if a.2 = e a.1.1 a.1.2.1 then y a.1.2.2 else 0) -
  (if a.2 = e a.1.1 a.1.2.2 then y a.1.2.1 else 0)

def fibre (G : Set (M → K)) (e : L → I → M) (y : I → K) : Prop :=
  ∃ z ∈ G, ∀ l i j, y j * z (e l i) - y i * z (e l j) = 0

lemma fibre_smul {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (h : fibre G e y) (c : K) : fibre G e (c • y) := by
  obtain ⟨z,hz,eq⟩ := h
  refine ⟨z,hz,?_⟩
  intro l i j
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_assoc,mul_assoc,← mul_sub,eq,mul_zero]

lemma fibre_of_product {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (z : M → K) (hz : z ∈ G) (x : L → K) (eq : ∀ l i, z (e l i) = x l * y i) :
    fibre G e y := by
  refine ⟨z,hz,?_⟩
  intro l i j
  rw [eq,eq]
  ring

lemma factor_fibre {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (cover : ∀ z ∈ G, ∃ l i, z (e l i) ≠ 0)
    (hy : y ≠ 0) (h : fibre G e y) :
    ∃ z ∈ G, ∃ x : L → K, x ≠ 0 ∧ ∀ l i, z (e l i) = x l * y i := by
  obtain ⟨z,hz,eq⟩ := h
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hy
  have nz : y b ≠ 0 := hb
  let x := fun l => z (e l b) / y b
  have rep (l i) : z (e l i) = x l * y i := by
    unfold x
    rw [div_mul_eq_mul_div,eq_div_iff nz, mul_comm _ (y b),mul_comm _ (y i)]
    exact sub_eq_zero.mp (eq l i b)
  refine ⟨z,hz,x,?_,rep⟩
  intro hx
  obtain ⟨l,i,hi⟩ := cover z hz
  exact hi (by rw [rep,hx,Pi.zero_apply,zero_mul])

lemma fibre_dot [Fintype M] [DecidableEq M] (e : L → I → M) (y : I → K) (z : M → K) (l : L) (i j : I) :
    (∑ a : M, fibreMatrix e y ((l,i,j),a) * z a) =
      y j * z (e l i) - y i * z (e l j) := by
  simp only [fibreMatrix,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma fibre_pull_eval [DecidableEq M] (e : L → I → M) (p : MvPolynomial ((L × I × I) × M) K)
    (y : I → K) :
    eval y (aeval (fibreMatrix e (X : I → MvPolynomial I K)) p) =
      eval (fibreMatrix e y) p := by
  rw [← aeval_eq_eval,comp_aeval_apply]
  have eq : (fun a => aeval y (fibreMatrix e (X : I → MvPolynomial I K) a)) =
      fibreMatrix e y := by
    funext a
    simp only [fibreMatrix,map_sub]
    split_ifs <;> simp
  rw [eq,aeval_eq_eval]

def RowOpens [Fintype M] (J : Type) (G : Set (M → K)) : Prop :=
  ∀ R : J × M → K, (∀ z ∈ G, ∃ j, (∑ i, R (j,i) * z i) ≠ 0) →
    ∃ p : MvPolynomial (J × M) K, eval R p = 1 ∧
      ∀ T : J × M → K, eval T p ≠ 0 → ∀ z ∈ G, ∃ j, (∑ i, T (j,i) * z i) ≠ 0

theorem separate_fibre [Fintype M] [DecidableEq M] (G : Set (M → K)) (e : L → I → M)
    (cert : RowOpens (L × I × I) G) (y : I → K) (hy : ¬ fibre G e y) :
    ∃ p : MvPolynomial I K, eval y p = 1 ∧ ∀ w, fibre G e w → eval w p = 0 := by
  have good : ∀ z ∈ G, ∃ j, (∑ i, fibreMatrix e y (j,i) * z i) ≠ 0 := by
    intro z hz
    by_contra h
    apply hy
    refine ⟨z,hz,?_⟩
    intro l i j
    rw [← fibre_dot e y z]
    exact not_ne_iff.mp (fun h' => h ⟨(l,i,j),h'⟩)
  obtain ⟨p,hp,ok⟩ := cert _ good
  refine ⟨aeval (fibreMatrix e (X : I → MvPolynomial I K)) p,?_,?_⟩
  · rw [fibre_pull_eval,hp]
  rintro w ⟨z,hz,h⟩
  rw [fibre_pull_eval]
  by_contra ne
  obtain ⟨⟨l,i,j⟩,hn⟩ := ok _ ne z hz
  exact hn ((fibre_dot e w z l i j).trans (h l i j))
end SupportDimension

-- From #402251, source 5852
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open SupportDimension.Facts
variable {L : Type} {m n k : ℕ}

def coneOf (G : Set (HSpace m)) : Set (Fin (m+1) → ℂ) :=
  {z | z ≠ 0 ∧ projPt z ∈ G}

def projectRows (G : Set (HSpace m)) (e : L → Fin (n+1) → Fin (m+1)) :
    Set (HSpace n) :=
  {x | ∃ y, y ≠ 0 ∧ projPt y = x ∧ fibre (coneOf G) e y}

lemma cone_row_opens {G : Set (HSpace m)} (alg : ProjAlg m G) (J : Type) :
    RowOpens J (coneOf G) := by
  obtain ⟨A,hom,eq⟩ := alg
  intro R hr
  obtain ⟨p,hp,hgood⟩ := cone_certificate A hom R
    (fun z hz hs => hr z ⟨hz,(eq _).mpr ⟨z,hz,rfl,hs⟩⟩)
  refine ⟨p,hp,?_⟩
  intro T hT z hz
  obtain ⟨w,hw,hwe,hA⟩ := (eq _).mp hz.2
  obtain ⟨i,hi⟩ := hgood T hT w hw hA
  exact ⟨i,fun h => hi (dot_eq_zero_of_projPt_eq hw hwe.symm (fun j => T (i,j)) h)⟩

lemma homogeneous_fibre_cut {G : Set (HSpace m)} (alg : ProjAlg m G)
    (e : L → Fin (n+1) → Fin (m+1)) (y : Fin (n+1) → ℂ)
    (hy : y ≠ 0) (miss : ¬ fibre (coneOf G) e y) :
    ∃ p : MvPolynomial (Fin (n+1)) ℂ, (∃ d, p.IsHomogeneous d) ∧
      eval y p ≠ 0 ∧ ∀ w, fibre (coneOf G) e w → eval w p = 0 := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hy
  have nz : y b ≠ 0 := hb
  have hn : ¬ fibre (coneOf G) e ((y b)⁻¹ • y) := by
    intro h
    exact miss (by simpa only [smul_inv_smul₀ nz] using fibre_smul h (y b))
  obtain ⟨p,one,van⟩ := separate_fibre (coneOf G) e (cone_row_opens alg _) _ hn
  obtain ⟨d,q,hq,eq⟩ := homogeneous_chart p b id
  have formula (w : Fin (n+1) → ℂ) (h : w b ≠ 0) :
      eval w q = w b ^ d * eval ((w b)⁻¹ • w) p := by
    have ee : ((fun i => w i / w b) ∘ id) = (w b)⁻¹ • w := by
      funext i
      simp [div_eq_mul_inv,mul_comm]
    simpa only [aeval_eq_eval,ee] using eq w h
  refine ⟨X b * q, ⟨1+d,(isHomogeneous_X ℂ b).mul hq⟩,?_,?_⟩
  · rw [map_mul,eval_X,formula y nz,one,mul_one]
    exact mul_ne_zero nz (pow_ne_zero _ nz)
  intro w hw
  rw [map_mul,eval_X]
  by_cases h : w b = 0
  · rw [h,zero_mul]
  rw [formula w h,van _ (fibre_smul hw _),mul_zero,mul_zero]

theorem algebraic_projectRows {G : Set (HSpace m)} (alg : ProjAlg m G)
    (e : L → Fin (n+1) → Fin (m+1)) : ProjAlg n (projectRows G e) := by
  let A := {p : MvPolynomial (Fin (n+1)) ℂ | (∃ d, p.IsHomogeneous d) ∧
    ∀ w, fibre (coneOf G) e w → eval w p = 0}
  refine ⟨A,fun _ h => h.1,?_⟩
  intro x
  constructor
  · rintro ⟨y,hy,ept,hi⟩
    exact ⟨y,hy,ept,fun p hp => hp.2 y hi⟩
  rintro ⟨y,hy,ept,van⟩
  refine ⟨y,hy,ept,?_⟩
  by_contra miss
  obtain ⟨p,hp,ne,eq⟩ := homogeneous_fibre_cut alg e y hy miss
  exact ne (van p ⟨hp,eq⟩)

lemma intersection_alg {Y Z : Set (HSpace n)} (hY : ProjAlg n Y) (hZ : ProjAlg n Z) :
    ProjAlg n (Y ∩ Z) := by
  obtain ⟨A,hA,eA⟩ := hY
  obtain ⟨B,hB,eB⟩ := hZ
  refine ⟨A ∪ B,fun p h => h.elim (hA p) (hB p),?_⟩
  intro x
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨z,hz,ez,hzA⟩ := (eA x).mp a
    obtain ⟨w,hw,ew,hwB⟩ := (eB x).mp b
    obtain ⟨c,_,eq⟩ := exists_smul_of_projPt_eq hz hw (ez.trans ew.symm)
    refine ⟨z,hz,ez,?_⟩
    intro p hp
    rcases hp with hp|hp
    · exact hzA p hp
    obtain ⟨d,hd⟩ := hB p hp
    rw [eq,eval_smul hd,hwB p hp,mul_zero]
  rintro ⟨z,hz,ez,van⟩
  exact ⟨(eA x).mpr ⟨z,hz,ez,fun p hp => van p (.inl hp)⟩,
    (eB x).mpr ⟨z,hz,ez,fun p hp => van p (.inr hp)⟩⟩
end SupportDimension

-- From #402251, source 5941
namespace SupportDimension
variable {K I : Type} [Field K] [Fintype I]

def rows {J : Type} (L : J → I → K) (x : I → K) (j : J) := ∑ i, L j i * x i

theorem avoid_direction {r : ℕ} (S : Set (I → K))
    (stable : ∀ x ∈ S, ∀ t : K, t ≠ 0 → t • x ∈ S)
    (L : Fin (r+1) → I → K) (avoid : ∀ x ∈ S, ∃ j, rows L x j ≠ 0)
    (a : Fin (r+1) → K) (ha : a 0 ≠ 0) (miss : ∀ x ∈ S, rows L x ≠ a) :
    ∃ M : Fin r → I → K, ∀ x ∈ S, ∃ j, rows M x j ≠ 0 := by
  let M : Fin r → I → K := fun j i => L j.succ i - (a j.succ / a 0) * L 0 i
  refine ⟨M,?_⟩
  intro x hx
  by_contra bad
  let c := rows L x 0 / a 0
  have eq (j : Fin (r+1)) : rows L x j = c * a j := by
    cases j using Fin.cases with
    | zero => exact (div_mul_cancel₀ _ ha).symm
    | succ i =>
      have h : rows M x i = 0 := not_ne_iff.mp (fun ne => bad ⟨i,ne⟩)
      have em : rows L x i.succ - (a i.succ / a 0) * rows L x 0 = 0 := by
        simpa only [rows,M,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] using h
      rw [sub_eq_zero.mp em]
      unfold c
      ring
  have hc : c ≠ 0 := by
    intro zero
    obtain ⟨j,hj⟩ := avoid x hx
    exact hj (by rw [eq,zero,zero_mul])
  apply miss (c⁻¹ • x) (stable x hx _ (inv_ne_zero hc))
  funext j
  have e : rows L (c⁻¹ • x) j = c⁻¹ * rows L x j := by
    unfold rows
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  rw [e,eq,inv_mul_cancel_left₀ hc]
end SupportDimension

-- From #402251, source 5980
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open SupportDimension.Facts
variable {m r : ℕ} {S D : Set (HSpace m)}

def linearRow {I : Type} [Fintype I] (r : I → ℂ) : MvPolynomial I ℂ :=
  ∑ i, C (r i) * X i

lemma eval_linearRow {I : Type} [Fintype I] (r z : I → ℂ) :
    eval z (linearRow r) = ∑ i, r i * z i := by
  simp only [linearRow,map_sum,map_mul,eval_X,eval_C]

def cutSet (S : Set (HSpace m)) (p : MvPolynomial (Fin (m+1)) ℂ) : Set (HSpace m) :=
  {x ∈ S | ∃ z, z ≠ 0 ∧ projPt z = x ∧ eval z p = 0}

lemma cutSet_zero {p : MvPolynomial (Fin (m+1)) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) :
    ∀ z ∈ coneOf (cutSet S p), eval z p = 0 := by
  rintro z ⟨hz,_,w,hw,hpt,zero⟩
  obtain ⟨c,_,rep⟩ := exists_smul_of_projPt_eq hz hw hpt.symm
  rw [rep,eval_smul hp,zero,mul_zero]
end SupportDimension

-- From #402251, source 6027
namespace SupportDimension
open Set Filter MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open SupportDimension.Facts
open scoped Topology
variable {m d k : ℕ} {S D : Set (HSpace m)}

lemma lift_continuous {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (m+1) → ℂ)} (h : HolLiftInto S U g) :
    ContinuousOn (fun u => projPt (g u)) U := by
  have c := h.2.1.continuousOn
  rw [continuousOn_pi]
  intro ij
  have ci (i : Fin (m+1)) : ContinuousOn (fun u => g u i) U :=
    (continuous_apply i).comp_continuousOn c
  refine ((ci ij.1).mul (ci ij.2).star).div ?_ (fun u hu => normSum_ne_zero' (h.2.2 u hu).1)
  exact continuousOn_finsetSum _ (fun i _ => (ci i).mul (ci i).star)

end SupportDimension

-- From #402251, source 6121
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped ENNReal
variable {m d k : ℕ} {C : Set (HSpace m)}

lemma poly_count (I F : Type) [Countable I] [Field F] [Countable F] :
    Countable (MvPolynomial I F) :=
  Function.Surjective.countable
    (show Function.Surjective (AddMonoidAlgebra.ofCoeff : ((I →₀ ℕ) →₀ F) → MvPolynomial I F)
     from fun p => ⟨p.coeff,rfl⟩)

theorem dim_of_small (small : SmallSupport m k C) : dimH C ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  obtain ⟨F,ct,dep⟩ := coordinates_of_small small
  have : Countable F := ct
  refine projective_bound F (fun r => poly_count (Fin r) F) k m C ?_
  intro x hx
  obtain ⟨_,_,test⟩ := small.1
  obtain ⟨z,hz,rfl,_⟩ := (test x).mp hx
  exact normalized_lift hz (dep z hz hx)

end SupportDimension

-- From #402251, source 6161
namespace SupportDimension
open MvPolynomial
variable {I J K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem specialize_monic (S : Set (I → K)) (g : J → MvPolynomial I K)
    (π : MvPolynomial I K →ₐ[K] A)
    (van : ∀ p, (∀ z ∈ S, eval z p = 0) → π p = 0)
    (p : MvPolynomial I K) (q : Polynomial (MvPolynomial J K)) (hq : q.Monic)
    (root : ∀ z ∈ S, Polynomial.eval₂ (eval (rowValues g z)) (eval z p) q = 0) :
    let B := Algebra.adjoin K (Set.range (fun j => π (g j)))
    ∃ b : Polynomial B, b.Monic ∧ Polynomial.eval₂ (algebraMap B A) (π p) b = 0 := by
  let B := Algebra.adjoin K (Set.range (fun j => π (g j)))
  let t : J → B := fun j => ⟨π (g j),Algebra.subset_adjoin ⟨j,rfl⟩⟩
  let ρ := aeval (R := K) t
  have eq : B.val.comp ρ = π.comp (bind₁ g) := by
    ext j
    simp [ρ,t]
  have e : (algebraMap B A).comp ρ.toRingHom = π.toRingHom.comp (bind₁ g).toRingHom :=
    congrArg AlgHom.toRingHom eq
  refine ⟨q.map ρ.toRingHom, hq.map _, ?_⟩
  change Polynomial.eval₂ (algebraMap B A) (π p) (q.map ρ.toRingHom) = 0
  rw [Polynomial.eval₂_map,e]
  have h := van (Polynomial.eval₂ (bind₁ g).toRingHom p q)
    (fun z hz => (eval_row_poly g z p q).trans (root z hz))
  change π.toRingHom (Polynomial.eval₂ (bind₁ g).toRingHom p q) = 0 at h
  rw [Polynomial.hom_eval₂] at h
  exact h
end SupportDimension

-- From #402251, source 6191
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped Topology ENNReal

lemma diff_dim_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} (h : DifferentiableOn ℝ f s) :
    dimH (f '' s) ≤ dimH s := by
  apply pointwise_dim
  intro x hx
  obtain ⟨C,b⟩ := (h x hx).isBigO_sub.bound
  refine ⟨C,?_⟩
  filter_upwards [b] with y hy
  simpa only [dist_eq_norm] using hy
variable {n r k : ℕ} {Y : Set (HSpace n)}

def onColumn (L : Fin (r+1) → Fin (n+1) → ℂ) (i : Fin (n+1))
    (x : HSpace n) (j : Fin (r+1)) : ℂ := rows L (fun l => x (l,i)) j

lemma column_formula (L : Fin (r+1) → Fin (n+1) → ℂ) (i : Fin (n+1))
    (z : Fin (n+1) → ℂ) (j : Fin (r+1)) :
    onColumn L i (projPt z) j =
      rows L z j * (star (z i) / (∑ l, z l * star (z l))) := by
  simp only [onColumn,projPt,rows,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun l _ => by ring)

lemma miss_ratio (hY : dimH Y < ((2*r : ℕ) : ℝ≥0∞))
    (L : Fin (r+1) → Fin (n+1) → ℂ) :
    ∃ a : Fin (r+1) → ℂ, a 0 ≠ 0 ∧ ∀ z ∈ coneOf Y, rows L z ≠ a := by
  let U (i : Fin (n+1)) := {x ∈ Y | onColumn L i x 0 ≠ 0}
  let f (i : Fin (n+1)) (x : HSpace n) (j : Fin r) :=
    onColumn L i x j.succ / onColumn L i x 0
  have ub (i : Fin (n+1)) : dimH (f i '' U i) ≤ dimH Y := by
    refine le_trans (diff_dim_le ?_) (dimH_mono (show U i ⊆ Y from fun _ h => h.1))
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro j
    have diff (b : Fin (r+1)) :
        DifferentiableAt ℝ (fun u => onColumn L i u b) x := by
      unfold onColumn rows
      apply DifferentiableAt.fun_sum
      intro l _
      fun_prop
    change DifferentiableAt ℝ (fun u => onColumn L i u j.succ / onColumn L i u 0) x
    simp only [div_eq_mul_inv]
    exact (diff j.succ).fun_mul ((diff 0).inv hx.2)
  obtain ⟨b,hb⟩ : ∃ b, b ∉ ⋃ i, f i '' U i := by
    by_contra! bad
    have le := dimH_mono (show (univ : Set (Fin r → ℂ)) ⊆ ⋃ i, f i '' U i from
      fun x _ => bad x)
    rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,Module.finrank_pi,
      Fintype.card_fin,dimH_iUnion] at le
    exact hY.not_ge (le.trans (iSup_le ub))
  refine ⟨Fin.cons 1 b,by simp,?_⟩
  intro z hz eq
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz.1
  have den : onColumn L i (projPt z) 0 ≠ 0 := by
    rw [column_formula,eq,Fin.cons_zero,one_mul]
    exact div_ne_zero (star_ne_zero.mpr hi) (normSum_ne_zero' hz.1)
  apply hb
  refine mem_iUnion.mpr ⟨i,projPt z,⟨hz.2,den⟩,?_⟩
  funext j
  apply (div_eq_iff den).mpr
  rw [column_formula,column_formula,eq,Fin.cons_zero,Fin.cons_succ,one_mul]

theorem avoid_of_dim (hY : dimH Y < ((2*r : ℕ) : ℝ≥0∞)) :
    ∃ L : Fin r → Fin (n+1) → ℂ, ∀ z ∈ coneOf Y, ∃ j, rows L z j ≠ 0 := by
  have stable (z) (hz : z ∈ coneOf Y) (a : ℂ) (ha : a ≠ 0) : a • z ∈ coneOf Y :=
    ⟨smul_ne_zero ha hz.1,by rw [projPt_smul z ha]; exact hz.2⟩
  let Good (m : ℕ) := ∃ L : Fin m → Fin (n+1) → ℂ, ∀ z ∈ coneOf Y, ∃ j, rows L z j ≠ 0
  have start : Good (r+(n+1)) := by
    let A : Fin (r+(n+1)) → Fin (n+1) → ℂ := fun j i => if i.val = j.val then 1 else 0
    refine ⟨A,?_⟩
    intro z hz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz.1
    let b : Fin (r+(n+1)) := Fin.castLE (Nat.le_add_left _ _) j
    have e : rows A z b = z j := by
      unfold rows
      rw [Finset.sum_eq_single j]
      · simp [A,b]
      · intro i _ ne
        have h : i.val ≠ j.val := fun hi => ne (Fin.ext hi)
        simp [A,b,h]
      · simp
    exact ⟨b,by rw [e]; exact hj⟩
  have shrink (s : ℕ) : Good (r+s) → Good r := by
    induction s with
    | zero => exact fun h => h
    | succ s ih =>
      rintro ⟨L,avoid⟩
      have lt : dimH Y < ((2*(r+s) : ℕ) : ℝ≥0∞) :=
        hY.trans_le (Nat.cast_le.mpr (by omega))
      obtain ⟨a,ha,miss⟩ := miss_ratio lt L
      exact ih (avoid_direction _ stable L avoid a ha miss)
  exact shrink _ start

theorem small_of_dim_lt (alg : ProjAlg n Y) (hY : dimH Y < ((2*(k+1) : ℕ) : ℝ≥0∞)) :
    SmallSupport n k Y := by
  obtain ⟨L,avoid⟩ := avoid_of_dim hY
  exact ⟨alg,L,fun z hz hy => avoid z ⟨hz,hy⟩⟩

theorem small_iff_dim (alg : ProjAlg n Y) :
    SmallSupport n k Y ↔ dimH Y ≤ ((2*k : ℕ) : ℝ≥0∞) :=
  ⟨dim_of_small,fun h => small_of_dim_lt alg (h.trans_lt (Nat.cast_lt.mpr (by omega)))⟩
end SupportDimension

-- From #402251, source 6299
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped Topology ENNReal
variable {m n k d l : ℕ} {Y : Set (HSpace n)} {C D : Set (HSpace m)}

theorem lift_c1 {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (m+1) → ℂ)}
    (lift : HolLiftInto C U g) {u} (hu : u ∈ U) :
    ContDiffAt ℝ 1 (fun v => projPt (g v)) u :=
  (proj_smooth (lift.2.2 u hu).1).comp u
    ((complex_c1 lift.1 lift.2.1 hu).restrict_scalars ℝ)

variable {b : ℝ≥0∞}
end SupportDimension

-- From #402251, source 6319
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)}

structure LiftChart (C : Set (HSpace n)) (d : ℕ) where
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  g : HChartSpace d → (Fin (n+1) → ℂ)
  h : HSpace n → HChartSpace d
  lift : HolLiftInto C U g
  op : IsOpen V
  image : (fun u => projPt (g u)) '' U = C ∩ V
  cont : ContinuousOn h (C ∩ V)
  ret : ∀ u ∈ U, h (projPt (g u)) = u
  inj : ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

def HasCharts (C : Set (HSpace n)) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∃ A : LiftChart C d, x ∈ A.V

theorem smooth_charts (sm : SmoothProj n d C) : HasCharts C d := by
  intro x hx
  obtain ⟨U,V,g,h,lift,op,vx,img,cont,ret,inj⟩ := sm.2.2 x hx
  exact ⟨⟨U,V,g,h,lift,op,img,cont,ret,inj⟩,vx⟩

theorem LiftChart.coordinate (A : LiftChart C d) {x} (hx : x ∈ C ∩ A.V) :
    A.h x ∈ A.U ∧ projPt (A.g (A.h x)) = x := by
  obtain ⟨u,hu,rfl⟩ := (show x ∈ (fun u => projPt (A.g u)) '' A.U by rw [A.image]; exact hx)
  rw [A.ret _ hu]
  exact ⟨hu,rfl⟩

theorem LiftChart.relative_open (A : LiftChart C d) {B : Set (HChartSpace d)}
    (op : IsOpen B) (sub : B ⊆ A.U) :
    ∃ W, IsOpen W ∧ (fun u => projPt (A.g u)) '' B = C ∩ W :=
  relative_open_image A.op A.image A.cont A.ret op sub

theorem HasCharts.dim_upper (atlas : HasCharts C d) :
    dimH C ≤ ((2*d : ℕ) : ENNReal) := by
  by_contra! lt
  obtain ⟨x,hx,large⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH lt
  obtain ⟨A,mem⟩ := atlas _ hx
  have high := large (C ∩ A.V)
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (A.op.mem_nhds mem)))
  rw [← A.image] at high
  have bound : DifferentiableOn ℝ (fun u => projPt (A.g u)) A.U :=
    fun _ hu => ((lift_c1 A.lift hu).differentiableAt one_ne_zero).differentiableWithinAt
  apply high.not_ge
  refine (diff_dim_le bound).trans ((dimH_mono (subset_univ A.U)).trans ?_)
  rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,Module.finrank_pi,Fintype.card_fin]

theorem HasCharts.small (atlas : HasCharts C d) (alg : ProjAlg n C) :
    SmallSupport n d C :=
  (small_iff_dim alg).mpr atlas.dim_upper

end SupportDimension

-- From #402251, source 6384
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped Topology ContDiff

theorem proj_infty {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ projPt z := by
  have ev (i : Fin (n+1)) : ContDiff ℝ ∞ (fun w : Fin (n+1) → ℂ => w i) :=
    (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℝ] ℂ).contDiff
  have cv (i : Fin (n+1)) : ContDiff ℝ ∞ (fun w : Fin (n+1) → ℂ => star (w i)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (ev i)
  have den : ContDiff ℝ ∞ (fun w : Fin (n+1) → ℂ => ∑ j, w j * star (w j)) :=
    ContDiff.sum fun j _ => (ev j).mul (cv j)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((ev ij.1).mul (cv ij.2)).contDiffAt.mul
    (den.contDiffAt.inv (normSum_ne_zero' hz))
variable {n d : ℕ} {X : Set (HSpace n)}

theorem LiftChart.smooth (A : LiftChart X d) {u} (hu : u ∈ A.U) :
    ContDiffAt ℝ ∞ (fun y => projPt (A.g y)) u :=
  (proj_infty (A.lift.2.2 u hu).1).comp u
    ((SmallHodge.finite_hol_smooth A.lift.1 A.lift.2.1).contDiffAt (A.lift.1.mem_nhds hu))

end SupportDimension

-- From #402251, source 7136
namespace SmallHodge
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {n : ℕ}

abbrev HomVec (n : ℕ) := Fin (n+1) → ℂ

end SmallHodge

-- From #402251, source 13221
namespace SmallNerve
open OMA.S_wp_hodge_conjecture
open scoped BigOperators RealInnerProductSpace
section

private lemma sum_mul_star_eq_sum_norm_sq {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

private lemma sum_norm_sq_pos_of_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
  have hex : ∃ j, z j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hpos : 0 < ‖z j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j₀))

private lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [sum_mul_star_eq_sum_norm_sq]
  exact_mod_cast (sum_norm_sq_pos_of_ne_zero hz).ne'

private lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * ∑ j : Fin (n + 1), z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, hden, mul_div_mul_left _ _ hcs]

private lemma continuousOn_projPt (n : ℕ) :
    ContinuousOn (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  refine continuousOn_pi.mpr fun ij => ?_
  refine ContinuousOn.div
    (((continuous_apply ij.1).continuousOn).mul
      (continuous_star.comp (continuous_apply ij.2)).continuousOn)
    (continuousOn_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).continuousOn).mul
        (continuous_star.comp (continuous_apply j)).continuousOn)
    (fun z hz => sum_mul_star_ne_zero hz)

lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) := {z | ∑ j : Fin (n + 1), ‖z j‖ ^ 2 = 1}
  let SX : Set (Fin (n + 1) → ℂ) := S ∩ {z | ∀ f ∈ eqs, MvPolynomial.eval z f = 0}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).norm.pow 2)) continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (n + 1) → ℂ)]
    refine ⟨1, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hle : ‖z j‖ ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      have h1 : ∑ i : Fin (n + 1), ‖z i‖ ^ 2 = 1 := hz
      linarith
    nlinarith [norm_nonneg (z j)]
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hSX_closed : IsClosed {z : Fin (n + 1) → ℂ | ∀ f ∈ eqs, MvPolynomial.eval z f = 0} := by
    have heq : {z : Fin (n + 1) → ℂ | ∀ f ∈ eqs, MvPolynomial.eval z f = 0} =
        ⋂ f ∈ eqs, {z | MvPolynomial.eval z f = 0} := by
      ext z; simp
    rw [heq]
    refine isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval f) continuous_const
  have hSX_comp : IsCompact SX := hS_comp.inter_right hSX_closed
  have hSX_ne0 : SX ⊆ {z : Fin (n + 1) → ℂ | z ≠ 0} := by
    intro z hz h0
    have h1 : ∑ j : Fin (n + 1), ‖z j‖ ^ 2 = 1 := hz.1
    rw [h0] at h1
    simp at h1
  have himg : projPt '' SX = X := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmem _).mpr ⟨z, hSX_ne0 hz, rfl, hz.2⟩
    · intro hx
      obtain ⟨z, hz0, rfl, hzeq⟩ := (hmem x).mp hx
      have hpos : 0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hz0
      let r : ℝ := Real.sqrt (∑ j : Fin (n + 1), ‖z j‖ ^ 2)
      have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
      let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
      have hc0 : c ≠ 0 := by dsimp only [c]; exact_mod_cast (inv_pos.mpr hrpos).ne'
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc0 z⟩
      · change ∑ j : Fin (n + 1), ‖c * z j‖ ^ 2 = 1
        have hsq : ∀ j, ‖c * z j‖ ^ 2 = r⁻¹ ^ 2 * ‖z j‖ ^ 2 := fun j => by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hrpos).le]
        simp_rw [hsq, ← Finset.mul_sum]
        have hr2 : r ^ 2 = ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := Real.sq_sqrt hpos.le
        rw [← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hrpos.ne')]
      · intro f hf
        obtain ⟨e, he⟩ := hhom f hf
        have hsc : MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
          rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdeg : ∑ i : Fin (n + 1), d i = e := by
            have := he (MvPolynomial.mem_support_iff.mp hd)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
          have hprod : ∏ i : Fin (n + 1), (c • z) i ^ d i = c ^ e * ∏ i : Fin (n + 1), z i ^ d i := by
            simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, hdeg]
          rw [hprod]; ring
        rw [hsc, hzeq f hf, mul_zero]
  rw [← himg]
  exact hSX_comp.image_of_continuousOn ((continuousOn_projPt n).mono hSX_ne0)
end
end SmallNerve

-- From #402251, source 22154
namespace SmallHodge
open MvPolynomial OMA.S_wp_hodge_conjecture SupportDimension
abbrev ConePoly (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

namespace Padding
variable {n : ℕ} {Y : Set (HSpace n)}
lemma rep_of_mem (alg : ProjAlg n Y) {P} (h : P ∈ Y) :
    ∃ z : HomVec n, z ≠ 0 ∧ projPt z = P := by
  obtain ⟨_,_,eq⟩ := alg
  obtain ⟨z,hz,he,_⟩ := (eq _).mp h
  exact ⟨z,hz,he⟩
end Padding
end SmallHodge

-- From #402251, source 22168
namespace SupportDimension
variable {H F : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

def augmented (y : F) (A : H →L[ℂ] F) : ℂ × H →L[ℂ] F :=
  (ContinuousLinearMap.toSpanSingleton ℂ y).coprod A

end SupportDimension

-- From #402251, source 22180
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped Topology
variable {d n : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n+1) → ℂ)} {u : HChartSpace d}

theorem radial_derivative_zero {z : Fin (n+1) → ℂ} (nz : z ≠ 0) (a : ℂ) :
    fderiv ℝ projPt z (a • z) = 0 := by
  let f (t : ℝ) := z + t • (a • z)
  have der : HasDerivAt f (a • z) 0 := by
    simpa only [f,id_eq,one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const (a • z)).const_add z
  have zero : f 0 = z := by simp [f]
  have eq : (fun t => projPt (f t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => projPt z := by
    have near : ∀ᶠ t : ℝ in 𝓝 0, 1 + (t : ℂ) * a ≠ 0 :=
      (show ContinuousAt (fun t : ℝ => 1 + (t : ℂ) * a) 0 by fun_prop).eventually_ne
        (by simp)
    filter_upwards [near] with t ht
    have h : f t = (1 + (t : ℂ) * a) • z := by
      unfold f
      rw [add_smul,one_smul,mul_smul,Complex.coe_smul]
    rw [h,projPt_smul z ht]
  have d : HasFDerivAt projPt (fderiv ℝ projPt z) (f 0) := by
    rw [zero]
    exact ((proj_smooth nz).differentiableAt one_ne_zero).hasFDerivAt
  have chain : HasDerivAt (fun t => projPt (f t)) (fderiv ℝ projPt z (a • z)) 0 :=
    d.comp_hasDerivAt 0 der
  exact chain.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq eq)

theorem augmented_injective (nz : g u ≠ 0) (diff : DifferentiableAt ℂ g u)
    (inj : Function.Injective (fderiv ℝ (fun v => projPt (g v)) u)) :
    Function.Injective (augmented (g u) (fderiv ℂ g u)) := by
  let A := fderiv ℂ g u
  let B := fderiv ℝ projPt (g u)
  have chain : fderiv ℝ (fun v => projPt (g v)) u = B.comp (A.restrictScalars ℝ) :=
    (((proj_smooth nz).differentiableAt one_ne_zero).hasFDerivAt.comp u
      (diff.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [chain] at inj
  apply (LinearMap.ker_eq_bot (f := (augmented (g u) A).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨a,v⟩ h
  change a • g u + A v = 0 at h
  have hv : v = 0 := by
    apply inj
    rw [map_zero]
    change B (A v) = 0
    rw [eq_neg_of_add_eq_zero_right h,map_neg]
    exact neg_eq_zero.mpr (radial_derivative_zero nz a)
  rw [hv,map_zero,add_zero] at h
  exact Prod.ext ((smul_eq_zero.mp h).resolve_right nz) hv
end SupportDimension

-- From #402251, source 22232
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}

structure Obj where
  n : ℕ
  S : Set (HSpace n)
  alg : ProjAlg n S

abbrev Obj.Space (A : Obj) := HSpace A.n

end SmallHodge.Descent

-- From #402251, source 22374
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
open MvPolynomial
variable {X Y : Set (HSpace n)}

def vanish (Y : Set (HSpace n)) : Ideal (ConePoly n) :=
  ⨅ z : coneOf Y, RingHom.ker (eval z.val)

lemma vanish_iff {P : ConePoly n} :
    P ∈ vanish Y ↔ ∀ z ∈ coneOf Y, eval z P = 0 := by
  simp only [vanish,Ideal.mem_iInf,RingHom.mem_ker,Subtype.forall]

lemma vanish_le (sub : X ⊆ Y) : vanish Y ≤ vanish X := by
  intro P hp
  exact vanish_iff.mpr fun z hz => vanish_iff.mp hp z ⟨hz.1,sub hz.2⟩

lemma vanish_sub (ax : ProjAlg n X) (ay : ProjAlg n Y)
    (inc : vanish Y ≤ vanish X) : X ⊆ Y := by
  obtain ⟨F,hom,eq⟩ := ay
  intro x hx
  obtain ⟨z,hz,rfl⟩ := rep_of_mem ax hx
  refine (eq _).mpr ⟨z,hz,rfl,?_⟩
  intro p hp
  suffices p ∈ vanish Y from vanish_iff.mp (inc this) z ⟨hz,hx⟩
  apply vanish_iff.mpr
  intro w hw
  obtain ⟨v,hv,e,h⟩ := (eq _).mp hw.2
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hw.1 hv e.symm
  obtain ⟨d,hd⟩ := hom p hp
  rw [Facts.eval_smul hd,h p hp,mul_zero]

lemma vanish_lt (ax : ProjAlg n X) (ay : ProjAlg n Y)
    (sub : X ⊂ Y) : vanish Y < vanish X :=
  lt_of_le_not_ge (vanish_le sub.1) (fun h => sub.2 (vanish_sub ay ax h))

def Irred (Y : Set (HSpace n)) : Prop :=
  Y.Nonempty ∧ ¬ ∃ U V, ProjAlg n U ∧ ProjAlg n V ∧ U ⊂ Y ∧ V ⊂ Y ∧ U ∪ V = Y

theorem algebraic_induction {P : Set (HSpace n) → Prop}
    (step : ∀ S, ProjAlg n S → (∀ D, ProjAlg n D → D ⊂ S → P D) → P S)
    (Y : Set (HSpace n)) (ay : ProjAlg n Y) : P Y := by
  have wf : WellFounded (fun S T : Set (HSpace n) => vanish T < vanish S) :=
    InvImage.wf vanish wellFounded_gt
  induction Y using wf.induction with
  | h S ih =>
    exact step S ay (fun D hd sub => ih D (vanish_lt hd ay sub) hd)

theorem irreducible_induction {P : Set (HSpace n) → Prop}
    (empty : P ∅)
    (unit : ∀ S, ProjAlg n S → Irred S → P S)
    (join : ∀ U V, ProjAlg n U → ProjAlg n V → P U → P V → P (U ∪ V))
    (Y : Set (HSpace n)) (ay : ProjAlg n Y) : P Y := by
  refine algebraic_induction ?_ Y ay
  intro S h ih
  rcases eq_empty_or_nonempty S with e|ne
  · exact e.symm ▸ empty
  by_cases irr : Irred S
  · exact unit S h irr
  obtain ⟨U,V,au,av,us,vs,e⟩ := not_not.mp (fun no => irr ⟨ne,no⟩)
  rw [← e]
  exact join U V au av (ih U au us) (ih V av vs)
end SmallHodge.Descent

-- From #402251, source 22440
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {z : HomVec n} {p q : ConePoly n}

def line (z : HomVec n) (p : ConePoly n) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (p.totalDegree+1),
    Polynomial.monomial i (eval z (homogeneousComponent i p))

lemma line_eval (z : HomVec n) (p : ConePoly n) (c : ℂ) :
    (line z p).eval c = eval (c • z) p := by
  rw [line,Polynomial.eval_finsetSum]
  refine Eq.trans ?_ (congrArg (eval (c • z)) (sum_homogeneousComponent p))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval_monomial,Facts.eval_smul (homogeneousComponent_isHomogeneous _ _),mul_comm]

lemma line_coeff (z : HomVec n) (p : ConePoly n) (i : ℕ) :
    (line z p).coeff i = eval z (homogeneousComponent i p) := by
  rw [line,Polynomial.finsetSum_coeff]
  by_cases h : i < p.totalDegree+1
  · simp [Polynomial.coeff_monomial,h]
  have lt : p.totalDegree < i := by omega
  simp [Polynomial.coeff_monomial,h,homogeneousComponent_eq_zero i p lt]

lemma punctured_eq {u v : Polynomial ℂ}
    (e : ∀ c : ℂ, c ≠ 0 → u.eval c = v.eval c) : u = v := by
  apply mul_right_cancel₀ (Polynomial.X_ne_zero (R := ℂ))
  apply Polynomial.funext
  intro c
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X]
  by_cases ne : c = 0
  · rw [ne,mul_zero,mul_zero]
  rw [e c ne]

lemma line_zero (z : HomVec n) (p : ConePoly n) :
    line z p = 0 ↔ ∀ c : ℂ, c ≠ 0 → eval (c • z) p = 0 := by
  constructor
  · intro e c _
    rw [← line_eval,e,Polynomial.eval_zero]
  intro h
  exact punctured_eq (fun c hc => by rw [line_eval,h c hc,Polynomial.eval_zero])

lemma line_product (z : HomVec n) (p q : ConePoly n) :
    line z (p*q) = line z p * line z q := by
  apply Polynomial.funext
  intro c
  rw [Polynomial.eval_mul,line_eval,line_eval,line_eval,map_mul]

end SmallHodge.Descent.Projection

-- From #402251, source 22507
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {z : HomVec n} {p q : ConePoly n} {U V : Set (HSpace n)}

lemma irred_union (alg : ProjAlg n Y) (irr : Irred Y)
    (au : ProjAlg n U) (av : ProjAlg n V) (cover : Y ⊆ U ∪ V) :
    Y ⊆ U ∨ Y ⊆ V := by
  by_contra! no
  apply irr.2
  refine ⟨Y ∩ U,Y ∩ V,intersection_alg alg au,intersection_alg alg av,
    ⟨inter_subset_left,fun h => no.1 (fun x hx => (h hx).2)⟩,
    ⟨inter_subset_left,fun h => no.2 (fun x hx => (h hx).2)⟩,?_⟩
  rw [← inter_union_distrib_left,inter_eq_left.mpr cover]

def lineLocus (p : ConePoly n) : Set (HSpace n) :=
  {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧ line z p = 0}

lemma lineLocus_alg (p : ConePoly n) : ProjAlg n (lineLocus p) := by
  refine ⟨range (fun i => homogeneousComponent i p),?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨i,homogeneousComponent_isHomogeneous _ _⟩
  intro x
  constructor
  · rintro ⟨z,hz,e,h⟩
    refine ⟨z,hz,e,?_⟩
    rintro _ ⟨i,rfl⟩
    rw [← line_coeff,h,Polynomial.coeff_zero]
  rintro ⟨z,hz,e,h⟩
  refine ⟨z,hz,e,Polynomial.ext ?_⟩
  intro i
  rw [line_coeff,h _ ⟨i,rfl⟩,Polynomial.coeff_zero]

lemma vanish_of_line (sub : Y ⊆ lineLocus p) : p ∈ vanish Y := by
  apply vanish_iff.mpr
  intro z hz
  obtain ⟨w,hw,e,h⟩ := sub hz.2
  obtain ⟨c,hc,rfl⟩ := Facts.exists_smul_of_projPt_eq hz.1 hw e.symm
  exact (line_zero _ _).mp h c hc

lemma prime_vanish (alg : ProjAlg n Y) (irr : Irred Y) : (vanish Y).IsPrime := by
  constructor
  · obtain ⟨x,hx⟩ := irr.1
    obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
    intro e
    have h : 1 ∈ vanish Y := e.symm ▸ Submodule.mem_top
    exact one_ne_zero ((map_one (eval z)).symm.trans (vanish_iff.mp h z ⟨hz,hx⟩))
  intro p q h
  apply Or.imp vanish_of_line vanish_of_line
  apply irred_union alg irr (lineLocus_alg p) (lineLocus_alg q)
  intro x hx
  obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
  have e := (line_zero z (p*q)).mpr (fun c hc => vanish_iff.mp h _ ⟨smul_ne_zero hc hz,
    by rw [projPt_smul _ hc]; exact hx⟩)
  rw [line_product,mul_eq_zero] at e
  exact e.imp (fun a => ⟨z,hz,rfl,a⟩) (fun a => ⟨z,hz,rfl,a⟩)
end SmallHodge.Descent.Projection

-- From #402251, source 22567
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}

abbrev MatrixRows (n k : ℕ) := Fin (k+1) → HomVec n
variable {K : Type} [Field K] [Algebra ℂ K]

lemma coordinate_field (alg : ProjAlg n Y) (irr : Irred Y) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℂ E) (φ : ConePoly n →ₐ[ℂ] E),
      ∀ p, φ p = 0 ↔ p ∈ vanish Y := by
  let _ := prime_vanish alg irr
  let Q := (ConePoly n) ⧸ vanish Y
  let E := FractionRing Q
  let φ : ConePoly n →ₐ[ℂ] E :=
    (IsScalarTower.toAlgHom ℂ Q E).comp (Ideal.Quotient.mkₐ ℂ (vanish Y))
  refine ⟨E,inferInstance,inferInstance,φ,?_⟩
  intro p
  change algebraMap Q E (Ideal.Quotient.mk (vanish Y) p) = 0 ↔ _
  rw [← map_zero (algebraMap Q E),(IsFractionRing.injective Q E).eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

lemma over_field (S : Subalgebra ℂ K) (F : IntermediateField ℂ K)
    (le : S ≤ F.toSubalgebra) {x : K} (h : IsIntegral S x) :
    IsIntegral F x := by
  let ι : S →ₐ[ℂ] F := Subalgebra.inclusion le
  obtain ⟨p,hp,root⟩ := h
  refine ⟨p.map ι.toRingHom,hp.map _,?_⟩
  change Polynomial.eval₂ (algebraMap F K) x (p.map ι.toRingHom) = 0
  rw [Polynomial.eval₂_map]
  exact root

def rowField (φ : ConePoly n →ₐ[ℂ] K) (T : MatrixRows n k) : IntermediateField ℂ K :=
  IntermediateField.adjoin ℂ (range (fun j => φ (linearRow (T j))))

def Avoids (Y : Set (HSpace n)) (T : MatrixRows n k) : Prop :=
  ∀ z ∈ coneOf Y, rows T z ≠ 0

lemma eval_rows (T : MatrixRows n k) (z : HomVec n) :
    rowValues (fun j => linearRow (T j)) z = rows T z := by
  funext j
  exact eval_linearRow _ _

lemma finite_rows (small : SmallSupport n k Y) (φ : ConePoly n →ₐ[ℂ] K)
    (ker : ∀ p, φ p = 0 ↔ p ∈ vanish Y) :
    ∃ T : MatrixRows n k, Avoids Y T ∧ ∀ i, IsIntegral (rowField φ T) (φ (X i)) := by
  obtain ⟨L,P,one,eq⟩ := column_equations small
  let T : MatrixRows n k := fun j i => L (j,i)
  let g := fun j => linearRow (T j)
  have unit (i) : eval (0 : HomVec k) (P i) = 1 := by
    simpa only [aeval_eq_eval] using one i
  have rel (i) (z) (hz : z ∈ coneOf Y) (hi : z i ≠ 0) :
      eval (fun j => rows T z j / z i) (P i) = 0 := by
    have h := eq z hz.1 hz.2 i hi
    rw [aeval_eq_eval] at h
    exact h
  refine ⟨T,?_,?_⟩
  · intro z hz h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz.1
    have bad := rel i z hz hi
    rw [h,show (fun j => (0 : HomVec k) j / z i) = 0 by ext; simp,unit] at bad
    exact one_ne_zero bad
  intro i
  let S := Algebra.adjoin ℂ (range (fun j => φ (g j)))
  have inc : S ≤ (rowField φ T).toSubalgebra :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin ℂ _)
  apply over_field S _ inc
  apply specialize_monic (coneOf Y) g φ (fun p h => (ker p).mpr (vanish_iff.mpr h))
    (X i) (reciprocal (P i)) (reciprocal_monic _ (unit i))
  intro z hz
  rw [eval_X,show rowValues g z = rows T z from eval_rows _ _]
  exact reciprocal_root _ _ _ (rel i z hz)
end SmallHodge.Descent.Projection

-- From #402251, source 22831
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {z : HomVec n}

lemma cone_scale (h : z ∈ coneOf Y) {c : ℂ} (hc : c ≠ 0) : c • z ∈ coneOf Y :=
  ⟨smul_ne_zero hc h.1,by rw [projPt_smul _ hc]; exact h.2⟩

end SmallHodge.Descent.Projection

-- From #402251, source 24742
namespace SupportDimension
open Set Filter Module
open scoped Topology
variable {d : ℕ}

theorem level_equiv (A : (Fin (d+1) → ℂ) →L[ℂ] ℂ) (nz : A ≠ 0) :
    ∃ (P : (Fin (d+1) → ℂ) →L[ℂ] (Fin d → ℂ))
      (e : (Fin (d+1) → ℂ) ≃L[ℂ] (Fin d → ℂ) × ℂ),
      (e : _ →L[ℂ] _) = P.prod A := by
  let K := LinearMap.ker A.toLinearMap
  have onto : Function.Surjective A.toLinearMap := by
    apply surjective_of_nonzero_of_finrank_eq_one (finrank_self ℂ)
    intro zero
    apply nz
    apply ContinuousLinearMap.ext
    exact fun x => DFunLike.congr_fun zero x
  have dim : finrank ℂ K = finrank ℂ (Fin d → ℂ) := by
    have e := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at e
    rw [finrank_pi,Fintype.card_fin]
    unfold K
    omega
  let R : K ≃L[ℂ] (Fin d → ℂ) := ContinuousLinearEquiv.ofFinrankEq dim
  let P := R.toContinuousLinearMap.comp (splitProjection K)
  let T := P.prod A
  have inj : Function.Injective T.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change (R (splitProjection K x), A x) = (0,0) at hx
    exact splitProjection_zero K x (congrArg Prod.snd hx)
      (R.injective ((congrArg Prod.fst hx).trans (map_zero R).symm))
  have dims : finrank ℂ (Fin (d+1) → ℂ) = finrank ℂ ((Fin d → ℂ) × ℂ) := by
    rw [finrank_prod,finrank_self,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin]
  exact ⟨P,(LinearMap.linearEquivOfInjective T.toLinearMap inj dims).toContinuousLinearEquiv,rfl⟩

theorem level_inverse {F : (Fin (d+1) → ℂ) → ℂ} {u : Fin (d+1) → ℂ}
    (smooth : ContDiffAt ℂ 1 F u) (nz : fderiv ℂ F u ≠ 0) :
    ∃ (P : (Fin (d+1) → ℂ) →L[ℂ] (Fin d → ℂ))
      (G : (Fin d → ℂ) × ℂ → (Fin (d+1) → ℂ)),
      G (P u,F u) = u ∧ ContDiffAt ℂ 1 G (P u,F u) ∧
      (∀ᶠ z in 𝓝 (P u,F u), (P (G z),F (G z)) = z) ∧
      (∀ᶠ x in 𝓝 u, G (P x,F x) = x) := by
  obtain ⟨P,e,eq⟩ := level_equiv _ nz
  have der : HasFDerivAt (fun v => (P v,F v)) (e : _ →L[ℂ] _) u := by
    rw [eq]
    exact P.hasFDerivAt.prodMk (smooth.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨P,inverse_patch (P.contDiff.contDiffAt.prodMk smooth) der⟩
end SupportDimension

-- From #402251, source 24793
namespace SmallHodge
open Set Filter Metric SupportDimension
open scoped Topology
variable {d : ℕ}
    {σ : (Fin (d+1) → ℂ) → ℂ} {U : Set (Fin (d+1) → ℂ)} {x : Fin (d+1) → ℂ}

structure LevelDisc (σ : (Fin (d+1) → ℂ) → ℂ)
    (U : Set (Fin (d+1) → ℂ)) (x : Fin (d+1) → ℂ) where
  B : Set (Fin (d+1) → ℂ)
  op : IsOpen B
  mem : x ∈ B
  sub : B ⊆ U
  r : ℝ
  pos : 0 < r
  inside : ∀ y ∈ B, σ y ∈ ball (0 : ℂ) r
  P : (Fin (d+1) → ℂ) →L[ℂ] (Fin d → ℂ)
  G : (Fin d → ℂ) × ℂ → (Fin (d+1) → ℂ)
  base : ∀ y ∈ B, G (P y,σ y) = y
  trace : ∀ y ∈ B, ∀ w ∈ closedBall (0 : ℂ) r, σ (G (P y,w)) = w
  into : ∀ y ∈ B, ∀ w ∈ closedBall (0 : ℂ) r, G (P y,w) ∈ U
  hol : ∀ y ∈ B, ∀ w ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ G (P y,w)

theorem level_disc (op : IsOpen U) (hx : x ∈ U) (zero : σ x = 0)
    (sm : ContDiffAt ℂ 1 σ x) (nz : fderiv ℂ σ x ≠ 0) : Nonempty (LevelDisc σ U x) := by
  obtain ⟨P,G,base,dG,rG,lG⟩ := level_inverse sm nz
  have ok : ∀ᶠ a in 𝓝 (P x,σ x), (P (G a),σ (G a)) = a ∧ G a ∈ U ∧ ContDiffAt ℂ 1 G a :=
    rG.and ((dG.continuousAt.eventually (op.eventually_mem (by rwa [base]))).and
      (dG.eventually (by simp)))
  rw [zero] at ok
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ok
  have closeP : ∀ᶠ y in 𝓝 x, P y ∈ ball (P x) r :=
    P.continuous.continuousAt.eventually (ball_mem_nhds _ pos)
  have closeS : ∀ᶠ y in 𝓝 x, σ y ∈ ball (0 : ℂ) r :=
    sm.continuousAt.eventually (by rw [← zero]; exact ball_mem_nhds _ pos)
  obtain ⟨B,h,o,m⟩ := _root_.eventually_nhds_iff.mp
    ((op.eventually_mem hx).and (lG.and (closeS.and closeP)))
  have good (y) (hy : y ∈ B) (w) (hw : w ∈ closedBall (0 : ℂ) r) :=
    sub (show (P y,w) ∈ closedBall (P x,(0 : ℂ)) r from
      mem_closedBall.mpr (by rw [Prod.dist_eq]; exact max_le (mem_ball.mp (h y hy).2.2.2).le hw))
  exact ⟨⟨B,o,m,fun y hy => (h y hy).1,r,pos,fun y hy => (h y hy).2.2.1,P,G,
    fun y hy => (h y hy).2.1,fun y hy w hw => congrArg Prod.snd (good y hy w hw).1,
    fun y hy w hw => (good y hy w hw).2.1,fun y hy w hw =>
      (good y hy w hw).2.2.differentiableAt one_ne_zero⟩⟩
end SmallHodge

-- From #402251, source 24839
namespace SmallHodge
open Set Filter Metric
open scoped Topology
variable {d : ℕ} {σ f : (Fin (d+1) → ℂ) → ℂ}
    {U : Set (Fin (d+1) → ℂ)} {x : Fin (d+1) → ℂ}

def LevelDisc.pull (T : LevelDisc σ U x) (f : (Fin (d+1) → ℂ) → ℂ)
    (w : ℂ) (y : Fin (d+1) → ℂ) := f (T.G (T.P y,w))

theorem LevelDisc.joint (T : LevelDisc σ U x)
    (hf : ∀ y ∈ U, DifferentiableAt ℂ f y) (y) (hy : y ∈ T.B)
    (w) (hw : w ∈ closedBall (0 : ℂ) T.r) :
    DifferentiableAt ℂ (Function.uncurry (T.pull f)) (w,y) := by
  let k : ℂ × (Fin (d+1) → ℂ) → (Fin d → ℂ) × ℂ := fun p => (T.P p.2,p.1)
  have hk : DifferentiableAt ℂ k (w,y) :=
    (T.P.differentiableAt.comp _ differentiableAt_snd).prodMk differentiableAt_fst
  exact (hf _ (T.into y hy w hw)).comp (w,y) ((T.hol y hy w hw).comp (w,y) hk)

theorem LevelDisc.divides (T : LevelDisc σ U x) (hs : ∀ y ∈ U, DifferentiableAt ℂ σ y)
    (hf : ∀ y ∈ U, DifferentiableAt ℂ f y) (vanish : ∀ y ∈ U, σ y = 0 → f y = 0) :
    ∃ g : (Fin (d+1) → ℂ) → ℂ, ∀ y ∈ T.B, DifferentiableAt ℂ g y ∧ σ y * g y = f y := by
  let F := T.pull f
  let g (y) := dslope (fun z => F z y) 0 (σ y)
  have param (w) (hw : w ∈ closedBall (0 : ℂ) T.r) (y) (hy : y ∈ T.B) :
      DifferentiableAt ℂ (F w) y :=
    (T.joint hf y hy w hw).comp y ((differentiableAt_const w).prodMk differentiableAt_id)
  have line (y) (hy : y ∈ T.B) : DifferentiableOn ℂ (fun w => F w y) (closedBall (0 : ℂ) T.r) := by
    intro w hw
    exact ((T.joint hf y hy w hw).comp w (f := fun z => (z,y))
      (differentiableAt_id.prodMk (differentiableAt_const y))).differentiableWithinAt
  have inside := mem_closedBall_self (x := (0 : ℂ)) T.pos.le
  refine ⟨g,fun y hy => ⟨?_,?_⟩⟩
  · exact analytic_dslope F σ T.op hy T.pos T.inside (fun z hz => hs z (T.sub hz))
      (fun w hw z hz => (T.joint hf z hz w (sphere_subset_closedBall hw)).continuousAt)
      (fun w hw => param w (sphere_subset_closedBall hw)) (param 0 inside) line
  have z : F 0 y = 0 := vanish _ (T.into _ hy 0 inside) (T.trace _ hy 0 inside)
  have b : F (σ y) y = f y := congrArg f (T.base y hy)
  simpa only [sub_zero,smul_eq_mul,b,z,g] using sub_smul_dslope (fun w => F w y) 0 (σ y)

theorem transverse_division (op : IsOpen U) (hx : x ∈ U)
    (hs : ∀ y ∈ U, DifferentiableAt ℂ σ y)
    (smooth : σ x = 0 → ContDiffAt ℂ 1 σ x ∧ fderiv ℂ σ x ≠ 0)
    (hf : ∀ y ∈ U, DifferentiableAt ℂ f y) (vanish : ∀ y ∈ U, σ y = 0 → f y = 0) :
    ∃ g : (Fin (d+1) → ℂ) → ℂ, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y ∧ σ y * g y = f y := by
  by_cases h : σ x = 0
  · obtain ⟨T⟩ := level_disc op hx h (smooth h).1 (smooth h).2
    obtain ⟨g,hg⟩ := T.divides hs hf vanish
    exact ⟨g,eventually_of_mem (T.op.mem_nhds T.mem) hg⟩
  refine ⟨fun y => f y / σ y,?_⟩
  filter_upwards [op.mem_nhds hx,(hs x hx).continuousAt.eventually_ne h] with y hy nz
  refine ⟨?_,mul_div_cancel₀ _ nz⟩
  simp only [div_eq_mul_inv]
  exact (hf y hy).mul ((hs y hy).inv nz)
end SmallHodge

-- From #402251, source 25075
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped Topology
variable {n d : ℕ} {C : Set (HSpace n)} {u : HChartSpace d}
    {z w : Fin (n+1) → ℂ} {i : Fin (n+1)}

def affinePart (i : Fin (n+1)) (z : Fin (n+1) → ℂ) := (z i)⁻¹ • z

theorem affinePart_eq (hz : z ≠ 0) (hw : w ≠ 0) (eq : projPt z = projPt w)
    (nw : w i ≠ 0) : z i ≠ 0 ∧ affinePart i z = affinePart i w := by
  obtain ⟨a,na,rfl⟩ := Facts.exists_smul_of_projPt_eq hz hw eq
  simp only [affinePart,Pi.smul_apply,smul_eq_mul,mul_inv_rev,smul_smul,mul_assoc,
    inv_mul_cancel₀ na,mul_one]
  exact ⟨mul_ne_zero na nw,trivial⟩

theorem affinePart_c1 {g : HChartSpace d → (Fin (n+1) → ℂ)}
    (h : ContDiffAt ℂ 1 g u) (ne : g u i ≠ 0) :
    ContDiffAt ℂ 1 (affinePart i ∘ g) u :=
  ((contDiffAt_pi.mp h i).inv ne).smul h

theorem LiftChart.affine_injective (e : LiftChart C d) (hu : u ∈ e.U) (ne : e.g u i ≠ 0) :
    Function.Injective (fderiv ℂ (affinePart i ∘ e.g) u) := by
  let F := affinePart i ∘ e.g
  have reg := complex_c1 e.lift.1 e.lift.2.1 hu
  have diff : DifferentiableAt ℂ F u := (affinePart_c1 reg ne).differentiableAt one_ne_zero
  have nz : F u ≠ 0 := smul_ne_zero (inv_ne_zero ne) (e.lift.2.2 _ hu).1
  have eq : projPt ∘ F =ᶠ[𝓝 u] (fun x => projPt (e.g x)) := by
    filter_upwards [(contDiffAt_pi.mp reg i).continuousAt.eventually_ne ne] with x hx
    exact projPt_smul (e.g x) (inv_ne_zero hx)
  have der := (((proj_smooth nz).differentiableAt one_ne_zero).hasFDerivAt.comp u
    (diff.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [eq.fderiv_eq] at der
  have inj := e.inj u hu
  rw [der] at inj
  intro v w h
  exact inj (congrArg (fderiv ℝ projPt (F u)) h)
end SupportDimension

-- From #402251, source 25114
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture
open scoped Topology
variable {n d k : ℕ} {C : Set (HSpace n)} {v : HChartSpace k}
    {U : Set (HChartSpace k)} {g : HChartSpace k → (Fin (n+1) → ℂ)}

theorem LiftChart.transition (A : LiftChart C d) (lift : HolLiftInto C U g)
    (hv : v ∈ U) (hx : projPt (g v) ∈ A.V) :
    DifferentiableAt ℂ (fun t => A.h (projPt (g t))) v := by
  let F (t) := projPt (g t)
  let a (t) := A.h (F t)
  have lim : Tendsto F (𝓝 v) (𝓝 (F v)) := (lift_c1 lift hv).continuousAt
  have near : ∀ᶠ t in 𝓝 v, F t ∈ C ∩ A.V := by
    filter_upwards [lift.1.mem_nhds hv,lim.eventually (A.op.eventually_mem hx)] with t ht h
    exact ⟨(lift.2.2 _ ht).2,h⟩
  have al : Tendsto a (𝓝 v) (𝓝 (a v)) :=
    (A.cont _ near.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,near⟩)
  obtain ⟨hu,eq⟩ := A.coordinate near.self_of_nhds
  have nz : A.g (a v) ≠ 0 := (A.lift.2.2 _ hu).1
  obtain ⟨i,hi⟩ : ∃ i, A.g (a v) i ≠ 0 := by
    by_contra! zero
    exact nz (funext zero)
  obtain ⟨ng,same⟩ := affinePart_eq (lift.2.2 _ hv).1 nz eq.symm hi
  have reg := complex_c1 A.lift.1 A.lift.2.1 hu
  obtain ⟨G,dG,ret⟩ := immersion_inverse (affinePart_c1 reg hi) (A.affine_injective hu hi)
  have d : DifferentiableAt ℂ G ((affinePart i ∘ g) v) := by
    rw [Function.comp_apply,same]
    exact dG
  have dg := (affinePart_c1 (complex_c1 lift.1 lift.2.1 hv) ng).differentiableAt one_ne_zero
  apply (d.comp v dg).congr_of_eventuallyEq
  have good : ∀ᶠ u in 𝓝 (a v), A.g u i ≠ 0 := (contDiffAt_pi.mp reg i).continuousAt.eventually_ne hi
  filter_upwards [near,lift.1.mem_nhds hv,al.eventually ret,al.eventually good] with t ht hu rt nt
  obtain ⟨atU,s⟩ := A.coordinate ht
  have eq' := (affinePart_eq (lift.2.2 _ hu).1 (A.lift.2.2 _ atU).1 s.symm nt).2
  exact rt.symm.trans (congrArg G eq'.symm)
end SupportDimension

-- From #402251, source 25152
namespace SupportDimension
open Module
variable {H F : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

abbrev HyperRow (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] := F →L[ℂ] ℂ

theorem hyper_finrank (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] : finrank ℂ (HyperRow F) = finrank ℂ F := by
  have e : (F →ₗ[ℂ] ℂ) ≃ₗ[ℂ] HyperRow F := LinearMap.toContinuousLinearMap
  rw [← e.finrank_eq,Module.finrank_linearMap_self]

def jetTest (y : F) (A : H →L[ℂ] F) : HyperRow F →L[ℂ] HyperRow (ℂ × H) :=
  (augmented y A).precomp ℂ

theorem jetTest_apply (y : F) (A : H →L[ℂ] F) (L : HyperRow F) (v : ℂ × H) :
    jetTest y A L v = L (v.1 • y + A v.2) := rfl
set_option maxHeartbeats 800000 in
def jetOperator : (F × (H →L[ℂ] F)) →L[ℂ] HyperRow F →L[ℂ] HyperRow (ℂ × H) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => jetTest p.1 p.2
    map_add' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro L
      apply ContinuousLinearMap.ext
      intro v
      simp only [jetTest_apply,Prod.fst_add,Prod.snd_add,ContinuousLinearMap.add_apply,
        smul_add,map_add]
      abel
    map_smul' := by
      intro c x
      apply ContinuousLinearMap.ext
      intro L
      apply ContinuousLinearMap.ext
      intro v
      simp only [jetTest_apply,Prod.smul_fst,Prod.smul_snd,ContinuousLinearMap.smul_apply,
        RingHom.id_apply]
      rw [smul_comm v.1 c,← smul_add,map_smul] }

theorem jetTest_surjective (y : F) (A : H →L[ℂ] F)
    (inj : Function.Injective (augmented y A)) : Function.Surjective (jetTest y A) := by
  let B := (augmented y A).toLinearMap
  let R := B.leftInverse.toContinuousLinearMap
  have fix (x : ℂ × H) : R (augmented y A x) = x :=
    LinearMap.leftInverse_apply_of_inj (f := B) (LinearMap.ker_eq_bot.mpr inj) x
  intro L
  refine ⟨L.comp R,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change L (R (augmented y A x)) = L x
  rw [fix]

theorem jet_kernel (y : F) (A : H →L[ℂ] F) (inj : Function.Injective (augmented y A)) :
    1 + finrank ℂ H + finrank ℂ (LinearMap.ker (jetTest y A).toLinearMap) = finrank ℂ F := by
  have eq := (jetTest y A).toLinearMap.finrank_range_add_finrank_ker
  have top : LinearMap.range (jetTest y A).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (jetTest_surjective y A inj)
  rw [top,finrank_top,hyper_finrank,finrank_prod,finrank_self,hyper_finrank] at eq
  exact eq

theorem jet_zero (y : F) (A : H →L[ℂ] F) (L : HyperRow F) :
    jetTest y A L = 0 ↔ L y = 0 ∧ L.comp A = 0 := by
  constructor
  · intro h
    constructor
    · have e := DFunLike.congr_fun h (1,0)
      simpa only [jetTest_apply,one_smul,map_zero,add_zero,ContinuousLinearMap.zero_apply] using e
    apply ContinuousLinearMap.ext
    intro v
    have e := DFunLike.congr_fun h (0,v)
    simpa only [jetTest_apply,zero_smul,zero_add,ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.comp_apply] using e
  rintro ⟨zero,van⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [jetTest_apply,map_add,map_smul,zero,smul_zero,zero_add]
  exact DFunLike.congr_fun van v.2
end SupportDimension

-- From #402251, source 25234
namespace SupportDimension
open Set Filter
open scoped Topology ENNReal

def LipschitzAt {E F : Type} [MetricSpace E] [MetricSpace F] (f : E → F) (x : E) : Prop :=
  ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K f t
section
variable {E F G : Type} [MetricSpace E] [MetricSpace F] [MetricSpace G]
    {f : E → F} {g : F → G} {h : E → G} {x : E}

theorem LipschitzAt.continuous (l : LipschitzAt f x) : ContinuousAt f x := by
  obtain ⟨_,_,u,lip⟩ := l
  exact lip.continuousOn.continuousAt u

theorem LipschitzAt.comp (lg : LipschitzAt g (f x)) (lf : LipschitzAt f x) :
    LipschitzAt (fun u => g (f u)) x := by
  obtain ⟨A,U,hU,lU⟩ := lg
  obtain ⟨B,V,hV,lV⟩ := lf
  exact ⟨A*B,V ∩ f ⁻¹' U,inter_mem hV (lV.continuousOn.continuousAt hV hU),
    lU.comp (lV.mono inter_subset_left) ((mapsTo_preimage _ _).mono_left inter_subset_right)⟩

theorem LipschitzAt.pair (lf : LipschitzAt f x) (lh : LipschitzAt h x) :
    LipschitzAt (fun u => (f u,h u)) x := by
  obtain ⟨A,U,hU,lU⟩ := lf
  obtain ⟨B,V,hV,lV⟩ := lh
  exact ⟨max A B,U ∩ V,inter_mem hU hV,
    (lU.mono inter_subset_left).prodMk (lV.mono inter_subset_right)⟩

theorem LipschitzAt.image [SecondCountableTopology E] {S : Set E}
    (lf : ∀ x ∈ S, LipschitzAt f x) : dimH (f '' S) ≤ dimH S := by
  apply dimH_image_le_of_locally_lipschitzOn
  intro x hx
  obtain ⟨K,t,ht,l⟩ := lf x hx
  exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,l⟩
end
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {x : E}

theorem complex_lip (h : ContDiffAt ℂ 1 f x) : LipschitzAt f x :=
  h.exists_lipschitzOnWith
omit [NormedSpace ℂ E] in
theorem lip_c1_comp {g : F → G} (lg : ContDiffAt ℂ 1 g (f x)) (lf : LipschitzAt f x) :
    LipschitzAt (fun u => g (f u)) x :=
  (complex_lip lg).comp lf
omit [NormedSpace ℂ E] in
theorem invertible_open [CompleteSpace F] {T : E → F →L[ℂ] G}
    (cont : ContinuousAt T x) (unit : (T x).IsInvertible) :
    ∀ᶠ u in 𝓝 x, (T u).IsInvertible :=
  cont (ContinuousLinearEquiv.isOpen.mem_nhds unit)
omit [NormedSpace ℂ E] in
theorem lipschitz_inverse [CompleteSpace F] {T : E → F →L[ℂ] G}
    (lip : LipschitzAt T x) (unit : (T x).IsInvertible) :
    LipschitzAt (fun u => (T u).inverse) x :=
  lip_c1_comp unit.contDiffAt_map_inverse lip
omit [NormedSpace ℂ E] in
theorem lip_apply {T : E → F →L[ℂ] G}
    (lip : LipschitzAt T x) (v : LipschitzAt f x) :
    LipschitzAt (fun u => T u (f u)) x := by
  let A (p : (F →L[ℂ] G) × F) := p.1 p.2
  have d : ContDiffAt ℂ 1 A (T x,f x) := contDiffAt_fst.clm_apply contDiffAt_snd
  exact lip_c1_comp (f := fun u => (T u,f u)) (x := x) d (lip.pair v)
end SupportDimension

-- From #402251, source 25299
namespace SupportDimension
open Set Filter Module
open scoped Topology ENNReal
variable {H F W K R : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup R] [NormedSpace ℂ R] [FiniteDimensional ℂ R]
omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] [FiniteDimensional ℂ W]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ R] in
lemma lip_coordinates (P : F →L[ℂ] K) (Q : W →L[ℂ] R) {D : H → F →L[ℂ] W}
    {x : H} (lip : LipschitzAt D x) :
    LipschitzAt (fun t => P.prod (Q.comp (D t))) x := by
  let A : ((F →L[ℂ] K) × (F →L[ℂ] R)) ≃L[ℂ] (F →L[ℂ] K × R) :=
    ContinuousLinearMap.prodL ℂ
  let f (B : F →L[ℂ] W) := A (P,Q.comp B)
  have h : ContDiffAt ℂ 1 f (D x) :=
    A.contDiff.contDiffAt.comp (D x)
      (contDiffAt_const.prodMk (contDiffAt_const.clm_comp contDiffAt_id))
  exact lip_c1_comp (g := f) (f := D) (x := x) h lip
omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [FiniteDimensional ℂ R] in
lemma lip_kernel_map {T : H → F →L[ℂ] K × R} {p : H × K}
    (lip : LipschitzAt T p.1) (unit : (T p.1).IsInvertible) :
    LipschitzAt (fun s : H × K => (s.1,(T s.1).inverse (s.2,0))) p := by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  have l : LipschitzAt Prod.fst p := complex_lip contDiffAt_fst
  refine l.pair (lip_apply (T := fun s : H × K => (T s.1).inverse)
    (f := fun s => (s.2,0)) ?_ ?_)
  · exact (lipschitz_inverse lip unit).comp l
  exact complex_lip (contDiffAt_snd.prodMk contDiffAt_const)

theorem kernel_incidence {U : Set H} {D : H → F →L[ℂ] W} {b : ℕ}
    (lip : ∀ x ∈ U, LipschitzAt D x)
    (bound : ∀ x ∈ U, finrank ℂ H + finrank ℂ (LinearMap.ker (D x).toLinearMap) ≤ b) :
    dimH {p : H × F | p.1 ∈ U ∧ D p.1 p.2 = 0} ≤ ((2*b : ℕ) : ℝ≥0∞) := by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  let S := {p : H × F | p.1 ∈ U ∧ D p.1 p.2 = 0}
  by_contra! lt
  obtain ⟨p,hp,large⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH lt
  let K := LinearMap.ker (D p.1).toLinearMap
  let R := LinearMap.range (D p.1).toLinearMap
  let P := splitProjection K
  let Q := splitProjection R
  let T (x : H) := P.prod (Q.comp (D x))
  have unit : (T p.1).IsInvertible := adapted_equiv (D p.1)
  have near := invertible_open (T := T) (lip_coordinates P Q (lip _ hp.1)).continuous unit
  let A := {x ∈ U | (T x).IsInvertible}
  let B := {s : H × K | s.1 ∈ A}
  let f (s : H × K) := (s.1,(T s.1).inverse (s.2,0))
  have low : dimH (f '' B) ≤ ((2*b : ℕ) : ℝ≥0∞) := by
    have hl (s : H × K) (hs : s ∈ B) : LipschitzAt f s :=
      lip_kernel_map (T := T) (lip_coordinates P Q (lip _ hs.1)) hs.2
    apply (LipschitzAt.image hl).trans
    apply (dimH_mono (subset_univ B)).trans
    rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,finrank_prod]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (bound _ hp.1))
  apply (large (f '' B) ?_).not_ge low
  have pre : ∀ᶠ s in 𝓝 p, (T s.1).IsInvertible :=
    (continuousAt_fst (p := p)).eventually near
  filter_upwards [mem_nhdsWithin_of_mem_nhds pre,self_mem_nhdsWithin] with s inv hs
  refine ⟨(s.1,P s.2),⟨hs.1,inv⟩,Prod.ext rfl ?_⟩
  apply inv.inverse_apply_eq.mpr
  exact Prod.ext rfl (by change (0 : R) = Q (D s.1 s.2); rw [hs.2,map_zero])

theorem bad_parameters {U : Set H} {D : H → F →L[ℂ] W} {b : ℕ}
    (lip : ∀ x ∈ U, LipschitzAt D x)
    (bound : ∀ x ∈ U, finrank ℂ H + finrank ℂ (LinearMap.ker (D x).toLinearMap) ≤ b) :
    dimH {L : F | ∃ x ∈ U, D x L = 0} ≤ ((2*b : ℕ) : ℝ≥0∞) := by
  let S := {p : H × F | p.1 ∈ U ∧ D p.1 p.2 = 0}
  have sub : {L : F | ∃ x ∈ U, D x L = 0} ⊆ Prod.snd '' S := by
    rintro L ⟨x,hx,h⟩
    exact ⟨(x,L),⟨hx,h⟩,rfl⟩
  exact (dimH_mono sub).trans
    (((ContinuousLinearMap.snd ℂ H F).lipschitz.dimH_image_le S).trans (kernel_incidence lip bound))
end SupportDimension

-- From #402251, source 25377
namespace SupportDimension
open Set Filter
open scoped Topology

theorem linear_lip {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) (x : X) :
    LipschitzAt T x := T.lipschitz.locallyLipschitz x
variable {H F : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem jet_lip {g : H → F} {u : H}
    (hl : LipschitzAt g u) (hd : LipschitzAt (fderiv ℂ g) u) :
    LipschitzAt (fun t => jetTest (g t) (fderiv ℂ g t)) u := by
  let J := jetOperator (F := F) (H := H)
  have lip := linear_lip (X := F × (H →L[ℂ] F))
    (Y := HyperRow F →L[ℂ] HyperRow (ℂ × H)) J (g u, fderiv ℂ g u)
  exact LipschitzAt.comp (f := fun t => (g t,fderiv ℂ g t)) (x := u)
    (g := J) lip (hl.pair hd)
end SupportDimension

-- From #402251, source 25647
namespace SupportDimension
open Set Filter
open scoped Topology

lemma injective_of_local_section {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {P : F → E} {x : E} (dg : DifferentiableAt ℝ g x)
    (dP : DifferentiableAt ℝ P (g x)) (ret : ∀ᶠ u in 𝓝 x, P (g u) = u) :
    Function.Injective (fderiv ℝ g x) := by
  have h : HasFDerivAt (fun v => P (g v)) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq ret
  have eq := (dP.hasFDerivAt.comp x dg.hasFDerivAt).unique h
  exact Function.LeftInverse.injective
    (show Function.LeftInverse (fderiv ℝ P (g x)) (fderiv ℝ g x) from
      fun v => DFunLike.congr_fun eq v)
variable {d : ℕ}

structure LevelPatch (F : (Fin (d+1) → ℂ) → ℂ)
    (U : Set (Fin (d+1) → ℂ)) (u : Fin (d+1) → ℂ) where
  B : Set (Fin (d+1) → ℂ)
  I : Set (Fin d → ℂ)
  p : (Fin d → ℂ) → (Fin (d+1) → ℂ)
  P : (Fin (d+1) → ℂ) →L[ℂ] (Fin d → ℂ)
  op : IsOpen B
  sub : B ⊆ U
  mem : u ∈ B
  oi : IsOpen I
  diff : DifferentiableOn ℂ p I
  hit : ∀ t ∈ I, p t ∈ B ∧ F (p t) = 0
  left : ∀ t ∈ I, P (p t) = t
  right : ∀ v ∈ B, F v = 0 → P v ∈ I ∧ p (P v) = v

theorem LevelPatch.inj {F : (Fin (d+1) → ℂ) → ℂ}
    {U : Set (Fin (d+1) → ℂ)} {u : Fin (d+1) → ℂ}
    (A : LevelPatch F U u) {t} (ht : t ∈ A.I) : Function.Injective (fderiv ℝ A.p t) := by
  apply injective_of_local_section (P := A.P)
    ((A.diff.differentiableAt (A.oi.mem_nhds ht)).restrictScalars ℝ)
    (A.P.differentiableAt.restrictScalars ℝ)
  filter_upwards [A.oi.mem_nhds ht] with v hv
  exact A.left _ hv

theorem level_patch {F : (Fin (d+1) → ℂ) → ℂ} {u : Fin (d+1) → ℂ}
    {U : Set (Fin (d+1) → ℂ)} (op : IsOpen U) (hu : u ∈ U)
    (zero : F u = 0) (smooth : ContDiffAt ℂ 1 F u) (nz : fderiv ℂ F u ≠ 0) :
    Nonempty (LevelPatch F U u) := by
  obtain ⟨P,G,_,dG,rG,lG⟩ := level_inverse smooth nz
  let T (v : Fin (d+1) → ℂ) := (P v,F v)
  obtain ⟨O,good,oo,ot⟩ := eventually_nhds_iff.mp
    (rG.and (dG.eventually (by simp)))
  have cont : ContinuousAt T u := P.continuous.continuousAt.prodMk smooth.continuousAt
  have near : ∀ᶠ v in 𝓝 u, v ∈ U ∧ G (T v) = v ∧ T v ∈ O :=
    (eventually_mem_set.mpr (op.mem_nhds hu)).and
      (lG.and (eventually_mem_set.mpr (cont (oo.mem_nhds ot))))
  obtain ⟨B,ok,ob,ub⟩ := eventually_nhds_iff.mp near
  let J (x : Fin d → ℂ) := (x,(0 : ℂ))
  let I := J ⁻¹' (O ∩ G ⁻¹' B)
  have cg : ContinuousOn G O := fun z hz => (good z hz).2.continuousAt.continuousWithinAt
  have cj : Continuous J := continuous_id.prodMk continuous_const
  have oi : IsOpen I := (cg.isOpen_inter_preimage oo ob).preimage cj
  have dj : Differentiable ℂ J := differentiable_id.prodMk (differentiable_const _)
  refine ⟨⟨B,I,G ∘ J,P,ob,fun _ hv => (ok _ hv).1,ub,oi,?_,?_,?_,?_⟩⟩
  · intro t ht
    exact (((good (J t) ht.1).2.differentiableAt one_ne_zero).comp t (dj t)).differentiableWithinAt
  · intro t ht
    exact ⟨ht.2,congrArg Prod.snd (good (J t) ht.1).1⟩
  · intro t ht
    exact congrArg Prod.fst (good (J t) ht.1).1
  intro v hv h
  have j : J (P v) = T v := by unfold J T; rw [h]
  have eq := (congrArg G j).trans (ok v hv).2.1
  exact ⟨⟨j.symm ▸ (ok v hv).2.2,show G (J (P v)) ∈ B by rw [eq]; exact hv⟩,eq⟩
end SupportDimension

-- From #402251, source 28040
namespace SupportDimension
open Set Filter Module OMA.S_wp_hodge_conjecture
open scoped ENNReal Topology
variable {n d : ℕ} {C : Set (HSpace n)}

abbrev HyperplaneRow (n : ℕ) := HyperRow (Fin (n+1) → ℂ)

def LiftChart.transverse (A : LiftChart C d) (L : HyperplaneRow n) : Prop :=
  ∀ u ∈ A.U, L (A.g u) = 0 → L.comp (fderiv ℂ A.g u) ≠ 0

theorem LiftChart.bad_dim (A : LiftChart C d) :
    dimH {L : HyperplaneRow n | ¬ A.transverse L} ≤ ((2*n : ℕ) : ℝ≥0∞) := by
  let D (u : HChartSpace d) := jetTest (A.g u) (fderiv ℂ A.g u)
  have sub : {L : HyperplaneRow n | ¬ A.transverse L} ⊆
      {L : HyperplaneRow n | ∃ u ∈ A.U, D u L = 0} := by
    intro L h
    by_contra no
    exact h (fun u hu zero van => no ⟨u,hu,(jet_zero _ _ _).mpr ⟨zero,van⟩⟩)
  refine (dimH_mono sub).trans (bad_parameters (D := D) (U := A.U) ?_ ?_)
  · intro u hu
    have l := complex_lip (complex_c1 A.lift.1 A.lift.2.1 hu)
    obtain ⟨r,hr,_,K,lip⟩ := complex_derivative_lipschitz A.lift.1 A.lift.2.1 hu
    have l' : LipschitzAt (fderiv ℂ A.g) u := ⟨K,_,Metric.closedBall_mem_nhds u hr,lip⟩
    exact jet_lip l l'
  intro u hu
  have h := augmented_injective (A.lift.2.2 u hu).1
    (A.lift.2.1.differentiableAt (A.lift.1.mem_nhds hu)) (A.inj _ hu)
  have eq := jet_kernel _ _ h
  rw [show finrank ℂ (Fin (n+1) → ℂ) = n+1 by rw [Module.finrank_pi,Fintype.card_fin]] at eq
  unfold D
  omega

def Transverse (C : Set (HSpace n)) (d : ℕ) (L : HyperplaneRow n) : Prop :=
  ∀ x ∈ C, ∃ A : LiftChart C d, x ∈ A.V ∧ A.transverse L

theorem HasCharts.bad_dim (atlas : HasCharts C d) :
    dimH {L : HyperplaneRow n | ¬ Transverse C d L} ≤ ((2*n : ℕ) : ℝ≥0∞) := by
  classical
  have local_data (x) (hx : x ∈ C) :
      ∃ (V : Set (HSpace n)) (B : Set (HyperplaneRow n)), V ∈ 𝓝[C] x ∧
        dimH B ≤ ((2*n : ℕ) : ℝ≥0∞) ∧ ∀ L ∉ B, ∀ y ∈ V,
          ∃ A : LiftChart C d, y ∈ A.V ∧ A.transverse L := by
    obtain ⟨A,m⟩ := atlas x hx
    exact ⟨A.V,_,mem_nhdsWithin_of_mem_nhds (A.op.mem_nhds m),A.bad_dim,
      fun _ good _ hy => ⟨A,hy,not_not.mp good⟩⟩
  choose! V B near low good using local_data
  obtain ⟨I,inc,ct,cov⟩ := TopologicalSpace.countable_cover_nhdsWithin near
  have sub : {L : HyperplaneRow n | ¬ Transverse C d L} ⊆ ⋃ i ∈ I, B i := by
    intro L bad
    by_contra out
    apply bad
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (cov hx)
    exact good i (inc hi) L (fun h => out (mem_iUnion₂.mpr ⟨i,hi,h⟩)) x hx'
  apply (dimH_mono sub).trans
  rw [dimH_bUnion ct]
  exact iSup₂_le fun i hi => low _ (inc hi)

theorem HasCharts.transverse_exists (atlas : HasCharts C d) :
    ∃ L : HyperplaneRow n, Transverse C d L := by
  by_contra! none
  have le := (dimH_mono (show (univ : Set (HyperplaneRow n)) ⊆
      {L : HyperplaneRow n | ¬ Transverse C d L} from fun x _ => none x)).trans atlas.bad_dim
  rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,hyper_finrank,
    Module.finrank_pi,Fintype.card_fin] at le
  have : 2*(n+1) ≤ 2*n := Nat.cast_le.mp le
  omega
end SupportDimension

-- From #402251, source 28109
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {Y : Set (HSpace n)}

def coefficients (L : HyperRow (Fin (n+1) → ℂ)) (i : Fin (n+1)) : ℂ :=
  L (Pi.single i 1)

theorem hyper_sum (L : HyperRow (Fin (n+1) → ℂ)) (z : Fin (n+1) → ℂ) :
    ∑ i, coefficients L i * z i = L z := by
  have expand : ∑ i, z i • (Pi.single i 1 : Fin (n+1) → ℂ) = z := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [Pi.single_eq_of_ne ne.symm]
    · simp
  calc
    _ = L (∑ i, z i • (Pi.single i 1 : Fin (n+1) → ℂ)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl)
    _ = _ := congrArg L expand

def equation (L : HyperRow (Fin (n+1) → ℂ)) := linearRow (coefficients L)

theorem eval_equation (L : HyperRow (Fin (n+1) → ℂ)) (z : Fin (n+1) → ℂ) :
    eval z (equation L) = L z :=
  (eval_linearRow _ _).trans (hyper_sum L z)

theorem homogeneous_equation (L : HyperRow (Fin (n+1) → ℂ)) :
    (equation L).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  exact fun i _ => (isHomogeneous_X ℂ i).C_mul _

def sectionOf (Y : Set (HSpace n)) (L : HyperRow (Fin (n+1) → ℂ)) :=
  cutSet Y (equation L)

theorem section_test {L : HyperRow (Fin (n+1) → ℂ)}
    {z : Fin (n+1) → ℂ} (hz : z ∈ coneOf Y) :
    projPt z ∈ sectionOf Y L ↔ L z = 0 := by
  rw [← eval_equation]
  exact ⟨fun h => cutSet_zero (S := Y) (homogeneous_equation L) z ⟨hz.1,h⟩,
    fun h => ⟨hz.2,z,hz.1,rfl,h⟩⟩

end SupportDimension

-- From #402251, source 28168
namespace SupportDimension
open Set OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)} {L : HyperRow (Fin (n+1) → ℂ)}

theorem LiftChart.slice_at (A : LiftChart C (d+1)) {u} (hu : u ∈ A.U)
    (zero : L (A.g u) = 0) (nz : L.comp (fderiv ℂ A.g u) ≠ 0) :
    ∃ D : LiftChart (sectionOf C L) d, projPt (A.g u) ∈ D.V := by
  let F := L ∘ A.g
  have smooth : ContDiffAt ℂ 1 F u :=
    L.contDiff.contDiffAt.comp u (complex_c1 A.lift.1 A.lift.2.1 hu)
  have ne : fderiv ℂ F u ≠ 0 := by
    have e : fderiv ℂ F u = L.comp (fderiv ℂ A.g u) :=
      (L.hasFDerivAt.comp u (A.lift.2.1.differentiableAt (A.lift.1.mem_nhds hu)).hasFDerivAt).fderiv
    exact e ▸ nz
  obtain ⟨G⟩ := level_patch A.lift.1 hu (show F u = 0 from zero) smooth ne
  let f (v) := projPt (A.g v)
  obtain ⟨W,ow,eq⟩ := A.relative_open G.op G.sub
  have through : f u ∈ W :=
    (show f u ∈ C ∩ W by rw [← eq]; exact ⟨u,G.mem,rfl⟩).2
  have gw : MapsTo G.p G.I A.U := fun t ht => G.sub (G.hit _ ht).1
  have lift : HolLiftInto (sectionOf C L) G.I (A.g ∘ G.p) := by
    refine ⟨G.oi,A.lift.2.1.comp G.diff gw,?_⟩
    intro t ht
    have cone : A.g (G.p t) ∈ coneOf C := A.lift.2.2 _ (gw ht)
    exact ⟨cone.1,(section_test cone).mpr (G.hit t ht).2⟩
  have image : (fun t => f (G.p t)) '' G.I = sectionOf C L ∩ W := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨(lift.2.2 t ht).2,?_⟩
      exact (show f (G.p t) ∈ C ∩ W by
        rw [← eq]; exact ⟨_,(G.hit t ht).1,rfl⟩).2
    rintro ⟨hx,wx⟩
    obtain ⟨v,hv,rfl⟩ := (show x ∈ f '' G.B by rw [show f '' G.B = C ∩ W from eq]; exact ⟨hx.1,wx⟩)
    have z : F v = 0 := (section_test (Y := C) (A.lift.2.2 v (G.sub hv))).mp hx
    obtain ⟨hit,back⟩ := G.right v hv z
    exact ⟨_,hit,congrArg f back⟩
  have incl : sectionOf C L ∩ W ⊆ C ∩ A.V := by
    rw [← image,← A.image]
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,gw ht,rfl⟩
  have co : ContinuousOn (G.P ∘ A.h) (sectionOf C L ∩ W) :=
    G.P.continuous.comp_continuousOn (A.cont.mono incl)
  refine ⟨⟨G.I,W,A.g ∘ G.p,G.P ∘ A.h,lift,ow,image,co,?_,?_⟩,through⟩
  · intro t ht
    change G.P (A.h (projPt (A.g (G.p t)))) = t
    rw [A.ret _ (gw ht),G.left _ ht]
  intro t ht
  have dg := ((G.diff.differentiableAt (G.oi.mem_nhds ht)).restrictScalars ℝ).hasFDerivAt
  have df := ((lift_c1 A.lift (gw ht)).differentiableAt one_ne_zero).hasFDerivAt
  change Function.Injective (fderiv ℝ (f ∘ G.p) t)
  have chain : fderiv ℝ (f ∘ G.p) t = (fderiv ℝ f (G.p t)).comp (fderiv ℝ G.p t) :=
    (df.comp t dg).fderiv
  rw [chain]
  exact (A.inj _ (gw ht)).comp (G.inj ht)
end SupportDimension

-- From #402251, source 28225
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open SupportDimension.Facts MvPolynomial
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HyperplaneRow n}

theorem Transverse.charts (good : Transverse Y (d+1) L) :
    HasCharts (sectionOf Y L) d := by
  intro x hx
  obtain ⟨A,mem,t⟩ := good _ hx.1
  obtain ⟨hu,eq⟩ := A.coordinate ⟨hx.1,mem⟩
  have zero := (section_test (L := L) (Y := Y) (A.lift.2.2 _ hu)).mp (eq.symm ▸ hx)
  obtain ⟨D,v⟩ := A.slice_at hu zero (t _ hu zero)
  exact ⟨D,eq ▸ v⟩
end SupportDimension

-- From #402251, source 28241
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}

abbrev SegreIndex (r n m : ℕ) := Fin (r+1) × Fin (n+1) ≃ Fin (m+1)
variable (e : SegreIndex r n m)

def pairIndex : SegreIndex n r m := (Equiv.prodComm _ _).trans e

def tensor (x : HomVec r) (y : HomVec n) : HomVec m :=
  fun i => x (e.symm i).1 * y (e.symm i).2

lemma tensor_apply (x : HomVec r) (y : HomVec n) (l i) :
    tensor e x y (e (l,i)) = x l * y i := by simp [tensor]

lemma tensor_ne {x : HomVec r} {y : HomVec n} (hx : x ≠ 0) (hy : y ≠ 0) :
    tensor e x y ≠ 0 := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  intro h
  apply mul_ne_zero (show x l ≠ 0 from hl) (show y i ≠ 0 from hi)
  rw [← tensor_apply e,h,Pi.zero_apply]

def traceFn (P : HSpace m) : HSpace n :=
  fun ij => ∑ k, P (e (k,ij.1),e (k,ij.2))

lemma traceFn_smooth : ContDiff ℝ ∞ (traceFn e) := by
  apply contDiff_pi.mpr
  intro ij
  exact ContDiff.sum fun k _ =>
    (ContinuousLinearMap.proj (e (k,ij.1),e (k,ij.2)) : HSpace m →L[ℝ] ℂ).contDiff

def traceMatrix : C(HSpace m,HSpace n) := ⟨traceFn e,(traceFn_smooth e).continuous⟩

lemma trace_regular : ContDiff ℝ ∞ (traceMatrix e) := traceFn_smooth e

lemma tensor_norm_sum (x : HomVec r) (y : HomVec n) (a : HomVec m)
    (h : ∀ i j, a (e (i,j)) = x i * y j) :
    (∑ k, a k * star (a k)) = (∑ i, x i * star (x i)) * (∑ j, y j * star (y j)) := by
  rw [← Equiv.sum_comp e (fun k => a k * star (a k)),Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h,star_mul']
  ring

lemma trace_point (x : HomVec r) (y : HomVec n) (a : HomVec m)
    (nx : x ≠ 0) (h : ∀ i j, a (e (i,j)) = x i * y j) :
    traceMatrix e (projPt a) = projPt y := by
  funext ij
  change (∑ i, a (e (i,ij.1)) * star (a (e (i,ij.2))) /
    (∑ k, a k * star (a k))) = y ij.1 * star (y ij.2) / (∑ j, y j * star (y j))
  have hn : (∑ i, a (e (i,ij.1)) * star (a (e (i,ij.2)))) =
      (∑ i, x i * star (x i)) * (y ij.1 * star (y ij.2)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [h,h,star_mul']
    ring
  rw [← Finset.sum_div,hn,tensor_norm_sum e x y a h,mul_div_mul_left _ _ (normSum_ne_zero' nx)]

lemma trace_inj (A : LiftChart X a) (f : HSpace m → HSpace r)
    (reg : ContDiff ℝ ∞ f) (T : HChartSpace q →L[ℂ] HChartSpace a)
    {g : HChartSpace q → HSpace m} {w} (hw : T w ∈ A.U) (dg : DifferentiableAt ℝ g w)
    (hg : (f ∘ g) =ᶠ[𝓝 w] ((fun t => projPt (A.g t)) ∘ T))
    {v u} (h : fderiv ℝ g w v = fderiv ℝ g w u) : T v = T u := by
  have dT := (T.hasFDerivAt (x := w)).restrictScalars ℝ
  have eq := hg.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp w (reg.differentiable (by simp) _) dg,
      fderiv_comp w ((A.smooth hw).differentiableAt (by simp)) dT.differentiableAt,
      dT.fderiv] at eq
  apply A.inj _ hw
  exact (DFunLike.congr_fun eq v).symm.trans
    ((congrArg (fderiv ℝ f (g w)) h).trans (DFunLike.congr_fun eq u))
end SmallHodge.Padding

-- From #402251, source 28322
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}

abbrev PR (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ
abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
abbrev Fn (n : ℕ) := Vec n → ℂ

def evaluate (n : ℕ) : PR n →+* Fn n where
  toFun p z := MvPolynomial.eval z p
  map_zero' := funext fun z => map_zero (MvPolynomial.eval z)
  map_one' := funext fun z => map_one (MvPolynomial.eval z)
  map_add' _ _ := funext fun z => map_add (MvPolynomial.eval z) _ _
  map_mul' _ _ := funext fun z => map_mul (MvPolynomial.eval z) _ _

scoped instance evalAlg (n : ℕ) : Algebra (PR n) (Fn n) := (evaluate n).toAlgebra

lemma smul_val (p : PR n) (f : Fn n) (z : Vec n) :
    (p • f) z = MvPolynomial.eval z p * f z := rfl

lemma smul_C (c : ℂ) (f : Fn n) : (MvPolynomial.C c : PR n) • f = c • f := by
  funext z
  rw [smul_val,MvPolynomial.eval_C]
  rfl
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}

lemma smul_cone (h : z ∈ coneOf S) {a : ℂ} (na : a ≠ 0) :
    a • z ∈ coneOf S :=
  ⟨smul_ne_zero na h.1,by rw [projPt_smul _ na]; exact h.2⟩

lemma cone_scale {a : ℂ} (na : a ≠ 0) : a • z ∈ coneOf S ↔ z ∈ coneOf S :=
  ⟨fun h => by simpa only [inv_smul_smul₀ na] using smul_cone h (inv_ne_zero na),
   fun h => smul_cone h na⟩

structure Section (S : Set (HSpace n)) (m : ℕ) (f : Fn n) : Prop where
  off : ∀ z, z ∉ coneOf S → f z = 0
  scale : ∀ a : ℂ, a ≠ 0 → ∀ z, f (a • z) = a^m * f z
  hol : ∀ {k : ℕ} {U : Set (HChartSpace k)} {u : HChartSpace k → Vec n},
    HolLiftInto S U u → DifferentiableOn ℂ (f ∘ u) U

def space (S : Set (HSpace n)) (m : ℕ) : Submodule ℂ (Fn n) where
  carrier := {f | Section S m f}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ _ => (mul_zero _).symm,
    fun _ => differentiableOn_const _⟩
  add_mem' := by
    intro f g hf hg
    change Section S m f at hf
    change Section S m g at hg
    refine ⟨fun z h => by rw [Pi.add_apply,hf.off _ h,hg.off _ h,zero_add],?_,
      fun h => (hf.hol h).add (hg.hol h)⟩
    intro a ha z
    rw [Pi.add_apply,Pi.add_apply,hf.scale _ ha,hg.scale _ ha,mul_add]
  smul_mem' := by
    intro c f hf
    change Section S m f at hf
    refine ⟨fun z h => by rw [Pi.smul_apply,hf.off _ h,smul_zero],?_,
      fun h => (hf.hol h).const_smul c⟩
    intro a ha z
    simp only [Pi.smul_apply,smul_eq_mul,hf.scale a ha]
    ring

lemma Section.poly {p : PR n} (h : Section S m f) (hp : p.IsHomogeneous j) :
    Section S (j+m) (p • f) := by
  refine ⟨fun z hz => by rw [smul_val,h.off z hz,mul_zero],?_,?_⟩
  · intro a ha z
    rw [smul_val,smul_val,Facts.eval_smul hp,h.scale a ha,pow_add]
    ring
  intro k U u hu
  exact (differentiable_eval hu.2.1 p).mul (h.hol hu)

lemma Section.mul (h : Section S m f) (q : Section S j g) : Section S (m+j) (f*g) := by
  refine ⟨fun z hz => by rw [Pi.mul_apply,h.off z hz,zero_mul],?_,fun u => (h.hol u).mul (q.hol u)⟩
  intro a ha z
  rw [Pi.mul_apply,Pi.mul_apply,h.scale a ha,q.scale a ha,pow_add]
  ring
end SmallHodge.Chow

-- From #402251, source 28401
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
open scoped Classical

def cut (S : Set (HSpace n)) : Fn n →ₗ[PR n] Fn n where
  toFun f := Set.indicator (coneOf S) f
  map_add' f g := by
    funext z
    by_cases h : z ∈ coneOf S <;> simp [h]
  map_smul' p f := by
    funext z
    by_cases h : z ∈ coneOf S <;> simp [h,smul_val]

lemma cut_mem (f : Fn n) (h : z ∈ coneOf S) : cut S f z = f z := indicator_of_mem h f

lemma cut_off (f : Fn n) (h : z ∉ coneOf S) : cut S f z = 0 := indicator_of_notMem h f

lemma cut_eq : cut S f = cut S g ↔ EqOn f g (coneOf S) := by
  refine ⟨fun e z h => (cut_mem f h).symm.trans ((congrFun e z).trans (cut_mem g h)),?_⟩
  intro h
  funext z
  by_cases hz : z ∈ coneOf S
  · rw [cut_mem _ hz,cut_mem _ hz,h hz]
  rw [cut_off _ hz,cut_off _ hz]

lemma cut_scale {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z ∈ coneOf S, f (a • z) = a^m * f z) :
    ∀ z, cut S f (a • z) = a^m * cut S f z := by
  intro z
  by_cases hz : z ∈ coneOf S
  · rw [cut_mem _ hz,cut_mem _ (smul_cone hz ha),h _ hz]
  rw [cut_off _ hz,cut_off _ (mt (cone_scale ha).mp hz),mul_zero]

lemma cut_hol {U : Set (HChartSpace k)} {u : HChartSpace k → Vec n}
    (h : HolLiftInto S U u) (hd : DifferentiableOn ℂ (f ∘ u) U) :
    DifferentiableOn ℂ ((cut S f) ∘ u) U :=
  hd.congr fun x hx => cut_mem f (h.2.2 _ hx)

lemma lift_incl {U : Set (HChartSpace k)} {u : HChartSpace k → Vec n}
    (inc : D ⊆ S) (h : HolLiftInto D U u) : HolLiftInto S U u :=
  ⟨h.1,h.2.1,fun x hx => ⟨(h.2.2 _ hx).1,inc (h.2.2 _ hx).2⟩⟩

lemma Section.restrict (h : Section S m f) (inc : D ⊆ S) :
    Section D m (cut D f) :=
  ⟨fun _ => cut_off _,fun a ha => cut_scale ha (fun z _ => h.scale a ha z),
   fun u => cut_hol u (h.hol (lift_incl inc u))⟩

def allSections (S : Set (HSpace n)) := {f | ∃ m, Section S m f}

def spanSections (S : Set (HSpace n)) : Submodule (PR n) (Fn n) :=
  Submodule.span (PR n) (allSections S)

lemma Section.mem (h : Section S m f) : f ∈ spanSections S := Submodule.subset_span ⟨m,h⟩
end SmallHodge.Chow

-- From #402251, source 28460
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
open Module MvPolynomial

def dilation (n : ℕ) : Module.End ℂ (Fn n) where
  toFun f z := f ((2 : ℂ) • z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def others (n m : ℕ) : Submodule ℂ (Fn n) :=
  ⨆ (a : ℂ) (_ : a ≠ 2^m), (dilation n).eigenspace a

lemma Section.eigen (h : Section S m f) :
    f ∈ (dilation n).eigenspace ((2 : ℂ)^m) :=
  Module.End.mem_eigenspace_iff.mpr (funext (h.scale 2 (by norm_num)))

lemma Section.other (h : Section S j f) (ne : j ≠ m) : f ∈ others n m := by
  have neq : (2 : ℂ)^j ≠ 2^m := by
    intro e
    have p : (2 : ℕ)^j = 2^m := by exact_mod_cast e
    exact ne ((pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective p)
  exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem neq h.eigen)

lemma Section.zero_of_other (h : Section S m f) (a : f ∈ others n m) : f = 0 :=
  Submodule.disjoint_def.mp ((dilation n).eigenspaces_iSupIndep ((2 : ℂ)^m)) f h.eigen a
variable {N : Submodule (PR n) (Fn n)}

def LiftAt (S D : Set (HSpace n)) (m : ℕ) (N : Submodule (PR n) (Fn n)) (f : Fn n) : Prop :=
  ∃ b ∈ N, Section S m b ∧ cut D (f-b) ∈ others n m

lemma lift_zero (S D : Set (HSpace n)) (m : ℕ) (N : Submodule (PR n) (Fn n)) :
    LiftAt S D m N 0 := ⟨0,N.zero_mem,(space S m).zero_mem,by simp⟩

lemma LiftAt.add (h : LiftAt S D m N f) (q : LiftAt S D m N g) :
    LiftAt S D m N (f+g) := by
  obtain ⟨b,hb,sb,eb⟩ := h
  obtain ⟨c,hc,sc,ec⟩ := q
  refine ⟨b+c,N.add_mem hb hc,(space S m).add_mem sb sc,?_⟩
  rw [add_sub_add_comm,map_add]
  exact (others n m).add_mem eb ec

lemma lift_single (sub : D ⊆ S) (h : Section S j f) (a : f ∈ N) : LiftAt S D m N f := by
  by_cases e : j = m
  · subst j
    exact ⟨f,a,h,by simp⟩
  exact ⟨0,N.zero_mem,(space S m).zero_mem,by rw [sub_zero]; exact (h.restrict sub).other e⟩

lemma lift_multiple (sub : D ⊆ S) (h : Section S j f) (a : f ∈ N) (p : PR n) :
    LiftAt S D m N (p • f) := by
  suffices ∀ I : Finset ℕ, LiftAt S D m N ((∑ i ∈ I, homogeneousComponent i p) • f) by
    simpa only [sum_homogeneousComponent] using this (Finset.range (p.totalDegree+1))
  intro I
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty,zero_smul]; exact lift_zero _ _ _ _
  | @insert i J ne ih =>
    rw [Finset.sum_insert ne,add_smul]
    exact (lift_single sub (h.poly (homogeneousComponent_isHomogeneous _ _))
      (N.smul_mem _ a)).add ih

theorem homogeneous_lift {U : Set (Fn n)} (sub : D ⊆ S) (hu : U ⊆ allSections S)
    (h : f ∈ Submodule.span (PR n) U) (goal : Section D m (cut D f)) :
    ∃ b ∈ Submodule.span (PR n) U, Section S m b ∧ cut D f = cut D b := by
  let N := Submodule.span (PR n) U
  have gen : ∀ p : PR n, LiftAt S D m N (p • f) := by
    clear goal
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,hj⟩ := hu hx
      exact lift_multiple sub hj (Submodule.subset_span hx)
    | zero => intro p; rw [smul_zero]; exact lift_zero _ _ _ _
    | add x y _ _ a b => intro p; rw [smul_add]; exact (a p).add (b p)
    | smul c x _ a => intro p; rw [smul_smul]; exact a _
  have u := gen 1
  rw [one_smul] at u
  obtain ⟨b,hb,sb,e⟩ := u
  rw [map_sub] at e
  have a : Section D m (cut D f - cut D b) := (space D m).sub_mem goal (sb.restrict sub)
  exact ⟨b,hb,sb,sub_eq_zero.mp (a.zero_of_other e)⟩
end SmallHodge.Chow

-- From #402251, source 28544
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
open MvPolynomial
variable {r : ℕ} {S : Set (HSpace n)} {w : Vec n} {D : Set (HSpace r)} {f g : Fn r}

structure Collapse (S : Set (HSpace n)) (w : Vec n) (r : ℕ) where
  y : Vec n → Vec r
  coord : Fin (r+1) → PR n
  hom : ∀ i, (coord i).IsHomogeneous 2
  value : ∀ z i, eval z (coord i) = y z i
  zero : y w = 0

namespace Collapse
variable (A : Collapse S w r)

def Seen (D : Set (HSpace r)) (k : ℕ) (f : Fn r) : Prop :=
  ∃ b : Fn r, Section D k b ∧ f - b ∈ others r k ∧
    ∃ p : PR n, p.IsHomogeneous (2*k) ∧ eval w p = 0 ∧
      ∀ z ∈ coneOf S, eval z p = b (A.y z)

lemma seen_zero (D : Set (HSpace r)) (k : ℕ) : A.Seen D k 0 :=
  ⟨0,(space D k).zero_mem,by simp,0,isHomogeneous_zero _ _ _,
    map_zero _,fun _ _ => map_zero _⟩

lemma seen_add (h : A.Seen D k f) (q : A.Seen D k g) : A.Seen D k (f+g) := by
  obtain ⟨a,ha,hb,p,hp,wp,ep⟩ := h
  obtain ⟨b,sa,sb,q,hq,wq,eq⟩ := q
  refine ⟨a+b,(space D k).add_mem ha sa,?_,p+q,hp.add hq,?_,?_⟩
  · rw [add_sub_add_comm]
    exact add_mem hb sb
  · rw [map_add,wp,wq,zero_add]
  intro z hz
  rw [map_add,ep _ hz,eq _ hz,Pi.add_apply]

lemma seen_degree (h : Section D m f) (e : m = k →
    ∃ p : PR n, p.IsHomogeneous (2*k) ∧ eval w p = 0 ∧
      ∀ z ∈ coneOf S, eval z p = f (A.y z)) : A.Seen D k f := by
  by_cases eq : m = k
  · exact ⟨f,eq ▸ h,by simp,e eq⟩
  exact ⟨0,(space D k).zero_mem,by rw [sub_zero]; exact h.other eq,0,
    isHomogeneous_zero _ _ _,map_zero _,fun _ _ => map_zero _⟩

theorem seen_poly (q : PR r) (h : Section D m f) (p : PR n) (hp : p.IsHomogeneous (2*m))
    (wp : m = k → eval w p = 0) (ep : ∀ z ∈ coneOf S, eval z p = f (A.y z)) :
    A.Seen D k (q • f) := by
  induction q using MvPolynomial.induction_on generalizing m f p with
  | C c =>
    rw [smul_C]
    apply A.seen_degree (show Section D m (c • f) from (space D m).smul_mem c h)
    intro e
    refine ⟨C c * p,by rw [← e]; exact hp.C_mul c,?_,?_⟩
    · rw [map_mul,wp e,mul_zero]
    intro z hz
    rw [map_mul,eval_C,ep _ hz]
    rfl
  | add a b ia ib =>
    rw [add_smul]
    exact A.seen_add (ia h p hp wp ep) (ib h p hp wp ep)
  | mul_X q i ih =>
    rw [mul_smul]
    apply ih (h.poly (isHomogeneous_X ℂ i)) (A.coord i * p)
    · rw [mul_add,mul_one]
      exact (A.hom i).mul hp
    · intro _
      rw [map_mul,A.value,A.zero,Pi.zero_apply,zero_mul]
    intro z hz
    rw [map_mul,A.value,ep _ hz,smul_val,eval_X]
end Collapse
end SmallHodge.Chow

-- From #402251, source 28617
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
open Metric

structure Ball (S : Set (HSpace n)) (d : ℕ) where
  A : LiftChart S d
  y : HChartSpace d
  r : ℝ
  pos : 0 < r
  sub : closedBall y r ⊆ A.U
  W : Set (HSpace n)
  op : IsOpen W
  image : (fun u => projPt (A.g u)) '' ball y r = S ∩ W

lemma small_ball (h : HasCharts S d) (x : ↥S) : ∃ B : Ball S d, x.val ∈ B.W := by
  obtain ⟨A,mem⟩ := h x.val x.property
  obtain ⟨hu,eq⟩ := A.coordinate ⟨x.property,mem⟩
  obtain ⟨r,pos,sub⟩ := nhds_basis_closedBall.mem_iff.mp (A.lift.1.mem_nhds hu)
  obtain ⟨W,op,e⟩ := A.relative_open (isOpen_ball (x := A.h x.val) (ε := r))
    (ball_subset_closedBall.trans sub)
  have hx : x.val ∈ S ∩ W := by rw [← e]; exact ⟨_,mem_ball_self pos,eq⟩
  exact ⟨⟨A,_,r,pos,sub,W,op,e⟩,hx.2⟩

structure Balls (S : Set (HSpace n)) (d : ℕ) where
  I : Type
  finite : Finite I
  B : I → Ball S d
  cover : ∀ x ∈ S, ∃ i, x ∈ (B i).W

theorem cover_balls (h : HasCharts S d) (comp : IsCompact S) : Nonempty (Balls S d) := by
  choose B hb using small_ball h
  obtain ⟨t,cov⟩ := comp.elim_finite_subcover (fun x => (B x).W) (fun x => (B x).op)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hb _⟩)
  refine ⟨⟨↥t,inferInstance,fun i => B i.val,?_⟩⟩
  intro x hx
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (cov hx)
  exact ⟨⟨i,hi⟩,mem⟩
variable (P : Balls S d)

lemma Section.same (h : Section S 0 f) {w} (hz : z ≠ 0) (hw : w ≠ 0)
    (e : projPt z = projPt w) : f z = f w := by
  obtain ⟨c,nc,rfl⟩ := Facts.exists_smul_of_projPt_eq hz hw e
  rw [h.scale c nc,pow_zero,one_mul]

lemma Balls.in_chart (hz : z ∈ coneOf S) :
    ∃ i, ∃ u ∈ ball (P.B i).y (P.B i).r, projPt ((P.B i).A.g u) = projPt z := by
  obtain ⟨i,mem⟩ := P.cover _ hz.2
  exact ⟨i,show projPt z ∈ (fun u => projPt ((P.B i).A.g u)) '' ball (P.B i).y (P.B i).r
    by rw [(P.B i).image]; exact ⟨hz.2,mem⟩⟩
include P in
theorem Balls.compact_values (h : Section S 0 f) : IsCompact (f '' coneOf S) := by
  let _ := P.finite
  have eq : f '' coneOf S = ⋃ i, (f ∘ (P.B i).A.g) '' closedBall (P.B i).y (P.B i).r := by
    ext a
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨i,u,hu,e⟩ := P.in_chart hz
      have b := ball_subset_closedBall hu
      exact mem_iUnion.mpr ⟨i,u,b,h.same ((P.B i).A.lift.2.2 u ((P.B i).sub b)).1 hz.1 e⟩
    intro ha
    obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp ha
    exact ⟨_,(P.B i).A.lift.2.2 u ((P.B i).sub hu),rfl⟩
  rw [eq]
  exact isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn
    ((h.hol (P.B i).A.lift).continuousOn.mono (P.B i).sub)
end SmallHodge.Chow

-- From #402251, source 28688
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
open Metric
variable (P : Balls S d)

def Balls.sample : space S 0 →ₗ[ℂ] (P.I → ℂ) where
  toFun f i := f.val ((P.B i).A.g (P.B i).y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Balls.sample_injective : Function.Injective P.sample := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a zero
  let f := a.val
  have h : Section S 0 f := a.property
  apply Subtype.ext
  funext z
  change f z = 0
  by_cases hz : z ∈ coneOf S
  · obtain ⟨v,⟨w,hw,rfl⟩,mx⟩ := (P.compact_values h).exists_isMaxOn
      ⟨_,z,hz,rfl⟩ continuous_norm.continuousOn
    obtain ⟨i,u,hu,e⟩ := P.in_chart hw
    let B := P.B i
    have inc : ball B.y B.r ⊆ B.A.U := ball_subset_closedBall.trans B.sub
    have eu : (f ∘ B.A.g) u = f w :=
      h.same (B.A.lift.2.2 u (inc hu)).1 hw.1 e
    have high : IsMaxOn (norm ∘ (f ∘ B.A.g)) (ball B.y B.r) u := by
      intro y hy
      simp only [Function.comp_apply]
      rw [show f (B.A.g u) = f w from eu]
      exact mx ⟨B.A.g y,B.A.lift.2.2 _ (inc hy),rfl⟩
    have abs := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (convex_ball B.y B.r).isPreconnected isOpen_ball
      ((h.hol B.A.lift).mono inc) hu high (mem_ball_self B.pos)
    change ‖f (B.A.g B.y)‖ = ‖f (B.A.g u)‖ at abs
    have vanish : f (B.A.g B.y) = 0 := congrFun zero i
    rw [vanish,norm_zero,show f (B.A.g u) = f w from eu] at abs
    exact norm_le_zero_iff.mp ((show ‖f z‖ ≤ ‖f w‖ from mx ⟨z,hz,rfl⟩).trans_eq abs.symm)
  exact h.off z hz

theorem zero_fg (h : HasCharts S d) (comp : IsCompact S) :
    (Submodule.span (PR n) (↑(space S 0) : Set (Fn n))).FG := by
  obtain ⟨B⟩ := cover_balls h comp
  let _ := B.finite
  have fin : FiniteDimensional ℂ (space S 0) :=
    FiniteDimensional.of_injective B.sample B.sample_injective
  obtain ⟨U,fU,e⟩ := Submodule.fg_def.mp (Submodule.FG.of_finite (N := space S 0))
  refine Submodule.fg_def.mpr ⟨U,fU,?_⟩
  apply le_antisymm
  · exact Submodule.span_mono (fun _ hu => e ▸ Submodule.subset_span hu)
  apply Submodule.span_le.mpr
  intro a ha
  have hx : a ∈ Submodule.span ℂ U := e.symm ▸ (show a ∈ space S 0 from ha)
  clear ha
  induction hx using Submodule.span_induction with
  | mem a h => exact Submodule.subset_span h
  | zero => exact zero_mem _
  | add a b _ _ x y => exact add_mem x y
  | smul c x _ ih =>
    rw [← smul_C]
    exact Submodule.smul_mem _ _ ih
end SmallHodge.Chow

-- From #402251, source 28755
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
variable {L : HyperplaneRow n} {u : HChartSpace k → Vec n} {U : Set (HChartSpace k)}
    {x : HChartSpace k}

lemma nonzero_on_points (t : Transverse S 0 L) (hz : z ∈ coneOf S) : L z ≠ 0 := by
  obtain ⟨A,mem,tr⟩ := t _ hz.2
  obtain ⟨hu,eu⟩ := A.coordinate ⟨hz.2,mem⟩
  obtain ⟨a,na,e⟩ := Facts.exists_smul_of_projPt_eq hz.1 (A.lift.2.2 _ hu).1 eu.symm
  intro h
  rw [e,map_smul,smul_eq_mul] at h
  apply tr _ hu ((mul_eq_zero.mp h).resolve_left na)
  ext v
  rw [Subsingleton.elim v 0,map_zero,map_zero]

lemma point_divide (t : Transverse S 0 L) (h : Section S (m+1) f) :
    ∃ g, Section S m g ∧ equation L • g = f := by
  let g (w : Vec n) := f w / L w
  refine ⟨g,⟨fun w hw => by simp [g,h.off w hw],?_,?_⟩,?_⟩
  · intro a ha w
    simp only [g,h.scale a ha,map_smul,smul_eq_mul,pow_succ]
    by_cases e : L w = 0
    · simp [e]
    field_simp
  · intro k U u hu
    have dl := L.differentiable.comp_differentiableOn hu.2.1
    have nz (v) (hv : v ∈ U) : (L ∘ u) v ≠ 0 := nonzero_on_points t (hu.2.2 _ hv)
    simp only [Function.comp_def,g,div_eq_mul_inv]
    exact (h.hol hu).mul (dl.inv nz)
  funext w
  rw [smul_val,eval_equation]
  by_cases hw : w ∈ coneOf S
  · exact mul_div_cancel₀ _ (nonzero_on_points t hw)
  simp [g,h.off w hw]

lemma points_fg (ch : HasCharts S 0) (comp : IsCompact S) : (spanSections S).FG := by
  obtain ⟨L,t⟩ := ch.transverse_exists
  let N := Submodule.span (PR n) (↑(space S 0) : Set (Fn n))
  suffices spanSections S = N from this.symm ▸ zero_fg ch comp
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨m,h⟩
    change f ∈ N
    induction m generalizing f with
    | zero => exact Submodule.subset_span h
    | succ m ih =>
      obtain ⟨g,hg,rfl⟩ := point_divide t h
      exact N.smul_mem _ (ih hg)
  exact Submodule.span_mono fun _ hf => ⟨0,hf⟩

lemma compact_cut (L : HyperplaneRow n) (comp : IsCompact S) : IsCompact (sectionOf S L) := by
  let H := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x ∧ MvPolynomial.eval z (equation L) = 0}
  have alg : ProjAlg n H := by
    refine ⟨{equation L},?_,?_⟩
    · rintro p hp
      obtain rfl := Set.mem_singleton_iff.mp hp
      exact ⟨1,homogeneous_equation L⟩
    intro x
    simp [H]
  exact comp.inter_right (SmallNerve.isCompact_of_projAlg alg).isClosed
end SmallHodge.Chow

-- From #402251, source 28821
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
variable {L : HyperplaneRow n} {u : HChartSpace k → Vec n} {U : Set (HChartSpace k)}
    {x : HChartSpace k}

def Along (S : Set (HSpace n)) (f : Fn n) (z : Vec n) : Prop :=
  ∀ {k : ℕ} {U : Set (HChartSpace k)} {u : HChartSpace k → Vec n}
    {x : HChartSpace k}, HolLiftInto S U u → x ∈ U → u x = z →
      DifferentiableAt ℂ (f ∘ u) x

lemma lift_scale (h : HolLiftInto S U u) {a : ℂ} (na : a ≠ 0) :
    HolLiftInto S U (fun t => a • u t) :=
  ⟨h.1,h.2.1.const_smul a,fun t ht => smul_cone (h.2.2 t ht) na⟩

lemma cancel (t : Transverse S d L) (hz : z ∈ coneOf S)
    (hf : Along S f z) (hg : Along S g z)
    (eq : ∀ᶠ w in 𝓝 z, w ∈ coneOf S → L w * f w = L w * g w) :
    f z = g z := by
  obtain ⟨A,mem,tr⟩ := t _ hz.2
  obtain ⟨hu,eu⟩ := A.coordinate ⟨hz.2,mem⟩
  obtain ⟨a,na,e⟩ := Facts.exists_smul_of_projPt_eq hz.1 (A.lift.2.2 _ hu).1 eu.symm
  let h := lift_scale A.lift na
  let v (x) := a • A.g x
  let y := A.h (projPt z)
  have lim : Tendsto v (𝓝 y) (𝓝 z) := by
    conv_rhs => rw [e]
    exact h.2.1.continuousOn.continuousAt (h.1.mem_nhds hu)
  by_contra miss
  have fun_ne {F G : HChartSpace d → ℂ} (cf : ContinuousAt F y) (cg : ContinuousAt G y)
      (ne : F y ≠ G y) : ∀ᶠ x in 𝓝 y, F x ≠ G x := by
    simpa only [Pi.sub_apply,ne_eq,sub_eq_zero] using
      (cf.sub cg).eventually_ne (sub_ne_zero.mpr ne)
  have no : ∀ᶠ x in 𝓝 y, f (v x) ≠ g (v x) :=
    fun_ne (hf h hu e.symm).continuousAt (hg h hu e.symm).continuousAt
      (show f (v y) ≠ g (v y) by rw [show v y = z from e.symm]; exact miss)
  have zero : ∀ᶠ x in 𝓝 y, L (A.g x) = 0 := by
    filter_upwards [lim.eventually eq,h.1.mem_nhds hu,no] with x he hx hn
    have p : L (a • A.g x) = 0 := by
      by_contra ne
      exact hn (mul_left_cancel₀ ne (he (h.2.2 _ hx)))
    rw [map_smul,smul_eq_mul] at p
    exact (mul_eq_zero.mp p).resolve_left na
  apply tr y hu zero.self_of_nhds
  have left := L.hasFDerivAt.comp y (A.lift.2.1.differentiableAt (A.lift.1.mem_nhds hu)).hasFDerivAt
  have right : HasFDerivAt (L ∘ A.g) (0 : HChartSpace d →L[ℂ] ℂ) y :=
    (hasFDerivAt_const _ _).congr_of_eventuallyEq zero
  exact left.unique right
end SmallHodge.Chow

-- From #402251, source 28874
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
variable {L : HyperplaneRow n} {u : HChartSpace k → Vec n} {U : Set (HChartSpace k)}
    {x : HChartSpace k}

def par (A : LiftChart S d) (z : Vec n) := A.h (projPt z)

lemma par_lim (A : LiftChart S d) (hz : z ∈ coneOf S) (mem : projPt z ∈ A.V) :
    Tendsto (par A) (𝓝[coneOf S] z) (𝓝 (par A z)) := by
  have l : Tendsto projPt (𝓝[coneOf S] z) (𝓝 (projPt z)) :=
    (proj_smooth hz.1).continuousAt.continuousWithinAt
  have t : Tendsto projPt (𝓝[coneOf S] z) (𝓝[S ∩ A.V] (projPt z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨l,?_⟩
    filter_upwards [self_mem_nhdsWithin,l.eventually (A.op.eventually_mem mem)] with w hw h
    exact ⟨hw.2,h⟩
  exact (A.cont _ ⟨hz.2,mem⟩).tendsto.comp t

def rescale (A : LiftChart S d) (i : Fin (n+1)) (m : ℕ) (q : HChartSpace d → ℂ) (z : Vec n) :=
  (z i / A.g (par A z) i)^m * q (par A z)

lemma rescale_along (A : LiftChart S d) {i : Fin (n+1)} {q : HChartSpace d → ℂ}
    (m : ℕ) (hz : z ∈ coneOf S) (hw : projPt z ∈ A.V)
    (hi : A.g (par A z) i ≠ 0) (dq : DifferentiableAt ℂ q (par A z)) :
    Along S (rescale A i m q) z := by
  intro k U u x h hx eq
  subst z
  have dp := A.transition h hx hw
  have du := h.2.1.differentiableAt (h.1.mem_nhds hx)
  have hu := (A.coordinate ⟨hz.2,hw⟩).1
  have da := A.lift.2.1.differentiableAt (A.lift.1.mem_nhds hu)
  have b := (differentiableAt_pi.mp da i).comp x dp
  change DifferentiableAt ℂ (fun t => A.g (A.h (projPt (u t))) i) x at b
  have c : DifferentiableAt ℂ (fun t => u t i / A.g (par A (u t)) i) x := by
    simp only [div_eq_mul_inv]
    exact (differentiableAt_pi.mp du i).mul (b.inv hi)
  have bq := dq.comp x dp
  exact (c.pow m).mul bq

lemma rescale_mul (A : LiftChart S d) {i : Fin (n+1)} {q : HChartSpace d → ℂ}
    (h : Section S (m+1) f) (hz : z ∈ coneOf S) (hw : projPt z ∈ A.V)
    (hi : A.g (par A z) i ≠ 0)
    (e : L (A.g (par A z)) * q (par A z) = f (A.g (par A z))) :
    L z * rescale A i m q z = f z := by
  obtain ⟨hu,eq⟩ := A.coordinate ⟨hz.2,hw⟩
  obtain ⟨c,nc,ec⟩ := Facts.exists_smul_of_projPt_eq hz.1 (A.lift.2.2 _ hu).1 eq.symm
  have r : z i / A.g (par A z) i = c := (div_eq_iff hi).mpr (congrFun ec i)
  have x : f z = c^(m+1) * f (A.g (par A z)) := (congrArg f ec).trans (h.scale c nc _)
  have y : L z = c * L (A.g (par A z)) := (congrArg L ec).trans (map_smul L c _)
  rw [rescale,r,x,y,← e,pow_succ]
  ring
end SmallHodge.Chow

-- From #402251, source 28930
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
variable {L : HyperplaneRow n} {u : HChartSpace k → Vec n} {U : Set (HChartSpace k)}
    {x : HChartSpace k}

def DividesAt (S : Set (HSpace n)) (L : HyperplaneRow n) (f g : Fn n) (z : Vec n) : Prop :=
  ∀ᶠ w in 𝓝[coneOf S] z, Along S g w ∧ L w * g w = f w

lemma DividesAt.value (h : DividesAt S L f g z) (hz : z ∈ coneOf S) :
    Along S g z ∧ L z * g z = f z := h.self_of_nhdsWithin hz

lemma DividesAt.unique {b : Fn n} (h : DividesAt S L f g z) (p : DividesAt S L f b z)
    (t : Transverse S d L) (hz : z ∈ coneOf S) : g z = b z := by
  apply cancel t hz (h.value hz).1 (p.value hz).1
  exact eventually_nhdsWithin_iff.mp ((h.and p).mono fun _ a => a.1.2.trans a.2.2.symm)

theorem local_divide (t : Transverse S (d+1) L) (h : Section S (m+1) f)
    (van : ∀ w ∈ coneOf S, L w = 0 → f w = 0) (hz : z ∈ coneOf S) :
    ∃ g, DividesAt S L f g z := by
  obtain ⟨A,mem,tr⟩ := t _ hz.2
  have hu : par A z ∈ A.U := (A.coordinate ⟨hz.2,mem⟩).1
  have du (y) (hy : y ∈ A.U) :=
    A.lift.2.1.differentiableAt (A.lift.1.mem_nhds hy)
  have σ (y) (hy : y ∈ A.U) : DifferentiableAt ℂ (L ∘ A.g) y :=
    L.differentiableAt.comp y (du y hy)
  have reg (zero : (L ∘ A.g) (par A z) = 0) :
      ContDiffAt ℂ 1 (L ∘ A.g) (par A z) ∧ fderiv ℂ (L ∘ A.g) (par A z) ≠ 0 := by
    refine ⟨L.contDiff.contDiffAt.comp _ (complex_c1 A.lift.1 A.lift.2.1 hu),?_⟩
    rw [(L.hasFDerivAt.comp _ (du _ hu).hasFDerivAt).fderiv]
    exact tr _ hu zero
  obtain ⟨q,hq⟩ := transverse_division (f := f ∘ A.g) A.lift.1 hu σ reg
    (fun _ hy => (h.hol A.lift).differentiableAt (A.lift.1.mem_nhds hy))
    (fun _ hy => van _ (A.lift.2.2 _ hy))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (A.lift.2.2 _ hu).1
  have near : ∀ᶠ v in 𝓝 (par A z), A.g v i ≠ 0 :=
    (differentiableAt_pi.mp (du _ hu) i).continuousAt.eventually_ne hi
  have lp := par_lim A hz mem
  have lv : ∀ᶠ w in 𝓝[coneOf S] z, projPt w ∈ A.V :=
    (proj_smooth hz.1).continuousAt.continuousWithinAt.tendsto.eventually (A.op.eventually_mem mem)
  refine ⟨rescale A i m q,?_⟩
  unfold DividesAt
  filter_upwards [self_mem_nhdsWithin,lv,lp.eventually hq,lp.eventually near] with w hw hv e ne
  exact ⟨rescale_along A m hw hv ne e.1,rescale_mul A h hw hv ne e.2⟩
end SmallHodge.Chow

-- From #402251, source 28979
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
variable {L : HyperplaneRow n} {u : HChartSpace k → Vec n} {U : Set (HChartSpace k)}
    {x : HChartSpace k}

theorem patch (t : Transverse S d L)
    (data : ∀ z ∈ coneOf S, ∃ g, DividesAt S L f g z) :
    ∃ b : Fn n, ∀ z ∈ coneOf S, Along S b z ∧ L z * b z = f z := by
  have all (z) : ∃ g, z ∈ coneOf S → DividesAt S L f g z := by
    by_cases hz : z ∈ coneOf S
    · obtain ⟨g,hg⟩ := data z hz
      exact ⟨g,fun _ => hg⟩
    exact ⟨0,fun h => (hz h).elim⟩
  choose G hG using all
  let b (z) := G z z
  refine ⟨b,fun z hz => ⟨?_,((hG z hz).value hz).2⟩⟩
  intro k U u x h hx eq
  have near : ∀ᶠ w in 𝓝[coneOf S] z, DividesAt S L f (G z) w :=
    eventually_eventually_nhdsWithin.mpr (hG z hz)
  have lim : Tendsto u (𝓝 x) (𝓝 z) :=
    eq ▸ (h.2.1.continuousOn.continuousAt (h.1.mem_nhds hx))
  apply (((hG z hz).value hz).1 h hx eq).congr_of_eventuallyEq
  filter_upwards [h.1.mem_nhds hx,lim.eventually (eventually_nhdsWithin_iff.mp near)] with y hy hnear
  have hw : u y ∈ coneOf S := h.2.2 _ hy
  exact (hG _ hw).unique (hnear hw) t hw

lemma scale_divide (t : Transverse S d L) (h : Section S (m+1) f)
    (b : Fn n) (hb : ∀ z ∈ coneOf S, Along S b z ∧ L z * b z = f z)
    {a : ℂ} (ha : a ≠ 0) (hz : z ∈ coneOf S) :
    b (a • z) = a^m * b z := by
  let g (v : Vec n) := b (a • v)
  let r (v : Vec n) := a^m * b v
  have hg : Along S g z := by
    intro k U u x hu hx eq
    exact (hb _ (smul_cone hz ha)).1 (lift_scale hu ha) hx (congrArg (a • ·) eq)
  have hr : Along S r z := by
    intro k U u x hu hx eq
    exact ((hb _ hz).1 hu hx eq).const_mul _
  apply cancel t hz hg hr
  refine Eventually.of_forall fun w hw => mul_left_cancel₀ ha ?_
  have e := (hb _ (smul_cone hw ha)).2.trans (h.scale a ha _)
  rw [map_smul,smul_eq_mul,← (hb w hw).2,pow_succ] at e
  unfold g r
  linear_combination e

theorem divide (t : Transverse S (d+1) L) (h : Section S (m+1) f)
    (van : ∀ w ∈ coneOf S, L w = 0 → f w = 0) :
    ∃ g, Section S m g ∧ equation L • g = f := by
  obtain ⟨b,hb⟩ := patch t (fun _ hz => local_divide t h van hz)
  refine ⟨cut S b,⟨fun _ => cut_off _,fun a ha => cut_scale ha
    (fun _ hz => scale_divide t h b hb ha hz),?_⟩,?_⟩
  · intro k U u hu
    exact cut_hol hu (fun _ hx => ((hb _ (hu.2.2 _ hx)).1 hu hx rfl).differentiableWithinAt)
  funext z
  rw [smul_val,eval_equation]
  by_cases hz : z ∈ coneOf S
  · rw [cut_mem _ hz]
    exact (hb _ hz).2
  rw [cut_off _ hz,mul_zero,h.off _ hz]
end SmallHodge.Chow

-- From #402251, source 29044
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}

lemma finite_trace (sub : D ⊆ S) (fg : (spanSections D).FG) :
    ∃ U : Set (Fn n), U ⊆ allSections S ∧ U.Finite ∧
      ∀ m (f : Fn n), Section S m f → ∃ b ∈ Submodule.span (PR n) U,
        Section S m b ∧ cut D f = cut D b := by
  let E := cut D '' allSections S
  have inc : Submodule.span (PR n) E ≤ spanSections D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,⟨n,h⟩,rfl⟩
    exact (h.restrict sub).mem
  have no := isNoetherian_of_fg_of_noetherian (spanSections D) fg
  have finite := isNoetherian_submodule.mp no _ inc
  obtain ⟨F,hF,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp finite
  choose v hv ev using fun a : (↑F : Set (Fn n)) => hF a.property
  have subV : range v ⊆ allSections S := by
    rintro _ ⟨x,rfl⟩
    exact hv x
  refine ⟨range v,subV,finite_range v,?_⟩
  intro m f g
  have w : cut D f ∈ Submodule.span (PR n) E :=
    Submodule.subset_span ⟨f,⟨m,g⟩,rfl⟩
  have part : (F : Set (Fn n)) ⊆ cut D '' range v :=
    fun a ha => ⟨_,mem_range_self (f := v) ⟨a,ha⟩,ev ⟨a,ha⟩⟩
  rw [e] at w
  have a := Submodule.span_mono (R := PR n) part w
  rw [Submodule.span_image] at a
  obtain ⟨x,hx,eq⟩ := a
  have h : Section D m (cut D x) := eq.symm ▸ g.restrict sub
  obtain ⟨b,hb,sb,z⟩ := homogeneous_lift sub subV hx h
  exact ⟨b,hb,sb,eq.symm.trans z⟩
end SmallHodge.Chow

-- From #402251, source 29082
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
variable {L : HyperplaneRow n} {u : HChartSpace k → Vec n} {U : Set (HChartSpace k)}
    {x : HChartSpace k}

lemma fg_step (t : Transverse S (d+1) L) (ch : HasCharts S (d+1)) (comp : IsCompact S)
    (prev : (spanSections (sectionOf S L)).FG) : (spanSections S).FG := by
  have sub : sectionOf S L ⊆ S := fun _ h => h.1
  obtain ⟨U,su,fin,trace⟩ := finite_trace sub prev
  let Z := (↑(space S 0) : Set (Fn n))
  let N := Submodule.span (PR n) U ⊔ Submodule.span (PR n) Z
  have fg : N.FG := (Submodule.fg_span fin).sup (zero_fg ch comp)
  have lower : N ≤ spanSections S := sup_le (Submodule.span_mono su)
    (Submodule.span_mono fun _ h => ⟨0,h⟩)
  have upper : spanSections S ≤ N := by
    apply Submodule.span_le.mpr
    rintro f ⟨m,h⟩
    change f ∈ N
    induction m generalizing f with
    | zero =>
      exact (show Submodule.span (PR n) Z ≤ N from le_sup_right) (Submodule.subset_span h)
    | succ m ih =>
      obtain ⟨b,hb,sb,eq⟩ := trace _ _ h
      have v : ∀ z ∈ coneOf S, L z = 0 → (f-b) z = 0 := by
        intro z hz e
        exact sub_eq_zero.mpr (cut_eq.mp eq ⟨hz.1,(section_test hz).mpr e⟩)
      have diff : Section S (m+1) (f-b) := (space S (m+1)).sub_mem h sb
      obtain ⟨u,hu,eu⟩ := divide t diff v
      have mem : b ∈ N := (show Submodule.span (PR n) U ≤ N from le_sup_left) hb
      have mem' : f-b ∈ N := eu ▸ N.smul_mem (equation L) (ih hu)
      simpa only [sub_add_cancel] using N.add_mem mem' mem
  rw [le_antisymm upper lower]
  exact fg

theorem finite_sections (ch : HasCharts S d) (comp : IsCompact S) : (spanSections S).FG := by
  induction d generalizing S with
  | zero => exact points_fg ch comp
  | succ d ih =>
    obtain ⟨L,t⟩ := ch.transverse_exists
    exact fg_step t ch comp (ih t.charts (compact_cut L comp))
end SmallHodge.Chow

-- From #402251, source 29128
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}

lemma Section.powers (h : Section S 1 f) (k : ℕ) :
    Section S (k+1) (f^(k+1)) := by
  induction k with
  | zero => simpa only [zero_add,pow_one] using h
  | succ k ih => rw [pow_succ]; exact ih.mul h

lemma bounded_family {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (g : ℕ → M) (fg : (Submodule.span R (range g)).FG) :
    ∃ k, g k ∈ Submodule.span R {x | ∃ i < k, g i = x} := by
  classical
  obtain ⟨F,hF,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range g)).mp fg
  choose j hj using fun a : (↑F : Set M) => hF a.property
  let k := Finset.univ.sup j + 1
  have inc : (F : Set M) ⊆ {x | ∃ i < k, g i = x} := by
    intro a ha
    let z : (↑F : Set M) := ⟨a,ha⟩
    exact ⟨j z,Nat.lt_succ_of_le (Finset.le_sup (f := j) (Finset.mem_univ z)),hj z⟩
  refine ⟨k,Submodule.span_mono inc ?_⟩
  rw [← e]
  exact Submodule.subset_span (mem_range_self _)

lemma dependence (h : Section S 1 f) (fg : (spanSections S).FG) :
    ∃ k, f^(k+1) ∈ Submodule.span (PR n) {x | ∃ i < k, f^(i+1) = x} := by
  let g (k : ℕ) := f^(k+1)
  have sub : Submodule.span (PR n) (range g) ≤ spanSections S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact (h.powers k).mem
  have no := isNoetherian_of_fg_of_noetherian (spanSections S) fg
  exact bounded_family g (isNoetherian_submodule.mp no _ sub)
end SmallHodge.Chow

-- From #402251, source 29167
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
open MvPolynomial
variable {r : ℕ} {S : Set (HSpace n)} {w : Vec n} {D : Set (HSpace r)} {f : Fn r}

def Separated (S : Set (HSpace n)) (w : Vec n) : Prop :=
  ∃ p : PR n, (∃ j, p.IsHomogeneous j) ∧ eval w p ≠ 0 ∧ ∀ z ∈ coneOf S, eval z p = 0

namespace Collapse
variable (A : Collapse S w r)

theorem separate (h : Section D 1 f) (fg : (spanSections D).FG)
    (p : PR n) (hp : p.IsHomogeneous 2) (ne : eval w p ≠ 0)
    (eq : ∀ z ∈ coneOf S, eval z p = f (A.y z)) : Separated S w := by
  obtain ⟨k,dep⟩ := dependence h fg
  have poly (g) (hg : g ∈ Submodule.span (PR r) {x | ∃ i < k, f^(i+1) = x}) :
      ∀ q : PR r, A.Seen D (k+1) (q • g) := by
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,lt,rfl⟩ := hx
      intro q
      apply A.seen_poly q (h.powers i) (p^(i+1)) (hp.pow _)
      · intro bad
        omega
      intro z hz
      rw [map_pow,eq z hz,Pi.pow_apply]
    | zero => intro q; rw [smul_zero]; exact A.seen_zero _ _
    | add x y _ _ a b => intro q; rw [smul_add]; exact A.seen_add (a q) (b q)
    | smul c x _ a => intro q; rw [smul_smul]; exact a _
  have s := poly _ dep 1
  rw [one_smul] at s
  obtain ⟨b,sb,off,q,hq,nq,eqb⟩ := s
  have diff : Section D (k+1) (f^(k+1) - b) := (space D (k+1)).sub_mem (h.powers k) sb
  have eb := sub_eq_zero.mp (diff.zero_of_other off)
  refine ⟨p^(k+1) - q,⟨2*(k+1),(hp.pow _).sub hq⟩,?_,?_⟩
  · rw [map_sub,nq,sub_zero,map_pow]
    exact pow_ne_zero _ ne
  intro z hz
  rw [map_sub,map_pow,eq z hz,eqb z hz,← eb,Pi.pow_apply,sub_self]
end Collapse
end SmallHodge.Chow

-- From #402251, source 29212
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
open Padding MvPolynomial
variable {r : ℕ} {S : Set (HSpace n)} {z v : Vec n} {y : Vec r}

structure Away (S : Set (HSpace n)) where
  w : Vec n
  i : Fin (n+1)
  ne : w i ≠ 0
  miss : projPt w ∉ S

namespace Away
variable (E : Away S) (e : SegreIndex n n r)

def M (z : Vec n) : Vec n := E.w E.i • z - z E.i • E.w

lemma M_scale (z : Vec n) (c : ℂ) : E.M (c • z) = c • E.M z := by
  funext j
  simp only [M,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma M_ne (hz : z ∈ coneOf S) : E.M z ≠ 0 := by
  intro h
  have e : E.w E.i • z = z E.i • E.w := sub_eq_zero.mp h
  have ne : z E.i ≠ 0 := fun a => smul_ne_zero E.ne hz.1 (by rw [e,a,zero_smul])
  apply E.miss
  rw [← projPt_smul E.w ne,← e,projPt_smul z E.ne]
  exact hz.2

lemma M_diff : Differentiable ℂ E.M :=
  (differentiable_id.const_smul (E.w E.i)).sub
    ((differentiable_apply E.i).smul_const E.w)

def Y (z : Vec n) := tensor e (E.M z) z

lemma Y_ne (hz : z ∈ coneOf S) : E.Y e z ≠ 0 :=
  tensor_ne e (E.M_ne hz) hz.1

lemma Y_val (z : Vec n) (j i) : E.Y e z (e (j,i)) = E.M z j * z i :=
  tensor_apply e _ _ _ _

lemma Y_diff : Differentiable ℂ (E.Y e) := by
  apply differentiable_pi.mpr
  intro i
  exact (differentiable_pi.mp E.M_diff (e.symm i).1).mul (differentiable_apply (e.symm i).2)

lemma Y_scale (z : Vec n) (c : ℂ) : E.Y e (c • z) = c^2 • E.Y e z := by
  funext a
  obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective a
  rw [Y_val,M_scale,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Y_val]
  simp only [smul_eq_mul]
  ring

lemma Y_same (hz : z ≠ 0) (hv : v ≠ 0) (h : projPt z = projPt v) :
    projPt (E.Y e z) = projPt (E.Y e v) := by
  obtain ⟨a,ha,rfl⟩ := Facts.exists_smul_of_projPt_eq hz hv h
  rw [Y_scale,projPt_smul _ (pow_ne_zero _ ha)]

lemma read_Y (hz : z ∈ coneOf S) : traceMatrix e (projPt (E.Y e z)) = projPt z :=
  trace_point e _ _ _ (E.M_ne hz) (E.Y_val e z)

def graph : Set (HSpace r) := (fun z => projPt (E.Y e z)) '' coneOf S

lemma into_graph (hz : z ∈ coneOf S) : E.Y e z ∈ coneOf (E.graph e) :=
  ⟨E.Y_ne e hz,z,hz,rfl⟩

lemma on_graph (hy : y ∈ coneOf (E.graph e)) :
    ∃ z ∈ coneOf S, ∃ a : ℂ, a ≠ 0 ∧ y = a • E.Y e z := by
  obtain ⟨ny,z,hz,eq⟩ := hy
  exact ⟨z,hz,Facts.exists_smul_of_projPt_eq ny (E.Y_ne e hz) eq.symm⟩

def collapse : Collapse S E.w r where
  y := E.Y e
  coord a := (C (E.w E.i) * X (e.symm a).1 - C (E.w (e.symm a).1) * X E.i) * X (e.symm a).2
  hom _ := (((isHomogeneous_X ℂ _).C_mul _).sub ((isHomogeneous_X ℂ _).C_mul _)).mul
    (isHomogeneous_X ℂ _)
  value := by
    intro z i
    simp only [map_mul,map_sub,eval_C,eval_X,Y,tensor,M,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  zero := by
    funext a
    simp [Y,M,tensor]
end Away
end SmallHodge.Chow

-- From #402251, source 29301
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
open Padding MvPolynomial
variable {r : ℕ} {S : Set (HSpace n)} {z v : Vec n} {y : Vec r}

namespace Away
variable (E : Away S) (e : SegreIndex n n r)
variable (A : LiftChart S d)

lemma lifted : HolLiftInto (E.graph e) A.U (E.Y e ∘ A.g) :=
  ⟨A.lift.1,(E.Y_diff e).comp_differentiableOn A.lift.2.1,
    fun _ ht => E.into_graph e (A.lift.2.2 _ ht)⟩

lemma projected : MapsTo (traceMatrix e) (E.graph e) S := by
  rintro _ ⟨z,hz,rfl⟩
  rw [E.read_Y e hz]
  exact hz.2

def chart : LiftChart (E.graph e) d where
  U := A.U
  V := traceMatrix e ⁻¹' A.V
  g := E.Y e ∘ A.g
  h := A.h ∘ traceMatrix e
  lift := E.lifted e A
  op := A.op.preimage (traceMatrix e).continuous
  image := by
    ext p
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨((E.lifted e A).2.2 u hu).2,?_⟩
      change traceMatrix e (projPt (E.Y e (A.g u))) ∈ A.V
      rw [E.read_Y e (A.lift.2.2 _ hu)]
      exact (show projPt (A.g u) ∈ S ∩ A.V from A.image ▸ mem_image_of_mem _ hu).2
    rintro ⟨⟨z,hz,rfl⟩,mem⟩
    rw [mem_preimage,E.read_Y e hz] at mem
    obtain ⟨hu,eq⟩ := A.coordinate ⟨hz.2,mem⟩
    exact ⟨_,hu,E.Y_same e (A.lift.2.2 _ hu).1 hz.1 eq⟩
  cont := A.cont.comp (traceMatrix e).continuous.continuousOn
    (fun _ hx => ⟨E.projected e hx.1,hx.2⟩)
  ret := by
    intro u hu
    simp only [Function.comp_apply,E.read_Y e (A.lift.2.2 _ hu),A.ret u hu]
  inj := by
    intro u hu v w eq
    have dg := (lift_c1 (E.lifted e A) hu).differentiableAt one_ne_zero
    exact trace_inj A _ (trace_regular e) (ContinuousLinearMap.id ℂ _) hu dg
      ((A.lift.1.eventually_mem hu).mono fun _ h => E.read_Y e (A.lift.2.2 _ h)) eq

theorem charts (h : HasCharts S d) : HasCharts (E.graph e) d := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨A,mem⟩ := h _ hz.2
  refine ⟨E.chart e A,?_⟩
  change traceMatrix e (projPt (E.Y e z)) ∈ A.V
  rwa [E.read_Y e hz]

theorem compact (h : HasCharts S d) (c : IsCompact S) : IsCompact (E.graph e) := by
  obtain ⟨P⟩ := cover_balls h c
  let _ := P.finite
  let q (i : P.I) (u) := projPt (E.Y e ((P.B i).A.g u))
  have eq : E.graph e = ⋃ i, q i '' Metric.closedBall (P.B i).y (P.B i).r := by
    ext a
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨i,u,hu,ev⟩ := P.in_chart hz
      have b := Metric.ball_subset_closedBall hu
      exact mem_iUnion.mpr ⟨i,u,b,E.Y_same e ((P.B i).A.lift.2.2 u ((P.B i).sub b)).1 hz.1 ev⟩
    intro ha
    obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp ha
    exact ⟨_,(P.B i).A.lift.2.2 u ((P.B i).sub hu),rfl⟩
  rw [eq]
  exact isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn
    ((lift_continuous (E.lifted e (P.B i).A)).mono (P.B i).sub)
end Away
end SmallHodge.Chow

-- From #402251, source 29379
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
open Padding MvPolynomial
variable {r : ℕ} {S : Set (HSpace n)} {z v : Vec n} {y : Vec r}

namespace Away
open scoped Classical
variable (E : Away S) (e : SegreIndex n n r)

def row (y : Vec r) (j : Fin (n+1)) : Vec n := fun i => y (e (j,i))

def den (j : Fin (n+1)) (y : Vec r) := E.M (row e y j) j

def ratio (j : Fin (n+1)) (y : Vec r) := (row e y j E.i)^2 / E.den e j y

def chooseRow (y : Vec r) : Fin (n+1) :=
  if h : ∃ j, E.den e j y ≠ 0 then h.choose else 0

def value (y : Vec r) := E.ratio e (E.chooseRow e y) y

lemma row_formula (c : ℂ) (z : Vec n) (j) :
    row e (c • E.Y e z) j = (c * E.M z j) • z := by
  funext i
  rw [row,Pi.smul_apply,Y_val,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

lemma den_formula (c : ℂ) (z : Vec n) (j) :
    E.den e j (c • E.Y e z) = c * (E.M z j)^2 := by
  rw [den,row_formula,M_scale,Pi.smul_apply,smul_eq_mul,pow_two,mul_assoc]

lemma ratio_formula {c : ℂ} {j} (h : E.den e j (c • E.Y e z) ≠ 0) :
    E.ratio e j (c • E.Y e z) = c * (z E.i)^2 := by
  rw [den_formula] at h
  rw [ratio,row_formula,den_formula,Pi.smul_apply,smul_eq_mul,div_eq_iff h]
  ring

lemma denom (hy : y ∈ coneOf (E.graph e)) : ∃ j, E.den e j y ≠ 0 := by
  obtain ⟨z,hz,c,nc,rfl⟩ := E.on_graph e hy
  obtain ⟨j,ne⟩ := Function.ne_iff.mp (E.M_ne hz)
  exact ⟨j,by rw [den_formula]; exact mul_ne_zero nc (pow_ne_zero _ ne)⟩

lemma choose_ne (hy : y ∈ coneOf (E.graph e)) :
    E.den e (E.chooseRow e y) y ≠ 0 := by
  rw [chooseRow,dif_pos (E.denom e hy)]
  exact (E.denom e hy).choose_spec

lemma value_scale (hz : z ∈ coneOf S) {c : ℂ} (nc : c ≠ 0) :
    E.value e (c • E.Y e z) = c * (z E.i)^2 :=
  E.ratio_formula e (E.choose_ne e (smul_cone (E.into_graph e hz) nc))

lemma value_at (hz : z ∈ coneOf S) : E.value e (E.Y e z) = (z E.i)^2 := by
  simpa using E.value_scale e hz (one_ne_zero : (1 : ℂ) ≠ 0)

lemma value_formula (hy : y ∈ coneOf (E.graph e)) {j} (h : E.den e j y ≠ 0) :
    E.value e y = E.ratio e j y := by
  obtain ⟨z,hz,c,nc,rfl⟩ := E.on_graph e hy
  exact (E.value_scale e hz nc).trans (E.ratio_formula e h).symm
end Away
end SmallHodge.Chow

-- From #402251, source 29441
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
open Padding MvPolynomial
variable {r : ℕ} {S : Set (HSpace n)} {z v : Vec n} {y : Vec r}

namespace Away
variable (E : Away S) (e : SegreIndex n n r)

lemma row_diff (j : Fin (n+1)) :
    Differentiable ℂ (fun y => row e y j) :=
  differentiable_pi.mpr fun _ => differentiable_apply _

lemma den_diff (j : Fin (n+1)) : Differentiable ℂ (E.den e j) :=
  differentiable_pi.mp (E.M_diff.comp (row_diff e j)) j

lemma ratio_diff {j} (h : E.den e j y ≠ 0) : DifferentiableAt ℂ (E.ratio e j) y := by
  unfold ratio
  simp only [div_eq_mul_inv]
  exact (((differentiable_pi.mp (row_diff e j) E.i) y).pow 2).mul
    (((E.den_diff e j) y).inv h)

lemma value_hol {U : Set (HChartSpace k)} {g : HChartSpace k → Vec r}
    (h : HolLiftInto (E.graph e) U g) :
    DifferentiableOn ℂ (E.value e ∘ g) U := by
  intro x hx
  obtain ⟨j,hj⟩ := E.denom e (h.2.2 x hx)
  have dg := h.2.1.differentiableAt (h.1.mem_nhds hx)
  have ne := (((E.den_diff e j) _).comp x dg).continuousAt.eventually_ne hj
  apply DifferentiableAt.differentiableWithinAt
  apply ((E.ratio_diff e hj).comp x dg).congr_of_eventuallyEq
  filter_upwards [h.1.mem_nhds hx,ne] with t ht nt
  exact E.value_formula e (h.2.2 _ ht) nt

lemma analytic : Section (E.graph e) 1 (cut (E.graph e) (E.value e)) := by
  refine ⟨fun _ => cut_off _,fun a ha => cut_scale ha ?_,fun h => cut_hol h (E.value_hol e h)⟩
  intro y hy
  obtain ⟨z,hz,c,nc,rfl⟩ := E.on_graph e hy
  rw [smul_smul,E.value_scale e hz (mul_ne_zero ha nc),E.value_scale e hz nc,pow_one,mul_assoc]

theorem separate (ch : HasCharts S d) (comp : IsCompact S) : Separated S E.w := by
  let N := (n+1)*(n+1)-1
  let t : SegreIndex n n N := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin]
    unfold N
    exact (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))).symm)
  have fg := finite_sections (E.charts t ch) (E.compact t ch comp)
  refine (E.collapse t).separate (E.analytic t) fg (X E.i ^ 2)
    (by simpa only [one_mul] using (isHomogeneous_X ℂ E.i).pow 2) ?_ ?_
  · rw [map_pow,eval_X]
    exact pow_ne_zero _ E.ne
  intro z hz
  change eval z (X E.i ^ 2) = cut (E.graph t) (E.value t) (E.Y t z)
  rw [map_pow,eval_X,cut_mem _ (E.into_graph t hz),E.value_at t hz]
end Away
end SmallHodge.Chow

-- From #402251, source 29500
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
open MvPolynomial

theorem separated_outside (h : HasCharts S d) (c : IsCompact S)
    (nz : z ≠ 0) (miss : projPt z ∉ S) : Separated S z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  exact (Away.separate (S := S) ⟨z,i,hi,miss⟩ h c)

theorem algebraic (h : HasCharts S d) (c : IsCompact S) : ProjAlg n S := by
  let F : Set (PR n) := {p | (∃ m, p.IsHomogeneous m) ∧ ∀ z ∈ coneOf S, eval z p = 0}
  refine ⟨F,fun _ hp => hp.1,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨A,mem⟩ := h x hx
    obtain ⟨hu,eq⟩ := A.coordinate ⟨hx,mem⟩
    exact ⟨_,(A.lift.2.2 _ hu).1,eq,fun _ hp => hp.2 _ (A.lift.2.2 _ hu)⟩
  rintro ⟨z,nz,rfl,van⟩
  by_contra miss
  obtain ⟨p,hp,ne,zero⟩ := separated_outside h c nz miss
  exact ne (van p ⟨hp,zero⟩)
end SmallHodge.Chow

-- From #402251, source 31186
section

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {r d : ℕ} {S D : Set (HSpace r)} {V : Set (HChartSpace d)}
theorem narrow (P : LiftChart S d) (op : IsOpen V) (sub : V ⊆ P.U) (inc : D ⊆ S)
    (inside : ∀ v ∈ V, projPt (P.g v) ∈ D) :
    ∃ Q : LiftChart D d, Q.U = V ∧ Q.g = P.g := by
  obtain ⟨W,ow,im⟩ := P.relative_open op sub
  have im' : (fun u => projPt (P.g u)) '' V = D ∩ W := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      exact ⟨image_subset_iff.mpr (show MapsTo _ V D from inside) hx,(im.subset hx).2⟩
    rw [im]
    exact fun _ hx => ⟨inc hx.1,hx.2⟩
  have iv : D ∩ W ⊆ S ∩ P.V := by
    rw [← im',← P.image]
    exact image_mono sub
  exact ⟨⟨V,W,P.g,P.h,
    ⟨op,P.lift.2.1.mono sub,fun u hu => ⟨(P.lift.2.2 u (sub hu)).1,inside u hu⟩⟩,
    ow,im',P.cont.mono iv,fun u hu => P.ret u (sub hu),fun u hu => P.inj u (sub hu)⟩,
    rfl,rfl⟩
end SmallHodge.Descent.Projection

namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture
variable {m d : ℕ}
end SmallHodge.Branch
end

-- From #402251, source 31357
section

namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m)

def kron : C(HSpace r × HSpace n,HSpace m) where
  toFun t ij := t.1 ((e.symm ij.1).1,(e.symm ij.2).1) * t.2 ((e.symm ij.1).2,(e.symm ij.2).2)
  continuous_toFun := by
    apply continuous_pi
    intro ij
    exact ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)

lemma tensor_proj (x : HomVec r) (y : HomVec n) :
    projPt (tensor e x y) = kron e (projPt x,projPt y) := by
  funext ij
  change tensor e x y ij.1 * star (tensor e x y ij.2) /
    (∑ i, tensor e x y i * star (tensor e x y i)) = _
  rw [tensor_norm_sum e x y _ (tensor_apply e x y)]
  simp only [kron,ContinuousMap.coe_mk,projPt,tensor,star_mul',div_mul_div_comm]
  ring
end SmallHodge.Padding

namespace SmallHodge.Descent
open SmallHodge.Padding
def slotPair (a b : ℕ) : SegreIndex a b (a*b+a+b) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin]
    ring)
end SmallHodge.Descent
end

open SmallHodge.Padding (SegreIndex traceMatrix)
-- From #402251, source 38023
namespace SupportDimension
open Set OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped ENNReal
variable {n m : ℕ} {L : Type} {G : Set (HSpace m)}

abbrev SelectPair (n m : ℕ) := (Fin (n+1) → Fin (m+1)) × Fin (m+1)

def selectVector (p : SelectPair n m) (x : HSpace m) (i : Fin (n+1)) := x (p.1 i,p.2)

def selectSet (p : SelectPair n m) (G : Set (HSpace m)) :=
  {x ∈ G | selectVector p x ≠ 0}

theorem select_bound (p : SelectPair n m) (G : Set (HSpace m)) :
    dimH ((projPt ∘ selectVector p) '' selectSet p G) ≤ dimH G := by
  refine le_trans (diff_dim_le ?_) (dimH_mono (show selectSet p G ⊆ G from fun _ h => h.1))
  intro x hx
  have d : DifferentiableAt ℝ (selectVector p) x := by
    apply differentiableAt_pi.mpr
    intro i
    exact (ContinuousLinearMap.proj (p.1 i,p.2) : HSpace m →L[ℝ] ℂ).differentiableAt
  exact (((proj_smooth hx.2).differentiableAt one_ne_zero).comp x d).differentiableWithinAt

theorem rows_in_select (e : L → Fin (n+1) → Fin (m+1))
    (cover : ∀ z ∈ coneOf G, ∃ l i, z (e l i) ≠ 0) :
    projectRows G e ⊆ ⋃ p : SelectPair n m, (projPt ∘ selectVector p) '' selectSet p G := by
  rintro _ ⟨y,hy,rfl,hf⟩
  obtain ⟨z,hz,x,hx,he⟩ := factor_fibre cover hy hf
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hx
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hz.1
  let p : SelectPair n m := (e l,b)
  let c := x l * star (z b) / (∑ j,z j * star (z j))
  have nz : c ≠ 0 := div_ne_zero (mul_ne_zero hl (star_ne_zero.mpr hb)) (normSum_ne_zero' hz.1)
  have eq : selectVector p (projPt z) = c • y := by
    funext i
    change z (e l i) * star (z b) / (∑ j,z j * star (z j)) = c * y i
    rw [he]
    unfold c
    ring
  have sel : projPt z ∈ selectSet p G := ⟨hz.2,eq.symm ▸ smul_ne_zero nz hy⟩
  refine mem_iUnion.mpr ⟨p,projPt z,sel,?_⟩
  rw [Function.comp_apply,eq,projPt_smul _ nz]

theorem rows_dim_le (e : L → Fin (n+1) → Fin (m+1))
    (cover : ∀ z ∈ coneOf G, ∃ l i, z (e l i) ≠ 0) :
    dimH (projectRows G e) ≤ dimH G := by
  refine (dimH_mono (rows_in_select e cover)).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun p => select_bound p G
end SupportDimension

-- From #402251, source 38074
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {L : Type} {m n k : ℕ}

theorem small_projectRows {G : Set (HSpace m)} (small : SmallSupport m k G)
    (e : L → Fin (n+1) → Fin (m+1))
    (cover : ∀ z ∈ coneOf G, ∃ l i, z (e l i) ≠ 0) :
    SmallSupport n k (projectRows G e) := by
  exact (small_iff_dim (algebraic_projectRows small.1 e)).mpr
    ((rows_dim_le e cover).trans (dim_of_small small))
end SupportDimension

-- From #402251, source 38087
namespace SupportDimension
variable {K I L M : Type} [Field K] [StarRing K] [Fintype L] [Fintype I] [Fintype M]

theorem tensor_norm_sum (e : (L × I) ≃ M)
    (x : L → K) (y : I → K) (z : M → K) (h : ∀ l i, z (e (l,i)) = x l * y i) :
    (∑ j : M, z j * star (z j)) = (∑ l, x l * star (x l)) * (∑ i, y i * star (y i)) := by
  rw [← Equiv.sum_comp e (fun j => z j * star (z j)), Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h,star_mul']
  ring

theorem partial_trace (e : (L × I) ≃ M)
    (x : L → K) (y : I → K) (z : M → K) (h : ∀ l i, z (e (l,i)) = x l * y i)
    (hx : (∑ l, x l * star (x l)) ≠ 0) (i j : I) :
    (∑ l, z (e (l,i)) * star (z (e (l,j))) / (∑ t, z t * star (z t))) =
      y i * star (y j) / (∑ t, y t * star (y t)) := by
  have numerator : (∑ l, z (e (l,i)) * star (z (e (l,j)))) =
      (∑ l, x l * star (x l)) * (y i * star (y j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h,h,star_mul']
    ring
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [numerator, tensor_norm_sum e x y z h, ← div_eq_mul_inv, mul_div_mul_left _ _ hx,
    div_eq_mul_inv]
end SupportDimension

-- From #402251, source 38117
namespace SmallHodge
open OMA.S_wp_hodge_conjecture

open SupportDimension
open OMA.R_wp_hodge_conjecture_R2
variable {m n j k r : ℕ} {S D : Set (HSpace m)} {X : Set (HSpace n)}

lemma trace_point (e : SegreIndex r n m) (x : Fin (r+1) → ℂ)
    (y : Fin (n+1) → ℂ) (z : Fin (m+1) → ℂ) (hx : x ≠ 0)
    (rep : ∀ l i, z (e (l,i)) = x l * y i) :
    traceMatrix e (projPt z) = projPt y := by
  funext ij
  exact partial_trace e x y z rep (normSum_ne_zero' hx) ij.1 ij.2

def SegreRows (e : SegreIndex r n m) (S : Set (HSpace m)) : Prop :=
  ∀ z ∈ coneOf S, ∃ (x : Fin (r+1) → ℂ) (y : Fin (n+1) → ℂ),
    x ≠ 0 ∧ y ≠ 0 ∧ ∀ l i, z (e (l,i)) = x l * y i

lemma covers_all_slots (e : SegreIndex r n m) (D : Set (HSpace m)) :
    ∀ z ∈ coneOf D, ∃ l i, z (e (l,i)) ≠ 0 := by
  intro z hz
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hz.1
  obtain ⟨⟨l,i⟩,he⟩ := e.surjective a
  exact ⟨l,i,by rw [he]; exact ha⟩

lemma trace_image (e : SegreIndex r n m) (seg : SegreRows e S)
    (ds : D ⊆ S) (alg : ProjAlg m D) :
    traceMatrix e '' D = projectRows D (fun l i => e (l,i)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨_,_,eq⟩ := alg
    obtain ⟨z,hz,hpt,_⟩ := (eq _).mp hP
    have mem : z ∈ coneOf D := ⟨hz,hpt.symm ▸ hP⟩
    obtain ⟨x,y,hx,hy,rep⟩ := seg z ⟨hz,ds mem.2⟩
    refine ⟨y,hy,?_,fibre_of_product z mem x rep⟩
    rw [← hpt, trace_point e x y z hx rep]
  · rintro P ⟨y,hy,pt,hf⟩
    obtain ⟨z,hz,x,hx,rep⟩ := factor_fibre (covers_all_slots e D) hy hf
    exact ⟨projPt z,hz.2,(trace_point e x y z hx rep).trans pt⟩

theorem trace_support (e : SegreIndex r n m) (seg : SegreRows e S)
    (ds : D ⊆ S) (small : SmallSupport m k D) :
    SmallSupport n k (traceMatrix e '' D) := by
  rw [trace_image e seg ds small.1]
  exact small_projectRows small _ (covers_all_slots e D)
end SmallHodge

-- From #402251, source 38271
namespace SmallHodge
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open Set Filter SupportDimension
open scoped Topology
variable {m n r d s k a b : ℕ} {X : Set (HSpace n)} {S : Set (HSpace m)}
    {e : SegreIndex r n m} {ω : AmbientForm (HSpace n) (2*k)}

def traceRow (e : SegreIndex r n m) (l : Fin (r+1)) (z : Fin (m+1) → ℂ)
    (i : Fin (n+1)) := z (e (l,i))

lemma trace_row (seg : SegreRows e S) (z : Fin (m+1) → ℂ) (hz : z ∈ coneOf S)
    {l : Fin (r+1)} (ne : traceRow e l z ≠ 0) :
    projPt (traceRow e l z) = traceMatrix e (projPt z) := by
  obtain ⟨x,y,hx,_,rep⟩ := seg z hz
  have eq : traceRow e l z = x l • y := funext (rep l)
  have nz : x l ≠ 0 := by
    intro zero
    exact ne (by rw [eq,zero,zero_smul])
  rw [trace_point e x y z hx rep,eq,projPt_smul _ nz]

lemma row_holomorphic {U : Set (HChartSpace s)} {g : HChartSpace s → (Fin (m+1) → ℂ)}
    (hg : HolLiftInto S U g) (e : SegreIndex r n m) (l : Fin (r+1)) :
    DifferentiableOn ℂ (fun u => traceRow e l (g u)) U := by
  intro u hu
  apply DifferentiableAt.differentiableWithinAt
  rw [differentiableAt_pi]
  intro i
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (e (l,i))).differentiableAt.comp u
    (hg.2.1.differentiableAt (hg.1.mem_nhds hu))

lemma trace_lift (seg : SegreRows e S) (tx : MapsTo (traceMatrix e) S X)
    {U : Set (HChartSpace s)} {g : HChartSpace s → (Fin (m+1) → ℂ)}
    (hg : HolLiftInto S U g) {u} (hu : u ∈ U) :
    ∃ (W : Set (HChartSpace s)) (h : HChartSpace s → (Fin (n+1) → ℂ)),
      HolLiftInto X W h ∧ u ∈ W ∧
      (fun t => projPt (h t)) =ᶠ[𝓝 u] (fun t => traceMatrix e (projPt (g t))) := by
  obtain ⟨l,i,hi⟩ := covers_all_slots e S (g u) (hg.2.2 _ hu)
  let h := fun t => traceRow e l (g t)
  let W := U ∩ h ⁻¹' ({0} : Set (Fin (n+1) → ℂ))ᶜ
  have der : DifferentiableOn ℂ h U := row_holomorphic hg e l
  have ow : IsOpen W := der.continuousOn.isOpen_inter_preimage hg.1 isClosed_singleton.isOpen_compl
  have mem : u ∈ W := ⟨hu, fun h0 => hi (congrFun (show h u = 0 from h0) i)⟩
  have eq (t) (ht : t ∈ W) : projPt (h t) = traceMatrix e (projPt (g t)) :=
    trace_row seg (g t) (hg.2.2 _ ht.1) ht.2
  refine ⟨W,h,⟨ow,der.mono inter_subset_left,?_⟩,mem,?_⟩
  · intro t ht
    exact ⟨ht.2, (eq t ht).symm ▸ tx (hg.2.2 _ ht.1).2⟩
  filter_upwards [ow.mem_nhds mem] with t ht
  exact eq t ht
end SmallHodge

-- From #402251, source 38323
namespace SmallHodge
open Set Filter OMA.S_wp_hodge_conjecture SupportDimension
open scoped ContDiff Topology
variable {n m d s r q : ℕ} {X : Set (HSpace n)} {S : Set (HSpace m)}
    {f : C(HSpace m,HSpace n)} {e : SegreIndex r n m}

theorem trace_regular (e : SegreIndex r n m) : ContDiff ℝ ∞ (traceMatrix e) := by
  apply contDiff_pi.mpr
  intro ij
  change ContDiff ℝ ∞ (fun P : HSpace m => ∑ l, P (e (l,ij.1),e (l,ij.2)))
  exact ContDiff.sum fun l _ =>
    (ContinuousLinearMap.proj (e (l,ij.1),e (l,ij.2)) : HSpace m →L[ℝ] ℂ).contDiff

end SmallHodge

-- From #402251, source 38545
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m)

def product (X : Set (HSpace r)) (Y : Set (HSpace n)) := kron e '' (X ×ˢ Y)

lemma pair_traces (xalg : ProjAlg r X) (yalg : ProjAlg n Y)
    {P Q} (p : P ∈ X) (q : Q ∈ Y) :
    traceMatrix (pairIndex e) (kron e (P,Q)) = P ∧ traceMatrix e (kron e (P,Q)) = Q := by
  obtain ⟨x,hx,rfl⟩ := rep_of_mem xalg p
  obtain ⟨y,hy,rfl⟩ := rep_of_mem yalg q
  rw [← tensor_proj]
  refine ⟨trace_point (pairIndex e) y x _ hy ?_,trace_point e x y _ hx (tensor_apply e x y)⟩
  intro i j
  exact (tensor_apply e x y j i).trans (mul_comm _ _)

end SmallHodge.Padding

-- From #402251, source 38625
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
open MvPolynomial
variable (e : SegreIndex r n m)

theorem rows (ax : ProjAlg r X) (ay : ProjAlg n Y) : SegreRows e (product e X Y) := by
  rintro z ⟨hz,⟨u,v⟩,⟨hu,hv⟩,eq⟩
  obtain ⟨x,nx,rfl⟩ := rep_of_mem ax hu
  obtain ⟨y,ny,rfl⟩ := rep_of_mem ay hv
  obtain ⟨c,nc,he⟩ := Facts.exists_smul_of_projPt_eq hz (tensor_ne e nx ny)
    (eq.symm.trans (tensor_proj e x y).symm)
  refine ⟨c • x,y,smul_ne_zero nc nx,ny,?_⟩
  intro l i
  rw [he,Pi.smul_apply,tensor_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]
end SmallHodge.Padding

-- From #402251, source 38830
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}

structure Projection (Z : Set (HSpace m)) (Y : Set (HSpace n)) where
  f : C(HSpace m,HSpace n)
  reg : ContDiff ℝ ∞ f
  maps : MapsTo f Z Y
  hol : ∀ {s : ℕ} {U : Set (HChartSpace s)} {g : HChartSpace s → HomVec m},
    HolLiftInto Z U g → ∀ {u}, u ∈ U →
      ∃ (V : Set (HChartSpace s)) (h : HChartSpace s → HomVec n),
        HolLiftInto Y V h ∧ u ∈ V ∧
        (fun t => projPt (h t)) =ᶠ[𝓝 u] (fun t => f (projPt (g t)))
  small : ∀ {k : ℕ} {D : Set (HSpace m)}, D ⊆ Z → SmallSupport m k D →
    SmallSupport n k (f '' D)

def Projection.trace {e : SegreIndex r n m} (rows : SegreRows e Z)
    (tx : MapsTo (traceMatrix e) Z Y) : Projection Z Y where
  f := traceMatrix e
  reg := trace_regular e
  maps := tx
  hol := fun h _ hu => trace_lift rows tx h hu
  small := fun inc alg => trace_support e rows inc alg

end SmallHodge.Padding

-- From #402251, source 38899
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}

abbrev Slots (A B : Obj) := Fin (B.n+1) → Fin (A.n+1)

structure Arrow (A B : Obj) extends Projection A.S B.S where
  rows : Set (Slots A B)
  cover : ∀ z ∈ coneOf A.S, ∃ i ∈ rows, z ∘ i ≠ 0
  rep : ∀ z ∈ coneOf A.S, ∀ i ∈ rows, z ∘ i ≠ 0 →
    projPt (z ∘ i) = f (projPt z)
variable {A B C : Obj}

def Arrow.trace {e : SegreIndex r B.n A.n} (seg : SegreRows e A.S)
    (tx : MapsTo (traceMatrix e) A.S B.S) : Arrow A B where
  toProjection := Projection.trace seg tx
  rows := Set.range (fun l i => e (l,i))
  cover := by
    intro z hz
    obtain ⟨l,i,h⟩ := covers_all_slots e A.S z hz
    exact ⟨_,⟨l,rfl⟩,fun eq => h (congrFun eq i)⟩
  rep := by
    rintro z hz _ ⟨l,rfl⟩ nz
    obtain ⟨x,y,hx,_,h⟩ := seg z hz
    have eq : z ∘ (fun i => e (l,i)) = x l • y := funext (h l)
    have ne : x l ≠ 0 := fun n => nz (by rw [eq,n,zero_smul])
    exact (congrArg projPt eq).trans ((projPt_smul y ne).trans (trace_point e x y z hx h).symm)
end SmallHodge.Descent

-- From #402251, source 39217
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
variable {A B : Obj} {S : Set (HSpace m)}

structure ChartMap (S : Set (HSpace m)) (d : ℕ) (B : Obj)
    (f : HSpace m → B.Space) where
  P : LiftChart S d
  h : HChartSpace d → HomVec B.n
  target : HolLiftInto B.S P.U h
  agrees : ∀ u ∈ P.U, projPt (h u) = f (projPt (P.g u))
variable {d : ℕ} {f : HSpace m → B.Space} (D : ChartMap S d B f)

lemma ChartMap.coord {x} (hx : x ∈ S ∩ D.P.V) :
    D.P.h x ∈ D.P.U ∧ projPt (D.h (D.P.h x)) = f x := by
  obtain ⟨hu,eq⟩ := D.P.coordinate hx
  exact ⟨hu,(D.agrees _ hu).trans (congrArg f eq)⟩

lemma ChartMap.maps : MapsTo f (S ∩ D.P.V) B.S := by
  intro x hx
  obtain ⟨hu,eq⟩ := D.coord hx
  exact eq ▸ (D.target.2.2 _ hu).2

lemma ChartMap.continuous : ContinuousOn f (S ∩ D.P.V) := by
  have h := (lift_continuous D.target).comp D.P.cont
    (show MapsTo D.P.h (S ∩ D.P.V) D.P.U from fun _ hx => (D.coord hx).1)
  exact h.congr fun _ hx => (D.coord hx).2.symm

def HolMap (S : Set (HSpace m)) (d : ℕ) (B : Obj) (f : HSpace m → B.Space) : Prop :=
  ∀ x ∈ S, ∃ D : ChartMap S d B f, x ∈ D.P.V

lemma HolMap.charts (h : HolMap S d B f) : HasCharts S d := by
  intro x hx
  obtain ⟨D,mem⟩ := h x hx
  exact ⟨D.P,mem⟩

lemma HolMap.maps (h : HolMap S d B f) : MapsTo f S B.S := by
  intro x hx
  obtain ⟨D,mem⟩ := h x hx
  exact D.maps ⟨hx,mem⟩

lemma HolMap.continuous (h : HolMap S d B f) : ContinuousOn f S := by
  intro x hx
  obtain ⟨D,mem⟩ := h x hx
  exact (D.continuous x ⟨hx,mem⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin S (D.P.op.mem_nhds mem))
end SmallHodge.Descent

-- From #402251, source 39327
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
variable {B : Obj} {d : ℕ} {S : Set (HSpace m)} {f : HSpace m → B.Space}
variable (e : SegreIndex m B.n r) (D : ChartMap S d B f)

def pairMap {n : ℕ} (e : SegreIndex m n r) (f : HSpace m → HSpace n) (x : HSpace m) :=
  kron e (x,f x)

def pairLift (u : HChartSpace d) := tensor e (D.P.g u) (D.h u)

lemma pairLift_proj {u} (hu : u ∈ D.P.U) :
    projPt (pairLift e D u) = pairMap e f (projPt (D.P.g u)) := by
  rw [pairLift,tensor_proj,D.agrees u hu]
  rfl

lemma pairLift_hol : HolLiftInto (pairMap e f '' S) D.P.U (pairLift e D) := by
  refine ⟨D.P.lift.1,?_,?_⟩
  · apply differentiableOn_pi.mpr
    intro a
    exact (differentiableOn_pi.mp D.P.lift.2.1 (e.symm a).1).mul
      (differentiableOn_pi.mp D.target.2.1 (e.symm a).2)
  intro u hu
  exact ⟨tensor_ne e (D.P.lift.2.2 u hu).1 (D.target.2.2 u hu).1,_,
    (D.P.lift.2.2 u hu).2,(pairLift_proj e D hu).symm⟩
variable (h : HolMap S d B f) (alg : ProjAlg m S)
include h alg in
lemma read_pair {x} (hx : x ∈ S) :
    traceMatrix (pairIndex e) (pairMap e f x) = x ∧ traceMatrix e (pairMap e f x) = f x :=
  pair_traces e alg B.alg hx (h.maps hx)

def chartGraph (t : HolMap S d B f) (a : ProjAlg m S) :
    LiftChart (pairMap e f '' S) d where
  U := D.P.U
  V := traceMatrix (pairIndex e) ⁻¹' D.P.V
  g := pairLift e D
  h := D.P.h ∘ traceMatrix (pairIndex e)
  lift := pairLift_hol e D
  op := D.P.op.preimage (traceMatrix _).continuous
  image := by
    ext p
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨((pairLift_hol e D).2.2 _ hu).2,?_⟩
      change traceMatrix (pairIndex e) (projPt (pairLift e D u)) ∈ D.P.V
      rw [pairLift_proj e D hu,(read_pair e t a (D.P.lift.2.2 _ hu).2).1]
      exact (show projPt (D.P.g u) ∈ S ∩ D.P.V from D.P.image ▸ mem_image_of_mem _ hu).2
    rintro ⟨⟨x,hx,rfl⟩,mem⟩
    rw [mem_preimage,(read_pair e t a hx).1] at mem
    obtain ⟨hu,eq⟩ := D.P.coordinate ⟨hx,mem⟩
    exact ⟨_,hu,(pairLift_proj e D hu).trans (congrArg (pairMap e f) eq)⟩
  cont := D.P.cont.comp (traceMatrix _).continuous.continuousOn (by
    rintro _ ⟨⟨x,hx,rfl⟩,mem⟩
    exact ⟨by rw [(read_pair e t a hx).1]; exact hx,mem⟩)
  ret := by
    intro u hu
    rw [Function.comp_apply,pairLift_proj e D hu,(read_pair e t a (D.P.lift.2.2 _ hu).2).1,
      D.P.ret _ hu]
  inj := by
    intro u hu v w eq
    have dg := (lift_c1 (pairLift_hol e D) hu).differentiableAt one_ne_zero
    exact trace_inj D.P _ (trace_regular (pairIndex e)) (ContinuousLinearMap.id ℂ _) hu dg
      ((D.P.lift.1.eventually_mem hu).mono fun s hs =>
        (congrArg (traceMatrix (pairIndex e)) (pairLift_proj e D hs)).trans
          (read_pair e t a (D.P.lift.2.2 s hs).2).1) eq
include h alg in
lemma graph_charts : HasCharts (pairMap e f '' S) d := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨D,mem⟩ := h x hx
  refine ⟨chartGraph e D h alg,?_⟩
  change traceMatrix (pairIndex e) (pairMap e f x) ∈ D.P.V
  rwa [(read_pair e h alg hx).1]
end SmallHodge.Descent

-- From #402251, source 39457
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
variable {B : Obj} {d : ℕ} {S : Set (HSpace m)} {f : HSpace m → B.Space}
variable (e : SegreIndex m B.n r) (D : ChartMap S d B f)

theorem HolMap.presentation (h : HolMap S d B f) (comp : IsCompact S) :
    ∃ (A : Obj) (p : Arrow A B), HasCharts A.S d ∧ p.f '' A.S = f '' S := by
  let b := slotPair m B.n
  have alg := Chow.algebraic h.charts comp
  have ch := graph_charts b h alg
  have compact : IsCompact (pairMap b f '' S) := comp.image_of_continuousOn
    ((kron b).continuous.comp_continuousOn (continuousOn_id.prodMk h.continuous))
  let A : Obj := ⟨_,_,Chow.algebraic ch compact⟩
  have seg : SegreRows b A.S := by
    intro z hz
    obtain ⟨nz,x,hx,e⟩ := hz
    exact rows b alg B.alg z ⟨nz,(x,f x),⟨hx,h.maps hx⟩,e⟩
  have tx : MapsTo (traceMatrix b) A.S B.S := by
    rintro _ ⟨x,hx,rfl⟩
    exact (read_pair b h alg hx).2.symm ▸ h.maps hx
  refine ⟨A,Arrow.trace seg tx,ch,?_⟩
  change traceMatrix b '' (pairMap b f '' S) = _
  rw [← Set.image_comp]
  exact Set.EqOn.image_eq fun _ hx => (read_pair b h alg hx).2

end SmallHodge.Descent
end

noncomputable section
open Set MvPolynomial Cardinal Algebra
namespace SpreadDimension
variable {L E : Type} [CommRing L] [Nontrivial L] [Algebra L ℂ] [FaithfulSMul L ℂ]
  [Field E] [Algebra ℂ E] [Algebra L E] [IsScalarTower L ℂ E]

-- Adapted from SupportDimension.span_tuple, @William7743.
lemma spans {J : Type} (u : J → E) :
    let S := Algebra.adjoin ℂ (range u)
    let v : J → S := fun j => ⟨u j, Algebra.subset_adjoin (mem_range_self _)⟩
    Algebra.IsAlgebraic (Algebra.adjoin ℂ (range v)) S := by
  intro S v
  constructor
  intro x
  have mem : x ∈ Algebra.adjoin ℂ (range v) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨q,hq⟩ := (Algebra.adjoin_range_eq_range_aeval ℂ u).le x.property
    refine ⟨q, Subtype.ext ?_⟩
    change S.val (aeval v q) = x.val
    rw [comp_aeval_apply]
    exact hq
  exact isAlgebraic_algebraMap (⟨x,mem⟩ : Algebra.adjoin ℂ (range v))

/-- A cone of dimension j+1 over the complex numbers costs at most
one extra coordinate relation over a frozen ring of corank one. -/
lemma dependence {j : ℕ} {t : ℂ}
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (u : Fin (j+1) → E) (y : Fin (j+3) → E)
    (hy : ∀ i, IsIntegral (Algebra.adjoin ℂ (range u)) (y i)) :
    ∃ p : MvPolynomial (Fin (j+3)) L, p ≠ 0 ∧ aeval y p = 0 := by
  let S := Algebra.adjoin ℂ (range u)
  let v : Fin (j+1) → S := fun j => ⟨u j, Algebra.subset_adjoin (mem_range_self _)⟩
  let B := Subalgebra.algebraicClosure S E
  have : FaithfulSMul ℂ S := (faithfulSMul_iff_algebraMap_injective ℂ S).mpr
    (fun a b h => (algebraMap ℂ E).injective (congrArg (Subtype.val : S → E) h))
  have : FaithfulSMul ℂ B := (faithfulSMul_iff_algebraMap_injective ℂ B).mpr
    (fun a b h => (algebraMap ℂ E).injective (congrArg (Subtype.val : B → E) h))
  have : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).mpr
    (fun a b h => Subtype.ext (congrArg (Subtype.val : B → E) h))
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (range v)) S := spans u
  have first : trdeg L ℂ ≤ 1 := by
    simpa only [Cardinal.mk_singleton] using
      Algebra.IsAlgebraic.trdeg_le_cardinalMk L ({t} : Set ℂ)
  have second : trdeg ℂ S ≤ ↑(j+1) := by
    simpa only [Cardinal.mk_fin] using
      (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (range v)).trans Cardinal.mk_range_le
  let w : Fin (j+3) → B := fun i => ⟨y i,(hy i).isAlgebraic⟩
  let : Algebra L B := ((algebraMap ℂ B).comp (algebraMap L ℂ)).toAlgebra
  let : IsScalarTower L ℂ B := IsScalarTower.of_algebraMap_eq' rfl
  have no : ¬ AlgebraicIndependent L y := by
    intro ai
    have aw : AlgebraicIndependent L w :=
      AlgebraicIndependent.of_comp ((B.val.restrictScalars ℂ).restrictScalars L) ai
    have bound := aw.cardinalMk_le_trdeg
    rw [Cardinal.mk_fin,← trdeg_add_eq L ℂ,← trdeg_add_eq ℂ S,trdeg_eq_zero (R := S),
      add_zero] at bound
    have imp := bound.trans (add_le_add first second)
    norm_cast at imp
    omega
  rw [algebraicIndependent_iff] at no
  push Not at no
  obtain ⟨p,hp,np⟩ := no
  exact ⟨p,np,hp⟩
end SpreadDimension
end

noncomputable section
namespace SpreadDimension
open Set MvPolynomial

/-- Normalize the first coordinate of a polynomial relation that holds
on every nonzero scaling, without assuming homogeneity in advance. -/
lemma normalize {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℂ) (np : p ≠ 0) :
    ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧
      ∀ u : Fin n → ℂ, (∀ s : ℂ, s ≠ 0 → eval (Fin.cons s (s • u)) p = 0) →
        eval u Q = 0 := by
  have point : ∃ x : Fin (n+1) → ℂ, x 0 ≠ 0 ∧ eval x p ≠ 0 := by
    by_contra! no
    apply mul_ne_zero (X_ne_zero (0 : Fin (n+1))) np
    apply MvPolynomial.funext
    intro x
    rw [map_mul,eval_X,map_zero]
    by_cases h : x 0 = 0
    · rw [h,zero_mul]
    rw [no x h,mul_zero]
  obtain ⟨x,hx,hp⟩ := point
  let s := x 0
  let A : Fin (n+1) → MvPolynomial (Fin n) ℂ :=
    Fin.cons (C s) (fun i => C s * X i)
  let Q := bind₁ A p
  have test (u : Fin n → ℂ) : eval u Q = eval (Fin.cons s (s • u)) p := by
    have e : (fun i => aeval u (A i)) = Fin.cons s (s • u) := by
      funext i
      cases i using Fin.cases with
      | zero => simp [A]
      | succ j => simp [A]
    rw [← aeval_eq_eval,show Q = bind₁ A p from rfl,aeval_bind₁,e,aeval_eq_eval]
  refine ⟨Q,?_,fun u h => (test u).trans (h s hx)⟩
  let w : Fin n → ℂ := fun i => x i.succ / s
  have back : Fin.cons s (s • w) = x := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Fin.cons_succ,Pi.smul_apply,smul_eq_mul,w]
      exact mul_div_cancel₀ _ hx
  intro h
  apply hp
  have r := test w
  rw [back,h,map_zero] at r
  exact r.symm
end SpreadDimension
end

noncomputable section
namespace SpreadDimension
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 Set SmallHodge
open SmallHodge.Descent SmallHodge.Descent.Projection SupportDimension MvPolynomial
variable {n k : ℕ} {Y : Set (HSpace n)}
variable {K : Type} [Field K] [Algebra ℂ K]

-- Adaptation of finite_rows of @William7743, retaining integrality over the ring.
lemma integral_rows (small : SmallSupport n k Y) (φ : ConePoly n →ₐ[ℂ] K)
    (ker : ∀ p, φ p = 0 ↔ p ∈ vanish Y) :
    ∃ u : Fin (k+1) → K, ∀ i, IsIntegral (Algebra.adjoin ℂ (range u)) (φ (X i)) := by
  obtain ⟨L,P,one,eq⟩ := column_equations small
  let T : MatrixRows n k := fun j i => L (j,i)
  let g := fun j => linearRow (T j)
  have unit (i) : eval (0 : HomVec k) (P i) = 1 := by
    simpa only [aeval_eq_eval] using one i
  have rel (i) (z) (hz : z ∈ coneOf Y) (hi : z i ≠ 0) :
      eval (fun j => rows T z j / z i) (P i) = 0 := by
    have h := eq z hz.1 hz.2 i hi
    rw [aeval_eq_eval] at h
    exact h
  refine ⟨fun j => φ (g j),?_⟩
  intro i
  apply specialize_monic (coneOf Y) g φ (fun p h => (ker p).mpr (vanish_iff.mpr h))
    (X i) (reciprocal (P i)) (reciprocal_monic _ (unit i))
  intro z hz
  rw [eval_X,show rowValues g z = rows T z from eval_rows _ _]
  exact reciprocal_root _ _ _ (rel i z hz)

variable {L : Type} [CommRing L] [IsDomain L] [Algebra L ℂ] [FaithfulSMul L ℂ] {t : ℂ}

/-- Every k+3 cone coordinates have a joint nontrivial relation over L.
The fraction field of the cone, rather than an individual complex
point, supplies a relation valid on a whole component. -/
lemma relation (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (small : SmallSupport n k Y) (e : Fin (k+3) → Fin (n+1)) :
    ∃ p : MvPolynomial (Fin (k+3)) L, p ≠ 0 ∧
      ∀ z ∈ coneOf Y, aeval (z ∘ e) p = 0 := by
  let P (S : Set (HSpace n)) := S ⊆ Y →
    ∃ p : MvPolynomial (Fin (k+3)) L, p ≠ 0 ∧
      ∀ z ∈ coneOf S, aeval (z ∘ e) p = 0
  suffices P Y from this Subset.rfl
  refine irreducible_induction (P := P) ?_ ?_ ?_ Y small.1
  · exact fun _ => ⟨1,one_ne_zero,fun _ h => False.elim h.2⟩
  · intro S alg irr sub
    have bound : SmallSupport n k S := by
      obtain ⟨_,u,h⟩ := small
      exact ⟨alg,u,fun z hz hy => h z hz (sub hy)⟩
    obtain ⟨E,_,_,φ,ker⟩ := coordinate_field alg irr
    obtain ⟨u,hu⟩ := integral_rows bound φ ker
    let : Algebra L E := ((algebraMap ℂ E).comp (algebraMap L ℂ)).toAlgebra
    let : IsScalarTower L ℂ E := IsScalarTower.of_algebraMap_eq' rfl
    obtain ⟨p,np,eq⟩ := dependence ha u ((φ ∘ X) ∘ e) (fun i => hu (e i))
    let F := rename e (MvPolynomial.map (algebraMap L ℂ) p)
    have vanishF : F ∈ vanish S := by
      apply (ker _).mp
      rw [aeval_unique φ]
      unfold F
      rw [aeval_rename,aeval_map_algebraMap]
      exact eq
    refine ⟨p,np,?_⟩
    intro z hz
    have h := vanish_iff.mp vanishF z hz
    unfold F at h
    rwa [← aeval_eq_eval,aeval_rename,aeval_map_algebraMap] at h
  intro S T _ _ hs ht sub
  obtain ⟨p,np,hp⟩ := hs (subset_union_left.trans sub)
  obtain ⟨q,nq,hq⟩ := ht (subset_union_right.trans sub)
  refine ⟨p*q,mul_ne_zero np nq,?_⟩
  intro z hz
  rw [map_mul]
  rcases hz.2 with h|h
  · rw [hp _ ⟨hz.1,h⟩,zero_mul]
  · rw [hq _ ⟨hz.1,h⟩,mul_zero]

omit [IsDomain L] [FaithfulSMul L ℂ] in
lemma extension (τ : ℂ ≃+* ℂ) (fix : ∀ c : L, τ (algebraMap L ℂ c) = algebraMap L ℂ c)
    {I : Type} (p : MvPolynomial I L) (x : I → ℂ) :
    aeval (τ ∘ x) p = τ (aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C,aeval_C,fix]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,aeval_X,aeval_X]; rfl
end SpreadDimension
end

noncomputable section
namespace SpreadDimension
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 Set SmallHodge
open SmallHodge.Descent SmallHodge.Descent.Projection SupportDimension MvPolynomial
variable {n k : ℕ} {Y : Set (HSpace n)}

/-- A finite family of relations on cone coordinates bounds projective dimension. -/
lemma small_of_relations (alg : ProjAlg n Y)
    (rels : ∀ e : Fin (k+3) → Fin (n+1),
      ∃ p : MvPolynomial (Fin (k+3)) ℂ, p ≠ 0 ∧ ∀ z ∈ coneOf Y, eval (z ∘ e) p = 0) :
    SmallSupport n (k+1) Y := by
  let I := Fin (n+1) × (Fin (k+2) → Fin (n+1))
  have family (i : I) : ∃ P : MvPolynomial (Fin (k+2)) ℂ, P ≠ 0 ∧
      ∀ z ∈ coneOf Y, z i.1 ≠ 0 → eval ((fun a => z a / z i.1) ∘ i.2) P = 0 := by
    obtain ⟨p,np,hp⟩ := rels (Fin.cons i.1 i.2)
    obtain ⟨P,nP,eq⟩ := normalize p np
    refine ⟨P,nP,?_⟩
    intro z hz nz
    apply eq
    intro c nc
    have h := hp _ (cone_scale hz (div_ne_zero nc nz))
    have e : ((c / z i.1) • z) ∘ Fin.cons i.1 i.2 =
        Fin.cons c (c • ((fun a => z a / z i.1) ∘ i.2)) := by
      funext j
      cases j using Fin.cases with
      | zero => simp [div_mul_cancel₀ _ nz]
      | succ j =>
        simp only [Function.comp_apply, Fin.cons_succ,Pi.smul_apply,smul_eq_mul]
        ring
    rwa [e] at h
  choose P np eq using family
  obtain ⟨F,cf,Q,hQ⟩ := countable_equations P
  have : Countable F := cf
  apply (small_iff_dim alg).mpr
  apply projective_bound F (fun r => poly_count (Fin r) F)
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Padding.rep_of_mem alg hx
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hz
  have nz : z b ≠ 0 := hb
  let y := fun i => z i / z b
  have hy : y = (z b)⁻¹ • z := by
    funext i
    simp [y, div_eq_mul_inv, mul_comm]
  refine ⟨y,hy.symm ▸ smul_ne_zero (inv_ne_zero nz) hz,?_,?_⟩
  · rw [hy,projPt_smul z (inv_ne_zero nz)]
  intro e he
  let i : I := (b,e)
  have val : aeval (y ∘ e) (Q i) = 0 := by
    rw [hQ,aeval_eq_eval]
    exact eq i z ⟨hz,hx⟩ nz
  have h0 := he.eq_zero_of_aeval_eq_zero _ val
  apply np i
  apply MvPolynomial.funext
  intro u
  rw [← aeval_eq_eval,← hQ i u,h0,map_zero,map_zero]

variable {L : Type} [CommRing L] [IsDomain L] [Algebra L ℂ] [FaithfulSMul L ℂ] {t : ℂ}

/-- A single algebraic support of dimension ≤ k+1 contains all
conjugates of a k-dimensional support under automorphisms fixing L.
The frozen ring need not be countable or algebraically closed. -/
theorem orbit_support (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (small : SmallSupport n k Y) :
    ∃ D : Set (HSpace n), SmallSupport n (k+1) D ∧
      ∀ τ : ℂ ≃+* ℂ, (∀ c : L, τ (algebraMap L ℂ c) = algebraMap L ℂ c) →
        ∀ z ∈ coneOf Y, projPt (τ ∘ z) ∈ D := by
  let I := Fin (k+3) → Fin (n+1)
  choose p np hp using fun e : I => relation ha small e
  let q (e : I) := MvPolynomial.map (algebraMap L ℂ) (p e)
  let r (e : I) := rename e (q e)
  let D : Set (HSpace n) :=
    {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∀ e : I, line z (r e) = 0}
  have alg : ProjAlg n D := by
    refine ⟨range (fun i : I × ℕ => homogeneousComponent i.2 (r i.1)),?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact ⟨i.2,homogeneousComponent_isHomogeneous _ _⟩
    intro x
    constructor
    · rintro ⟨z,hz,ez,h⟩
      refine ⟨z,hz,ez,?_⟩
      rintro _ ⟨⟨e,i⟩,rfl⟩
      change eval z (homogeneousComponent i (r e)) = 0
      rw [← line_coeff,h,Polynomial.coeff_zero]
    rintro ⟨z,hz,ez,h⟩
    refine ⟨z,hz,ez,fun e => Polynomial.ext ?_⟩
    intro i
    rw [line_coeff,h _ ⟨(e,i),rfl⟩,Polynomial.coeff_zero]
  refine ⟨D,small_of_relations alg ?_,?_⟩
  · intro e
    have nz : q e ≠ 0 := by
      intro h
      apply np e
      exact MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective L ℂ)
        (h.trans (map_zero _).symm)
    have van : r e ∈ vanish D := by
      apply vanish_of_line
      rintro _ ⟨z,hz,ez,h⟩
      exact ⟨z,hz,ez,h e⟩
    refine ⟨q e,nz,?_⟩
    intro z hz
    rw [← eval_rename]
    exact vanish_iff.mp van _ hz
  intro τ fix z hz
  have nonzero : τ ∘ z ≠ 0 := by
    intro h
    apply hz.1
    funext i
    exact τ.injective ((congrFun h i).trans (map_zero τ).symm)
  refine ⟨τ ∘ z,nonzero,rfl,?_⟩
  intro e
  apply (line_zero _ _).mpr
  intro c nc
  have nz : τ.symm c ≠ 0 := (map_ne_zero_iff _ τ.symm.injective).mpr nc
  have eq := hp e _ (cone_scale hz nz)
  have funEq : (c • (τ ∘ z)) ∘ e = τ ∘ ((τ.symm c • z) ∘ e) := by
    funext i
    simp
  unfold r q
  rw [eval_rename,funEq,← aeval_eq_eval,aeval_map_algebraMap,extension τ fix,eq,map_zero]
end SpreadDimension
end


-- Adapted from the projective lifting argument by @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H1.R2.H2.lean#L1447-L1475
-- Denominator and rescaling calculations from @chrisneeley.
/-!
# Recognition of holomorphic maps in projector coordinates

Use a nonzero diagonal entry to normalize the target. A tangent
witness gives complex linearity after this normalization, although
the projector itself is only real differentiable. Conversely the
normalized target chart is an immersion. A continuous local inverse
along the image is differentiable by the left inverse rule. Neither
a holomorphic ambient map nor a smoothly varying tangent witness
is required.
-/

open Filter Topology Set OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace ProjectiveLift

variable {n d a b m : ℕ} {X : Set (HSpace m)} {Y : Set (HSpace n)}
  {F : C(HSpace m,HSpace n)}

-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

noncomputable def coord (k : Fin (n+1)) (x : HSpace n) (i : Fin (n+1)) : ℂ :=
  x (i,k) / x (k,k)

lemma diagonal {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt z (k,k) ≠ 0 := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  exact div_ne_zero (mul_ne_zero hk (star_ne_zero.mpr hk)) (normSum_ne_zero' nz)

lemma normalize {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    coord k (projPt z) = (z k)⁻¹ • z := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  have nd := normSum_ne_zero' nz
  have ns := star_ne_zero.mpr hk
  funext i
  change (z i * star (z k) / _) / (z k * star (z k) / _) = (z k)⁻¹ * z i
  field_simp

lemma normalize_point {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt (coord k (projPt z)) = projPt z := by
  rw [normalize hk,projPt_smul _ (inv_ne_zero hk)]

lemma nonzero_at {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (h : projPt z (k,k) ≠ 0) :
    z k ≠ 0 := by
  intro e
  apply h
  simp [projPt,e]

-- Real differentiability uses the coordinate calculation in
-- RouteEight.TaylorRead.projective_analytic.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H2.lean#L1325-L1339
lemma projector_diff {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    DifferentiableAt ℝ projPt z := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).differentiableAt
  have h (j k : Fin (n+1)) :
      DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.differentiableAt.comp z (e k))
  have d : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    DifferentiableAt.fun_sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (normSum_ne_zero' nz))

lemma coord_diff {k : Fin (n+1)} {x : HSpace n} (nk : x (k,k) ≠ 0) :
    DifferentiableAt ℝ (coord k) x := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : HSpace n => a (j,k)) x :=
    (ContinuousLinearMap.proj (R:=ℝ)
      (φ:=fun _ : Fin (n+1) × Fin (n+1) => ℂ) (j,k)).differentiableAt
  simp only [coord,div_eq_mul_inv]
  exact (e i).mul ((e k).inv nk)

lemma chart_coord {k : Fin (n+1)} {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (hk : g x k ≠ 0) :
    DifferentiableAt ℂ (coord k ∘ (projPt ∘ g)) x := by
  have e : DifferentiableAt ℂ (fun t => g t k) x := (differentiableAt_pi.mp hg) k
  refine (e.inv hk |>.smul hg).congr_of_eventuallyEq ?_
  filter_upwards [e.continuousAt.eventually_ne hk] with y hy
  exact normalize hy

lemma chart_proj {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (nz : g x ≠ 0) :
    DifferentiableAt ℝ (projPt ∘ g) x :=
  (projector_diff nz).comp x (hg.restrictScalars ℝ)

lemma complex_deriv {f : HChartSpace d → Fin (n+1) → ℂ} {x : HChartSpace d}
    (df : DifferentiableAt ℝ f x)
    (lin : ∀ (v : HChartSpace d) (z : ℂ), fderiv ℝ f x (z • v) = z • fderiv ℝ f x v) :
    DifferentiableAt ℂ f x := by
  let L : HChartSpace d →L[ℂ] (Fin (n+1) → ℂ) :=
    { toFun := fderiv ℝ f x
      map_add' := map_add _
      map_smul' := fun z v => lin v z
      cont := (fderiv ℝ f x).continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ df.hasFDerivAt
    (show L.restrictScalars ℝ = fderiv ℝ f x from rfl)).differentiableAt

lemma chart_linear {k : Fin (n+1)} {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (hk : g x k ≠ 0)
    (w : HChartSpace d) (z : ℂ) :
    fderiv ℝ (coord k) (projPt (g x)) (fderiv ℝ (projPt ∘ g) x (z • w)) =
      z • fderiv ℝ (coord k) (projPt (g x)) (fderiv ℝ (projPt ∘ g) x w) := by
  have nz : g x ≠ 0 := fun e => hk (congrFun e k)
  have dc := chart_coord hg hk
  have dp := chart_proj hg nz
  have e := (coord_diff (diagonal hk)).hasFDerivAt.comp x dp.hasFDerivAt
  have h := e.fderiv
  rw [dc.fderiv_restrictScalars ℝ] at h
  change (fderiv ℝ (coord k) (projPt (g x)) ∘L fderiv ℝ (projPt ∘ g) x) (z • w) =
    z • (fderiv ℝ (coord k) (projPt (g x)) ∘L fderiv ℝ (projPt ∘ g) x) w
  rw [← h]
  exact map_smul (fderiv ℂ (coord k ∘ (projPt ∘ g)) x) z w

lemma local_lift {g : HChartSpace a → Fin (m+1) → ℂ} {x : HChartSpace a}
    {W : Set (HChartSpace a)} (hg : HolLiftInto X W g) (hx : x ∈ W)
    (df : Differentiable ℝ F)
    {D : Set (HChartSpace b)} {p : HChartSpace b → Fin (n+1) → ℂ} {u : HChartSpace b}
    (hp : HolLiftInto Y D p) (hu : u ∈ D) (eq : F (projPt (g x)) = projPt (p u))
    (tan : ∀ v : HChartSpace a, ∃ w : HChartSpace b, ∀ z : ℂ,
      fderiv ℝ F (projPt (g x)) (fderiv ℝ (projPt ∘ g) x (z • v)) =
        fderiv ℝ (projPt ∘ p) u (z • w))
    {k : Fin (n+1)} (nz : F (projPt (g x)) (k,k) ≠ 0) :
    DifferentiableAt ℂ (coord k ∘ F ∘ (projPt ∘ g)) x ∧
      coord k (F (projPt (g x))) ≠ 0 ∧
        projPt (coord k (F (projPt (g x)))) = F (projPt (g x)) := by
  have hk : p u k ≠ 0 := nonzero_at (eq ▸ nz)
  let A := F ∘ (projPt ∘ g)
  have he : A x = projPt (p u) := eq
  change A x (k,k) ≠ 0 at nz
  have dg := chart_proj (hg.2.1.differentiableAt (hg.1.mem_nhds hx)) (hg.2.2 x hx).1
  have dp := hp.2.1.differentiableAt (hp.1.mem_nhds hu)
  have da : DifferentiableAt ℝ A x := (df _).comp x dg
  refine ⟨complex_deriv ((coord_diff nz).comp x da) ?_,?_⟩
  · intro v z
    obtain ⟨w,hw⟩ := tan v
    have h0 := hw 1
    simp only [one_smul] at h0
    rw [fderiv_comp x (coord_diff nz) da,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,he]
    dsimp only [A]
    rw [fderiv_comp x (df _) dg,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
        Function.comp_apply,hw z,h0]
    exact chart_linear dp hk w z
  · rw [eq]
    exact ⟨by rw [normalize hk];exact smul_ne_zero (inv_ne_zero hk) (hp.2.2 u hu).1,
      normalize_point hk⟩

open SmallHodge SmallHodge.Descent SupportDimension

theorem holomorphic (sx : SmoothProj m a X) (sy : SmoothProj n b Y)
    (into : MapsTo F X Y) (df : Differentiable ℝ F)
    (tan : ∀ (V : Set (HChartSpace a)) g, HolLiftInto X V g → ∀ y ∈ V,
      ∃ W p u, HolLiftInto Y (d := b) W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace a, ∃ w : HChartSpace b, ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) :
    HolMap X a ⟨n,Y,sy.1⟩ F := by
  intro x hx
  obtain ⟨P,mem⟩ := smooth_charts sx x hx
  obtain ⟨hu,eu⟩ := P.coordinate ⟨hx,mem⟩
  let u := P.h x
  let A := F ∘ (projPt ∘ P.g)
  obtain ⟨_,_,describe⟩ := sy.1
  obtain ⟨z,hz,ez,_⟩ := (describe (A u)).mp (into (P.lift.2.2 _ hu).2)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hz
  have nz : A u (k,k) ≠ 0 := ez ▸ diagonal hk
  have cont : ContinuousAt (fun y => A y (k,k)) u :=
    (continuous_apply (k,k)).continuousAt.comp (F.continuous.continuousAt.comp
      (lift_continuous P.lift |>.continuousAt (P.lift.1.mem_nhds hu)))
  obtain ⟨W,inc,op,hw⟩ := mem_nhds_iff.mp
    (inter_mem (P.lift.1.mem_nhds hu) (cont.eventually_ne nz))
  obtain ⟨Q,qw,qg⟩ := SmallHodge.Descent.Projection.narrow P op
    (fun _ z => (inc z).1) Subset.rfl (fun _ z => (P.lift.2.2 _ (inc z).1).2)
  let f := coord k ∘ A
  have loc : ∀ y ∈ Q.U, DifferentiableAt ℂ f y ∧ f y ≠ 0 ∧ projPt (f y) = A y := by
    intro y hy
    obtain ⟨hy',ne⟩ := inc (show y ∈ W by rwa [← qw])
    obtain ⟨V,p,v,hp,hv,eq,der⟩ := tan _ _ P.lift y hy'
    exact local_lift P.lift hy' df hp hv eq der ne
  refine ⟨⟨Q,f,⟨Q.lift.1,fun y hy => (loc y hy).1.differentiableWithinAt,
    fun y hy => ⟨(loc y hy).2.1,?_⟩⟩,?_⟩,?_⟩
  · rw [(loc y hy).2.2]
    exact into (P.lift.2.2 _ (inc (qw ▸ hy)).1).2
  · intro y hy
    rw [qg]
    exact (loc y hy).2.2
  · exact (Q.image.subset (show x ∈ (fun t => projPt (Q.g t)) '' Q.U from
      ⟨_,qw.symm ▸ hw,by rw [qg]; exact eu⟩)).2

theorem small_image {B : Obj} {g : HSpace m → B.Space}
    (f : HolMap X a B g) (sx : SmoothProj m a X) :
    SmallSupport B.n a (g '' X) := by
  obtain ⟨A,p,ch,e⟩ := f.presentation (SmallNerve.isCompact_of_projAlg sx.1)
  rw [← e]
  exact p.small Subset.rfl (ch.small A.alg)

end ProjectiveLift


-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H1. Credit: @drdedge.
/-!
Choose a transcendence basis through the parameter and freeze all
other basis elements. Lift complex numbers to analytic germs using
maximality of an injective evaluation subring and the implicit function
theorem for a minimal relation. Noetherianity gives simultaneous
relations on a neighborhood for each finite list. At frozen shifts the
kernels coincide by algebraicity. An isomorphism of the two evaluation
rings extends to an automorphism of their common algebraic closure.
-/

noncomputable section
open Filter Polynomial Topology
namespace PencilArc
abbrev G (t : ℂ) := Germ (𝓝 t) ℂ
variable {t : ℂ}
abbrev valAt (t : ℂ) : G t →+* ℂ := Germ.valueRingHom
abbrev germ (t : ℂ) : (ℂ → ℂ) →+* G t := Germ.coeRingHom _
def Reg (u : G t) : Prop := ∃ f : ℂ → ℂ, germ t f = u ∧ ContDiffAt ℂ 1 f t

lemma reg_const (c : ℂ) : Reg (germ t (fun _ => c)) :=
  ⟨_,rfl,contDiffAt_const⟩

lemma reg_unit {u : G t} (h : Reg u) (ne : valAt t u ≠ 0) : IsUnit u := by
  obtain ⟨f,rfl,hf⟩ := h
  change f t ≠ 0 at ne
  refine .of_mul_eq_one (germ t (fun x => (f x)⁻¹)) ?_
  rw [← map_mul, ← map_one (germ t)]
  apply Germ.coe_eq.mpr
  filter_upwards [hf.continuousAt.eventually_ne ne] with x hx
  exact mul_inv_cancel₀ hx

variable {R : Type} [CommRing R] (a : R →+* G t)
def atPt : R →+* ℂ := (valAt t).comp a

lemma implicit_root (h : ∀ r, Reg (a r)) (p : R[X]) (c : ℂ)
    (hc : (p.map (atPt a)).eval c = 0)
    (hd : ((p.map (atPt a)).derivative).eval c ≠ 0) :
    ∃ u : G t, Reg u ∧ valAt t u = c ∧ p.eval₂ a u = 0 := by
  choose f hf df using h
  let F := fun z : ℂ × ℂ =>
    ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) z.1 * z.2 ^ i
  have ft (r : R) : f r t = atPt a r := congrArg (valAt t) (hf r)
  have eq (y : ℂ) : F (t,y) = (p.map (atPt a)).eval y := by
    rw [← eval₂_eq_eval_map, eval₂_eq_sum_range]
    simp only [F,ft]
  have dc : ContDiffAt ℂ 1 F (t,c) := by
    apply ContDiffAt.sum
    intro i _
    exact ((df _).comp (t,c) contDiffAt_fst).mul (contDiffAt_snd.pow _)
  let u := ((p.map (atPt a)).derivative).eval c
  have ds : fderiv ℂ F (t,c) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      ContinuousLinearMap.toSpanSingleton ℂ u := by
    have e : HasFDerivAt (fun w => F (t,w))
        (ContinuousLinearMap.toSpanSingleton ℂ u) c := by
      simp_rw [eq]
      exact ((p.map (atPt a)).hasDerivAt c).hasFDerivAt
    exact (((dc.differentiableAt one_ne_zero).hasFDerivAt).comp c
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) t c)).unique e
  have inv : (fderiv ℂ F (t,c) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [ds]
    refine ⟨ContinuousLinearEquiv.ofBijective (ContinuousLinearMap.toSpanSingleton ℂ u) (LinearMap.ker_eq_bot.mpr ?_)
      (LinearMap.range_eq_top.mpr ?_), rfl⟩
    · exact fun x y hxy => mul_right_cancel₀ hd hxy
    · exact fun y => ⟨y / u, div_mul_cancel₀ y hd⟩
  let g := dc.implicitFunction one_ne_zero inv
  refine ⟨germ t g, ⟨g,rfl,dc.contDiffAt_implicitFunction one_ne_zero inv⟩,
    dc.implicitFunction_apply_self one_ne_zero inv, ?_⟩
  have vanish : germ t (fun x => F (x,g x)) = 0 := by
    rw [← map_zero (germ t)]
    apply Germ.coe_eq.mpr
    filter_upwards [dc.eventually_apply_implicitFunction one_ne_zero inv] with x hx
    exact hx.trans ((eq c).trans hc)
  rw [eval₂_eq_sum_range]
  have aux : (fun x => F (x,g x)) = ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g ^ i := by
    funext x
    simp only [F,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
  rw [aux] at vanish
  simpa only [map_sum,map_mul,map_pow,hf] using vanish
end PencilArc
end

noncomputable section
open Filter Polynomial Topology
namespace PencilArc
variable {R : Type} [CommRing R] [IsDomain R]
lemma pseudo_step {p q : R[X]} (hp : p ≠ 0) (hq : q ≠ 0) (le : p.natDegree ≤ q.natDegree) :
    (C p.leadingCoeff * q - C q.leadingCoeff * p * X ^ (q.natDegree-p.natDegree)).degree <
      q.degree := by
  have pc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have qc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have f : (C p.leadingCoeff * q).degree = q.degree := by
    rw [degree_mul,degree_C pc,zero_add]
  conv_rhs => rw [← f]
  refine degree_sub_lt_left ?_ (mul_ne_zero (C_ne_zero.mpr pc) hq) ?_
  · rw [f,degree_mul_X_pow,degree_mul,degree_C qc,zero_add,
      degree_eq_natDegree hq,degree_eq_natDegree hp,← Nat.cast_add,Nat.add_sub_of_le le]
  · rw [leadingCoeff_mul_X_pow,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,mul_comm]

variable {t : ℂ} (a : R →+* G t)

lemma lift_all (ha : Function.Injective (atPt a)) (reg : ∀ x, Reg (a x))
    (c : ℂ) (p : R[X]) (hp : p ≠ 0) (root : p.eval₂ (atPt a) c = 0)
    (low : ∀ q : R[X], q ≠ 0 → q.eval₂ (atPt a) c = 0 → p.natDegree ≤ q.natDegree)
    (u : G t) (hu : p.eval₂ a u = 0) (q : R[X]) (hq : q.eval₂ (atPt a) c = 0) :
    q.eval₂ a u = 0 := by
  by_cases z : q = 0
  · simp [z]
  let r := C p.leadingCoeff * q - C q.leadingCoeff * p * X ^ (q.natDegree-p.natDegree)
  have small : r.degree < q.degree := pseudo_step hp z (low q z hq)
  have hr : r.eval₂ (atPt a) c = 0 := by simp [r,eval₂_mul,root,hq]
  have van : r.eval₂ a u = 0 := by
    by_cases hz : r = 0
    · simp [hz]
    have size : r.natDegree < q.natDegree := (natDegree_lt_natDegree_iff hz).mpr small
    exact lift_all ha reg c p hp root low u hu r hr
  have unit : IsUnit (a p.leadingCoeff) :=
    reg_unit (reg _) (fun h => leadingCoeff_ne_zero.mpr hp (ha (h.trans (map_zero (atPt a)).symm)))
  apply unit.mul_right_inj.mp
  simpa [r,eval₂_mul,hu] using van
termination_by q.natDegree

omit [IsDomain R] in
lemma extension (ha : Function.Injective (atPt a)) (reg : ∀ x, Reg (a x)) (c : ℂ) :
    ∃ u : G t, Reg u ∧ valAt t u = c ∧
      ∀ p : R[X], p.eval₂ (atPt a) c = 0 → p.eval₂ a u = 0 := by
  classical
  let := ha.isDomain (atPt a)
  let P := fun n : ℕ => ∃ p : R[X], p ≠ 0 ∧ p.eval₂ (atPt a) c = 0 ∧ p.natDegree = n
  by_cases h : ∃ n, P n
  · obtain ⟨p,hp,hc,deg⟩ := Nat.find_spec h
    have low (q : R[X]) (hq : q ≠ 0) (qz : q.eval₂ (atPt a) c = 0) : p.natDegree ≤ q.natDegree :=
      deg.trans_le (Nat.find_min' h ⟨q,hq,qz,rfl⟩)
    have pos : p.natDegree ≠ 0 := by
      intro h0
      have eq := eq_C_of_natDegree_eq_zero h0
      rw [eq,eval₂_C] at hc
      exact hp (eq.trans (by rw [ha (hc.trans (map_zero (atPt a)).symm),map_zero]))
    have hd : ((p.map (atPt a)).derivative).eval c ≠ 0 := by
      have nz : p.derivative ≠ 0 := by
        intro bad
        have ne : (p.map (atPt a)).derivative ≠ 0 :=
          derivative_ne_zero.mpr (by rwa [natDegree_map_eq_of_injective ha])
        exact ne (by rw [derivative_map,bad,Polynomial.map_zero])
      rw [derivative_map,← eval₂_eq_eval_map]
      exact fun hz => (natDegree_derivative_lt pos).not_ge (low _ nz hz)
    obtain ⟨u,hu,uc,up⟩ := implicit_root a reg p c (by rwa [← eval₂_eq_eval_map]) hd
    exact ⟨u,hu,uc,lift_all a ha reg c p hp hc low u up⟩
  · refine ⟨_,reg_const c,rfl,?_⟩
    intro p hp
    have z : p = 0 := by
      by_contra hn
      exact h ⟨_,p,hn,hp,rfl⟩
    simp [z]
end PencilArc
end

noncomputable section
open Filter Polynomial Topology
namespace PencilArc
variable {t : ℂ}

def Good (S : Subring (G t)) : Prop := ∀ u ∈ S, Reg u ∧ (valAt t u = 0 → u = 0)

lemma good_extend {R : Type} [CommRing R] (a : R →+* G t) (reg : ∀ r, Reg (a r))
    (u : G t) (hu : Reg u)
    (all : ∀ p : R[X], p.eval₂ (atPt a) (valAt t u) = 0 → p.eval₂ a u = 0) :
    Good (eval₂RingHom a u).range := by
  rintro _ ⟨p,rfl⟩
  change Reg (p.eval₂ a u) ∧ (valAt t (p.eval₂ a u) = 0 → p.eval₂ a u = 0)
  rw [hom_eval₂]
  refine ⟨?_,all p⟩
  obtain ⟨g,rfl,dg⟩ := hu
  choose f hf df using reg
  refine ⟨∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g^i, ?_, ?_⟩
  · simp only [map_sum,map_mul,map_pow,hf,eval₂_eq_sum_range]
  · simp only [show (∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g^i) =
        fun z => ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) z * g z ^ i from by
          funext z; simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]]
    exact ContDiffAt.sum (fun i _ => (df _).mul (dg.pow i))

lemma good_inj {S : Subring (G t)} (h : Good S) : Function.Injective (atPt S.subtype) := by
  intro x y he
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact (h _ (S.sub_mem x.2 y.2)).2 (by rw [map_sub]; exact sub_eq_zero.mpr he)

lemma good_max (S : Subring (G t)) (h : Good S) :
    ∃ T : Subring (G t), S ≤ T ∧ Maximal Good T := by
  refine zorn_le_nonempty₀ {A : Subring (G t) | Good A} ?_ S h
  intro c hc ch y hy
  let : Nonempty c := ⟨⟨y,hy⟩⟩
  refine ⟨⨆ i : c, i.val,?_,fun z hz => le_iSup (fun i : c => i.val) ⟨z,hz⟩⟩
  intro x hx
  obtain ⟨i,hi⟩ := (Subring.mem_iSup_of_directed
    (directedOn_iff_directed.mp ch.directedOn)).mp hx
  exact (show Good i.val from hc i.property) x hi

lemma good_surj {S : Subring (G t)} (maxi : Maximal Good S) :
    Function.Surjective (atPt S.subtype) := by
  intro c
  have reg : ∀ r : S, Reg (S.subtype r) := fun r => (maxi.1 _ r.property).1
  obtain ⟨u,hu,uc,up⟩ := extension S.subtype (good_inj maxi.1) reg c
  rw [← uc] at up
  have inc : S ≤ (eval₂RingHom S.subtype u).range := by
    intro r hr
    exact ⟨C (⟨r,hr⟩ : S), eval₂_C _ _⟩
  have back := maxi.2 (good_extend S.subtype reg u hu up) inc
  exact ⟨⟨u,back ⟨X,eval₂_X _ _⟩⟩, uc⟩

abbrev kConst (t : ℂ) : ℂ →+* G t := (germ t).comp (Pi.constRingHom ℂ ℂ)

theorem section_at {K : Type} [CommRing K] [Algebra K ℂ] (ht : Transcendental K t) :
    ∃ σ : ℂ →+* G t, σ t = germ t id ∧
      (∀ x : K, σ (algebraMap K ℂ x) = kConst t (algebraMap K ℂ x)) ∧
      ∀ c : ℂ, Reg (σ c) ∧ valAt t (σ c) = c := by
  let a := (kConst t).comp (algebraMap K ℂ)
  let u := germ t id
  let S := (eval₂RingHom a u).range
  have hs : Good S := by
    apply good_extend a (fun r => reg_const _) u ⟨id,rfl,contDiffAt_id⟩
    intro p hp
    have z : p = 0 := by
      by_contra hn
      exact ht ⟨p,hn,hp⟩
    simp [z]
  obtain ⟨T,le,mx⟩ := good_max S hs
  let e := RingEquiv.ofBijective (atPt T.subtype) ⟨good_inj mx.1,good_surj mx⟩
  let σ := T.subtype.comp e.symm.toRingHom
  have keep (x : G t) (hx : x ∈ S) : σ (valAt t x) = x :=
    congrArg T.subtype (e.symm_apply_apply ⟨x,le hx⟩)
  refine ⟨σ,keep u ⟨X,eval₂_X _ _⟩,fun x => keep (a x) ⟨C x,eval₂_C _ _⟩,?_⟩
  intro c
  exact ⟨(mx.1 _ (e.symm c).property).1,e.apply_symm_apply c⟩
end PencilArc
end

noncomputable section
open Filter Topology Set Algebra
namespace PencilArc
variable {K : Type} [Field K] [Algebra K ℂ] {t : ℂ}

theorem frozen (ht : Transcendental K t) :
    ∃ L : Subalgebra K ℂ, Transcendental L t ∧
      Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ := by
  have ht' : AlgebraicIndepOn K id {t} :=
    (algebraicIndependent_singleton_iff (⟨t,rfl⟩ : ({t} : Set ℂ))).mpr ht
  obtain ⟨S,sub,b⟩ := exists_isTranscendenceBasis_superset ht'
  let i : S := ⟨t,sub rfl⟩
  let W : Set ℂ := ((↑) : S → ℂ) '' {i}ᶜ
  have e : Set.range ((↑) : S → ℂ) = W ∪ {t} := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      by_cases h : j = i
      · exact Or.inr (congrArg Subtype.val h)
      · exact Or.inl ⟨j,h,rfl⟩
    · rintro (⟨j,_,rfl⟩ | h)
      · exact ⟨j,rfl⟩
      · exact ⟨i,Eq.symm h⟩
  refine ⟨Algebra.adjoin K W,b.1.transcendental_adjoin (s := {i}ᶜ) (i := i) (by simp),?_⟩
  have ha := b.isAlgebraic
  rw [e,Algebra.adjoin_union_eq_adjoin_adjoin] at ha
  exact ha

theorem spread (K : Type) [Field K] [Algebra K ℂ] [Countable K] (E : Set ℂ)
    (he : E.Countable) :
    ∃ t ∉ E, ∃ L : Subalgebra K ℂ, Transcendental L t ∧
      Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ ∧
      ∃ σ : ℂ →+* G t, σ t = germ t id ∧
        (∀ x : L, σ x = kConst t x) ∧
        ∀ c : ℂ, Reg (σ c) ∧ valAt t (σ c) = c := by
  have sm := he.union (Algebraic.countable K ℂ)
  obtain ⟨t,ht⟩ : ∃ t, t ∉ E ∪ {x : ℂ | IsAlgebraic K x} := by
    by_contra! hh
    have h := sm.mono (show (Set.univ : Set ℂ) ⊆ _ from fun x _ => hh x)
    have := Set.countable_univ_iff.mp h
    exact not_countable (Complex.ofReal_injective.countable)
  obtain ⟨L,htL,ha⟩ := frozen (show Transcendental K t from fun h => ht (.inr h))
  exact ⟨t,fun h => ht (.inl h),L,htL,ha,section_at htL⟩
end PencilArc
end

noncomputable section
open Filter Topology Set MvPolynomial
namespace PencilArc
variable {R ι : Type} [CommRing R] {t : ℂ}
lemma uniform_zero [Finite ι] (P : Set (MvPolynomial ι ℂ)) (v : ℂ → ι → ℂ)
    (ev : ∀ p ∈ P, ∀ᶠ u in 𝓝 t, eval (v u) p = 0) :
    ∀ᶠ u in 𝓝 t, ∀ p ∈ P, eval (v u) p = 0 := by
  obtain ⟨s,sub,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial ι ℂ) P).mp (Ideal.fg_of_isNoetherianRing (Ideal.span P))
  have ev' : ∀ᶠ u in 𝓝 t, ∀ p ∈ s, eval (v u) p = 0 :=
    (eventually_all_finset s).mpr fun p hp => ev p (sub hp)
  filter_upwards [ev'] with u hu
  have le : Ideal.span P ≤ RingHom.ker (eval (v u)) := by
    change Ideal.span P = Ideal.span (s : Set (MvPolynomial ι ℂ)) at eq
    rw [eq,Ideal.span_le]
    exact fun p hp => hu p hp
  exact fun p hp => le (Ideal.subset_span hp)

lemma uniform_relations [Finite ι] (a : R →+* ℂ) (σ : ℂ →+* G t)
    (fix : ∀ r : R, σ (a r) = kConst t (a r))
    (x : ι → ℂ) (v : ℂ → ι → ℂ)
    (eq : ∀ i, germ t (fun u => v u i) = σ (x i)) :
    ∀ᶠ u in 𝓝 t, ∀ p : MvPolynomial ι R, eval₂ a x p = 0 → eval₂ a (v u) p = 0 := by
  let P := MvPolynomial.map a '' {p : MvPolynomial ι R | eval₂ a x p = 0}
  have ev (p : MvPolynomial ι ℂ) (hp : p ∈ P) : ∀ᶠ u in 𝓝 t, eval (v u) p = 0 := by
    obtain ⟨q,hq,rfl⟩ := hp
    change eval₂ a x q = 0 at hq
    let b : R →+* (ℂ → ℂ) := (Pi.constRingHom ℂ ℂ).comp a
    let y := fun i u => v u i
    have val (u : ℂ) : eval₂ b y q u = eval (v u) (MvPolynomial.map a q) := by
      rw [eval_map]
      exact hom_eval₂ q b (Pi.evalRingHom _ u) y
    have gz : germ t (eval₂ b y q) = germ t 0 := by
      have coef : (germ t).comp b = σ.comp a := RingHom.ext fun r => (fix r).symm
      rw [hom_eval₂,coef,show (fun i => germ t (y i)) = (fun i => σ (x i)) from funext eq,
        ← hom_eval₂,hq,map_zero,map_zero]
    filter_upwards [Germ.coe_eq.mp gz] with u hu
    exact (val u).symm.trans hu
  filter_upwards [uniform_zero P v ev] with u hu p hp
  rw [← eval_map]
  exact hu _ ⟨p,hp,rfl⟩
end PencilArc
end

noncomputable section
open Filter Topology Set Polynomial
namespace PencilArc
variable {R L : Type} [CommRing R] [CommRing L] [Algebra L ℂ]

lemma reverse_zero {t u : ℂ} (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (hu : Transcendental L u) (e f : R →+* ℂ) (a : L →+* R)
    (ea : e.comp a = algebraMap L ℂ) (fa : f.comp a = algebraMap L ℂ)
    (T : R) (et : e T = t) (ft : f T = u)
    (he : ∀ p : R, e p = 0 → f p = 0) {p : R} (hz : f p = 0) : e p = 0 := by
  by_contra hp
  let S := Algebra.adjoin L ({t} : Set ℂ)
  have base (r : S) : ∃ b : R, e b = r.val ∧ (f b = 0 → r = 0) := by
    obtain ⟨q,hq⟩ := Algebra.adjoin_mem_exists_aeval L t r.property
    refine ⟨q.eval₂ a T,?_,?_⟩
    · rw [hom_eval₂,ea,et]
      exact hq
    · rw [hom_eval₂,fa,ft]
      intro hv
      have z : q = 0 := by
        by_contra hn
        exact hu ⟨q,hn,hv⟩
      apply Subtype.ext
      rw [← hq,z,map_zero]
      rfl
  have alg : IsAlgebraic S (e p) := ha.1 _
  obtain ⟨z,zmem,r,rne,eq⟩ :=
    alg.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_iff_ne_zero.mpr hp)
  have zin : z ∈ e.range := by
    clear eq
    induction zmem using Algebra.adjoin_induction with
    | mem x hx => exact ⟨p,Eq.symm hx⟩
    | algebraMap x =>
      obtain ⟨b,hb,_⟩ := base x
      exact ⟨b,hb⟩
    | add _ _ _ _ hx hy => exact e.range.add_mem hx hy
    | mul _ _ _ _ hx hy => exact e.range.mul_mem hx hy
  obtain ⟨w,rfl⟩ := zin
  obtain ⟨b,hb,nz⟩ := base r
  have zero := he (p*w-b) (by rw [map_sub,map_mul,hb]; exact sub_eq_zero.mpr eq)
  apply rne
  apply nz
  simpa only [map_sub,map_mul,hz,zero_mul,zero_sub,neg_eq_zero] using zero
end PencilArc
end

noncomputable section
open Filter Topology Set
namespace PencilArc
variable {R L : Type} [CommRing R] [CommRing L] [Algebra L ℂ]

lemma alg_range {t : ℂ} (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (e : R →+* ℂ) (he : t ∈ e.range) (hc : ∀ r : L, algebraMap L ℂ r ∈ e.range) :
    IsAlgClosure e.range ℂ := by
  let S := Algebra.adjoin L ({t} : Set ℂ)
  have le : S.toSubring ≤ e.range := by
    intro z hz
    change z ∈ Algebra.adjoin L ({t} : Set ℂ) at hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact (show x = t from hx).symm ▸ he
    | algebraMap x => exact hc x
    | add _ _ _ _ hx hy => exact e.range.add_mem hx hy
    | mul _ _ _ _ hx hy => exact e.range.mul_mem hx hy
  let i : S →+* e.range := Subring.inclusion le
  let : Algebra S e.range := i.toAlgebra
  let : IsScalarTower S e.range ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have inj : Function.Injective (algebraMap S e.range) :=
    fun _ _ h => Subtype.ext (congrArg (fun x : e.range => x.val) h)
  exact ⟨inferInstance,Algebra.IsAlgebraic.extendScalars inj⟩

lemma lift_to_auto (e f : R →+* ℂ) (he : IsAlgClosure e.range ℂ)
    (hf : IsAlgClosure f.range ℂ) (same : RingHom.ker e = RingHom.ker f) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : R, σ (e x) = f x := by
  let g := e.quotientKerEquivRange.symm.trans
    ((Ideal.quotEquivOfEq same).trans f.quotientKerEquivRange)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ g,fun x => ?_⟩
  let z := Ideal.Quotient.mk (RingHom.ker e) x
  change IsAlgClosure.equivOfEquiv ℂ ℂ g
    (algebraMap e.range ℂ (e.quotientKerEquivRange z)) = f x
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  simp only [g,RingEquiv.trans_apply,RingEquiv.symm_apply_apply,z,Ideal.quotEquivOfEq_mk]
  rfl

lemma conjugate {t : ℂ} [NoZeroDivisors L] [Nontrivial L]
    (ht : Transcendental L t) (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (e f : R →+* ℂ) (a : L →+* R) (ea : e.comp a = algebraMap L ℂ)
    (fa : f.comp a = algebraMap L ℂ) (T : R) (et : e T = t)
    (q : L) (ft : f T = t + algebraMap L ℂ q)
    (he : ∀ p : R, e p = 0 → f p = 0) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : R, σ (e x) = f x := by
  have hu : Transcendental L (t + algebraMap L ℂ q) := by
    intro h
    exact ht (by simpa only [add_sub_cancel_right] using h.sub (isAlgebraic_algebraMap q))
  have hca (r : L) : e (a r) = algebraMap L ℂ r := DFunLike.congr_fun ea r
  have hcb (r : L) : f (a r) = algebraMap L ℂ r := DFunLike.congr_fun fa r
  have hft : t ∈ f.range := ⟨T - a q,by rw [map_sub,ft,hcb,add_sub_cancel_right]⟩
  refine lift_to_auto e f (alg_range ha e ⟨T,et⟩ (fun r => ⟨_,hca r⟩))
    (alg_range ha f hft (fun r => ⟨_,hcb r⟩)) ?_
  exact SetLike.ext fun p =>
    ⟨he p,reverse_zero ha hu e f a ea fa T et ft he⟩
end PencilArc
end

noncomputable section
open Filter Topology Set
namespace PencilArc
open MvPolynomial
variable {L : Type} [CommRing L] [IsDomain L] [Algebra L ℂ] {t : ℂ}

lemma conjugate_tuple (ht : Transcendental L t)
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (σ : ℂ →+* G t) (σt : σ t = germ t id)
    (fix : ∀ r : L, σ (algebraMap L ℂ r) = kConst t (algebraMap L ℂ r))
    (v : ℂ → ℂ → ℂ) (eq : ∀ c, germ t (fun u => v u c) = σ c)
    (ι : Type) [Finite ι] (x : ι → ℂ) :
    ∀ᶠ u in 𝓝 t, (∀ p : MvPolynomial ι L, eval₂ (algebraMap L ℂ) x p = 0 →
       eval₂ (algebraMap L ℂ) (v u ∘ x) p = 0) ∧
      ∀ q : L, u = t + algebraMap L ℂ q →
        ∃ τ : ℂ ≃+* ℂ, τ t = u ∧
          (∀ z : L, τ (algebraMap L ℂ z) = algebraMap L ℂ z) ∧ ∀ i, τ (x i) = v u (x i) := by
  let a := algebraMap L ℂ
  let Xs : Option ι → ℂ := fun i => i.elim t x
  have one := uniform_relations a σ fix x (fun u => v u ∘ x) (fun i => eq (x i))
  have two := uniform_relations a σ fix Xs (fun u => v u ∘ Xs) (fun i => eq (Xs i))
  have coord : ∀ᶠ u in 𝓝 t, v u t = u := Germ.coe_eq.mp ((eq t).trans σt)
  filter_upwards [one,two,coord] with u hu hv hcoord
  refine ⟨hu,?_⟩
  intro q hq
  let e := eval₂Hom a Xs
  let f := eval₂Hom a (v u ∘ Xs)
  have et : e (X none) = t := eval₂Hom_X' _ _ _
  have ft : f (X none) = u := (eval₂Hom_X' _ _ _).trans hcoord
  have ea : e.comp C = a := RingHom.ext (eval₂Hom_C _ _)
  have fa : f.comp C = a := RingHom.ext (eval₂Hom_C _ _)
  obtain ⟨τ,hτ⟩ := conjugate ht ha e f C ea fa (X none) et q (ft.trans hq) hv
  refine ⟨τ,by rw [← et,hτ,ft],?_,?_⟩
  · intro z
    simpa only [e,f,a,eval₂Hom_C] using hτ (C z)
  · intro i
    simpa only [e,f,eval₂Hom_X',Xs,Function.comp_apply,Option.elim] using hτ (X (some i))

/-- Analytic motions of all coefficients, with a common neighborhood for
each finite list of coefficients. Every polynomial identity in the list
persists on this neighborhood, and every small shift by a frozen scalar
is induced on the list by a field automorphism fixing the frozen scalars.
The automorphism may depend on the list and on the shift. -/
theorem simultaneous (K : Type) [Field K] [Algebra K ℂ] [Countable K]
    (E : Set ℂ) (he : E.Countable) :
    ∃ t ∉ E, ∃ L : Subalgebra K ℂ, Transcendental L t ∧
      Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ ∧
      ∃ v : ℂ → ℂ → ℂ, (∀ c, AnalyticAt ℂ (fun u => v u c) t ∧ v t c = c) ∧
        (∀ᶠ u in 𝓝 t, v u t = u) ∧
        ∀ (ι : Type) [Finite ι] (x : ι → ℂ), ∀ᶠ u in 𝓝 t,
          (∀ p : MvPolynomial ι L, eval₂ (algebraMap L ℂ) x p = 0 →
             eval₂ (algebraMap L ℂ) (v u ∘ x) p = 0) ∧
          ∀ q : L, u = t + q.val →
            ∃ τ : ℂ ≃+* ℂ, τ t = u ∧
              (∀ z : L, τ z = z.val) ∧ ∀ i, τ (x i) = v u (x i) := by
  obtain ⟨t,te,L,ht,ha,σ,σt,fix,sec⟩ := spread K E he
  choose f hf df using fun c => (sec c).1
  let v := fun u c => f c u
  refine ⟨t,te,L,ht,ha,v,?_,Germ.coe_eq.mp ((hf t).trans σt),
      fun ι _ x => conjugate_tuple ht ha σ σt fix v hf ι x⟩
  intro c
  refine ⟨?_,(congrArg (valAt t) (hf c)).trans (sec c).2⟩
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(df c).eventually (by simp)] with z hz
  exact hz.differentiableAt one_ne_zero
end PencilArc
end

noncomputable section
open Filter Topology Set MvPolynomial
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
namespace PencilArc
variable {n : ℕ}
lemma countable_gen (S : Set ℂ) (hs : S.Countable) :
    Countable (IntermediateField.adjoin ℚ S) := by
  let := hs.to_subtype
  let I := MvPolynomial S ℚ
  have inj : Function.Injective (fun p : I => AddMonoidAlgebra.coeff p) := by
    rintro ⟨a⟩ ⟨b⟩ h
    change a = b at h
    cases h
    rfl
  have : Countable I := inj.countable
  have co : Set.Countable ((IntermediateField.adjoin ℚ S : Set ℂ)) := by
    refine (Set.countable_range (fun e : I × I =>
      MvPolynomial.aeval (Subtype.val : S → ℂ) e.1 /
      MvPolynomial.aeval (Subtype.val : S → ℂ) e.2)).mono ?_
    intro z hz
    obtain ⟨r,s,e⟩ := (IntermediateField.mem_adjoin_iff ℚ z).mp hz
    exact ⟨(r,s),e.symm⟩
  exact co.to_subtype

lemma moving_ne (τ : ℂ ≃+* ℂ) {z : Fin (n+1) → ℂ} (hz : z ≠ 0) : τ ∘ z ≠ 0 :=
  fun e => hz (funext fun i => τ.injective ((congrFun e i).trans (map_zero τ).symm))

lemma moving_equal (τ : ℂ ≃+* ℂ) {z w : Fin (n+1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (e : projPt z = projPt w) :
    projPt (τ ∘ z) = projPt (τ ∘ w) := by
  obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := Function.ne_iff.mp hz
  have rel (i : Fin (n+1)) : z j * w i - z i * w j = 0 := by
    let b := fun l => (if l = i then z j else 0) - (if l = j then z i else 0)
    have calcB (a : Fin (n+1) → ℂ) : ∑ l, b l * a l = z j * a i - z i * a j := by
      simp [b,sub_mul,Finset.sum_sub_distrib,ite_mul]
    rw [← calcB]
    exact dot_eq_zero_of_projPt_eq hw e b (by rw [calcB,mul_comm,sub_self])
  have eq : τ ∘ w = τ (w j / z j) • (τ ∘ z) := by
    funext i
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,← map_mul]
    apply congrArg τ
    rw [div_mul_eq_mul_div,eq_div_iff hj,mul_comm,sub_eq_zero.mp (rel i),mul_comm]
  have ne : τ (w j / z j) ≠ 0 := by
    intro bad
    exact moving_ne τ hw (by rw [eq,bad,zero_smul])
  rw [eq,projPt_smul _ ne]
end PencilArc
end

noncomputable section
open Filter Topology Set MvPolynomial
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
namespace PencilArc
variable {n : ℕ} {X : Set (HSpace n)}

lemma frozen_model (hx : ProjAlg n X) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ τ : ℂ ≃+* ℂ, (∀ r ∈ S, τ r = r) →
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ X → projPt (τ ∘ z) ∈ X := by
  classical
  obtain ⟨P,_,eq⟩ := hx
  obtain ⟨s,sub,span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial (Fin (n+1)) ℂ) P).mp (Ideal.fg_of_isNoetherianRing (Ideal.span P))
  let S := s.biUnion (fun p => p.support.image (fun m => coeff m p))
  refine ⟨(S : Set ℂ),S.finite_toSet,?_⟩
  intro τ fix z hz h
  obtain ⟨w,hw,e,all⟩ := (eq _).mp h
  refine (eq _).mpr ⟨τ ∘ w,moving_ne τ hw,moving_equal τ hw hz e,?_⟩
  have idp (p : MvPolynomial (Fin (n+1)) ℂ) (hp : p ∈ s) :
      MvPolynomial.map τ.toRingHom p = p := by
    ext m
    rw [coeff_map]
    by_cases hm : m ∈ p.support
    · exact fix _ (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨m,hm,rfl⟩⟩)
    · rw [not_iff_not.mpr mem_support_iff] at hm
      rw [not_ne_iff.mp hm,map_zero]
  have le : Ideal.span P ≤ RingHom.ker (eval (τ ∘ w)) := by
    change Ideal.span P = Ideal.span (s : Set (MvPolynomial (Fin (n+1)) ℂ)) at span
    rw [span,Ideal.span_le]
    intro p hp
    have e' := map_eval τ.toRingHom w p
    rw [all p (sub hp),map_zero,idp p hp] at e'
    exact e'.symm
  exact fun p hp => le (Ideal.subset_span hp)
end PencilArc
end

open PencilArc Filter Topology Set OMA.S_wp_hodge_conjecture
-- A punctured neighbourhood contains infinitely many possible displacements.
theorem PencilArc.movers :
  ∀ (n : ℕ) (X : Set (HSpace n)), ProjAlg n X →
  ∀ (A B : Fin (n+1) → ℂ) (E : Set ℂ), E.Countable →
  ∃ t ∉ E, ∃ (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
    Transcendental L t ∧ Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ ∧
    (∀ i, A i ∈ K ∧ B i ∈ K) ∧
    (∀ a : ℂ, ∀ W ∈ 𝓝 (t,a), {u : ℂ | ∃ τ : ℂ ≃+* ℂ,
      (∀ z : L, τ z = z.val) ∧ τ t = u ∧ (u,τ a) ∈ W}.Infinite) ∧
    ∀ τ : ℂ ≃+* ℂ, (∀ z : L, τ z = z.val) → ∀ z, z ≠ 0 →
      projPt z ∈ X → projPt (τ ∘ z) ∈ X := by
  intro n X hx A B E he
  obtain ⟨S,hs,model⟩ := frozen_model hx
  obtain ⟨D,hd,dense⟩ := TopologicalSpace.exists_countable_dense ℂ
  let W := (S ∪ Set.range A) ∪ (D ∪ Set.range B)
  have cw : W.Countable :=
    (hs.countable.union (Set.countable_range A)).union (hd.union (Set.countable_range B))
  let K := IntermediateField.adjoin ℚ W
  have : Countable K := countable_gen W cw
  have inc : W ⊆ K := IntermediateField.subset_adjoin ℚ _
  obtain ⟨t,te,L,ht,ha,V,dV,coord,move⟩ := simultaneous K E he
  have dk : Dense (K : Set ℂ) := dense.mono (fun _ h => inc (.inr (.inl h)))
  refine ⟨t,te,K,L,ht,ha,?_,?_,?_⟩
  · intro i
    exact ⟨inc (.inl (.inr ⟨i,rfl⟩)),inc (.inr (.inr ⟨i,rfl⟩))⟩
  · intro a U hu fin
    have into : ∀ᶠ u in 𝓝 t, (u,V u a) ∈ U := by
      have c : ContinuousAt (fun u => (u,V u a)) t :=
        continuousAt_id.prodMk (dV a).1.continuousAt
      apply c.preimage_mem_nhds
      simpa only [(dV a).2] using hu
    obtain ⟨R,sub,op,mem⟩ := mem_nhds_iff.mp (into.and (move Unit (fun _ => a)))
    obtain ⟨u,hu',miss⟩ := (infinite_of_mem_nhds t (op.mem_nhds mem)).exists_notMem_finite fin
    let f := fun q : ℂ => t+q
    have co : Continuous f := continuous_const.add continuous_id
    obtain ⟨q,⟨mq,out⟩,hq⟩ := dk.inter_open_nonempty
      (f ⁻¹' (R ∩ _)) ((op.inter fin.isClosed.isOpen_compl).preimage co)
      ⟨u-t,by rw [Set.mem_preimage,show f (u-t) = u by simp [f]]; exact ⟨hu',miss⟩⟩
    obtain ⟨hit,_,aut⟩ := sub mq
    obtain ⟨τ,tt,fix,eq⟩ := aut (algebraMap K L ⟨q,hq⟩) rfl
    exact out ⟨τ,fix,tt,by rw [show τ a = V (f q) a from eq ()]; exact hit⟩
  · intro τ fix
    apply model τ
    intro c hc
    exact fix (algebraMap K L ⟨c,inc (.inl (.inl hc))⟩)

open OMA.S_wp_hodge_conjecture SupportDimension SpreadDimension Set
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R2_H1_R1.H2 := by
  intro n X hx A B E he
  obtain ⟨t,ht,K,L,tr,ha,fixed,shift,model⟩ := PencilArc.movers n X hx A B E he
  refine ⟨t,ht,K,L,tr,ha,fixed,shift,?_⟩
  intro j Y sy sub s Z G sz gz dg tg
  have hol := ProjectiveLift.holomorphic (F := G) sz sy gz
    ((dg 1).differentiable (by simp)) tg
  have sm : SmallSupport n j (G '' Z) := ProjectiveLift.small_image hol sz
  obtain ⟨D,bd,orb⟩ := orbit_support ha sm
  refine ⟨D ∩ X,inter_subset_right,?_,?_⟩
  · obtain ⟨alg,u,h⟩ := bd
    exact ⟨intersection_alg alg hx,u,fun z hz hy => h z hz hy.1⟩
  · intro τ fix z hz hg
    refine ⟨orb τ fix z ⟨hz,hg⟩,model τ fix z hz ?_⟩
    obtain ⟨w,hw,ew⟩ := hg
    rw [← ew]
    exact sub (gz hw)
